module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import Papers.arxiv_2302_06406.TrackingSystem

/-!
# Terminal-Cost Optimality Systems, Block-Triangular Preconditioners, and Spatial-Mode Reduction

This module formalizes the continuous space-discretized terminal-cost optimality boundary value
problem, the implicit-Euler all-at-once terminal-cost linear system and its step-by-step
finite-difference equivalence, the upper block-triangular alpha-circulant ParaDiag preconditioner
and its two-phase radial DFT solve (Algorithm 3.1), and the unitary spatial-mode
block-diagonalization for self-adjoint spatial operators (Section 3.2).

## Main declarations

- **Continuous BVP**: `IsTerminalCostBVPSolution`, `isTerminalCostBVPSolution_iff`,
  `isTerminalCostBVPSolution_iff_of_adjoint_eq`.
- **Terminal-cost AAO & finite-difference equivalence**: `tcAAO`, `tcAAO_def`, `tcRHS₁`,
  `tcRHS₁_def`, `tcRHS₂`, `tcRHS₂_def`, `bottomRightE_kronecker_mulVec_apply`,
  `tcAAO_terminal_row_eq_iff`, `tcAAO_mulVec_eq_rhs_iff`.
- **Block-triangular ParaDiag preconditioner & Algorithm 3.1**: `tcPrecond`, `tcStateFreqBlock`,
  `tcAdjointFreqBlock`, `conjTranspose_tcStateFreqBlock`, `tcStateBlock_diagonalization`,
  `tcAdjointBlock_diagonalization`, `tcPhase1AdjointSolve`, `tcPhase2StateSolve`,
  `isUnit_tcPrecond_iff_forall_freqBlock`, `tcPrecond_inv_eq`, `tcPrecond_inv_mulVec_eq`,
  `tcPrecond_mulVec_eq_iff`.
- **Spatial-mode reduction (Section 3.2)**: `tcScalarPrecond`, `tcScalarComplexAAO`,
  `tcScalarPrecond_inv_mul_eq_one_add`, `isUnit_tcPrecond_of_isHermitian`,
  `reindex_conj_tcPrecond_inv_mul_eq_blockDiagLeft`, `spectrum_tcPrecond_inv_mul_eq_iUnion`,
  `exists_diagonalization_tcPrecond_inv_mul`.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/intro/intro.tex` (`\label{eq:intro:intro:optsys}`, line 18): continuous terminal-cost BVP.
- `src/pd-tc/new.tex`: terminal-cost all-at-once system,
  terminal condition enforcement, upper block-triangular preconditioner, and two-phase FFT solve.
- `src/pd-tc/anal.tex`: unitary
  spatial-mode reduction for self-adjoint `K`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2302_06406

/-! ### Section 1: Continuous terminal-cost optimality boundary value problem -/

/-- Solution predicate for the continuous space-discretized linear-quadratic terminal-cost
optimality boundary value problem on `[0, T]` with control weight `γ`, spatial operator `K`,
initial state `yInit`, target terminal state `yTarget`, state `y`, and adjoint state
`lam = -γ u`. -/
def IsTerminalCostBVPSolution {m : ℕ} (γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yInit yTarget : Fin m → ℂ) (T : ℝ) (y lam : ℝ → Fin m → ℂ) : Prop :=
  y 0 = yInit ∧ lam T = y T - yTarget ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt y (-(K *ᵥ y t) - ((γ : ℂ)⁻¹) • lam t) t ∧
      HasDerivAt lam (Kᴴ *ᵥ lam t) t

/-- Definitional unfolding equivalence for `IsTerminalCostBVPSolution`. -/
theorem isTerminalCostBVPSolution_iff {m : ℕ} (γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yInit yTarget : Fin m → ℂ) (T : ℝ) (y lam : ℝ → Fin m → ℂ) :
    IsTerminalCostBVPSolution γ K yInit yTarget T y lam ↔
      y 0 = yInit ∧ lam T = y T - yTarget ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt y (-(K *ᵥ y t) - ((γ : ℂ)⁻¹) • lam t) t ∧
          HasDerivAt lam (Kᴴ *ᵥ lam t) t := by rfl

/-- Under the optimality relation `lam t = -(γ : ℂ) • u t` on `[0, T]` with `γ ≠ 0`,
`IsTerminalCostBVPSolution` is equivalent to the controlled state equation `y' = -K y + u` coupled
with `lam' = Kᴴ lam` and terminal condition `lam T = y T - yTarget`. -/
theorem isTerminalCostBVPSolution_iff_of_adjoint_eq {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (K : Matrix (Fin m) (Fin m) ℂ) (yInit yTarget : Fin m → ℂ) (T : ℝ)
    {y lam u : ℝ → Fin m → ℂ} (hlam : ∀ t ∈ Set.Icc 0 T, lam t = -(γ : ℂ) • u t) :
    IsTerminalCostBVPSolution γ K yInit yTarget T y lam ↔
      y 0 = yInit ∧ lam T = y T - yTarget ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt y (-(K *ᵥ y t) + u t) t ∧
          HasDerivAt lam (Kᴴ *ᵥ lam t) t := by
  rw [isTerminalCostBVPSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [(adjoint_control_rhs_eq_iff hγ K (y t) (lam t) (u t)).mpr (hlam t ht)]

/-! ### Section 2: Terminal-cost all-at-once system and finite-difference equivalence -/

/-- All-at-once optimality matrix for the parabolic terminal-cost optimal control problem on `n`
time steps and `m` spatial degrees of freedom with step `τ`, control weight `γ`, and spatial
operator `K`. -/
noncomputable def tcAAO (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1)
    (-(bottomRightE n ⊗ₖ 1) - (τ : ℂ) • (bottomRightE n ⊗ₖ Kᴴ))
    ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem tcAAO_def (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    tcAAO n m τ γ K = Matrix.fromBlocks
      (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1)
      (-(bottomRightE n ⊗ₖ 1) - (τ : ℂ) • (bottomRightE n ⊗ₖ Kᴴ))
      ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl

/-- State-block right-hand side vector `b₁ = [yInitᵀ, 0, ..., 0]ᵀ` of the terminal-cost all-at-once
system. -/
def tcRHS₁ (n m : ℕ) (yInit : Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p ↦ if (p.1 : ℕ) = 0 then yInit p.2 else 0
theorem tcRHS₁_def (n m : ℕ) (yInit : Fin m → ℂ) :
    tcRHS₁ n m yInit = fun p ↦ if (p.1 : ℕ) = 0 then yInit p.2 else 0 := by rfl
@[simp, grind =] theorem tcRHS₁_apply (n m : ℕ) (yInit : Fin m → ℂ) (k : Fin n) (j : Fin m) :
    tcRHS₁ n m yInit (k, j) = if (k : ℕ) = 0 then yInit j else 0 := by rfl

/-- Adjoint-block right-hand side vector `b₂ = [0, ..., 0, -((I + τ Kᴴ) yTarget)ᵀ]ᵀ` of the
terminal-cost all-at-once system. -/
noncomputable def tcRHS₂ (n m : ℕ) (τ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yTarget : Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p ↦ if (p.1 : ℕ) + 1 = n then -(((1 + (τ : ℂ) • Kᴴ) *ᵥ yTarget) p.2) else 0
theorem tcRHS₂_def (n m : ℕ) (τ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) (yTarget : Fin m → ℂ) :
    tcRHS₂ n m τ K yTarget =
      fun p ↦ if (p.1 : ℕ) + 1 = n then -(((1 + (τ : ℂ) • Kᴴ) *ᵥ yTarget) p.2) else 0 := by rfl
@[simp, grind =] theorem tcRHS₂_apply (n m : ℕ) (τ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yTarget : Fin m → ℂ) (k : Fin n) (j : Fin m) :
    tcRHS₂ n m τ K yTarget (k, j) =
      if (k : ℕ) + 1 = n then -(((1 + (τ : ℂ) • Kᴴ) *ᵥ yTarget) j) else 0 := by rfl

/-- Time-slice formula for `((bottomRightE n ⊗ₖ M) *ᵥ v)` at `(k, j)`: vanishes for
`(k : ℕ) + 1 ≠ n` and applies `M` to the terminal slice `(k : ℕ) + 1 = n`. -/
theorem bottomRightE_kronecker_mulVec_apply {n m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin n × Fin m → ℂ) (k : Fin n) (j : Fin m) :
    ((bottomRightE n ⊗ₖ M) *ᵥ v) (k, j) =
      if (k : ℕ) + 1 = n then (M *ᵥ fun j' ↦ v (k, j')) j else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp [hk, Matrix.mulVec, dotProduct]
    · intro l _ hl
      have hln : (l : ℕ) + 1 ≠ n := fun h ↦ hl (Fin.ext (by omega))
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk, hln]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk]

/-- When `1 + (τ : ℂ) • Kᴴ` is invertible, the terminal row equation
`-(1 + τ Kᴴ) yLast + (1 + τ Kᴴ) lamLast = -(1 + τ Kᴴ) yTarget` enforces the exact discrete
terminal condition `lamLast = yLast - yTarget`. -/
theorem tcAAO_terminal_row_eq_iff {m : ℕ} {τ : ℝ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsUnit ((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ))
    (yLast lamLast yTarget : Fin m → ℂ) :
    -(((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ yLast) +
        (((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ lamLast) =
        -(((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ yTarget) ↔
      lamLast = yLast - yTarget := by
  let M : Matrix (Fin m) (Fin m) ℂ := 1 + (τ : ℂ) • Kᴴ
  have hM := M.isUnit_iff_isUnit_det.mp hK
  change -(M *ᵥ yLast) + M *ᵥ lamLast = -(M *ᵥ yTarget) ↔ lamLast = yLast - yTarget
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : M *ᵥ (lamLast - (yLast - yTarget)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      ext j; have hj := congrFun h j
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
      linear_combination hj
    have hinv := congrArg (M⁻¹ *ᵥ ·) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact sub_eq_zero.mp hinv
  · rw [h, Matrix.mulVec_sub]; abel

/-- **Step-by-step finite-difference equivalence for `tcAAO`**: for `1 ≤ n` (in particular for
`2 ≤ n`) and `IsUnit (1 + (τ : ℂ) • Kᴴ)`, solving
`tcAAO n m τ γ K *ᵥ Sum.elim y lam = Sum.elim (tcRHS₁ n m yInit) (tcRHS₂ n m τ K yTarget)` is
equivalent to the implicit-Euler state equations with `y_0 = yInit`, the interior implicit-Euler
adjoint equations `(lam_k - lam_{k+1}) + τ Kᴴ lam_k = 0` for `(k : ℕ) + 1 < n`, and the exact
terminal condition `lam_{n-1} = y_{n-1} - yTarget` enforced at row `n - 1`. -/
theorem tcAAO_mulVec_eq_rhs_iff {n m : ℕ} (hn : 1 ≤ n) (τ γ : ℝ)
    {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsUnit ((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ))
    (yInit yTarget : Fin m → ℂ) (y lam : Fin n × Fin m → ℂ) :
    tcAAO n m τ γ K *ᵥ Sum.elim y lam =
        Sum.elim (tcRHS₁ n m yInit) (tcRHS₂ n m τ K yTarget) ↔
      ((fun j ↦ y (⟨0, hn⟩, j)) - yInit + (τ : ℂ) • (K *ᵥ fun j ↦ y (⟨0, hn⟩, j)) +
        ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (⟨0, hn⟩, j)) = 0) ∧
      (∀ (k : Fin n) (hk : 0 < (k : ℕ)),
        ((fun j ↦ y (k, j)) - fun j ↦ y (⟨(k : ℕ) - 1, by omega⟩, j)) +
          (τ : ℂ) • (K *ᵥ fun j ↦ y (k, j)) +
          ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (k, j)) = 0) ∧
      (∀ (k : Fin n) (hk : (k : ℕ) + 1 < n),
        ((fun j ↦ lam (k, j)) - fun j ↦ lam (⟨(k : ℕ) + 1, hk⟩, j)) +
          (τ : ℂ) • (Kᴴ *ᵥ fun j ↦ lam (k, j)) = 0) ∧
      ((fun j ↦ lam (⟨n - 1, by omega⟩, j)) =
        (fun j ↦ y (⟨n - 1, by omega⟩, j)) - yTarget) := by
  have hraw : tcAAO n m τ γ K *ᵥ Sum.elim y lam =
        Sum.elim (tcRHS₁ n m yInit) (tcRHS₂ n m τ K yTarget) ↔
      (∀ k : Fin n, ((fun j ↦ y (k, j)) -
        if hk : (k : ℕ) = 0 then yInit else fun j ↦ y (⟨(k : ℕ) - 1, by omega⟩, j)) +
        (τ : ℂ) • (K *ᵥ fun j ↦ y (k, j)) +
        ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (k, j)) = 0) ∧
      (∀ k : Fin n, if hk : (k : ℕ) + 1 < n then
          ((fun j ↦ lam (k, j)) - fun j ↦ lam (⟨(k : ℕ) + 1, hk⟩, j)) +
            (τ : ℂ) • (Kᴴ *ᵥ fun j ↦ lam (k, j)) = 0
        else
          -(((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ fun j ↦ y (k, j)) +
            (((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ fun j ↦ lam (k, j)) =
            -(((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • Kᴴ) *ᵥ yTarget)) := by
    rw [tcAAO_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_eq_iff, funext_iff, Prod.forall, funext_iff, Prod.forall]
    refine and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun k ↦ ?_)
    · rw [funext_iff]; refine forall_congr' fun j ↦ ?_
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, implicitEulerB_kronecker_one_mulVec_apply,
        one_kronecker_mulVec_apply, tcRHS₁_apply]
      by_cases hk : (k : ℕ) = 0 <;> simp only [hk, ↓reduceDIte, ↓reduceIte]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · by_cases hk : (k : ℕ) + 1 < n
      · have hkn : (k : ℕ) + 1 ≠ n := by omega
        simp only [hk, ↓reduceDIte]; rw [funext_iff]; refine forall_congr' fun j ↦ ?_
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          bottomRightE_kronecker_mulVec_apply, transpose_implicitEulerB_kronecker_one_mulVec_apply,
          one_kronecker_mulVec_apply, tcRHS₂_apply, hk, hkn, ↓reduceDIte, ↓reduceIte]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      · have hkn : (k : ℕ) + 1 = n := by have := k.isLt; omega
        simp only [hk, ↓reduceDIte]; rw [funext_iff]; refine forall_congr' fun j ↦ ?_
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
          bottomRightE_kronecker_mulVec_apply, transpose_implicitEulerB_kronecker_one_mulVec_apply,
          one_kronecker_mulVec_apply, tcRHS₂_apply, hkn, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hraw, ← tcAAO_terminal_row_eq_iff hK]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by simpa using h₁ ⟨0, hn⟩, fun k hk ↦ by simpa [hk.ne'] using h₁ k,
    fun k hk ↦ by simpa [hk] using h₂ k,
    by simpa [show ¬(n - 1 + 1 < n) by omega] using h₂ ⟨n - 1, by omega⟩⟩,
    fun ⟨h0, hk₁, hk₂, hlast⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · by_cases hk0 : (k : ℕ) = 0
    · rwa [show k = ⟨0, hn⟩ from Fin.ext hk0]
    · simpa [hk0] using hk₁ k (Nat.pos_of_ne_zero hk0)
  · by_cases hkn : (k : ℕ) + 1 < n
    · simpa [hkn] using hk₂ k hkn
    · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; have := k.isLt; omega)]
      simpa [show ¬(n - 1 + 1 < n) by omega] using hlast

/-! ### Section 3: Block-triangular preconditioner and Algorithm 3.1 two-phase FFT solve -/

/-- Upper block-triangular alpha-circulant ParaDiag preconditioner `P(α)` for the terminal-cost
problem. -/
noncomputable def tcPrecond (n m : ℕ) (τ γ : ℝ) (α : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (alphaCirculantC n α ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1) 0
    ((alphaCirculantC n α)ᴴ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem tcPrecond_def (n m : ℕ) (τ γ : ℝ) (α : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    tcPrecond n m τ γ α K = Matrix.fromBlocks
      (alphaCirculantC n α ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1) 0
      ((alphaCirculantC n α)ᴴ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl

/-- Decoupled `m × m` state frequency block `d_l(r) I_m + τ K` at frequency `l : Fin n` for the
state phase of the two-phase radial DFT solve. -/
noncomputable def tcStateFreqBlock (n m : ℕ) (τ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  alphaCirculantEigvals n r l • 1 + (τ : ℂ) • K
theorem tcStateFreqBlock_def (n m : ℕ) (τ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n) : tcStateFreqBlock n m τ r K l = alphaCirculantEigvals n r l • 1 + (τ : ℂ) • K := by
  rfl

/-- Decoupled `m × m` adjoint frequency block `star (d_l(r)) I_m + τ Kᴴ` at frequency `l : Fin n`
for the adjoint phase of the two-phase radial DFT solve. -/
noncomputable def tcAdjointFreqBlock (n m : ℕ) (τ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  star (alphaCirculantEigvals n r l) • 1 + (τ : ℂ) • Kᴴ
theorem tcAdjointFreqBlock_def (n m : ℕ) (τ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n) :
    tcAdjointFreqBlock n m τ r K l = star (alphaCirculantEigvals n r l) • 1 + (τ : ℂ) • Kᴴ := by
  rfl

/-- The adjoint frequency block is the conjugate transpose of the state frequency block. -/
@[simp] theorem conjTranspose_tcStateFreqBlock (n m : ℕ) (τ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (l : Fin n) :
    (tcStateFreqBlock n m τ r K l)ᴴ = tcAdjointFreqBlock n m τ r K l := by
  rw [tcStateFreqBlock_def, tcAdjointFreqBlock_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 2; rw [RCLike.star_def, Complex.conj_ofReal]

/-- Separate radial DFT block-diagonalization of the top-left state block
`C(α) ⊗ I_m + τ (I_n ⊗ K)` via `gammaDiag n r` for any `r ≠ 0` with `r ^ n = α`. -/
theorem tcStateBlock_diagonalization {n m : ℕ} [NeZero n] {τ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ) :
    alphaCirculantC n α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
      (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K) =
      (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        Matrix.blockDiagLeft (tcStateFreqBlock n m τ r K) *
        ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hblk : Matrix.blockDiagLeft (tcStateFreqBlock n m τ r K) =
      Matrix.diagonal (alphaCirculantEigvals n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
        (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K) := by
    rw [show tcStateFreqBlock n m τ r K = fun l ↦ alphaCirculantEigvals n r l • 1 + (τ : ℂ) • K
      from funext (tcStateFreqBlock_def n m τ r K), Matrix.blockDiagLeft_add,
      ← Matrix.diagonal_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_smul,
      ← Matrix.one_kronecker_eq_blockDiagLeft]
  rw [hblk]; exact kronecker_pencil_conj_eq (alphaCirculantC_diagonalization hr hα)
    (posDFTMatrix_mul_gammaDiag_left_inv hr) τ K

/-- Separate radial DFT block-diagonalization of the bottom-right adjoint block
`C(α)ᴴ ⊗ I_m + τ (I_n ⊗ Kᴴ)` via `((gammaDiag n r)⁻¹)ᴴ` for any `r ≠ 0` with `r ^ n = α`
(without any unit-modulus assumption on `α` or `r`). -/
theorem tcAdjointBlock_diagonalization {n m : ℕ} [NeZero n] {τ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ) :
    (alphaCirculantC n α)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
      (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Kᴴ) =
      (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        Matrix.blockDiagLeft (tcAdjointFreqBlock n m τ r K) *
        ((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hadj_inv : ((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) *
      (Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.posDFTMatrix n)ᴴ,
      Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul, ← Matrix.conjTranspose_mul,
      Matrix.nonsing_inv_mul _ ((gammaDiag n r).isUnit_iff_isUnit_det.mp (isUnit_gammaDiag hr)),
      Matrix.conjTranspose_one]
  have hblk : Matrix.blockDiagLeft (tcAdjointFreqBlock n m τ r K) =
      Matrix.diagonal (fun l ↦ star (alphaCirculantEigvals n r l)) ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ) +
        (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Kᴴ) := by
    rw [show tcAdjointFreqBlock n m τ r K =
        fun l ↦ star (alphaCirculantEigvals n r l) • 1 + (τ : ℂ) • Kᴴ
      from funext (tcAdjointFreqBlock_def n m τ r K), Matrix.blockDiagLeft_add,
      ← Matrix.diagonal_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_smul,
      ← Matrix.one_kronecker_eq_blockDiagLeft]
  rw [hblk]
  exact kronecker_pencil_conj_eq (alphaCirculantC_conjTranspose_diagonalization_gen hr hα)
    hadj_inv τ Kᴴ

/-- First (adjoint) phase of the two-phase radial DFT solve: computes the adjoint component
`z = ((Γ_rᴴ F_nᴴ) ⊗ I_m) diag(d_l^*(r) I_m + τ Kᴴ)⁻¹ ((F_n Γ_r⁻ᴴ) ⊗ I_m) w`. -/
noncomputable def tcPhase1AdjointSolve (n m : ℕ) (τ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (w : Fin n × Fin m → ℂ) : Fin n × Fin m → ℂ :=
  (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
    (Matrix.blockDiagLeft (fun l ↦ (tcAdjointFreqBlock n m τ r K l)⁻¹) *ᵥ
      (((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w))
theorem tcPhase1AdjointSolve_def (n m : ℕ) (τ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (w : Fin n × Fin m → ℂ) :
    tcPhase1AdjointSolve n m τ r K w =
      (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
        (Matrix.blockDiagLeft (fun l ↦ (tcAdjointFreqBlock n m τ r K l)⁻¹) *ᵥ
          (((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ
            (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w)) := by rfl

/-- Second (state) phase of the two-phase radial DFT solve: given `v` and the adjoint output `z`,
forms `r₁ = v - (τ / γ) • z` and solves the state block in parallel via `F_n Γ_r`. -/
noncomputable def tcPhase2StateSolve (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v z : Fin n × Fin m → ℂ) : Fin n × Fin m → ℂ :=
  (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
    (Matrix.blockDiagLeft (fun l ↦ (tcStateFreqBlock n m τ r K l)⁻¹) *ᵥ
      (((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
        (v - ((τ / γ : ℝ) : ℂ) • z)))
theorem tcPhase2StateSolve_def (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v z : Fin n × Fin m → ℂ) :
    tcPhase2StateSolve n m τ γ r K v z =
      (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
        (Matrix.blockDiagLeft (fun l ↦ (tcStateFreqBlock n m τ r K l)⁻¹) *ᵥ
          (((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
            (v - ((τ / γ : ℝ) : ℂ) • z))) := by rfl

private lemma conj_blockDiagLeft_inv {n m : ℕ} {Q R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hQR : Q * R = 1) {B : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ l : Fin n, IsUnit (B l)) :
    (Q * Matrix.blockDiagLeft B * R)⁻¹ = Q * Matrix.blockDiagLeft (fun l ↦ (B l)⁻¹) * R :=
  Matrix.inv_eq_right_inv <| by
    have hRQ : R * Q = 1 := mul_eq_one_comm.mp hQR
    have hmid : R * (Q * (Matrix.blockDiagLeft (fun l ↦ (B l)⁻¹) * R)) =
        Matrix.blockDiagLeft (fun l ↦ (B l)⁻¹) * R := by
      rw [← Matrix.mul_assoc R Q, hRQ, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [hmid, ← Matrix.mul_assoc (Matrix.blockDiagLeft B), ← Matrix.inv_blockDiagLeft hB,
      Matrix.mul_nonsing_inv _ ((Matrix.blockDiagLeft B).isUnit_iff_isUnit_det.mp
        ((Matrix.isUnit_blockDiagLeft_iff B).mpr hB)), Matrix.one_mul, hQR]

/-- For `n ≠ 0` and `r ≠ 0` with `r ^ n = α` (without requiring `‖α‖ = 1`), the terminal-cost
preconditioner `tcPrecond n m τ γ α K` is invertible if and only if every `m × m` frequency block
`tcStateFreqBlock n m τ r K l` is invertible. -/
theorem isUnit_tcPrecond_iff_forall_freqBlock {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ) :
    IsUnit (tcPrecond n m τ γ α K) ↔ ∀ l : Fin n, IsUnit (tcStateFreqBlock n m τ r K l) := by
  let P₁₁ := alphaCirculantC n α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K)
  let P₂₂ := (alphaCirculantC n α)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Kᴴ)
  have hconj : P₂₂ = P₁₁ᴴ := by
    simp only [P₁₁, P₂₂, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, RCLike.star_def,
      Complex.conj_ofReal]
  have hP₁₁_iff : IsUnit P₁₁ ↔ ∀ l : Fin n, IsUnit (tcStateFreqBlock n m τ r K l) := by
    let Q := ((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    let R := (Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    have hQR : Q * R = 1 := by
      rw [← Matrix.mul_kronecker_mul, posDFTMatrix_mul_gammaDiag_left_inv hr, Matrix.mul_one,
        Matrix.one_kronecker_one]
    obtain ⟨hQ, hR⟩ := isUnit_of_mul_eq_one_pair hQR
    change IsUnit (alphaCirculantC n α ⊗ₖ _ + _) ↔ _; rw [tcStateBlock_diagonalization hr hα K]
    change IsUnit (Q * Matrix.blockDiagLeft (tcStateFreqBlock n m τ r K) * R) ↔ _
    rw [IsUnit.mul_iff, and_iff_left hR, IsUnit.mul_iff, and_iff_right hQ,
      Matrix.isUnit_blockDiagLeft_iff]
  rw [tcPrecond_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]
  change IsUnit P₁₁ ∧ IsUnit P₂₂ ↔ _
  rw [hconj, Matrix.isUnit_conjTranspose, and_self, hP₁₁_iff]

/-- **Block-triangular inverse formula for `tcPrecond`** (valid for any `r ≠ 0` with `r ^ n = α`,
without requiring `‖α‖ = 1`), expressing `(tcPrecond n m τ γ α K)⁻¹` via the separate radial DFT
inverses of `C(α) ⊗ I + τ (I ⊗ K)` and `C(α)ᴴ ⊗ I + τ (I ⊗ Kᴴ)`. -/
theorem tcPrecond_inv_eq {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (tcStateFreqBlock n m τ r K l)) :
    (tcPrecond n m τ γ α K)⁻¹ =
      let S_inv :=
        (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
          Matrix.blockDiagLeft (fun l ↦ (tcStateFreqBlock n m τ r K l)⁻¹) *
          ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
      let A_inv :=
        (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
          Matrix.blockDiagLeft (fun l ↦ (tcAdjointFreqBlock n m τ r K l)⁻¹) *
          ((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
      Matrix.fromBlocks S_inv ((-((τ / γ : ℝ) : ℂ)) • (S_inv * A_inv)) 0 A_inv := by
  let S_inv := (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    Matrix.blockDiagLeft (fun l ↦ (tcStateFreqBlock n m τ r K l)⁻¹) *
    ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
  let A_inv := (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    Matrix.blockDiagLeft (fun l ↦ (tcAdjointFreqBlock n m τ r K l)⁻¹) *
    ((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
  change (tcPrecond n m τ γ α K)⁻¹ =
    Matrix.fromBlocks S_inv ((-((τ / γ : ℝ) : ℂ)) • (S_inv * A_inv)) 0 A_inv
  let P₁₁ := alphaCirculantC n α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K)
  let P₂₂ := (alphaCirculantC n α)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Kᴴ)
  have hQR₁ : (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, posDFTMatrix_mul_gammaDiag_left_inv hr, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hQR₂ : (((gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.posDFTMatrix n)ᴴ,
      Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul, ← Matrix.conjTranspose_mul,
      Matrix.nonsing_inv_mul _ ((gammaDiag n r).isUnit_iff_isUnit_det.mp (isUnit_gammaDiag hr)),
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  have hadj_blk (l : Fin n) : IsUnit (tcAdjointFreqBlock n m τ r K l) := by
    rw [← conjTranspose_tcStateFreqBlock]; exact (hblk l).star
  have hS : P₁₁⁻¹ = S_inv := by
    change (alphaCirculantC n α ⊗ₖ _ + _)⁻¹ = _; rw [tcStateBlock_diagonalization hr hα K]
    exact conj_blockDiagLeft_inv hQR₁ hblk
  have hA : P₂₂⁻¹ = A_inv := by
    change ((alphaCirculantC n α)ᴴ ⊗ₖ _ + _)⁻¹ = _; rw [tcAdjointBlock_diagonalization hr hα K]
    exact conj_blockDiagLeft_inv hQR₂ hadj_blk
  rw [← hS, ← hA]
  have hPunit : IsUnit (tcPrecond n m τ γ α K) :=
    (isUnit_tcPrecond_iff_forall_freqBlock hr hα K).mpr hblk
  rw [tcPrecond_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    at hPunit
  refine Matrix.inv_eq_right_inv ?_; rw [tcPrecond_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, P₁₁, P₂₂]
  rw [Matrix.mul_nonsing_inv _ hPunit.1, Matrix.mul_nonsing_inv _ hPunit.2, Matrix.mul_smul,
    ← Matrix.mul_assoc P₁₁ P₁₁⁻¹ P₂₂⁻¹, Matrix.mul_nonsing_inv _ hPunit.1, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul, neg_smul, neg_add_cancel, Matrix.fromBlocks_one]

/-- **Two-phase radial DFT vector inversion theorem**: for `n ≠ 0`, `r ≠ 0` with `r ^ n = α`, and
invertible frequency blocks `tcStateFreqBlock n m τ r K l` (without requiring `‖α‖ = 1`), applying
`(tcPrecond n m τ γ α K)⁻¹` to `Sum.elim v w` computes `z = tcPhase1AdjointSolve ... w` followed by
`x = tcPhase2StateSolve ... v z`. -/
theorem tcPrecond_inv_mulVec_eq {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (tcStateFreqBlock n m τ r K l))
    (v w : Fin n × Fin m → ℂ) :
    (tcPrecond n m τ γ α K)⁻¹ *ᵥ Sum.elim v w =
      Sum.elim (tcPhase2StateSolve n m τ γ r K v (tcPhase1AdjointSolve n m τ r K w))
        (tcPhase1AdjointSolve n m τ r K w) := by
  rw [tcPrecond_inv_eq hr hα K hblk]; dsimp only
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Matrix.zero_mulVec, zero_add, tcPhase2StateSolve_def, tcPhase1AdjointSolve_def,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, neg_smul, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- Exact linear-system equivalence for the two-phase terminal-cost preconditioner solve
without any unit-modulus assumption on `α`. -/
theorem tcPrecond_mulVec_eq_iff {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (tcStateFreqBlock n m τ r K l))
    (x z v w : Fin n × Fin m → ℂ) :
    tcPrecond n m τ γ α K *ᵥ Sum.elim x z = Sum.elim v w ↔
      z = tcPhase1AdjointSolve n m τ r K w ∧ x = tcPhase2StateSolve n m τ γ r K v z := by
  have hP := ((tcPrecond n m τ γ α K).isUnit_iff_isUnit_det).mp
    ((isUnit_tcPrecond_iff_forall_freqBlock hr hα K).mpr hblk)
  refine ⟨fun h ↦ ?_, fun ⟨hz, hx⟩ ↦ ?_⟩
  · have hinv := congrArg ((tcPrecond n m τ γ α K)⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec,
      tcPrecond_inv_mulVec_eq hr hα K hblk, Sum.elim_eq_iff] at hinv
    exact ⟨hinv.2, hinv.1.trans (by rw [← hinv.2])⟩
  · subst hz; subst hx
    rw [← tcPrecond_inv_mulVec_eq hr hα K hblk, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec]

/-! ### Section 4: Unitary spatial-mode reduction for self-adjoint `K` (Section 3.2) -/

/-- Scalar `2n × 2n` complex terminal-cost preconditioner block `P_σ(α)` associated with spatial
parameters `φ = (1 + τ σ)⁻¹` and `ψ = (τ / γ) (1 + τ σ)⁻¹`. -/
noncomputable def tcScalarPrecond (n : ℕ) (α φ ψ : ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - φ • Matrix.twistedShift n α) (ψ • 1)
    0 (1 - φ • (Matrix.twistedShift n α)ᵀ)
theorem tcScalarPrecond_def (n : ℕ) (α φ ψ : ℂ) :
    tcScalarPrecond n α φ ψ = Matrix.fromBlocks (1 - φ • Matrix.twistedShift n α) (ψ • 1)
      0 (1 - φ • (Matrix.twistedShift n α)ᵀ) := by rfl
@[simp, grind =] theorem tcScalarPrecond_inl_inl (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    tcScalarPrecond n α φ ψ (Sum.inl i) (Sum.inl j) =
      (1 - φ • Matrix.twistedShift n α) i j := by rfl
@[simp, grind =] theorem tcScalarPrecond_inl_inr (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    tcScalarPrecond n α φ ψ (Sum.inl i) (Sum.inr j) =
      (ψ • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem tcScalarPrecond_inr_inl (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    tcScalarPrecond n α φ ψ (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem tcScalarPrecond_inr_inr (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    tcScalarPrecond n α φ ψ (Sum.inr i) (Sum.inr j) =
      (1 - φ • (Matrix.twistedShift n α)ᵀ) i j := by rfl

/-- Scalar `2n × 2n` complex terminal-cost all-at-once mode block `A_σ` over `ℂ` associated with
spatial parameters `φ = (1 + τ σ)⁻¹` and `ψ = (τ / γ) (1 + τ σ)⁻¹` (named `tcScalarComplexAAO` to
pair over `ℂ` with the real matrix `tcScalarAAO` in `TerminalCostEigenvalues`). -/
noncomputable def tcScalarComplexAAO (n : ℕ) (φ ψ : ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1)
    (-bottomRightE n) (1 - φ • (Matrix.subdiagShift n)ᵀ)
theorem tcScalarComplexAAO_def (n : ℕ) (φ ψ : ℂ) :
    tcScalarComplexAAO n φ ψ = Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1)
      (-bottomRightE n) (1 - φ • (Matrix.subdiagShift n)ᵀ) := by rfl
@[simp, grind =] theorem tcScalarComplexAAO_inl_inl (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    tcScalarComplexAAO n φ ψ (Sum.inl i) (Sum.inl j) =
      (1 - φ • (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem tcScalarComplexAAO_inl_inr (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    tcScalarComplexAAO n φ ψ (Sum.inl i) (Sum.inr j) =
      (ψ • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem tcScalarComplexAAO_inr_inl (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    tcScalarComplexAAO n φ ψ (Sum.inr i) (Sum.inl j) = (-bottomRightE n) i j := by rfl
@[simp, grind =] theorem tcScalarComplexAAO_inr_inr (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    tcScalarComplexAAO n φ ψ (Sum.inr i) (Sum.inr j) =
      (1 - φ • (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℂ)ᵀ) i j := by rfl

/-- Identity-plus-perturbation decomposition `P_σ(α)⁻¹ A_σ = I + P_σ(α)⁻¹ R_σ` for an invertible
scalar terminal-cost preconditioner block. -/
theorem tcScalarPrecond_inv_mul_eq_one_add {n : ℕ} {α φ ψ : ℂ}
    (hP : IsUnit (tcScalarPrecond n α φ ψ)) :
    (tcScalarPrecond n α φ ψ)⁻¹ * tcScalarComplexAAO n φ ψ =
      1 + (tcScalarPrecond n α φ ψ)⁻¹ * (tcScalarComplexAAO n φ ψ - tcScalarPrecond n α φ ψ) := by
  rw [Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ ((tcScalarPrecond n α φ ψ).isUnit_iff_isUnit_det.mp hP),
    add_sub_cancel]

private lemma reindex_conj_tcPrecond_ofReal_eq {n m : ℕ} {τ γ : ℝ} (α : ℝ)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * tcPrecond n m τ γ (α : ℂ) K * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦ ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) •
        tcScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := by
  have hform : tcPrecond n m τ γ (α : ℂ) K = Matrix.fromBlocks
      (alphaCirculantC n (α : ℂ) ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K)
      ((((τ / γ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ 1 + 0 ⊗ₖ K)
      (0 ⊗ₖ 1 + 0 ⊗ₖ K)
      ((alphaCirculantC n (α : ℂ))ᵀ ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K) := by
    rw [tcPrecond_def, hK.eq, conjTranspose_alphaCirculantC_ofReal]
    simp only [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.zero_kronecker, add_zero]
  rw [hform, reindex_spatialModeUnitary_conj_kronecker hK]
  refine congrArg Matrix.blockDiagLeft (funext fun j ↦ ?_)
  have hdj : (1 : ℂ) + (τ : ℂ) * (hK.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hd j
  have hψ : ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) *
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ) = ((τ / γ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]; push_cast; linear_combination ((τ : ℂ) / (γ : ℂ)) * mul_inv_cancel₀ hdj
  rw [tcScalarPrecond_def, Matrix.fromBlocks_smul]
  congr 1
  · rw [alphaCirculantC_def]; exact mode_shift_smul_eq (hd j) _
  · rw [smul_zero, add_zero, smul_smul, hψ]
  · simp
  · rw [alphaCirculantC_def, Matrix.transpose_sub, Matrix.transpose_one]
    exact mode_shift_smul_eq (hd j) _

private lemma reindex_conj_tcAAO_eq {n m : ℕ} {τ γ : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * tcAAO n m τ γ K * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦ ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) •
        tcScalarComplexAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := by
  have hform : tcAAO n m τ γ K = Matrix.fromBlocks
      (implicitEulerB n ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K)
      ((((τ / γ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ 1 + 0 ⊗ₖ K)
      ((-bottomRightE n) ⊗ₖ 1 + ((-(τ : ℂ)) • bottomRightE n) ⊗ₖ K)
      ((implicitEulerB n)ᵀ ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K) := by
    rw [tcAAO_def, hK.eq]; congr 1
    · simp only [Matrix.smul_kronecker]
    · simp only [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.zero_kronecker, add_zero]
    · ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul]; ring
    · simp only [Matrix.smul_kronecker]
  rw [hform, reindex_spatialModeUnitary_conj_kronecker hK]
  refine congrArg Matrix.blockDiagLeft (funext fun j ↦ ?_)
  have hdj : (1 : ℂ) + (τ : ℂ) * (hK.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hd j
  have hψ : ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) *
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ) = ((τ / γ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]; push_cast; linear_combination ((τ : ℂ) / (γ : ℂ)) * mul_inv_cancel₀ hdj
  rw [tcScalarComplexAAO_def, Matrix.fromBlocks_smul]
  congr 1
  · rw [implicitEulerB_def]; exact mode_shift_smul_eq (hd j) _
  · rw [smul_zero, add_zero, smul_smul, hψ]
  · ext a b; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  · rw [implicitEulerB_def, Matrix.transpose_sub, Matrix.transpose_one]
    exact mode_shift_smul_eq (hd j) _

/-- When `K` is Hermitian, `α ∈ ℝ`, `1 + τ * hK.eigenvalues j ≠ 0` for all `j`, and every scalar
block `tcScalarPrecond n α (φ j) (ψ j)` is invertible, the full terminal-cost preconditioner
`tcPrecond n m τ γ α K` is invertible. -/
theorem isUnit_tcPrecond_of_isHermitian {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (tcScalarPrecond n (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    IsUnit (tcPrecond n m τ γ (α : ℂ) K) := by
  have hblk : IsUnit (Matrix.blockDiagLeft (fun j : Fin m ↦
      ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) • tcScalarPrecond n (α : ℂ)
        ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :=
    (Matrix.isUnit_blockDiagLeft_iff _).mpr fun j ↦
      isUnit_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr (hd j)) (hP j)
  rw [← reindex_conj_tcPrecond_ofReal_eq α hK hd, Matrix.reindex_apply,
    Matrix.isUnit_submatrix_equiv] at hblk
  have hU := isUnit_spatialModeUnitary n hK
  have hU' : IsUnit (spatialModeUnitary n hK)ᴴ := by
    rw [← inv_spatialModeUnitary]; exact Matrix.isUnit_nonsing_inv_iff.mpr hU
  rwa [IsUnit.mul_iff, and_iff_left hU, IsUnit.mul_iff, and_iff_right hU'] at hblk

/-- **Unitary spatial-mode block-diagonalization (terminal cost)**: for Hermitian `K` and real `α`,
conjugating `(tcPrecond n m τ γ α K)⁻¹ * tcAAO n m τ γ K` by `spatialModeUnitary n hK` and
reindexing by `modeIndexEquiv n m` yields `Matrix.blockDiagLeft` of the scalar preconditioned mode
blocks `(P_{σ_j}(α))⁻¹ A_{σ_j}`. -/
theorem reindex_conj_tcPrecond_inv_mul_eq_blockDiagLeft {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (tcScalarPrecond n (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ *
        ((tcPrecond n m τ γ (α : ℂ) K)⁻¹ * tcAAO n m τ γ K) *
        spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦
        (tcScalarPrecond n (α : ℂ)
          ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
        tcScalarComplexAAO n
          ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) :=
  reindex_conj_inv_mul_eq_blockDiagLeft hK
    (fun j ↦ Complex.ofReal_ne_zero.mpr (hd j)) hP
    (reindex_conj_tcPrecond_ofReal_eq α hK hd)
    (reindex_conj_tcAAO_eq hK hd)

/-- **Spectral union theorem (terminal cost)**: for Hermitian `K` and real `α`, the spectrum of
`(tcPrecond n m τ γ α K)⁻¹ * tcAAO n m τ γ K` over `ℂ` is the union over `j : Fin m` of the
spectra of the scalar `2n × 2n` terminal-cost mode matrices. -/
theorem spectrum_tcPrecond_inv_mul_eq_iUnion {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (tcScalarPrecond n (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    spectrum ℂ ((tcPrecond n m τ γ (α : ℂ) K)⁻¹ * tcAAO n m τ γ K) =
      ⋃ j : Fin m, spectrum ℂ ((tcScalarPrecond n (α : ℂ)
        ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
        tcScalarComplexAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) :=
  spectrum_eq_of_reindex_conj_eq_blockDiagLeft
    (spatialModeUnitary_conjTranspose_mul_self n hK) (modeIndexEquiv n m) _
    (reindex_conj_tcPrecond_inv_mul_eq_blockDiagLeft hK hd hP)

/-- **Full diagonalizability lift (terminal cost)**: if each `2n × 2n` scalar mode matrix
`(P_{σ_j}(α))⁻¹ A_{σ_j}` is diagonalizable over `ℂ` with eigenvalues in `S`, then the full
preconditioned operator `(tcPrecond n m τ γ α K)⁻¹ * tcAAO n m τ γ K` is diagonalizable over `ℂ`
with all eigenvalues in `S`. -/
theorem exists_diagonalization_tcPrecond_inv_mul {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (tcScalarPrecond n (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)))
    {S : Set ℂ}
    (hdiag : ∀ j : Fin m, ∃ (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (d : Fin n ⊕ Fin n → ℂ), IsUnit V ∧
      (tcScalarPrecond n (α : ℂ)
        ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
      tcScalarComplexAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ) =
      V * Matrix.diagonal d * V⁻¹ ∧ ∀ x, d x ∈ S) :
    ∃ (V : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ)
      (d : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℂ), IsUnit V ∧
      (tcPrecond n m τ γ (α : ℂ) K)⁻¹ * tcAAO n m τ γ K =
        V * Matrix.diagonal d * V⁻¹ ∧ ∀ i, d i ∈ S :=
  exists_diagonalization_of_reindex_conj_eq_blockDiagLeft
    (spatialModeUnitary_conjTranspose_mul_self n hK) (modeIndexEquiv n m) _
    (reindex_conj_tcPrecond_inv_mul_eq_blockDiagLeft hK hd hP) hdiag

end Papers.arxiv_2302_06406
