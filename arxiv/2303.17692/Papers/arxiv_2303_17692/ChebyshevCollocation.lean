module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.MonotonicInterface
public import PaperLib.NumericalAnalysis.Approximation.SpectralDifferentiation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chebyshev–Gauss–Lobatto Spectral Pipe Discretization (Appendix B)

Formalization of Appendix B (`arXiv:2303.17692`, ): the
Chebyshev–Gauss–Lobatto collocation ODE system `\eqref{eq:cheb1}`–`\eqref{eq:cheb2}` via
`Polynomial.Chebyshev.lobattoDiffMatrix`, exact polynomial pressure-gradient reproduction, a
transient moving-flow witness at $N = 1$, a quadratic momentum witness at $N = 2$, and an erratum
witness for the sum/product upper limit on lines 765–766.

## Main declarations

- `IsChebyshevPipeODE`, `chebyshevPipe_momentum_poly_exact`,
  `exists_isChebyshevPipeODE_movingFlow`, `chebyshevPipe_quadratic_momentum_witness`,
  `lines765_766_upper_bound_typo_witness`.

## Source correspondence

- `main.tex` (, –
  ).

## Formalization Notes

- Lines 765–766 write the sum and product upper bound as `^n` (bound variable) instead of `^N`;
  `Polynomial.Chebyshev.lobattoDiffMatrix` sums over `Fin (N + 1)`, and
  `lines765_766_upper_bound_typo_witness` verifies the $N = 2$, $j = 1$ discrepancy.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix Polynomial

namespace Papers.arxiv_2303_17692

/-! ### 5. Chebyshev Spectral Differentiation (Appendix B) -/

section ChebyshevCollocation

/-- Chebyshev–Gauss–Lobatto spectral ODE discretization `\eqref{eq:cheb1}`–`\eqref{eq:cheb2}` on
$[0, T]$ with Dirichlet inlet density $\bm{\rho}_0^{(m)}(t) = \bm{s}_0^{(m)}(t)$ and outlet
mass flux $\bm{\varphi}_N(t) = \bm{w}_N(t) / \chi$. -/
def IsChebyshevPipeODE (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (N : ℕ) (T : ℝ)
    (s₀ : Fin 2 → ℝ → ℝ) (wOut : ℝ → ℝ)
    (ρ : Fin 2 → ℝ → Fin (N + 1) → ℝ) (φ : ℝ → Fin (N + 1) → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1), 0 < ρ 0 t i + ρ 1 t i) ∧
    (∀ t ∈ Icc 0 T, ∀ m : Fin 2, ρ m t 0 = s₀ m t) ∧
    (∀ t ∈ Icc 0 T, φ t (Fin.last N) = wOut t / pipe.crossSectionArea) ∧
    (∀ t ∈ Icc 0 T, ∀ m : Fin 2, ∃ ρDeriv : Fin (N + 1) → ℝ,
      (∀ i : Fin (N + 1), HasDerivAt (fun τ ↦ ρ m τ i) (ρDeriv i) t) ∧
      (∀ i : Fin (N + 1), 0 < i.val →
        ρDeriv i + (Polynomial.Chebyshev.lobattoDiffMatrix N pipe.length *ᵥ
          (fun k ↦ (ρ m t k / (ρ 0 t k + ρ 1 t k)) * φ t k)) i = 0)) ∧
    (∀ t ∈ Icc 0 T,
      Polynomial.Chebyshev.lobattoDiffMatrix N pipe.length *ᵥ
          (fun k ↦ daltonPressure w.sigma1 w.sigma2 (ρ 0 t k) (ρ 1 t k)) =
        fun i ↦ -(pipe.friction / (2 * pipe.diameter)) *
          (φ t i * |φ t i| / (ρ 0 t i + ρ 1 t i)))

/-- **Exact polynomial pressure-gradient identity** under `Polynomial.Chebyshev.lobattoDiffMatrix`:
when the nodal Dalton pressure interpolates a polynomial $P$ of degree $\le N$, spectral
differentiation reproduces $P'$ exactly at all $N + 1$ Lobatto nodes. -/
theorem chebyshevPipe_momentum_poly_exact (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (N : ℕ)
    {P : ℝ[X]} (hP : P.natDegree ≤ N) (ρ₀ ρ₁ : Fin (N + 1) → ℝ)
    (hinterp : ∀ k : Fin (N + 1),
      daltonPressure w.sigma1 w.sigma2 (ρ₀ k) (ρ₁ k) =
        P.eval (Polynomial.Chebyshev.lobattoIntervalNode N pipe.length k))
    (i : Fin (N + 1)) :
    (Polynomial.Chebyshev.lobattoDiffMatrix N pipe.length *ᵥ
        (fun k ↦ daltonPressure w.sigma1 w.sigma2 (ρ₀ k) (ρ₁ k))) i =
      (Polynomial.derivative P).eval
        (Polynomial.Chebyshev.lobattoIntervalNode N pipe.length i) := by
  rw [show (fun k ↦ daltonPressure w.sigma1 w.sigma2 (ρ₀ k) (ρ₁ k)) =
      fun k ↦ P.eval (Polynomial.Chebyshev.lobattoIntervalNode N pipe.length k) from
    funext hinterp]
  exact Polynomial.Chebyshev.lobattoDiffMatrix_mulVec_eval pipe.length_pos hP i

private lemma lobattoDiffMatrix_one_mulVec (l : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (Polynomial.Chebyshev.lobattoDiffMatrix 1 l *ᵥ v) i = (v 1 - v 0) / l := by
  have hx0 := Polynomial.Chebyshev.lobattoIntervalNode_zero 1 l
  have hx1 : Polynomial.Chebyshev.lobattoIntervalNode 1 l 1 = l :=
    Polynomial.Chebyshev.lobattoIntervalNode_last (N := 1) one_pos l
  rw [Polynomial.Chebyshev.lobattoDiffMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change Lagrange.diffMatrix (Polynomial.Chebyshev.lobattoIntervalNode 1 l) 0 0 * v 0 +
      Lagrange.diffMatrix (Polynomial.Chebyshev.lobattoIntervalNode 1 l) 0 1 * v 1 = _
    rw [Lagrange.diffMatrix_diag, Lagrange.diffMatrix_offDiag _ (by decide)]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he10 : ((Finset.univ : Finset (Fin 2)).erase 1).erase 0 = ∅ := by decide
    rw [he0, Finset.sum_singleton, he10, Finset.prod_empty, mul_one, hx0, hx1]; ring
  · change Lagrange.diffMatrix (Polynomial.Chebyshev.lobattoIntervalNode 1 l) 1 0 * v 0 +
      Lagrange.diffMatrix (Polynomial.Chebyshev.lobattoIntervalNode 1 l) 1 1 * v 1 = _
    rw [Lagrange.diffMatrix_offDiag _ (by decide), Lagrange.diffMatrix_diag]
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have he01 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
    rw [he1, Finset.sum_singleton, he01, Finset.prod_empty, mul_one, hx0, hx1]; ring

/-- Concrete **transient moving-flow witness** for `IsChebyshevPipeODE` at $N = 1$ on `miGasPipe`
with $\rho_1(t) = e^{\gamma t}$, $\rho_0(t) = 4 e^{\gamma t}$, $\eta = (49/50, 1/50)$, and
$\varphi > 0$ everywhere. -/
theorem exists_isChebyshevPipeODE_movingFlow :
    ∃ (s₀ : Fin 2 → ℝ → ℝ) (wOut : ℝ → ℝ) (ρ : Fin 2 → ℝ → Fin 2 → ℝ) (φ : ℝ → Fin 2 → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 10, ∀ i : Fin 2, 0 < φ t i) ∧
      (∀ t ∈ Icc (0 : ℝ) 10, 0 < wOut t) ∧
      IsChebyshevPipeODE miGasPipe hydrogenMethaneWaveSpeeds 1 10 s₀ wOut ρ φ := by
  let η : Fin 2 → ℝ := ![49 / 50, 1 / 50]
  let S : ℝ := mixtureWaveSpeedSq hydrogenMethaneWaveSpeeds.sigma1
    hydrogenMethaneWaveSpeeds.sigma2 (η 0) (η 1)
  have hS_pos : 0 < S := by
    dsimp only [S, η]; rw [mixtureWaveSpeedSq_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := hydrogenMethaneWaveSpeeds.sigma1_pos
    have h2 := hydrogenMethaneWaveSpeeds.sigma2_pos; positivity
  let Λ : ℝ := miGasPipe.hydraulicFactor
  let cφ : ℝ := Λ * Real.sqrt (3 * S)
  let γ : ℝ := cφ / miGasPipe.length
  let ρTot : ℝ → Fin 2 → ℝ := fun t i ↦ (if i = 0 then 4 else 1) * Real.exp (γ * t)
  let ρ : Fin 2 → ℝ → Fin 2 → ℝ := fun m t i ↦ η m * ρTot t i
  let φ : ℝ → Fin 2 → ℝ := fun t i ↦ (if i = 0 then 2 else 1) * cφ * Real.exp (γ * t)
  have hcφ_pos : 0 < cφ := mul_pos miGasPipe.hydraulicFactor_pos (Real.sqrt_pos.mpr (by linarith))
  have hφ_pos : ∀ t ∈ Icc (0 : ℝ) 10, ∀ i : Fin 2, 0 < φ t i := fun t _ i ↦ by
    fin_cases i <;> dsimp only [φ] <;> positivity
  refine ⟨fun m t ↦ ρ m t 0, fun t ↦ miGasPipe.crossSectionArea * φ t 1, ρ, φ, hφ_pos,
    fun t ht ↦ mul_pos miGasPipe.crossSectionArea_pos (hφ_pos t ht 1), by norm_num, ?_,
    fun _ _ _ ↦ rfl, fun t _ ↦ (mul_div_cancel_left₀ _ miGasPipe.crossSectionArea_ne_zero).symm,
    ?_, ?_⟩
  · intro t _ i
    rw [show ρ 0 t i + ρ 1 t i = ρTot t i by dsimp only [ρ, η]; norm_num; ring]
    fin_cases i <;> dsimp only [ρTot] <;> positivity
  · intro t _ m
    refine ⟨fun i ↦ η m * (if i = 0 then 4 else 1) * γ * Real.exp (γ * t), fun i ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hexp : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (Real.exp (γ * t) * (γ * 1)) t :=
        (Real.hasDerivAt_exp (γ * t)).comp t ((hasDerivAt_id t).const_mul γ)
      convert hexp.const_mul (η m * (if i = 0 then (4 : ℝ) else 1)) using 1
      · ext τ; dsimp only [ρ, ρTot]; ring
      · ring
    · have hi1 : i = 1 := by
        fin_cases i
        · exact (Nat.not_lt_zero _ hi).elim
        · rfl
      subst hi1; rw [lobattoDiffMatrix_one_mulVec]
      have hfrac : ∀ k : Fin 2, (ρ m t k / (ρ 0 t k + ρ 1 t k)) * φ t k = η m * φ t k :=
        fun k ↦ by
          have hden : ρ 0 t k + ρ 1 t k = ρTot t k := by dsimp only [ρ, η]; norm_num; ring
          have htot_pos : 0 < ρTot t k := by fin_cases k <;> dsimp only [ρTot] <;> positivity
          rw [hden]; dsimp only [ρ]; field_simp [htot_pos.ne']
      simp_rw [hfrac]; dsimp only [φ, γ]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      have hl := miGasPipe.length_pos.ne'; field_simp [hl]; ring
  · intro t ht; ext i; rw [lobattoDiffMatrix_one_mulVec]
    have hp : ∀ k : Fin 2,
        daltonPressure hydrogenMethaneWaveSpeeds.sigma1 hydrogenMethaneWaveSpeeds.sigma2
          (ρ 0 t k) (ρ 1 t k) = S * ρTot t k := fun k ↦ by
      rw [daltonPressure_def]; dsimp only [ρ, S]; rw [mixtureWaveSpeedSq_def]; ring
    rw [hp 0, hp 1, show ρ 0 t i + ρ 1 t i = ρTot t i by dsimp only [ρ, η]; norm_num; ring,
      abs_of_pos (hφ_pos t ht i)]
    have hcsq : cφ ^ 2 = Λ ^ 2 * (3 * S) := by
      dsimp only [cφ]; rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hratio : (if i = 0 then (2 : ℝ) else 1) ^ 2 / (if i = 0 then 4 else 1) = 1 := by
      fin_cases i <;> norm_num
    have hd := miGasPipe.diameter_pos.ne'; have hf := miGasPipe.friction_pos.ne'
    have hl := miGasPipe.length_pos.ne'; have hexp := (Real.exp_pos (γ * t)).ne'
    have hΛ_sq := miGasPipe.hydraulicFactor_sq
    have hden_ne : (if i = 0 then (4 : ℝ) else 1) ≠ 0 := by fin_cases i <;> norm_num
    dsimp only [ρTot, φ]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    have hlhs : (S * (1 * Real.exp (γ * t)) - S * (4 * Real.exp (γ * t))) / miGasPipe.length =
        -(miGasPipe.friction / (2 * miGasPipe.diameter)) *
          ((if i = 0 then (2 : ℝ) else 1) ^ 2 * (Λ ^ 2 * (3 * S)) * Real.exp (γ * t) ^ 2 /
            ((if i = 0 then 4 else 1) * Real.exp (γ * t))) := by
      have hr : (if i = 0 then (2 : ℝ) else 1) ^ 2 * (Λ ^ 2 * (3 * S)) * Real.exp (γ * t) ^ 2 /
          ((if i = 0 then 4 else 1) * Real.exp (γ * t)) =
          ((if i = 0 then (2 : ℝ) else 1) ^ 2 / (if i = 0 then 4 else 1)) *
            (Λ ^ 2 * (3 * S) * Real.exp (γ * t)) := by field_simp [hden_ne, hexp]
      rw [hr, hratio, one_mul, hΛ_sq]; field_simp [hd, hf, hl]; ring
    rw [hlhs, ← hcsq]; ring

/-- Concrete $N = 2$ quadratic pressure-gradient momentum witness (`\eqref{eq:cheb2}`) on
`miGasPipe` via `Polynomial.Chebyshev.lobattoDiffMatrix_two_two_mulVec_sq`. -/
theorem chebyshevPipe_quadratic_momentum_witness :
    ∃ (ρ₀ ρ₁ φ : Fin 3 → ℝ),
      (∀ i, 0 < ρ₀ i + ρ₁ i) ∧ 0 < φ 1 ∧ 0 < φ 2 ∧
      Polynomial.Chebyshev.lobattoDiffMatrix 2 miGasPipe.length *ᵥ
          (fun k ↦ daltonPressure hydrogenMethaneWaveSpeeds.sigma1
            hydrogenMethaneWaveSpeeds.sigma2 (ρ₀ k) (ρ₁ k)) =
        fun i ↦ -(miGasPipe.friction / (2 * miGasPipe.diameter)) *
          (φ i * |φ i| / (ρ₀ i + ρ₁ i)) := by
  let S := hydrogenMethaneWaveSpeeds.sigma1 ^ 2
  have hS_pos : 0 < S := sq_pos_of_pos hydrogenMethaneWaveSpeeds.sigma1_pos
  let ρ₀ : Fin 3 → ℝ := fun k ↦ (![10, 9, 6] k) / S
  let ρ₁ : Fin 3 → ℝ := fun _ ↦ 0
  let κ := miGasPipe.diameter / (miGasPipe.friction * miGasPipe.length)
  let c : Fin 3 → ℝ := ![0, 8, 16]
  let φ : Fin 3 → ℝ := fun i ↦ Real.sqrt (c i * κ * ρ₀ i)
  have hκ_pos : 0 < κ := div_pos miGasPipe.diameter_pos
    (mul_pos miGasPipe.friction_pos miGasPipe.length_pos)
  have hρ_pos : ∀ i : Fin 3, 0 < ρ₀ i + ρ₁ i := fun i ↦ by
    dsimp only [ρ₀, ρ₁]; rw [add_zero]; fin_cases i <;> exact div_pos (by norm_num) hS_pos
  have hφ_pos : ∀ i ∈ ({1, 2} : Set (Fin 3)), 0 < φ i := fun i hi ↦ by
    rcases hi with rfl | rfl <;> exact Real.sqrt_pos.mpr
      (mul_pos (mul_pos (by norm_num [c]) hκ_pos) (by simpa [ρ₁] using hρ_pos _))
  have hp_eval : (fun k : Fin 3 ↦ daltonPressure hydrogenMethaneWaveSpeeds.sigma1
      hydrogenMethaneWaveSpeeds.sigma2 (ρ₀ k) (ρ₁ k)) =
      (fun _ ↦ 10) - (fun k ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval
        (Polynomial.Chebyshev.lobattoIntervalNode 2 2 k)) := by
    ext k; rw [daltonPressure_def, Polynomial.Chebyshev.lobattoIntervalNode_two_two]
    dsimp only [ρ₀, ρ₁, S]; rw [mul_zero, add_zero, mul_div_cancel₀ _ hS_pos.ne']
    fin_cases k <;> simp <;> norm_num
  have hD_scale : Polynomial.Chebyshev.lobattoDiffMatrix 2 miGasPipe.length =
      (2 / miGasPipe.length) • Polynomial.Chebyshev.lobattoDiffMatrix 2 2 := by
    rw [Polynomial.Chebyshev.lobattoDiffMatrix_scale 2 miGasPipe.length_pos.ne',
      Polynomial.Chebyshev.lobattoDiffMatrix_scale 2 (by norm_num : (2 : ℝ) ≠ 0), smul_smul]
    congr 1; norm_num
  refine ⟨ρ₀, ρ₁, φ, hρ_pos, hφ_pos 1 (by simp), hφ_pos 2 (by simp), ?_⟩
  rw [hp_eval, hD_scale, Matrix.smul_mulVec, Matrix.mulVec_sub,
    Polynomial.Chebyshev.lobattoDiffMatrix_mulVec_const 2 (by norm_num) 10,
    Polynomial.Chebyshev.lobattoDiffMatrix_two_two_mulVec_sq, zero_sub]
  ext i; have hf := miGasPipe.friction_pos.ne'; have hd := miGasPipe.diameter_pos.ne'
  have hl := miGasPipe.length_pos.ne'
  have hφ_nn : ∀ j : Fin 3, 0 ≤ φ j := fun _ ↦ Real.sqrt_nonneg _
  have hsq : ∀ j : Fin 3, φ j * |φ j| = c j * κ * ρ₀ j := fun j ↦ by
    rw [abs_of_nonneg (hφ_nn j)]
    have hnonneg : 0 ≤ c j * κ * ρ₀ j := by
      have hρj := hρ_pos j; dsimp only [ρ₁] at hρj; rw [add_zero] at hρj
      fin_cases j <;> exact mul_nonneg (mul_nonneg (by norm_num [c]) hκ_pos.le) hρj.le
    exact Real.mul_self_sqrt hnonneg
  have hρi := hρ_pos i; dsimp only [ρ₁] at hρi ⊢; rw [add_zero] at hρi ⊢
  change (2 / miGasPipe.length) * -(![0, 2, 4] i) =
    -(miGasPipe.friction / (2 * miGasPipe.diameter)) * (φ i * |φ i| / ρ₀ i)
  rw [hsq i]; dsimp only [κ]
  fin_cases i <;> [simp [c]; skip; skip] <;>
    (field_simp [hf, hd, hl, hρi.ne']; dsimp only [c]; norm_num)

end ChebyshevCollocation


/-- Erratum witness for `main.tex` lines 765–766: using the bound index `n` rather than `N` as the
upper limit of the diagonal sum at $N = 2, j = 1$ truncates the sum to $\{0\}$ and yields `1 ≠
0 = lobattoDiffMatrix 2 2 1 1`. -/
theorem lines765_766_upper_bound_typo_witness :
    (∑ n ∈ (Finset.univ : Finset (Fin 2)).filter (· ≠ 1),
      1 / (Polynomial.Chebyshev.lobattoIntervalNode 2 2 1 -
        Polynomial.Chebyshev.lobattoIntervalNode 2 2 ⟨n.val, by omega⟩)) = 1 ∧
      Polynomial.Chebyshev.lobattoDiffMatrix 2 2 1 1 = 0 ∧
      (∑ n ∈ (Finset.univ : Finset (Fin 2)).filter (· ≠ 1),
        1 / (Polynomial.Chebyshev.lobattoIntervalNode 2 2 1 -
          Polynomial.Chebyshev.lobattoIntervalNode 2 2 ⟨n.val, by omega⟩)) ≠
        Polynomial.Chebyshev.lobattoDiffMatrix 2 2 1 1 := by
  have hx0 : Polynomial.Chebyshev.lobattoIntervalNode 2 2 0 = 0 := by simp
  have hx1 : Polynomial.Chebyshev.lobattoIntervalNode 2 2 1 = 1 := by
    simpa using congrFun (Polynomial.Chebyshev.lobattoIntervalNode_two_two) 1
  have hx2 : Polynomial.Chebyshev.lobattoIntervalNode 2 2 2 = 2 := by
    simpa using congrFun (Polynomial.Chebyshev.lobattoIntervalNode_two_two) 2
  have hflt : (Finset.univ : Finset (Fin 2)).filter (· ≠ 1) = {0} := by decide
  have hsum : (∑ n ∈ (Finset.univ : Finset (Fin 2)).filter (· ≠ 1),
      1 / (Polynomial.Chebyshev.lobattoIntervalNode 2 2 1 -
        Polynomial.Chebyshev.lobattoIntervalNode 2 2 ⟨n.val, by omega⟩)) = 1 := by
    rw [hflt, Finset.sum_singleton]
    change 1 / (_ - Polynomial.Chebyshev.lobattoIntervalNode 2 2 0) = _
    rw [hx1, hx0]; norm_num
  have hD : Polynomial.Chebyshev.lobattoDiffMatrix 2 2 1 1 = 0 := by
    rw [Polynomial.Chebyshev.lobattoDiffMatrix_def, Lagrange.diffMatrix_diag]
    have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [he, Finset.sum_pair (by decide), hx0, hx1, hx2]; norm_num
  exact ⟨hsum, hD, by rw [hsum, hD]; norm_num⟩


end Papers.arxiv_2303_17692
