module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2306_00307.MoreauEnvelope
public import Papers.arxiv_2306_00307.Stability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algorithm 1, Conditional Descent (Proposition 3.8), and Main Convergence Theorem (Theorem 3.10)

This module formalizes Algorithm 1 and the stochastic convergence theory in
Section 3.3 of Xianjin Yang and Houman Owhadi, *A Mini-Batch Method for Solving Nonlinear PDEs with
Gaussian Processes* (`arXiv:2306.00307v3`, `MinibatchGP.tex`):

1. **Algorithm 1 (`MinibatchGP.tex:422-442`, Eqs. (2.11)–(2.12))**:
   - Recursive iterates `algZ` (`z^1, ..., z^{K+1}`), `algU` (`u^{k+1}`), and randomized output
     `algOutput`, `algOutputU`, `algOutputZ`, with
     feasibility `algZ_mem` and step optimality `algPair_isMinOn`.
   - Canonical finite product probability space `algBatchMeasure` (`Measure.pi` of
     `uniformBatchMeasure N M hN`) and `algMeasure`
     (`algBatchMeasure.prod (uniformFinMeasure K hK)`), paired with the prefix filtration
     `histSigma K k` (`prefixMap K k`) and conditional expectation identity
     `condExp_histSigma_eq_integral`.
2. **Repaired Proposition 3.8 (`MinibatchGP.tex:686-706` & `1284-1316`, Eq. (3.14))**:
   `pronlmid_conditional_descent` and `exists_pronlmid_conditional_descent`, proving
   `(ρ(ρ - μ) / (2(γ_k - μ))) ‖zHat^k - z^k‖² + (ρ(γ_k - ρ) / (2(γ_k - μ))) E_k[‖z^{k+1} - z^k‖²]`
   `≤ φ_{1/ρ}(z^k) - E_k[φ_{1/ρ}(z^{k+1})] + ρ ε_k / (γ_k - μ)`
   almost everywhere with the repaired `φ_{1/ρ}(z^k)` term on the right-hand side.
3. **Repaired Main Theorem 3.10 (`MinibatchGP.tex:740-762`, Eq. (3.16))**:
   `convergenceConst`, `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`, and
   `exists_output_stationarity_rate`, proving
   `E[‖∇φ_{1/ρ}(z^{k*})‖²] ≤ 2ρ(γ - μ)Δ / ((ρ - μ)K) + Cρ² / (M(ρ - μ)min{λ, γ - μ})`
   with the repaired `Δ = φ_{1/ρ}(z^1) - min_{z ∈ X} φ_{1/ρ}(z)` and `C = convergenceConst lam`
   `beta r L U_f G_f` quantified strictly prior to `(U, N, n, phi, f, y, X, H_f)` as well as
   `(M, K, ρ, γ, z₁)`, together with the representer formula and normal-cone KKT stationarity rate
   for `(algOutputU, algOutputZ)`.

## Main declarations

- `algZ`, `algU`, `algOutput`, `algOutputU`, `algOutputZ`, `algZ_mem`, `algPair_isMinOn`.
- `algBatchMeasure`, `algMeasure`, `prefixMap`, `histSigma`, `condExp_histSigma_eq_integral`.
- `convergenceConst`, `pronlmid_conditional_descent`, `exists_pronlmid_conditional_descent`.
- `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`,
  `exists_output_stationarity_rate`.

## Source correspondence

- Algorithm 1 (`MinibatchGP.tex:422-442`, Eqs. (2.11) & (2.12)):
  `algZ`, `algU`, `algOutput`, `algOutputU`, `algOutputZ`.
- Proposition 3.8 (`MinibatchGP.tex:686-706` & `1284-1316`, Eq. (3.14)):
  `pronlmid_conditional_descent`, `exists_pronlmid_conditional_descent`.
- Theorem 3.10 (`MinibatchGP.tex:740-762`, Eq. (3.16)):
  `convergenceConst`, `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`,
  `exists_output_stationarity_rate`.

## Formalization Notes

1. Both Proposition 3.8 (`MinibatchGP.tex:703`, Eq. (3.14)) and Theorem 3.10
   (`MinibatchGP.tex:747, 759`, Eq. (3.16)) write `φ_{1/ρ}(zHat^k)` / `φ_{1/ρ}(zHat^1)` instead of
   `φ_{1/ρ}(z^k)` / `φ_{1/ρ}(z^1)` (and line 759 omits the `1/ρ` subscript on `φ`). Explicit
   counterexamples on `GaussianRKHS2D` appear in `Counterexamples.lean`; this module proves the
   repaired statements. Theorem 3.10 is also proved for all `U_f * H_f < ρ` with `0 < ρ` (covering
   both `U_f * H_f = 0` and `0 < U_f * H_f`).
2. Inheriting Lemma 3.6 (`Stability.lean`), `exists_convergence_rate_algZ` and its companions take
   `0 ∈ X`, `diam X ≤ r`, and a uniform Lipschitz modulus `G_f` of `f` on `X`, yielding a constant
   `C = convergenceConst lam beta r L U_f G_f` quantified prior to all problem data
   `(U, N, n, phi, f, y, X, H_f)` as well as `(M, K, ρ, γ, z₁)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Algorithm 1 iterates and feasibility -/

section Algorithm1

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Primal-latent iterate sequence `z^1, ..., z^{K+1}` generated by Algorithm 1, 0-indexed
(`k = 0` is `z^1`). For `k < K`, `z^{k+1}` is the latent
component of `modelProx (sampleObj phi f y lam beta) X (γ_seq k) (ω ⟨k, hk⟩) (z^k)`. -/
def algZ
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) : ℕ → LatentSpace n
  | 0 => z₁
  | k + 1 =>
    if hk : k < K then
      (modelProx (sampleObj phi f y lam beta) X (γ_seq k) (ω ⟨k, hk⟩)
        (algZ phi f y X lam beta z₁ γ_seq ω k)).2
    else
      algZ phi f y X lam beta z₁ γ_seq ω k

/-- Unfolding of `algZ` at index `0`. -/
@[simp, grind =]
theorem algZ_zero
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) :
    algZ phi f y X lam beta z₁ γ_seq ω 0 = z₁ := by rfl

/-- Unfolding of `algZ` at `k + 1` when `k < K`. -/
theorem algZ_succ
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) {k : ℕ} (hk : k < K) :
    algZ phi f y X lam beta z₁ γ_seq ω (k + 1) =
      (modelProx (sampleObj phi f y lam beta) X (γ_seq k) (ω ⟨k, hk⟩)
        (algZ phi f y X lam beta z₁ γ_seq ω k)).2 := by
  simp [algZ, hk]

/-- RKHS iterate `u^{k+1}` generated at step `k : Fin K` of Algorithm 1. -/
def algU
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (k : Fin K) : U :=
  (modelProx (sampleObj phi f y lam beta) X (γ_seq k.1) (ω k)
    (algZ phi f y X lam beta z₁ γ_seq ω k.1)).1

/-- Definitional unfolding of `algU`. -/
theorem algU_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (k : Fin K) :
    algU phi f y X lam beta z₁ γ_seq ω k =
      (modelProx (sampleObj phi f y lam beta) X (γ_seq k.1) (ω k)
        (algZ phi f y X lam beta z₁ γ_seq ω k.1)).1 := by rfl

/-- Final output pair `(uHat^{k*}, zHat^{k*})` of Algorithm 1 (`MinibatchGP.tex:436`, Eq. (2.12)).
-/
def algOutput
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) : U × LatentSpace n :=
  relaxedProx phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω kStar.1)

/-- Final RKHS output `uHat^{k*}` of Algorithm 1. -/
def algOutputU
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) : U :=
  (algOutput phi f y X lam beta rho z₁ γ_seq ω kStar).1

/-- Final latent output `zHat^{k*}` of Algorithm 1. -/
def algOutputZ
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) : LatentSpace n :=
  (algOutput phi f y X lam beta rho z₁ γ_seq ω kStar).2

/-- Definitional unfolding of `algOutput`. -/
theorem algOutput_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) :
    algOutput phi f y X lam beta rho z₁ γ_seq ω kStar =
      relaxedProx phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω kStar.1) := by rfl

/-- Definitional unfolding of `algOutputU`. -/
theorem algOutputU_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) :
    algOutputU phi f y X lam beta rho z₁ γ_seq ω kStar =
      (relaxedProx phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω kStar.1)).1 := by rfl

/-- Definitional unfolding of `algOutputZ`. -/
theorem algOutputZ_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    (ω : Fin K → (Fin M → Fin N)) (kStar : Fin K) :
    algOutputZ phi f y X lam beta rho z₁ γ_seq ω kStar =
      (relaxedProx phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω kStar.1)).2 := by rfl

section CompleteAlg1

variable [CompleteSpace U]

private lemma exists_tupleProx_min
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta gamma : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) {M : ℕ} (hM : 0 < M)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (batch : Fin M → Fin N) (zBar : LatentSpace n) :
    ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn
        (fun q ↦
          tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
            (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  obtain ⟨u0, z0, hz0, hmin0⟩ :=
    exists_isMinOn_miniBatchTupleObj phi f y batch hM hlam hbeta gamma zBar hXc hXn hf
  refine ⟨(u0, z0), ⟨Set.mem_univ u0, hz0⟩, ?_⟩
  have hfun :
      (fun q : U × LatentSpace n ↦
        tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
          (gamma / 2) * ‖q.2 - zBar‖ ^ 2) =
      fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2 := by
    ext q
    rw [tupleAvgModel_sampleObj phi f y lam beta hM batch q.1 q.2]
  rw [hfun]
  exact hmin0

/-- All Algorithm 1 latent iterates `algZ ... k` remain feasible in `Optimization.productSet X`. -/
theorem algZ_mem
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) {M K : ℕ} (hM : 0 < M)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i))
    {z₁ : LatentSpace n} (hz₁ : z₁ ∈ Optimization.productSet X)
    (γ_seq : ℕ → ℝ) (ω : Fin K → (Fin M → Fin N)) (k : ℕ) :
    algZ phi f y X lam beta z₁ γ_seq ω k ∈ Optimization.productSet X := by
  induction k with
  | zero => simpa using hz₁
  | succ k ih =>
    by_cases hk : k < K
    · rw [algZ_succ phi f y X lam beta z₁ γ_seq ω hk]
      exact modelProx_snd_mem (exists_tupleProx_min phi f y hlam hbeta hM hXc hXn hf
        (ω ⟨k, hk⟩) (algZ phi f y X lam beta z₁ γ_seq ω k))
    · simp [algZ, hk, ih]

/-- At each step `k : Fin K`, `(algU ... k, algZ ... (k + 1))` minimizes the proximal mini-batch
tuple objective over `Set.univ ×ˢ Optimization.productSet X`. -/
theorem algPair_isMinOn
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) {M K : ℕ} (hM : 0 < M)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (z₁ : LatentSpace n)
    (γ_seq : ℕ → ℝ) (ω : Fin K → (Fin M → Fin N)) (k : Fin K) :
    IsMinOn
      (fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta (ω k) q.1 q.2 +
          (γ_seq k.1 / 2) * ‖q.2 - algZ phi f y X lam beta z₁ γ_seq ω k.1‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X)
      (algU phi f y X lam beta z₁ γ_seq ω k, algZ phi f y X lam beta z₁ γ_seq ω (k.1 + 1)) := by
  have hpair :
      (algU phi f y X lam beta z₁ γ_seq ω k, algZ phi f y X lam beta z₁ γ_seq ω (k.1 + 1)) =
        modelProx (sampleObj phi f y lam beta) X (γ_seq k.1) (ω k)
          (algZ phi f y X lam beta z₁ γ_seq ω k.1) :=
    Prod.ext rfl (algZ_succ phi f y X lam beta z₁ γ_seq ω k.isLt)
  rw [hpair]
  have hm := isMinOn_modelProx (exists_tupleProx_min (gamma := γ_seq k.1) phi f y hlam hbeta hM
    hXc hXn hf (ω k) (algZ phi f y X lam beta z₁ γ_seq ω k.1))
  have hfun :
      (fun q : U × LatentSpace n ↦
        tupleAvgModel (sampleObj phi f y lam beta) (ω k) q.1 q.2 +
          (γ_seq k.1 / 2) * ‖q.2 - algZ phi f y X lam beta z₁ γ_seq ω k.1‖ ^ 2) =
      fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta (ω k) q.1 q.2 +
          (γ_seq k.1 / 2) * ‖q.2 - algZ phi f y X lam beta z₁ γ_seq ω k.1‖ ^ 2 := by
    ext q
    rw [tupleAvgModel_sampleObj phi f y lam beta hM (ω k) q.1 q.2]
  rw [← hfun]
  exact hm

end CompleteAlg1

end Algorithm1

/-! ### Product probability space, prefix σ-algebra, and conditional expectation -/

section FiltrationAndMeasure

/-- Product probability measure over `K` independent mini-batch draws in Algorithm 1. -/
def algBatchMeasure (N M K : ℕ) (hN : 0 < N) : Measure (Fin K → (Fin M → Fin N)) :=
  Measure.pi (fun _ : Fin K ↦ uniformBatchMeasure N M hN)

/-- Definitional unfolding of `algBatchMeasure`. -/
theorem algBatchMeasure_def (N M K : ℕ) (hN : 0 < N) :
    algBatchMeasure N M K hN = Measure.pi (fun _ : Fin K ↦ uniformBatchMeasure N M hN) := by rfl

/-- `algBatchMeasure N M K hN` is a probability measure. -/
instance instIsProbabilityMeasureAlgBatchMeasure (N M K : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (algBatchMeasure N M K hN) := by
  rw [algBatchMeasure_def]
  infer_instance

/-- Joint probability measure over `(ω, kStar)` for Algorithm 1 with uniform stopping index
`kStar ~ uniformFinMeasure K hK`. -/
def algMeasure (N M K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    Measure ((Fin K → (Fin M → Fin N)) × Fin K) :=
  (algBatchMeasure N M K hN).prod (ProbabilityTheory.uniformFinMeasure K hK)

/-- Definitional unfolding of `algMeasure`. -/
theorem algMeasure_def (N M K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    algMeasure N M K hN hK =
      (algBatchMeasure N M K hN).prod (ProbabilityTheory.uniformFinMeasure K hK) := by rfl

/-- `algMeasure N M K hN hK` is a probability measure. -/
instance instIsProbabilityMeasureAlgMeasure (N M K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    IsProbabilityMeasure (algMeasure N M K hN hK) := by
  rw [algMeasure_def]
  infer_instance

/-- Prefix projection returning the mini-batch draws at steps strictly preceding `k`. -/
def prefixMap {M N : ℕ} (K k : ℕ) (ω : Fin K → (Fin M → Fin N)) :
    {j : Fin K // (j : ℕ) < k} → (Fin M → Fin N) :=
  fun j ↦ ω j.1

/-- Definitional unfolding of `prefixMap`. -/
theorem prefixMap_def {M N : ℕ} (K k : ℕ) (ω : Fin K → (Fin M → Fin N)) :
    prefixMap K k ω = fun j : {j : Fin K // (j : ℕ) < k} ↦ ω j.1 := by rfl

/-- History σ-algebra `ℱ_k` generated by the mini-batches drawn strictly before step `k`. -/
@[instance_reducible]
def histSigma (N M K k : ℕ) : MeasurableSpace (Fin K → (Fin M → Fin N)) :=
  MeasurableSpace.comap (prefixMap (M := M) (N := N) K k) inferInstance

/-- Definitional unfolding of `histSigma`. -/
theorem histSigma_def (N M K k : ℕ) :
    histSigma N M K k =
      MeasurableSpace.comap (prefixMap (M := M) (N := N) K k) inferInstance := by rfl

private lemma histSigma_le (N M K k : ℕ) :
    histSigma N M K k ≤
      (inferInstance : MeasurableSpace (Fin K → (Fin M → Fin N))) := by
  intro s _
  exact s.toFinite.measurableSet

private lemma prefixMap_update_self {M N K k : ℕ} (hk : k < K)
    (ω : Fin K → (Fin M → Fin N)) (batch : Fin M → Fin N) :
    prefixMap K k (Function.update ω ⟨k, hk⟩ batch) = prefixMap K k ω := by
  funext ⟨j, hj⟩
  have hne : j ≠ ⟨k, hk⟩ := by
    intro heq
    have hlt : (j : ℕ) < k := hj
    rw [heq] at hlt
    exact Nat.lt_irrefl k hlt
  simp [prefixMap, Function.update_of_ne hne]

private lemma integrable_of_finite_alg {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) :
    Integrable g μ := by
  let _ := Fintype.ofFinite α
  have hmeas : Measurable g := Measurable.of_discrete
  have hbd : ∃ C : ℝ, ∀ x : α, ‖g x‖ ≤ C := by
    refine ⟨∑ x : α, ‖g x‖, fun x ↦ ?_⟩
    exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (g y)) (Finset.mem_univ x)
  rcases hbd with ⟨C, hC⟩
  exact (integrable_const C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall hC)

private lemma algBatchMeasure_apply_singleton {N M K : ℕ} (hN : 0 < N)
    (ω : Fin K → (Fin M → Fin N)) :
    algBatchMeasure N M K hN {ω} = ∏ j : Fin K, uniformBatchMeasure N M hN {ω j} := by
  rw [algBatchMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]

private lemma measurePreserving_update_algBatch {N M K : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < K) :
    MeasurePreserving (fun p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N) ↦
        Function.update p.1 ⟨k, hk⟩ p.2)
      ((algBatchMeasure N M K hN).prod (uniformBatchMeasure N M hN))
      (algBatchMeasure N M K hN) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun ω₀ ↦ ?_
  let upd : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N) → (Fin K → (Fin M → Fin N)) :=
    fun p ↦ Function.update p.1 ⟨k, hk⟩ p.2
  have hpre :
      upd ⁻¹' {ω₀} =
        ⋃ batch : Fin M → Fin N, {(Function.update ω₀ ⟨k, hk⟩ batch, ω₀ ⟨k, hk⟩)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Prod.ext_iff, upd]
    constructor
    · intro h
      refine ⟨p.1 ⟨k, hk⟩, ?_, ?_⟩
      · funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp
        · have := congrFun h j
          simpa [Function.update_of_ne hj] using this
      · have := congrFun h ⟨k, hk⟩
        simpa using this
    · rintro ⟨batch, h1, h2⟩
      funext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp [h2]
      · have := congrFun h1 j
        simpa [Function.update_of_ne hj] using this
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ω₀), hpre]
  have hdisj :
      Pairwise (Function.onFun Disjoint fun batch : Fin M → Fin N ↦
        ({(Function.update ω₀ ⟨k, hk⟩ batch, ω₀ ⟨k, hk⟩)} :
          Set ((Fin K → (Fin M → Fin N)) × (Fin M → Fin N)))) := by
    intro b₁ b₂ hne
    refine Set.disjoint_singleton.mpr fun heq ↦ hne ?_
    have hf := congrFun (Prod.ext_iff.mp heq).1 ⟨k, hk⟩
    simpa only [Function.update_self] using hf
  rw [measure_iUnion hdisj (fun batch ↦ measurableSet_singleton _)]
  have hterm : ∀ batch : Fin M → Fin N,
      ((algBatchMeasure N M K hN).prod (uniformBatchMeasure N M hN))
          {(Function.update ω₀ ⟨k, hk⟩ batch, ω₀ ⟨k, hk⟩)} =
        algBatchMeasure N M K hN {ω₀} * uniformBatchMeasure N M hN {batch} := by
    intro batch
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      algBatchMeasure_apply_singleton hN (Function.update ω₀ ⟨k, hk⟩ batch),
      algBatchMeasure_apply_singleton hN ω₀]
    have hmul₁ :
        (∏ j : Fin K, uniformBatchMeasure N M hN {(Function.update ω₀ ⟨k, hk⟩ batch) j}) =
          uniformBatchMeasure N M hN {batch} *
            ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, uniformBatchMeasure N M hN {ω₀ j} := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K)),
        Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hmul₂ :
        (∏ j : Fin K, uniformBatchMeasure N M hN {ω₀ j}) =
          uniformBatchMeasure N M hN {ω₀ ⟨k, hk⟩} *
            ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, uniformBatchMeasure N M hN {ω₀ j} :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K))).symm
    rw [hmul₁, hmul₂]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, tsum_fintype]
  have hprob : ∑ batch : Fin M → Fin N, uniformBatchMeasure N M hN {batch} = 1 := by
    have hsum := (measure_biUnion_finset (μ := uniformBatchMeasure N M hN)
      (s := (Finset.univ : Finset (Fin M → Fin N)))
      (f := fun b : Fin M → Fin N ↦ ({b} : Set (Fin M → Fin N)))
      (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun b _ ↦ measurableSet_singleton b)).symm
    have hunion :
        (⋃ b ∈ (Finset.univ : Finset (Fin M → Fin N)), ({b} : Set (Fin M → Fin N))) =
          Set.univ := by
      ext b; simp
    rw [hsum, hunion, measure_univ]
  rw [hprob, mul_one]

/-- Exact conditional expectation identity for the prefix σ-algebra `histSigma N M K k`:
the conditional expectation of `ω ↦ Φ (prefixMap K k ω) (ω ⟨k, hk⟩)` given `histSigma N M K k`
equals `ω ↦ ∫ batch, Φ (prefixMap K k ω) batch ∂(uniformBatchMeasure N M hN)`. -/
theorem condExp_histSigma_eq_integral {N M K k : ℕ} (hN : 0 < N) (hk : k < K)
    (Φ : ({j : Fin K // (j : ℕ) < k} → (Fin M → Fin N)) → (Fin M → Fin N) → ℝ) :
    (algBatchMeasure N M K hN)[fun ω ↦ Φ (prefixMap K k ω) (ω ⟨k, hk⟩) | histSigma N M K k] =ᵐ[
        algBatchMeasure N M K hN]
      fun ω ↦
        ∫ batch : Fin M → Fin N, Φ (prefixMap K k ω) batch ∂(uniformBatchMeasure N M hN) := by
  let P := algBatchMeasure N M K hN
  let P_B := uniformBatchMeasure N M hN
  let F : (Fin K → (Fin M → Fin N)) → ℝ := fun ω ↦ Φ (prefixMap K k ω) (ω ⟨k, hk⟩)
  let G : (Fin K → (Fin M → Fin N)) → ℝ := fun ω ↦ ∫ batch : Fin M → Fin N,
    Φ (prefixMap K k ω) batch ∂P_B
  have hG_meas : StronglyMeasurable[histSigma N M K k] G := by
    let g_sub : ({j : Fin K // (j : ℕ) < k} → (Fin M → Fin N)) → ℝ :=
      fun p ↦ ∫ batch : Fin M → Fin N, Φ p batch ∂P_B
    have hg : Measurable g_sub := Measurable.of_discrete
    have hcomp : Measurable[histSigma N M K k] (g_sub ∘ prefixMap K k) :=
      hg.comp (comap_measurable (prefixMap K k))
    exact hcomp.stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (histSigma_le N M K k)
    (integrable_of_finite_alg P F) (fun s _ _ ↦ (integrable_of_finite_alg P G).integrableOn)
    (fun s hs _ ↦ ?_) hG_meas.aestronglyMeasurable).symm
  rw [histSigma_def] at hs
  rcases hs with ⟨T, hT, rfl⟩
  have hmp := measurePreserving_update_algBatch (M := M) (K := K) hN hk
  have hint_prod :
      Integrable (fun p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N) ↦
        (prefixMap K k ⁻¹' T).indicator (fun _ ↦ Φ (prefixMap K k p.1) p.2) p.1)
        (P.prod P_B) :=
    integrable_of_finite_alg (P.prod P_B) _
  have hlhs :
      ∫ ω in prefixMap K k ⁻¹' T, F ω ∂P =
        ∫ p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N),
          (prefixMap K k ⁻¹' T).indicator (fun _ ↦ Φ (prefixMap K k p.1) p.2) p.1
          ∂(P.prod P_B) := by
    rw [← integral_indicator ((histSigma_le N M K k) _ ⟨T, hT, rfl⟩)]
    have hcomp_eq :
        (fun p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N) ↦
          (prefixMap K k ⁻¹' T).indicator F (Function.update p.1 ⟨k, hk⟩ p.2)) =
        fun p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N) ↦
          (prefixMap K k ⁻¹' T).indicator (fun _ ↦ Φ (prefixMap K k p.1) p.2) p.1 := by
      ext ⟨ω, batch⟩
      by_cases hmem : prefixMap K k ω ∈ T
      · simp [F, prefixMap_update_self hk ω batch, hmem]
      · simp [F, prefixMap_update_self hk ω batch, hmem]
    rw [← hcomp_eq]
    dsimp only [P, P_B]
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hrhs :
      ∫ ω in prefixMap K k ⁻¹' T, G ω ∂P =
        ∫ p : (Fin K → (Fin M → Fin N)) × (Fin M → Fin N),
          (prefixMap K k ⁻¹' T).indicator (fun _ ↦ Φ (prefixMap K k p.1) p.2) p.1
          ∂(P.prod P_B) := by
    rw [integral_prod _ hint_prod,
      ← integral_indicator ((histSigma_le N M K k) _ ⟨T, hT, rfl⟩)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : prefixMap K k ω ∈ T
    · simp [G, hmem]
    · simp [G, hmem]
  rw [hlhs, hrhs]

private lemma algZ_eq_of_prefixMap_eq
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ} {n : Fin N → ℕ}
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ K) {ω₁ ω₂ : Fin K → (Fin M → Fin N)}
    (hpref : prefixMap K k ω₁ = prefixMap K k ω₂) :
    algZ phi f y X lam beta z₁ γ_seq ω₁ k = algZ phi f y X lam beta z₁ γ_seq ω₂ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < K := Nat.lt_of_succ_le hk
    have hpref_m : prefixMap K m ω₁ = prefixMap K m ω₂ := by
      funext ⟨j, hj⟩
      have hj' : (j : ℕ) < m + 1 := Nat.lt_succ_of_lt hj
      exact congrFun hpref ⟨j, hj'⟩
    have hω_m : ω₁ ⟨m, hm⟩ = ω₂ ⟨m, hm⟩ := by
      have hm' : ((⟨m, hm⟩ : Fin K) : ℕ) < m + 1 := Nat.lt_succ_self m
      exact congrFun hpref ⟨⟨m, hm⟩, hm'⟩
    rw [algZ_succ phi f y X lam beta z₁ γ_seq ω₁ hm,
      algZ_succ phi f y X lam beta z₁ γ_seq ω₂ hm,
      ih hm.le hpref_m, hω_m]

private lemma exists_algZ_factor
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ} {n : Fin N → ℕ} (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta : ℝ) {M K : ℕ} (z₁ : LatentSpace n) (γ_seq : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ K) :
    ∃ zOf : ({j : Fin K // (j : ℕ) < k} → (Fin M → Fin N)) → LatentSpace n,
      ∀ ω : Fin K → (Fin M → Fin N),
        algZ phi f y X lam beta z₁ γ_seq ω k = zOf (prefixMap K k ω) := by
  let dflt : Fin M → Fin N := fun _ ↦ ⟨0, hN⟩
  refine ⟨fun p ↦ algZ phi f y X lam beta z₁ γ_seq
      (fun j ↦ if hj : (j : ℕ) < k then p ⟨j, hj⟩ else dflt) k, fun ω ↦ ?_⟩
  refine algZ_eq_of_prefixMap_eq phi f y X lam beta z₁ γ_seq hk ?_
  funext ⟨j, hj⟩
  simp [prefixMap, hj]

end FiltrationAndMeasure

/-! ### Repaired Proposition `pronlmid` and Main Theorem `nlmt` -/

section ConvergenceProofs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

omit [CompleteSpace U] in
private lemma integral_sampleObj_eq_relaxedObj (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) :
    ∫ ξ : Fin N, sampleObj phi f y lam beta u z ξ ∂(ProbabilityTheory.uniformFinMeasure N hN) =
      relaxedObj phi f y lam beta u z := by
  rw [ProbabilityTheory.integral_uniformFinMeasure N hN, ← relaxedObj_eq_avg_sampleObj hN]

omit [CompleteSpace U] in
private lemma integral_miniBatchTupleObj_eq_relaxedObj (hN : 0 < N) {M : ℕ} (hM : 0 < M)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) :
    ∫ batch : Fin M → Fin N,
        miniBatchTupleObj phi f y lam beta batch u z ∂(uniformBatchMeasure N M hN) =
      relaxedObj phi f y lam beta u z := by
  let P_B := uniformBatchMeasure N M hN
  have hfun : (fun batch : Fin M → Fin N ↦ miniBatchTupleObj phi f y lam beta batch u z) =
      fun batch ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, sampleObj phi f y lam beta u z (batch j) := by
    ext batch
    exact miniBatchTupleObj_eq_avg_sampleObj phi f y lam beta hM batch u z
  rw [hfun, integral_const_mul,
    integral_finsetSum Finset.univ (fun j _ ↦ integrable_of_finite_alg P_B _)]
  have hj_eq : ∀ j : Fin M,
      ∫ batch : Fin M → Fin N, sampleObj phi f y lam beta u z (batch j) ∂P_B =
        relaxedObj phi f y lam beta u z := fun j ↦ by
    have hmp : MeasurePreserving (fun batch : Fin M → Fin N ↦ batch j)
        P_B (ProbabilityTheory.uniformFinMeasure N hN) := by
      dsimp [P_B]
      rw [uniformBatchMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦
        ProbabilityTheory.uniformFinMeasure N hN) j
    rw [← integral_sampleObj_eq_relaxedObj hN phi f y lam beta u z, ← hmp.map_eq,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

private lemma exists_relaxedProx_pair (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (rho : ℝ)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (zBar : LatentSpace n) :
    ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  obtain ⟨u0, z0, hz0, hmin0⟩ :=
    exists_isMinOn_relaxedObj hN phi f y hlam hbeta rho zBar hXc hXn hf
  exact ⟨(u0, z0), ⟨Set.mem_univ u0, hz0⟩, hmin0⟩

private lemma pronlmid_step_integral (hN : 0 < N) {M : ℕ} (hM : 0 < M)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {U_f H_f lam beta rho gamma eps : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f)
    {zBar : LatentSpace n}
    (hstab : IsModelProxStableAt hN (sampleObj phi f y lam beta) X gamma M hM zBar eps) :
    let P_B := uniformBatchMeasure N M hN
    let zHat := (relaxedProx phi f y X lam beta rho zBar).2
    let zNext : (Fin M → Fin N) → LatentSpace n :=
      fun batch ↦ (modelProx (sampleObj phi f y lam beta) X gamma batch zBar).2
    (rho * (rho - U_f * H_f) / (2 * (gamma - U_f * H_f))) * ‖zHat - zBar‖ ^ 2 +
        (rho * (gamma - rho) / (2 * (gamma - U_f * H_f))) *
          (∫ batch : Fin M → Fin N, ‖zNext batch - zBar‖ ^ 2 ∂P_B) ≤
      relaxedMoreauEnv phi f y X lam beta rho zBar -
        (∫ batch : Fin M → Fin N,
          relaxedMoreauEnv phi f y X lam beta rho (zNext batch) ∂P_B) +
        rho * eps / (gamma - U_f * H_f) := by
  intro P_B zHat zNext
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  set mu := U_f * H_f
  have hgm_pos : 0 < gamma - mu := sub_pos.mpr hgamma
  have hex_rho := exists_relaxedProx_pair hN phi f y hlam hbeta rho hXc hXn hcont zBar
  let uHat : U := (relaxedProx phi f y X lam beta rho zBar).1
  have hzHat_mem : zHat ∈ Optimization.productSet X := relaxedProx_snd_mem hex_rho
  have hmin_rho := isMinOn_relaxedProx hex_rho
  have hphi_zBar :
      relaxedMoreauEnv phi f y X lam beta rho zBar =
        relaxedObj phi f y lam beta uHat zHat + (rho / 2) * ‖zHat - zBar‖ ^ 2 :=
    relaxedMoreauEnv_eq_eval hex_rho
  let pNext : (Fin M → Fin N) → U × LatentSpace n :=
    fun batch ↦ modelProx (sampleObj phi f y lam beta) X gamma batch zBar
  have hpt : ∀ batch : Fin M → Fin N,
      ((gamma - mu) / 2) * ‖zHat - zNext batch‖ ^ 2 ≤
        ((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
          ((gamma - rho) / 2) * ‖zNext batch - zBar‖ ^ 2 +
          (miniBatchTupleObj phi f y lam beta batch uHat zHat -
            relaxedObj phi f y lam beta uHat zHat) +
          (relaxedObj phi f y lam beta (pNext batch).1 (zNext batch) -
            miniBatchTupleObj phi f y lam beta batch (pNext batch).1 (zNext batch)) := by
    intro batch
    have hex_b := exists_tupleProx_min phi f y (gamma := gamma) hlam hbeta hM hXc hXn hcont
      batch zBar
    have hzNext_mem : zNext batch ∈ Optimization.productSet X := modelProx_snd_mem hex_b
    have hmin_b : IsMinOn
        (fun q : U × LatentSpace n ↦
          miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) ((pNext batch).1, zNext batch) := by
      intro q hq
      have hm :
          tupleAvgModel (sampleObj phi f y lam beta) batch (pNext batch).1 (zNext batch) +
              (gamma / 2) * ‖zNext batch - zBar‖ ^ 2 ≤
            tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
              (gamma / 2) * ‖q.2 - zBar‖ ^ 2 :=
        isMinOn_modelProx hex_b hq
      rwa [tupleAvgModel_sampleObj phi f y lam beta hM batch (pNext batch).1 (zNext batch),
        tupleAvgModel_sampleObj phi f y lam beta hM batch q.1 q.2] at hm
    have hwc := isBivariateWeaklyConvexOn_miniBatchTupleObj phi (lam := lam) hbeta.le hXconv hf
      batch
    have h3p := three_point_of_isBivariateWeaklyConvexOn hwc hzNext_mem hmin_b
      (u := uHat) hzHat_mem
    have hu_nn : 0 ≤ (lam / 2) * ‖uHat - (pNext batch).1‖ ^ 2 := by positivity
    have hrho_opt :
        relaxedObj phi f y lam beta uHat zHat + (rho / 2) * ‖zHat - zBar‖ ^ 2 ≤
          relaxedObj phi f y lam beta (pNext batch).1 (zNext batch) +
            (rho / 2) * ‖zNext batch - zBar‖ ^ 2 :=
      hmin_rho (Set.mk_mem_prod (Set.mem_univ (pNext batch).1) hzNext_mem)
    linarith
  have hint_lhs : Integrable (fun b ↦ ((gamma - mu) / 2) * ‖zHat - zNext b‖ ^ 2) P_B :=
    integrable_of_finite_alg P_B _
  have hint_t1 : Integrable (fun b ↦
      ((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
        ((gamma - rho) / 2) * ‖zNext b - zBar‖ ^ 2) P_B :=
    integrable_of_finite_alg P_B _
  have hint_t2 : Integrable (fun b ↦
      miniBatchTupleObj phi f y lam beta b uHat zHat -
        relaxedObj phi f y lam beta uHat zHat) P_B :=
    integrable_of_finite_alg P_B _
  have hint_t12 : Integrable (fun b ↦
      ((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
        ((gamma - rho) / 2) * ‖zNext b - zBar‖ ^ 2 +
        (miniBatchTupleObj phi f y lam beta b uHat zHat -
          relaxedObj phi f y lam beta uHat zHat)) P_B :=
    integrable_of_finite_alg P_B _
  have hint_t3 : Integrable (fun b ↦
      relaxedObj phi f y lam beta (pNext b).1 (zNext b) -
        miniBatchTupleObj phi f y lam beta b (pNext b).1 (zNext b)) P_B :=
    integrable_of_finite_alg P_B _
  have hint_step := integral_mono hint_lhs (integrable_of_finite_alg P_B _) hpt
  rw [integral_const_mul, integral_add hint_t12 hint_t3,
    integral_add hint_t1 hint_t2] at hint_step
  have ht2_zero :
      ∫ b : Fin M → Fin N,
          (miniBatchTupleObj phi f y lam beta b uHat zHat -
            relaxedObj phi f y lam beta uHat zHat) ∂P_B = 0 := by
    rw [integral_sub (integrable_of_finite_alg P_B _) (integrable_const _),
      integral_miniBatchTupleObj_eq_relaxedObj hN hM phi f y lam beta uHat zHat,
      integral_const, probReal_univ, one_smul, sub_self]
  have ht3_le :
      ∫ b : Fin M → Fin N,
          (relaxedObj phi f y lam beta (pNext b).1 (zNext b) -
            miniBatchTupleObj phi f y lam beta b (pNext b).1 (zNext b)) ∂P_B ≤ eps := by
    have hstab_bound := expectation_sub_tupleAvgModel_le hN hM hstab
    have hcongr :
        (fun b : Fin M → Fin N ↦
          relaxedObj phi f y lam beta (pNext b).1 (zNext b) -
            miniBatchTupleObj phi f y lam beta b (pNext b).1 (zNext b)) =
        fun b ↦
          (∫ ξ : Fin N,
              sampleObj phi f y lam beta (pNext b).1 (zNext b) ξ
              ∂(ProbabilityTheory.uniformFinMeasure N hN)) -
            tupleAvgModel (sampleObj phi f y lam beta) b (pNext b).1 (zNext b) := by
      ext b
      rw [integral_sampleObj_eq_relaxedObj hN, tupleAvgModel_sampleObj phi f y lam beta hM]
    rw [hcongr]
    exact hstab_bound
  have ht1_eq :
      ∫ b : Fin M → Fin N,
          (((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
            ((gamma - rho) / 2) * ‖zNext b - zBar‖ ^ 2) ∂P_B =
        ((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
          ((gamma - rho) / 2) * ∫ b : Fin M → Fin N, ‖zNext b - zBar‖ ^ 2 ∂P_B := by
    rw [integral_sub (integrable_const _) (integrable_of_finite_alg P_B _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [ht1_eq, ht2_zero, add_zero] at hint_step
  have hnldccs :
      ((gamma - mu) / 2) * ∫ b : Fin M → Fin N, ‖zHat - zNext b‖ ^ 2 ∂P_B ≤
        ((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
          ((gamma - rho) / 2) * (∫ b : Fin M → Fin N, ‖zNext b - zBar‖ ^ 2 ∂P_B) + eps := by
    linarith [hint_step, ht3_le]
  have hphi_next_pt : ∀ b : Fin M → Fin N,
      relaxedMoreauEnv phi f y X lam beta rho (zNext b) ≤
        relaxedObj phi f y lam beta uHat zHat + (rho / 2) * ‖zHat - zNext b‖ ^ 2 := by
    intro b
    have hex_next := exists_relaxedProx_pair hN phi f y hlam hbeta rho hXc hXn hcont (zNext b)
    exact relaxedMoreauEnv_le hex_next uHat hzHat_mem
  have hphi_next_int :
      ∫ b : Fin M → Fin N, relaxedMoreauEnv phi f y X lam beta rho (zNext b) ∂P_B ≤
        relaxedObj phi f y lam beta uHat zHat +
          (rho / 2) * ∫ b : Fin M → Fin N, ‖zHat - zNext b‖ ^ 2 ∂P_B := by
    have hm := integral_mono (integrable_of_finite_alg P_B _) (integrable_of_finite_alg P_B _)
      hphi_next_pt
    rwa [integral_add (integrable_const _) (integrable_of_finite_alg P_B _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hm
  have hscale := mul_le_mul_of_nonneg_left hnldccs (div_nonneg hrho.le hgm_pos.le)
  have hscale_lhs :
      (rho / (gamma - mu)) *
          (((gamma - mu) / 2) * ∫ b : Fin M → Fin N, ‖zHat - zNext b‖ ^ 2 ∂P_B) =
        (rho / 2) * ∫ b : Fin M → Fin N, ‖zHat - zNext b‖ ^ 2 ∂P_B := by
    field_simp [hgm_pos.ne']
  rw [hscale_lhs] at hscale
  have hscale_rhs :
      (rho / (gamma - mu)) *
          (((gamma - rho) / 2) * ‖zHat - zBar‖ ^ 2 -
            ((gamma - rho) / 2) * (∫ b : Fin M → Fin N, ‖zNext b - zBar‖ ^ 2 ∂P_B) + eps) =
        (rho * (gamma - rho) / (2 * (gamma - mu))) * ‖zHat - zBar‖ ^ 2 -
          (rho * (gamma - rho) / (2 * (gamma - mu))) *
            (∫ b : Fin M → Fin N, ‖zNext b - zBar‖ ^ 2 ∂P_B) +
          rho * eps / (gamma - mu) := by
    field_simp [hgm_pos.ne']
  rw [hscale_rhs] at hscale
  have hcoeff :
      -(rho / 2) + rho * (gamma - rho) / (2 * (gamma - mu)) =
        -(rho * (rho - mu) / (2 * (gamma - mu))) := by
    field_simp [hgm_pos.ne']
    ring
  linarith [hphi_zBar, hphi_next_int, hscale,
    congrArg (· * ‖zHat - zBar‖ ^ 2) hcoeff]

/-- **Repaired Proposition 3.8 (`MinibatchGP.tex:686-706` & `1284-1316`, Eq. (3.14))**:
for any step `k : Fin K`, step size `U_f * H_f < γ_seq k.1`, envelope parameter `0 < ρ`, and
stability bound `IsModelProxStable hN (sampleObj phi f y lam beta) X (γ_seq k.1) M hM eps_k`,
the conditional descent inequality holds almost everywhere wrt `algBatchMeasure N M K hN` with the
repaired `φ_{1/ρ}(z^k)` term on the right-hand side. -/
theorem pronlmid_conditional_descent (hN : 0 < N) {M K : ℕ} (hM : 0 < M)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {U_f H_f lam beta rho eps_k : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f)
    {z₁ : LatentSpace n} (hz₁ : z₁ ∈ Optimization.productSet X)
    (γ_seq : ℕ → ℝ) (k : Fin K) (hγk : U_f * H_f < γ_seq k.1)
    (hstab : IsModelProxStable hN (sampleObj phi f y lam beta) X (γ_seq k.1) M hM eps_k) :
    ∀ᵐ ω ∂(algBatchMeasure N M K hN),
      (rho * (rho - U_f * H_f) / (2 * (γ_seq k.1 - U_f * H_f))) *
          ‖(relaxedProx phi f y X lam beta rho
              (algZ phi f y X lam beta z₁ γ_seq ω k.1)).2 -
            algZ phi f y X lam beta z₁ γ_seq ω k.1‖ ^ 2 +
        (rho * (γ_seq k.1 - rho) / (2 * (γ_seq k.1 - U_f * H_f))) *
          ((algBatchMeasure N M K hN)[fun ω' ↦
              ‖algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1) -
                algZ phi f y X lam beta z₁ γ_seq ω' k.1‖ ^ 2 | histSigma N M K k.1] ω) ≤
      relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k.1) -
        ((algBatchMeasure N M K hN)[fun ω' ↦
            relaxedMoreauEnv phi f y X lam beta rho
              (algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1)) | histSigma N M K k.1] ω) +
        rho * eps_k / (γ_seq k.1 - U_f * H_f) := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  obtain ⟨zOf, hzOf⟩ := exists_algZ_factor hN phi f y X lam beta z₁ γ_seq k.isLt.le
  let Φ₁ : ({j : Fin K // (j : ℕ) < k.1} → (Fin M → Fin N)) → (Fin M → Fin N) → ℝ :=
    fun p batch ↦
      ‖(modelProx (sampleObj phi f y lam beta) X (γ_seq k.1) batch (zOf p)).2 - zOf p‖ ^ 2
  let Φ₂ : ({j : Fin K // (j : ℕ) < k.1} → (Fin M → Fin N)) → (Fin M → Fin N) → ℝ :=
    fun p batch ↦
      relaxedMoreauEnv phi f y X lam beta rho
        (modelProx (sampleObj phi f y lam beta) X (γ_seq k.1) batch (zOf p)).2
  have hfun₁ :
      (fun ω' : Fin K → (Fin M → Fin N) ↦
        ‖algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1) -
          algZ phi f y X lam beta z₁ γ_seq ω' k.1‖ ^ 2) =
      fun ω' ↦ Φ₁ (prefixMap K k.1 ω') (ω' ⟨k.1, k.isLt⟩) := by
    ext ω'
    rw [algZ_succ phi f y X lam beta z₁ γ_seq ω' k.isLt, hzOf ω']
  have hfun₂ :
      (fun ω' : Fin K → (Fin M → Fin N) ↦
        relaxedMoreauEnv phi f y X lam beta rho
          (algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1))) =
      fun ω' ↦ Φ₂ (prefixMap K k.1 ω') (ω' ⟨k.1, k.isLt⟩) := by
    ext ω'
    rw [algZ_succ phi f y X lam beta z₁ γ_seq ω' k.isLt, hzOf ω']
  have hce₁ :
      (algBatchMeasure N M K hN)[fun ω' ↦
          ‖algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1) -
            algZ phi f y X lam beta z₁ γ_seq ω' k.1‖ ^ 2 | histSigma N M K k.1] =ᵐ[
        algBatchMeasure N M K hN]
      fun ω ↦ ∫ batch, Φ₁ (prefixMap K k.1 ω) batch ∂(uniformBatchMeasure N M hN) := by
    rw [hfun₁]
    exact condExp_histSigma_eq_integral hN k.isLt Φ₁
  have hce₂ :
      (algBatchMeasure N M K hN)[fun ω' ↦
          relaxedMoreauEnv phi f y X lam beta rho
            (algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1)) | histSigma N M K k.1] =ᵐ[
        algBatchMeasure N M K hN]
      fun ω ↦ ∫ batch, Φ₂ (prefixMap K k.1 ω) batch ∂(uniformBatchMeasure N M hN) := by
    rw [hfun₂]
    exact condExp_histSigma_eq_integral hN k.isLt Φ₂
  refine (hce₁.and hce₂).mono fun ω ⟨h1, h2⟩ ↦ ?_
  rw [h1, h2]
  dsimp only
  have hz_mem : algZ phi f y X lam beta z₁ γ_seq ω k.1 ∈ Optimization.productSet X :=
    algZ_mem phi f y hlam hbeta hM hXc hXn hcont hz₁ γ_seq ω k.1
  have hstab_at :
      IsModelProxStableAt hN (sampleObj phi f y lam beta) X (γ_seq k.1) M hM
        (algZ phi f y X lam beta z₁ γ_seq ω k.1) eps_k := by
    rw [isModelProxStable_def] at hstab
    exact hstab _ hz_mem
  have hstep := pronlmid_step_integral hN hM phi hlam hbeta hrho hγk hXconv hXc hXn hf
    hstab_at
  simpa only [Φ₁, Φ₂, ← hzOf ω] using hstep

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] in
private lemma sum_range_telescope (V : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (V k - V (k + 1)) = V 0 - V K := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma convergence_rate_algZ_of_stability (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {U_f H_f lam beta C_s : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f)
    {M K : ℕ} (hM : 0 < M) (hK : 0 < K) {rho gamma : ℝ}
    (hrho_mu : U_f * H_f < rho) (hgamma_rho : rho < gamma)
    {z₁ : LatentSpace n} (hz₁ : z₁ ∈ Optimization.productSet X)
    (hstab : IsModelProxStable hN (sampleObj phi f y lam beta) X gamma M hM
      (C_s / ((M : ℝ) * min lam (gamma - U_f * H_f)))) :
    let minVal := sInf (relaxedMoreauEnv phi f y X lam beta rho '' Optimization.productSet X)
    let Δ := relaxedMoreauEnv phi f y X lam beta rho z₁ - minVal
    ∫ p : (Fin K → (Fin M → Fin N)) × Fin K,
      ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
        (algZ phi f y X lam beta z₁ (fun _ ↦ gamma) p.1 p.2.1)‖ ^ 2 ∂(algMeasure N M K hN hK) ≤
      2 * rho * (gamma - U_f * H_f) * Δ / ((rho - U_f * H_f) * (K : ℝ)) +
        (2 * C_s) * rho ^ 2 / ((M : ℝ) * (rho - U_f * H_f) * min lam (gamma - U_f * H_f)) := by
  intro minVal Δ
  have hf_tuple := regularObservations_iff.mp hf
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦ (hf_tuple.2.2.1 i).continuous.continuousOn
  set mu := U_f * H_f
  have hmu_nn : 0 ≤ mu := mul_nonneg hf_tuple.1 hf_tuple.2.1
  have hrho_pos : 0 < rho := lt_of_le_of_lt hmu_nn hrho_mu
  have hgamma_mu : mu < gamma := hrho_mu.trans hgamma_rho
  have hrm_pos : 0 < rho - mu := sub_pos.mpr hrho_mu
  have hgm_pos : 0 < gamma - mu := sub_pos.mpr hgamma_mu
  have hgr_nn : 0 ≤ gamma - rho := (sub_pos.mpr hgamma_rho).le
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmin_pos : 0 < min lam (gamma - mu) := lt_min hlam hgm_pos
  let P := algBatchMeasure N M K hN
  let γ_seq : ℕ → ℝ := fun _ ↦ gamma
  let eps := C_s / ((M : ℝ) * min lam (gamma - mu))
  let V : ℕ → ℝ := fun k ↦
    ∫ ω, relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k) ∂P
  let G : ℕ → ℝ := fun k ↦
    ∫ ω, ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
        (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2 ∂P
  have hstep_exp : ∀ k : ℕ, k < K →
      ((rho - mu) / (2 * rho * (gamma - mu))) * G k ≤
        (V k - V (k + 1)) + rho * eps / (gamma - mu) := by
    intro k hk
    have hae := pronlmid_conditional_descent hN hM phi hlam hbeta hrho_pos hXconv hXc hXn hf hz₁
      γ_seq ⟨k, hk⟩ hgamma_mu hstab
    have hae_nn :
        0 ≤ᵐ[P] P[fun ω' ↦
          ‖algZ phi f y X lam beta z₁ γ_seq ω' (k + 1) -
            algZ phi f y X lam beta z₁ γ_seq ω' k‖ ^ 2 | histSigma N M K k] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hae_grad : ∀ᵐ ω ∂P,
        ((rho - mu) / (2 * rho * (gamma - mu))) *
            ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
              (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2 ≤
          relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k) -
            (P[fun ω' ↦ relaxedMoreauEnv phi f y X lam beta rho
                (algZ phi f y X lam beta z₁ γ_seq ω' (k + 1)) | histSigma N M K k] ω) +
            rho * eps / (gamma - mu) := by
      refine (hae.and hae_nn).mono fun ω ⟨hω, hce_nn⟩ ↦ ?_
      have hgrad := gradient_relaxedMoreauEnv_eq hN phi hlam hbeta hrho_mu hXconv hXc hXn hf
        (algZ phi f y X lam beta z₁ γ_seq ω k)
      have hnorm_sq :
          ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
              (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2 =
            rho ^ 2 *
              ‖(relaxedProx phi f y X lam beta rho
                  (algZ phi f y X lam beta z₁ γ_seq ω k)).2 -
                algZ phi f y X lam beta z₁ γ_seq ω k‖ ^ 2 := by
        rw [hgrad, norm_smul, Real.norm_of_nonneg hrho_pos.le, mul_pow, norm_sub_rev]
      have hcoef_eq :
          ((rho - mu) / (2 * rho * (gamma - mu))) *
              ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
                (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2 =
            (rho * (rho - mu) / (2 * (gamma - mu))) *
              ‖(relaxedProx phi f y X lam beta rho
                  (algZ phi f y X lam beta z₁ γ_seq ω k)).2 -
                algZ phi f y X lam beta z₁ γ_seq ω k‖ ^ 2 := by
        rw [hnorm_sq]
        field_simp [hrho_pos.ne', hgm_pos.ne']
      have hterm_nn :
          0 ≤ (rho * (gamma - rho) / (2 * (gamma - mu))) *
            (P[fun ω' ↦
                ‖algZ phi f y X lam beta z₁ γ_seq ω' (k + 1) -
                  algZ phi f y X lam beta z₁ γ_seq ω' k‖ ^ 2 | histSigma N M K k] ω) :=
        mul_nonneg (div_nonneg (mul_nonneg hrho_pos.le hgr_nn) (by positivity)) hce_nn
      dsimp only [γ_seq] at hω hterm_nn
      linarith
    have hint_lhs : Integrable (fun ω ↦
        ((rho - mu) / (2 * rho * (gamma - mu))) *
          ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
            (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2) P :=
      integrable_of_finite_alg P _
    have hint_vk : Integrable (fun ω ↦
        relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k)) P :=
      integrable_of_finite_alg P _
    have hint_ce : Integrable (P[fun ω' ↦
        relaxedMoreauEnv phi f y X lam beta rho
          (algZ phi f y X lam beta z₁ γ_seq ω' (k + 1)) | histSigma N M K k]) P :=
      integrable_condExp
    have hint_sub : Integrable (fun ω ↦
        relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k) -
          (P[fun ω' ↦ relaxedMoreauEnv phi f y X lam beta rho
              (algZ phi f y X lam beta z₁ γ_seq ω' (k + 1)) | histSigma N M K k] ω)) P :=
      hint_vk.sub hint_ce
    have hm := integral_mono_ae hint_lhs (hint_sub.add (integrable_const _)) hae_grad
    dsimp only [Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hint_sub (integrable_const _),
      integral_sub hint_vk hint_ce, integral_condExp (histSigma_le N M K k),
      integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hsum_le :
      ((rho - mu) / (2 * rho * (gamma - mu))) * ∑ k ∈ Finset.range K, G k ≤
        (V 0 - V K) + (K : ℝ) * (rho * eps / (gamma - mu)) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range K, ((rho - mu) / (2 * rho * (gamma - mu))) * G k
        ≤ ∑ k ∈ Finset.range K, ((V k - V (k + 1)) + rho * eps / (gamma - mu)) :=
          Finset.sum_le_sum fun k hk ↦ hstep_exp k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range K, (V k - V (k + 1))) +
            ∑ _k ∈ Finset.range K, (rho * eps / (gamma - mu)) := Finset.sum_add_distrib
      _ = (V 0 - V K) + (K : ℝ) * (rho * eps / (gamma - mu)) := by
          rw [sum_range_telescope, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hV0 : V 0 = relaxedMoreauEnv phi f y X lam beta rho z₁ := by
    dsimp [V]
    simp only [algZ_zero, integral_const, probReal_univ, one_smul]
  have hbdd : BddBelow (relaxedMoreauEnv phi f y X lam beta rho '' Optimization.productSet X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, -, rfl⟩
    exact relaxedMoreauEnv_nonneg hlam.le hbeta.le hrho_pos.le
      (exists_relaxedProx_pair hN phi f y hlam hbeta rho hXc hXn hcont z)
  have hVK_ge : minVal ≤ V K := by
    have hpt : ∀ ω : Fin K → (Fin M → Fin N),
        minVal ≤ relaxedMoreauEnv phi f y X lam beta rho
          (algZ phi f y X lam beta z₁ γ_seq ω K) := by
      intro ω
      refine csInf_le hbdd ⟨algZ phi f y X lam beta z₁ γ_seq ω K, ?_, rfl⟩
      exact algZ_mem phi f y hlam hbeta hM hXc hXn hcont hz₁ γ_seq ω K
    have hm := integral_mono (integrable_const minVal) (integrable_of_finite_alg P _) hpt
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hdelta_le : V 0 - V K ≤ Δ := by
    dsimp [Δ]
    linarith [hV0, hVK_ge]
  have hsum_delta :
      ((rho - mu) / (2 * rho * (gamma - mu))) * ∑ k ∈ Finset.range K, G k ≤
        Δ + (K : ℝ) * (rho * eps / (gamma - mu)) := by
    linarith [hsum_le, hdelta_le]
  have hexp_eq :
      ∫ p : (Fin K → (Fin M → Fin N)) × Fin K,
          ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
            (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1)‖ ^ 2
          ∂(algMeasure N M K hN hK) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G k := by
    rw [algMeasure_def]
    exact ProbabilityTheory.integral_prod_uniformFinMeasure (P := P) hK
      (V := fun k ω ↦ ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
        (algZ phi f y X lam beta z₁ γ_seq ω k)‖ ^ 2)
      (fun k _ ↦ integrable_of_finite_alg P _)
  rw [hexp_eq]
  have hmult := mul_le_mul_of_nonneg_left hsum_delta
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hrho_pos.le) hgm_pos.le)
      (mul_nonneg hrm_pos.le hK_pos.le))
  have hlhs_simp :
      (2 * rho * (gamma - mu) / ((rho - mu) * (K : ℝ))) *
          (((rho - mu) / (2 * rho * (gamma - mu))) * ∑ k ∈ Finset.range K, G k) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G k := by
    field_simp [hrho_pos.ne', hgm_pos.ne', hrm_pos.ne', hK_pos.ne']
  have hrhs_simp :
      (2 * rho * (gamma - mu) / ((rho - mu) * (K : ℝ))) *
          (Δ + (K : ℝ) * (rho * eps / (gamma - mu))) =
        2 * rho * (gamma - mu) * Δ / ((rho - mu) * (K : ℝ)) +
          2 * C_s * rho ^ 2 / ((M : ℝ) * (rho - mu) * min lam (gamma - mu)) := by
    dsimp [eps]
    field_simp [hrho_pos.ne', hgm_pos.ne', hrm_pos.ne', hK_pos.ne', hM_pos.ne', hmin_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hmult
  exact hmult

end ConvergenceProofs

section UniformConvergenceRates

/-- Explicit constant `C` for Theorem 3.10 (`MinibatchGP.tex:742`, Eq. (3.16)),
depending only on `(lam, beta, r, L, U_f, G_f)`. -/
def convergenceConst (lam beta r L U_f G_f : ℝ) : ℝ :=
  2 * stabilityConst lam beta r L U_f G_f

/-- Definitional unfolding of `convergenceConst`. -/
theorem convergenceConst_def (lam beta r L U_f G_f : ℝ) :
    convergenceConst lam beta r L U_f G_f = 2 * stabilityConst lam beta r L U_f G_f := by rfl

/-- Strict positivity of `convergenceConst`. -/
theorem convergenceConst_pos (lam beta r L U_f G_f : ℝ) :
    0 < convergenceConst lam beta r L U_f G_f := by
  rw [convergenceConst_def]
  exact mul_pos zero_lt_two (stabilityConst_pos lam beta r L U_f G_f)

/-- **Repaired Proposition 3.8 with Lemma 3.6 stability rate**
(`MinibatchGP.tex:686-706`, Eq. (3.14) + Eq. (3.11)): there exists `C > 0` depending only on
`(lam, beta, r, L, U_f, G_f)` (quantified strictly prior to all problem data
`(U, N, n, phi, f, y, X, H_f)` as well as `(M, K, ρ, γ_seq, z₁)`) such that for all `0 < M`,
`0 < ρ`, `z₁ ∈ Optimization.productSet X`, and `k : Fin K` with `U_f * H_f < γ_seq k.1`, Eq. (3.14)
holds with `ε_k = C / (M * min lam (γ_seq k.1 - U_f * H_f))`. -/
theorem exists_pronlmid_conditional_descent
    {lam beta r L U_f G_f : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hr : 0 ≤ r) (hGf : 0 ≤ G_f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        {N : ℕ} (hN : 0 < N) {n : Fin N → ℕ}
        (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
        {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
        {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {H_f : ℝ},
        BoundedDualOps phi L →
        (∀ i, Convex ℝ (X i)) →
        (∀ i, IsCompact (X i)) →
        (∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i) →
        Metric.diam (Optimization.productSet X) ≤ r →
        RegularObservations f y X U_f H_f →
        (∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
          x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖) →
        ∀ {M K : ℕ}, 0 < M → ∀ {rho : ℝ}, 0 < rho →
          ∀ {z₁ : LatentSpace n}, z₁ ∈ Optimization.productSet X →
          ∀ (γ_seq : ℕ → ℝ) (k : Fin K), U_f * H_f < γ_seq k.1 →
          let eps_k := C / ((M : ℝ) * min lam (γ_seq k.1 - U_f * H_f))
          ∀ᵐ ω ∂(algBatchMeasure N M K hN),
            (rho * (rho - U_f * H_f) / (2 * (γ_seq k.1 - U_f * H_f))) *
                ‖(relaxedProx phi f y X lam beta rho
                    (algZ phi f y X lam beta z₁ γ_seq ω k.1)).2 -
                  algZ phi f y X lam beta z₁ γ_seq ω k.1‖ ^ 2 +
              (rho * (γ_seq k.1 - rho) / (2 * (γ_seq k.1 - U_f * H_f))) *
                ((algBatchMeasure N M K hN)[fun ω' ↦
                    ‖algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1) -
                      algZ phi f y X lam beta z₁ γ_seq ω' k.1‖ ^ 2 | histSigma N M K k.1] ω) ≤
            relaxedMoreauEnv phi f y X lam beta rho (algZ phi f y X lam beta z₁ γ_seq ω k.1) -
              ((algBatchMeasure N M K hN)[fun ω' ↦
                  relaxedMoreauEnv phi f y X lam beta rho
                    (algZ phi f y X lam beta z₁ γ_seq ω' (k.1 + 1)) | histSigma N M K k.1] ω) +
              rho * eps_k / (γ_seq k.1 - U_f * H_f) := by
  obtain ⟨C, hC, hstab⟩ :=
    exists_isModelProxStable_sampleObj hlam hbeta hr hGf
  refine ⟨C, hC, fun {U} _ _ _ {N} hN {n} phi {f y X H_f} hL hXconv hXc hX0 hdiam hf hf_lip
      {M K} hM {rho} hrho {z₁} hz₁ γ_seq k hγk ↦ ?_⟩
  exact pronlmid_conditional_descent hN hM phi hlam hbeta hrho hXconv hXc (fun i ↦ ⟨0, hX0 i⟩) hf
    hz₁ γ_seq k hγk (hstab hN phi hL hXconv hXc hX0 hdiam hf hf_lip hM hγk)

/-- **Repaired Main Theorem 3.10 (`MinibatchGP.tex:740-762`, Eq. (3.16))**:
under Assumptions 1–2 (`BoundedDualOps`, `RegularObservations`), `0 ∈ X`, `diam X ≤ r`, and
uniform Lipschitz modulus `G_f` of `f` on `X`, there exists a constant `C > 0` depending only on
`(lam, beta, r, L, U_f, G_f)` (quantified strictly prior to all problem data
`(U, N, n, phi, f, y, X, H_f)` as well as `(M, K, ρ, γ, z₁)`) such that for all `0 < M`,
`0 < K`, `U_f * H_f < ρ`, `ρ < γ`, and `z₁ ∈ Optimization.productSet X`, the randomized iterate
`z^{k*}` of Algorithm 1 with constant step size `γ` satisfies
`E[‖∇φ_{1/ρ}(z^{k*})‖²] ≤ 2ρ(γ - μ)Δ / ((ρ - μ)K) + Cρ² / (M(ρ - μ)min{λ, γ - μ})`,
where `Δ = φ_{1/ρ}(z₁) - sInf (φ_{1/ρ} '' Optimization.productSet X)` (`μ = U_f * H_f`). -/
theorem exists_convergence_rate_algZ
    {lam beta r L U_f G_f : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hr : 0 ≤ r) (hGf : 0 ≤ G_f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        {N : ℕ} (hN : 0 < N) {n : Fin N → ℕ}
        (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
        {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
        {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {H_f : ℝ},
        BoundedDualOps phi L →
        (∀ i, Convex ℝ (X i)) →
        (∀ i, IsCompact (X i)) →
        (∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i) →
        Metric.diam (Optimization.productSet X) ≤ r →
        RegularObservations f y X U_f H_f →
        (∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
          x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖) →
        ∀ {M K : ℕ}, 0 < M → ∀ (hK : 0 < K) {rho gamma : ℝ},
          U_f * H_f < rho → rho < gamma →
          ∀ {z₁ : LatentSpace n}, z₁ ∈ Optimization.productSet X →
            let minVal :=
              sInf (relaxedMoreauEnv phi f y X lam beta rho '' Optimization.productSet X)
            let Δ := relaxedMoreauEnv phi f y X lam beta rho z₁ - minVal
            ∫ p : (Fin K → (Fin M → Fin N)) × Fin K,
              ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
                (algZ phi f y X lam beta z₁ (fun _ ↦ gamma) p.1 p.2.1)‖ ^ 2
              ∂(algMeasure N M K hN hK) ≤
              2 * rho * (gamma - U_f * H_f) * Δ / ((rho - U_f * H_f) * (K : ℝ)) +
                C * rho ^ 2 / ((M : ℝ) * (rho - U_f * H_f) * min lam (gamma - U_f * H_f)) := by
  refine ⟨convergenceConst lam beta r L U_f G_f, convergenceConst_pos lam beta r L U_f G_f,
    fun {U} _ _ _ {N} hN {n} phi {f y X H_f} hL hXconv hXc hX0 hdiam hf hf_lip
      {M K} hM hK {rho gamma} hrho_mu hgamma_rho {z₁} hz₁ ↦ ?_⟩
  have hgamma_mu : U_f * H_f < gamma := hrho_mu.trans hgamma_rho
  have hstab := isModelProxStable_sampleObj_stabilityConst hN phi hlam hbeta hr hL hXconv hXc hX0
    hdiam hf hGf hf_lip hM hgamma_mu
  rw [convergenceConst_def]
  exact convergence_rate_algZ_of_stability hN phi hlam hbeta
    hXconv hXc (fun i ↦ ⟨0, hX0 i⟩) hf hM hK hrho_mu
    hgamma_rho hz₁ hstab

/-- Equivalent form of Repaired Main Theorem 3.10 evaluated against any global
minimizer `zStar ∈ Optimization.productSet X` of `relaxedMoreauEnv`
(`exists_isMinOn_relaxedMoreauEnv`), with `Δ = φ_{1/ρ}(z₁) - φ_{1/ρ}(zStar)`. -/
theorem exists_convergence_rate_algZ_at_min
    {lam beta r L U_f G_f : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hr : 0 ≤ r) (hGf : 0 ≤ G_f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        {N : ℕ} (hN : 0 < N) {n : Fin N → ℕ}
        (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
        {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
        {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {H_f : ℝ},
        BoundedDualOps phi L →
        (∀ i, Convex ℝ (X i)) →
        (∀ i, IsCompact (X i)) →
        (∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i) →
        Metric.diam (Optimization.productSet X) ≤ r →
        RegularObservations f y X U_f H_f →
        (∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
          x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖) →
        ∀ {M K : ℕ}, 0 < M → ∀ (hK : 0 < K) {rho gamma : ℝ},
          U_f * H_f < rho → rho < gamma →
          ∀ {z₁ zStar : LatentSpace n}, z₁ ∈ Optimization.productSet X →
            zStar ∈ Optimization.productSet X →
            IsMinOn (relaxedMoreauEnv phi f y X lam beta rho) (Optimization.productSet X) zStar →
            let Δ := relaxedMoreauEnv phi f y X lam beta rho z₁ -
              relaxedMoreauEnv phi f y X lam beta rho zStar
            ∫ p : (Fin K → (Fin M → Fin N)) × Fin K,
              ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
                (algZ phi f y X lam beta z₁ (fun _ ↦ gamma) p.1 p.2.1)‖ ^ 2
              ∂(algMeasure N M K hN hK) ≤
              2 * rho * (gamma - U_f * H_f) * Δ / ((rho - U_f * H_f) * (K : ℝ)) +
                C * rho ^ 2 / ((M : ℝ) * (rho - U_f * H_f) * min lam (gamma - U_f * H_f)) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_convergence_rate_algZ hlam hbeta hr hGf
  refine ⟨C, hC, fun {U} _ _ _ {N} hN {n} phi {f y X H_f} hL hXconv hXc hX0 hdiam hf hf_lip
      {M K} hM hK {rho gamma} hrho hgamma {z₁ zStar} hz₁ hzStar hmin ↦ ?_⟩
  have hminVal :
      sInf (relaxedMoreauEnv phi f y X lam beta rho '' Optimization.productSet X) =
        relaxedMoreauEnv phi f y X lam beta rho zStar := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨relaxedMoreauEnv phi f y X lam beta rho zStar, ?_⟩ ⟨zStar, hzStar, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hmin hz
    · refine le_csInf ⟨_, ⟨zStar, hzStar, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmin hz
  have hb := hmain hN phi hL hXconv hXc hX0 hdiam hf hf_lip hM hK hrho hgamma hz₁
  simpa only [hminVal] using hb

/-- **Algorithm 1 Final Output Representer & KKT Stationarity Rate**
(`MinibatchGP.tex:436, 509-510, 740-762`, Eqs. (2.12) & (3.16)):
with `C` quantified strictly prior to all problem data `(U, N, n, phi, f, y, X, H_f)` as well as
`(M, K, ρ, γ, z₁)`, the final output `(algOutputU, algOutputZ)` of Algorithm 1 satisfies:
1. `algOutputZ ... p.1 p.2 ∈ Optimization.productSet X`,
2. `algOutputU ... p.1 p.2 = representerMap phi Finset.univ lam beta (algOutputZ ... p.1 p.2)`,
3. there exists a normal-cone certificate
   `n_cone p ∈ Optimization.normalCone (Optimization.productSet X) (algOutputZ ... p.1 p.2)` such
   that both `E[‖∇ψ(algOutputZ) + n_cone‖²]` and `E[ρ² ‖z^{k*} - algOutputZ‖²]` satisfy the
   `O(1/K + 1/M)` bound of Theorem 3.10. -/
theorem exists_output_stationarity_rate
    {lam beta r L U_f G_f : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hr : 0 ≤ r) (hGf : 0 ≤ G_f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        {N : ℕ} (hN : 0 < N) {n : Fin N → ℕ}
        (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
        {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
        {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {H_f : ℝ},
        BoundedDualOps phi L →
        (∀ i, Convex ℝ (X i)) →
        (∀ i, IsCompact (X i)) →
        (∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i) →
        Metric.diam (Optimization.productSet X) ≤ r →
        RegularObservations f y X U_f H_f →
        (∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
          x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖) →
        ∀ {M K : ℕ}, 0 < M → ∀ (hK : 0 < K) {rho gamma : ℝ},
          U_f * H_f < rho → rho < gamma →
          ∀ {z₁ : LatentSpace n}, z₁ ∈ Optimization.productSet X →
            let γ_seq : ℕ → ℝ := fun _ ↦ gamma
            let minVal :=
              sInf (relaxedMoreauEnv phi f y X lam beta rho '' Optimization.productSet X)
            let Δ := relaxedMoreauEnv phi f y X lam beta rho z₁ - minVal
            let bound := 2 * rho * (gamma - U_f * H_f) * Δ / ((rho - U_f * H_f) * (K : ℝ)) +
              C * rho ^ 2 / ((M : ℝ) * (rho - U_f * H_f) * min lam (gamma - U_f * H_f))
            (∀ p : (Fin K → (Fin M → Fin N)) × Fin K,
              algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2 ∈ Optimization.productSet X ∧
                algOutputU phi f y X lam beta rho z₁ γ_seq p.1 p.2 =
                  representerMap phi Finset.univ lam beta
                    (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2)) ∧
              ∃ n_cone : ((Fin K → (Fin M → Fin N)) × Fin K) → LatentSpace n,
                (∀ p, n_cone p ∈ Optimization.normalCone (Optimization.productSet X)
                  (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2)) ∧
                (∫ p, ‖gradient (reducedFullObj phi f y lam beta)
                      (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2) + n_cone p‖ ^ 2
                    ∂(algMeasure N M K hN hK) ≤ bound) ∧
                (∫ p, rho ^ 2 *
                    ‖algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1 -
                      algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2‖ ^ 2
                    ∂(algMeasure N M K hN hK) ≤ bound) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_convergence_rate_algZ hlam hbeta hr hGf
  refine ⟨C, hC, fun {U} _ _ _ {N} hN {n} phi {f y X H_f} hL hXconv hXc hX0 hdiam hf hf_lip
      {M K} hM hK {rho gamma} hrho hgamma {z₁} hz₁ ↦ ?_⟩
  intro γ_seq minVal Δ bound
  have hXn : ∀ i, (X i).Nonempty := fun i ↦ ⟨0, hX0 i⟩
  have hf_tuple := regularObservations_iff.mp hf
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦ (hf_tuple.2.2.1 i).continuous.continuousOn
  have hmu_nn : 0 ≤ U_f * H_f := mul_nonneg hf_tuple.1 hf_tuple.2.1
  have hrho_pos : 0 < rho := lt_of_le_of_lt hmu_nn hrho
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hpt : ∀ p : (Fin K → (Fin M → Fin N)) × Fin K,
      algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2 ∈ Optimization.productSet X ∧
        algOutputU phi f y X lam beta rho z₁ γ_seq p.1 p.2 =
          representerMap phi Finset.univ lam beta
            (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2) := by
    intro p
    let zBar := algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1
    have hex := exists_relaxedProx_pair hN phi f y hlam hbeta rho hXc hXn hcont zBar
    have hzHat : (relaxedProx phi f y X lam beta rho zBar).2 ∈ Optimization.productSet X :=
      relaxedProx_snd_mem hex
    have hmin_mb : IsMinOn
        (fun q : U × LatentSpace n ↦
          miniBatchObj phi f y lam beta Finset.univ q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X)
        ((relaxedProx phi f y X lam beta rho zBar).1,
          (relaxedProx phi f y X lam beta rho zBar).2) := by
      intro q hq
      simpa only [miniBatchObj_univ] using isMinOn_relaxedProx hex hq
    exact ⟨hzHat, representer_of_isMinOn_miniBatchObj hlam hbeta huniv rho zBar hzHat hmin_mb⟩
  have hnc_all : ∀ p : (Fin K → (Fin M → Fin N)) × Fin K,
      ∃ nc ∈ Optimization.normalCone (Optimization.productSet X)
          (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2),
        gradient (reducedFullObj phi f y lam beta)
            (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2) + nc =
          gradient (relaxedMoreauEnv phi f y X lam beta rho)
            (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1) := fun p ↦
    exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv hN phi hlam hbeta hrho hXconv hXc
      hXn hf (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1)
  choose n_cone hnc_mem hnc_eq using hnc_all
  have hrate := hmain hN phi hL hXconv hXc hX0 hdiam hf hf_lip hM hK hrho hgamma hz₁
  refine ⟨hpt, n_cone, hnc_mem, ?_, ?_⟩
  · have hcongr :
        (fun p : (Fin K → (Fin M → Fin N)) × Fin K ↦
          ‖gradient (reducedFullObj phi f y lam beta)
              (algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2) + n_cone p‖ ^ 2) =
        fun p ↦ ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
          (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1)‖ ^ 2 := by
      ext p
      rw [hnc_eq p]
    rw [hcongr]
    exact hrate
  · have hcongr :
        (fun p : (Fin K → (Fin M → Fin N)) × Fin K ↦
          rho ^ 2 *
            ‖algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1 -
              algOutputZ phi f y X lam beta rho z₁ γ_seq p.1 p.2‖ ^ 2) =
        fun p ↦ ‖gradient (relaxedMoreauEnv phi f y X lam beta rho)
          (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1)‖ ^ 2 := by
      ext p
      have hg := gradient_relaxedMoreauEnv_eq hN phi hlam hbeta hrho hXconv hXc hXn hf
        (algZ phi f y X lam beta z₁ γ_seq p.1 p.2.1)
      rw [hg, algOutputZ_def, norm_smul, Real.norm_of_nonneg hrho_pos.le, mul_pow]
    rw [hcongr]
    exact hrate

end UniformConvergenceRates

end Papers.arxiv_2306_00307
