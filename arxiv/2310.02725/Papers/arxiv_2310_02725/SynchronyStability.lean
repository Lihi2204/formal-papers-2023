module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Papers.arxiv_2310_02725.PhaseLockedExistence

import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Full Synchrony Existence, Kronecker Jacobians, and Global Stability Criteria

Existence and linear stability of the fully synchronous `1:1` phase-locked state in the averaged
$O(\varepsilon^2)$ phase-isostable oscillator network equations of Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`).

Full synchrony ($\Phi = 0$ with common isostable coordinate $\Psi$ and collective frequency
$\Omega$) is established in two regimes: networks with constant row sums $\sum_j w_{ij} = c$, and
networks whose zero-lag interaction values satisfy $H_1(0) = 0$ and $H_4(0) = 0$. Reindexing the
$2N \times 2N$ block Jacobian $\mathcal{J}$ decomposes it into Kronecker products with the graph
Laplacian $\mathcal{L}$, the identity matrix $I_N$, and the row-sum diagonal matrix. Under
all-to-all coupling $w_{ij} = 1 / N$, the characteristic determinant factors into the rotational
zero mode, the transverse synchrony mode $\kappa + \varepsilon (H_5(0) + H_6(0))$, and $(N - 1)$
copies of the $2 \times 2$ reduced stability matrix $\mathcal{M}(\Psi)$, yielding explicit
trace-determinant, phase-only, and diffusive stability criteria.

## Main declarations

- `Papers.«arxiv-2310.02725».syncReducedMatrix`: $2 \times 2$ reduced stability matrix
  $\mathcal{M}(\Psi)$ governing transverse perturbations under global coupling.
- `Papers.«arxiv-2310.02725».isPhaseLockedState_sync_of_const_rowSum`,
  `isPhaseLockedState_sync_of_zero_interaction`: existence of full synchrony for constant row sums
  and for vanishing zero-lag interactions $H_1(0) = H_4(0) = 0$.
- `Papers.«arxiv-2310.02725».finTwoProdEquivSum`, `plJacobian_sync_const_rowSum`,
  `plJacobian_sync_of_zero_interaction`, `plJacobian_sync_diffusive`: Kronecker-product
  decompositions of `plJacobian` at full synchrony.
- `Papers.«arxiv-2310.02725».det_plJacobian_sync_global_sub_smul_one`,
  `det_plJacobian_sync_global_complex`: real and complex characteristic polynomial factorizations
  for globally coupled full synchrony.
- `Papers.«arxiv-2310.02725».sync_global_stability_iff`, `sync_global_spectral_stability_iff`,
  `sync_global_phaseOnly_stability_iff`, `sync_global_diffusive_stability_iff`: Hurwitz, spectral,
  phase-only, and global linear-diffusive stability characterizations.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:sync}` (`\label{eqs:sync}`, `\label{eq:sync1}`, `\label{eq:sync2}`,
  `\label{eq:synciso}`, `\label{eq:syncomega}`):
  `isPhaseLockedState_sync_of_const_rowSum`, `isPhaseLockedState_sync_of_zero_interaction`.
- `\label{eq:Jconstrows}`, `\label{eq:stabsyncpi}`:
  `finTwoProdEquivSum`, `plJacobian_sync_const_rowSum`,
  `plJacobian_sync_of_zero_interaction`, `plJacobian_sync_diffusive`.
- `\label{eq:M}` and global synchrony stability criteria:
  `syncReducedMatrix`, `det_plJacobian_sync_global_sub_smul_one`,
  `det_plJacobian_sync_global_complex`, `sync_global_stability_iff`,
  `sync_global_spectral_stability_iff`, `sync_global_phaseOnly_stability_iff`,
  `sync_global_diffusive_stability_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Kronecker Matrix

section FullSynchrony

variable {N : ℕ}

/-- Reduced $2 \times 2$ stability matrix $\mathcal{M}(\Psi)$ governing the $(N - 1)$-fold
transverse modes of full synchrony under global coupling $w_{ij} = 1 / N$. -/
noncomputable def syncReducedMatrix (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ε * (deriv H₁ 0 + Ψ * (deriv H₂ 0 + deriv H₃ 0))
    | 0, 1 => ε * H₂ 0
    | 1, 0 => -ε * (deriv H₄ 0 + Ψ * (deriv H₅ 0 + deriv H₆ 0))
    | 1, 1 => κ + ε * H₅ 0

@[simp, grind =]
theorem syncReducedMatrix_apply (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (i j : Fin 2) :
    syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ i j = match i, j with
      | 0, 0 => -ε * (deriv H₁ 0 + Ψ * (deriv H₂ 0 + deriv H₃ 0))
      | 0, 1 => ε * H₂ 0
      | 1, 0 => -ε * (deriv H₄ 0 + Ψ * (deriv H₅ 0 + deriv H₆ 0))
      | 1, 1 => κ + ε * H₅ 0 :=
  rfl

/-- Full synchrony for constant-row-sum connectivity: when every row sum of $w$ equals $c$ and
$\kappa + \varepsilon c (H_5(0) + H_6(0)) \ne 0$, the synchronous state $\Phi = 0$ is a `1:1`
phase-locked state with explicit common isostable coordinate $\Psi$ and collective frequency
$\Omega$. -/
theorem isPhaseLockedState_sync_of_const_rowSum (ω κ ε c : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (hc : ∀ i : Fin N, rowSum w i = c)
    (hdenom : κ + ε * c * (H₅ 0 + H₆ 0) ≠ 0) :
    let Ψ : ℝ := -(ε * c * H₄ 0) / (κ + ε * c * (H₅ 0 + H₆ 0))
    let Ω : ℝ := ω + ε * c * H₁ 0 -
      ε ^ 2 * c ^ 2 * (H₄ 0 * (H₂ 0 + H₃ 0)) / (κ + ε * c * (H₅ 0 + H₆ 0))
    IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ) Ω := by
  intro Ψ Ω
  rw [isPhaseLockedState_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [averagedPhaseRHS_def]
    simp only [Pi.zero_apply, sub_self, ← Finset.sum_mul, ← rowSum_apply, hc i]
    dsimp only [Ψ, Ω]
    field_simp [hdenom]
    ring
  · rw [averagedIsoRHS_def]
    simp only [Pi.zero_apply, sub_self, ← Finset.sum_mul, ← rowSum_apply, hc i]
    dsimp only [Ψ]
    field_simp [hdenom]
    ring

/-- Full synchrony for vanishing zero-lag interactions: if $H_1(0) = 0$ and $H_4(0) = 0$, then
$(\Phi, \Psi, \Omega) = (0, 0, \omega)$ is a synchronous phase-locked state for every connectivity
matrix $w$. -/
theorem isPhaseLockedState_sync_of_zero_interaction (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (hH₁ : H₁ 0 = 0) (hH₄ : H₄ 0 = 0) :
    IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ 0 0 ω := by
  rw [isPhaseLockedState_def]
  constructor <;> intro i <;> simp [averagedPhaseRHS_def, averagedIsoRHS_def, hH₁, hH₄]

/-- Canonical index equivalence between $\mathrm{Fin}\,2 \times \mathrm{Fin}\,N$ and
$\mathrm{Fin}\,N \oplus \mathrm{Fin}\,N$ identifying block-matrix coordinates with Kronecker
product coordinates. -/
def finTwoProdEquivSum (N : ℕ) : Fin 2 × Fin N ≃ Fin N ⊕ Fin N where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl

@[simp, grind =]
theorem finTwoProdEquivSum_apply (N : ℕ) (p : Fin 2 × Fin N) :
    finTwoProdEquivSum N p = if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 :=
  rfl

@[simp, grind =]
theorem finTwoProdEquivSum_symm_apply (N : ℕ) (s : Fin N ⊕ Fin N) :
    (finTwoProdEquivSum N).symm s = Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s :=
  rfl

/-- Kronecker-product decomposition of the synchronous block Jacobian when every row sum of $w$
equals $c$. -/
theorem plJacobian_sync_const_rowSum (κ ε c : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (hc : ∀ i : Fin N, rowSum w i = c) :
    Matrix.reindex (finTwoProdEquivSum N).symm (finTwoProdEquivSum N).symm
        (plJacobian κ ε w H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ)) =
      (-ε) • (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => deriv H₁ 0 + Ψ * (deriv H₂ 0 + deriv H₃ 0) | 0, 1 => H₃ 0
        | 1, 0 => deriv H₄ 0 + Ψ * (deriv H₅ 0 + deriv H₆ 0) | 1, 1 => H₆ 0) ⊗ₖ
          graphLaplacian w +
      (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => ε * c * (H₂ 0 + H₃ 0)
        | 1, 0 => 0 | 1, 1 => κ + ε * c * (H₅ 0 + H₆ 0)) ⊗ₖ
          (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply, hc]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply, hc]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply, hc]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply, hc]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring

/-- Kronecker-product decomposition of the synchronous block Jacobian at $(\Phi, \Psi) = (0, 0)$
for an arbitrary connectivity matrix $w$. -/
theorem plJacobian_sync_of_zero_interaction (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) :
    Matrix.reindex (finTwoProdEquivSum N).symm (finTwoProdEquivSum N).symm
        (plJacobian κ ε w H₁ H₂ H₃ H₄ H₅ H₆ 0 0) =
      (-ε) • (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => deriv H₁ 0 | 0, 1 => H₃ 0
        | 1, 0 => deriv H₄ 0 | 1, 1 => H₆ 0) ⊗ₖ graphLaplacian w +
      (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => κ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
      (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => ε * (H₂ 0 + H₃ 0)
        | 1, 0 => 0 | 1, 1 => ε * (H₅ 0 + H₆ 0)) ⊗ₖ Matrix.diagonal (rowSum w) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring
  · subst hij
    simp [Matrix.reindex_apply, plJacobian_def, ← Finset.sum_mul, ← rowSum_apply]
    ring
  · simp [Matrix.reindex_apply, plJacobian_def, hij]
    ring

/-- Kronecker-product Jacobian at $(\Phi, \Psi) = (0, 0)$ under linear diffusive coupling
identities $H_2(0) = -H_3(0)$ and $H_5(0) = -H_6(0)$. -/
theorem plJacobian_sync_diffusive (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (h23 : H₂ 0 = -H₃ 0) (h56 : H₅ 0 = -H₆ 0) :
    Matrix.reindex (finTwoProdEquivSum N).symm (finTwoProdEquivSum N).symm
        (plJacobian κ ε w H₁ H₂ H₃ H₄ H₅ H₆ 0 0) =
      (-ε) • (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => deriv H₁ 0 | 0, 1 => H₃ 0
        | 1, 0 => deriv H₄ 0 | 1, 1 => H₆ 0) ⊗ₖ graphLaplacian w +
      (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => κ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [plJacobian_sync_of_zero_interaction]
  have hzero : (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => (0 : ℝ) | 0, 1 => ε * (H₂ 0 + H₃ 0)
        | 1, 0 => 0 | 1, 1 => ε * (H₅ 0 + H₆ 0)) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h23, h56]
  rw [hzero, Matrix.zero_kronecker, add_zero]

private lemma det_const_add_smul_one {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} [NeZero N]
    {ζ : R} (hζ : IsPrimitiveRoot ζ N) (a b : R) :
    (Matrix.of (fun _ _ : Fin N ↦ a) + b • (1 : Matrix (Fin N) (Fin N) R)).det =
      (b + (N : R) * a) * b ^ (N - 1) := by
  have hrc : Matrix.of (fun _ _ : Fin N ↦ a) + b • (1 : Matrix (Fin N) (Fin N) R) =
      Matrix.rowCirculant (fun k : Fin N ↦ a + if k = 0 then b else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.rowCirculant_apply]
    · simp [Matrix.rowCirculant_apply, hij, sub_ne_zero.mpr (Ne.symm hij)]
  rw [hrc, Matrix.det_rowCirculant_eq_prod_eval hζ,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ (0 : Fin N))]
  have h0 : (Matrix.circulantPoly (fun k : Fin N ↦ a + if k = 0 then b else 0)).eval
      (ζ ^ ((0 : Fin N) : ℕ)) = b + (N : R) * a := by
    simp only [Fin.val_zero, pow_zero, Matrix.eval_circulantPoly, one_pow, mul_one,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h0]
  congr 1
  have hrest : ∀ j ∈ Finset.univ \ {(0 : Fin N)},
      (Matrix.circulantPoly (fun k : Fin N ↦ a + if k = 0 then b else 0)).eval
        (ζ ^ (j : ℕ)) = b := fun j hj ↦ by
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
      exact hj
    have hζj_ne : ζ ^ (j : ℕ) ≠ 1 := fun h1 ↦
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h)))
        (hζ.dvd_of_pow_eq_one (j : ℕ) h1)) (not_le.mpr j.isLt)
    have hgeom : ∑ k : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ) = 0 := by
      have hmul : (ζ ^ (j : ℕ) - 1) * ∑ k : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (ζ ^ (j : ℕ)) ^ k), mul_comm, geom_sum_mul,
          ← pow_mul, mul_comm (j : ℕ) N, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζj_ne)
    rw [Matrix.eval_circulantPoly]
    have hsplit : ∑ k : Fin N, (a + if k = 0 then b else 0) * (ζ ^ (j : ℕ)) ^ (k : ℕ) =
        a * (∑ k : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ)) +
          ∑ k : Fin N, (if k = 0 then b else 0) * (ζ ^ (j : ℕ)) ^ (k : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hgeom, mul_zero, zero_add]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.val_zero, pow_zero, mul_one]
  rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_sdiff]
  simp

/-- Real characteristic determinant factorization for globally coupled full synchrony: for
$N \ge 1$ and $w_{ij} = 1 / N$, $\det(\mathcal{J} - \mu I_{2N})$ factors as
$(-\mu) (\kappa + \varepsilon (H_5(0) + H_6(0)) - \mu)
  \det(\mathcal{M}(\Psi) - \mu I_2)^{N-1}$. -/
theorem det_plJacobian_sync_global_sub_smul_one {N : ℕ} (hN : 1 ≤ N)
    (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ μ : ℝ) :
    (plJacobian κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ) - μ • 1).det =
      (-μ) * (κ + ε * (H₅ 0 + H₆ 0) - μ) *
        (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ - μ • 1).det ^ (N - 1) := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a₁ : ℝ := ε * (deriv H₁ 0 + Ψ * (deriv H₂ 0 + deriv H₃ 0))
  let a₂ : ℝ := ε * H₃ 0
  let a₃ : ℝ := ε * (deriv H₄ 0 + Ψ * (deriv H₅ 0 + deriv H₆ 0))
  let a₄ : ℝ := ε * H₆ 0
  let d₁ : ℝ := -a₁ - μ
  let d₂ : ℝ := ε * H₂ 0
  let d₃ : ℝ := -a₃
  let d₄ : ℝ := κ + ε * H₅ 0 - μ
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / N
  have hJ_sq : J * J = J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hB1 :
      jacBlock1 ε (globalCoupling N) H₁ H₂ H₃ 0 (fun _ ↦ Ψ) - μ • 1 = a₁ • J + d₁ • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, jacBlock1_apply, globalCoupling_apply, Pi.zero_apply,
        xiTheta_apply, sub_self, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.add_apply, J, Matrix.of_apply, a₁, d₁, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]
      ring
    · simp only [Matrix.sub_apply, jacBlock1_apply, globalCoupling_apply, Pi.zero_apply,
        xiTheta_apply, sub_self, hij, ↓reduceIte, sub_zero, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, Matrix.add_apply, add_zero, J,
        Matrix.of_apply, a₁]
      ring
  have hB2 : jacBlock2 ε (globalCoupling N) H₂ H₃ 0 = a₂ • J + d₂ • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [jacBlock2_apply, globalCoupling_apply, Pi.zero_apply, sub_self, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.add_apply,
        Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, a₂, d₂]
      field_simp [hN0]
    · simp only [jacBlock2_apply, globalCoupling_apply, Pi.zero_apply, sub_self, hij, ↓reduceIte,
        add_zero, Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul,
        Matrix.one_apply_ne hij, mul_zero, a₂]
      ring
  have hB3 : jacBlock3 ε (globalCoupling N) H₄ H₅ H₆ 0 (fun _ ↦ Ψ) = a₃ • J + d₃ • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [jacBlock3_apply, globalCoupling_apply, Pi.zero_apply, xiPsi_apply, sub_self,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one, a₃, d₃]
      field_simp [hN0]
      ring
    · simp only [jacBlock3_apply, globalCoupling_apply, Pi.zero_apply, xiPsi_apply, sub_self, hij,
        ↓reduceIte, sub_zero, Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply,
        smul_eq_mul, Matrix.one_apply_ne hij, mul_zero, add_zero, a₃]
      ring
  have hB4 : jacBlock4 κ ε (globalCoupling N) H₅ H₆ 0 - μ • 1 = a₄ • J + d₄ • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, jacBlock4_apply, globalCoupling_apply, Pi.zero_apply, sub_self,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply, J,
        Matrix.of_apply, a₄, d₄]
      field_simp [hN0]
      ring
    · simp only [Matrix.sub_apply, jacBlock4_apply, globalCoupling_apply, Pi.zero_apply, sub_self,
        hij, ↓reduceIte, add_zero, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, sub_zero, Matrix.add_apply, J, Matrix.of_apply, a₄]
      ring
  have hcomm : Commute (a₃ • J + d₃ • (1 : Matrix (Fin N) (Fin N) ℝ)) (a₄ • J + d₄ • 1) := by
    rw [Commute, SemiconjBy]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hJ_sq,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [plJacobian_def, fromBlocks_sub_smul_one, hB1, hB2, hB3, hB4,
    Matrix.det_fromBlocks_of_commute_bottom hcomm]
  set M₀ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun _ _ : Fin N ↦
      ((a₁ * a₄ + a₁ * d₄ + d₁ * a₄) - (a₂ * a₃ + a₂ * d₃ + d₂ * a₃)) / N) +
      (d₁ * d₄ - d₂ * d₃) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hcomb : (a₁ • J + d₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (a₄ • J + d₄ • 1) -
      (a₂ • J + d₂ • 1) * (a₃ • J + d₃ • 1) = M₀ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hJ_sq,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [M₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      J, smul_eq_mul]
    ring
  rw [hcomb]
  have hC : ((M₀.det : ℝ) : ℂ) =
      (((-μ) * (κ + ε * (H₅ 0 + H₆ 0) - μ) *
        (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ - μ • 1).det ^ (N - 1) : ℝ) : ℂ) := by
    have hmap : ((M₀.det : ℝ) : ℂ) = (M₀.map Complex.ofReal).det :=
      RingHom.map_det (algebraMap ℝ ℂ) M₀
    rw [hmap]
    have hmat : M₀.map Complex.ofReal =
        Matrix.of (fun _ _ : Fin N ↦
          ((((a₁ * a₄ + a₁ * d₄ + d₁ * a₄) - (a₂ * a₃ + a₂ * d₃ + d₂ * a₃)) / N : ℝ) : ℂ)) +
          (((d₁ * d₄ - d₂ * d₃ : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [M₀, hij]
    rw [hmat, det_const_add_smul_one (Complex.isPrimitiveRoot_exp N (NeZero.ne N))]
    have hdetM : (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ - μ • 1).det = d₁ * d₄ - d₂ * d₃ := by
      rw [Matrix.det_fin_two]
      simp [a₁, a₃, d₁, d₂, d₃, d₄]
    have hfirst : (d₁ * d₄ - d₂ * d₃) +
        (N : ℝ) * (((a₁ * a₄ + a₁ * d₄ + d₁ * a₄) - (a₂ * a₃ + a₂ * d₃ + d₂ * a₃)) / N) =
        (-μ) * (κ + ε * (H₅ 0 + H₆ 0) - μ) := by
      have hmulN : (N : ℝ) *
          (((a₁ * a₄ + a₁ * d₄ + d₁ * a₄) - (a₂ * a₃ + a₂ * d₃ + d₂ * a₃)) / N) =
          (a₁ * a₄ + a₁ * d₄ + d₁ * a₄) - (a₂ * a₃ + a₂ * d₃ + d₂ * a₃) := by
        field_simp [hN0]
      rw [hmulN]
      dsimp only [a₁, a₂, a₃, a₄, d₁, d₂, d₃, d₄]
      ring
    rw [hdetM]
    exact_mod_cast congrArg (· * (d₁ * d₄ - d₂ * d₃) ^ (N - 1)) hfirst
  exact Complex.ofReal_injective hC

/-- Complex characteristic determinant factorization for globally coupled full synchrony: for
$N \ge 1$ and $\mu \in \mathbb{C}$,
$\det(\mathcal{J}_{\mathbb{C}} - \mu I_{2N}) =
  (-\mu) (\kappa + \varepsilon (H_5(0) + H_6(0)) - \mu)
  \det(\mathcal{M}(\Psi)_{\mathbb{C}} - \mu I_2)^{N-1}$. -/
theorem det_plJacobian_sync_global_complex {N : ℕ} (hN : 1 ≤ N)
    (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (μ : ℂ) :
    ((plJacobian κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ)).map Complex.ofReal -
        μ • 1).det =
      (-μ) * ((κ + ε * (H₅ 0 + H₆ 0) : ℝ) - μ) *
        ((syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^
          (N - 1) := by
  let J := plJacobian κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ)
  let M := syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ
  let P : Polynomial ℝ := (J.map Polynomial.C - (Polynomial.X : Polynomial ℝ) • 1).det
  let Q : Polynomial ℝ := (-Polynomial.X) *
    (Polynomial.C (κ + ε * (H₅ 0 + H₆ 0)) - Polynomial.X) *
    (M.map Polynomial.C - (Polynomial.X : Polynomial ℝ) • 1).det ^ (N - 1)
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro r
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
      Matrix.eval_det_map_C_sub_X_smul_one]
    exact det_plJacobian_sync_global_sub_smul_one hN κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ r
  have haeval := congrArg (Polynomial.aeval μ) hPQ
  have hmap_det : ∀ {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ),
      Polynomial.aeval μ (A.map Polynomial.C - (Polynomial.X : Polynomial ℝ) • 1).det =
        (A.map Complex.ofReal - μ • 1).det := fun A ↦ by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  dsimp only [P] at haeval
  rw [hmap_det J] at haeval
  simpa only [Q, map_mul, map_neg, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    hmap_det M, Complex.coe_algebraMap] using haeval

/-- Trace-determinant linear stability criterion for globally coupled full synchrony. -/
theorem sync_global_stability_iff (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    (κ + ε * (H₅ 0 + H₆ 0) < 0 ∧ (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).IsHurwitzStable) ↔
      κ + ε * (H₅ 0 + H₆ 0) < 0 ∧
      (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).trace < 0 ∧
      0 < (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).det := by
  rw [Matrix.isHurwitzStable_fin_two_iff]

/-- Spectral characterization of transverse linear stability for globally coupled full synchrony
when $N \ge 2$. -/
theorem sync_global_spectral_stability_iff {N : ℕ} (hN : 2 ≤ N)
    (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    (∀ μ : ℂ,
      (((κ + ε * (H₅ 0 + H₆ 0) : ℝ) - μ) *
        ((syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^
          (N - 1)) = 0
      → μ.re < 0) ↔
      κ + ε * (H₅ 0 + H₆ 0) < 0 ∧
      (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).trace < 0 ∧
      0 < (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).det := by
  have hN1 : N - 1 ≠ 0 := by omega
  let M := syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ
  have hMchar : ∀ μ : ℂ, (M.map Complex.ofReal - μ • 1).det = Polynomial.aeval μ M.charpoly := by
    intro μ
    have hmat :
        M.map Complex.ofReal - μ • 1 = -(Matrix.scalar (Fin 2) μ - M.map Complex.ofReal) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, ← Matrix.eval_charpoly]
    have hmap : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [← Matrix.isHurwitzStable_fin_two_iff, Matrix.isHurwitzStable_iff]
  constructor
  · intro hall
    refine ⟨by simpa using hall ((κ + ε * (H₅ 0 + H₆ 0) : ℝ) : ℂ) (by simp), fun μ hμ ↦ hall μ ?_⟩
    rw [hMchar μ, hμ, zero_pow hN1, mul_zero]
  · rintro ⟨hκ, hM⟩ μ hμ
    rw [mul_eq_zero, pow_eq_zero_iff hN1] at hμ
    rcases hμ with hlin | hdet
    · simpa [(sub_eq_zero.mp hlin).symm] using hκ
    · exact hM μ (hMchar μ ▸ hdet)

/-- Phase-only reduction of globally coupled synchrony stability: when $H_2, \ldots, H_6$ vanish
and $\kappa < 0$, transverse stability holds if and only if $-\varepsilon H_1'(0) < 0$. -/
theorem sync_global_phaseOnly_stability_iff {κ ε : ℝ} (hκ : κ < 0) (H₁ : ℝ → ℝ) (Ψ : ℝ) :
    (κ + ε * ((0 : ℝ) + 0) < 0 ∧
      (syncReducedMatrix κ ε H₁ 0 0 0 0 0 Ψ).trace < 0 ∧
      0 < (syncReducedMatrix κ ε H₁ 0 0 0 0 0 Ψ).det) ↔
      -ε * deriv H₁ 0 < 0 := by
  have htr : (syncReducedMatrix κ ε H₁ 0 0 0 0 0 Ψ).trace = -ε * deriv H₁ 0 + κ := by
    rw [Matrix.trace_fin_two]
    simp
  have hdet : (syncReducedMatrix κ ε H₁ 0 0 0 0 0 Ψ).det = (-ε * deriv H₁ 0) * κ := by
    rw [Matrix.det_fin_two]
    simp
  rw [htr, hdet]
  exact ⟨fun ⟨_, _, hpos⟩ ↦ by nlinarith, fun hneg ↦
    ⟨by linarith, by linarith, mul_pos_of_neg_of_neg hneg hκ⟩⟩

/-- Global linear-diffusive coupling specialization: when $H_5(0) = -H_6(0)$ and $\Psi = 0$,
transverse stability reduces to $\kappa < 0$,
$\kappa + \varepsilon H_5(0) - \varepsilon H_1'(0) < 0$, and
$0 < -\varepsilon H_1'(0) (\kappa + \varepsilon H_5(0)) + \varepsilon^2 H_2(0) H_4'(0)$. -/
theorem sync_global_diffusive_stability_iff (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (h56 : H₅ 0 = -H₆ 0) :
    (κ + ε * (H₅ 0 + H₆ 0) < 0 ∧
      (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ 0).trace < 0 ∧
      0 < (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ 0).det) ↔
      κ < 0 ∧ κ + ε * H₅ 0 - ε * deriv H₁ 0 < 0 ∧
      0 < -ε * deriv H₁ 0 * (κ + ε * H₅ 0) + ε ^ 2 * H₂ 0 * deriv H₄ 0 := by
  have htr : (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ 0).trace =
      κ + ε * H₅ 0 - ε * deriv H₁ 0 := by
    rw [Matrix.trace_fin_two]
    simp only [syncReducedMatrix_apply, zero_mul, add_zero]
    ring
  have hdet : (syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ 0).det =
      -ε * deriv H₁ 0 * (κ + ε * H₅ 0) + ε ^ 2 * H₂ 0 * deriv H₄ 0 := by
    rw [Matrix.det_fin_two]
    simp only [syncReducedMatrix_apply, zero_mul, add_zero]
    ring
  rw [htr, hdet, h56]
  simp only [neg_add_cancel, mul_zero, add_zero]

end FullSynchrony

end Papers.arxiv_2310_02725
