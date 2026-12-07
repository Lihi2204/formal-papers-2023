module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.SectorEmbeddings
public import Papers.arxiv_2303_05908.SingleVortexHamiltonian

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Many-Vortex Free Hamiltonian, Continuous Spectrum, Propagator, and Energy Uncertainty

Formalization of the second-quantized many-vortex free Hamiltonian $\hat{H}_0 =
\mathrm{d}\Gamma(\hat{H}_1)$, $N$-vortex dispersion relation and absence of point eigenvalues,
thin energy-shell approximate eigenvectors, free unitary propagator
$e^{-i\tau \hat{H}_0 / \hbar}$ with exact $N$-vortex sector conservation, initial single-vortex
pure state $|\boldsymbol{1}_f\rangle$, and strictly positive initial energy and Heisenberg time
uncertainties from Sections 3–5 of S. V. Talalov, *The turbulence development at its initial
stage: a scenario based on the idea of vortices decay* (`arXiv:2303.05908v3`,
https://arxiv.org/abs/2303.05908), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.freeVortexHamiltonian`,
  `Papers.arxiv_2303_05908.isSelfAdjoint_freeVortexHamiltonian`,
  `Papers.arxiv_2303_05908.isNonnegative_freeVortexHamiltonian`,
  `Papers.arxiv_2303_05908.symProdVec`,
  `Papers.arxiv_2303_05908.freeVortexHamiltonian_sectorIncl_symProdVec`: free Hamiltonian
  $\hat{H}_0$ and sector action on symmetrized $N$-vortex product states.
* `Papers.arxiv_2303_05908.multiVortexDispersion`,
  `Papers.arxiv_2303_05908.multiMomentumDispersionOp`,
  `Papers.arxiv_2303_05908.multiMomentumDispersionOp_no_eigenvalues`,
  `Papers.arxiv_2303_05908.multiMomentumDispersionOp_energyShell_approx`: $N$-vortex dispersion
  operator, absence of point eigenvalues for $N \ge 1$ and $\mu_0 > 0$, and thin energy-shell
  approximate-eigenvector bound.
* `Papers.arxiv_2303_05908.freePropagator`,
  `Papers.arxiv_2303_05908.freePropagator_eq_pvmUnitaryGroup`,
  `Papers.arxiv_2303_05908.freePropagator_map_vortexSectorSubmodule`: unitary time-evolution
  group $e^{-i\tau \hat{H}_0 / \hbar}$ and exact $N$-vortex sector invariance.
* `Papers.arxiv_2303_05908.initialVortexState`,
  `Papers.arxiv_2303_05908.norm_initialVortexState_eq_one_iff`,
  `Papers.arxiv_2303_05908.initialVortexState_coveringCreateMode_eq`,
  `Papers.arxiv_2303_05908.initialEnergyMean`,
  `Papers.arxiv_2303_05908.initialEnergySecondMoment`,
  `Papers.arxiv_2303_05908.initialEnergyUncertainty`,
  `Papers.arxiv_2303_05908.initialEnergyUncertainty_pos`,
  `Papers.arxiv_2303_05908.heisenbergTimeUncertainty`: initial pure state
  $|\boldsymbol{1}_f\rangle$, energy moments, strict positivity $\delta\mathcal{E}_f > 0$, and
  time scale $\delta t = \hbar / \delta\mathcal{E}_f$.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`),
Section 3, Section 4, and
Section 5 (initial energy spread $\delta\mathcal{E}_f$ and Heisenberg time scale $\delta t$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

namespace Papers.arxiv_2303_05908

/-! ### 1. Many-Vortex Free Hamiltonian and Symmetrized Sector Action -/

section FreeHamiltonian

/-- Many-vortex free Hamiltonian $\hat{H}_0 = \mathrm{d}\Gamma(\hat{H}_1)$ on `VortexFockSpace`. -/
def freeVortexHamiltonian (μ₀ β₂ t₀ ℏ : ℝ) : VortexFockSpace →ₗ.[ℂ] VortexFockSpace :=
  SymmetricFock.dGamma (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ)

/-- Unfolding lemma for `freeVortexHamiltonian`. -/
theorem freeVortexHamiltonian_def (μ₀ β₂ t₀ ℏ : ℝ) :
    freeVortexHamiltonian μ₀ β₂ t₀ ℏ =
      SymmetricFock.dGamma (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
        (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) := by rfl

/-- Self-adjointness of the many-vortex free Hamiltonian $\hat{H}_0$. -/
theorem isSelfAdjoint_freeVortexHamiltonian (μ₀ β₂ t₀ ℏ : ℝ) :
    IsSelfAdjoint (freeVortexHamiltonian μ₀ β₂ t₀ ℏ) :=
  SymmetricFock.isSelfAdjoint_dGamma _ _

/-- Non-negativity of $\hat{H}_0$ when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$. -/
theorem isNonnegative_freeVortexHamiltonian {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (hω : 0 ≤ β₂ * ℏ / t₀) :
    (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).IsNonnegative :=
  SymmetricFock.isNonnegative_dGamma _ (isNonnegative_singleVortexHamiltonian hμ hω)

/-- $N$-vortex free energy dispersion
$\frac{1}{2\mu_0}\sum_{j} \|\boldsymbol{p}_j\|^2 +
\frac{\beta_2 \hbar}{t_0}\sum_{j} (n_j + \frac{1}{2})$. -/
def multiVortexDispersion (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    (p : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N → ℕ) : ℝ :=
  (1 / (2 * μ₀)) * ∑ j : Fin N, ‖p j‖ ^ 2 + (β₂ * ℏ / t₀) * ∑ j : Fin N, ((n j : ℝ) + 1 / 2)

/-- Unfolding lemma for `multiVortexDispersion`. -/
theorem multiVortexDispersion_def (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    (p : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N → ℕ) :
    multiVortexDispersion μ₀ β₂ t₀ ℏ N p n =
      (1 / (2 * μ₀)) * ∑ j : Fin N, ‖p j‖ ^ 2 +
        (β₂ * ℏ / t₀) * ∑ j : Fin N, ((n j : ℝ) + 1 / 2) := by rfl

/-- `multiVortexDispersion` equals the sum of single-vortex dispersions over all $N$ vortices. -/
theorem multiVortexDispersion_eq_sum_singleVortexDispersion (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    (p : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N → ℕ) :
    multiVortexDispersion μ₀ β₂ t₀ ℏ N p n =
      ∑ j : Fin N, singleVortexDispersion μ₀ β₂ t₀ ℏ (p j) (n j) := by
  rw [multiVortexDispersion_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [singleVortexDispersion_def, one_div_mul_eq_div]

/-- Non-negativity of `multiVortexDispersion` when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$. -/
theorem multiVortexDispersion_nonneg {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀) (hω : 0 ≤ β₂ * ℏ / t₀)
    (N : ℕ) (p : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N → ℕ) :
    0 ≤ multiVortexDispersion μ₀ β₂ t₀ ℏ N p n := by
  rw [multiVortexDispersion_eq_sum_singleVortexDispersion]
  exact Finset.sum_nonneg fun j _ ↦ singleVortexDispersion_nonneg hμ hω (p j) (n j)

private def genSymProdVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ {N : ℕ}, (Fin N → H) → SymmetricFock.SymSector H N
  | 0, _ => SymmetricFock.symPow 0 (0 : H)
  | N + 1, f => (((Real.sqrt (N + 1 : ℝ))⁻¹ : ℝ) : ℂ) •
      SymmetricFock.createSector N (f 0) (genSymProdVec (fun j : Fin N ↦ f j.succ))

private lemma genSymProdVec_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) (g : H) : genSymProdVec (fun _ : Fin N ↦ g) = SymmetricFock.symPow N g := by
  induction N with
  | zero => exact SymmetricFock.symPow_zero_eq_const 0 g
  | succ m ih =>
    dsimp only [genSymProdVec]
    rw [ih, SymmetricFock.createSector_symPow_self, smul_smul]
    have hne : (Real.sqrt (m + 1 : ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]

private lemma genSymMap_symProdVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : ℕ) (B : H →L[ℂ] H) (f : Fin N → H) :
    SymmetricFock.symMap N B (genSymProdVec f) = genSymProdVec (fun j ↦ B (f j)) := by
  induction N with
  | zero => simp [genSymProdVec]
  | succ m ih =>
    dsimp only [genSymProdVec]
    rw [map_smul, SymmetricFock.symMap_createSector, ih]

private lemma genSymProdVec_mem_dGammaSectorOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : ℕ) (f : Fin N → H) (hf : ∀ j, f j ∈ A.domain) :
    genSymProdVec f ∈ (SymmetricFock.dGammaSectorOp A hA N).domain := by
  induction N with
  | zero =>
    dsimp only [genSymProdVec]
    exact (SymmetricFock.symPow_mem_dGammaSectorOp hA A.domain.zero_mem 0).1
  | succ m ih =>
    dsimp only [genSymProdVec]
    have hcr := SymmetricFock.dGammaSectorOp_createSector_sub hA m (hf 0)
      ⟨genSymProdVec (fun j ↦ f j.succ), ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)⟩
    exact (SymmetricFock.dGammaSectorOp A hA (m + 1)).domain.smul_mem _ hcr.1

private lemma genDGammaSectorOp_symProdVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : ℕ) (f : Fin N → H) (hf : ∀ j, f j ∈ A.domain) :
    SymmetricFock.dGammaSectorOp A hA N
        ⟨genSymProdVec f, genSymProdVec_mem_dGammaSectorOp A hA N f hf⟩ =
      ∑ j : Fin N, genSymProdVec (Function.update f j (A ⟨f j, hf j⟩)) := by
  induction N with
  | zero =>
    have h0 := SymmetricFock.symPow_mem_dGammaSectorOp hA A.domain.zero_mem 0
    have harg : (⟨genSymProdVec f, genSymProdVec_mem_dGammaSectorOp A hA 0 f hf⟩ :
        (SymmetricFock.dGammaSectorOp A hA 0).domain) =
        ⟨SymmetricFock.symPow 0 0, h0.1⟩ := Subtype.ext rfl
    rw [harg, h0.2]; ext; simp
  | succ m ih =>
    let f' : Fin m → H := fun j ↦ f j.succ
    let hf' : ∀ j : Fin m, f' j ∈ A.domain := fun j ↦ hf j.succ
    have hdom' := genSymProdVec_mem_dGammaSectorOp A hA m f' hf'
    have hcr := SymmetricFock.dGammaSectorOp_createSector_sub hA m (hf 0) ⟨genSymProdVec f', hdom'⟩
    let c : ℂ := (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ)
    have harg : (⟨genSymProdVec f, genSymProdVec_mem_dGammaSectorOp A hA (m + 1) f hf⟩ :
        (SymmetricFock.dGammaSectorOp A hA (m + 1)).domain) =
        c • ⟨SymmetricFock.createSector m (f 0) (genSymProdVec f'), hcr.1⟩ := Subtype.ext rfl
    have hsmul : SymmetricFock.dGammaSectorOp A hA (m + 1)
        ⟨genSymProdVec f, genSymProdVec_mem_dGammaSectorOp A hA (m + 1) f hf⟩ =
        c • SymmetricFock.dGammaSectorOp A hA (m + 1)
          ⟨SymmetricFock.createSector m (f 0) (genSymProdVec f'), hcr.1⟩ :=
      (congrArg (SymmetricFock.dGammaSectorOp A hA (m + 1)) harg).trans
        ((SymmetricFock.dGammaSectorOp A hA (m + 1)).map_smul c _)
    rw [hsmul, sub_eq_iff_eq_add.mp hcr.2, ih f' hf', map_sum, smul_add, Finset.smul_sum,
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · change c • SymmetricFock.createSector m (A ⟨f 0, hf 0⟩) (genSymProdVec f') =
        genSymProdVec (Function.update f 0 (A ⟨f 0, hf 0⟩))
      dsimp only [genSymProdVec]
      rw [Function.update_self]
      refine congrArg (c • ·) (congrArg (SymmetricFock.createSector m (A ⟨f 0, hf 0⟩))
        (congrArg genSymProdVec (funext fun j ↦ ?_)))
      exact (Function.update_of_ne (Fin.succ_ne_zero j) (A ⟨f 0, hf 0⟩) f).symm
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c • SymmetricFock.createSector m (f 0)
          (genSymProdVec (Function.update f' j (A ⟨f' j, hf' j⟩))) =
        genSymProdVec (Function.update f j.succ (A ⟨f j.succ, hf j.succ⟩))
      dsimp only [genSymProdVec]
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      refine congrArg (c • ·) (congrArg (SymmetricFock.createSector m (f 0))
        (congrArg genSymProdVec (funext fun k ↦ ?_)))
      rcases eq_or_ne k j with rfl | hkj
      · simp [f']
      · simp [f', hkj, show k.succ ≠ j.succ from fun h ↦ hkj (Fin.succ_inj.mp h)]

/-- Normalized symmetrized $N$-vortex product state
$f_0 \vee f_1 \vee \dots \vee f_{N-1} \in \boldsymbol{H}_N$. -/
def symProdVec {N : ℕ} (f : Fin N → SingleVortexHilbert) : VortexSector N := genSymProdVec f

/-- Unfolding lemma for `symProdVec` at `N = 0`. -/
theorem symProdVec_zero (f : Fin 0 → SingleVortexHilbert) :
    symProdVec f = SymmetricFock.symPow 0 (0 : SingleVortexHilbert) := by rfl

/-- Unfolding lemma for `symProdVec` at `N + 1`. -/
theorem symProdVec_succ (N : ℕ) (f : Fin (N + 1) → SingleVortexHilbert) :
    symProdVec f = (((Real.sqrt (N + 1 : ℝ))⁻¹ : ℝ) : ℂ) •
      SymmetricFock.createSector N (f 0) (symProdVec (fun j : Fin N ↦ f j.succ)) := by rfl

/-- Constant-tuple evaluation of `symProdVec`. -/
@[simp] theorem symProdVec_const (N : ℕ) (g : SingleVortexHilbert) :
    symProdVec (fun _ : Fin N ↦ g) = SymmetricFock.symPow N g := genSymProdVec_const N g

/-- Action of `SymmetricFock.symMap N B` on a symmetrized $N$-vortex product state. -/
theorem symMap_symProdVec (N : ℕ) (B : SingleVortexHilbert →L[ℂ] SingleVortexHilbert)
    (f : Fin N → SingleVortexHilbert) :
    SymmetricFock.symMap N B (symProdVec f) = symProdVec (fun j ↦ B (f j)) :=
  genSymMap_symProdVec N B f

/-- Every symmetrized $N$-vortex product state `symProdVec f` with $f_j \in \mathcal{D}(A)$ lies
in the sector domain $\mathcal{D}(\mathrm{d}\Gamma_N(A))$. -/
theorem symProdVec_mem_dGammaSectorOp (A : SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert)
    (hA : IsSelfAdjoint A) (N : ℕ) (f : Fin N → SingleVortexHilbert)
    (hf : ∀ j, f j ∈ A.domain) :
    symProdVec f ∈ (SymmetricFock.dGammaSectorOp A hA N).domain :=
  genSymProdVec_mem_dGammaSectorOp A hA N f hf

/-- Sector generator Leibniz rule
$\mathrm{d}\Gamma_N(A)(f_0 \vee \dots \vee f_{N-1}) =
\sum_{j=0}^{N-1} f_0 \vee \dots \vee A f_j \vee \dots \vee f_{N-1}$. -/
theorem dGammaSectorOp_symProdVec (A : SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert)
    (hA : IsSelfAdjoint A) (N : ℕ) (f : Fin N → SingleVortexHilbert)
    (hf : ∀ j, f j ∈ A.domain) :
    SymmetricFock.dGammaSectorOp A hA N
        ⟨symProdVec f, symProdVec_mem_dGammaSectorOp A hA N f hf⟩ =
      ∑ j : Fin N, symProdVec (Function.update f j (A ⟨f j, hf j⟩)) :=
  genDGammaSectorOp_symProdVec A hA N f hf

private lemma genSectorIncl_mem_dGamma_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (N : ℕ)
    {ψ : SymmetricFock.SymSector H N} (hψ : ψ ∈ (SymmetricFock.dGammaSectorOp A hA N).domain) :
    SymmetricFock.sectorIncl N ψ ∈ (SymmetricFock.dGamma A hA).domain := by
  rw [SymmetricFock.dGamma_def, SymmetricFock.lpDirectSum_domain,
    SymmetricFock.mem_lpDirectSumDomain_iff]
  have hdom : ∀ k : ℕ, SymmetricFock.sectorIncl N ψ k ∈
      (SymmetricFock.dGammaSectorOp A hA k).domain := fun k ↦ by
    rcases eq_or_ne k N with rfl | hk
    · simpa using hψ
    · rw [SymmetricFock.sectorIncl_apply_of_ne hk]
      exact (SymmetricFock.dGammaSectorOp A hA k).domain.zero_mem
  refine ⟨hdom, summable_of_ne_finset_zero (s := {N}) fun k hk ↦ ?_⟩
  have hkN : k ≠ N := Finset.notMem_singleton.mp hk
  have hzero : (⟨SymmetricFock.sectorIncl N ψ k, hdom k⟩ :
      (SymmetricFock.dGammaSectorOp A hA k).domain) = 0 :=
    Subtype.ext (SymmetricFock.sectorIncl_apply_of_ne hkN ψ)
  rw [show (SymmetricFock.dGammaSectorOp A hA k) ⟨SymmetricFock.sectorIncl N ψ k, hdom k⟩ = 0
    from by rw [hzero]; exact map_zero _, norm_zero, zero_pow two_ne_zero]

private lemma genDGamma_sectorIncl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (N : ℕ)
    {ψ : SymmetricFock.SymSector H N} (hψ : ψ ∈ (SymmetricFock.dGammaSectorOp A hA N).domain) :
    SymmetricFock.dGamma A hA
        ⟨SymmetricFock.sectorIncl N ψ, genSectorIncl_mem_dGamma_domain A hA N hψ⟩ =
      SymmetricFock.sectorIncl N (SymmetricFock.dGammaSectorOp A hA N ⟨ψ, hψ⟩) := by
  have hmem₀ := genSectorIncl_mem_dGamma_domain A hA N hψ
  have hmem : SymmetricFock.sectorIncl N ψ ∈
      (SymmetricFock.lpDirectSum (SymmetricFock.dGammaSectorOp A hA)).domain := by
    rwa [SymmetricFock.dGamma_def] at hmem₀
  obtain ⟨hdom, _⟩ := (SymmetricFock.mem_lpDirectSumDomain_iff).mp hmem
  rw [SymmetricFock.linearPMap_congr_apply (SymmetricFock.dGamma_def A hA) hmem₀ hmem]
  refine lp.ext (funext fun k ↦ ?_)
  rw [SymmetricFock.lpDirectSum_apply _ ⟨SymmetricFock.sectorIncl N ψ, hmem⟩ k (hdom k)]
  rcases eq_or_ne k N with rfl | hk
  · simp only [SymmetricFock.sectorIncl_apply_same]
  · have hzero : (⟨SymmetricFock.sectorIncl N ψ k, hdom k⟩ :
        (SymmetricFock.dGammaSectorOp A hA k).domain) = 0 :=
      Subtype.ext (SymmetricFock.sectorIncl_apply_of_ne hk ψ)
    rw [show (SymmetricFock.dGammaSectorOp A hA k) ⟨SymmetricFock.sectorIncl N ψ k, hdom k⟩ = 0
      from by rw [hzero]; exact map_zero _, SymmetricFock.sectorIncl_apply_of_ne hk]

/-- Sector embedding `SymmetricFock.sectorIncl N` maps sector-Hamiltonian domain vectors into
$\mathcal{D}(\hat{H}_0)$. -/
theorem sectorIncl_mem_freeVortexHamiltonian_domain (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    {ψ : VortexSector N}
    (hψ : ψ ∈ (SymmetricFock.dGammaSectorOp (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N).domain) :
    SymmetricFock.sectorIncl N ψ ∈ (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain :=
  genSectorIncl_mem_dGamma_domain (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N hψ

/-- Action of $\hat{H}_0$ on a sector vector `SymmetricFock.sectorIncl N ψ`. -/
theorem freeVortexHamiltonian_sectorIncl (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    {ψ : VortexSector N}
    (hψ : ψ ∈ (SymmetricFock.dGammaSectorOp (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N).domain) :
    freeVortexHamiltonian μ₀ β₂ t₀ ℏ
        ⟨SymmetricFock.sectorIncl N ψ,
          sectorIncl_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ N hψ⟩ =
      SymmetricFock.sectorIncl N
        (SymmetricFock.dGammaSectorOp (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
          (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N ⟨ψ, hψ⟩) :=
  genDGamma_sectorIncl (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N hψ

/-- Exact action of $\hat{H}_0$ on an $N$-vortex product state
$\mathrm{sectorIncl}\,N\,\big(\bigvee_{j=1}^N (\varphi_j \otimes |n_j\rangle)\big)$ with
$\varphi_j \in \mathcal{D}(\hat{\boldsymbol{p}}^2)$. -/
theorem freeVortexHamiltonian_sectorIncl_symProdVec (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ)
    (φ : Fin N → MomentumHilbert) (hφ : ∀ j : Fin N, φ j ∈ momentumSqOp.domain)
    (n : Fin N → ℕ) :
    let f : Fin N → SingleVortexHilbert := fun j ↦ singleVortexKet (φ j) (oscKet (n j))
    ∃ hdom : SymmetricFock.sectorIncl N (symProdVec f) ∈ (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain,
      freeVortexHamiltonian μ₀ β₂ t₀ ℏ ⟨SymmetricFock.sectorIncl N (symProdVec f), hdom⟩ =
        ∑ j : Fin N, SymmetricFock.sectorIncl N (symProdVec (Function.update f j
          (singleVortexKet
            (((2 * μ₀ : ℝ)⁻¹ : ℂ) • momentumSqOp ⟨φ j, hφ j⟩ +
              (((β₂ * ℏ / t₀) * ((n j : ℝ) + 1 / 2) : ℝ) : ℂ) • φ j)
            (oscKet (n j))))) := by
  intro f
  have hf : ∀ j : Fin N, f j ∈ (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain :=
    fun j ↦ singleVortexKet_oscKet_mem_domain μ₀ β₂ t₀ ℏ (n j) (hφ j)
  have hsec := symProdVec_mem_dGammaSectorOp (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N f hf
  refine ⟨sectorIncl_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ N hsec, ?_⟩
  rw [freeVortexHamiltonian_sectorIncl μ₀ β₂ t₀ ℏ N hsec,
    dGammaSectorOp_symProdVec (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) N f hf, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singleVortexHamiltonian_singleVortexKet_oscKet μ₀ β₂ t₀ ℏ (n j) (hφ j)]

end FreeHamiltonian

/-! ### 2. Multi-Vortex Momentum Dispersion Multiplier and Continuous Spectrum -/

section ContinuousSpectrum

/-- $N$-vortex momentum-space dispersion multiplier operator
$\mathcal{E}(\boldsymbol{p}_1, \dots, \boldsymbol{p}_N; n_1, \dots, n_N)$ on
$L^2((\mathbb{R}^3)^N; \mathbb{C})$. -/
def multiMomentumDispersionOp (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ) (n : Fin N → ℕ) :
    MeasureTheory.Lp ℂ 2 (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) →ₗ.[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) :=
  MeasureTheory.l2MultOp (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3)))
    (fun p : Fin N → EuclideanSpace ℝ (Fin 3) ↦ (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ))

/-- Unfolding lemma for `multiMomentumDispersionOp`. -/
theorem multiMomentumDispersionOp_def (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ) (n : Fin N → ℕ) :
    multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n =
      MeasureTheory.l2MultOp (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3)))
        (fun p : Fin N → EuclideanSpace ℝ (Fin 3) ↦
          (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ)) := by rfl

private lemma continuous_multiVortexDispersion (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ) (n : Fin N → ℕ) :
    Continuous (fun p : Fin N → EuclideanSpace ℝ (Fin 3) ↦
      multiVortexDispersion μ₀ β₂ t₀ ℏ N p n) := by
  dsimp only [multiVortexDispersion]; fun_prop

/-- Self-adjointness of `multiMomentumDispersionOp`. -/
theorem isSelfAdjoint_multiMomentumDispersionOp (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ) (n : Fin N → ℕ) :
    IsSelfAdjoint (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n) :=
  MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
    (continuous_multiVortexDispersion μ₀ β₂ t₀ ℏ N n).measurable.aemeasurable

/-- Non-negativity of `multiMomentumDispersionOp` when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$.
-/
theorem isNonnegative_multiMomentumDispersionOp {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (hω : 0 ≤ β₂ * ℏ / t₀) (N : ℕ) (n : Fin N → ℕ) :
    (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n).IsNonnegative :=
  isNonnegative_l2MultOp_ofReal volume fun p ↦ multiVortexDispersion_nonneg hμ hω N p n

/-- Almost-everywhere evaluation of `multiMomentumDispersionOp`. -/
theorem multiMomentumDispersionOp_apply_ae (μ₀ β₂ t₀ ℏ : ℝ) (N : ℕ) (n : Fin N → ℕ)
    (Ψ : (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n).domain) :
    (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n Ψ :
        (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[volume]
      fun p : Fin N → EuclideanSpace ℝ (Fin 3) ↦
        (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ) *
          (Ψ : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) p :=
  MeasureTheory.l2MultOp_apply_ae _ _ Ψ

private lemma volume_norm_sq_eq_zero (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} = 0 := by
  rcases lt_or_ge c 0 with hc | hc
  · have hemp : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg ‖p‖]
    rw [hemp, measure_empty]
  · have hsph : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt c) := by
      ext p; simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
      exact ⟨fun hp ↦ by rw [← Real.sqrt_sq (norm_nonneg p), hp],
        fun hp ↦ by rw [hp, Real.sq_sqrt hc]⟩
    rw [hsph]
    exact MeasureTheory.Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt c)

private lemma volume_multiVortexDispersion_levelSet_eq_zero {μ₀ : ℝ} (hμ : 0 < μ₀)
    (β₂ t₀ ℏ : ℝ) {N : ℕ} (hN : 1 ≤ N) (n : Fin N → ℕ) (lam : ℝ) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3)))
      {p | multiVortexDispersion μ₀ β₂ t₀ ℏ N p n = lam} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let S : Set (Fin (m + 1) → E) := {p | multiVortexDispersion μ₀ β₂ t₀ ℏ (m + 1) p n = lam}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_multiVortexDispersion μ₀ β₂ t₀ ℏ (m + 1) n)
      continuous_const).measurableSet
  let e : (Fin (m + 1) → E) ≃ᵐ E × (Fin m → E) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0
  have he_pre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext p; simp
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0
  have hvol : (volume : Measure (Fin (m + 1) → E)) S =
      ((volume : Measure E).prod (volume : Measure (Fin m → E))) (e.symm ⁻¹' S) := by
    rw [← he_pre]; exact hmp.measure_preimage_equiv (e.symm ⁻¹' S)
  change (volume : Measure (Fin (m + 1) → E)) S = 0
  rw [hvol, MeasureTheory.Measure.prod_apply_symm (e.symm.measurable hS_meas)]
  have hslice : ∀ q : Fin m → E,
      (volume : Measure E) ((fun p₀ : E ↦ (p₀, q)) ⁻¹' (e.symm ⁻¹' S)) = 0 := fun q ↦ by
    let E_int : ℝ := (β₂ * ℏ / t₀) * ∑ j : Fin (m + 1), ((n j : ℝ) + 1 / 2)
    let S_q : ℝ := ∑ j : Fin m, ‖q j‖ ^ 2
    let c : ℝ := 2 * μ₀ * (lam - E_int) - S_q
    have hset : (fun p₀ : E ↦ (p₀, q)) ⁻¹' (e.symm ⁻¹' S) = {p₀ : E | ‖p₀‖ ^ 2 = c} := by
      ext p₀
      have he0 : (e.symm (p₀, q)) 0 = p₀ := congrArg Prod.fst (e.apply_symm_apply (p₀, q))
      have hsum_p : ∑ j : Fin (m + 1), ‖(e.symm (p₀, q)) j‖ ^ 2 = ‖p₀‖ ^ 2 + S_q := by
        dsimp only [S_q]; rw [Fin.sum_univ_succ, he0]; congr 1
      change multiVortexDispersion μ₀ β₂ t₀ ℏ (m + 1) (e.symm (p₀, q)) n = lam ↔ ‖p₀‖ ^ 2 = c
      rw [multiVortexDispersion_def, hsum_p]
      change (1 / (2 * μ₀)) * (‖p₀‖ ^ 2 + S_q) + E_int = lam ↔
        ‖p₀‖ ^ 2 = 2 * μ₀ * (lam - E_int) - S_q
      have h2μ : (2 * μ₀ : ℝ) ≠ 0 := by positivity
      field_simp [h2μ]; constructor <;> intro h <;> linarith
    rw [hset]; exact volume_norm_sq_eq_zero c
  simp [hslice]

/-- Absence of point eigenvalues (purely continuous spectrum) for the $N$-vortex momentum
dispersion operator `multiMomentumDispersionOp` when $N \ge 1$ and $\mu_0 > 0$. -/
theorem multiMomentumDispersionOp_no_eigenvalues {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    {N : ℕ} (hN : 1 ≤ N) (n : Fin N → ℕ) (lam : ℝ)
    (Ψ : (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n).domain)
    (hΨ : multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n Ψ =
      (lam : ℂ) • (Ψ : MeasureTheory.Lp ℂ 2
        (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3))))) :
    (Ψ : MeasureTheory.Lp ℂ 2 (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3)))) = 0 := by
  let μN : Measure (Fin N → EuclideanSpace ℝ (Fin 3)) := volume
  have hae_app := multiMomentumDispersionOp_apply_ae μ₀ β₂ t₀ ℏ N n Ψ
  have hae_eq : ((multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n Ψ : Lp ℂ 2 μN) :
      (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[μN]
      (((lam : ℂ) • (Ψ : Lp ℂ 2 μN) : Lp ℂ 2 μN) :
        (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun x : Lp ℂ 2 μN ↦ (x : _ → ℂ)) hΨ)
  have hae_ne : ∀ᵐ p : Fin N → EuclideanSpace ℝ (Fin 3) ∂μN,
      multiVortexDispersion μ₀ β₂ t₀ ℏ N p n ≠ lam := ae_iff.mpr
    (by simpa [μN] using volume_multiVortexDispersion_levelSet_eq_zero hμ β₂ t₀ ℏ hN n lam)
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [hae_app, hae_eq, MeasureTheory.Lp.coeFn_smul (lam : ℂ) (Ψ : Lp ℂ 2 μN),
    hae_ne, MeasureTheory.Lp.coeFn_zero ℂ 2 μN] with p happ heq hsmul hne hzero
  rw [hzero, Pi.zero_apply]
  have hmul : (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ) * (Ψ : _ → ℂ) p =
      (lam : ℂ) * (Ψ : _ → ℂ) p := by rw [← happ, heq, hsmul, Pi.smul_apply, smul_eq_mul]
  have hsub : ((multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ) - (lam : ℂ)) * (Ψ : _ → ℂ) p = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦
    hne (Complex.ofReal_injective (sub_eq_zero.mp h0))

/-- Thin energy-shell approximate-eigenvector bound for `multiMomentumDispersionOp`: any $L^2$
wavepacket $\Psi$ vanishing almost everywhere outside the shell
$\{|\mathcal{E}(\boldsymbol{p}; n) - \mathcal{E}| \le \delta\}$ belongs to the operator domain and
satisfies $\|(\hat{\mathcal{E}} - \mathcal{E})\Psi\| \le \delta \|\Psi\|$. -/
theorem multiMomentumDispersionOp_energyShell_approx (μ₀ β₂ t₀ ℏ ℰ δ : ℝ)
    (N : ℕ) (n : Fin N → ℕ)
    (Ψ : MeasureTheory.Lp ℂ 2 (volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3))))
    (hsupp : ∀ᵐ p ∂(volume : Measure (Fin N → EuclideanSpace ℝ (Fin 3))),
      |multiVortexDispersion μ₀ β₂ t₀ ℏ N p n - ℰ| ≤ δ ∨
        (Ψ : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) p = 0) :
    ∃ hΨ : Ψ ∈ (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n).domain,
      ‖multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n ⟨Ψ, hΨ⟩ - (ℰ : ℂ) • Ψ‖ ≤ δ * ‖Ψ‖ := by
  let μN : Measure (Fin N → EuclideanSpace ℝ (Fin 3)) := volume
  have hasm : AEStronglyMeasurable
      (fun p ↦ (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ) * (Ψ : _ → ℂ) p) μN :=
    (Complex.continuous_ofReal.comp
      (continuous_multiVortexDispersion μ₀ β₂ t₀ ℏ N n)).aestronglyMeasurable.mul
      (MeasureTheory.Lp.aestronglyMeasurable Ψ)
  have hdom_mem : MemLp
      (fun p ↦ (multiVortexDispersion μ₀ β₂ t₀ ℏ N p n : ℂ) * (Ψ : _ → ℂ) p) 2 μN := by
    refine MeasureTheory.MemLp.mono'
      ((MeasureTheory.Lp.memLp Ψ).norm.const_mul (|ℰ| + δ)) hasm ?_
    filter_upwards [hsupp] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases hp with hshell | hzero
    · have habs : |multiVortexDispersion μ₀ β₂ t₀ ℏ N p n| ≤ |ℰ| + δ := by
        calc |multiVortexDispersion μ₀ β₂ t₀ ℏ N p n|
            = |(multiVortexDispersion μ₀ β₂ t₀ ℏ N p n - ℰ) + ℰ| := by ring_nf
          _ ≤ |multiVortexDispersion μ₀ β₂ t₀ ℏ N p n - ℰ| + |ℰ| := abs_add_le _ _
          _ ≤ |ℰ| + δ := by linarith
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    · rw [hzero, norm_zero, mul_zero, mul_zero]
  have hΨ : Ψ ∈ (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n).domain := by
    rw [multiMomentumDispersionOp_def, MeasureTheory.l2MultOp_domain,
      MeasureTheory.mem_l2MultOpDomain_iff]
    exact hdom_mem
  refine ⟨hΨ, MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [multiMomentumDispersionOp_apply_ae μ₀ β₂ t₀ ℏ N n ⟨Ψ, hΨ⟩,
    MeasureTheory.Lp.coeFn_sub (multiMomentumDispersionOp μ₀ β₂ t₀ ℏ N n ⟨Ψ, hΨ⟩) ((ℰ : ℂ) • Ψ),
    MeasureTheory.Lp.coeFn_smul (ℰ : ℂ) Ψ, hsupp] with p happ hsub hsmul hp
  rw [hsub, Pi.sub_apply, happ, hsmul, Pi.smul_apply, smul_eq_mul, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases hp with hshell | hzero
  · exact mul_le_mul_of_nonneg_right hshell (norm_nonneg _)
  · rw [hzero, norm_zero, mul_zero, mul_zero]

end ContinuousSpectrum

/-! ### 3. Free Unitary Propagator and Sector Conservation -/

section FreePropagator

/-- Free unitary time-evolution propagator $e^{-i \tau \hat{H}_0 / \hbar}$ on `VortexFockSpace`
for elapsed time $\tau \in \mathbb{R}$. -/
def freePropagator (μ₀ β₂ t₀ ℏ τ : ℝ) : VortexFockSpace ≃ₗᵢ[ℂ] VortexFockSpace :=
  SymmetricFock.secondQuantUnitary
    (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ))

/-- Unfolding lemma for `freePropagator`. -/
theorem freePropagator_def (μ₀ β₂ t₀ ℏ τ : ℝ) :
    freePropagator μ₀ β₂ t₀ ℏ τ =
      SymmetricFock.secondQuantUnitary
        (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
          (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ)) := by rfl

/-- Identification of `freePropagator` with the spectral unitary group of $\hat{H}_0$ at
parameter $-\tau / \hbar$. -/
theorem freePropagator_eq_pvmUnitaryGroup (μ₀ β₂ t₀ ℏ τ : ℝ) (Ψ : VortexFockSpace) :
    freePropagator μ₀ β₂ t₀ ℏ τ Ψ =
      SymmetricFock.pvmUnitaryGroup
        ((freeVortexHamiltonian μ₀ β₂ t₀ ℏ).spectralPVM
          (isSelfAdjoint_freeVortexHamiltonian μ₀ β₂ t₀ ℏ))
        (-τ / ℏ) Ψ :=
  (SymmetricFock.pvmUnitaryGroup_dGamma_eq_secondQuantUnitary
    (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ) Ψ).symm

private lemma genPvmUnitaryEquiv_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    SymmetricFock.pvmUnitaryEquiv A hA 0 = LinearIsometryEquiv.refl ℂ H :=
  LinearIsometryEquiv.ext fun x ↦
    DFunLike.congr_fun ((SymmetricFock.pvmUnitaryGroup (A.spectralPVM hA)).map_zero) x

private lemma genPvmUnitaryEquiv_add_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (s t : ℝ) :
    SymmetricFock.pvmUnitaryEquiv A hA (s + t) =
      (SymmetricFock.pvmUnitaryEquiv A hA t).trans (SymmetricFock.pvmUnitaryEquiv A hA s) :=
  LinearIsometryEquiv.ext fun x ↦
    DFunLike.congr_fun ((SymmetricFock.pvmUnitaryGroup (A.spectralPVM hA)).map_add s t) x

private lemma genSymEquiv_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) :
    SymmetricFock.symEquiv n (LinearIsometryEquiv.refl ℂ H) =
      LinearIsometryEquiv.refl ℂ (SymmetricFock.SymSector H n) :=
  LinearIsometryEquiv.ext fun ψ ↦
    DFunLike.congr_fun (SymmetricFock.symMap_id (H := H) n) ψ

private lemma genSymEquiv_trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (U V : H ≃ₗᵢ[ℂ] H) :
    SymmetricFock.symEquiv n (U.trans V) =
      (SymmetricFock.symEquiv n U).trans (SymmetricFock.symEquiv n V) :=
  LinearIsometryEquiv.ext fun ψ ↦
    DFunLike.congr_fun
      (SymmetricFock.symMap_comp n V.toContinuousLinearEquiv.toContinuousLinearMap
        U.toContinuousLinearEquiv.toContinuousLinearMap) ψ

private lemma genSecondQuantUnitary_refl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    SymmetricFock.secondQuantUnitary (LinearIsometryEquiv.refl ℂ H) =
      LinearIsometryEquiv.refl ℂ (SymmetricFock.SymFock H) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ lp.ext (funext fun n ↦ ?_)
  rw [SymmetricFock.secondQuantUnitary_apply, genSymEquiv_refl]
  rfl

private lemma genSecondQuantUnitary_trans_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U V : H ≃ₗᵢ[ℂ] H) (Ψ : SymmetricFock.SymFock H) :
    SymmetricFock.secondQuantUnitary (U.trans V) Ψ =
      SymmetricFock.secondQuantUnitary V (SymmetricFock.secondQuantUnitary U Ψ) := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [SymmetricFock.secondQuantUnitary_apply, genSymEquiv_trans]
  rfl

private lemma genSecondQuantUnitary_trans {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U V : H ≃ₗᵢ[ℂ] H) :
    SymmetricFock.secondQuantUnitary (U.trans V) =
      (SymmetricFock.secondQuantUnitary U).trans (SymmetricFock.secondQuantUnitary V) :=
  LinearIsometryEquiv.ext (genSecondQuantUnitary_trans_apply U V)

private lemma genSecondQuantUnitary_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    (SymmetricFock.secondQuantUnitary U).symm = SymmetricFock.secondQuantUnitary U.symm := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, ← genSecondQuantUnitary_trans_apply,
    LinearIsometryEquiv.symm_trans_self, genSecondQuantUnitary_refl]
  rfl

private lemma genPvmUnitaryEquiv_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : ℝ) :
    (SymmetricFock.pvmUnitaryEquiv A hA s).symm = SymmetricFock.pvmUnitaryEquiv A hA (-s) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  have h := congrArg (fun U : H ≃ₗᵢ[ℂ] H ↦ U x) (genPvmUnitaryEquiv_add_eq A hA s (-s))
  rw [add_neg_cancel, genPvmUnitaryEquiv_zero_eq, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq] at h
  exact h

private lemma genSecondQuantUnitary_sectorIncl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (N : ℕ) (ψ : SymmetricFock.SymSector H N) :
    SymmetricFock.secondQuantUnitary U (SymmetricFock.sectorIncl N ψ) =
      SymmetricFock.sectorIncl N (SymmetricFock.symEquiv N U ψ) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [SymmetricFock.secondQuantUnitary_apply]
  rcases eq_or_ne k N with rfl | hk
  · rw [SymmetricFock.sectorIncl_apply_same, SymmetricFock.sectorIncl_apply_same]
  · rw [SymmetricFock.sectorIncl_apply_of_ne hk, map_zero, SymmetricFock.sectorIncl_apply_of_ne hk]

/-- Identity law at $\tau = 0$: `freePropagator μ₀ β₂ t₀ ℏ 0 = id`. -/
@[simp] theorem freePropagator_zero (μ₀ β₂ t₀ ℏ : ℝ) :
    freePropagator μ₀ β₂ t₀ ℏ 0 = LinearIsometryEquiv.refl ℂ VortexFockSpace := by
  rw [freePropagator_def, neg_zero, zero_div, genPvmUnitaryEquiv_zero_eq,
    genSecondQuantUnitary_refl]

/-- Group composition law for `freePropagator` as unitary equivalences. -/
theorem freePropagator_add (μ₀ β₂ t₀ ℏ τ₁ τ₂ : ℝ) :
    freePropagator μ₀ β₂ t₀ ℏ (τ₁ + τ₂) =
      (freePropagator μ₀ β₂ t₀ ℏ τ₂).trans (freePropagator μ₀ β₂ t₀ ℏ τ₁) := by
  rw [freePropagator_def μ₀ β₂ t₀ ℏ (τ₁ + τ₂), freePropagator_def μ₀ β₂ t₀ ℏ τ₂,
    freePropagator_def μ₀ β₂ t₀ ℏ τ₁,
    show -(τ₁ + τ₂) / ℏ = (-τ₁ / ℏ) + (-τ₂ / ℏ) by ring,
    genPvmUnitaryEquiv_add_eq, genSecondQuantUnitary_trans]

/-- Pointwise group composition law for `freePropagator`. -/
@[simp] theorem freePropagator_add_apply (μ₀ β₂ t₀ ℏ τ₁ τ₂ : ℝ) (Ψ : VortexFockSpace) :
    freePropagator μ₀ β₂ t₀ ℏ (τ₁ + τ₂) Ψ =
      freePropagator μ₀ β₂ t₀ ℏ τ₁ (freePropagator μ₀ β₂ t₀ ℏ τ₂ Ψ) :=
  DFunLike.congr_fun (freePropagator_add μ₀ β₂ t₀ ℏ τ₁ τ₂) Ψ

/-- Time-reversal / adjoint identity for `freePropagator`. -/
@[simp] theorem freePropagator_symm (μ₀ β₂ t₀ ℏ τ : ℝ) :
    (freePropagator μ₀ β₂ t₀ ℏ τ).symm = freePropagator μ₀ β₂ t₀ ℏ (-τ) := by
  rw [freePropagator_def μ₀ β₂ t₀ ℏ τ, freePropagator_def μ₀ β₂ t₀ ℏ (-τ),
    genSecondQuantUnitary_symm, genPvmUnitaryEquiv_neg]
  congr 2; ring

/-- Strong orbit continuity of `τ ↦ freePropagator μ₀ β₂ t₀ ℏ τ Ψ`. -/
theorem continuous_freePropagator_orbit (μ₀ β₂ t₀ ℏ : ℝ) (Ψ : VortexFockSpace) :
    Continuous (fun τ : ℝ ↦ freePropagator μ₀ β₂ t₀ ℏ τ Ψ) := by
  have h_eq : (fun τ : ℝ ↦ freePropagator μ₀ β₂ t₀ ℏ τ Ψ) =
      fun τ : ℝ ↦ SymmetricFock.pvmUnitaryGroup
        ((freeVortexHamiltonian μ₀ β₂ t₀ ℏ).spectralPVM
          (isSelfAdjoint_freeVortexHamiltonian μ₀ β₂ t₀ ℏ)) (-τ / ℏ) Ψ :=
    funext fun τ ↦ freePropagator_eq_pvmUnitaryGroup μ₀ β₂ t₀ ℏ τ Ψ
  rw [h_eq]
  exact ((SymmetricFock.pvmUnitaryGroup
    ((freeVortexHamiltonian μ₀ β₂ t₀ ℏ).spectralPVM
      (isSelfAdjoint_freeVortexHamiltonian μ₀ β₂ t₀ ℏ))).continuous_orbit Ψ).comp
    (continuous_neg.div_const ℏ)

/-- Joint continuity of `(τ, Ψ) ↦ freePropagator μ₀ β₂ t₀ ℏ τ Ψ`. -/
theorem continuous_freePropagator_uncurry (μ₀ β₂ t₀ ℏ : ℝ) :
    Continuous (fun p : ℝ × VortexFockSpace ↦ freePropagator μ₀ β₂ t₀ ℏ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, Ψ₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have horb : ContinuousAt (fun τ : ℝ ↦ freePropagator μ₀ β₂ t₀ ℏ τ Ψ₀) τ₀ :=
    (continuous_freePropagator_orbit μ₀ β₂ t₀ ℏ Ψ₀).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp horb (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨τ, Ψ⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hτ : dist τ τ₀ < δ := lt_of_lt_of_le hp.1 (min_le_left _ _)
  have hΨ : dist Ψ Ψ₀ < ε / 2 := lt_of_lt_of_le hp.2 (min_le_right _ _)
  calc dist (freePropagator μ₀ β₂ t₀ ℏ τ Ψ) (freePropagator μ₀ β₂ t₀ ℏ τ₀ Ψ₀)
      ≤ dist (freePropagator μ₀ β₂ t₀ ℏ τ Ψ) (freePropagator μ₀ β₂ t₀ ℏ τ Ψ₀) +
          dist (freePropagator μ₀ β₂ t₀ ℏ τ Ψ₀) (freePropagator μ₀ β₂ t₀ ℏ τ₀ Ψ₀) :=
        dist_triangle _ _ _
    _ = dist Ψ Ψ₀ + dist (freePropagator μ₀ β₂ t₀ ℏ τ Ψ₀) (freePropagator μ₀ β₂ t₀ ℏ τ₀ Ψ₀) := by
        rw [(freePropagator μ₀ β₂ t₀ ℏ τ).isometry.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hΨ (hball hτ)
    _ = ε := add_halves ε

/-- Exact $N$-vortex sector invariance under `freePropagator`. -/
theorem freePropagator_sectorIncl (μ₀ β₂ t₀ ℏ τ : ℝ) (N : ℕ) (ψ : VortexSector N) :
    freePropagator μ₀ β₂ t₀ ℏ τ (SymmetricFock.sectorIncl N ψ) =
      SymmetricFock.sectorIncl N
        (SymmetricFock.symEquiv N
          (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
            (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ)) ψ) := by
  rw [freePropagator_def, genSecondQuantUnitary_sectorIncl]

/-- Exact $N$-vortex sector invariance under `(freePropagator μ₀ β₂ t₀ ℏ τ).symm`. -/
theorem freePropagator_symm_sectorIncl (μ₀ β₂ t₀ ℏ τ : ℝ) (N : ℕ) (ψ : VortexSector N) :
    (freePropagator μ₀ β₂ t₀ ℏ τ).symm (SymmetricFock.sectorIncl N ψ) =
      SymmetricFock.sectorIncl N
        (SymmetricFock.symEquiv N
          (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
            (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (τ / ℏ)) ψ) := by
  rw [freePropagator_symm, freePropagator_sectorIncl, neg_neg]

/-- Subspace of `VortexFockSpace` consisting of $N$-vortex states. -/
def vortexSectorSubmodule (N : ℕ) : Submodule ℂ VortexFockSpace :=
  LinearMap.range (SymmetricFock.sectorIncl (H := SingleVortexHilbert) N).toLinearMap

/-- Unfolding lemma for `vortexSectorSubmodule`. -/
theorem vortexSectorSubmodule_def (N : ℕ) :
    vortexSectorSubmodule N =
      LinearMap.range (SymmetricFock.sectorIncl (H := SingleVortexHilbert) N).toLinearMap := by rfl

private lemma genSecondQuantUnitary_map_range_sectorIncl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (N : ℕ) :
    Submodule.map (SymmetricFock.secondQuantUnitary U).toLinearMap
        (LinearMap.range (SymmetricFock.sectorIncl (H := H) N).toLinearMap) =
      LinearMap.range (SymmetricFock.sectorIncl (H := H) N).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
    change SymmetricFock.secondQuantUnitary U (SymmetricFock.sectorIncl N ψ) ∈ _
    rw [genSecondQuantUnitary_sectorIncl]; exact ⟨SymmetricFock.symEquiv N U ψ, rfl⟩
  · rintro _ ⟨ψ, rfl⟩
    refine ⟨SymmetricFock.sectorIncl N ((SymmetricFock.symEquiv N U).symm ψ), ⟨_, rfl⟩, ?_⟩
    change SymmetricFock.secondQuantUnitary U
      (SymmetricFock.sectorIncl N ((SymmetricFock.symEquiv N U).symm ψ)) = _
    rw [genSecondQuantUnitary_sectorIncl]
    exact congrArg (SymmetricFock.sectorIncl N) ((SymmetricFock.symEquiv N U).apply_symm_apply ψ)

/-- Exact invariance of `vortexSectorSubmodule N` under `freePropagator`. -/
theorem freePropagator_map_vortexSectorSubmodule (μ₀ β₂ t₀ ℏ τ : ℝ) (N : ℕ) :
    Submodule.map (freePropagator μ₀ β₂ t₀ ℏ τ).toLinearMap (vortexSectorSubmodule N) =
      vortexSectorSubmodule N := by
  rw [freePropagator_def, vortexSectorSubmodule_def]
  exact genSecondQuantUnitary_map_range_sectorIncl _ N

/-- Action of `freePropagator` on a symmetrized $N$-vortex product state. -/
theorem freePropagator_sectorIncl_symProdVec (μ₀ β₂ t₀ ℏ τ : ℝ) (N : ℕ)
    (f : Fin N → SingleVortexHilbert) :
    let U₁ := SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ)
    freePropagator μ₀ β₂ t₀ ℏ τ (SymmetricFock.sectorIncl N (symProdVec f)) =
      SymmetricFock.sectorIncl N (symProdVec (fun j ↦ U₁ (f j))) := by
  intro U₁; rw [freePropagator_sectorIncl]; congr 1
  exact symMap_symProdVec N U₁.toContinuousLinearEquiv.toContinuousLinearMap f

end FreePropagator

/-! ### 4. Initial Single-Vortex Pure State and Energy Uncertainty -/

section InitialStateAndUncertainty

/-- Initial single-vortex pure state $|\boldsymbol{1}_f\rangle \in \mathfrak{H}$ embedded in the
$N = 1$ sector of `VortexFockSpace`. -/
def initialVortexState (f : SingleVortexHilbert) : VortexFockSpace :=
  SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f)

/-- Unfolding lemma for `initialVortexState`. -/
theorem initialVortexState_def (f : SingleVortexHilbert) :
    initialVortexState f = SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f) := by rfl

/-- Inner product preservation for `initialVortexState`. -/
@[simp] theorem inner_initialVortexState (f g : SingleVortexHilbert) :
    ⟪initialVortexState f, initialVortexState g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [initialVortexState_def, initialVortexState_def, LinearIsometry.inner_map_map,
    SymmetricFock.inner_symPow, pow_one]

/-- Norm preservation for `initialVortexState`. -/
@[simp] theorem norm_initialVortexState (f : SingleVortexHilbert) :
    ‖initialVortexState f‖ = ‖f‖ := by
  rw [initialVortexState_def, LinearIsometry.norm_map, SymmetricFock.norm_symPow, pow_one]

/-- Normalization equivalence $\| |\boldsymbol{1}_f\rangle \| = 1 \iff
\sum_{n=0}^\infty \|f_n\|_{L^2(\mathbb{R}^3)}^2 = 1$. -/
theorem norm_initialVortexState_eq_one_iff (f : SingleVortexHilbert) :
    ‖initialVortexState f‖ = 1 ↔ ∑' n : ℕ, ‖singleVortexMode f n‖ ^ 2 = 1 := by
  rw [norm_initialVortexState, ← norm_sq_singleVortex_eq_tsum]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg f]⟩

/-- Covering-space creation identity for a single-level excitation
$f_n(\boldsymbol{p}) = \varphi(\boldsymbol{p}) \delta_{n n_0}$: the embedded $1$-vortex state
equals $\hat{a}_{pq}^+(\varphi)\hat{a}_{int}^+(n_0)|0\rangle$ in `CoveringFockSpace`. -/
theorem initialVortexState_coveringCreateMode_eq (φ : MomentumHilbert) (n₀ : ℕ) :
    ∃ h : coveringVacuum ∈ (coveringCreateMode φ n₀).domain,
      symProdSectorToCovering 1
        (vortexSectorOneEquivSymProd (SymmetricFock.symPow 1 (singleVortexKet φ (oscKet n₀)))) =
      coveringCreateMode φ n₀ ⟨coveringVacuum, h⟩ := by
  let p := coveringCreateMode_vacuum φ n₀
  refine ⟨p.choose, ?_⟩
  have h1 := vortexSectorOneEquivSymProd_symPow φ (oscKet n₀)
  have h2 := symProdSectorToCovering_coe_tmul 1 (SymmetricFock.symPow 1 φ)
    (SymmetricFock.symPow 1 (oscKet n₀))
  exact (congrArg (symProdSectorToCovering 1) h1).trans (h2.trans p.choose_spec.symm)

/-- Every $f \in \mathcal{D}(\hat{H}_1)$ embeds via `initialVortexState` into
$\mathcal{D}(\hat{H}_0)$. -/
theorem initialVortexState_mem_freeVortexHamiltonian_domain (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    initialVortexState (f : SingleVortexHilbert) ∈ (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain := by
  rw [initialVortexState_def, ← symProdVec_const 1 (f : SingleVortexHilbert)]
  exact sectorIncl_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ 1
    (symProdVec_mem_dGammaSectorOp (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) 1 (fun _ ↦ (f : SingleVortexHilbert))
      (fun _ ↦ f.2))

/-- Action of the many-vortex free Hamiltonian $\hat{H}_0$ on `initialVortexState`:
$\hat{H}_0 |\boldsymbol{1}_f\rangle = |\boldsymbol{1}_{\hat{H}_1 f}\rangle$. -/
theorem freeVortexHamiltonian_initialVortexState (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    freeVortexHamiltonian μ₀ β₂ t₀ ℏ
        ⟨initialVortexState (f : SingleVortexHilbert),
          initialVortexState_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ f⟩ =
      initialVortexState (singleVortexHamiltonian μ₀ β₂ t₀ ℏ f) := by
  let A := singleVortexHamiltonian μ₀ β₂ t₀ ℏ
  have hA := isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ
  have hsec := symProdVec_mem_dGammaSectorOp A hA 1
    (fun _ : Fin 1 ↦ (f : SingleVortexHilbert)) (fun _ ↦ f.2)
  have hsec' : SymmetricFock.symPow 1 (f : SingleVortexHilbert) ∈
      (SymmetricFock.dGammaSectorOp A hA 1).domain := by rwa [symProdVec_const 1] at hsec
  have harg : (⟨initialVortexState (f : SingleVortexHilbert),
      initialVortexState_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ f⟩ :
      (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) =
      ⟨SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 (f : SingleVortexHilbert)),
        sectorIncl_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ 1 hsec'⟩ :=
    Subtype.ext (initialVortexState_def _)
  rw [harg, freeVortexHamiltonian_sectorIncl μ₀ β₂ t₀ ℏ 1 hsec', initialVortexState_def]
  congr 1
  have hsub : (⟨SymmetricFock.symPow 1 (f : SingleVortexHilbert), hsec'⟩ :
      (SymmetricFock.dGammaSectorOp A hA 1).domain) =
      ⟨symProdVec (fun _ : Fin 1 ↦ (f : SingleVortexHilbert)), hsec⟩ :=
    Subtype.ext (symProdVec_const 1 (f : SingleVortexHilbert)).symm
  rw [hsub, dGammaSectorOp_symProdVec A hA 1 _ (fun _ ↦ f.2), Fin.sum_univ_one]
  have hupd : Function.update (fun _ : Fin 1 ↦ (f : SingleVortexHilbert)) 0 (A f) =
      fun _ : Fin 1 ↦ A f := funext fun j ↦ by rw [Fin.eq_zero j, Function.update_self]
  rw [hupd, symProdVec_const]

/-- Mean energy $\langle \boldsymbol{1}_f | \hat{H}_0 | \boldsymbol{1}_f \rangle$ of the initial
single-vortex state $|\boldsymbol{1}_f\rangle$ for $f \in \mathcal{D}(\hat{H}_1)$. -/
def initialEnergyMean (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) : ℝ :=
  (⟪(f : SingleVortexHilbert), singleVortexHamiltonian μ₀ β₂ t₀ ℏ f⟫_ℂ).re

/-- Unfolding lemma for `initialEnergyMean`. -/
theorem initialEnergyMean_def (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    initialEnergyMean μ₀ β₂ t₀ ℏ f =
      (⟪(f : SingleVortexHilbert), singleVortexHamiltonian μ₀ β₂ t₀ ℏ f⟫_ℂ).re := by rfl

/-- Identification of `initialEnergyMean` with the Fock-space expectation value
$\mathrm{Re}\langle \boldsymbol{1}_f, \hat{H}_0 \boldsymbol{1}_f \rangle$. -/
theorem initialEnergyMean_eq_fockInner (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    initialEnergyMean μ₀ β₂ t₀ ℏ f =
      (⟪initialVortexState (f : SingleVortexHilbert),
        freeVortexHamiltonian μ₀ β₂ t₀ ℏ
          ⟨initialVortexState (f : SingleVortexHilbert),
            initialVortexState_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ f⟩⟫_ℂ).re := by
  rw [freeVortexHamiltonian_initialVortexState, inner_initialVortexState, initialEnergyMean_def]

/-- Second energy moment $\|\hat{H}_1 f\|^2 = \|\hat{H}_0 |\boldsymbol{1}_f\rangle\|^2$ of the
initial single-vortex state $|\boldsymbol{1}_f\rangle$ for $f \in \mathcal{D}(\hat{H}_1)$. -/
def initialEnergySecondMoment (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) : ℝ :=
  ‖singleVortexHamiltonian μ₀ β₂ t₀ ℏ f‖ ^ 2

/-- Unfolding lemma for `initialEnergySecondMoment`. -/
theorem initialEnergySecondMoment_def (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    initialEnergySecondMoment μ₀ β₂ t₀ ℏ f = ‖singleVortexHamiltonian μ₀ β₂ t₀ ℏ f‖ ^ 2 := by rfl

/-- When $\hat{H}_1 f \in \mathcal{D}(\hat{H}_1)$, `initialEnergySecondMoment` coincides with
$\mathrm{Re}\langle \boldsymbol{1}_f, \hat{H}_0^2 \boldsymbol{1}_f \rangle$ by formal
self-adjointness of $\hat{H}_0$. -/
theorem initialEnergySecondMoment_eq_fockSqInner (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf₂ : singleVortexHamiltonian μ₀ β₂ t₀ ℏ f ∈
      (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    let Ψ₀ : (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain :=
      ⟨initialVortexState (f : SingleVortexHilbert),
        initialVortexState_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ f⟩
    ∃ hΨ₁ : freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀ ∈ (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain,
      initialEnergySecondMoment μ₀ β₂ t₀ ℏ f =
        (⟪(Ψ₀ : VortexFockSpace),
          freeVortexHamiltonian μ₀ β₂ t₀ ℏ ⟨freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀, hΨ₁⟩⟫_ℂ).re := by
  intro Ψ₀
  have hΨ₁ : freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀ ∈ (freeVortexHamiltonian μ₀ β₂ t₀ ℏ).domain := by
    rw [freeVortexHamiltonian_initialVortexState μ₀ β₂ t₀ ℏ f]
    exact initialVortexState_mem_freeVortexHamiltonian_domain μ₀ β₂ t₀ ℏ ⟨_, hf₂⟩
  refine ⟨hΨ₁, ?_⟩
  have hsym : ⟪freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀, freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀⟫_ℂ =
      ⟪(Ψ₀ : VortexFockSpace),
        freeVortexHamiltonian μ₀ β₂ t₀ ℏ ⟨freeVortexHamiltonian μ₀ β₂ t₀ ℏ Ψ₀, hΨ₁⟩⟫_ℂ :=
    (isSelfAdjoint_freeVortexHamiltonian μ₀ β₂ t₀ ℏ).isFormalAdjoint Ψ₀ ⟨_, hΨ₁⟩
  rw [← hsym, freeVortexHamiltonian_initialVortexState μ₀ β₂ t₀ ℏ f, inner_initialVortexState,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, initialEnergySecondMoment_def]

/-- Initial energy uncertainty (root-mean-square energy spread) $\delta\mathcal{E}_f =
\sqrt{\langle \boldsymbol{1}_f | \hat{H}_0^2 | \boldsymbol{1}_f \rangle -
\langle \boldsymbol{1}_f | \hat{H}_0 | \boldsymbol{1}_f \rangle^2}$ for
$f \in \mathcal{D}(\hat{H}_1)$. -/
def initialEnergyUncertainty (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) : ℝ :=
  Real.sqrt (initialEnergySecondMoment μ₀ β₂ t₀ ℏ f - initialEnergyMean μ₀ β₂ t₀ ℏ f ^ 2)

/-- Unfolding lemma for `initialEnergyUncertainty`. -/
theorem initialEnergyUncertainty_def (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain) :
    initialEnergyUncertainty μ₀ β₂ t₀ ℏ f =
      Real.sqrt (initialEnergySecondMoment μ₀ β₂ t₀ ℏ f - initialEnergyMean μ₀ β₂ t₀ ℏ f ^ 2) := by
  rfl

private lemma initialEnergyVariance_eq_norm_sub_sq (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf_norm : ‖(f : SingleVortexHilbert)‖ = 1) :
    initialEnergySecondMoment μ₀ β₂ t₀ ℏ f - initialEnergyMean μ₀ β₂ t₀ ℏ f ^ 2 =
      ‖singleVortexHamiltonian μ₀ β₂ t₀ ℏ f -
        (initialEnergyMean μ₀ β₂ t₀ ℏ f : ℂ) • (f : SingleVortexHilbert)‖ ^ 2 := by
  let Ebar := initialEnergyMean μ₀ β₂ t₀ ℏ f
  have hsym : ⟪singleVortexHamiltonian μ₀ β₂ t₀ ℏ f, (f : SingleVortexHilbert)⟫_ℂ =
      ⟪(f : SingleVortexHilbert), singleVortexHamiltonian μ₀ β₂ t₀ ℏ f⟫_ℂ :=
    (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ).isFormalAdjoint f f
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, hf_norm, mul_one,
    sq_abs, inner_smul_right, hsym, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, initialEnergySecondMoment_def, initialEnergyMean_def]
  ring

/-- Non-negativity of the energy variance: $\langle \hat{H}_0 \rangle^2 \le
\langle \hat{H}_0^2 \rangle$ for every normalized $f \in \mathcal{D}(\hat{H}_1)$. -/
theorem initialEnergyMean_sq_le_secondMoment (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf_norm : ‖(f : SingleVortexHilbert)‖ = 1) :
    initialEnergyMean μ₀ β₂ t₀ ℏ f ^ 2 ≤ initialEnergySecondMoment μ₀ β₂ t₀ ℏ f := by
  have h := initialEnergyVariance_eq_norm_sub_sq μ₀ β₂ t₀ ℏ f hf_norm
  linarith [sq_nonneg ‖singleVortexHamiltonian μ₀ β₂ t₀ ℏ f -
    (initialEnergyMean μ₀ β₂ t₀ ℏ f : ℂ) • (f : SingleVortexHilbert)‖]

/-- Shifted-residual norm formula for `initialEnergyUncertainty` on normalized states. -/
theorem initialEnergyUncertainty_eq_norm_sub (μ₀ β₂ t₀ ℏ : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf_norm : ‖(f : SingleVortexHilbert)‖ = 1) :
    initialEnergyUncertainty μ₀ β₂ t₀ ℏ f =
      ‖singleVortexHamiltonian μ₀ β₂ t₀ ℏ f -
        (initialEnergyMean μ₀ β₂ t₀ ℏ f : ℂ) • (f : SingleVortexHilbert)‖ := by
  rw [initialEnergyUncertainty_def, initialEnergyVariance_eq_norm_sub_sq μ₀ β₂ t₀ ℏ f hf_norm,
    Real.sqrt_sq (norm_nonneg _)]

/-- Strict positivity of the initial energy uncertainty $\delta\mathcal{E}_f > 0$ for every
normalized initial state $f \in \mathcal{D}(\hat{H}_1)$ when $\mu_0 > 0$, enforced by the absence
of point eigenvalues of $\hat{H}_1$. -/
theorem initialEnergyUncertainty_pos {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf_norm : ‖(f : SingleVortexHilbert)‖ = 1) :
    0 < initialEnergyUncertainty μ₀ β₂ t₀ ℏ f := by
  rw [initialEnergyUncertainty_eq_norm_sub μ₀ β₂ t₀ ℏ f hf_norm, norm_pos_iff, sub_ne_zero]
  intro heig
  have hf0 := singleVortexHamiltonian_no_eigenvalues hμ (initialEnergyMean μ₀ β₂ t₀ ℏ f) f heig
  rw [hf0, norm_zero] at hf_norm; norm_num at hf_norm

/-- Characteristic Heisenberg vortex-decay time uncertainty $\delta t = \hbar / \delta\mathcal{E}$.
-/
def heisenbergTimeUncertainty (ℏ δE : ℝ) : ℝ := ℏ / δE

/-- Unfolding lemma for `heisenbergTimeUncertainty`. -/
theorem heisenbergTimeUncertainty_def (ℏ δE : ℝ) :
    heisenbergTimeUncertainty ℏ δE = ℏ / δE := by rfl

/-- Strict positivity of the Heisenberg vortex-decay time $\delta t = \hbar / \delta\mathcal{E}_f$
for $\hbar > 0$, $\mu_0 > 0$, and any normalized $f \in \mathcal{D}(\hat{H}_1)$. -/
theorem heisenbergTimeUncertainty_pos {μ₀ β₂ t₀ ℏ : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ₀)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf_norm : ‖(f : SingleVortexHilbert)‖ = 1) :
    0 < heisenbergTimeUncertainty ℏ (initialEnergyUncertainty μ₀ β₂ t₀ ℏ f) :=
  div_pos hℏ (initialEnergyUncertainty_pos hμ f hf_norm)

end InitialStateAndUncertainty

end Papers.arxiv_2303_05908

end
