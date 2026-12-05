module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_15774.Recursion
public import Papers.arxiv_2312_15774.Spin

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Ghatak-Sherrington Model, Gibbs Measures, and Replica Symmetries

This module formalizes the spin-glass configuration space, independent standard Gaussian disorder,
Hamiltonian, partition function, quenched and annealed replica Gibbs expectations, canonical
replica/annealed/joint probability measures, and replica/site symmetries for the mean-field
Ghatak-Sherrington model.

## Main declarations

- **Configuration space and Gaussian disorder**: `Config`, `Config.sitePerm`, `Config.flip`,
  `BondIdx`, `BondIdx.perm`, `Disorder`, `Disorder.sitePerm`, `disorderMeasure`,
  `measurePreserving_disorderSitePerm`.
- **Hamiltonian, partition function, and Gibbs measures**: `hamiltonian`, `gibbsWeight`,
  `partitionFun`, `quenchedExpect`, `nu`, `nuDisorderReplica`, `replicaGibbsMeasure`,
  `annealedMeasure`, `JointSpace`, `jointGibbsMeasure`,
  `integral_replicaGibbsMeasure_eq_quenchedExpect`, `integral_annealedMeasure_eq_nu`,
  `integral_jointGibbsMeasure_eq_nuDisorderReplica`,
  `map_snd_jointGibbsMeasure_eq_annealedMeasure`.
- **Symmetry and factorization**: `quenchedExpect_comp_equiv`, `nu_comp_equiv`,
  `quenchedExpect_reindex`, `nu_reindex`, `quenchedExpect_mul_of_disjoint`, `nu_sitePerm`.
- **Talagrand basis index**: `BasisIdx`, `basisIdxEquivSum`, `card_basisIdx`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{eq:Hamilton}`, lines 90–99): `Config`, `BondIdx`, `Disorder`,
    `disorderMeasure`, `hamiltonian`.
  - Section 1.1 (lines 148–160): `gibbsWeight`, `partitionFun`, `quenchedExpect`, `nu`,
    `nuDisorderReplica`, `replicaGibbsMeasure`, `annealedMeasure`, `jointGibbsMeasure`.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 1. Configuration Space, Bond Indices, and Gaussian Disorder -/

/-- Spin configuration space $\Sigma_{N,\mathcal{S}} = \{-\mathcal{S}, \dots, \mathcal{S}\}^N$ on
`N` sites with maximum spin magnitude `S`. -/
abbrev Config (N S : ℕ) : Type :=
  Fin N → Spin S

namespace Config

/-- Action of a site permutation $\pi \in \mathfrak{S}_N$ on a spin configuration by
$(\pi \cdot \sigma)_i = \sigma_{\pi(i)}$. -/
def sitePerm {N S : ℕ} (π : Equiv.Perm (Fin N)) (σ : Config N S) : Config N S :=
  fun i ↦ σ (π i)

theorem sitePerm_def {N S : ℕ} (π : Equiv.Perm (Fin N)) (σ : Config N S) :
    sitePerm π σ = fun i ↦ σ (π i) := by rfl

@[simp, grind =]
theorem sitePerm_apply {N S : ℕ} (π : Equiv.Perm (Fin N)) (σ : Config N S) (i : Fin N) :
    sitePerm π σ i = σ (π i) := by rfl

@[simp]
theorem sitePerm_refl {N S : ℕ} (σ : Config N S) :
    sitePerm (Equiv.refl (Fin N)) σ = σ := by rfl

/-- Site permutation as a permutation equivalence on `Config N S`. -/
def sitePermEquiv {N S : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Config N S) where
  toFun := sitePerm π
  invFun := sitePerm π.symm
  left_inv σ := by ext i; simp [sitePerm]
  right_inv σ := by ext i; simp [sitePerm]

@[simp]
theorem sitePermEquiv_apply {N S : ℕ} (π : Equiv.Perm (Fin N)) (σ : Config N S) :
    sitePermEquiv π σ = sitePerm π σ := by rfl

@[simp]
theorem sitePermEquiv_symm {N S : ℕ} (π : Equiv.Perm (Fin N)) :
    (sitePermEquiv (S := S) π).symm = sitePermEquiv π.symm := by rfl

/-- Global spin-flip involution $\sigma \mapsto -\sigma$ on `Config N S`. -/
def flip {N S : ℕ} (σ : Config N S) : Config N S :=
  fun i ↦ -(σ i)

theorem flip_def {N S : ℕ} (σ : Config N S) :
    flip σ = fun i ↦ -(σ i) := by rfl

@[simp, grind =]
theorem flip_apply {N S : ℕ} (σ : Config N S) (i : Fin N) :
    flip σ i = -(σ i) := by rfl

@[simp]
theorem flip_flip {N S : ℕ} (σ : Config N S) :
    flip (flip σ) = σ := by
  ext i
  simp [flip]

/-- Global spin-flip as a permutation equivalence on `Config N S`. -/
def flipEquiv (N S : ℕ) : Equiv.Perm (Config N S) where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip

@[simp]
theorem flipEquiv_apply {N S : ℕ} (σ : Config N S) :
    flipEquiv N S σ = flip σ := by rfl

end Config

/-- Strictly ordered site pairs $\{(i, j) \in [N]^2 : i < j\}$ indexing the disorder couplings
$g_{i, j}$. -/
abbrev BondIdx (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 < p.2}

namespace BondIdx

private def permFun {N : ℕ} (π : Equiv.Perm (Fin N)) (b : BondIdx N) : BondIdx N :=
  ⟨(min (π b.1.1) (π b.1.2), max (π b.1.1) (π b.1.2)), by
    have hne : π b.1.1 ≠ π b.1.2 := π.injective.ne b.2.ne
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h⟩

private lemma permFun_comp {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (b : BondIdx N) :
    permFun π₂ (permFun π₁ b) = permFun (π₂ * π₁) b := by
  apply Subtype.ext
  ext <;> dsimp [permFun]
  · rcases le_total (π₁ b.1.1) (π₁ b.1.2) with h | h
    · simp only [min_eq_left h, max_eq_right h]
    · simp only [min_eq_right h, max_eq_left h, min_comm]
  · rcases le_total (π₁ b.1.1) (π₁ b.1.2) with h | h
    · simp only [min_eq_left h, max_eq_right h]
    · simp only [min_eq_right h, max_eq_left h, max_comm]

private lemma permFun_one {N : ℕ} (b : BondIdx N) :
    permFun (1 : Equiv.Perm (Fin N)) b = b := by
  apply Subtype.ext
  ext <;> simp [permFun, min_eq_left b.2.le, max_eq_right b.2.le]

/-- Permutation of ordered bonds induced by a site permutation $\pi \in \mathfrak{S}_N$, sending
$(i < j)$ to $(\min(\pi(i), \pi(j)), \max(\pi(i), \pi(j)))$. -/
def perm {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (BondIdx N) where
  toFun := permFun π
  invFun := permFun π.symm
  left_inv b := by
    rw [permFun_comp]
    change permFun (π⁻¹ * π) b = b
    rw [inv_mul_cancel, permFun_one]
  right_inv b := by
    rw [permFun_comp]
    change permFun (π * π⁻¹) b = b
    rw [mul_inv_cancel, permFun_one]

@[simp]
theorem perm_fst {N : ℕ} (π : Equiv.Perm (Fin N)) (b : BondIdx N) :
    (perm π b).1.1 = min (π b.1.1) (π b.1.2) := by rfl

@[simp]
theorem perm_snd {N : ℕ} (π : Equiv.Perm (Fin N)) (b : BondIdx N) :
    (perm π b).1.2 = max (π b.1.1) (π b.1.2) := by rfl

@[simp]
theorem perm_symm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (perm π).symm = perm π.symm := by rfl

end BondIdx

/-- Space of quenched Gaussian interaction couplings $g = (g_{i, j})_{1 \le i < j \le N}$. -/
abbrev Disorder (N : ℕ) : Type :=
  BondIdx N → ℝ

namespace Disorder

/-- Site-permutation action on disorder arrays given by $(\pi \cdot g)_b = g_{\pi(b)}$. -/
def sitePerm {N : ℕ} (π : Equiv.Perm (Fin N)) (g : Disorder N) : Disorder N :=
  fun b ↦ g (BondIdx.perm π b)

theorem sitePerm_def {N : ℕ} (π : Equiv.Perm (Fin N)) (g : Disorder N) :
    sitePerm π g = fun b ↦ g (BondIdx.perm π b) := by rfl

@[simp, grind =]
theorem sitePerm_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (g : Disorder N) (b : BondIdx N) :
    sitePerm π g b = g (BondIdx.perm π b) := by rfl

/-- Measurable equivalence on `Disorder N` induced by a site permutation $\pi \in \mathfrak{S}_N$.
-/
def sitePermMeasurableEquiv {N : ℕ} (π : Equiv.Perm (Fin N)) : Disorder N ≃ᵐ Disorder N :=
  (MeasurableEquiv.piCongrLeft (fun _ : BondIdx N ↦ ℝ) (BondIdx.perm π)).symm

@[simp]
theorem coe_sitePermMeasurableEquiv {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ⇑(sitePermMeasurableEquiv π) = sitePerm π := by rfl

end Disorder

/-- Product law $\bigotimes_{1 \le i < j \le N} \mathcal{N}(0, 1)$ of the independent standard
Gaussian interaction couplings on `Disorder N`. -/
noncomputable def disorderMeasure (N : ℕ) : Measure (Disorder N) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

theorem disorderMeasure_def (N : ℕ) :
    disorderMeasure N = Measure.pi (fun _ ↦ gaussianReal 0 1) := by rfl

/-- The Gaussian disorder measure `disorderMeasure N` is a probability measure for every `N`. -/
instance instIsProbabilityMeasureDisorderMeasure (N : ℕ) :
    IsProbabilityMeasure (disorderMeasure N) := by
  rw [disorderMeasure_def]
  infer_instance

/-- Site permutations preserve the i.i.d. standard Gaussian disorder law `disorderMeasure N`. -/
theorem measurePreserving_disorderSitePerm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (Disorder.sitePerm π) (disorderMeasure N) (disorderMeasure N) := by
  rw [← Disorder.coe_sitePermMeasurableEquiv π, disorderMeasure_def]
  exact (measurePreserving_piCongrLeft (fun _ : BondIdx N ↦ gaussianReal 0 1)
    (BondIdx.perm π)).symm

/-! ### 2. Hamiltonian, Partition Function, and Gibbs Measures -/

/-- Ghatak-Sherrington Hamiltonian
$H_N(\sigma) = \frac{\beta}{\sqrt{N}} \sum_{i < j} g_{i, j} \sigma_i \sigma_j
  + D \sum_i \sigma_i^2 + h \sum_i \sigma_i$. -/
noncomputable def hamiltonian {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) : ℝ :=
  (β / Real.sqrt (N : ℝ)) *
      (∑ b : BondIdx N, g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) +
    D * (∑ i : Fin N, (Spin.toReal (σ i)) ^ 2) +
    h * (∑ i : Fin N, Spin.toReal (σ i))

theorem hamiltonian_def {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) :
    hamiltonian β D h g σ =
      (β / Real.sqrt (N : ℝ)) *
          (∑ b : BondIdx N, g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) +
        D * (∑ i : Fin N, (Spin.toReal (σ i)) ^ 2) +
        h * (∑ i : Fin N, Spin.toReal (σ i)) := by rfl

/-- Unnormalized Boltzmann-Gibbs weight $\exp(H_N(\sigma))$. -/
noncomputable def gibbsWeight {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) : ℝ :=
  Real.exp (hamiltonian β D h g σ)

theorem gibbsWeight_def {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) :
    gibbsWeight β D h g σ = Real.exp (hamiltonian β D h g σ) := by rfl

/-- Partition function $Z_N(\beta, D, h) = \sum_{\sigma \in \Sigma_{N,\mathcal{S}}}
\exp(H_N(\sigma))$. -/
noncomputable def partitionFun {N S : ℕ} (β D h : ℝ) (g : Disorder N) : ℝ :=
  ∑ σ : Config N S, gibbsWeight β D h g σ

theorem partitionFun_def {N S : ℕ} (β D h : ℝ) (g : Disorder N) :
    partitionFun (S := S) β D h g = ∑ σ : Config N S, gibbsWeight β D h g σ := by rfl

/-- Every Boltzmann-Gibbs weight $\exp(H_N(\sigma))$ is strictly positive. -/
theorem gibbsWeight_pos {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) :
    0 < gibbsWeight β D h g σ := by
  rw [gibbsWeight_def]
  exact Real.exp_pos _

theorem gibbsWeight_nonneg {N S : ℕ} (β D h : ℝ) (g : Disorder N) (σ : Config N S) :
    0 ≤ gibbsWeight β D h g σ :=
  (gibbsWeight_pos β D h g σ).le

/-- The partition function $Z_N(\beta, D, h)$ is strictly positive for every `N`, `S`, and `g`. -/
theorem partitionFun_pos {N S : ℕ} (β D h : ℝ) (g : Disorder N) :
    0 < partitionFun (S := S) β D h g := by
  rw [partitionFun_def]
  exact Finset.sum_pos (fun σ _ ↦ gibbsWeight_pos β D h g σ) Finset.univ_nonempty

theorem partitionFun_nonneg {N S : ℕ} (β D h : ℝ) (g : Disorder N) :
    0 ≤ partitionFun (S := S) β D h g :=
  (partitionFun_pos (S := S) β D h g).le

theorem partitionFun_ne_zero {N S : ℕ} (β D h : ℝ) (g : Disorder N) :
    partitionFun (S := S) β D h g ≠ 0 :=
  (partitionFun_pos (S := S) β D h g).ne'

/-- For any fixed configuration $\sigma$, the Hamiltonian $g \mapsto H_N(\sigma)$ is continuous. -/
theorem continuous_hamiltonian {N S : ℕ} (β D h : ℝ) (σ : Config N S) :
    Continuous (fun g : Disorder N ↦ hamiltonian β D h g σ) := by
  unfold hamiltonian
  fun_prop

/-- For any fixed configuration $\sigma$, the Gibbs weight $g \mapsto \exp(H_N(\sigma))$ is
continuous. -/
theorem continuous_gibbsWeight {N S : ℕ} (β D h : ℝ) (σ : Config N S) :
    Continuous (fun g : Disorder N ↦ gibbsWeight β D h g σ) := by
  unfold gibbsWeight
  have hcont := continuous_hamiltonian β D h σ
  fun_prop

/-- The partition function $g \mapsto Z_N(\beta, D, h)(g)$ is continuous on `Disorder N`. -/
theorem continuous_partitionFun {N S : ℕ} (β D h : ℝ) :
    Continuous (fun g : Disorder N ↦ partitionFun (S := S) β D h g) := by
  unfold partitionFun
  exact continuous_finsetSum _ fun σ _ ↦ continuous_gibbsWeight β D h σ

/-- Simultaneous site permutation of disorder and spin configuration leaves the Hamiltonian
invariant. -/
theorem hamiltonian_disorderSitePerm {N S : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin N))
    (g : Disorder N) (σ : Config N S) :
    hamiltonian β D h (Disorder.sitePerm π g) (Config.sitePerm π σ) =
      hamiltonian β D h g σ := by
  rw [hamiltonian_def, hamiltonian_def]
  have hbond :
      (∑ b : BondIdx N,
          Disorder.sitePerm π g b * Spin.toReal (Config.sitePerm π σ b.1.1) *
            Spin.toReal (Config.sitePerm π σ b.1.2)) =
        ∑ b : BondIdx N, g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2) := by
    have hterm : ∀ b : BondIdx N,
        Disorder.sitePerm π g b * Spin.toReal (Config.sitePerm π σ b.1.1) *
            Spin.toReal (Config.sitePerm π σ b.1.2) =
          (fun b' : BondIdx N ↦ g b' * Spin.toReal (σ b'.1.1) * Spin.toReal (σ b'.1.2))
            (BondIdx.perm π b) := by
      intro b
      simp only [Disorder.sitePerm_apply, Config.sitePerm_apply, BondIdx.perm_fst,
        BondIdx.perm_snd]
      rcases le_total (π b.1.1) (π b.1.2) with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]
      · simp only [min_eq_right hle, max_eq_left hle]
        ring
    simp_rw [hterm]
    exact Equiv.sum_comp (BondIdx.perm π)
      (fun b' : BondIdx N ↦ g b' * Spin.toReal (σ b'.1.1) * Spin.toReal (σ b'.1.2))
  have hsq : (∑ i : Fin N, (Spin.toReal (Config.sitePerm π σ i)) ^ 2) =
      ∑ i : Fin N, (Spin.toReal (σ i)) ^ 2 :=
    Equiv.sum_comp π (fun i ↦ (Spin.toReal (σ i)) ^ 2)
  have hlin : (∑ i : Fin N, Spin.toReal (Config.sitePerm π σ i)) =
      ∑ i : Fin N, Spin.toReal (σ i) :=
    Equiv.sum_comp π (fun i ↦ Spin.toReal (σ i))
  rw [hbond, hsq, hlin]

theorem gibbsWeight_disorderSitePerm {N S : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin N))
    (g : Disorder N) (σ : Config N S) :
    gibbsWeight β D h (Disorder.sitePerm π g) (Config.sitePerm π σ) =
      gibbsWeight β D h g σ := by
  rw [gibbsWeight_def, gibbsWeight_def, hamiltonian_disorderSitePerm]

@[simp]
theorem partitionFun_disorderSitePerm {N S : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin N))
    (g : Disorder N) :
    partitionFun (S := S) β D h (Disorder.sitePerm π g) = partitionFun (S := S) β D h g := by
  rw [partitionFun_def, partitionFun_def,
    ← Equiv.sum_comp (Config.sitePermEquiv π)
      (fun σ : Config N S ↦ gibbsWeight β D h (Disorder.sitePerm π g) σ)]
  simp only [Config.sitePermEquiv_apply, gibbsWeight_disorderSitePerm]

/-- At zero external field $h = 0$, the Hamiltonian is invariant under global spin flip. -/
theorem hamiltonian_flip_zero {N S : ℕ} (β D : ℝ) (g : Disorder N) (σ : Config N S) :
    hamiltonian β D 0 g (Config.flip σ) = hamiltonian β D 0 g σ := by
  rw [hamiltonian_def, hamiltonian_def]
  simp only [Config.flip_apply, Spin.toReal_neg, zero_mul, add_zero]
  congr 2
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

theorem gibbsWeight_flip_zero {N S : ℕ} (β D : ℝ) (g : Disorder N) (σ : Config N S) :
    gibbsWeight β D 0 g (Config.flip σ) = gibbsWeight β D 0 g σ := by
  rw [gibbsWeight_def, gibbsWeight_def, hamiltonian_flip_zero]

private lemma sum_prod_gibbsWeight {N S n : ℕ} (β D h : ℝ) (g : Disorder N) :
    (∑ σ : Fin n → Config N S, ∏ k : Fin n, gibbsWeight β D h g (σ k)) =
      (partitionFun (S := S) β D h g) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Config N S) ↦ gibbsWeight β D h g τ)]
  simp [partitionFun_def]

/-- Quenched expectation $\langle f \rangle$ of an `n`-replica observable under the `n`-fold
product Gibbs measure at fixed disorder `g`. -/
noncomputable def quenchedExpect {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  (∑ σ : Fin n → Config N S, f σ * ∏ k : Fin n, gibbsWeight β D h g (σ k)) /
    (partitionFun (S := S) β D h g) ^ n

theorem quenchedExpect_def {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g f =
      (∑ σ : Fin n → Config N S, f σ * ∏ k : Fin n, gibbsWeight β D h g (σ k)) /
        (partitionFun (S := S) β D h g) ^ n := by rfl

/-- Annealed Gibbs expectation $\nu(f) = \mathbb{E}[\langle f \rangle]$ of an `n`-replica
observable averaged over the Gaussian disorder `disorderMeasure N`. -/
noncomputable def nu {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) : ℝ :=
  ∫ g, quenchedExpect β D h g f ∂(disorderMeasure N)

theorem nu_def {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu β D h f = ∫ g, quenchedExpect β D h g f ∂(disorderMeasure N) := by rfl

/-- Disorder-and-replica expectation $\mathbb{E}_g[\langle F(g, \cdot) \rangle_g]$ of a joint
observable $F : \mathrm{Disorder}(N) \to \Sigma_{N,\mathcal{S}}^n \to \mathbb{R}$. -/
noncomputable def nuDisorderReplica {N S n : ℕ} (β D h : ℝ)
    (F : Disorder N → (Fin n → Config N S) → ℝ) : ℝ :=
  ∫ g, quenchedExpect β D h g (F g) ∂(disorderMeasure N)

theorem nuDisorderReplica_def {N S n : ℕ} (β D h : ℝ)
    (F : Disorder N → (Fin n → Config N S) → ℝ) :
    nuDisorderReplica β D h F =
      ∫ g, quenchedExpect β D h g (F g) ∂(disorderMeasure N) := by rfl

@[simp]
theorem nuDisorderReplica_const_disorder {N S n : ℕ} (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuDisorderReplica β D h (fun _ ↦ f) = nu β D h f := by rfl

private lemma replicaProbWeight_nonneg {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (σ : Fin n → Config N S) :
    0 ≤ (∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n :=
  div_nonneg (Finset.prod_nonneg fun k _ ↦ gibbsWeight_nonneg β D h g (σ k))
    (pow_nonneg (partitionFun_nonneg (S := S) β D h g) n)

private lemma sum_replicaProbWeight {N S n : ℕ} (β D h : ℝ) (g : Disorder N) :
    (∑ σ : Fin n → Config N S,
        (∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n) = 1 := by
  rw [← Finset.sum_div, sum_prod_gibbsWeight,
    div_self (pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))]

private lemma replicaProbWeight_le_one {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (σ : Fin n → Config N S) :
    (∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n ≤ 1 := by
  rw [← sum_replicaProbWeight (N := N) (S := S) (n := n) β D h g]
  exact Finset.single_le_sum (fun τ _ ↦ replicaProbWeight_nonneg β D h g τ) (Finset.mem_univ σ)

private lemma continuous_replicaProbWeight {N S n : ℕ} (β D h : ℝ)
    (σ : Fin n → Config N S) :
    Continuous (fun g : Disorder N ↦
      (∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n) := by
  refine Continuous.div ?_ ((continuous_partitionFun (S := S) β D h).pow n)
    (fun g ↦ pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))
  exact continuous_finsetProd _ fun k _ ↦ continuous_gibbsWeight β D h (σ k)

/-- Quenched `n`-replica Gibbs probability measure on `Fin n → Config N S` at fixed disorder `g`,
defined as the weighted sum of Dirac masses $\sum_\sigma w_g(\sigma) \delta_\sigma$. -/
noncomputable def replicaGibbsMeasure (N S n : ℕ) (β D h : ℝ) (g : Disorder N) :
    Measure (Fin n → Config N S) :=
  ∑ σ : Fin n → Config N S,
    ENNReal.ofReal ((∏ k : Fin n, gibbsWeight β D h g (σ k)) /
        (partitionFun (S := S) β D h g) ^ n) •
      Measure.dirac σ

theorem replicaGibbsMeasure_def (N S n : ℕ) (β D h : ℝ) (g : Disorder N) :
    replicaGibbsMeasure N S n β D h g =
      ∑ σ : Fin n → Config N S,
        ENNReal.ofReal ((∏ k : Fin n, gibbsWeight β D h g (σ k)) /
            (partitionFun (S := S) β D h g) ^ n) •
          Measure.dirac σ := by rfl

/-- The quenched `n`-replica Gibbs measure is a probability measure for every disorder `g`. -/
instance instIsProbabilityMeasureReplicaGibbsMeasure (N S n : ℕ) (β D h : ℝ) (g : Disorder N) :
    IsProbabilityMeasure (replicaGibbsMeasure N S n β D h g) where
  measure_univ := by
    rw [replicaGibbsMeasure_def]
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ replicaProbWeight_nonneg β D h g σ),
      sum_replicaProbWeight, ENNReal.ofReal_one]

/-- Bochner integration against `replicaGibbsMeasure` coincides with `quenchedExpect`. -/
@[simp]
theorem integral_replicaGibbsMeasure_eq_quenchedExpect {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) :
    (∫ σ, f σ ∂(replicaGibbsMeasure N S n β D h g)) = quenchedExpect β D h g f := by
  rw [replicaGibbsMeasure_def,
    integral_finsetSum_measure (fun σ _ ↦ by
      have : IsFiniteMeasure (ENNReal.ofReal ((∏ k : Fin n, gibbsWeight β D h g (σ k)) /
          (partitionFun (S := S) β D h g) ^ n) • Measure.dirac σ) := ⟨by
        simp [smul_eq_mul]⟩
      exact Integrable.of_finite),
    quenchedExpect_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (replicaProbWeight_nonneg β D h g σ), mul_comm, mul_div_assoc']

/-- The quenched replica Gibbs kernel `g ↦ replicaGibbsMeasure N S n β D h g` is measurable. -/
theorem measurable_replicaGibbsMeasure (N S n : ℕ) (β D h : ℝ) :
    Measurable (replicaGibbsMeasure N S n β D h) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [replicaGibbsMeasure_def, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp (continuous_replicaProbWeight β D h σ).measurable).mul
    measurable_const

/-- Annealed `n`-replica Gibbs law on `Fin n → Config N S`, defined as the mixture
`(disorderMeasure N).bind (replicaGibbsMeasure N S n β D h)`. -/
noncomputable def annealedMeasure (N S n : ℕ) (β D h : ℝ) : Measure (Fin n → Config N S) :=
  (disorderMeasure N).bind (replicaGibbsMeasure N S n β D h)

theorem annealedMeasure_def (N S n : ℕ) (β D h : ℝ) :
    annealedMeasure N S n β D h =
      (disorderMeasure N).bind (replicaGibbsMeasure N S n β D h) := by rfl

/-- The annealed `n`-replica Gibbs measure is a probability measure. -/
instance instIsProbabilityMeasureAnnealedMeasure (N S n : ℕ) (β D h : ℝ) :
    IsProbabilityMeasure (annealedMeasure N S n β D h) := by
  rw [annealedMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_replicaGibbsMeasure N S n β D h).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Bochner integration against `annealedMeasure` coincides with `nu` for every `f`. -/
@[simp]
theorem integral_annealedMeasure_eq_nu {N S n : ℕ} (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    (∫ σ, f σ ∂(annealedMeasure N S n β D h)) = nu β D h f := by
  have hf : Integrable f (annealedMeasure N S n β D h) := Integrable.of_finite
  rw [annealedMeasure_def] at hf ⊢
  rw [Measure.integral_bind (measurable_replicaGibbsMeasure N S n β D h).aemeasurable hf, nu_def]
  simp only [integral_replicaGibbsMeasure_eq_quenchedExpect]

/-- Joint probability space `Disorder N × (Fin n → Config N S)` carrying both disorder couplings
and `n` spin replicas. -/
abbrev JointSpace (N S n : ℕ) : Type :=
  Disorder N × (Fin n → Config N S)

private lemma dirac_prod_replicaGibbsMeasure {N S n : ℕ} (β D h : ℝ) (g : Disorder N) :
    (Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g) =
      ∑ σ : Fin n → Config N S,
        ENNReal.ofReal ((∏ k : Fin n, gibbsWeight β D h g (σ k)) /
            (partitionFun (S := S) β D h g) ^ n) •
          Measure.dirac (g, σ) := by
  ext s hs
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
  simp only [replicaGibbsMeasure_def, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurable_prodMk_left hs), Measure.dirac_apply' _ hs]
  rfl

private lemma measurable_dirac_prod_replicaGibbsMeasure (N S n : ℕ) (β D h : ℝ) :
    Measurable (fun g : Disorder N ↦
      (Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [dirac_prod_replicaGibbsMeasure]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  have hw : Measurable (fun g : Disorder N ↦
      ENNReal.ofReal ((∏ k : Fin n, gibbsWeight β D h g (σ k)) /
        (partitionFun (S := S) β D h g) ^ n)) :=
    ENNReal.measurable_ofReal.comp (continuous_replicaProbWeight β D h σ).measurable
  have hd : Measurable (fun g : Disorder N ↦ Measure.dirac (g, σ) s) := by
    simp only [Measure.dirac_apply' _ hs]
    exact (measurable_const.indicator hs).comp (measurable_id.prodMk measurable_const)
  exact hw.mul hd

/-- Joint disorder-and-replica Gibbs probability measure on `JointSpace N S n`, defined as
`(disorderMeasure N).bind (fun g ↦ (Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g))`. -/
noncomputable def jointGibbsMeasure (N S n : ℕ) (β D h : ℝ) : Measure (JointSpace N S n) :=
  (disorderMeasure N).bind
    (fun g ↦ (Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g))

theorem jointGibbsMeasure_def (N S n : ℕ) (β D h : ℝ) :
    jointGibbsMeasure N S n β D h =
      (disorderMeasure N).bind
        (fun g ↦ (Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g)) := by rfl

/-- The joint disorder-and-replica Gibbs measure is a probability measure. -/
instance instIsProbabilityMeasureJointGibbsMeasure (N S n : ℕ) (β D h : ℝ) :
    IsProbabilityMeasure (jointGibbsMeasure N S n β D h) := by
  rw [jointGibbsMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_dirac_prod_replicaGibbsMeasure N S n β D h).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Pushing `jointGibbsMeasure` forward along the second projection recovers `annealedMeasure`. -/
theorem map_snd_jointGibbsMeasure_eq_annealedMeasure (N S n : ℕ) (β D h : ℝ) :
    (jointGibbsMeasure N S n β D h).map Prod.snd = annealedMeasure N S n β D h := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, jointGibbsMeasure_def, annealedMeasure_def,
    Measure.bind_apply (measurable_snd hs)
      (measurable_dirac_prod_replicaGibbsMeasure N S n β D h).aemeasurable,
    Measure.bind_apply hs (measurable_replicaGibbsMeasure N S n β D h).aemeasurable]
  refine lintegral_congr fun g ↦ ?_
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set (Disorder N)) ×ˢ s := by ext ⟨_, _⟩; simp
  rw [hpre, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_univ g), one_mul]

/-- Pushing `jointGibbsMeasure` forward along the first projection recovers `disorderMeasure N`. -/
theorem map_fst_jointGibbsMeasure_eq_disorderMeasure (N S n : ℕ) (β D h : ℝ) :
    (jointGibbsMeasure N S n β D h).map Prod.fst = disorderMeasure N := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, jointGibbsMeasure_def,
    Measure.bind_apply (measurable_fst hs)
      (measurable_dirac_prod_replicaGibbsMeasure N S n β D h).aemeasurable]
  have hprod : ∀ g : Disorder N,
      ((Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g)) (Prod.fst ⁻¹' s) =
        s.indicator 1 g := by
    intro g
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Fin n → Config N S)) := by
      ext ⟨_, _⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply' g hs]
  simp_rw [hprod]
  exact lintegral_indicator_one hs

/-! ### 3. Boundedness, Continuity, Linearity, and Symmetries of Gibbs Expectations -/

/-- Pointwise bound $|\langle f \rangle| \le \sum_\sigma |f(\sigma)|$ uniform in the disorder. -/
theorem abs_quenchedExpect_le_sum {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) :
    |quenchedExpect β D h g f| ≤ ∑ σ : Fin n → Config N S, |f σ| := by
  rw [quenchedExpect_def, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [mul_div_assoc, abs_mul, abs_of_nonneg (replicaProbWeight_nonneg β D h g σ)]
  exact mul_le_of_le_one_right (abs_nonneg (f σ)) (replicaProbWeight_le_one β D h g σ)

/-- Uniform bound $|\langle f \rangle| \le C$ whenever $|f(\sigma)| \le C$ for all $\sigma$. -/
theorem abs_quenchedExpect_le_of_bdd {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {f : (Fin n → Config N S) → ℝ} {C : ℝ} (hf : ∀ σ, |f σ| ≤ C) :
    |quenchedExpect β D h g f| ≤ C := by
  rw [quenchedExpect_def, Finset.sum_div]
  calc
    |∑ σ : Fin n → Config N S,
        f σ * (∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n|
      ≤ ∑ σ : Fin n → Config N S,
          |f σ| *
            ((∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun σ _ ↦ ?_))
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (replicaProbWeight_nonneg β D h g σ)]
    _ ≤ ∑ σ : Fin n → Config N S,
          C * ((∏ k : Fin n, gibbsWeight β D h g (σ k)) / (partitionFun (S := S) β D h g) ^ n) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_right (hf σ) (replicaProbWeight_nonneg β D h g σ)
    _ = C := by rw [← Finset.mul_sum, sum_replicaProbWeight, mul_one]

/-- For any fixed `f`, the quenched expectation `g ↦ quenchedExpect β D h g f` is continuous. -/
theorem continuous_quenchedExpect {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    Continuous (fun g : Disorder N ↦ quenchedExpect β D h g f) := by
  unfold quenchedExpect
  refine Continuous.div ?_ ((continuous_partitionFun (S := S) β D h).pow n)
    (fun g ↦ pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))
  exact continuous_finsetSum _ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd _ fun k _ ↦ continuous_gibbsWeight β D h (σ k))

/-- If `g ↦ F g σ` is continuous for each `σ`, then `g ↦ quenchedExpect β D h g (F g)` is
continuous. -/
theorem continuous_quenchedExpect_disorderReplica {N S n : ℕ} (β D h : ℝ)
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hF : ∀ σ, Continuous (fun g ↦ F g σ)) :
    Continuous (fun g : Disorder N ↦ quenchedExpect β D h g (F g)) := by
  unfold quenchedExpect
  refine Continuous.div ?_ ((continuous_partitionFun (S := S) β D h).pow n)
    (fun g ↦ pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))
  exact continuous_finsetSum _ fun σ _ ↦
    (hF σ).mul (continuous_finsetProd _ fun k _ ↦ continuous_gibbsWeight β D h (σ k))

/-- For every observable `f`, `g ↦ quenchedExpect β D h g f` is integrable under
`disorderMeasure N`. -/
theorem integrable_quenchedExpect {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    Integrable (fun g ↦ quenchedExpect β D h g f) (disorderMeasure N) :=
  Integrable.of_bound (continuous_quenchedExpect β D h f).aestronglyMeasurable
    (∑ σ : Fin n → Config N S, |f σ|)
    (Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]
      exact abs_quenchedExpect_le_sum β D h g f)

/-- If `g ↦ F g σ` is continuous for each `σ` and uniformly bounded by `C`, then
`g ↦ quenchedExpect β D h g (F g)` is integrable under `disorderMeasure N`. -/
theorem integrable_quenchedExpect_of_bdd {N S n : ℕ} (β D h : ℝ)
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hcont : ∀ σ, Continuous (fun g ↦ F g σ))
    (hbdd : ∃ C, ∀ g σ, |F g σ| ≤ C) :
    Integrable (fun g ↦ quenchedExpect β D h g (F g)) (disorderMeasure N) := by
  obtain ⟨C, hC⟩ := hbdd
  exact Integrable.of_bound
    (continuous_quenchedExpect_disorderReplica β D h hcont).aestronglyMeasurable
    C (Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]
      exact abs_quenchedExpect_le_of_bdd β D h g (hC g))

private lemma measurable_uncurry_of_measurable {N S n : ℕ}
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hF : ∀ σ, Measurable (fun g ↦ F g σ)) :
    Measurable (fun z : JointSpace N S n ↦ F z.1 z.2) := by
  have heq : (fun z : JointSpace N S n ↦ F z.1 z.2) =
      fun z ↦ ∑ σ : Fin n → Config N S, if z.2 = σ then F z.1 σ else 0 := by
    ext ⟨g, τ⟩
    simp
  rw [heq]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact Measurable.ite (measurable_snd (MeasurableSet.singleton σ))
    ((hF σ).comp measurable_fst) measurable_const

private lemma integral_dirac_prod_replicaGibbsMeasure {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (G : JointSpace N S n → ℝ) :
    (∫ z, G z ∂((Measure.dirac g).prod (replicaGibbsMeasure N S n β D h g))) =
      quenchedExpect β D h g (fun σ ↦ G (g, σ)) := by
  rw [dirac_prod_replicaGibbsMeasure,
    integral_finsetSum_measure (fun σ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    quenchedExpect_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (replicaProbWeight_nonneg β D h g σ), mul_comm, mul_div_assoc']

/-- Any continuous-in-`g` uniformly bounded joint observable `F` is integrable on
`jointGibbsMeasure`. -/
theorem integrable_jointGibbsMeasure_of_bdd {N S n : ℕ} (β D h : ℝ)
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hcont : ∀ σ, Continuous (fun g ↦ F g σ))
    (hbdd : ∃ C, ∀ g σ, |F g σ| ≤ C) :
    Integrable (fun z : JointSpace N S n ↦ F z.1 z.2) (jointGibbsMeasure N S n β D h) := by
  obtain ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound
    (measurable_uncurry_of_measurable fun σ ↦ (hcont σ).measurable).aestronglyMeasurable C
    (Eventually.of_forall fun ⟨g, σ⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC g σ

/-- Any continuous-in-`g` uniformly bounded joint observable `F` belongs to $L^2$ under
`jointGibbsMeasure`. -/
theorem memLp_two_jointGibbsMeasure_of_bdd {N S n : ℕ} (β D h : ℝ)
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hcont : ∀ σ, Continuous (fun g ↦ F g σ))
    (hbdd : ∃ C, ∀ g σ, |F g σ| ≤ C) :
    MemLp (fun z : JointSpace N S n ↦ F z.1 z.2) 2 (jointGibbsMeasure N S n β D h) := by
  obtain ⟨C, hC⟩ := hbdd
  refine MemLp.of_bound
    (measurable_uncurry_of_measurable fun σ ↦ (hcont σ).measurable).aestronglyMeasurable C
    (Eventually.of_forall fun ⟨g, σ⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC g σ

/-- For any continuous-in-`g` uniformly bounded joint observable `F`, integration against
`jointGibbsMeasure` coincides with `nuDisorderReplica`. -/
theorem integral_jointGibbsMeasure_eq_nuDisorderReplica {N S n : ℕ} (β D h : ℝ)
    {F : Disorder N → (Fin n → Config N S) → ℝ}
    (hcont : ∀ σ, Continuous (fun g ↦ F g σ))
    (hbdd : ∃ C, ∀ g σ, |F g σ| ≤ C) :
    (∫ z, F z.1 z.2 ∂(jointGibbsMeasure N S n β D h)) = nuDisorderReplica β D h F := by
  have hint := integrable_jointGibbsMeasure_of_bdd β D h hcont hbdd
  rw [jointGibbsMeasure_def] at hint ⊢
  rw [Measure.integral_bind
    (measurable_dirac_prod_replicaGibbsMeasure N S n β D h).aemeasurable hint,
    nuDisorderReplica_def]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact integral_dirac_prod_replicaGibbsMeasure β D h g (fun z ↦ F z.1 z.2)

@[simp]
theorem quenchedExpect_const {N S n : ℕ} (β D h : ℝ) (g : Disorder N) (c : ℝ) :
    quenchedExpect (S := S) (n := n) β D h g (fun _ ↦ c) = c := by
  rw [quenchedExpect_def, ← Finset.mul_sum, sum_prod_gibbsWeight,
    mul_div_cancel_right₀ c (pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))]

@[simp]
theorem quenchedExpect_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N) :
    quenchedExpect (S := S) (n := n) β D h g (0 : (Fin n → Config N S) → ℝ) = 0 :=
  quenchedExpect_const β D h g 0

@[simp]
theorem nu_const {N S n : ℕ} (β D h : ℝ) (c : ℝ) :
    nu (N := N) (S := S) (n := n) β D h (fun _ ↦ c) = c := by
  simp [nu_def]

@[simp]
theorem nu_zero {N S n : ℕ} (β D h : ℝ) :
    nu (N := N) (S := S) (n := n) β D h (0 : (Fin n → Config N S) → ℝ) = 0 :=
  nu_const β D h 0

theorem nuDisorderReplica_const {N S n : ℕ} (β D h : ℝ) (c : ℝ) :
    nuDisorderReplica (N := N) (S := S) (n := n) β D h (fun _ _ ↦ c) = c := by
  simp

theorem quenchedExpect_add {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ f₁ σ + f₂ σ) =
      quenchedExpect β D h g f₁ + quenchedExpect β D h g f₂ := by
  rw [quenchedExpect_def, quenchedExpect_def, quenchedExpect_def, ← add_div,
    ← Finset.sum_add_distrib]
  refine congrArg (· / (partitionFun (S := S) β D h g) ^ n) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  ring

theorem quenchedExpect_neg {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ -f σ) = -quenchedExpect β D h g f := by
  rw [quenchedExpect_def, quenchedExpect_def, ← neg_div, ← Finset.sum_neg_distrib]
  refine congrArg (· / (partitionFun (S := S) β D h g) ^ n) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  ring

theorem quenchedExpect_sub {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ f₁ σ - f₂ σ) =
      quenchedExpect β D h g f₁ - quenchedExpect β D h g f₂ := by
  simp only [sub_eq_add_neg, quenchedExpect_add, quenchedExpect_neg]

theorem quenchedExpect_const_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N) (c : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ c * f σ) = c * quenchedExpect β D h g f := by
  rw [quenchedExpect_def, quenchedExpect_def, mul_div_assoc']
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem quenchedExpect_mul_const {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    quenchedExpect β D h g (fun σ ↦ f σ * c) = quenchedExpect β D h g f * c := by
  simp_rw [mul_comm _ c]
  exact quenchedExpect_const_mul β D h g c f

theorem quenchedExpect_div_const {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    quenchedExpect β D h g (fun σ ↦ f σ / c) = quenchedExpect β D h g f / c := by
  simp only [div_eq_mul_inv, quenchedExpect_mul_const]

theorem quenchedExpect_finset_sum {ι : Type*} {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (s : Finset ι) (f : ι → (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ ∑ i ∈ s, f i σ) =
      ∑ i ∈ s, quenchedExpect β D h g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, quenchedExpect_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [quenchedExpect_add, ih]

theorem quenchedExpect_nonneg {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ quenchedExpect β D h g f := by
  rw [quenchedExpect_def]
  exact div_nonneg
    (Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (hf σ) (Finset.prod_nonneg fun k _ ↦ gibbsWeight_nonneg β D h g (σ k)))
    (pow_nonneg (partitionFun_nonneg (S := S) β D h g) n)

theorem quenchedExpect_mono {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {f₁ f₂ : (Fin n → Config N S) → ℝ} (hle : ∀ σ, f₁ σ ≤ f₂ σ) :
    quenchedExpect β D h g f₁ ≤ quenchedExpect β D h g f₂ := by
  rw [← sub_nonneg, ← quenchedExpect_sub]
  exact quenchedExpect_nonneg β D h g fun σ ↦ sub_nonneg.mpr (hle σ)

theorem nu_add {N S n : ℕ} (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ f₁ σ + f₂ σ) = nu β D h f₁ + nu β D h f₂ := by
  rw [nu_def, nu_def, nu_def]
  simp_rw [quenchedExpect_add]
  exact integral_add (integrable_quenchedExpect β D h f₁) (integrable_quenchedExpect β D h f₂)

theorem nu_neg {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ -f σ) = -nu β D h f := by
  rw [nu_def, nu_def]
  simp_rw [quenchedExpect_neg]
  exact integral_neg _

theorem nu_sub {N S n : ℕ} (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ f₁ σ - f₂ σ) = nu β D h f₁ - nu β D h f₂ := by
  simp only [sub_eq_add_neg, nu_add, nu_neg]

theorem nu_const_mul {N S n : ℕ} (β D h : ℝ) (c : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ c * f σ) = c * nu β D h f := by
  rw [nu_def, nu_def]
  simp_rw [quenchedExpect_const_mul]
  exact integral_const_mul c _

theorem nu_mul_const {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nu β D h (fun σ ↦ f σ * c) = nu β D h f * c := by
  simp_rw [mul_comm _ c]
  exact nu_const_mul β D h c f

theorem nu_div_const {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nu β D h (fun σ ↦ f σ / c) = nu β D h f / c := by
  simp only [div_eq_mul_inv, nu_mul_const]

theorem nu_finset_sum {ι : Type*} {N S n : ℕ} (β D h : ℝ) (s : Finset ι)
    (f : ι → (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ ∑ i ∈ s, f i σ) = ∑ i ∈ s, nu β D h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, nu_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [nu_add, ih]

theorem nu_nonneg {N S n : ℕ} (β D h : ℝ) {f : (Fin n → Config N S) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ nu β D h f := by
  rw [nu_def]
  exact integral_nonneg fun g ↦ quenchedExpect_nonneg β D h g hf

theorem nu_mono {N S n : ℕ} (β D h : ℝ) {f₁ f₂ : (Fin n → Config N S) → ℝ}
    (hle : ∀ σ, f₁ σ ≤ f₂ σ) :
    nu β D h f₁ ≤ nu β D h f₂ := by
  rw [← sub_nonneg, ← nu_sub]
  exact nu_nonneg β D h fun σ ↦ sub_nonneg.mpr (hle σ)

theorem abs_nu_le_of_bdd {N S n : ℕ} (β D h : ℝ) {f : (Fin n → Config N S) → ℝ} {C : ℝ}
    (hf : ∀ σ, |f σ| ≤ C) :
    |nu β D h f| ≤ C := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← nu_const (N := N) (S := S) (n := n) β D h (-C)]
    exact nu_mono β D h fun σ ↦ (abs_le.mp (hf σ)).1
  · rw [← nu_const (N := N) (S := S) (n := n) β D h C]
    exact nu_mono β D h fun σ ↦ (abs_le.mp (hf σ)).2

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`quenchedExpect` invariant. -/
theorem quenchedExpect_comp_equiv {N S m n : ℕ} (β D h : ℝ) (g : Disorder N)
    (e : Fin m ≃ Fin n) (f : (Fin m → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ f (σ ∘ e)) = quenchedExpect β D h g f := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn
  rw [quenchedExpect_def, quenchedExpect_def]
  congr 1
  let E : (Fin m → Config N S) ≃ (Fin m → Config N S) :=
    Equiv.arrowCongr e (Equiv.refl (Config N S))
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hE : ∀ k, E σ k = σ (e.symm k) := fun _ ↦ rfl
  have hcomp' : (fun σ : Fin m → Config N S ↦ f (σ ∘ e)) (E σ) = f σ := by
    refine congrArg f (funext fun k ↦ ?_)
    exact congrArg σ (e.symm_apply_apply k)
  change (fun σ ↦ f (σ ∘ e)) (E σ) * ∏ k, gibbsWeight β D h g (E σ k) =
    f σ * ∏ k, gibbsWeight β D h g (σ k)
  rw [hcomp']
  congr 1
  simp_rw [hE]
  exact Equiv.prod_comp e.symm (fun k ↦ gibbsWeight β D h g (σ k))

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`nu` invariant. -/
theorem nu_comp_equiv {N S m n : ℕ} (β D h : ℝ) (e : Fin m ≃ Fin n)
    (f : (Fin m → Config N S) → ℝ) :
    nu β D h (fun σ ↦ f (σ ∘ e)) = nu β D h f := by
  simp_rw [nu_def, quenchedExpect_comp_equiv β D h _ e f]

private lemma quenchedExpect_mul_split {N S m₁ m₂ : ℕ} (β D h : ℝ) (g : Disorder N)
    (f₁ : (Fin m₁ → Config N S) → ℝ) (f₂ : (Fin m₂ → Config N S) → ℝ) :
    quenchedExpect β D h g
        (fun σ : Fin (m₁ + m₂) → Config N S ↦
          f₁ (fun i ↦ σ (Fin.castAdd m₂ i)) * f₂ (fun j ↦ σ (Fin.natAdd m₁ j))) =
      quenchedExpect β D h g f₁ * quenchedExpect β D h g f₂ := by
  rw [quenchedExpect_def, quenchedExpect_def, quenchedExpect_def, div_mul_div_comm, ← pow_add]
  congr 1
  let E : (Fin m₁ → Config N S) × (Fin m₂ → Config N S) ≃ (Fin (m₁ + m₂) → Config N S) :=
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) (Config N S)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Config N S)))
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have h1 : (fun i ↦ E (σ₁, σ₂) (Fin.castAdd m₂ i)) = σ₁ := by
    ext i
    simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have h2 : (fun j ↦ E (σ₁, σ₂) (Fin.natAdd m₁ j)) = σ₂ := by
    ext j
    simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  have hprod : (∏ k : Fin (m₁ + m₂), gibbsWeight β D h g (E (σ₁, σ₂) k)) =
      (∏ i : Fin m₁, gibbsWeight β D h g (σ₁ i)) *
        (∏ j : Fin m₂, gibbsWeight β D h g (σ₂ j)) := by
    rw [← Equiv.prod_comp finSumFinEquiv (fun k ↦ gibbsWeight β D h g (E (σ₁, σ₂) k)),
      Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  rw [h1, h2, hprod]
  ring

/-- Marginalization / fresh-replica extension for `quenchedExpect` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem quenchedExpect_reindex {N S m n : ℕ} (β D h : ℝ) (g : Disorder N)
    (e : Fin m ↪ Fin n) (f : (Fin m → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ f (σ ∘ e)) = quenchedExpect β D h g f := by
  classical
  let k := Fintype.card ↥((Set.range e)ᶜ)
  let ec : Fin k ≃ ↥((Set.range e)ᶜ) := (Fintype.equivFin ↥((Set.range e)ᶜ)).symm
  let er : Fin m ≃ ↥(Set.range e) := Equiv.ofInjective e e.injective
  let E : Fin (m + k) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((er.sumCongr ec).trans (Equiv.Set.sumCompl (Set.range e)))
  have hE : ∀ i : Fin m, E (Fin.castAdd k i) = e i := by
    intro i
    simp [E, er]
  have hrew := quenchedExpect_comp_equiv β D h g E.symm (fun σ : Fin n → Config N S ↦ f (σ ∘ e))
  have hfun : (fun σ : Fin (m + k) → Config N S ↦ f ((σ ∘ E.symm) ∘ e)) =
      fun σ : Fin (m + k) → Config N S ↦
        f (fun i ↦ σ (Fin.castAdd k i)) * (fun _ : Fin k → Config N S ↦ (1 : ℝ))
          (fun j ↦ σ (Fin.natAdd m j)) := by
    ext σ
    rw [mul_one]
    congr 1
    ext i
    simp [Function.comp_apply, ← hE i]
  rw [← hrew, hfun]
  have hsplit := quenchedExpect_mul_split (N := N) (S := S) (m₁ := m) (m₂ := k) β D h g f
    (fun _ : Fin k → Config N S ↦ (1 : ℝ))
  rw [hsplit, quenchedExpect_const, mul_one]

/-- Marginalization / fresh-replica extension for `nu` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem nu_reindex {N S m n : ℕ} (β D h : ℝ) (e : Fin m ↪ Fin n)
    (f : (Fin m → Config N S) → ℝ) :
    nu β D h (fun σ ↦ f (σ ∘ e)) = nu β D h f := by
  simp_rw [nu_def, quenchedExpect_reindex β D h _ e f]

/-- Under fixed disorder `g`, observables supported on disjoint replica subsets factorize under
`quenchedExpect`. -/
theorem quenchedExpect_mul_of_disjoint {N S m₁ m₂ n : ℕ} (β D h : ℝ) (g : Disorder N)
    (e₁ : Fin m₁ ↪ Fin n) (e₂ : Fin m₂ ↪ Fin n) (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (f₁ : (Fin m₁ → Config N S) → ℝ) (f₂ : (Fin m₂ → Config N S) → ℝ) :
    quenchedExpect β D h g (fun σ ↦ f₁ (σ ∘ e₁) * f₂ (σ ∘ e₂)) =
      quenchedExpect β D h g f₁ * quenchedExpect β D h g f₂ := by
  have hinj : Function.Injective (Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm) := by
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (e₁.injective hxy)
    · exact False.elim (hdisj i j' hxy)
    · exact False.elim (hdisj i' j hxy.symm)
    · exact congrArg Sum.inr (e₂.injective hxy)
  let e₁₂ : Fin (m₁ + m₂) ↪ Fin n := ⟨Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm, hinj⟩
  have h1 : ∀ (σ : Fin n → Config N S),
      (fun i ↦ (σ ∘ e₁₂) (Fin.castAdd m₂ i)) = σ ∘ e₁ := by
    intro σ; ext i; simp [e₁₂, finSumFinEquiv_symm_apply_castAdd]
  have h2 : ∀ (σ : Fin n → Config N S),
      (fun j ↦ (σ ∘ e₁₂) (Fin.natAdd m₁ j)) = σ ∘ e₂ := by
    intro σ; ext j; simp [e₁₂, finSumFinEquiv_symm_apply_natAdd]
  have hrew := quenchedExpect_reindex β D h g e₁₂
    (fun τ : Fin (m₁ + m₂) → Config N S ↦
      f₁ (fun i ↦ τ (Fin.castAdd m₂ i)) * f₂ (fun j ↦ τ (Fin.natAdd m₁ j)))
  simp_rw [h1, h2] at hrew
  rw [hrew, quenchedExpect_mul_split]

/-- Quenched equivariance under simultaneous site permutation of disorder and replicas. -/
theorem quenchedExpect_disorderSitePerm {N S n : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin N))
    (g : Disorder N) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D h (Disorder.sitePerm π g) f =
      quenchedExpect β D h g (fun σ ↦ f (fun k ↦ Config.sitePerm π (σ k))) := by
  rw [quenchedExpect_def, quenchedExpect_def, partitionFun_disorderSitePerm]
  congr 1
  let E : (Fin n → Config N S) ≃ (Fin n → Config N S) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) (Config.sitePermEquiv π)
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hE : E σ = fun k ↦ Config.sitePerm π (σ k) := rfl
  change f (E σ) * ∏ k : Fin n, gibbsWeight β D h (Disorder.sitePerm π g) (E σ k) =
    f (fun k ↦ Config.sitePerm π (σ k)) * ∏ k : Fin n, gibbsWeight β D h g (σ k)
  rw [hE]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact gibbsWeight_disorderSitePerm β D h π g (σ k)

/-- Annealed Gibbs expectations `nu` are invariant under every site permutation
$\pi \in \mathfrak{S}_N$. -/
theorem nu_sitePerm {N S n : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin N))
    (f : (Fin n → Config N S) → ℝ) :
    nu β D h (fun σ ↦ f (fun k ↦ Config.sitePerm π (σ k))) = nu β D h f := by
  rw [nu_def, nu_def]
  simp_rw [← quenchedExpect_disorderSitePerm β D h π _ f]
  have hmp : MeasurePreserving (Disorder.sitePermMeasurableEquiv π)
      (disorderMeasure N) (disorderMeasure N) := by
    simpa [Disorder.coe_sitePermMeasurableEquiv] using measurePreserving_disorderSitePerm π
  have hint := hmp.integral_comp'
    (fun g : Disorder N ↦ quenchedExpect (N := N) (S := S) (n := n) β D h g f)
  change ∫ g, quenchedExpect β D h (Disorder.sitePermMeasurableEquiv π g) f ∂(disorderMeasure N) =
    ∫ g, quenchedExpect β D h g f ∂(disorderMeasure N)
  exact hint

/-- Canonical index type for the Talagrand basis on `n` replicas: $\{T_{k, l} : k < l\} \sqcup
\{T_k : k \in [n]\} \sqcup \{T\} \sqcup \{S_k : k \in [n]\} \sqcup \{S\}$. -/
inductive BasisIdx (n : ℕ) : Type
  | tkl (p : {p : Fin n × Fin n // p.1 < p.2}) : BasisIdx n
  | tk (k : Fin n) : BasisIdx n
  | t : BasisIdx n
  | sk (k : Fin n) : BasisIdx n
  | s : BasisIdx n
  deriving DecidableEq

/-- Equivalence between `BasisIdx n` and its finite sum decomposition. -/
def basisIdxEquivSum (n : ℕ) :
    BasisIdx n ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Unit where
  toFun
    | .tkl p => Sum.inl p
    | .tk k => Sum.inr (Sum.inl k)
    | .t => Sum.inr (Sum.inr (Sum.inl ()))
    | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl p => .tkl p
    | Sum.inr (Sum.inl k) => .tk k
    | Sum.inr (Sum.inr (Sum.inl ())) => .t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl

instance instFintypeBasisIdx (n : ℕ) : Fintype (BasisIdx n) :=
  Fintype.ofEquiv _ (basisIdxEquivSum n).symm

theorem card_basisIdx (n : ℕ) :
    Fintype.card (BasisIdx n) =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} + 2 * n + 2 := by
  rw [Fintype.card_congr (basisIdxEquivSum n)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  omega

end Papers.arxiv_2312_15774
