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

public import Papers.arxiv_2312_15774.Overlaps

import Mathlib.Tactic

/-!
# Cavity Interpolation Hamiltonian and Endpoint Identities

This module formalizes the cavity interpolation scheme separating the last spin $\sigma_N$ from the
first $N - 1$ spins (`\label{eq:inter}`), together with the interpolated quenched and annealed Gibbs
expectations (`quenchedExpectT`, `nuT`), continuity on $[0, 1]$, linearity/monotonicity/reindexing,
the $t = 1$ recovery (`nuT_one_eq_nu`), and the $t = 0$ cavity decoupling identity
(`nuT_zero_mul_eq`) for general `(p q : ℝ)`.

## Main declarations

- **Target overlaps and interpolated Hamiltonian**: `targetOverlapGen`, `lastSiteIdx`,
  `hamiltonianMinus`, `hamiltonianT`, `gibbsWeightT`, `partitionFunT`, `quenchedExpectT`, `nuT`.
- **Analyticity, linearity, reindexing, and endpoints**: `continuousOn_nuT`,
  `quenchedExpectT_reindex`, `nuT_reindex`, `hamiltonianT_one_eq_hamiltonian`,
  `quenchedExpectT_one_eq_quenchedExpect`, `nuT_one_eq_nu`, `quenchedExpectT_zero_mul_eq`,
  `nuT_zero_mul_eq`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{eq:inter}`, lines 460–474): `hamiltonianMinus`, `hamiltonianT`, `nuT`,
    `nuT_one_eq_nu`, `nuT_zero_mul_eq`.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 1. Interpolated Cavity Hamiltonian and Gibbs Expectations -/

/-- Target overlap matrix entry $Q_{k, l} = p$ for $k = l$ and $q$ for $k \ne l$. -/
def targetOverlapGen (p q : ℝ) {n : ℕ} (k l : Fin n) : ℝ :=
  if k = l then p else q

theorem targetOverlapGen_def (p q : ℝ) {n : ℕ} (k l : Fin n) :
    targetOverlapGen p q k l = if k = l then p else q := by rfl

@[simp, grind =]
theorem targetOverlapGen_self (p q : ℝ) {n : ℕ} (k : Fin n) :
    targetOverlapGen p q k k = p := by simp [targetOverlapGen]

@[simp, grind =]
theorem targetOverlapGen_of_ne (p q : ℝ) {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    targetOverlapGen p q k l = q := by simp [targetOverlapGen, hkl]

theorem targetOverlapGen_comm (p q : ℝ) {n : ℕ} (k l : Fin n) :
    targetOverlapGen p q k l = targetOverlapGen p q l k := by
  simp only [targetOverlapGen, eq_comm]

/-- Index $N - 1 \in \mathrm{Fin}(N)$ of the last site when $1 \le N$. -/
def lastSiteIdx {N : ℕ} (hN : 1 ≤ N) : Fin N :=
  ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

theorem lastSiteIdx_def {N : ℕ} (hN : 1 ≤ N) :
    lastSiteIdx hN = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by rfl

@[simp, grind =]
theorem val_lastSiteIdx {N : ℕ} (hN : 1 ≤ N) : (lastSiteIdx hN).1 = N - 1 := by rfl

/-- Cavity Hamiltonian $H_{N-1}(\bm{\rho})$ on the first $N - 1$ sites:
$\frac{\beta}{\sqrt{N}} \sum_{1 \le i < j \le N - 1} g_{i,j} \sigma_i \sigma_j
  + D \sum_{i = 1}^{N - 1} \sigma_i^2 + h \sum_{i = 1}^{N - 1} \sigma_i$. -/
noncomputable def hamiltonianMinus {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (g : Disorder N) (σ : Config N S) : ℝ :=
  (β / Real.sqrt (N : ℝ)) *
      (∑ b : BondIdx N with b.1.2 < lastSiteIdx hN,
        g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) +
    D * (∑ i : Fin N with i < lastSiteIdx hN, (Spin.toReal (σ i)) ^ 2) +
    h * (∑ i : Fin N with i < lastSiteIdx hN, Spin.toReal (σ i))

theorem hamiltonianMinus_def {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (g : Disorder N) (σ : Config N S) :
    hamiltonianMinus hN β D h g σ =
      (β / Real.sqrt (N : ℝ)) *
          (∑ b : BondIdx N with b.1.2.1 < N - 1,
            g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) +
        D * (∑ i : Fin N with i.1 < N - 1, (Spin.toReal (σ i)) ^ 2) +
        h * (∑ i : Fin N with i.1 < N - 1, Spin.toReal (σ i)) := by rfl

/-- Interpolated cavity Hamiltonian $H_N^t(\bm{\sigma})$ (`\label{eq:inter}`) interpolating at
parameter $t \in [0, 1]$ between the decoupled cavity model ($t = 0$) and the original
Ghatak-Sherrington Hamiltonian ($t = 1$). -/
noncomputable def hamiltonianT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) : ℝ :=
  hamiltonianMinus hN β D h g σ +
    Spin.toReal (σ (lastSiteIdx hN)) *
      (Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
          (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, g b * Spin.toReal (σ b.1.1)) +
        Real.sqrt (1 - t) * β * η * Real.sqrt q) +
    (1 - t) * (β ^ 2 / 2) * (p - q) * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2 +
    D * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2 +
    h * Spin.toReal (σ (lastSiteIdx hN))

theorem hamiltonianT_def {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    hamiltonianT hN β D h p q t g η σ =
      hamiltonianMinus hN β D h g σ +
        Spin.toReal (σ (lastSiteIdx hN)) *
          (Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
              (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, g b * Spin.toReal (σ b.1.1)) +
            Real.sqrt (1 - t) * β * η * Real.sqrt q) +
        (1 - t) * (β ^ 2 / 2) * (p - q) * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2 +
        D * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2 +
        h * Spin.toReal (σ (lastSiteIdx hN)) := by rfl

/-- Unnormalized interpolated Boltzmann-Gibbs weight $\exp(H_N^t(\bm{\sigma}))$. -/
noncomputable def gibbsWeightT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) : ℝ :=
  Real.exp (hamiltonianT hN β D h p q t g η σ)

theorem gibbsWeightT_def {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    gibbsWeightT hN β D h p q t g η σ = Real.exp (hamiltonianT hN β D h p q t g η σ) := by rfl

/-- Interpolated partition function $Z_N^t(\beta, D, h, p, q) = \sum_\sigma \exp(H_N^t(\sigma))$.
-/
noncomputable def partitionFunT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) : ℝ :=
  ∑ σ : Config N S, gibbsWeightT hN β D h p q t g η σ

theorem partitionFunT_def {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    partitionFunT (S := S) hN β D h p q t g η =
      ∑ σ : Config N S, gibbsWeightT hN β D h p q t g η σ := by rfl

theorem gibbsWeightT_pos {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    0 < gibbsWeightT hN β D h p q t g η σ := Real.exp_pos _

theorem gibbsWeightT_nonneg {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    0 ≤ gibbsWeightT hN β D h p q t g η σ := (gibbsWeightT_pos hN β D h p q t g η σ).le

theorem partitionFunT_pos {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    0 < partitionFunT (S := S) hN β D h p q t g η :=
  Finset.sum_pos (fun σ _ ↦ gibbsWeightT_pos hN β D h p q t g η σ) Finset.univ_nonempty

theorem partitionFunT_nonneg {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    0 ≤ partitionFunT (S := S) hN β D h p q t g η :=
  (partitionFunT_pos hN β D h p q t g η).le

theorem partitionFunT_ne_zero {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    partitionFunT (S := S) hN β D h p q t g η ≠ 0 :=
  (partitionFunT_pos hN β D h p q t g η).ne'

/-- Interpolated quenched expectation $\langle f \rangle_t$ at fixed disorder `(g, η)`. -/
noncomputable def quenchedExpectT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) : ℝ :=
  (∑ σ : Fin n → Config N S, f σ * ∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
    (partitionFunT (S := S) hN β D h p q t g η) ^ n

theorem quenchedExpectT_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η f =
      (∑ σ : Fin n → Config N S, f σ * ∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
        (partitionFunT (S := S) hN β D h p q t g η) ^ n := by rfl

/-- Interpolated annealed Gibbs expectation $\nu_t(f) = \mathbb{E}[\langle f \rangle_t]$
averaged over `(disorderMeasure N).prod (gaussianReal 0 1)`. -/
noncomputable def nuT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  ∫ x : Disorder N × ℝ, quenchedExpectT hN β D h p q t x.1 x.2 f
    ∂((disorderMeasure N).prod (gaussianReal 0 1))

theorem nuT_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t f =
      ∫ x : Disorder N × ℝ, quenchedExpectT hN β D h p q t x.1 x.2 f
        ∂((disorderMeasure N).prod (gaussianReal 0 1)) := by rfl

/-! ### 2. Boundedness, Continuity, Linearity, and Reindexing -/

private lemma sum_prod_gibbsWeightT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    (∑ σ : Fin n → Config N S, ∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) =
      (partitionFunT (S := S) hN β D h p q t g η) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Config N S) ↦ gibbsWeightT hN β D h p q t g η τ)]
  simp [partitionFunT_def]

private lemma replicaProbWeightT_nonneg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Fin n → Config N S) :
    0 ≤ (∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
      (partitionFunT (S := S) hN β D h p q t g η) ^ n :=
  div_nonneg (Finset.prod_nonneg fun k _ ↦ gibbsWeightT_nonneg hN β D h p q t g η (σ k))
    (pow_nonneg (partitionFunT_nonneg (S := S) hN β D h p q t g η) n)

private lemma sum_replicaProbWeightT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    (∑ σ : Fin n → Config N S,
        (∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
          (partitionFunT (S := S) hN β D h p q t g η) ^ n) = 1 := by
  rw [← Finset.sum_div, sum_prod_gibbsWeightT,
    div_self (pow_ne_zero n (partitionFunT_ne_zero (S := S) hN β D h p q t g η))]

private lemma replicaProbWeightT_le_one {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Fin n → Config N S) :
    (∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
      (partitionFunT (S := S) hN β D h p q t g η) ^ n ≤ 1 := by
  rw [← sum_replicaProbWeightT (N := N) (S := S) (n := n) hN β D h p q t g η]
  exact Finset.single_le_sum (fun τ _ ↦ replicaProbWeightT_nonneg hN β D h p q t g η τ)
    (Finset.mem_univ σ)

theorem abs_quenchedExpectT_le_sum {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) :
    |quenchedExpectT hN β D h p q t g η f| ≤ ∑ σ : Fin n → Config N S, |f σ| := by
  rw [quenchedExpectT_def, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [mul_div_assoc, abs_mul, abs_of_nonneg (replicaProbWeightT_nonneg hN β D h p q t g η σ)]
  exact mul_le_of_le_one_right (abs_nonneg (f σ))
    (replicaProbWeightT_le_one hN β D h p q t g η σ)

theorem abs_quenchedExpectT_le_of_bdd {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) {f : (Fin n → Config N S) → ℝ} {C : ℝ} (hf : ∀ σ, |f σ| ≤ C) :
    |quenchedExpectT hN β D h p q t g η f| ≤ C := by
  rw [quenchedExpectT_def, Finset.sum_div]
  calc
    |∑ σ : Fin n → Config N S,
        f σ * (∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
          (partitionFunT (S := S) hN β D h p q t g η) ^ n|
      ≤ ∑ σ : Fin n → Config N S,
          |f σ| *
            ((∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
              (partitionFunT (S := S) hN β D h p q t g η) ^ n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun σ _ ↦ ?_))
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (replicaProbWeightT_nonneg hN β D h p q t g η σ)]
    _ ≤ ∑ σ : Fin n → Config N S,
          C * ((∏ k : Fin n, gibbsWeightT hN β D h p q t g η (σ k)) /
            (partitionFunT (S := S) hN β D h p q t g η) ^ n) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_right (hf σ) (replicaProbWeightT_nonneg hN β D h p q t g η σ)
    _ = C := by rw [← Finset.mul_sum, sum_replicaProbWeightT, mul_one]

theorem continuous_hamiltonianT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (σ : Config N S) :
    Continuous (fun x : Disorder N × ℝ ↦ hamiltonianT hN β D h p q t x.1 x.2 σ) := by
  unfold hamiltonianT hamiltonianMinus
  fun_prop

theorem continuous_gibbsWeightT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (σ : Config N S) :
    Continuous (fun x : Disorder N × ℝ ↦ gibbsWeightT hN β D h p q t x.1 x.2 σ) :=
  Real.continuous_exp.comp (continuous_hamiltonianT hN β D h p q t σ)

theorem continuous_partitionFunT {N S : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ) :
    Continuous (fun x : Disorder N × ℝ ↦ partitionFunT (S := S) hN β D h p q t x.1 x.2) :=
  continuous_finsetSum _ fun σ _ ↦ continuous_gibbsWeightT hN β D h p q t σ

theorem continuous_quenchedExpectT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    Continuous (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2 f) := by
  unfold quenchedExpectT
  refine Continuous.div ?_ ((continuous_partitionFunT (S := S) hN β D h p q t).pow n)
    (fun x ↦ pow_ne_zero n (partitionFunT_ne_zero (S := S) hN β D h p q t x.1 x.2))
  exact continuous_finsetSum _ fun σ _ ↦
    continuous_const.mul
      (continuous_finsetProd _ fun k _ ↦ continuous_gibbsWeightT hN β D h p q t (σ k))

theorem integrable_quenchedExpectT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    Integrable (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2 f)
      ((disorderMeasure N).prod (gaussianReal 0 1)) :=
  Integrable.of_bound (continuous_quenchedExpectT hN β D h p q t f).aestronglyMeasurable
    (∑ σ : Fin n → Config N S, |f σ|)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 f)

theorem continuous_hamiltonianT_t {N S : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    Continuous (fun t : ℝ ↦ hamiltonianT hN β D h p q t g η σ) := by
  unfold hamiltonianT
  fun_prop

theorem continuous_quenchedExpectT_t {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) :
    Continuous (fun t : ℝ ↦ quenchedExpectT hN β D h p q t g η f) := by
  have hw : ∀ σ : Config N S, Continuous (fun t : ℝ ↦ gibbsWeightT hN β D h p q t g η σ) :=
    fun σ ↦ Real.continuous_exp.comp (continuous_hamiltonianT_t hN β D h p q g η σ)
  unfold quenchedExpectT partitionFunT
  refine Continuous.div ?_ ((continuous_finsetSum _ fun σ _ ↦ hw σ).pow n)
    (fun t ↦ pow_ne_zero n (partitionFunT_ne_zero (S := S) hN β D h p q t g η))
  exact continuous_finsetSum _ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hw (σ k))

theorem continuous_nuT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    Continuous (fun t : ℝ ↦ nuT hN β D h p q t f) := by
  simp_rw [nuT_def]
  exact continuous_of_dominated
    (fun t ↦ (continuous_quenchedExpectT hN β D h p q t f).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 f)
    (integrable_const (∑ σ : Fin n → Config N S, |f σ|))
    (Eventually.of_forall fun x ↦ continuous_quenchedExpectT_t hN β D h p q x.1 x.2 f)

/-- Continuity of $t \mapsto \nu_t(f)$ on `[0, 1]`. -/
theorem continuousOn_nuT {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    ContinuousOn (fun t : ℝ ↦ nuT hN β D h p q t f) (Set.Icc 0 1) :=
  (continuous_nuT hN β D h p q f).continuousOn

@[simp]
theorem quenchedExpectT_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η c : ℝ) :
    quenchedExpectT (S := S) (n := n) hN β D h p q t g η (fun _ ↦ c) = c := by
  rw [quenchedExpectT_def, ← Finset.mul_sum, sum_prod_gibbsWeightT,
    mul_div_cancel_right₀ c (pow_ne_zero n (partitionFunT_ne_zero (S := S) hN β D h p q t g η))]

@[simp]
theorem quenchedExpectT_zero {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) :
    quenchedExpectT (S := S) (n := n) hN β D h p q t g η (0 : (Fin n → Config N S) → ℝ) = 0 :=
  quenchedExpectT_const hN β D h p q t g η 0

@[simp]
theorem nuT_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t c : ℝ) :
    nuT (N := N) (S := S) (n := n) hN β D h p q t (fun _ ↦ c) = c := by simp [nuT_def]

@[simp]
theorem nuT_zero {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ) :
    nuT (N := N) (S := S) (n := n) hN β D h p q t (0 : (Fin n → Config N S) → ℝ) = 0 :=
  nuT_const hN β D h p q t 0

theorem quenchedExpectT_add {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f₁ σ + f₂ σ) =
      quenchedExpectT hN β D h p q t g η f₁ + quenchedExpectT hN β D h p q t g η f₂ := by
  rw [quenchedExpectT_def, quenchedExpectT_def, quenchedExpectT_def, ← add_div,
    ← Finset.sum_add_distrib]
  refine congrArg (· / (partitionFunT (S := S) hN β D h p q t g η) ^ n)
    (Finset.sum_congr rfl fun σ _ ↦ ?_)
  ring

theorem quenchedExpectT_neg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ -f σ) =
      -quenchedExpectT hN β D h p q t g η f := by
  rw [quenchedExpectT_def, quenchedExpectT_def, ← neg_div, ← Finset.sum_neg_distrib]
  refine congrArg (· / (partitionFunT (S := S) hN β D h p q t g η) ^ n)
    (Finset.sum_congr rfl fun σ _ ↦ ?_)
  ring

theorem quenchedExpectT_sub {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f₁ σ - f₂ σ) =
      quenchedExpectT hN β D h p q t g η f₁ - quenchedExpectT hN β D h p q t g η f₂ := by
  simp only [sub_eq_add_neg, quenchedExpectT_add, quenchedExpectT_neg]

theorem quenchedExpectT_const_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η c : ℝ) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ c * f σ) =
      c * quenchedExpectT hN β D h p q t g η f := by
  rw [quenchedExpectT_def, quenchedExpectT_def, mul_div_assoc']
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem quenchedExpectT_mul_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f σ * c) =
      quenchedExpectT hN β D h p q t g η f * c := by
  simp_rw [mul_comm _ c]; exact quenchedExpectT_const_mul hN β D h p q t g η c f

theorem quenchedExpectT_div_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f σ / c) =
      quenchedExpectT hN β D h p q t g η f / c := by
  simp only [div_eq_mul_inv, quenchedExpectT_mul_const]

theorem quenchedExpectT_finset_sum {ι : Type*} {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (s : Finset ι) (f : ι → (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ ∑ i ∈ s, f i σ) =
      ∑ i ∈ s, quenchedExpectT hN β D h p q t g η (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, quenchedExpectT_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [quenchedExpectT_add, ih]

theorem quenchedExpectT_nonneg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ quenchedExpectT hN β D h p q t g η f := by
  rw [quenchedExpectT_def]
  exact div_nonneg
    (Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (hf σ) (Finset.prod_nonneg fun k _ ↦ gibbsWeightT_nonneg hN β D h p q t g η (σ k)))
    (pow_nonneg (partitionFunT_nonneg (S := S) hN β D h p q t g η) n)

theorem quenchedExpectT_mono {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) {f₁ f₂ : (Fin n → Config N S) → ℝ} (hle : ∀ σ, f₁ σ ≤ f₂ σ) :
    quenchedExpectT hN β D h p q t g η f₁ ≤ quenchedExpectT hN β D h p q t g η f₂ := by
  rw [← sub_nonneg, ← quenchedExpectT_sub]
  exact quenchedExpectT_nonneg hN β D h p q t g η fun σ ↦ sub_nonneg.mpr (hle σ)

theorem nuT_add {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ f₁ σ + f₂ σ) =
      nuT hN β D h p q t f₁ + nuT hN β D h p q t f₂ := by
  rw [nuT_def, nuT_def, nuT_def]; simp_rw [quenchedExpectT_add]
  exact integral_add (integrable_quenchedExpectT hN β D h p q t f₁)
    (integrable_quenchedExpectT hN β D h p q t f₂)

theorem nuT_neg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ -f σ) = -nuT hN β D h p q t f := by
  rw [nuT_def, nuT_def]; simp_rw [quenchedExpectT_neg]; exact integral_neg _

theorem nuT_sub {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ f₁ σ - f₂ σ) =
      nuT hN β D h p q t f₁ - nuT hN β D h p q t f₂ := by
  simp only [sub_eq_add_neg, nuT_add, nuT_neg]

theorem nuT_const_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t c : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ c * f σ) = c * nuT hN β D h p q t f := by
  rw [nuT_def, nuT_def]; simp_rw [quenchedExpectT_const_mul]; exact integral_const_mul c _

theorem nuT_mul_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nuT hN β D h p q t (fun σ ↦ f σ * c) = nuT hN β D h p q t f * c := by
  simp_rw [mul_comm _ c]; exact nuT_const_mul hN β D h p q t c f

theorem nuT_div_const {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nuT hN β D h p q t (fun σ ↦ f σ / c) = nuT hN β D h p q t f / c := by
  simp only [div_eq_mul_inv, nuT_mul_const]

theorem nuT_finset_sum {ι : Type*} {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (s : Finset ι) (f : ι → (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ ∑ i ∈ s, f i σ) = ∑ i ∈ s, nuT hN β D h p q t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, nuT_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [nuT_add, ih]

theorem nuT_nonneg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ nuT hN β D h p q t f := by
  rw [nuT_def]; exact integral_nonneg fun x ↦ quenchedExpectT_nonneg hN β D h p q t x.1 x.2 hf

theorem nuT_mono {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    {f₁ f₂ : (Fin n → Config N S) → ℝ} (hle : ∀ σ, f₁ σ ≤ f₂ σ) :
    nuT hN β D h p q t f₁ ≤ nuT hN β D h p q t f₂ := by
  rw [← sub_nonneg, ← nuT_sub]; exact nuT_nonneg hN β D h p q t fun σ ↦ sub_nonneg.mpr (hle σ)

theorem abs_nuT_le_of_bdd {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    {f : (Fin n → Config N S) → ℝ} {C : ℝ} (hf : ∀ σ, |f σ| ≤ C) :
    |nuT hN β D h p q t f| ≤ C := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← nuT_const (N := N) (S := S) (n := n) hN β D h p q t (-C)]
    exact nuT_mono hN β D h p q t fun σ ↦ (abs_le.mp (hf σ)).1
  · rw [← nuT_const (N := N) (S := S) (n := n) hN β D h p q t C]
    exact nuT_mono hN β D h p q t fun σ ↦ (abs_le.mp (hf σ)).2

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`quenchedExpectT` invariant. -/
theorem quenchedExpectT_comp_equiv {N S m n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (e : Fin m ≃ Fin n) (f : (Fin m → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f (σ ∘ e)) =
      quenchedExpectT hN β D h p q t g η f := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn; rw [quenchedExpectT_def, quenchedExpectT_def]; congr 1
  let E : (Fin m → Config N S) ≃ (Fin m → Config N S) :=
    Equiv.arrowCongr e (Equiv.refl (Config N S))
  rw [← Equiv.sum_comp E]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hE : ∀ k, E σ k = σ (e.symm k) := fun _ ↦ rfl
  have hcomp' : (fun σ : Fin m → Config N S ↦ f (σ ∘ e)) (E σ) = f σ :=
    congrArg f (funext fun k ↦ congrArg σ (e.symm_apply_apply k))
  change (fun σ ↦ f (σ ∘ e)) (E σ) * ∏ k, gibbsWeightT hN β D h p q t g η (E σ k) =
    f σ * ∏ k, gibbsWeightT hN β D h p q t g η (σ k)
  rw [hcomp']; congr 1; simp_rw [hE]
  exact Equiv.prod_comp e.symm (fun k ↦ gibbsWeightT hN β D h p q t g η (σ k))

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`nuT` invariant. -/
theorem nuT_comp_equiv {N S m n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (e : Fin m ≃ Fin n) (f : (Fin m → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ f (σ ∘ e)) = nuT hN β D h p q t f := by
  simp_rw [nuT_def, quenchedExpectT_comp_equiv hN β D h p q t _ _ e f]

private lemma quenchedExpectT_mul_split {N S m₁ m₂ : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (f₁ : (Fin m₁ → Config N S) → ℝ) (f₂ : (Fin m₂ → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η
        (fun σ : Fin (m₁ + m₂) → Config N S ↦
          f₁ (fun i ↦ σ (Fin.castAdd m₂ i)) * f₂ (fun j ↦ σ (Fin.natAdd m₁ j))) =
      quenchedExpectT hN β D h p q t g η f₁ * quenchedExpectT hN β D h p q t g η f₂ := by
  rw [quenchedExpectT_def, quenchedExpectT_def, quenchedExpectT_def, div_mul_div_comm, ← pow_add]
  congr 1
  let E : (Fin m₁ → Config N S) × (Fin m₂ → Config N S) ≃ (Fin (m₁ + m₂) → Config N S) :=
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) (Config N S)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Config N S)))
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have h1 : (fun i ↦ E (σ₁, σ₂) (Fin.castAdd m₂ i)) = σ₁ := by
    ext i; simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have h2 : (fun j ↦ E (σ₁, σ₂) (Fin.natAdd m₁ j)) = σ₂ := by
    ext j; simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  have hprod : (∏ k : Fin (m₁ + m₂), gibbsWeightT hN β D h p q t g η (E (σ₁, σ₂) k)) =
      (∏ i : Fin m₁, gibbsWeightT hN β D h p q t g η (σ₁ i)) *
        (∏ j : Fin m₂, gibbsWeightT hN β D h p q t g η (σ₂ j)) := by
    rw [← Equiv.prod_comp finSumFinEquiv
        (fun k ↦ gibbsWeightT hN β D h p q t g η (E (σ₁, σ₂) k)),
      Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  rw [h1, h2, hprod]; ring

/-- Marginalization / fresh-replica extension for `quenchedExpectT` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem quenchedExpectT_reindex {N S m n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (g : Disorder N) (η : ℝ) (e : Fin m ↪ Fin n) (f : (Fin m → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q t g η (fun σ ↦ f (σ ∘ e)) =
      quenchedExpectT hN β D h p q t g η f := by
  classical
  let k := Fintype.card ↥((Set.range e)ᶜ)
  let ec : Fin k ≃ ↥((Set.range e)ᶜ) := (Fintype.equivFin ↥((Set.range e)ᶜ)).symm
  let er : Fin m ≃ ↥(Set.range e) := Equiv.ofInjective e e.injective
  let E : Fin (m + k) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((er.sumCongr ec).trans (Equiv.Set.sumCompl (Set.range e)))
  have hE : ∀ i : Fin m, E (Fin.castAdd k i) = e i := fun i ↦ by simp [E, er]
  have hrew := quenchedExpectT_comp_equiv hN β D h p q t g η E.symm
    (fun σ : Fin n → Config N S ↦ f (σ ∘ e))
  have hfun : (fun σ : Fin (m + k) → Config N S ↦ f ((σ ∘ E.symm) ∘ e)) =
      fun σ : Fin (m + k) → Config N S ↦
        f (fun i ↦ σ (Fin.castAdd k i)) * (fun _ : Fin k → Config N S ↦ (1 : ℝ))
          (fun j ↦ σ (Fin.natAdd m j)) := by
    ext σ; rw [mul_one]; congr 1; ext i; simp [Function.comp_apply, ← hE i]
  rw [← hrew, hfun]
  have hsplit := quenchedExpectT_mul_split (N := N) (S := S) (m₁ := m) (m₂ := k) hN β D h p q t
    g η f (fun _ : Fin k → Config N S ↦ (1 : ℝ))
  rw [hsplit, quenchedExpectT_const, mul_one]

/-- Marginalization / fresh-replica extension for `nuT` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem nuT_reindex {N S m n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (e : Fin m ↪ Fin n) (f : (Fin m → Config N S) → ℝ) :
    nuT hN β D h p q t (fun σ ↦ f (σ ∘ e)) = nuT hN β D h p q t f := by
  simp_rw [nuT_def, quenchedExpectT_reindex hN β D h p q t _ _ e f]

/-! ### 3. Endpoint Recovery ($t = 1$) and Cavity Decoupling ($t = 0$) -/

private lemma sum_bond_split_last {N : ℕ} (hN : 1 ≤ N) (f : BondIdx N → ℝ) :
    (∑ b : BondIdx N, f b) =
      (∑ b : BondIdx N with b.1.2.1 < N - 1, f b) +
        (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, f b) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun b : BondIdx N ↦ b.1.2.1 < N - 1)
      (Finset.univ.filter fun b : BondIdx N ↦ b.1.2 = lastSiteIdx hN) := by
    rw [Finset.disjoint_filter]; intro b _ h1 h2
    have hval : b.1.2.1 = N - 1 := congrArg Fin.val h2; omega
  have hunion :
      (Finset.univ.filter fun b : BondIdx N ↦ b.1.2.1 < N - 1) ∪
        (Finset.univ.filter fun b : BondIdx N ↦ b.1.2 = lastSiteIdx hN) =
      Finset.univ := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hb : b.1.2.1 < N := b.1.2.2
    by_cases hlt : b.1.2.1 < N - 1
    · exact Or.inl hlt
    · right; ext; simp only [val_lastSiteIdx]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_site_split_last {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) = (∑ i : Fin N with i.1 < N - 1, f i) + f (lastSiteIdx hN) := by
  classical
  have hfilter : Finset.univ.erase (lastSiteIdx hN) =
      Finset.univ.filter fun i : Fin N ↦ i.1 < N - 1 := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    constructor
    · intro hne; have hi : i.1 < N := i.2; have hne' : i.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h); omega
    · intro hlt heq; have hval : i.1 = N - 1 := congrArg Fin.val heq; omega
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (lastSiteIdx hN)), hfilter, add_comm]

/-- At $t = 1$, the interpolated Hamiltonian $H_N^1(\bm{\sigma})$ coincides identically with the
full Ghatak-Sherrington Hamiltonian $H_N(\bm{\sigma})$. -/
@[simp]
theorem hamiltonianT_one_eq_hamiltonian {N S : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) :
    hamiltonianT hN β D h p q 1 g η σ = hamiltonian β D h g σ := by
  rw [hamiltonianT_def, hamiltonianMinus_def, hamiltonian_def]
  simp only [sub_self, Real.sqrt_zero, Real.sqrt_one, one_mul, zero_mul, add_zero]
  have hbond :
      (∑ b : BondIdx N, g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) =
        (∑ b : BondIdx N with b.1.2.1 < N - 1,
            g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) +
          Spin.toReal (σ (lastSiteIdx hN)) *
            (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, g b * Spin.toReal (σ b.1.1)) := by
    rw [sum_bond_split_last hN]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; rw [hb]; ring
  have hsq :
      (∑ i : Fin N, (Spin.toReal (σ i)) ^ 2) =
        (∑ i : Fin N with i.1 < N - 1, (Spin.toReal (σ i)) ^ 2) +
          (Spin.toReal (σ (lastSiteIdx hN))) ^ 2 := sum_site_split_last hN _
  have hlin :
      (∑ i : Fin N, Spin.toReal (σ i)) =
        (∑ i : Fin N with i.1 < N - 1, Spin.toReal (σ i)) +
          Spin.toReal (σ (lastSiteIdx hN)) := sum_site_split_last hN _
  rw [hbond, hsq, hlin]; ring

@[simp]
theorem quenchedExpectT_one_eq_quenchedExpect {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpectT hN β D h p q 1 g η f = quenchedExpect β D h g f := by
  have hw : ∀ σ : Config N S, gibbsWeightT hN β D h p q 1 g η σ = gibbsWeight β D h g σ :=
    fun σ ↦ by rw [gibbsWeightT_def, gibbsWeight_def, hamiltonianT_one_eq_hamiltonian]
  have hz : partitionFunT (S := S) hN β D h p q 1 g η = partitionFun (S := S) β D h g := by
    rw [partitionFunT_def, partitionFun_def]; exact Finset.sum_congr rfl fun σ _ ↦ hw σ
  rw [quenchedExpectT_def, quenchedExpect_def, hz]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  exact Finset.prod_congr rfl fun k _ ↦ hw (σ k)

/-- At $t = 1$, the interpolated annealed Gibbs expectation recovers $\nu_1(f) = \nu(f)$. -/
@[simp]
theorem nuT_one_eq_nu {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuT hN β D h p q 1 f = nu β D h f := by
  rw [nuT_def, nu_def]; simp_rw [quenchedExpectT_one_eq_quenchedExpect]
  have heq : (fun x : Disorder N × ℝ ↦ quenchedExpect β D h x.1 f) =
      fun x : Disorder N × ℝ ↦ quenchedExpect β D h x.1 f * (1 : ℝ) := by ext x; ring
  rw [heq, integral_prod_mul (fun g ↦ quenchedExpect β D h g f) (fun _ : ℝ ↦ (1 : ℝ))]
  simp

private def configSplitLastEquiv {N S : ℕ} (hN : 1 ≤ N) :
    Config N S ≃ (Spin S × (Fin (N - 1) → Spin S)) where
  toFun σ := (σ (lastSiteIdx hN), fun i ↦ σ (Fin.castLT i (by omega)))
  invFun p i := if hi : i.1 < N - 1 then p.2 ⟨i.1, hi⟩ else p.1
  left_inv σ := by
    ext i
    by_cases hi : i.1 < N - 1
    · simp [hi]
    · have hlast : i = lastSiteIdx hN := by
        ext; have hiN : i.1 < N := i.2; simp [lastSiteIdx]; omega
      subst hlast; simp [lastSiteIdx]
  right_inv p := by ext <;> simp [lastSiteIdx]

private lemma configSplitLastEquiv_symm_last {N S : ℕ} (hN : 1 ≤ N)
    (s : Spin S) (ρ : Fin (N - 1) → Spin S) :
    (configSplitLastEquiv hN).symm (s, ρ) (lastSiteIdx hN) = s := by
  simp [configSplitLastEquiv, lastSiteIdx]

private lemma configSplitLastEquiv_symm_lt {N S : ℕ} (hN : 1 ≤ N)
    (s : Spin S) (ρ : Fin (N - 1) → Spin S) {i : Fin N} (hi : i.1 < N - 1) :
    (configSplitLastEquiv hN).symm (s, ρ) i = ρ ⟨i.1, hi⟩ := by
  simp [configSplitLastEquiv, hi]

private lemma hamiltonianMinus_eq_of_eq_init {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (g : Disorder N) {σ τ : Config N S}
    (hinit : ∀ i : Fin N, i.1 < N - 1 → σ i = τ i) :
    hamiltonianMinus hN β D h g σ = hamiltonianMinus hN β D h g τ := by
  rw [hamiltonianMinus_def, hamiltonianMinus_def]
  have h1 :
      (∑ b : BondIdx N with b.1.2.1 < N - 1,
          g b * Spin.toReal (σ b.1.1) * Spin.toReal (σ b.1.2)) =
        ∑ b : BondIdx N with b.1.2.1 < N - 1,
          g b * Spin.toReal (τ b.1.1) * Spin.toReal (τ b.1.2) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hinit b.1.1 (lt_trans b.2 hb), hinit b.1.2 hb]
  have h2 :
      (∑ i : Fin N with i.1 < N - 1, (Spin.toReal (σ i)) ^ 2) =
        ∑ i : Fin N with i.1 < N - 1, (Spin.toReal (τ i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hinit i hi]
  have h3 :
      (∑ i : Fin N with i.1 < N - 1, Spin.toReal (σ i)) =
        ∑ i : Fin N with i.1 < N - 1, Spin.toReal (τ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hinit i hi]
  rw [h1, h2, h3]

private noncomputable def singleSpinWeightZero {S : ℕ} (β D h p q η : ℝ) (s : Spin S) : ℝ :=
  Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
    (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q)))

private noncomputable def singleSpinPartZero (S : ℕ) (β D h p q η : ℝ) : ℝ :=
  ∑ s : Spin S, singleSpinWeightZero β D h p q η s

private lemma singleSpinPartZero_ne_zero (S : ℕ) (β D h p q η : ℝ) :
    singleSpinPartZero S β D h p q η ≠ 0 :=
  (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private noncomputable def minusWeight {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (g : Disorder N) (ρ : Fin (N - 1) → Spin S) : ℝ :=
  Real.exp (hamiltonianMinus hN β D h g ((configSplitLastEquiv hN).symm (Spin.zero S, ρ)))

private noncomputable def minusPart {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (g : Disorder N) : ℝ :=
  ∑ ρ : Fin (N - 1) → Spin S, minusWeight (S := S) hN β D h g ρ

private lemma minusPart_ne_zero {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (g : Disorder N) :
    minusPart (S := S) hN β D h g ≠ 0 :=
  (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma gibbsWeightT_zero_split {N S : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (s : Spin S) (ρ : Fin (N - 1) → Spin S) :
    gibbsWeightT hN β D h p q 0 g η ((configSplitLastEquiv hN).symm (s, ρ)) =
      singleSpinWeightZero β D h p q η s * minusWeight hN β D h g ρ := by
  rw [gibbsWeightT_def, singleSpinWeightZero, minusWeight, ← Real.exp_add]; congr 1
  rw [hamiltonianT_def]
  have hminus :
      hamiltonianMinus hN β D h g ((configSplitLastEquiv hN).symm (s, ρ)) =
        hamiltonianMinus hN β D h g ((configSplitLastEquiv hN).symm (Spin.zero S, ρ)) :=
    hamiltonianMinus_eq_of_eq_init hN β D h g fun i hi ↦ by
      rw [configSplitLastEquiv_symm_lt hN s ρ hi,
        configSplitLastEquiv_symm_lt hN (Spin.zero S) ρ hi]
  rw [hminus, configSplitLastEquiv_symm_last]
  simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, one_mul, zero_add]; ring

private lemma partitionFunT_zero_eq {N S : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) :
    partitionFunT (S := S) hN β D h p q 0 g η =
      singleSpinPartZero S β D h p q η * minusPart (S := S) hN β D h g := by
  rw [partitionFunT_def,
    ← Equiv.sum_comp (configSplitLastEquiv hN).symm
      (fun σ : Config N S ↦ gibbsWeightT hN β D h p q 0 g η σ),
    Fintype.sum_prod_type]
  simp_rw [gibbsWeightT_zero_split]
  rw [singleSpinPartZero, minusPart, Finset.sum_mul_sum]

private lemma quenchedExpectT_zero_split_aux {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (F : (Fin n → Spin S) → ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    quenchedExpectT hN β D h p q 0 g η (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) =
      ((∑ s : Fin n → Spin S, F s * ∏ r : Fin n, singleSpinWeightZero β D h p q η (s r)) /
        (singleSpinPartZero S β D h p q η) ^ n) *
        ((∑ ρ : Fin n → Fin (N - 1) → Spin S,
            G ((Equiv.arrowCongr (Equiv.refl (Fin n)) (configSplitLastEquiv hN).symm)
                ((Equiv.arrowProdEquivProdArrow (Fin n)
                  (fun _ ↦ Spin S) (fun _ ↦ Fin (N - 1) → Spin S)).symm
                  (fun _ ↦ Spin.zero S, ρ))) *
              ∏ r : Fin n, minusWeight hN β D h g (ρ r)) /
          (minusPart (S := S) hN β D h g) ^ n) := by
  let E : (Fin n → Spin S) × (Fin n → Fin (N - 1) → Spin S) ≃ (Fin n → Config N S) :=
    (Equiv.arrowProdEquivProdArrow (Fin n)
      (fun _ ↦ Spin S) (fun _ ↦ Fin (N - 1) → Spin S)).symm.trans
      (Equiv.arrowCongr (Equiv.refl (Fin n)) (configSplitLastEquiv hN).symm)
  have hE_apply : ∀ s ρ r, E (s, ρ) r = (configSplitLastEquiv hN).symm (s r, ρ r) := fun _ _ _ ↦ rfl
  let G0 : (Fin n → Fin (N - 1) → Spin S) → ℝ := fun ρ ↦ G (E (fun _ ↦ Spin.zero S, ρ))
  have hG_eq : ∀ s ρ, G (E (s, ρ)) = G0 ρ := fun s ρ ↦ hG _ _ fun r i hi ↦ by
    rw [hE_apply, hE_apply, configSplitLastEquiv_symm_lt hN _ _ hi,
      configSplitLastEquiv_symm_lt hN _ _ hi]
  have hprod_split : ∀ s ρ,
      (∏ r : Fin n, gibbsWeightT hN β D h p q 0 g η (E (s, ρ) r)) =
        (∏ r : Fin n, singleSpinWeightZero β D h p q η (s r)) *
          (∏ r : Fin n, minusWeight hN β D h g (ρ r)) := fun s ρ ↦ by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hE_apply]; exact gibbsWeightT_zero_split hN β D h p q g η (s r) (ρ r)
  have hnum :
      (∑ σ : Fin n → Config N S,
          (F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) *
            ∏ k : Fin n, gibbsWeightT hN β D h p q 0 g η (σ k)) =
        (∑ s : Fin n → Spin S, F s * ∏ r : Fin n, singleSpinWeightZero β D h p q η (s r)) *
          (∑ ρ : Fin n → Fin (N - 1) → Spin S,
            G0 ρ * ∏ r : Fin n, minusWeight hN β D h g (ρ r)) := by
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hlast : (fun r ↦ E (s, ρ) r (lastSiteIdx hN)) = s :=
      funext fun r ↦ by rw [hE_apply]; exact configSplitLastEquiv_symm_last hN (s r) (ρ r)
    rw [hlast, hG_eq s ρ, hprod_split s ρ]; ring
  rw [quenchedExpectT_def, hnum, partitionFunT_zero_eq, mul_pow]
  change ((∑ s : Fin n → Spin S, F s * ∏ r : Fin n, singleSpinWeightZero β D h p q η (s r)) *
      (∑ ρ : Fin n → Fin (N - 1) → Spin S, G0 ρ * ∏ r : Fin n, minusWeight hN β D h g (ρ r))) /
        ((singleSpinPartZero S β D h p q η) ^ n * (minusPart (S := S) hN β D h g) ^ n) = _
  rw [div_mul_div_comm]
  rfl

private lemma sum_singleSpinWeightZero_prod {S n : ℕ} (β D h p q η : ℝ) :
    (∑ s : Fin n → Spin S, ∏ r : Fin n, singleSpinWeightZero β D h p q η (s r)) /
      (singleSpinPartZero S β D h p q η) ^ n = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Spin S) ↦ singleSpinWeightZero β D h p q η s),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact div_self (pow_ne_zero n (singleSpinPartZero_ne_zero S β D h p q η))

/-- At $t = 0$, the quenched Gibbs expectation of a product
$F(\epsilon_1,\dots,\epsilon_n) G(\bm{\rho})$ factorizes into the single-site cavity average over
$\eta$ and the $(N - 1)$-site average of $G$. -/
theorem quenchedExpectT_zero_mul_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η : ℝ) (F : (Fin n → Spin S) → ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    quenchedExpectT hN β D h p q 0 g η (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) =
      ((∑ s : Fin n → Spin S, F s * ∏ r : Fin n,
          Real.exp (Spin.toReal (s r) * (β * Real.sqrt q * η + h) +
            (Spin.toReal (s r)) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) /
        (∑ s : Spin S,
          Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
            (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) ^ n) *
        quenchedExpectT hN β D h p q 0 g η G := by
  have h1 := quenchedExpectT_zero_split_aux hN β D h p q g η F G hG
  have h2 := quenchedExpectT_zero_split_aux hN β D h p q g η (fun _ ↦ (1 : ℝ)) G hG
  simp only [one_mul, sum_singleSpinWeightZero_prod] at h2
  rw [h1, ← h2]
  rfl

private lemma quenchedExpectT_zero_indep_eta {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (g : Disorder N) (η₁ η₂ : ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    quenchedExpectT hN β D h p q 0 g η₁ G = quenchedExpectT hN β D h p q 0 g η₂ G := by
  have haux (η : ℝ) :
      quenchedExpectT hN β D h p q 0 g η G =
        (∑ ρ : Fin n → Fin (N - 1) → Spin S,
            G ((Equiv.arrowCongr (Equiv.refl (Fin n)) (configSplitLastEquiv hN).symm)
                ((Equiv.arrowProdEquivProdArrow (Fin n)
                  (fun _ ↦ Spin S) (fun _ ↦ Fin (N - 1) → Spin S)).symm
                  (fun _ ↦ Spin.zero S, ρ))) *
              ∏ r : Fin n, minusWeight hN β D h g (ρ r)) /
          (minusPart (S := S) hN β D h g) ^ n := by
    have h2 := quenchedExpectT_zero_split_aux hN β D h p q g η (fun _ ↦ (1 : ℝ)) G hG
    simp only [one_mul, sum_singleSpinWeightZero_prod] at h2
    exact h2
  rw [haux η₁, haux η₂]

/-- At $t = 0$, the annealed expectation $\nu_0(F(\epsilon_1,\dots,\epsilon_n) G(\bm{\rho}))$
factorizes as the $\eta$-expectation of the single-site cavity average times $\nu_0(G)$. -/
theorem nuT_zero_mul_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (F : (Fin n → Spin S) → ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    nuT hN β D h p q 0 (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) =
      (∫ η : ℝ,
        ((∑ s : Fin n → Spin S, F s * ∏ r : Fin n,
            Real.exp (Spin.toReal (s r) * (β * Real.sqrt q * η + h) +
              (Spin.toReal (s r)) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) /
          (∑ s : Spin S,
            Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
              (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) ^ n)
        ∂(gaussianReal 0 1)) *
      nuT hN β D h p q 0 G := by
  let A : ℝ → ℝ := fun η ↦
    (∑ s : Fin n → Spin S, F s * ∏ r : Fin n,
        Real.exp (Spin.toReal (s r) * (β * Real.sqrt q * η + h) +
          (Spin.toReal (s r)) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) /
      (∑ s : Spin S,
        Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
          (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q)))) ^ n
  let B : Disorder N → ℝ := fun g ↦ quenchedExpectT hN β D h p q 0 g 0 G
  have hprod :
      (fun x : Disorder N × ℝ ↦
        quenchedExpectT hN β D h p q 0 x.1 x.2
          (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ)) =
        fun x : Disorder N × ℝ ↦ B x.1 * A x.2 := by
    ext ⟨g, η⟩
    rw [quenchedExpectT_zero_mul_eq hN β D h p q g η F G hG,
      quenchedExpectT_zero_indep_eta hN β D h p q g η 0 G hG]
    exact mul_comm _ _
  have hnuG : nuT hN β D h p q 0 G = ∫ g, B g ∂(disorderMeasure N) := by
    rw [nuT_def]
    have hfunG :
        (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q 0 x.1 x.2 G) =
          fun x : Disorder N × ℝ ↦ B x.1 * (1 : ℝ) := by
      ext ⟨g, η⟩; rw [mul_one]; exact quenchedExpectT_zero_indep_eta hN β D h p q g η 0 G hG
    rw [hfunG, integral_prod_mul B (fun _ : ℝ ↦ (1 : ℝ))]; simp
  rw [nuT_def, hprod, integral_prod_mul B A, hnuG, mul_comm]

end Papers.arxiv_2312_15774
