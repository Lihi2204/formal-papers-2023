module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.Linarith

/-!
# System Model, Capacity Functionals, and Joint TPC/PGPC Feasible Sets

This module defines the discrete-time Gaussian MIMO system model, channel Gram matrix, fixed-channel
mutual-information rate, classical water-filling recall, matrix diagonal/eigenvalue projections,
and joint total power constraint (TPC) and per-group power constraint (PGPC) feasible sets from
Khojastehnia, Lambadaris, Gohary, and Loyka (`arXiv:2305.01106v1`), Section II, under standard
Lean axioms.

## Main declarations

- **System Model and Fixed-Channel Rate (Section II)**:
  `mimoOutput`, `channelGram`, `posSemidef_channelGram`, `isHermitian_channelGram`,
  `channelGram_eq_diagonal_iff`, `fixedMimoRate`, `fixedMimoChannelRate`,
  `fixedMimoChannelRate_eq_fixedMimoRate`.
- **Classical Single-Constraint Water-Filling (Section II)**:
  `wfAlloc`, `existsUnique_wfAlloc_level`, `isMaxOn_wfAlloc`, `eq_of_isMaxOn_wfAlloc`.
- **Diagonal and Eigenvalue Matrix Helpers**:
  `diagComplex`, `diagVec`, `eigVec`, `posSemidef_diagComplex`, `diagVec_nonneg_of_posSemidef`,
  `eigVec_nonneg_of_posSemidef`.
- **Joint TPC and PGPC Feasible Sets (Section II & Section IV)**:
  `AntennaGroupPartition`, `AntennaGroupPartition.groupOf`,
  `AntennaGroupPartition.sum_biUnion_groups`, `AntennaGroupPartition.feasibleCovSet`,
  `AntennaGroupPartition.tpcCovSet`, `AntennaGroupPartition.pgpcCovSet`,
  `AntennaGroupPartition.feasiblePowerSet`, `AntennaGroupPartition.tpcPowerSet`,
  `AntennaGroupPartition.pgpcPowerSet`.

## Source correspondence

- Section II and Section IV:
  `mimoOutput`, `channelGram`, `fixedMimoRate`, `fixedMimoChannelRate`, `wfAlloc`,
  `AntennaGroupPartition`, `AntennaGroupPartition.feasibleCovSet`,
  `AntennaGroupPartition.feasiblePowerSet`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III errata.
-/

public section

open Matrix Set
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2305_01106

/-! ### Section II: System Model, Channel Gram Matrix, and Fixed-Channel Rate -/

/-- Discrete-time fixed memoryless Gaussian MIMO channel output $\mathbf{y} = \mathbf{H}\mathbf{x}
+ \boldsymbol{\xi}$ with $m$ transmit antennas and $n$ receive antennas. -/
def mimoOutput {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (x : Fin m → ℂ) (ξ : Fin n → ℂ) :
    Fin n → ℂ := H *ᵥ x + ξ

theorem mimoOutput_def {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (x : Fin m → ℂ) (ξ : Fin n → ℂ) :
    mimoOutput H x ξ = H *ᵥ x + ξ := by rfl

@[simp, grind =]
theorem mimoOutput_apply {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (x : Fin m → ℂ)
    (ξ : Fin n → ℂ) (k : Fin n) : mimoOutput H x ξ k = (H *ᵥ x) k + ξ k := by rfl

@[simp]
theorem mimoOutput_zero_noise {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (x : Fin m → ℂ) :
    mimoOutput H x 0 = H *ᵥ x := by simp [mimoOutput_def]

theorem mimoOutput_add_signal {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (x₁ x₂ : Fin m → ℂ)
    (ξ₁ ξ₂ : Fin n → ℂ) :
    mimoOutput H (x₁ + x₂) (ξ₁ + ξ₂) = mimoOutput H x₁ ξ₁ + mimoOutput H x₂ ξ₂ := by
  simp only [mimoOutput_def, mulVec_add]; abel

/-- The channel Gram matrix
$\mathbf{W} = \mathbf{H}^+ \mathbf{H} \in M_{m \times m}(\mathbb{C})$. -/
def channelGram {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ := Hᴴ * H

theorem channelGram_def {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) : channelGram H = Hᴴ * H := by rfl

@[simp, grind =]
theorem channelGram_apply {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (i j : Fin m) :
    channelGram H i j = ∑ k : Fin n, star (H k i) * H k j := by
  simp [channelGram_def, Matrix.mul_apply]

/-- The channel Gram matrix $\mathbf{W} = \mathbf{H}^+ \mathbf{H}$ is positive semidefinite. -/
theorem posSemidef_channelGram {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) :
    (channelGram H).PosSemidef := posSemidef_conjTranspose_mul_self H

/-- The channel Gram matrix $\mathbf{W} = \mathbf{H}^+ \mathbf{H}$ is Hermitian. -/
theorem isHermitian_channelGram {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) :
    (channelGram H).IsHermitian := (posSemidef_channelGram H).isHermitian

/-- Column-orthogonality characterization: $\mathbf{H}^+ \mathbf{H} = \mathbf{D}(g_i)$ iff the
columns of $\mathbf{H}$ have squared Euclidean norms $g_i$ and are pairwise orthogonal. -/
theorem channelGram_eq_diagonal_iff {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) (g : Fin m → ℝ) :
    channelGram H = diagonal (fun i ↦ (g i : ℂ)) ↔
      (∀ i : Fin m, ∑ k : Fin n, star (H k i) * H k i = (g i : ℂ)) ∧
        ∀ i j : Fin m, i ≠ j → ∑ k : Fin n, star (H k i) * H k j = 0 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa [channelGram_apply] using congrFun (congrFun h i) i
    · simpa [channelGram_apply, diagonal_apply_ne _ hij] using congrFun (congrFun h i) j
  · rintro ⟨hdiag, hoff⟩
    ext i j
    rw [channelGram_apply]
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, hdiag i]
    · rw [diagonal_apply_ne _ hij, hoff i j hij]

/-- Instantaneous mutual-information rate $\ln|\mathbf{I} + \mathbf{W}\mathbf{R}|$ [nat/s/Hz]. -/
noncomputable def fixedMimoRate {m : ℕ} (W R : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  Real.log (1 + W * R).det.re

theorem fixedMimoRate_def {m : ℕ} (W R : Matrix (Fin m) (Fin m) ℂ) :
    fixedMimoRate W R = Real.log (1 + W * R).det.re := by rfl

/-- Instantaneous mutual-information rate $\ln|\mathbf{I} + \mathbf{H}\mathbf{R}\mathbf{H}^+|$. -/
noncomputable def fixedMimoChannelRate {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) : ℝ := Real.log (1 + H * R * Hᴴ).det.re

theorem fixedMimoChannelRate_def {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    fixedMimoChannelRate H R = Real.log (1 + H * R * Hᴴ).det.re := by rfl

/-- Sylvester determinant identity: $\ln|\mathbf{I}_n + \mathbf{H}\mathbf{R}\mathbf{H}^+| =
\ln|\mathbf{I}_m + \mathbf{W}\mathbf{R}|$ where $\mathbf{W} = \mathbf{H}^+ \mathbf{H}$. -/
theorem fixedMimoChannelRate_eq_fixedMimoRate {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    fixedMimoChannelRate H R = fixedMimoRate (channelGram H) R := by
  rw [fixedMimoChannelRate_def, fixedMimoRate_def, channelGram_def,
    det_one_add_mul_comm (H * R) Hᴴ, Matrix.mul_assoc]

@[simp]
theorem fixedMimoRate_zero_right {m : ℕ} (W : Matrix (Fin m) (Fin m) ℂ) :
    fixedMimoRate W 0 = 0 := by simp [fixedMimoRate_def]

@[simp]
theorem fixedMimoRate_zero_left {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :
    fixedMimoRate 0 R = 0 := by simp [fixedMimoRate_def]

/-! ### Classical Single-Constraint Water-Filling Recall (`\eqref{eq.WF}`) -/

/-- Classical single-constraint water-filling allocation
$p_{i,\mathrm{WF}}^* = (\mu_{\mathrm{WF}}^{-1} - \lambda_i^{-1})_+$. -/
noncomputable def wfAlloc {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) (i : Fin m) : ℝ :=
  max 0 (μWF⁻¹ - (lam i)⁻¹)

theorem wfAlloc_def {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) :
    wfAlloc μWF lam = fun i ↦ max 0 (μWF⁻¹ - (lam i)⁻¹) := by rfl

@[simp, grind =]
theorem wfAlloc_apply {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) (i : Fin m) :
    wfAlloc μWF lam i = max 0 (μWF⁻¹ - (lam i)⁻¹) := by rfl

theorem wfAlloc_nonneg {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) (i : Fin m) :
    0 ≤ wfAlloc μWF lam i := le_max_left _ _

/-- `wfAlloc` coincides with `Optimization.waterfillingAlloc` with unit weights $w_i = 1$. -/
theorem wfAlloc_eq_waterfillingAlloc {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) :
    wfAlloc μWF lam = Optimization.waterfillingAlloc (fun _ : Fin m ↦ (1 : ℝ)) lam μWF := by
  ext i; simp [wfAlloc_apply, Optimization.waterfillingAlloc_apply, one_div]

theorem sum_wfAlloc_eq_waterLevelTotal {m : ℕ} (μWF : ℝ) (lam : Fin m → ℝ) :
    (∑ i : Fin m, wfAlloc μWF lam i) =
      Optimization.waterLevelTotal (fun _ : Fin m ↦ (1 : ℝ)) lam Finset.univ μWF := by
  simp [wfAlloc_apply, Optimization.waterLevelTotal_def, one_div]

/-- Existence and uniqueness of the classical water level $\mu_{\mathrm{WF}} > 0$ meeting total
power budget $P_T > 0$ for strictly positive channel eigenvalues $\lambda_i > 0$. -/
theorem existsUnique_wfAlloc_level {m : ℕ} [Nonempty (Fin m)] {lam : Fin m → ℝ} {P_T : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hP : 0 < P_T) :
    ∃! μWF : ℝ, 0 < μWF ∧ ∑ i : Fin m, wfAlloc μWF lam i = P_T := by
  simp_rw [sum_wfAlloc_eq_waterLevelTotal]
  exact Optimization.existsUnique_waterLevel Finset.univ_nonempty
    (fun _ _ ↦ one_pos) (fun i _ ↦ hlam i) hP

/-- Global optimality of `wfAlloc` on the total-power-constrained simplex. -/
theorem isMaxOn_wfAlloc {m : ℕ} {lam : Fin m → ℝ} {P_T μWF : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hμ : 0 < μWF)
    (htot : ∑ i : Fin m, wfAlloc μWF lam i = P_T) :
    IsMaxOn (fun p : Fin m → ℝ ↦ ∑ i : Fin m, Real.log (1 + lam i * p i))
      {p : Fin m → ℝ | (∀ i : Fin m, 0 ≤ p i) ∧ ∑ i : Fin m, p i ≤ P_T}
      (wfAlloc μWF lam) := by
  have htot' :
      Optimization.waterLevelTotal (fun _ : Fin m ↦ (1 : ℝ)) lam Finset.univ μWF = P_T := by
    rwa [← sum_wfAlloc_eq_waterLevelTotal]
  have hmax := Optimization.isMaxOn_waterfillingAlloc_log (s := (Finset.univ : Finset (Fin m)))
    (fun _ _ ↦ one_pos) (fun i _ ↦ hlam i) hμ htot'
  intro p hp
  simpa [← wfAlloc_eq_waterfillingAlloc, one_mul] using hmax ⟨fun i _ ↦ hp.1 i, hp.2⟩

/-- Uniqueness of the classical water-filling maximizer `wfAlloc` on the TPC simplex. -/
theorem eq_of_isMaxOn_wfAlloc {m : ℕ} {lam : Fin m → ℝ} {P_T μWF : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hμ : 0 < μWF)
    (htot : ∑ i : Fin m, wfAlloc μWF lam i = P_T) {p : Fin m → ℝ}
    (hp : p ∈ {q : Fin m → ℝ | (∀ i : Fin m, 0 ≤ q i) ∧ ∑ i : Fin m, q i ≤ P_T})
    (hmax : IsMaxOn (fun q : Fin m → ℝ ↦ ∑ i : Fin m, Real.log (1 + lam i * q i))
      {q : Fin m → ℝ | (∀ i : Fin m, 0 ≤ q i) ∧ ∑ i : Fin m, q i ≤ P_T} p) :
    p = wfAlloc μWF lam := by
  have htot' :
      Optimization.waterLevelTotal (fun _ : Fin m ↦ (1 : ℝ)) lam Finset.univ μWF = P_T := by
    rwa [← sum_wfAlloc_eq_waterLevelTotal]
  have hp' : p ∈ {q : Fin m → ℝ |
      (∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ q k) ∧
        ∑ k ∈ (Finset.univ : Finset (Fin m)), q k ≤ P_T} := ⟨fun i _ ↦ hp.1 i, hp.2⟩
  have hmax' : IsMaxOn
      (fun q : Fin m → ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin m)), 1 * Real.log (1 + lam k * q k))
      {q : Fin m → ℝ |
        (∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ q k) ∧
          ∑ k ∈ (Finset.univ : Finset (Fin m)), q k ≤ P_T} p := by
    intro q hq
    simpa [one_mul] using hmax ⟨fun i ↦ hq.1 i (Finset.mem_univ i), hq.2⟩
  have heq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc
    (fun _ _ ↦ one_pos) (fun i _ ↦ hlam i) hμ htot' hp' hmax'
  ext i
  rw [wfAlloc_eq_waterfillingAlloc]
  exact heq (Finset.mem_univ i)

/-! ### Diagonal and Eigenvalue Projections -/

/-- Complex diagonal matrix `D(p_i)` associated with a real power vector `p : Fin m → ℝ`. -/
def diagComplex {m : ℕ} (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i ↦ (p i : ℂ)

theorem diagComplex_def {m : ℕ} (p : Fin m → ℝ) :
    diagComplex p = Matrix.diagonal fun i ↦ (p i : ℂ) := by rfl

@[simp, grind =]
theorem diagComplex_apply_self {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    diagComplex p i i = (p i : ℂ) := by
  simp [diagComplex]

@[simp]
theorem diagComplex_apply_ne {m : ℕ} (p : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    diagComplex p i j = 0 := by
  simp [diagComplex, hij]

/-- The real diagonal vector `d_i = Re(R_{ii})` of a complex square matrix `R`. -/
def diagVec {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) : Fin m → ℝ :=
  fun i ↦ (R i i).re

theorem diagVec_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :
    diagVec R = fun i ↦ (R i i).re := by rfl

@[simp, grind =]
theorem diagVec_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    diagVec R i = (R i i).re := by rfl

@[simp]
theorem diagVec_diagComplex {m : ℕ} (p : Fin m → ℝ) : diagVec (diagComplex p) = p := by
  ext i; simp [diagVec, diagComplex]

/-- The real eigenvalue vector `λ_i` of a complex Hermitian matrix `R`. -/
noncomputable def eigVec {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.IsHermitian) :
    Fin m → ℝ := hR.eigenvalues

theorem eigVec_def {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.IsHermitian) :
    eigVec hR = hR.eigenvalues := by rfl

@[simp, grind =]
theorem eigVec_apply {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.IsHermitian) (i : Fin m) :
    eigVec hR i = hR.eigenvalues i := by rfl

theorem diagVec_nonneg_of_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef)
    (i : Fin m) : 0 ≤ diagVec R i :=
  (RCLike.nonneg_iff.mp hR.diag_nonneg).1

theorem eigVec_nonneg_of_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef)
    (i : Fin m) : 0 ≤ hR.isHermitian.eigenvalues i :=
  hR.eigenvalues_nonneg i

theorem posSemidef_diagComplex {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (diagComplex p).PosSemidef := by
  rw [diagComplex, posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (hp i)

theorem diagComplex_add {m : ℕ} (p q : Fin m → ℝ) :
    diagComplex (p + q) = diagComplex p + diagComplex q := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagComplex]
  · simp [diagComplex, hij]

theorem diagComplex_sub {m : ℕ} (p q : Fin m → ℝ) :
    diagComplex (p - q) = diagComplex p - diagComplex q := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagComplex]
  · simp [diagComplex, hij]

theorem diagComplex_smul {m : ℕ} (c : ℝ) (p : Fin m → ℝ) :
    diagComplex (c • p) = c • diagComplex p := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagComplex, Complex.real_smul]
  · simp [diagComplex, hij]

/-! ### Joint Total Power and Per-Group Power Feasible Sets -/

/-- Partition of `m` transmit antennas `Fin m` into `s` nonempty pairwise-disjoint groups
$I(1), \dots, I(s)$ equipped with strictly positive per-group power budgets $P_j > 0$ and a
strictly positive total power budget $P_T > 0$. -/
structure AntennaGroupPartition (m s : ℕ) where
  /-- The antenna index subset $I(j) \subseteq \mathrm{Fin}\,m$ for group $j$. -/
  groups : Fin s → Finset (Fin m)
  /-- Per-group maximum transmit power budget $P_j$ for group $j \in \mathrm{Fin}\,s$. -/
  groupPower : Fin s → ℝ
  /-- Maximum total transmit power budget $P_T$. -/
  totalPower : ℝ
  /-- Every antenna group $I(j)$ is nonempty. -/
  groups_nonempty : ∀ j : Fin s, (groups j).Nonempty
  /-- Distinct antenna groups $I(j_1)$ and $I(j_2)$ are disjoint. -/
  pairwise_disjoint : Pairwise fun j₁ j₂ ↦ Disjoint (groups j₁) (groups j₂)
  /-- The union of all antenna groups $I(1) \cup \dots \cup I(s)$ covers $\mathrm{Fin}\,m$. -/
  biUnion_groups : Finset.univ.biUnion groups = Finset.univ
  /-- Every per-group power budget is strictly positive ($P_j > 0$). -/
  groupPower_pos : ∀ j : Fin s, 0 < groupPower j
  /-- The total power budget is strictly positive ($P_T > 0$). -/
  totalPower_pos : 0 < totalPower

namespace AntennaGroupPartition

variable {m s : ℕ} (cfg : AntennaGroupPartition m s)

/-- Every transmit antenna $i \in \mathrm{Fin}\,m$ belongs to at least one group $I(j)$. -/
theorem exists_mem_groups (i : Fin m) : ∃ j : Fin s, i ∈ cfg.groups j := by
  have hi : i ∈ Finset.univ.biUnion cfg.groups :=
    cfg.biUnion_groups.symm ▸ Finset.mem_univ i
  simpa using Finset.mem_biUnion.mp hi

/-- If antenna $i$ belongs to both $I(j_1)$ and $I(j_2)$, then $j_1 = j_2$. -/
theorem eq_of_mem_groups {i : Fin m} {j₁ j₂ : Fin s}
    (h₁ : i ∈ cfg.groups j₁) (h₂ : i ∈ cfg.groups j₂) : j₁ = j₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (cfg.pairwise_disjoint hne) h₁ h₂

/-- The unique group index $j \in \mathrm{Fin}\,s$ such that transmit antenna $i$ belongs to
$I(j)$. -/
noncomputable def groupOf (i : Fin m) : Fin s := (cfg.exists_mem_groups i).choose

@[simp]
theorem mem_groups_groupOf (i : Fin m) : i ∈ cfg.groups (cfg.groupOf i) :=
  (cfg.exists_mem_groups i).choose_spec

@[simp]
theorem groupOf_eq_iff {i : Fin m} {j : Fin s} : cfg.groupOf i = j ↔ i ∈ cfg.groups j :=
  ⟨fun h ↦ h ▸ cfg.mem_groups_groupOf i,
   fun h ↦ cfg.eq_of_mem_groups (cfg.mem_groups_groupOf i) h⟩

/-- Fiberwise summation across the disjoint group partition $I(1), \dots, I(s)$. -/
theorem sum_biUnion_groups {α : Type*} [AddCommMonoid α] (f : Fin m → α) :
    (∑ j : Fin s, ∑ i ∈ cfg.groups j, f i) = ∑ i : Fin m, f i := by
  rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ cfg.pairwise_disjoint hne), cfg.biUnion_groups]

/-- The group cardinalities $|I(j)|$ sum to the total number of transmit antennas $m$. -/
theorem sum_card_groups : (∑ j : Fin s, (cfg.groups j).card) = m := by
  simpa using cfg.sum_biUnion_groups (fun _ : Fin m ↦ (1 : ℕ))

/-- Summing a product of a group-indexed weight $c(\mathrm{groupOf}(i))$ and an antenna quantity
$p_i$ factors through the group sums $\sum_{j=1}^s c_j \sum_{i \in I(j)} p_i$. -/
theorem sum_groupOf_mul (c : Fin s → ℝ) (p : Fin m → ℝ) :
    (∑ i : Fin m, c (cfg.groupOf i) * p i) = ∑ j : Fin s, c j * ∑ i ∈ cfg.groups j, p i := by
  rw [← cfg.sum_biUnion_groups (fun i ↦ c (cfg.groupOf i) * p i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [cfg.groupOf_eq_iff.mpr hi]

/-- Joint TPC and PGPC feasible transmit covariance matrix set $S_R$. -/
def feasibleCovSet : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {R | R.PosSemidef ∧ R.trace.re ≤ cfg.totalPower ∧
    ∀ j : Fin s, (∑ i ∈ cfg.groups j, (R i i).re) ≤ cfg.groupPower j}

/-- Total-power-constraint-only (TPC) transmit covariance matrix feasible set. -/
def tpcCovSet : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {R | R.PosSemidef ∧ R.trace.re ≤ cfg.totalPower}

/-- Per-group-power-constraint-only (PGPC) transmit covariance matrix feasible set. -/
def pgpcCovSet : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {R | R.PosSemidef ∧ ∀ j : Fin s, (∑ i ∈ cfg.groups j, (R i i).re) ≤ cfg.groupPower j}

@[simp, grind =]
theorem mem_feasibleCovSet_iff {R : Matrix (Fin m) (Fin m) ℂ} :
    R ∈ cfg.feasibleCovSet ↔
      R.PosSemidef ∧ R.trace.re ≤ cfg.totalPower ∧
        ∀ j : Fin s, (∑ i ∈ cfg.groups j, (R i i).re) ≤ cfg.groupPower j := by exact Iff.rfl

@[simp, grind =]
theorem mem_tpcCovSet_iff {R : Matrix (Fin m) (Fin m) ℂ} :
    R ∈ cfg.tpcCovSet ↔ R.PosSemidef ∧ R.trace.re ≤ cfg.totalPower := by exact Iff.rfl

@[simp, grind =]
theorem mem_pgpcCovSet_iff {R : Matrix (Fin m) (Fin m) ℂ} :
    R ∈ cfg.pgpcCovSet ↔
      R.PosSemidef ∧ ∀ j : Fin s, (∑ i ∈ cfg.groups j, (R i i).re) ≤ cfg.groupPower j := by
  exact Iff.rfl

theorem feasibleCovSet_eq_inter : cfg.feasibleCovSet = cfg.tpcCovSet ∩ cfg.pgpcCovSet := by
  ext R; simp only [mem_inter_iff, mem_feasibleCovSet_iff, mem_tpcCovSet_iff,
    mem_pgpcCovSet_iff]; tauto

theorem feasibleCovSet_subset_tpcCovSet : cfg.feasibleCovSet ⊆ cfg.tpcCovSet := by
  rw [cfg.feasibleCovSet_eq_inter]; exact inter_subset_left

theorem feasibleCovSet_subset_pgpcCovSet : cfg.feasibleCovSet ⊆ cfg.pgpcCovSet := by
  rw [cfg.feasibleCovSet_eq_inter]; exact inter_subset_right

/-- Joint TPC and PGPC feasible diagonal power allocation set $S_P$. -/
def feasiblePowerSet : Set (Fin m → ℝ) :=
  {p | (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i) ≤ cfg.totalPower ∧
    ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) ≤ cfg.groupPower j}

/-- Total-power-constraint-only (TPC) power allocation feasible set. -/
def tpcPowerSet : Set (Fin m → ℝ) :=
  {p | (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i) ≤ cfg.totalPower}

/-- Per-group-power-constraint-only (PGPC) power allocation feasible set. -/
def pgpcPowerSet : Set (Fin m → ℝ) :=
  {p | (∀ i : Fin m, 0 ≤ p i) ∧ ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) ≤ cfg.groupPower j}

@[simp, grind =]
theorem mem_feasiblePowerSet_iff {p : Fin m → ℝ} :
    p ∈ cfg.feasiblePowerSet ↔
      (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i) ≤ cfg.totalPower ∧
        ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) ≤ cfg.groupPower j := by exact Iff.rfl

@[simp, grind =]
theorem mem_tpcPowerSet_iff {p : Fin m → ℝ} :
    p ∈ cfg.tpcPowerSet ↔ (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i) ≤ cfg.totalPower := by
  exact Iff.rfl

@[simp, grind =]
theorem mem_pgpcPowerSet_iff {p : Fin m → ℝ} :
    p ∈ cfg.pgpcPowerSet ↔
      (∀ i : Fin m, 0 ≤ p i) ∧ ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) ≤ cfg.groupPower j := by
  exact Iff.rfl

theorem feasiblePowerSet_eq_inter : cfg.feasiblePowerSet = cfg.tpcPowerSet ∩ cfg.pgpcPowerSet := by
  ext p
  simp only [mem_inter_iff, mem_feasiblePowerSet_iff, mem_tpcPowerSet_iff, mem_pgpcPowerSet_iff]
  tauto

theorem feasiblePowerSet_subset_tpcPowerSet : cfg.feasiblePowerSet ⊆ cfg.tpcPowerSet := by
  rw [cfg.feasiblePowerSet_eq_inter]; exact inter_subset_left

theorem feasiblePowerSet_subset_pgpcPowerSet : cfg.feasiblePowerSet ⊆ cfg.pgpcPowerSet := by
  rw [cfg.feasiblePowerSet_eq_inter]; exact inter_subset_right

/-- The zero power vector belongs to $S_P$. -/
theorem zero_mem_feasiblePowerSet : (0 : Fin m → ℝ) ∈ cfg.feasiblePowerSet :=
  ⟨fun _ ↦ le_rfl, by simp [cfg.totalPower_pos.le], fun j ↦ by simp [(cfg.groupPower_pos j).le]⟩

/-- The zero covariance matrix belongs to $S_R$. -/
theorem zero_mem_feasibleCovSet : (0 : Matrix (Fin m) (Fin m) ℂ) ∈ cfg.feasibleCovSet :=
  ⟨PosSemidef.zero, by simp [cfg.totalPower_pos.le], fun j ↦ by simp [(cfg.groupPower_pos j).le]⟩

/-- If $\mathbf{R} \in S_R$, then its real diagonal vector $p_i = \mathrm{Re}((\mathbf{R})_{ii})$
belongs to $S_P$. -/
theorem diag_mem_feasiblePowerSet_of_mem_feasibleCovSet {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R ∈ cfg.feasibleCovSet) : (fun i ↦ (R i i).re) ∈ cfg.feasiblePowerSet := by
  refine ⟨fun i ↦ (Complex.nonneg_iff.mp (hR.1.diag_nonneg (i := i))).1, ?_, hR.2.2⟩
  simpa [Matrix.trace, Matrix.diag] using hR.2.1

/-- A real diagonal matrix $\mathbf{D}(p_i)$ belongs to $S_R$ if and only if $p \in S_P$. -/
theorem diagonal_mem_feasibleCovSet_iff {p : Fin m → ℝ} :
    diagonal (fun i ↦ (p i : ℂ)) ∈ cfg.feasibleCovSet ↔ p ∈ cfg.feasiblePowerSet := by
  have hpsd : (diagonal (fun i ↦ (p i : ℂ))).PosSemidef ↔ ∀ i : Fin m, 0 ≤ p i := by
    rw [posSemidef_diagonal_iff]; exact forall_congr' fun i ↦ by simp [Complex.nonneg_iff]
  have htr : (diagonal (fun i ↦ (p i : ℂ))).trace.re = ∑ i : Fin m, p i := by
    simp [Matrix.trace, Matrix.diag]
  have hgrp : ∀ j : Fin s,
      (∑ i ∈ cfg.groups j, (diagonal (fun k ↦ (p k : ℂ)) i i).re) = ∑ i ∈ cfg.groups j, p i :=
    fun _ ↦ by simp
  simp only [mem_feasibleCovSet_iff, mem_feasiblePowerSet_iff, hpsd, htr, hgrp]

/-- A real diagonal matrix $\mathbf{D}(p_i)$ belongs to `tpcCovSet` iff
$p \in \mathrm{tpcPowerSet}$. -/
theorem diagonal_mem_tpcCovSet_iff {p : Fin m → ℝ} :
    diagonal (fun i ↦ (p i : ℂ)) ∈ cfg.tpcCovSet ↔ p ∈ cfg.tpcPowerSet := by
  have hpsd : (diagonal (fun i ↦ (p i : ℂ))).PosSemidef ↔ ∀ i : Fin m, 0 ≤ p i := by
    rw [posSemidef_diagonal_iff]; exact forall_congr' fun i ↦ by simp [Complex.nonneg_iff]
  have htr : (diagonal (fun i ↦ (p i : ℂ))).trace.re = ∑ i : Fin m, p i := by
    simp [Matrix.trace, Matrix.diag]
  simp only [mem_tpcCovSet_iff, mem_tpcPowerSet_iff, hpsd, htr]

/-- A real diagonal matrix $\mathbf{D}(p_i)$ belongs to `pgpcCovSet` iff
$p \in \mathrm{pgpcPowerSet}$. -/
theorem diagonal_mem_pgpcCovSet_iff {p : Fin m → ℝ} :
    diagonal (fun i ↦ (p i : ℂ)) ∈ cfg.pgpcCovSet ↔ p ∈ cfg.pgpcPowerSet := by
  have hpsd : (diagonal (fun i ↦ (p i : ℂ))).PosSemidef ↔ ∀ i : Fin m, 0 ≤ p i := by
    rw [posSemidef_diagonal_iff]; exact forall_congr' fun i ↦ by simp [Complex.nonneg_iff]
  have hgrp : ∀ j : Fin s,
      (∑ i ∈ cfg.groups j, (diagonal (fun k ↦ (p k : ℂ)) i i).re) = ∑ i ∈ cfg.groups j, p i :=
    fun _ ↦ by simp
  simp only [mem_pgpcCovSet_iff, mem_pgpcPowerSet_iff, hpsd, hgrp]

end AntennaGroupPartition

end Papers.arxiv_2305_01106
