module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v2), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2304_09576.TargetAndActivation

/-!
# Shallow Network, Loss, $D$-Good Initializations, and Maximal ODE Trajectories

Core network, loss, initialization, and maximal-trajectory definitions for Pierre Marion and
Raphaël Berthier, *"Leveraging the two-timescale regime to demonstrate convergence of neural
networks"* (`arXiv:2304.09576v2`):

1. **Separated neuron domain, shallow network, loss, Hessian, and fast-layer minimizer**
   (`WeightVec`, `PosVec`, `extPos`, `neuronGap`, `unitCubePos`, `validPosSet`, `evalNet`,
   `loss`, `hessianMat`, `corrVec`, `aStar`): canonical Euclidean $\ell^2$ parameter spaces,
   extended positions $(u_0, \dots, u_{m+1})$, minimum separation $\Delta(u)$, open domain
   $\mathcal{U}_\eta$, shallow architecture $f_\eta(x; a, u)$, $L^2([0, 1])$ quadratic loss
   Gram/Hessian matrix $H_\eta(u)$, correlation vector $b_\eta(u)$, and fast-layer minimizer
   $a_\eta^*(u) = H_\eta(u)^{-1} b_\eta(u)$.
2. **Flanking neurons, $D$-good initializations, and maximal ODE trajectories**
   (`leftFlankPos`, `rightFlankPos`, `pieceNeuronCount`, `IsGoodInit`, `slowGradMap`,
   `slowVectorField`, `gfVectorField`, `maximalForwardSol`, `slowMaxInterval`, `slowMaxSol`,
   `gfMaxInterval`, `gfMaxSol`): $D$-goodness and canonical maximal forward
   solutions via `ODE.forwardExistenceSet`.

## Main declarations

* `Papers.arxiv_2304_09576.WeightVec`, `Papers.arxiv_2304_09576.PosVec`
* `Papers.arxiv_2304_09576.extPos`, `Papers.arxiv_2304_09576.neuronGap`,
  `Papers.arxiv_2304_09576.validPosSet`
* `Papers.arxiv_2304_09576.evalNet`, `Papers.arxiv_2304_09576.loss`,
  `Papers.arxiv_2304_09576.hessianMat`, `Papers.arxiv_2304_09576.corrVec`,
  `Papers.arxiv_2304_09576.aStar`
* `Papers.arxiv_2304_09576.IsGoodInit`
* `Papers.arxiv_2304_09576.slowMaxSol`, `Papers.arxiv_2304_09576.gfMaxSol`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v2`): Section 2
  (`\label{eq:gf-recovery}`, `main.tex:201-216`), Section 5.1 (`\label{eq:two-timescale-limit}`,
  `\Delta(u)`, `\mathcal{U}`, `main.tex:366-401`), and Appendix A (`f_\eta`,
  `L_\eta`, `H_\eta`, `b_\eta`, `\mathcal{U}_\eta`, `main.tex:617-640`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix Topology

/-- Outer-layer weight space $\mathbb{R}^{m+1}$ equipped with the Euclidean $\ell^2$ norm. -/
abbrev WeightVec (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- Inner-layer neuron position space $\mathbb{R}^m$ equipped with the Euclidean $\ell^2$ norm. -/
abbrev PosVec (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-! ## 1. Extended Positions, Separation $\Delta(u)$, Network, Loss, $H_\eta(u)$, $b_\eta(u)$ -/

/-- Extended neuron positions $(u_0, u_1, \dots, u_m, u_{m+1})$ with $u_0 = -\eta / 2$ and
$u_{m+1} = 1 + \eta / 2$ (`main.tex:376,621`). -/
noncomputable def extPos {m : ℕ} (η : ℝ) (u : PosVec m) (j : Fin (m + 2)) : ℝ :=
  if j.1 = 0 then -η / 2
  else if h : j.1 - 1 < m then u ⟨j.1 - 1, h⟩
  else 1 + η / 2

theorem extPos_apply {m : ℕ} (η : ℝ) (u : PosVec m) (j : Fin (m + 2)) :
    extPos η u j =
      (if j.1 = 0 then -η / 2
       else if h : j.1 - 1 < m then u ⟨j.1 - 1, h⟩
       else 1 + η / 2) := by rfl

@[simp]
theorem extPos_zero {m : ℕ} (η : ℝ) (u : PosVec m) :
    extPos η u 0 = -η / 2 := by simp [extPos]

@[simp]
theorem extPos_last {m : ℕ} (η : ℝ) (u : PosVec m) :
    extPos η u (Fin.last (m + 1)) = 1 + η / 2 := by
  simp [extPos, Fin.last]

@[simp]
theorem extPos_castSucc_succ {m : ℕ} (η : ℝ) (u : PosVec m) (j : Fin m) :
    extPos η u j.castSucc.succ = u j := by
  simp [extPos, j.isLt]

theorem extPos_succ_castSucc {m : ℕ} (η : ℝ) (u : PosVec m) (j : Fin m) :
    extPos η u j.succ.castSucc = u j := by
  simp

private lemma offDiag_fin_succ_succ_nonempty (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 2))).offDiag).Nonempty := by
  refine ⟨(0, Fin.last (m + 1)), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
  intro h
  have := congrArg Fin.val h
  simp [Fin.last] at this

/-- Minimum pairwise distance $\Delta(u) = \min_{0 \le j \ne k \le m+1} |u_j - u_k|$ including the
virtual boundary positions $u_0 = -\eta/2$ and $u_{m+1} = 1 + \eta/2$ (`main.tex:374`). -/
noncomputable def neuronGap {m : ℕ} (η : ℝ) (u : PosVec m) : ℝ :=
  (((Finset.univ : Finset (Fin (m + 2))).offDiag).image fun p ↦
    |extPos η u p.1 - extPos η u p.2|).min'
    ((offDiag_fin_succ_succ_nonempty m).image _)

theorem neuronGap_le_abs_sub {m : ℕ} (η : ℝ) (u : PosVec m) {j k : Fin (m + 2)} (hjk : j ≠ k) :
    neuronGap η u ≤ |extPos η u j - extPos η u k| := by
  unfold neuronGap
  refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩)
  exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩

@[simp]
theorem le_neuronGap_iff {m : ℕ} {η c : ℝ} {u : PosVec m} :
    c ≤ neuronGap η u ↔ ∀ j k : Fin (m + 2), j ≠ k → c ≤ |extPos η u j - extPos η u k| := by
  unfold neuronGap
  rw [Finset.le_min'_iff]
  constructor
  · intro h j k hjk
    exact h _ (Finset.mem_image.mpr ⟨(j, k),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩, rfl⟩)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨⟨j, k⟩, hmem, rfl⟩
    exact h j k (Finset.mem_offDiag.mp hmem).2.2

@[simp]
theorem lt_neuronGap_iff {m : ℕ} {η c : ℝ} {u : PosVec m} :
    c < neuronGap η u ↔ ∀ j k : Fin (m + 2), j ≠ k → c < |extPos η u j - extPos η u k| := by
  unfold neuronGap
  rw [Finset.lt_min'_iff]
  constructor
  · intro h j k hjk
    exact h _ (Finset.mem_image.mpr ⟨(j, k),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩, rfl⟩)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨⟨j, k⟩, hmem, rfl⟩
    exact h j k (Finset.mem_offDiag.mp hmem).2.2

theorem neuronGap_nonneg {m : ℕ} (η : ℝ) (u : PosVec m) : 0 ≤ neuronGap η u :=
  le_neuronGap_iff.mpr fun _ _ _ ↦ abs_nonneg _

theorem abs_extPos_sub_le {m : ℕ} (η : ℝ) (u v : PosVec m) (j : Fin (m + 2)) :
    |extPos η u j - extPos η v j| ≤ ‖u - v‖ := by
  unfold extPos
  split_ifs with h0 hm
  · simp
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) ⟨j.1 - 1, hm⟩
  · simp

theorem abs_neuronGap_sub_le_of_coord_le {m : ℕ} (η : ℝ) {u v : PosVec m} {δ : ℝ}
    (hδ : 0 ≤ δ) (huv : ∀ j : Fin m, |u j - v j| ≤ δ) :
    |neuronGap η u - neuronGap η v| ≤ 2 * δ := by
  have hext : ∀ j : Fin (m + 2), |extPos η u j - extPos η v j| ≤ δ := by
    intro j
    unfold extPos
    split_ifs with h0 hm
    · simpa using hδ
    · exact huv ⟨j.1 - 1, hm⟩
    · simpa using hδ
  have hbound : ∀ u' v' : PosVec m,
      (∀ j : Fin (m + 2), |extPos η u' j - extPos η v' j| ≤ δ) →
      neuronGap η v' - 2 * δ ≤ neuronGap η u' := by
    intro u' v' he
    refine le_neuronGap_iff.mpr fun j k hjk ↦ ?_
    have hgap := neuronGap_le_abs_sub η v' hjk
    have hj := he j
    have hk := he k
    have htri : |extPos η v' j - extPos η v' k| ≤
        |extPos η u' j - extPos η u' k| + |extPos η v' j - extPos η u' j| +
          |extPos η u' k - extPos η v' k| := by
      have h_eq : extPos η v' j - extPos η v' k =
          (extPos η u' j - extPos η u' k) + (extPos η v' j - extPos η u' j) +
            (extPos η u' k - extPos η v' k) := by ring
      rw [h_eq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_sub_comm (extPos η v' j) (extPos η u' j)] at htri
    linarith
  have h1 := hbound u v hext
  have h2 := hbound v u fun j ↦ by rw [abs_sub_comm]; exact hext j
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem continuous_extPos {m : ℕ} (η : ℝ) (j : Fin (m + 2)) :
    Continuous fun u : PosVec m ↦ extPos η u j := by
  unfold extPos
  split_ifs with h0 hm
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨j.1 - 1, hm⟩
  · exact continuous_const

theorem lipschitzWith_neuronGap {m : ℕ} (η : ℝ) :
    LipschitzWith 2 (neuronGap (m := m) η) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  simpa using abs_neuronGap_sub_le_of_coord_le η (norm_nonneg (u - v)) fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) j

theorem continuous_neuronGap {m : ℕ} (η : ℝ) : Continuous (neuronGap (m := m) η) :=
  (lipschitzWith_neuronGap η).continuous

/-- Unit cube $[0, 1]^m \subseteq \mathbb{R}^m$ of neuron position vectors. -/
def unitCubePos (m : ℕ) : Set (PosVec m) :=
  {u | ∀ j : Fin m, u j ∈ Icc (0 : ℝ) 1}

@[simp]
theorem mem_unitCubePos_iff {m : ℕ} {u : PosVec m} :
    u ∈ unitCubePos m ↔ ∀ j : Fin m, u j ∈ Icc (0 : ℝ) 1 := by rfl

/-- Separated neuron domain $\mathcal{U}_\eta = \{u \in [0, 1]^m \mid \Delta(u) > 2 \eta\}$
(`main.tex:378,639`). -/
def validPosSet {m : ℕ} (η : ℝ) : Set (PosVec m) :=
  {u ∈ unitCubePos m | 2 * η < neuronGap η u}

theorem validPosSet_def {m : ℕ} (η : ℝ) :
    validPosSet (m := m) η = {u ∈ unitCubePos m | 2 * η < neuronGap η u} := by rfl

@[simp]
theorem mem_validPosSet_iff {m : ℕ} {η : ℝ} {u : PosVec m} :
    u ∈ validPosSet η ↔ u ∈ unitCubePos m ∧ 2 * η < neuronGap η u := by rfl

/-- Every coordinate of $u \in \mathcal{U}_\eta$ (with $\eta \ge 0$) lies strictly inside
$(3\eta / 2, 1 - 3\eta / 2) \subseteq (0, 1)$. -/
theorem coord_mem_Ioo_of_mem_validPosSet {m : ℕ} {η : ℝ} {u : PosVec m} (hη : 0 ≤ η)
    (hu : u ∈ validPosSet η) (j : Fin m) :
    u j ∈ Ioo (3 * η / 2) (1 - 3 * η / 2) := by
  rcases mem_validPosSet_iff.mp hu with ⟨hc, hgap⟩
  have hj_icc := mem_unitCubePos_iff.mp hc j
  have h0 : 2 * η < |extPos η u j.succ.castSucc - extPos η u 0| :=
    lt_neuronGap_iff.mp hgap j.succ.castSucc 0 (by simp [Fin.ext_iff])
  have h1 : 2 * η < |extPos η u (Fin.last (m + 1)) - extPos η u j.succ.castSucc| :=
    lt_neuronGap_iff.mp hgap (Fin.last (m + 1)) j.succ.castSucc (by
      simp [Fin.ext_iff, Fin.last]; omega)
  simp only [extPos_succ_castSucc, extPos_zero, extPos_last] at h0 h1
  rw [abs_of_nonneg (by linarith [hj_icc.1])] at h0
  rw [abs_of_nonneg (by linarith [hj_icc.2])] at h1
  exact ⟨by linarith, by linarith⟩

/-- When $\eta > 0$, $\mathcal{U}_\eta = \{u \in (0, 1)^m \mid \Delta(u) > 2\eta\}$ is an open
subset of $\mathbb{R}^m$. -/
theorem isOpen_validPosSet {m : ℕ} {η : ℝ} (hη : 0 < η) :
    IsOpen (validPosSet (m := m) η) := by
  have heq : validPosSet (m := m) η =
      ({u : PosVec m | ∀ j : Fin m, u j ∈ Ioo (0 : ℝ) 1}) ∩
        {u : PosVec m | 2 * η < neuronGap η u} := by
    ext u
    constructor
    · intro hu
      refine ⟨fun j ↦ ?_, (mem_validPosSet_iff.mp hu).2⟩
      have hj := coord_mem_Ioo_of_mem_validPosSet hη.le hu j
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · rintro ⟨hu_ioo, hgap⟩
      exact mem_validPosSet_iff.mpr ⟨mem_unitCubePos_iff.mpr fun j ↦
        Ioo_subset_Icc_self (hu_ioo j), hgap⟩
  rw [heq]
  have hopen1 : IsOpen {u : PosVec m | ∀ j : Fin m, u j ∈ Ioo (0 : ℝ) 1} := by
    have : {u : PosVec m | ∀ j : Fin m, u j ∈ Ioo (0 : ℝ) 1} =
        ⋂ j : Fin m, (fun u : PosVec m ↦ u j) ⁻¹' Ioo (0 : ℝ) 1 := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)
  exact hopen1.inter (isOpen_Ioi.preimage (continuous_neuronGap η))

/-- Shallow neural network $f_\eta(x; a, u) = a_0 + \sum_{j=1}^m a_j \sigma_\eta(x - u_j)$
(`main.tex:203,629`). -/
noncomputable def evalNet {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (a : WeightVec m) (u : PosVec m)
    (x : ℝ) : ℝ :=
  a 0 + ∑ j : Fin m, a j.succ * sigmaEta σ η (x - u j)

theorem evalNet_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (a : WeightVec m) (u : PosVec m) (x : ℝ) :
    evalNet σ η a u x = a 0 + ∑ j : Fin m, a j.succ * sigmaEta σ η (x - u j) := by rfl

/-- Unified bias-included representation $f_\eta(x; a, u) = \sum_{j=0}^m a_j \sigma_\eta(x - u_j)$
valid for all $x \in [0, 1]$ and $\eta > 0$ (`main.tex:629`). -/
theorem evalNet_eq_sum_extPos {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) (a : WeightVec m) (u : PosVec m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    evalNet σ η a u x =
      ∑ k : Fin (m + 1), a k * sigmaEta σ η (x - extPos η u k.castSucc) := by
  rw [Fin.sum_univ_succ, Fin.castSucc_zero, extPos_zero]
  have hx0 : η / 2 ≤ x - (-η / 2) := by linarith [hx.1]
  rw [sigmaEta_eq_one_of_ge hσ hη hx0, mul_one, evalNet]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [extPos_succ_castSucc]

/-- Quadratic $L^2([0, 1])$ loss $L_\eta(a, u) = \frac{1}{2} \int_0^1 (f^*(x) - f_\eta(x; a, u))^2
\, dx$ (`main.tex:209,623`). -/
noncomputable def loss {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (a : WeightVec m)
    (u : PosVec m) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (fStar x - evalNet σ η a u x) ^ 2

theorem loss_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (a : WeightVec m) (u : PosVec m) :
    loss σ η fStar a u = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (fStar x - evalNet σ η a u x) ^ 2 := by
  rfl

/-- Gram / Hessian matrix $H_\eta(u) \in \mathbb{R}^{(m+1) \times (m+1)}$ with entries
$H_{\eta, ij}(u) = \int_0^1 \sigma_\eta(x - u_i) \sigma_\eta(x - u_j) \, dx$ (`main.tex:633`). -/
noncomputable def hessianMat {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (u : PosVec m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in (0 : ℝ)..1,
      sigmaEta σ η (x - extPos η u i.castSucc) * sigmaEta σ η (x - extPos η u j.castSucc)

@[simp]
theorem hessianMat_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (u : PosVec m) (i j : Fin (m + 1)) :
    hessianMat σ η u i j =
      ∫ x in (0 : ℝ)..1,
        sigmaEta σ η (x - extPos η u i.castSucc) * sigmaEta σ η (x - extPos η u j.castSucc) := by
  rfl

theorem isSymm_hessianMat {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (u : PosVec m) :
    (hessianMat σ η u).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

theorem isHermitian_hessianMat {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (u : PosVec m) :
    (hessianMat σ η u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hessianMat σ η u

/-- Correlation vector $b_\eta(u) \in \mathbb{R}^{m+1}$ with entries $b_{\eta, j}(u) = \int_0^1
f^*(x) \sigma_\eta(x - u_j) \, dx$ (`main.tex:637`). -/
noncomputable def corrVec {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    WeightVec m :=
  WithLp.toLp 2 fun j : Fin (m + 1) ↦
    ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - extPos η u j.castSucc)

@[simp]
theorem corrVec_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m)
    (j : Fin (m + 1)) :
    corrVec σ η fStar u j =
      ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - extPos η u j.castSucc) := by rfl

/-- Optimal outer-layer weight vector $a_\eta^*(u) = H_\eta(u)^{-1} b_\eta(u)$ (`main.tex:369,625`,
proved to be the unique global minimizer of $a \mapsto L_\eta(a, u)$ for $u \in \mathcal{U}_\eta$
in `HessianSpectrum.lean`). -/
noncomputable def aStar {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    WeightVec m :=
  WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ (corrVec σ η fStar u).ofLp)

theorem aStar_apply_vec {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    aStar σ η fStar u =
      WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ (corrVec σ η fStar u).ofLp) := by rfl

/-! ## 2. Flanking Neurons, $D$-Good Initializations, and Maximal ODE Trajectories -/

/-- Position $u_i^{\mathrm{L}}$ of the neuron closest to the left of $x$ ($\max \{u_j \mid u_j \le
x\}$, defaulting to $0$ when no neuron lies at or below $x$ as in `main.tex:329,1000`). -/
noncomputable def leftFlankPos {m : ℕ} (u : PosVec m) (x : ℝ) : ℝ :=
  if h : (Finset.univ.filter fun j : Fin m ↦ u j ≤ x).Nonempty then
    ((Finset.univ.filter fun j : Fin m ↦ u j ≤ x).image fun j ↦ u j).max' (h.image _)
  else 0

theorem leftFlankPos_apply {m : ℕ} (u : PosVec m) (x : ℝ) :
    leftFlankPos u x =
      if h : (Finset.univ.filter fun j : Fin m ↦ u j ≤ x).Nonempty then
        ((Finset.univ.filter fun j : Fin m ↦ u j ≤ x).image fun j ↦ u j).max' (h.image _)
      else 0 := by rfl

/-- Position $u_i^{\mathrm{R}}$ of the neuron closest to the right of $x$ ($\min \{u_j \mid x \le
u_j\}$, defaulting to $1$ when no neuron lies at or above $x$ as in `main.tex:329,1000`). -/
noncomputable def rightFlankPos {m : ℕ} (u : PosVec m) (x : ℝ) : ℝ :=
  if h : (Finset.univ.filter fun j : Fin m ↦ x ≤ u j).Nonempty then
    ((Finset.univ.filter fun j : Fin m ↦ x ≤ u j).image fun j ↦ u j).min' (h.image _)
  else 1

theorem rightFlankPos_apply {m : ℕ} (u : PosVec m) (x : ℝ) :
    rightFlankPos u x =
      if h : (Finset.univ.filter fun j : Fin m ↦ x ≤ u j).Nonempty then
        ((Finset.univ.filter fun j : Fin m ↦ x ≤ u j).image fun j ↦ u j).min' (h.image _)
      else 1 := by rfl

theorem exists_eq_leftFlankPos {m : ℕ} {u : PosVec m} {x : ℝ} (h : ∃ j : Fin m, u j ≤ x) :
    ∃ j : Fin m, u j = leftFlankPos u x ∧ u j ≤ x ∧ ∀ k : Fin m, u k ≤ x → u k ≤ u j := by
  have hne : (Finset.univ.filter fun j : Fin m ↦ u j ≤ x).Nonempty := by
    rcases h with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hmem := ((Finset.univ.filter fun j : Fin m ↦ u j ≤ x).image fun j ↦ u j).max'_mem
    (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj_filt, hj_eq⟩
  have hj_le : u j ≤ x := (Finset.mem_filter.mp hj_filt).2
  have hflank : leftFlankPos u x =
      ((Finset.univ.filter fun j : Fin m ↦ u j ≤ x).image fun j ↦ u j).max' (hne.image _) := by
    unfold leftFlankPos
    exact dite_eq_left_of_eq_true (eq_true hne)
  refine ⟨j, hj_eq.trans hflank.symm, hj_le, fun k hk ↦ ?_⟩
  rw [hj_eq]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)

theorem exists_eq_rightFlankPos {m : ℕ} {u : PosVec m} {x : ℝ} (h : ∃ j : Fin m, x ≤ u j) :
    ∃ j : Fin m, u j = rightFlankPos u x ∧ x ≤ u j ∧ ∀ k : Fin m, x ≤ u k → u j ≤ u k := by
  have hne : (Finset.univ.filter fun j : Fin m ↦ x ≤ u j).Nonempty := by
    rcases h with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hmem := ((Finset.univ.filter fun j : Fin m ↦ x ≤ u j).image fun j ↦ u j).min'_mem
    (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj_filt, hj_eq⟩
  have hj_ge : x ≤ u j := (Finset.mem_filter.mp hj_filt).2
  have hflank : rightFlankPos u x =
      ((Finset.univ.filter fun j : Fin m ↦ x ≤ u j).image fun j ↦ u j).min' (hne.image _) := by
    unfold rightFlankPos
    exact dite_eq_left_of_eq_true (eq_true hne)
  refine ⟨j, hj_eq.trans hflank.symm, hj_ge, fun k hk ↦ ?_⟩
  rw [hj_eq]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)

theorem leftFlankPos_le_of_nonneg {m : ℕ} {u : PosVec m} {x : ℝ} (hx : 0 ≤ x) :
    leftFlankPos u x ≤ x := by
  unfold leftFlankPos
  split_ifs with hne
  · exact Finset.max'_le _ _ x fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
  · exact hx

theorem le_rightFlankPos_of_le_one {m : ℕ} {u : PosVec m} {x : ℝ} (hx : x ≤ 1) :
    x ≤ rightFlankPos u x := by
  unfold rightFlankPos
  split_ifs with hne
  · exact Finset.le_min' _ _ x fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
  · exact hx

/-- Number of neurons of $u$ lying in the closed piece $[v_i, v_{i+1}]$. -/
noncomputable def pieceNeuronCount {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦
    targetBreakpoints hf i.castSucc ≤ u j ∧ u j ≤ targetBreakpoints hf i.succ).card

@[simp]
theorem pieceNeuronCount_apply {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) (i : Fin n) :
    pieceNeuronCount hf u i =
      (Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf i.castSucc ≤ u j ∧ u j ≤ targetBreakpoints hf i.succ).card := by rfl

/-- A position vector $u \in [0, 1]^m$ is $D$-good (`\label{def:good}`, `main.tex:393-401`) if:
(a) every piece $[v_i, v_{i+1}]$ contains at least $6$ neurons,
(b) $\Delta(u) \ge D$, and
(c) for every interior jump $v_i$ ($1 \le i \le n - 1$), $|u_i^{\mathrm{R}} + u_i^{\mathrm{L}} -
2 v_i| \ge D$. -/
def IsGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η D : ℝ) (u : PosVec m) : Prop :=
  u ∈ unitCubePos m ∧
    (∀ i : Fin n, 6 ≤ pieceNeuronCount hf u i) ∧
    D ≤ neuronGap η u ∧
    (∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      D ≤ |rightFlankPos u (targetBreakpoints hf i) +
        leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|)

@[simp]
theorem isGoodInit_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D : ℝ} {u : PosVec m} :
    IsGoodInit hf η D u ↔
      u ∈ unitCubePos m ∧
        (∀ i : Fin n, 6 ≤ pieceNeuronCount hf u i) ∧
        D ≤ neuronGap η u ∧
        (∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
          D ≤ |rightFlankPos u (targetBreakpoints hf i) +
            leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|) := by rfl

theorem IsGoodInit.mono_D {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₁ D₂ : ℝ} {u : PosVec m}
    (hD : D₁ ≤ D₂) (hu : IsGoodInit hf η D₂ u) : IsGoodInit hf η D₁ u :=
  ⟨hu.1, hu.2.1, hD.trans hu.2.2.1, fun i hi0 hin ↦ hD.trans (hu.2.2.2 i hi0 hin)⟩

/-- Reduced slow-system gradient map $G(u) = (\nabla_u L_\eta)(a_\eta^*(u), u)$ (`main.tex:387`). -/
noncomputable def slowGradMap {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    PosVec m :=
  gradient (fun u' ↦ loss σ η fStar (aStar σ η fStar u) u') u

theorem slowGradMap_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    slowGradMap σ η fStar u =
      gradient (fun u' ↦ loss σ η fStar (aStar σ η fStar u) u') u := by rfl

/-- Two-timescale limit vector field $-(\nabla_u L_\eta)(a_\eta^*(u), u)$. -/
noncomputable def slowVectorField {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    PosVec m :=
  -slowGradMap σ η fStar u

theorem slowVectorField_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u : PosVec m) :
    slowVectorField σ η fStar u = -slowGradMap σ η fStar u := by rfl

/-- Two-timescale gradient-flow vector field $(-\nabla_a L_\eta(a, u), -\varepsilon \nabla_u
L_\eta(a, u))$ on $\mathbb{R}^{m+1} \times \mathbb{R}^m$. -/
noncomputable def gfVectorField {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ)
    (p : WeightVec m × PosVec m) : WeightVec m × PosVec m :=
  (-gradient (fun a ↦ loss σ η fStar a p.2) p.1,
   -ε • gradient (fun u ↦ loss σ η fStar p.1 u) p.2)

theorem gfVectorField_apply {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ)
    (p : WeightVec m × PosVec m) :
    gfVectorField σ η ε fStar p =
      (-gradient (fun a ↦ loss σ η fStar a p.2) p.1,
       -ε • gradient (fun u ↦ loss σ η fStar p.1 u) p.2) := by rfl

/-- Canonical maximal forward trajectory glued across `ODE.forwardExistenceSet v Ω x₀`. Whenever
`LocallyLipschitzOn Ω v`, all local solutions coincide on overlapping intervals, making this curve
the unique maximal forward solution on `ODE.forwardExistenceSet v Ω x₀`. -/
noncomputable def maximalForwardSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if ht : t ∈ ODE.forwardExistenceSet v Ω x₀ then ht.choose t else x₀

theorem maximalForwardSol_eq_of_isLocalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x : ℝ → E}
    (hv : LocallyLipschitzOn Ω v) (hx : ODE.IsLocalForwardODESol v Ω x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    maximalForwardSol v Ω x₀ t = x t := by
  classical
  have ht_mem : t ∈ ODE.forwardExistenceSet v Ω x₀ :=
    ODE.icc_subset_forwardExistenceSet ⟨x, hx⟩ ht
  unfold maximalForwardSol
  rw [dite_eq_left_of_eq_true (eq_true ht_mem)]
  exact ODE.eqOn_Icc_min_of_locallyLipschitzOn hv ht_mem.choose_spec hx
    ⟨ht.1, le_min le_rfl ht.2⟩

theorem isLocalForwardODESol_maximalForwardSol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ}
    (hv : LocallyLipschitzOn Ω v) (hT : T ∈ ODE.forwardExistenceSet v Ω x₀) :
    ODE.IsLocalForwardODESol v Ω x₀ T (maximalForwardSol v Ω x₀) :=
  hT.choose_spec.congr fun _ ht ↦
    maximalForwardSol_eq_of_isLocalForwardODESol hv hT.choose_spec ht

/-- Maximal forward existence interval $[0, T_{\max})$ of the two-timescale limit ODE in
$\mathcal{U}_\eta$ starting at $u_0$ (`main.tex:389`). -/
noncomputable def slowMaxInterval {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ)
    (u₀ : PosVec m) : Set ℝ :=
  ODE.forwardExistenceSet (slowVectorField σ η fStar) (validPosSet η) u₀

theorem slowMaxInterval_def {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u₀ : PosVec m) :
    slowMaxInterval σ η fStar u₀ =
      ODE.forwardExistenceSet (slowVectorField σ η fStar) (validPosSet η) u₀ := by rfl

/-- Maximal forward solution $u(\tau)$ of the two-timescale limit ODE in $\mathcal{U}_\eta$
starting at $u_0$. -/
noncomputable def slowMaxSol {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u₀ : PosVec m)
    (τ : ℝ) : PosVec m :=
  maximalForwardSol (slowVectorField σ η fStar) (validPosSet η) u₀ τ

theorem slowMaxSol_apply {m : ℕ} (σ : ℝ → ℝ) (η : ℝ) (fStar : ℝ → ℝ) (u₀ : PosVec m) (τ : ℝ) :
    slowMaxSol σ η fStar u₀ τ =
      maximalForwardSol (slowVectorField σ η fStar) (validPosSet η) u₀ τ := by rfl

/-- Maximal forward existence interval of the two-timescale gradient flow \eqref{eq:gf-recovery}
starting at $(a_0, u_0)$. -/
noncomputable def gfMaxInterval {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ) (a₀ : WeightVec m)
    (u₀ : PosVec m) : Set ℝ :=
  ODE.forwardExistenceSet (gfVectorField σ η ε fStar) univ (a₀, u₀)

theorem gfMaxInterval_def {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ) (a₀ : WeightVec m)
    (u₀ : PosVec m) :
    gfMaxInterval σ η ε fStar a₀ u₀ =
      ODE.forwardExistenceSet (gfVectorField σ η ε fStar) univ (a₀, u₀) := by rfl

/-- Maximal forward solution $(a(t), u(t))$ of the two-timescale gradient flow
\eqref{eq:gf-recovery} starting at $(a_0, u_0)$. -/
noncomputable def gfMaxSol {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ) (a₀ : WeightVec m)
    (u₀ : PosVec m) (t : ℝ) : WeightVec m × PosVec m :=
  maximalForwardSol (gfVectorField σ η ε fStar) univ (a₀, u₀) t

theorem gfMaxSol_apply {m : ℕ} (σ : ℝ → ℝ) (η ε : ℝ) (fStar : ℝ → ℝ) (a₀ : WeightVec m)
    (u₀ : PosVec m) (t : ℝ) :
    gfMaxSol σ η ε fStar a₀ u₀ t =
      maximalForwardSol (gfVectorField σ η ε fStar) univ (a₀, u₀) t := by rfl

end Papers.arxiv_2304_09576
