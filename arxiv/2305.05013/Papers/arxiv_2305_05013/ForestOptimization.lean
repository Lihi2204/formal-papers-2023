/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Model
public import Papers.arxiv_2305_05013.Architectures
public import Papers.arxiv_2305_05013.TreeOptimization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Forest-Connected BD-RIS Alternating Optimization

This module formalizes Section IV.B of Nerini, Shen, Li, and
Clerckx (`arXiv:2305.05013v2`), covering alternating optimization of forest-connected BD-RIS
architectures:

* Block-diagonal susceptance matrix assembly `blockDiagMatrix`, group-wise upper bound
  $\bar{P}_R^{\mathrm{eff}}$ (`forestGroupUpperBound`, `\eqref{eq:PR-UB-group}`), and
  inequality $P_R \le \bar{P}_R^{\mathrm{eff}} \le \bar{P}_R$.
* Per-group Algorithm 1 update `algBDesignForestBStep` achieving $\bar{P}_R^{\mathrm{eff}}$ for
  fixed $\mathbf{w}$, its uniqueness (`algBDesignForestBStep_unique`,
  `algBDesignForestBStep_unique_of_cayley`), and MRT precoder update `mrtPrecoder` maximizing
  $P_R$ for fixed $\mathbf{B}$.
* Alternating optimization iteration `algBDesignForestIter`, monotone convergence of received
  signal power (`algBDesignForestIter_monotone_and_tendsto`), and an unconditional
  non-degenerate joint-hypothesis witness (`nonvacuous_algBDesignForestIter`).
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph Filter

section ForestOptimization

/-- Extract the $g$-th group's row slice $\mathbf{h}_{RI,g} \in \mathbb{C}^{N_G}$ from
$\mathbf{h}_{RI} \in \mathbb{C}^{1 \times (G \cdot N_G)}$. -/
def groupRowVec {G_cnt N_G : ℕ} (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (g : Fin G_cnt) : Fin N_G → ℂ :=
  fun i ↦ hRI 0 (g, i)

/-- Unfolding lemma for `groupRowVec`. -/
theorem groupRowVec_def {G_cnt N_G : ℕ} (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (g : Fin G_cnt) :
    groupRowVec hRI g = fun i ↦ hRI 0 (g, i) := by
  unfold groupRowVec; rfl

/-- Entry evaluation for `groupRowVec`. -/
@[simp]
theorem groupRowVec_apply {G_cnt N_G : ℕ} (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (g : Fin G_cnt) (i : Fin N_G) :
    groupRowVec hRI g i = hRI 0 (g, i) := by
  unfold groupRowVec; rfl

/-- Extract the $g$-th group's column slice $\mathbf{v}_g \in \mathbb{C}^{N_G}$ from
$\mathbf{v} \in \mathbb{C}^{G \cdot N_G}$. -/
def groupColVec {G_cnt N_G : ℕ} (v : Fin G_cnt × Fin N_G → ℂ) (g : Fin G_cnt) : Fin N_G → ℂ :=
  fun i ↦ v (g, i)

/-- Unfolding lemma for `groupColVec`. -/
theorem groupColVec_def {G_cnt N_G : ℕ} (v : Fin G_cnt × Fin N_G → ℂ) (g : Fin G_cnt) :
    groupColVec v g = fun i ↦ v (g, i) := by
  unfold groupColVec; rfl

/-- Entry evaluation for `groupColVec`. -/
@[simp]
theorem groupColVec_apply {G_cnt N_G : ℕ} (v : Fin G_cnt × Fin N_G → ℂ) (g : Fin G_cnt)
    (i : Fin N_G) :
    groupColVec v g i = v (g, i) := by
  unfold groupColVec; rfl

/-- Assemble $G$ group blocks $\mathbf{B}_g \in \mathbb{R}^{N_G \times N_G}$ into a block-diagonal
susceptance matrix $\mathbf{B} = \mathrm{diag}(\mathbf{B}_1, \dots, \mathbf{B}_G)$
(\eqref{eq:F C2}). -/
def blockDiagMatrix {G_cnt N_G : ℕ} (B : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ) :
    Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

/-- Entry evaluation for `blockDiagMatrix`. -/
@[simp]
theorem blockDiagMatrix_apply {G_cnt N_G : ℕ}
    (B : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ) (p q : Fin G_cnt × Fin N_G) :
    blockDiagMatrix B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by
  unfold blockDiagMatrix; rfl

/-- Symmetry of `blockDiagMatrix` when every block $\mathbf{B}_g$ is symmetric. -/
theorem blockDiagMatrix_isSymm {G_cnt N_G : ℕ} {B : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ}
    (hB : ∀ g, (B g).IsSymm) :
    (blockDiagMatrix B).IsSymm := by
  ext ⟨g₁, i⟩ ⟨g₂, j⟩
  by_cases hg : g₁ = g₂
  · subst hg
    simp [(hB g₁).apply j i]
  · simp [hg, Ne.symm hg]

/-- Support of `blockDiagMatrix` on `forestPartitionGraph G_cnt N_G T` when each block
$\mathbf{B}_g$ is supported on $T_g$. -/
theorem blockDiagMatrix_isGraphSupported {G_cnt N_G : ℕ}
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} {B : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ}
    (hsupp : ∀ g, (B g).IsGraphSupported (T g)) :
    (blockDiagMatrix B).IsGraphSupported (forestPartitionGraph G_cnt N_G T) := by
  rw [forestPartitionGraph_def, Matrix.isGraphSupported_blockDiagGraph_iff]
  refine ⟨fun g₁ g₂ hg i j ↦ ?_, fun g ↦ ?_⟩
  · simp [hg]
  · intro i j hij hadj
    simp only [Matrix.submatrix_apply, blockDiagMatrix_apply, ite_true]
    exact hsupp g hij hadj

/-- Cayley scattering commutes with `blockDiagMatrix`:
$\boldsymbol{\Theta}(Z_0, \mathrm{diag}(\mathbf{B}_1, \dots, \mathbf{B}_G)) =
\mathrm{diag}(\boldsymbol{\Theta}(Z_0, \mathbf{B}_1), \dots,
\boldsymbol{\Theta}(Z_0, \mathbf{B}_G))$. -/
theorem cayleyScattering_blockDiagMatrix (Z0 : ℝ) {G_cnt N_G : ℕ}
    {B : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ} (hB : ∀ g, (B g).IsSymm) :
    cayleyScattering Z0 (blockDiagMatrix B) =
      Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
        if p.1 = q.1 then cayleyScattering Z0 (B p.1) p.2 q.2 else 0 := by
  have hBsymm : (blockDiagMatrix B).IsSymm := blockDiagMatrix_isSymm hB
  have hu := isUnit_one_add_I_smul Z0 hBsymm
  apply hu.mul_right_injective
  dsimp only
  rw [one_add_I_smul_mul_cayleyScattering Z0 hBsymm]
  ext ⟨g₁, i⟩ ⟨g₂, j⟩
  by_cases hg : g₁ = g₂
  · subst hg
    have hsplit :
        ((1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (blockDiagMatrix B)) *
          Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
            if p.1 = q.1 then cayleyScattering Z0 (B p.1) p.2 q.2 else 0)
          (g₁, i) (g₁, j) =
        ((1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (B g₁)) *
          cayleyScattering Z0 (B g₁)) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single g₁]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Matrix.one_apply]
      · intro g' _ hg'
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hg']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsplit, one_add_I_smul_mul_cayleyScattering Z0 (hB g₁)]
    simp [Matrix.one_apply]
  · simp only [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, hg, false_and, ite_false,
      Matrix.smul_apply, ofRealMatrix_apply, blockDiagMatrix_apply, smul_eq_mul,
      Complex.ofReal_zero, mul_zero, sub_zero, Matrix.mul_apply, Fintype.sum_prod_type]
    symm
    refine Finset.sum_eq_zero fun g' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hg1 : g₁ = g'
    · subst hg1
      simp [hg]
    · simp [hg1]

/-- Group-wise upper bound $\bar{P}_R^{\mathrm{eff}} = P_T \left(\sum_{g=1}^G
\|\mathbf{h}_{RI,g}\|_2 \|\mathbf{h}_{IT,g}^{\mathrm{eff}}\|_2\right)^2$ (\eqref{eq:PR-UB-group}).
-/
noncomputable def forestGroupUpperBound {G_cnt N_G : ℕ} (PT : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ) (hITeff : Fin G_cnt × Fin N_G → ℂ) : ℝ :=
  PT * (∑ g : Fin G_cnt,
    Real.sqrt (vecNormSq (groupRowVec hRI g)) *
      Real.sqrt (vecNormSq (groupColVec hITeff g))) ^ 2

/-- Unfolding lemma for `forestGroupUpperBound`. -/
theorem forestGroupUpperBound_def {G_cnt N_G : ℕ} (PT : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ) (hITeff : Fin G_cnt × Fin N_G → ℂ) :
    forestGroupUpperBound PT hRI hITeff =
      PT * (∑ g : Fin G_cnt,
        Real.sqrt (vecNormSq (groupRowVec hRI g)) *
          Real.sqrt (vecNormSq (groupColVec hITeff g))) ^ 2 := by
  unfold forestGroupUpperBound; rfl

/-- For any block-diagonal unitary scattering matrix $\boldsymbol{\Theta} =
\mathrm{diag}(\boldsymbol{\Theta}_1, \dots, \boldsymbol{\Theta}_G)$ with $\boldsymbol{\Theta}_g
\in U(N_G)$, the received power satisfies $P_R \le \bar{P}_R^{\mathrm{eff}}$. -/
theorem forestReceivedPower_le_groupUpperBound {G_cnt N_G M : ℕ} {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    {Θ_blk : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℂ}
    (hΘ : ∀ g, Θ_blk g ∈ Matrix.unitaryGroup (Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) :
    let Θ : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℂ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then Θ_blk p.1 p.2 q.2 else 0
    receivedPower PT hRI Θ HIT w ≤ forestGroupUpperBound PT hRI (HIT *ᵥ w) := by
  intro Θ
  set v : Fin G_cnt × Fin N_G → ℂ := HIT *ᵥ w
  have hsum_ch :
      ((misoChannel hRI Θ HIT) *ᵥ w) 0 =
        ∑ g : Fin G_cnt, (groupRowVec hRI g) ⬝ᵥ (Θ_blk g *ᵥ groupColVec v g) := by
    rw [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec w, ← Matrix.mulVec_mulVec w,
      Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [dotProduct, groupRowVec, groupColVec, Matrix.mulVec, Fintype.sum_prod_type]
    have hinner :
        ∀ i : Fin N_G,
          hRI 0 (g, i) *
              ∑ g' : Fin G_cnt, ∑ j : Fin N_G, Θ (g, i) (g', j) * v (g', j) =
            hRI 0 (g, i) * ∑ j : Fin N_G, Θ_blk g i j * v (g, j) := by
      intro i
      congr 1
      rw [Finset.sum_eq_single g]
      · simp [Θ]
      · intro g' _ hg'; simp [Θ, hg'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact Finset.sum_congr rfl fun i _ ↦ hinner i
  have hnorm_le :
      ‖((misoChannel hRI Θ HIT) *ᵥ w) 0‖ ≤
        ∑ g : Fin G_cnt,
          Real.sqrt (vecNormSq (groupRowVec hRI g)) * Real.sqrt (vecNormSq (groupColVec v g)) := by
    rw [hsum_ch]
    calc
      ‖∑ g : Fin G_cnt, (groupRowVec hRI g) ⬝ᵥ (Θ_blk g *ᵥ groupColVec v g)‖ ≤
          ∑ g : Fin G_cnt, ‖(groupRowVec hRI g) ⬝ᵥ (Θ_blk g *ᵥ groupColVec v g)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ g : Fin G_cnt,
          Real.sqrt (vecNormSq (groupRowVec hRI g)) * Real.sqrt (vecNormSq (groupColVec v g)) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        let ug : EuclideanSpace ℂ (Fin N_G) := WithLp.toLp 2 (star (groupRowVec hRI g))
        let yg : EuclideanSpace ℂ (Fin N_G) := WithLp.toLp 2 (Θ_blk g *ᵥ groupColVec v g)
        have hinn :
            @inner ℂ _ _ ug yg =
              (groupRowVec hRI g) ⬝ᵥ (Θ_blk g *ᵥ groupColVec v g) := by
          simp [ug, yg, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [← hinn]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) ug yg
        have hug : ‖ug‖ = Real.sqrt (vecNormSq (groupRowVec hRI g)) := by
          rw [← Real.sqrt_sq (norm_nonneg ug), EuclideanSpace.norm_sq_eq, vecNormSq_def]
          simp [ug, Complex.normSq_eq_norm_sq]
        have hyg : ‖yg‖ = Real.sqrt (vecNormSq (groupColVec v g)) := by
          have hyg_sq : ‖yg‖ ^ 2 = vecNormSq (groupColVec v g) := by
            rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
            have hdot :
                star (Θ_blk g *ᵥ groupColVec v g) ⬝ᵥ (Θ_blk g *ᵥ groupColVec v g) =
                  star (groupColVec v g) ⬝ᵥ groupColVec v g := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp (hΘ g),
                Matrix.vecMul_one]
            have hre := congrArg Complex.re hdot
            simp only [dotProduct, Complex.re_sum, Pi.star_apply, star_def, Complex.mul_re,
              Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hre
            simp only [yg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            exact hre
          rw [← Real.sqrt_sq (norm_nonneg yg), hyg_sq]
        rw [hug, hyg] at hcs
        exact hcs
  rw [receivedPower_def, forestGroupUpperBound, Complex.normSq_eq_norm_sq]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun g _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact hnorm_le)

/-- Group upper bound is always bounded by the global MISO upper bound:
$\bar{P}_R^{\mathrm{eff}}(\mathbf{w}) \le \bar{P}_R$ for every unit-norm $\mathbf{w}$ and
$P_T \ge 0$. -/
theorem forestGroupUpperBound_le_upperBound {G_cnt N_G M : ℕ} {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) {w : Fin M → ℂ} (hw : vecNormSq w = 1) :
    forestGroupUpperBound PT hRI (HIT *ᵥ w) ≤ receivedPowerUpperBound PT hRI HIT := by
  let a : Fin G_cnt → ℝ := fun g ↦ Real.sqrt (vecNormSq (groupRowVec hRI g))
  let b : Fin G_cnt → ℝ := fun g ↦ Real.sqrt (vecNormSq (groupColVec (HIT *ᵥ w) g))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin G_cnt)) a b
  have ha_nonneg : ∀ g : Fin G_cnt, 0 ≤ vecNormSq (groupRowVec hRI g) := by
    intro g; rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hb_nonneg : ∀ g : Fin G_cnt, 0 ≤ vecNormSq (groupColVec (HIT *ᵥ w) g) := by
    intro g; rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have ha_sq : ∑ g : Fin G_cnt, a g ^ 2 = vecNormSq (hRI 0) := by
    dsimp only [a]
    simp_rw [Real.sq_sqrt (ha_nonneg _)]
    simp only [vecNormSq_def, groupRowVec, Fintype.sum_prod_type]
  have hb_sq : ∑ g : Fin G_cnt, b g ^ 2 = vecNormSq (HIT *ᵥ w) := by
    dsimp only [b]
    simp_rw [Real.sq_sqrt (hb_nonneg _)]
    simp only [vecNormSq_def, groupColVec, Fintype.sum_prod_type]
  have hv_le : vecNormSq (HIT *ᵥ w) ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    let wE : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 w
    have hwE : ‖wE‖ = 1 := by
      have hsq : ‖wE‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [wE, vecNormSq_def, Complex.normSq_eq_norm_sq] using hw
      nlinarith [norm_nonneg wE]
    have hlin :
        WithLp.toLp 2 (HIT *ᵥ w) = HIT.toEuclideanLin.toContinuousLinearMap wE := by
      ext p; simp [wE, Matrix.toEuclideanLin]
    have hnorm_le := ContinuousLinearMap.le_opNorm HIT.toEuclideanLin.toContinuousLinearMap wE
    rw [hwE, mul_one, ← hlin] at hnorm_le
    have hsq : ‖(WithLp.toLp 2 (HIT *ᵥ w) : EuclideanSpace ℂ (Fin G_cnt × Fin N_G))‖ ^ 2 =
        vecNormSq (HIT *ᵥ w) := by
      rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
      simp [Complex.normSq_eq_norm_sq]
    rw [← hsq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (HIT *ᵥ w) : EuclideanSpace ℂ (Fin G_cnt × Fin N_G)),
      norm_nonneg HIT.toEuclideanLin.toContinuousLinearMap]
  rw [forestGroupUpperBound, receivedPowerUpperBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  calc
    (∑ g : Fin G_cnt, a g * b g) ^ 2 ≤ (∑ g : Fin G_cnt, a g ^ 2) * (∑ g : Fin G_cnt, b g ^ 2) :=
      hcs
    _ = vecNormSq (hRI 0) * vecNormSq (HIT *ᵥ w) := by rw [ha_sq, hb_sq]
    _ ≤ vecNormSq (hRI 0) * ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hv_le
        (by rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

/-- Per-group normalized vector $\mathbf{v} / \|\mathbf{v}\|_2$. -/
noncomputable def normalizeVec {K : ℕ} (v : Fin K → ℂ) : Fin K → ℂ :=
  fun i ↦ v i / (Real.sqrt (vecNormSq v) : ℂ)

/-- Unfolding lemma for `normalizeVec`. -/
theorem normalizeVec_def {K : ℕ} (v : Fin K → ℂ) :
    normalizeVec v = fun i ↦ v i / (Real.sqrt (vecNormSq v) : ℂ) := by
  unfold normalizeVec; rfl

/-- Entry evaluation for `normalizeVec`. -/
theorem normalizeVec_apply {K : ℕ} (v : Fin K → ℂ) (i : Fin K) :
    normalizeVec v i = v i / (Real.sqrt (vecNormSq v) : ℂ) := by
  unfold normalizeVec; rfl

/-- **Algorithm 2, $\mathbf{B}$-update step**: given precoder
$\mathbf{w}$, update each group block $\mathbf{B}_g$ via Algorithm 1 (`algBDesign`) on
$(\hat{\mathbf{h}}_{IT,g}^{\mathrm{eff}}, \hat{\mathbf{h}}_{RI,g}^H)$ and assemble
$\mathbf{B} = \mathrm{diag}(\mathbf{B}_1, \dots, \mathbf{B}_G)$. -/
noncomputable def algBDesignForestBStep {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) :
    Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ :=
  let hITeff := HIT *ᵥ w
  blockDiagMatrix fun g ↦
    let ug := normalizeVec (groupColVec hITeff g)
    let hg := normalizeVec (fun i ↦ star (groupRowVec hRI g i))
    algBDesign (T g) Z0 ug hg

/-- Unfolding lemma for `algBDesignForestBStep`. -/
theorem algBDesignForestBStep_def {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) :
    algBDesignForestBStep T Z0 hRI HIT w =
      blockDiagMatrix fun g ↦
        algBDesign (T g) Z0 (normalizeVec (groupColVec (HIT *ᵥ w) g))
          (normalizeVec (fun i ↦ star (groupRowVec hRI g i))) := by
  unfold algBDesignForestBStep; rfl

/-- Symmetry and forest-graph support of the susceptance matrix produced by
`algBDesignForestBStep`. -/
theorem algBDesignForestBStep_isSymm_and_supported {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) :
    (algBDesignForestBStep T Z0 hRI HIT w).IsSymm ∧
      (algBDesignForestBStep T Z0 hRI HIT w).IsGraphSupported
        (forestPartitionGraph G_cnt N_G T) := by
  rw [algBDesignForestBStep_def]
  exact ⟨blockDiagMatrix_isSymm fun g ↦ algBDesign_isSymm (T g) Z0 _ _,
    blockDiagMatrix_isGraphSupported fun g ↦ algBDesign_isGraphSupported (T g) Z0 _ _⟩

/-- Non-degeneracy predicate for a single $\mathbf{B}$-update step of Algorithm 2: every group
has nonzero channel norms and non-collinear normalized vectors along tree edges. -/
def ForestBStepNonCollinear {G_cnt N_G M : ℕ} (T : Fin G_cnt → SimpleGraph (Fin N_G)) (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) : Prop :=
  ∀ g : Fin G_cnt,
    0 < vecNormSq (groupRowVec hRI g) ∧
    0 < vecNormSq (groupColVec (HIT *ᵥ w) g) ∧
    TreeEdgeNonCollinear (T g)
      ((Complex.I * (Z0 : ℂ)) •
        (normalizeVec (groupColVec (HIT *ᵥ w) g) +
          normalizeVec (fun i ↦ star (groupRowVec hRI g i))))

/-- Characterization of `ForestBStepNonCollinear`. -/
theorem forestBStepNonCollinear_iff {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ) :
    ForestBStepNonCollinear T Z0 hRI HIT w ↔
      ∀ g : Fin G_cnt,
        0 < vecNormSq (groupRowVec hRI g) ∧
        0 < vecNormSq (groupColVec (HIT *ᵥ w) g) ∧
        TreeEdgeNonCollinear (T g)
          ((Complex.I * (Z0 : ℂ)) •
            (normalizeVec (groupColVec (HIT *ᵥ w) g) +
              normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) :=
  Iff.rfl

/-- Optimality of the $\mathbf{B}$-update step in Algorithm 2:
for fixed $\mathbf{w}$, `algBDesignForestBStep` achieves the group upper bound
$\bar{P}_R^{\mathrm{eff}}(\mathbf{w})$ and therefore never decreases received signal power. -/
theorem algBDesignForestBStep_achieves_groupUpperBound {G_cnt N_G M : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} [∀ g, DecidableRel (T g).Adj]
    (hT : ∀ g, (T g).IsTree) (Z0 PT : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ)
    (hnc : ForestBStepNonCollinear T Z0 hRI HIT w) :
    receivedPower PT hRI (cayleyScattering Z0 (algBDesignForestBStep T Z0 hRI HIT w)) HIT w =
      forestGroupUpperBound PT hRI (HIT *ᵥ w) := by
  set v := HIT *ᵥ w
  have hnorm_unit :
      ∀ g : Fin G_cnt,
        vecNormSq (normalizeVec (groupColVec v g)) =
          vecNormSq (normalizeVec (fun i ↦ star (groupRowVec hRI g i))) := by
    intro g
    obtain ⟨hhr, hhv, _⟩ := hnc g
    have h1 : vecNormSq (normalizeVec (groupColVec v g)) = 1 := by
      rw [vecNormSq_def]
      have hsq : Real.sqrt (vecNormSq (groupColVec v g)) ^ 2 = vecNormSq (groupColVec v g) :=
        Real.sq_sqrt hhv.le
      simp only [normalizeVec, Complex.normSq_div, Complex.normSq_ofReal, ← sq, hsq,
        ← Finset.sum_div, ← vecNormSq_def]
      exact div_self hhv.ne'
    have h2 : vecNormSq (normalizeVec (fun i ↦ star (groupRowVec hRI g i))) = 1 := by
      rw [vecNormSq_def]
      have hsq_eq :
          vecNormSq (fun i ↦ star (groupRowVec hRI g i)) = vecNormSq (groupRowVec hRI g) := by
        simp [vecNormSq_def, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      have hsq :
          Real.sqrt (vecNormSq (fun i ↦ star (groupRowVec hRI g i))) ^ 2 =
            vecNormSq (groupRowVec hRI g) := by
        rw [hsq_eq]; exact Real.sq_sqrt hhr.le
      have hstar_sum :
          ∑ i : Fin N_G, Complex.normSq (star (groupRowVec hRI g i)) =
            vecNormSq (groupRowVec hRI g) := by
        rw [vecNormSq_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      simp only [normalizeVec, Complex.normSq_div, Complex.normSq_ofReal, ← sq, hsq,
        ← Finset.sum_div, hstar_sum]
      exact div_self hhr.ne'
    exact h1.trans h2.symm
  have hΘ_blk :
      cayleyScattering Z0 (algBDesignForestBStep T Z0 hRI HIT w) =
        Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
          if p.1 = q.1 then
            cayleyScattering Z0
              (algBDesign (T p.1) Z0 (normalizeVec (groupColVec v p.1))
                (normalizeVec (fun i ↦ star (groupRowVec hRI p.1 i)))) p.2 q.2
          else 0 := by
    rw [algBDesignForestBStep_def]
    exact cayleyScattering_blockDiagMatrix Z0 fun g ↦ algBDesign_isSymm (T g) Z0 _ _
  have hch0 :
      ((misoChannel hRI (cayleyScattering Z0 (algBDesignForestBStep T Z0 hRI HIT w)) HIT) *ᵥ w) 0 =
        ((∑ g : Fin G_cnt,
          Real.sqrt (vecNormSq (groupRowVec hRI g)) *
            Real.sqrt (vecNormSq (groupColVec v g))) : ℂ) := by
    rw [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec w, hΘ_blk, Matrix.mulVec_apply,
      dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    obtain ⟨hhr, hhv, hnc_g⟩ := hnc g
    have hmul_g :
        cayleyScattering Z0
            (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
              (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
          normalizeVec (groupColVec v g) =
          normalizeVec (fun i ↦ star (groupRowVec hRI g i)) :=
      algBDesign_cayley_mulVec hNG (hT g) Z0 (hnorm_unit g) hnc_g
    set rv : ℝ := Real.sqrt (vecNormSq (groupColVec v g))
    set rh : ℝ := Real.sqrt (vecNormSq (groupRowVec hRI g))
    have hrv_pos : 0 < rv := Real.sqrt_pos.mpr hhv
    have hrh_pos : 0 < rh := Real.sqrt_pos.mpr hhr
    have hrh_sq : rh ^ 2 = vecNormSq (groupRowVec hRI g) := Real.sq_sqrt hhr.le
    have hrv_ne : (rv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrv_pos.ne'
    have hrh_ne : (rh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrh_pos.ne'
    have hv_eq : groupColVec v g = (rv : ℂ) • normalizeVec (groupColVec v g) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, normalizeVec, rv]
      exact (mul_div_cancel₀ _ hrv_ne).symm
    have hmul_unnorm :
        cayleyScattering Z0
            (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
              (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
          groupColVec v g =
          (rv : ℂ) • normalizeVec (fun i ↦ star (groupRowVec hRI g i)) := by
      calc
        cayleyScattering Z0
            (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
              (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
          groupColVec v g =
            cayleyScattering Z0
              (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
                (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
              ((rv : ℂ) • normalizeVec (groupColVec v g)) :=
          congrArg _ hv_eq
        _ = (rv : ℂ) •
              (cayleyScattering Z0
                (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
                  (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
                normalizeVec (groupColVec v g)) :=
          Matrix.mulVec_smul _ _ _
        _ = (rv : ℂ) • normalizeVec (fun i ↦ star (groupRowVec hRI g i)) := by
          rw [hmul_g]
    have hinner :
        ∑ i : Fin N_G,
          hRI 0 (g, i) *
            ((Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
              if p.1 = q.1 then
                cayleyScattering Z0
                  (algBDesign (T p.1) Z0 (normalizeVec (groupColVec v p.1))
                    (normalizeVec (fun i ↦ star (groupRowVec hRI p.1 i)))) p.2 q.2
              else 0) *ᵥ v) (g, i) =
          ∑ i : Fin N_G,
            hRI 0 (g, i) *
              (cayleyScattering Z0
                (algBDesign (T g) Z0 (normalizeVec (groupColVec v g))
                  (normalizeVec (fun i ↦ star (groupRowVec hRI g i)))) *ᵥ
                groupColVec v g) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, groupColVec]
      rw [Finset.sum_eq_single g]
      · simp
      · intro g' _ hg'; simp [hg'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [← Matrix.mulVec_mulVec w]
    change ∑ i : Fin N_G,
      hRI 0 (g, i) *
        ((Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
          if p.1 = q.1 then
            cayleyScattering Z0
              (algBDesign (T p.1) Z0 (normalizeVec (groupColVec v p.1))
                (normalizeVec (fun i ↦ star (groupRowVec hRI p.1 i)))) p.2 q.2
          else 0) *ᵥ v) (g, i) = (rh : ℂ) * (rv : ℂ)
    rw [hinner, hmul_unnorm]
    have hterm :
        ∀ i : Fin N_G,
          hRI 0 (g, i) * ((rv : ℂ) • normalizeVec (fun i ↦ star (groupRowVec hRI g i))) i =
            ((rv : ℂ) / (rh : ℂ)) * (Complex.normSq (groupRowVec hRI g i) : ℂ) := by
      intro i
      have hnorm_star :
          vecNormSq (fun j ↦ star (groupRowVec hRI g j)) = vecNormSq (groupRowVec hRI g) := by
        simp [vecNormSq_def, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      simp only [Pi.smul_apply, smul_eq_mul, normalizeVec, rh]
      rw [hnorm_star]
      simp only [groupRowVec]
      calc
        hRI 0 (g, i) *
            ((rv : ℂ) * (star (hRI 0 (g, i)) / (Real.sqrt (vecNormSq (groupRowVec hRI g)) : ℂ))) =
            ((rv : ℂ) / (Real.sqrt (vecNormSq (groupRowVec hRI g)) : ℂ)) *
              (hRI 0 (g, i) * starRingEnd ℂ (hRI 0 (g, i))) := by
          rw [star_def]; ring
        _ = ((rv : ℂ) / (Real.sqrt (vecNormSq (groupRowVec hRI g)) : ℂ)) *
              (Complex.normSq (hRI 0 (g, i)) : ℂ) := by
          rw [Complex.mul_conj]
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← vecNormSq_def, ← hrh_sq]
    push_cast
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hrh_ne]
    ring
  rw [receivedPower_def, forestGroupUpperBound, hch0]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, Complex.normSq_ofReal, ← sq]

/-- Uniqueness of the $\mathbf{B}$-update step in Algorithm 2 (`\eqref{eq:optimal group}`,
Section IV.B): for fixed $\mathbf{w}$ under `ForestBStepNonCollinear`, any real symmetric
forest-supported matrix $\mathbf{B}$ whose diagonal blocks satisfy
$\boldsymbol{\Theta}(Z_0, \mathbf{B}_g)\hat{\mathbf{h}}_{IT,g}^{\mathrm{eff}} =
\hat{\mathbf{h}}_{RI,g}^H$ for every group $g$ equals `algBDesignForestBStep T Z0 hRI HIT w`. -/
theorem algBDesignForestBStep_unique {G_cnt N_G M : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} [∀ g, DecidableRel (T g).Adj]
    (hT : ∀ g, (T g).IsTree) (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ)
    (hnc : ForestBStepNonCollinear T Z0 hRI HIT w)
    {B : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ}
    (hB : B.IsSymm) (hsupp : B.IsGraphSupported (forestPartitionGraph G_cnt N_G T))
    (hΘ : ∀ g : Fin G_cnt,
      cayleyScattering Z0 (Matrix.of fun i j ↦ B (g, i) (g, j)) *ᵥ
        normalizeVec (groupColVec (HIT *ᵥ w) g) =
        normalizeVec (fun i ↦ star (groupRowVec hRI g i))) :
    B = algBDesignForestBStep T Z0 hRI HIT w := by
  have hsupp_blk := hsupp
  rw [forestPartitionGraph_def, Matrix.isGraphSupported_blockDiagGraph_iff] at hsupp_blk
  obtain ⟨hoff, hdiag⟩ := hsupp_blk
  have hB_eq : B = blockDiagMatrix (fun g ↦ Matrix.of fun i j ↦ B (g, i) (g, j)) := by
    ext ⟨g₁, i⟩ ⟨g₂, j⟩
    by_cases hg : g₁ = g₂
    · subst hg
      simp
    · simp [hg, hoff g₁ g₂ hg i j]
  have hblk :
      ∀ g : Fin G_cnt,
        (Matrix.of fun i j ↦ B (g, i) (g, j)) =
          algBDesign (T g) Z0 (normalizeVec (groupColVec (HIT *ᵥ w) g))
            (normalizeVec (fun i ↦ star (groupRowVec hRI g i))) := by
    intro g
    obtain ⟨hhr, hhv, hnc_g⟩ := hnc g
    have hnorm1 : vecNormSq (normalizeVec (groupColVec (HIT *ᵥ w) g)) = 1 := by
      rw [vecNormSq_def]
      have hsq : Real.sqrt (vecNormSq (groupColVec (HIT *ᵥ w) g)) ^ 2 =
          vecNormSq (groupColVec (HIT *ᵥ w) g) := Real.sq_sqrt hhv.le
      simp only [normalizeVec, Complex.normSq_div, Complex.normSq_ofReal, ← sq, hsq,
        ← Finset.sum_div, ← vecNormSq_def]
      exact div_self hhv.ne'
    have hnorm2 : vecNormSq (normalizeVec (fun i ↦ star (groupRowVec hRI g i))) = 1 := by
      rw [vecNormSq_def]
      have hstar_sum :
          ∑ i : Fin N_G, Complex.normSq (star (groupRowVec hRI g i)) =
            vecNormSq (groupRowVec hRI g) := by
        rw [vecNormSq_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      have hsq :
          Real.sqrt (vecNormSq (fun i ↦ star (groupRowVec hRI g i))) ^ 2 =
            vecNormSq (groupRowVec hRI g) := by
        rw [vecNormSq_def, hstar_sum]
        exact Real.sq_sqrt hhr.le
      simp only [normalizeVec, Complex.normSq_div, Complex.normSq_ofReal, ← sq, hsq,
        ← Finset.sum_div, hstar_sum]
      exact div_self hhr.ne'
    have hBg_symm : (Matrix.of fun i j ↦ B (g, i) (g, j)).IsSymm := by
      ext i j
      simp [hB.apply (g, j) (g, i)]
    have hBg_supp : (Matrix.of fun i j ↦ B (g, i) (g, j)).IsGraphSupported (T g) := by
      intro i j hij hadj
      have h := hdiag g hij hadj
      rw [Matrix.submatrix_apply] at h
      exact h
    exact algBDesign_unique hNG (hT g) Z0 (hnorm1.trans hnorm2.symm) hnc_g hBg_symm
      hBg_supp (hΘ g)
  rw [hB_eq, algBDesignForestBStep_def]
  congr 1
  exact funext hblk

/-- Global Cayley-scattering uniqueness for the $\mathbf{B}$-update step
(`\eqref{eq:optimal group}`, Section IV.B): for fixed $\mathbf{w}$ under
`ForestBStepNonCollinear`, any real symmetric forest-supported matrix $\mathbf{B}$ whose global
scattering matrix $\boldsymbol{\Theta}(Z_0, \mathbf{B})$ maps each group-supported normalized
effective channel vector to the corresponding group-supported normalized conjugate channel vector
equals `algBDesignForestBStep T Z0 hRI HIT w`. -/
theorem algBDesignForestBStep_unique_of_cayley {G_cnt N_G M : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} [∀ g, DecidableRel (T g).Adj]
    (hT : ∀ g, (T g).IsTree) (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w : Fin M → ℂ)
    (hnc : ForestBStepNonCollinear T Z0 hRI HIT w)
    {B : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ}
    (hB : B.IsSymm) (hsupp : B.IsGraphSupported (forestPartitionGraph G_cnt N_G T))
    (hΘ : ∀ g : Fin G_cnt,
      cayleyScattering Z0 B *ᵥ
        (fun p ↦ if p.1 = g then normalizeVec (groupColVec (HIT *ᵥ w) g) p.2 else 0) =
        fun p ↦ if p.1 = g then normalizeVec (fun i ↦ star (groupRowVec hRI g i)) p.2 else 0) :
    B = algBDesignForestBStep T Z0 hRI HIT w := by
  have hsupp_blk := hsupp
  rw [forestPartitionGraph_def, Matrix.isGraphSupported_blockDiagGraph_iff] at hsupp_blk
  obtain ⟨hoff, _⟩ := hsupp_blk
  let B_blk : Fin G_cnt → Matrix (Fin N_G) (Fin N_G) ℝ :=
    fun g ↦ Matrix.of fun i j ↦ B (g, i) (g, j)
  have hB_eq : B = blockDiagMatrix B_blk := by
    ext ⟨g₁, i⟩ ⟨g₂, j⟩
    by_cases hg : g₁ = g₂
    · subst hg
      simp [B_blk]
    · simp [hg, hoff g₁ g₂ hg i j]
  have hB_blk_symm : ∀ g, (B_blk g).IsSymm := fun g ↦ by
    ext i j
    simp [B_blk, hB.apply (g, j) (g, i)]
  have hΘ_blk :
      cayleyScattering Z0 B =
        Matrix.of fun (p q : Fin G_cnt × Fin N_G) ↦
          if p.1 = q.1 then cayleyScattering Z0 (B_blk p.1) p.2 q.2 else 0 := by
    conv_lhs => rw [hB_eq]
    exact cayleyScattering_blockDiagMatrix Z0 hB_blk_symm
  have hΘ_local :
      ∀ g : Fin G_cnt,
        cayleyScattering Z0 (B_blk g) *ᵥ normalizeVec (groupColVec (HIT *ᵥ w) g) =
          normalizeVec (fun i ↦ star (groupRowVec hRI g i)) := by
    intro g
    ext i
    have hi := congrFun (hΘ g) (g, i)
    rw [hΘ_blk, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type] at hi
    rw [Finset.sum_eq_single g] at hi
    · rw [Matrix.mulVec_apply, dotProduct]
      simpa using hi
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hg']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  exact algBDesignForestBStep_unique hNG hT Z0 hRI HIT w hnc hB hsupp hΘ_local

/-- **Algorithm 2, MRT precoder update**:
$\mathbf{w}^{\mathrm{MRT}} = (\mathbf{h}_{RI}\boldsymbol{\Theta}\mathbf{H}_{IT})^H /
\|\mathbf{h}_{RI}\boldsymbol{\Theta}\mathbf{H}_{IT}\|_2$ when nonzero, falling back to
$\mathbf{w}_{\mathrm{fallback}}$ when the effective channel vanishes. -/
noncomputable def mrtPrecoder {M : ℕ} (hEff : Fin M → ℂ) (wFallback : Fin M → ℂ) : Fin M → ℂ :=
  if 0 < vecNormSq hEff then
    fun m ↦ star (hEff m) / (Real.sqrt (vecNormSq hEff) : ℂ)
  else
    wFallback

/-- Unfolding lemma for `mrtPrecoder`. -/
theorem mrtPrecoder_def {M : ℕ} (hEff : Fin M → ℂ) (wFallback : Fin M → ℂ) :
    mrtPrecoder hEff wFallback =
      if 0 < vecNormSq hEff then
        fun m ↦ star (hEff m) / (Real.sqrt (vecNormSq hEff) : ℂ)
      else
        wFallback := by
  unfold mrtPrecoder; rfl

/-- `mrtPrecoder` always preserves unit $\ell^2$-norm. -/
theorem vecNormSq_mrtPrecoder {M : ℕ} (hEff : Fin M → ℂ) {wFallback : Fin M → ℂ}
    (hw : vecNormSq wFallback = 1) :
    vecNormSq (mrtPrecoder hEff wFallback) = 1 := by
  unfold mrtPrecoder
  split_ifs with hpos
  · rw [vecNormSq_def]
    have hsq : Real.sqrt (vecNormSq hEff) ^ 2 = vecNormSq hEff := Real.sq_sqrt hpos.le
    have hstar_sum : ∑ m : Fin M, Complex.normSq (star (hEff m)) = vecNormSq hEff := by
      rw [vecNormSq_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
    simp only [Complex.normSq_div, Complex.normSq_ofReal, ← sq, hsq,
      ← Finset.sum_div, hstar_sum]
    exact div_self hpos.ne'
  · exact hw

/-- Optimality of the MRT precoder update for fixed $\mathbf{B}$: for any unit-norm precoder
$\mathbf{w}$ and $P_T \ge 0$, $P_R(\mathbf{B}, \mathbf{w}) \le
P_R(\mathbf{B}, \mathbf{w}^{\mathrm{MRT}})$. -/
theorem receivedPower_le_mrtPrecoder {ι : Type*} [Fintype ι] {M : ℕ}
    {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) ι ℂ) (Θ : Matrix ι ι ℂ)
    (HIT : Matrix ι (Fin M) ℂ) {w : Fin M → ℂ} (hw : vecNormSq w = 1) :
    receivedPower PT hRI Θ HIT w ≤
      receivedPower PT hRI Θ HIT (mrtPrecoder ((misoChannel hRI Θ HIT) 0) w) := by
  set hEff : Fin M → ℂ := (misoChannel hRI Θ HIT) 0
  unfold mrtPrecoder
  split_ifs with hpos
  · let u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (star hEff)
    let wE : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 w
    have hinner : @inner ℂ _ _ u wE = ((misoChannel hRI Θ HIT) *ᵥ w) 0 := by
      simp only [u, wE, hEff, EuclideanSpace.inner_eq_star_dotProduct, star_star,
        Matrix.mulVec_apply, dotProduct_comm]
      rfl
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u wE
    have hwE : ‖wE‖ = 1 := by
      have hsq : ‖wE‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [wE, vecNormSq_def, Complex.normSq_eq_norm_sq] using hw
      nlinarith [norm_nonneg wE]
    have hu_sq : ‖u‖ ^ 2 = vecNormSq hEff := by
      rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
      simp [u, Complex.normSq_eq_norm_sq]
    have hlhs : Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0) ≤ vecNormSq hEff := by
      rw [← hinner, ← Complex.sq_norm, ← hu_sq]
      rw [hwE, mul_one] at hcs
      nlinarith [norm_nonneg (@inner ℂ _ _ u wE), norm_nonneg u]
    set r : ℝ := Real.sqrt (vecNormSq hEff)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = vecNormSq hEff := Real.sq_sqrt hpos.le
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hmrt_val :
        ((misoChannel hRI Θ HIT) *ᵥ (fun m ↦ star (hEff m) / (r : ℂ))) 0 = (r : ℂ) := by
      rw [Matrix.mulVec_apply, dotProduct]
      have hterm :
          ∀ m : Fin M,
            (misoChannel hRI Θ HIT) 0 m * (star (hEff m) / (r : ℂ)) =
              ((Complex.normSq (hEff m) : ℂ)) / (r : ℂ) := by
        intro m
        change hEff m * (star (hEff m) / (r : ℂ)) = _
        rw [← mul_div_assoc, star_def, Complex.mul_conj]
      refine (Finset.sum_congr rfl fun m _ ↦ hterm m).trans ?_
      rw [← Finset.sum_div, ← Complex.ofReal_sum, ← vecNormSq_def, ← hr_sq]
      push_cast
      rw [sq, mul_div_cancel_right₀ _ hr_ne]
    change PT * Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0) ≤
      PT * Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ (fun m ↦ star (hEff m) / (r : ℂ))) 0)
    rw [hmrt_val, Complex.normSq_ofReal, ← sq, hr_sq]
    exact mul_le_mul_of_nonneg_left hlhs hPT
  · exact le_rfl

/-- One alternating optimization step `(B, w) ↦ (B', w')` of Algorithm 2. -/
noncomputable def algBDesignForestStep {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ)
    (state : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ × (Fin M → ℂ)) :
    Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ × (Fin M → ℂ) :=
  let B_new := algBDesignForestBStep T Z0 hRI HIT state.2
  let Θ_new := cayleyScattering Z0 B_new
  let w_new := mrtPrecoder ((misoChannel hRI Θ_new HIT) 0) state.2
  (B_new, w_new)

/-- Unfolding lemma for `algBDesignForestStep`. -/
theorem algBDesignForestStep_def {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ)
    (state : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ × (Fin M → ℂ)) :
    algBDesignForestStep T Z0 hRI HIT state =
      let B_new := algBDesignForestBStep T Z0 hRI HIT state.2
      let Θ_new := cayleyScattering Z0 B_new
      let w_new := mrtPrecoder ((misoChannel hRI Θ_new HIT) 0) state.2
      (B_new, w_new) := by
  unfold algBDesignForestStep; rfl

/-- $t$-th iterate `(B^(t), w^(t))` of Algorithm 2 starting from
initial precoder $\mathbf{w}^{(0)}$. -/
noncomputable def algBDesignForestIter {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w0 : Fin M → ℂ) :
    ℕ → Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ × (Fin M → ℂ)
  | 0 => (0, w0)
  | t + 1 => algBDesignForestStep T Z0 hRI HIT (algBDesignForestIter T Z0 hRI HIT w0 t)

/-- Base case of `algBDesignForestIter`. -/
@[simp]
theorem algBDesignForestIter_zero {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w0 : Fin M → ℂ) :
    algBDesignForestIter T Z0 hRI HIT w0 0 = (0, w0) :=
  algBDesignForestIter.eq_1 T Z0 hRI HIT w0

/-- Inductive step of `algBDesignForestIter`. -/
@[simp]
theorem algBDesignForestIter_succ {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) (w0 : Fin M → ℂ) (t : ℕ) :
    algBDesignForestIter T Z0 hRI HIT w0 (t + 1) =
      algBDesignForestStep T Z0 hRI HIT (algBDesignForestIter T Z0 hRI HIT w0 t) :=
  algBDesignForestIter.eq_2 T Z0 hRI HIT w0 t

/-- Every iterate `(B^(t), w^(t))` of Algorithm 2 maintains symmetry, forest-graph support, and
unit precoder norm. -/
theorem algBDesignForestIter_feasible {G_cnt N_G M : ℕ}
    (T : Fin G_cnt → SimpleGraph (Fin N_G)) [∀ g, DecidableRel (T g).Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) {w0 : Fin M → ℂ} (hw0 : vecNormSq w0 = 1) :
    ∀ t : ℕ,
      (algBDesignForestIter T Z0 hRI HIT w0 t).1.IsSymm ∧
      (algBDesignForestIter T Z0 hRI HIT w0 t).1.IsGraphSupported
        (forestPartitionGraph G_cnt N_G T) ∧
      vecNormSq (algBDesignForestIter T Z0 hRI HIT w0 t).2 = 1
  | 0 => ⟨Matrix.isSymm_zero, fun _ _ _ _ ↦ rfl, hw0⟩
  | t + 1 => by
    obtain ⟨_, _, hwt⟩ := algBDesignForestIter_feasible T Z0 hRI HIT hw0 t
    obtain ⟨hBsymm, hBsupp⟩ :=
      algBDesignForestBStep_isSymm_and_supported T Z0 hRI HIT
        (algBDesignForestIter T Z0 hRI HIT w0 t).2
    rw [algBDesignForestIter_succ]
    exact ⟨hBsymm, hBsupp, vecNormSq_mrtPrecoder _ hwt⟩

private lemma forestStep_power_ge {G_cnt N_G M : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} [∀ g, DecidableRel (T g).Adj]
    (hT : ∀ g, (T g).IsTree) (Z0 : ℝ) {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ)
    {B : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) ℝ}
    (hBsymm : B.IsSymm) (hBsupp : B.IsGraphSupported (forestPartitionGraph G_cnt N_G T))
    {w : Fin M → ℂ} (hw : vecNormSq w = 1)
    (hnc : ForestBStepNonCollinear T Z0 hRI HIT w) :
    receivedPower PT hRI (cayleyScattering Z0 B) HIT w ≤
      receivedPower PT hRI
        (cayleyScattering Z0 (algBDesignForestStep T Z0 hRI HIT (B, w)).1) HIT
        (algBDesignForestStep T Z0 hRI HIT (B, w)).2 := by
  have hΘt_blk :
      cayleyScattering Z0 B =
        Matrix.of fun (q r : Fin G_cnt × Fin N_G) ↦
          if q.1 = r.1 then
            cayleyScattering Z0 (Matrix.of fun i j ↦ B (q.1, i) (q.1, j)) q.2 r.2
          else 0 := by
    have hBt_eq : B = blockDiagMatrix (fun g ↦ Matrix.of fun i j ↦ B (g, i) (g, j)) := by
      ext ⟨g₁, i⟩ ⟨g₂, j⟩
      by_cases hg : g₁ = g₂
      · subst hg; simp
      · have hne : (g₁, i) ≠ (g₂, j) := fun h ↦ hg (congrArg Prod.fst h)
        have hnotadj : ¬ (forestPartitionGraph G_cnt N_G T).Adj (g₁, i) (g₂, j) := by
          simp [forestPartitionGraph_def, SimpleGraph.blockDiagGraph_adj, hg]
        simp [hg, hBsupp hne hnotadj]
    conv_lhs => rw [hBt_eq]
    exact cayleyScattering_blockDiagMatrix Z0 (fun g ↦ by
      ext i j; simp [hBsymm.apply (g, j) (g, i)])
  have h1 :
      receivedPower PT hRI (cayleyScattering Z0 B) HIT w ≤
        forestGroupUpperBound PT hRI (HIT *ᵥ w) := by
    rw [hΘt_blk]
    exact forestReceivedPower_le_groupUpperBound hPT hRI
      (Θ_blk := fun g ↦ cayleyScattering Z0 (Matrix.of fun i j ↦ B (g, i) (g, j)))
      (fun g ↦ cayleyScattering_mem_unitaryGroup Z0 (by
        ext i j; simp [hBsymm.apply (g, j) (g, i)]))
      HIT w
  have h2 :
      receivedPower PT hRI
          (cayleyScattering Z0 (algBDesignForestBStep T Z0 hRI HIT w)) HIT w =
        forestGroupUpperBound PT hRI (HIT *ᵥ w) :=
    algBDesignForestBStep_achieves_groupUpperBound hNG hT Z0 PT hRI HIT w hnc
  have h3 :=
    receivedPower_le_mrtPrecoder hPT hRI
      (cayleyScattering Z0 (algBDesignForestBStep T Z0 hRI HIT w)) HIT hw
  unfold algBDesignForestStep
  dsimp only
  exact h1.trans (h2.symm.trans_le h3)

/-- **Monotonicity and convergence of Algorithm 2 (`\label{alg:B-design-forest}`, Section IV.B)**:
when every iteration satisfies `ForestBStepNonCollinear`, the received signal power
$P_R(\mathbf{B}^{(t)}, \mathbf{w}^{(t)})$ is monotone non-decreasing in $t$, bounded above by
$\bar{P}_R$, and converges to its supremum as $t \to \infty$. -/
theorem algBDesignForestIter_monotone_and_tendsto {G_cnt N_G M : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} [∀ g, DecidableRel (T g).Adj]
    (hT : ∀ g, (T g).IsTree) (Z0 : ℝ) {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) (Fin G_cnt × Fin N_G) ℂ)
    (HIT : Matrix (Fin G_cnt × Fin N_G) (Fin M) ℂ) {w0 : Fin M → ℂ} (hw0 : vecNormSq w0 = 1)
    (hnc : ∀ t : ℕ,
      ForestBStepNonCollinear T Z0 hRI HIT (algBDesignForestIter T Z0 hRI HIT w0 t).2) :
    let p : ℕ → ℝ := fun t ↦
      receivedPower PT hRI
        (cayleyScattering Z0 (algBDesignForestIter T Z0 hRI HIT w0 t).1) HIT
        (algBDesignForestIter T Z0 hRI HIT w0 t).2
    Monotone p ∧
      (∀ t : ℕ, p t ≤ receivedPowerUpperBound PT hRI HIT) ∧
      Tendsto p atTop (nhds (⨆ t, p t)) := by
  intro p
  have hfeas := algBDesignForestIter_feasible T Z0 hRI HIT hw0
  have hstep : ∀ t : ℕ, p t ≤ p (t + 1) := by
    intro t
    obtain ⟨hBsymm, hBsupp, hwt⟩ := hfeas t
    dsimp only [p]
    rw [algBDesignForestIter_succ]
    exact forestStep_power_ge hNG hT Z0 hPT hRI HIT hBsymm hBsupp hwt (hnc t)
  have hmono : Monotone p := monotone_nat_of_le_succ hstep
  have hbdd : ∀ t : ℕ, p t ≤ receivedPowerUpperBound PT hRI HIT := by
    intro t
    obtain ⟨hBsymm, _, hwt⟩ := hfeas t
    exact receivedPower_le_upperBound hPT hRI
      (cayleyScattering_mem_unitaryGroup Z0 hBsymm) HIT hwt
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono ⟨receivedPowerUpperBound PT hRI HIT,
    Set.forall_mem_range.mpr hbdd⟩⟩

private abbrev witnessForestT : Fin 2 → SimpleGraph (Fin 2) := fun _ ↦ tridiagonalGraph 2

private def witnessForestHRI : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun _ p ↦ if p.2 = 0 then 1 else -Complex.I

private def witnessForestHIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p m ↦
    (if m = 1 ∧ p.1 = 1 then (-1 : ℂ) else 1) * (if p.2 = 0 then 1 else Complex.I)

private def witnessForestW0 : Fin 2 → ℂ := Pi.single (0 : Fin 2) (1 : ℂ)

private lemma witnessForestHRI_apply (g i : Fin 2) :
    witnessForestHRI 0 (g, i) = if i = 0 then 1 else -Complex.I := rfl

private lemma witnessForestHIT_apply (g i m : Fin 2) :
    witnessForestHIT (g, i) m =
      (if m = 1 ∧ g = 1 then (-1 : ℂ) else 1) * (if i = 0 then 1 else Complex.I) := rfl

private lemma witnessForestHRI_ne (g i : Fin 2) : witnessForestHRI 0 (g, i) ≠ 0 := by
  rw [witnessForestHRI_apply]
  fin_cases i <;> simp

private lemma witnessForestHIT_injective : Function.Injective witnessForestHIT.mulVec := by
  intro x y hxy
  have h00 := congrFun hxy (0, 0)
  have h10 := congrFun hxy (1, 0)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessForestHIT_apply] at h00 h10
  norm_num at h00 h10
  rw [funext_iff, Fin.forall_fin_two]
  exact ⟨by linear_combination (1 / 2 : ℂ) * (h00 + h10),
    by linear_combination (1 / 2 : ℂ) * (h00 - h10)⟩

private lemma witnessForestW0_norm : vecNormSq witnessForestW0 = 1 := by
  rw [vecNormSq_def, Fin.sum_univ_two]
  simp [witnessForestW0]

private lemma witnessForestHIT_mulVec_w0 :
    witnessForestHIT *ᵥ witnessForestW0 = fun p ↦ if p.2 = 0 then 1 else Complex.I := by
  ext ⟨g, i⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessForestHIT_apply, witnessForestW0,
    Pi.single_apply]
  norm_num

private lemma witnessForestRow_norm (g : Fin 2) :
    vecNormSq (groupRowVec witnessForestHRI g) = 2 := by
  rw [vecNormSq_def, Fin.sum_univ_two]
  simp [groupRowVec_apply, witnessForestHRI_apply]
  norm_num

private lemma witnessForestCol_norm (g : Fin 2) :
    vecNormSq (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g) = 2 := by
  rw [vecNormSq_def, Fin.sum_univ_two, witnessForestHIT_mulVec_w0]
  simp [groupColVec_apply]
  norm_num

private lemma witnessForest_ug_eq_hg (g : Fin 2) :
    normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g) =
      normalizeVec (fun i ↦ star (groupRowVec witnessForestHRI g i)) := by
  have hvec :
      groupColVec (witnessForestHIT *ᵥ witnessForestW0) g =
        fun i ↦ star (groupRowVec witnessForestHRI g i) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [groupColVec_apply, groupRowVec_apply, witnessForestHIT_mulVec_w0,
      witnessForestHRI_apply]
  rw [hvec]

private lemma witnessForest_hnc_w0 :
    ForestBStepNonCollinear witnessForestT z0Standard witnessForestHRI witnessForestHIT
      witnessForestW0 := by
  intro g
  refine ⟨by rw [witnessForestRow_norm]; norm_num, by rw [witnessForestCol_norm]; norm_num, ?_⟩
  rw [← witnessForest_ug_eq_hg g]
  set r2 : ℝ := Real.sqrt 2
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htwo_div : (2 : ℂ) / (r2 : ℂ) = (r2 : ℂ) := by
    rw [div_eq_iff hr2_ne, ← Complex.ofReal_mul, ← sq, hr2_sq]
    norm_num
  have hvec0 :
      normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g) 0 = 1 / (r2 : ℂ) := by
    rw [normalizeVec_apply, witnessForestCol_norm g, groupColVec_apply,
      witnessForestHIT_mulVec_w0]
    simp [r2]
  have hvec1 :
      normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g) 1 =
        Complex.I / (r2 : ℂ) := by
    rw [normalizeVec_apply, witnessForestCol_norm g, groupColVec_apply,
      witnessForestHIT_mulVec_w0]
    simp [r2]
  set α : Fin 2 → ℂ :=
    (Complex.I * (z0Standard : ℂ)) •
      (normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g) +
        normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g))
  have hα0 : α 0 = ((50 * r2 : ℝ) : ℂ) * Complex.I := by
    simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hvec0, z0Standard_def,
      Complex.ofReal_ofNat]
    calc
      Complex.I * (50 : ℂ) * (1 / (r2 : ℂ) + 1 / (r2 : ℂ)) =
          (50 : ℂ) * ((2 : ℂ) / (r2 : ℂ)) * Complex.I := by ring
      _ = ((50 * r2 : ℝ) : ℂ) * Complex.I := by
          rw [htwo_div]
          push_cast
          ring
  have hα1 : α 1 = -((50 * r2 : ℝ) : ℂ) := by
    simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hvec1, z0Standard_def,
      Complex.ofReal_ofNat]
    calc
      Complex.I * (50 : ℂ) * (Complex.I / (r2 : ℂ) + Complex.I / (r2 : ℂ)) =
          (50 : ℂ) * ((2 : ℂ) / (r2 : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = -((50 * r2 : ℝ) : ℂ) := by
          rw [htwo_div, Complex.I_mul_I]
          push_cast
          ring
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [hα0]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  · rw [hα1]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
  · rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.mpr
      ⟨fun hadj ↦ False.elim ((witnessForestT g).loopless.irrefl 0 hadj), fun _ ↦ ?_⟩,
      Fin.forall_fin_two.mpr
        ⟨fun _ ↦ ?_, fun hadj ↦ False.elim ((witnessForestT g).loopless.irrefl 1 hadj)⟩⟩
    · rw [hα0, hα1]
      have hprod :
          star (((50 * r2 : ℝ) : ℂ) * Complex.I) * (-((50 * r2 : ℝ) : ℂ)) =
            (5000 : ℂ) * Complex.I := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        calc
          ((50 * r2 : ℝ) : ℂ) * -Complex.I * -((50 * r2 : ℝ) : ℂ) =
              (((2500 * r2 ^ 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          _ = (5000 : ℂ) * Complex.I := by rw [hr2_sq]; norm_num
      rw [hprod]
      norm_num
    · rw [hα1, hα0]
      have hprod :
          star (-((50 * r2 : ℝ) : ℂ)) * (((50 * r2 : ℝ) : ℂ) * Complex.I) =
            -(5000 : ℂ) * Complex.I := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        calc
          -((50 * r2 : ℝ) : ℂ) * (((50 * r2 : ℝ) : ℂ) * Complex.I) =
              -(((2500 * r2 ^ 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          _ = -(5000 : ℂ) * Complex.I := by rw [hr2_sq]; norm_num
      rw [hprod]
      norm_num

private lemma witnessForest_Bstep_eq_zero :
    algBDesignForestBStep witnessForestT z0Standard witnessForestHRI witnessForestHIT
      witnessForestW0 = 0 := by
  rw [algBDesignForestBStep_def]
  have hblk :
      ∀ g : Fin 2,
        algBDesign (witnessForestT g) z0Standard
          (normalizeVec (groupColVec (witnessForestHIT *ᵥ witnessForestW0) g))
          (normalizeVec (fun i ↦ star (groupRowVec witnessForestHRI g i))) = 0 := by
    intro g
    have hnc_g := (witnessForest_hnc_w0 g).2.2
    have huniq := algBDesign_unique (by omega : 0 < 2) (tridiagonalGraph_isTree (by omega))
      z0Standard (by rw [witnessForest_ug_eq_hg g]) hnc_g Matrix.isSymm_zero
      (fun _ _ _ _ ↦ rfl)
      (by rw [cayleyScattering_zero, Matrix.one_mulVec, witnessForest_ug_eq_hg g])
    exact huniq.symm
  ext p q
  rw [blockDiagMatrix_apply, Matrix.zero_apply]
  split_ifs
  · rw [hblk p.1]
    rfl
  · rfl

private lemma witnessForest_mrt_eq_w0 :
    mrtPrecoder ((misoChannel witnessForestHRI 1 witnessForestHIT) 0) witnessForestW0 =
      witnessForestW0 := by
  set hEff : Fin 2 → ℂ := (misoChannel witnessForestHRI 1 witnessForestHIT) 0
  have hhEff0 : hEff 0 = 4 := by
    simp only [hEff, misoChannel_def, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, witnessForestHRI_apply, witnessForestHIT_apply]
    norm_num
  have hhEff1 : hEff 1 = 0 := by
    simp only [hEff, misoChannel_def, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, witnessForestHRI_apply, witnessForestHIT_apply]
    norm_num
  have hhEff_norm : vecNormSq hEff = 16 := by
    rw [vecNormSq_def, Fin.sum_univ_two, hhEff0, hhEff1]
    norm_num
  have hsqrt : Real.sqrt (vecNormSq hEff) = 4 := by
    rw [hhEff_norm, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold mrtPrecoder
  split_ifs with hpos
  · rw [hsqrt, funext_iff, Fin.forall_fin_two]
    simp [hhEff0, hhEff1, witnessForestW0]
  · exact False.elim (hpos (by rw [hhEff_norm]; norm_num))

private lemma witnessForest_iter_eq (t : ℕ) :
    algBDesignForestIter witnessForestT z0Standard witnessForestHRI witnessForestHIT
      witnessForestW0 t = (0, witnessForestW0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [algBDesignForestIter_succ, ih]
    unfold algBDesignForestStep
    dsimp only
    rw [witnessForest_Bstep_eq_zero, cayleyScattering_zero, witnessForest_mrt_eq_w0]

/-- Unconditional non-degenerate joint-hypothesis witness for Algorithm 2
(`algBDesignForestIter_monotone_and_tendsto`) with nontrivial multi-group multi-antenna
dimensions $G = 2$, $N_G = 2$, $M = 2$, tridiagonal group trees, $Z_0 = 50\,\Omega$, and
$P_T = 1$. -/
theorem nonvacuous_algBDesignForestIter :
    let T : Fin 2 → SimpleGraph (Fin 2) := fun _ ↦ tridiagonalGraph 2
    ∃ (hRI : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ)
      (HIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) (w0 : Fin 2 → ℂ),
      (∀ g i, hRI 0 (g, i) ≠ 0) ∧
      Function.Injective HIT.mulVec ∧
      (∀ g, (T g).IsTree) ∧
      vecNormSq w0 = 1 ∧
      (∀ t : ℕ, ForestBStepNonCollinear T z0Standard hRI HIT
        (algBDesignForestIter T z0Standard hRI HIT w0 t).2) := by
  refine ⟨witnessForestHRI, witnessForestHIT, witnessForestW0, witnessForestHRI_ne,
    witnessForestHIT_injective, fun _ ↦ tridiagonalGraph_isTree (by omega),
    witnessForestW0_norm, fun t ↦ ?_⟩
  change ForestBStepNonCollinear witnessForestT z0Standard witnessForestHRI witnessForestHIT
    (algBDesignForestIter witnessForestT z0Standard witnessForestHRI witnessForestHIT
      witnessForestW0 t).2
  rw [witnessForest_iter_eq t]
  exact witnessForest_hnc_w0

end ForestOptimization

end Papers.arxiv_2305_05013
