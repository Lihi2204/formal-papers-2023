module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Goyal, Süleyman Yıldız, Peter Benner,
   "Deep Learning for Structure-Preserving Universal Stable Koopman-Inspired Embeddings for
   Nonlinear Canonical Hamiltonian Dynamics", arXiv:2308.13835 (v1),
   https://arxiv.org/abs/2308.13835. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13835.QuarticStability

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Semidefinite Quartic Factorization (Lemma 1) and Hadamard Reduction (Remark 1)

Formalizes Section 3.2, Eqs. `(3.13)`–`(3.15)`, Lemma 1
(`\label{lemma:Q_DSP}`, lines 377–395), and Remark 1 (lines 397–399) of `arXiv:2308.13835v1`:

1. **Positive-semidefinite factorization**: When
   $\mathbf{Q} = \mathbf{V}^\top \mathbf{Q}_1 \mathbf{V} \ge 0$ with
   $\mathbf{Q}_1 = \mathbf{Q}_1^\top > 0 \in \mathbb{R}^{\hat{m} \times \hat{m}}$ and
   $\mathbf{V} \in \mathbb{R}^{\hat{m} \times (2m + 4m^2 + 1)}$ satisfies
   $$\left\|\mathbf{V} \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w
     \end{bmatrix}\right\|_2^2 \ge \mathbf{g}(\mathbf{y})$$
   for a radially unbounded function $\mathbf{g} : \mathbb{R}^{2m} \to \mathbb{R}$, the quartic
   Hamiltonian $\mathbf{H}^{(\mathrm{C})}(\mathbf{y})$ is bounded from below ($\ge 0$),
   radially unbounded ($\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) \ge \sigma_{\min}(\mathbf{Q}_1)
   \mathbf{g}(\mathbf{y})$), Lagrange-stable (every canonical trajectory is uniformly bounded in
   norm for all $t \ge 0$), and bounds $\mathbf{g}(\mathbf{y}(t))$ along canonical trajectories.
2. **Hadamard product relaxation (Remark 1, lines 397–399)**: Replacing the Kronecker self-product
   $\mathbf{y} \otimes \mathbf{y} \in \mathbb{R}^{4m^2}$ with the Hadamard self-product
   $\mathbf{y} \circ \mathbf{y} \in \mathbb{R}^{2m}$ reduces the feature dimension from
   $2m + 4m^2 + 1$ to $4m + 1$ while preserving coercivity, Lagrange trajectory boundedness, and
   the trajectory bounds in both the positive-definite (`remark_1_hadamard_quartic_stable`) and
   positive-semidefinite factored (`remark_1_hadamard_semidefinite_stable`) regimes.

## Main declarations

* `Papers.arxiv_2308_13835.posSemidef_transpose_mul_posDef_mul`: proof that
  $\mathbf{V}^\top \mathbf{Q}_1 \mathbf{V}$ is positive semidefinite whenever $\mathbf{Q}_1$ is
  positive definite.
* `Papers.arxiv_2308_13835.lemma_1_lower_bound`,
  `Papers.arxiv_2308_13835.lemma_1_bddBelow`,
  `Papers.arxiv_2308_13835.lemma_1_radiallyUnbounded`,
  `Papers.arxiv_2308_13835.lemma_1_semidefinite_quartic_stable`,
  `Papers.arxiv_2308_13835.lemma_1_trajectory_bound`: full formalization of Lemma 1.
* `Papers.arxiv_2308_13835.hadamardSelf`,
  `Papers.arxiv_2308_13835.hadamardQuarticAugmentedVector`,
  `Papers.arxiv_2308_13835.sosHadamardQuarticHamiltonian`,
  `Papers.arxiv_2308_13835.remark_1_hadamard_quartic_stable`,
  `Papers.arxiv_2308_13835.remark_1_hadamard_semidefinite_stable`: formalization of Remark 1's
  Hadamard-product sum-of-squares quartic Hamiltonian in both positive-definite and factored
  semidefinite regimes.

## Source correspondence

* `Canconical_Hamiltonian_Lifting_Stable.tex`, Section 3.2:
  - Eqs. `(3.13)`–`(3.15)` and
    Lemma 1 (`\label{lemma:Q_DSP}`, lines 377–395) -> `posSemidef_transpose_mul_posDef_mul`,
    `lemma_1_lower_bound`, `lemma_1_bddBelow`, `lemma_1_radiallyUnbounded`,
    `lemma_1_semidefinite_quartic_stable`, `lemma_1_trajectory_bound`
  - Remark 1 (lines 397–399) -> `hadamardSelf`, `hadamardQuarticAugmentedVector`,
    `sosHadamardQuarticHamiltonian`, `remark_1_hadamard_quartic_stable`,
    `remark_1_hadamard_semidefinite_stable`

## Formalization Notes

* In the proof of Lemma 1 (`Canconical_Hamiltonian_Lifting_Stable.tex:392`), the display line
  writes `= \sigma_{\min}(\bQ_1)\bg(\by)` instead of `\geq \sigma_{\min}(\bQ_1)\bg(\by)` when
  substituting the inequality hypothesis `\|V [\by; \by \otimes \by; w]\|_2^2 \geq \bg(\by)`.
  The inequality $\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) \ge \sigma_{\min}(\mathbf{Q}_1)
  \mathbf{g}(\mathbf{y})$ holds and yields radial unboundedness (`lemma_1_lower_bound`).
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_13835

/-! ### 1. Positive-Semidefinite Quartic Factorization (Lemma 1) -/

section Lemma1

private lemma quadForm_transpose_mul_self {k r : ℕ}
    (V : Matrix (Fin r) (Fin k) ℝ) (Q₁ : Matrix (Fin r) (Fin r) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ ((Vᵀ * Q₁ * V) *ᵥ x) = (V *ᵥ x) ⬝ᵥ (Q₁ *ᵥ (V *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Any congruence $\mathbf{V}^\top \mathbf{Q}_1 \mathbf{V}$ of a positive-definite real matrix
$\mathbf{Q}_1$ is positive semidefinite. -/
theorem posSemidef_transpose_mul_posDef_mul {k r : ℕ}
    (V : Matrix (Fin r) (Fin k) ℝ) {Q₁ : Matrix (Fin r) (Fin r) ℝ} (hQ₁ : Q₁.PosDef) :
    (Vᵀ * Q₁ * V).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsymm : Q₁ᵀ = Q₁ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ₁.isHermitian
    rw [hsymm, Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [quadForm_transpose_mul_self]
    have hnonneg := hQ₁.posSemidef.re_dotProduct_nonneg (V *ᵥ x)
    simpa using hnonneg

/-- Core spectral lower bound of Lemma 1: for
$\mathbf{Q} = \mathbf{V}^\top \mathbf{Q}_1 \mathbf{V}$ with $\mathbf{Q}_1 > 0$ and
$\|\mathbf{V}[\mathbf{y}; \mathbf{y} \otimes \mathbf{y}; w]\|_2^2 \ge \mathbf{g}(\mathbf{y})$,
we have
$$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) \ge
  \sigma_{\min}(\mathbf{Q}_1) \left\|\mathbf{V}
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w \end{bmatrix}\right\|_2^2
  \ge \sigma_{\min}(\mathbf{Q}_1) \mathbf{g}(\mathbf{y}).$$ -/
theorem lemma_1_lower_bound {m mhat : ℕ} [NeZero mhat]
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V)
    (w : ℝ) {g : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ}
    (hg_le : ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      g y ≤ ‖V.toEuclideanLin (quarticAugmentedVector y w)‖ ^ 2)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    Q₁.singularValue (mhat - 1) * g y ≤ sosQuarticHamiltonian Q w y := by
  have hsv_pos : 0 < Q₁.singularValue (mhat - 1) := min_singularValue_pos_of_posDef hQ₁
  let z := quarticAugmentedVector y w
  let Vz := V.toEuclideanLin z
  have hquad_eq : sosQuarticHamiltonian Q w y = Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) := by
    rw [sosQuarticHamiltonian_def, hQ_eq]
    exact quadForm_transpose_mul_self V Q₁ z.ofLp
  have hsv_bound : Q₁.singularValue (mhat - 1) * ‖Vz‖ ^ 2 ≤ Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) :=
    min_singularValue_mul_norm_sq_le_quadForm hQ₁ Vz
  calc Q₁.singularValue (mhat - 1) * g y
    _ ≤ Q₁.singularValue (mhat - 1) * ‖Vz‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hg_le y) hsv_pos.le
    _ ≤ Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) := hsv_bound
    _ = sosQuarticHamiltonian Q w y := hquad_eq.symm

/-- Lower boundedness ($\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) \ge 0$) in Lemma 1 for all
$\hat{m} \in \mathbb{N}$. -/
theorem lemma_1_bddBelow {m mhat : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V) (w : ℝ) :
    BddBelow (Set.range (sosQuarticHamiltonian Q w)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [sosQuarticHamiltonian_def, hQ_eq]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp
    (posSemidef_transpose_mul_posDef_mul V hQ₁)
  simpa using hpsd.2 (quarticAugmentedVector y w).ofLp

/-- Radial unboundedness in Lemma 1: if $\mathbf{g}$ is radially
unbounded and
$\|\mathbf{V}[\mathbf{y}; \mathbf{y} \otimes \mathbf{y}; w]\|_2^2 \ge \mathbf{g}(\mathbf{y})$,
then $\mathbf{H}^{(\mathrm{C})}$ is radially unbounded for all $\hat{m} \in \mathbb{N}$. -/
theorem lemma_1_radiallyUnbounded {m mhat : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V)
    (w : ℝ) {g : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ}
    (hg_rad : ODE.IsRadiallyUnbounded g)
    (hg_le : ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      g y ≤ ‖V.toEuclideanLin (quarticAugmentedVector y w)‖ ^ 2) :
    ODE.IsRadiallyUnbounded (sosQuarticHamiltonian Q w) := by
  cases mhat with
  | zero =>
    rw [ODE.isRadiallyUnbounded_iff] at hg_rad ⊢
    intro R
    cases m with
    | zero =>
      refine ⟨1, by positivity, fun y hy ↦ ?_⟩
      have hzero : ‖y‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        simp
      linarith
    | succ m' =>
      obtain ⟨r, hr_pos, hr⟩ := hg_rad 1
      let y₀ : EuclideanSpace ℝ (Fin (m' + 1) ⊕ Fin (m' + 1)) :=
        WithLp.toLp 2 (Sum.elim (fun i ↦ if i = 0 then r else 0) (fun _ ↦ 0))
      have hnorm_y₀ : ‖y₀‖ = r := by
        rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
        simp only [y₀, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs,
          ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const_zero, add_zero]
        exact Real.sqrt_sq hr_pos.le
      have hgt : 1 ≤ g y₀ := hr y₀ (by linarith)
      have hle0 : g y₀ ≤ 0 := by
        have h := hg_le y₀
        have hv0 : ‖V.toEuclideanLin (quarticAugmentedVector y₀ w)‖ = 0 := by
          rw [EuclideanSpace.norm_eq]
          simp
        rw [hv0] at h
        linarith
      linarith
  | succ k =>
    rw [ODE.isRadiallyUnbounded_iff] at hg_rad ⊢
    intro R
    have hsv_pos : 0 < Q₁.singularValue (k + 1 - 1) := min_singularValue_pos_of_posDef hQ₁
    obtain ⟨r, hr_pos, hr⟩ := hg_rad (R / Q₁.singularValue (k + 1 - 1))
    refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
    have hgy : R / Q₁.singularValue (k + 1 - 1) ≤ g y := hr y hy
    have hR_le : R ≤ Q₁.singularValue (k + 1 - 1) * g y :=
      (div_le_iff₀' hsv_pos).mp hgy
    exact hR_le.trans (lemma_1_lower_bound hQ₁ hQ_eq w hg_le y)

/-- **Lemma 1**: Under the positive-semidefinite factorization
$\mathbf{Q} = \mathbf{V}^\top \mathbf{Q}_1 \mathbf{V}$ with $\mathbf{Q}_1 = \mathbf{Q}_1^\top > 0$
and radially unbounded lower bound $\mathbf{g}(\mathbf{y}) \le \|\mathbf{V}[\mathbf{y};
\mathbf{y} \otimes \mathbf{y}; w]\|_2^2$, the Hamiltonian $\mathbf{H}^{(\mathrm{C})}$ is
coercive (bounded from below and radially unbounded) and Lagrange-stable (all canonical
trajectories are uniformly bounded in norm for all $t \ge 0$). -/
theorem lemma_1_semidefinite_quartic_stable {m mhat : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V)
    (w : ℝ) {g : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ}
    (hg_rad : ODE.IsRadiallyUnbounded g)
    (hg_le : ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      g y ≤ ‖V.toEuclideanLin (quarticAugmentedVector y w)‖ ^ 2) :
    IsCoerciveHamiltonian (sosQuarticHamiltonian Q w) ∧
      IsLagrangeStableHamiltonian (sosQuarticHamiltonian Q w) :=
  ⟨⟨lemma_1_bddBelow hQ₁ hQ_eq w, lemma_1_radiallyUnbounded hQ₁ hQ_eq w hg_rad hg_le⟩,
    isLagrangeStableHamiltonian_of_radiallyUnbounded
      (lemma_1_radiallyUnbounded hQ₁ hQ_eq w hg_rad hg_le)⟩

/-- Trajectory bound along canonical Hamiltonian trajectories under Lemma 1:
$\mathbf{g}(\mathbf{y}(t)) \le
  \mathbf{H}^{(\mathrm{C})}(\mathbf{y}_0) / \sigma_{\min}(\mathbf{Q}_1)$
for all $t \ge 0$. -/
theorem lemma_1_trajectory_bound {m mhat : ℕ} [NeZero mhat]
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V)
    (w : ℝ) {g : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ}
    (hg_le : ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      g y ≤ ‖V.toEuclideanLin (quarticAugmentedVector y w)‖ ^ 2)
    {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hy : IsCanonicalHamiltonianTrajectory (sosQuarticHamiltonian Q w) y₀ y)
    {t : ℝ} (ht : 0 ≤ t) :
    g (y t) ≤ sosQuarticHamiltonian Q w y₀ / Q₁.singularValue (mhat - 1) := by
  have hsv_pos : 0 < Q₁.singularValue (mhat - 1) := min_singularValue_pos_of_posDef hQ₁
  have hcons := energy_const_along_canonical_trajectory hy ht
  have hlow := lemma_1_lower_bound hQ₁ hQ_eq w hg_le (y t)
  rw [hcons] at hlow
  exact (le_div_iff₀' hsv_pos).mpr hlow

end Lemma1

/-! ### 2. Hadamard-Product Quartic Parameterization (Remark 1, lines 397–399) -/

section Remark1Hadamard

/-- The Hadamard (componentwise) self-product $\mathbf{y} \circ \mathbf{y} \in \mathbb{R}^{2m}$
of $\mathbf{y} \in \mathbb{R}^{2m}$ from Remark 1 (`Canconical_Hamiltonian_Lifting_Stable.tex:398`).
-/
noncomputable def hadamardSelf {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  WithLp.toLp 2 (fun i ↦ y.ofLp i * y.ofLp i)

/-- Definitional expansion of `hadamardSelf`. -/
theorem hadamardSelf_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    hadamardSelf y = WithLp.toLp 2 (fun i ↦ y.ofLp i * y.ofLp i) :=
  rfl

/-- Coordinate evaluation of `hadamardSelf`. -/
@[simp]
theorem hadamardSelf_apply {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (i : Fin m ⊕ Fin m) :
    (hadamardSelf y).ofLp i = y.ofLp i * y.ofLp i := by
  rw [hadamardSelf_def, WithLp.ofLp_toLp]

/-- Explicit computable equivalence indexing the linear coordinates $\mathbf{y} \in \mathbb{R}^{2m}$
followed by the Hadamard-square coordinates $\mathbf{y} \circ \mathbf{y} \in \mathbb{R}^{2m}$
in `hadamardQuarticAugmentedVector`. -/
def hadamardFeatureEquiv (m : ℕ) :
    Fin (4 * m) ≃ (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) :=
  have h4 : 4 * m = 2 * m + 2 * m := by omega
  (finCongr h4).trans
    (finSumFinEquiv.symm.trans ((finTwoMulEquivSum m).sumCongr (finTwoMulEquivSum m)))

/-- Definitional expansion of `hadamardFeatureEquiv`. -/
theorem hadamardFeatureEquiv_def (m : ℕ) :
    hadamardFeatureEquiv m =
      (finCongr (by omega : 4 * m = 2 * m + 2 * m)).trans
        (finSumFinEquiv.symm.trans ((finTwoMulEquivSum m).sumCongr (finTwoMulEquivSum m))) :=
  rfl

/-- Reduced augmented feature vector $[\mathbf{y}; \mathbf{y} \circ \mathbf{y}; w] \in
\mathbb{R}^{4m + 1}$ replacing $\mathbf{y} \otimes \mathbf{y} \in \mathbb{R}^{4m^2}$ with
$\mathbf{y} \circ \mathbf{y} \in \mathbb{R}^{2m}$ (Remark 1). -/
noncomputable def hadamardQuarticAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    EuclideanSpace ℝ (Fin (4 * m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (4 * m) ↦
    Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
      (hadamardFeatureEquiv m i)))

/-- Definitional expansion of `hadamardQuarticAugmentedVector`. -/
theorem hadamardQuarticAugmentedVector_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    hadamardQuarticAugmentedVector y w =
      WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (4 * m) ↦
        Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
          (hadamardFeatureEquiv m i))) :=
  rfl

/-- Evaluation of `hadamardQuarticAugmentedVector y w` on the first `4 * m` entries. -/
@[simp]
theorem hadamardQuarticAugmentedVector_castSucc {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) (i : Fin (4 * m)) :
    (hadamardQuarticAugmentedVector y w).ofLp i.castSucc =
      Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
        (hadamardFeatureEquiv m i) := by
  rw [hadamardQuarticAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_castSucc]

/-- Evaluation of `hadamardQuarticAugmentedVector y w` on the last entry. -/
@[simp]
theorem hadamardQuarticAugmentedVector_last {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    (hadamardQuarticAugmentedVector y w).ofLp (Fin.last (4 * m)) = w := by
  rw [hadamardQuarticAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_last]

/-- Pythagorean norm-squared identity
$\|[\mathbf{y}; \mathbf{y} \circ \mathbf{y}; w]\|_2^2 =
\|\mathbf{y}\|_2^2 + \|\mathbf{y} \circ \mathbf{y}\|_2^2 + w^2$. -/
theorem norm_sq_hadamardQuarticAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    ‖hadamardQuarticAugmentedVector y w‖ ^ 2 = ‖y‖ ^ 2 + ‖hadamardSelf y‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [hadamardQuarticAugmentedVector_castSucc, hadamardQuarticAugmentedVector_last,
    Real.norm_eq_abs, sq_abs]
  have hsum :
      ∑ i : Fin (4 * m),
        (Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
          (hadamardFeatureEquiv m i)) ^ 2 =
      ‖y‖ ^ 2 + ‖hadamardSelf y‖ ^ 2 := by
    rw [Equiv.sum_comp (hadamardFeatureEquiv m)
      (fun z ↦ (Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u) z) ^ 2),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  rw [hsum]

/-- Hadamard sum-of-squares quartic Hamiltonian
$$\mathbf{H}^{(\mathrm{C})}_{\circ}(\mathbf{y}) =
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \circ \mathbf{y} \\ w \end{bmatrix}^\top
  \mathbf{Q}
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \circ \mathbf{y} \\ w \end{bmatrix}$$
from Remark 1 (`Canconical_Hamiltonian_Lifting_Stable.tex:398`). -/
noncomputable def sosHadamardQuarticHamiltonian {m : ℕ}
    (Q : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ)
    (w : ℝ) (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (hadamardQuarticAugmentedVector y w).ofLp ⬝ᵥ
    (Q *ᵥ (hadamardQuarticAugmentedVector y w).ofLp)

/-- Definitional expansion of `sosHadamardQuarticHamiltonian`. -/
theorem sosHadamardQuarticHamiltonian_def {m : ℕ}
    (Q : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ)
    (w : ℝ) (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    sosHadamardQuarticHamiltonian Q w y =
      (hadamardQuarticAugmentedVector y w).ofLp ⬝ᵥ
        (Q *ᵥ (hadamardQuarticAugmentedVector y w).ofLp) :=
  rfl

/-- **Remark 1 stability theorem (positive-definite case, Theorem 2 analog)**: For
$\mathbf{Q} = \mathbf{Q}^\top > 0 \in \mathbb{R}^{(4m+1) \times (4m+1)}$, the Hadamard
sum-of-squares quartic Hamiltonian $\mathbf{H}^{(\mathrm{C})}_{\circ}$ is coercive,
Lagrange-stable, and bounds $\|\mathbf{y}(t)\|_2^2 + \|\mathbf{y}(t) \circ \mathbf{y}(t)\|_2^2$
along every canonical Hamiltonian trajectory. -/
theorem remark_1_hadamard_quartic_stable {m : ℕ}
    {Q : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ) :
    IsCoerciveHamiltonian (sosHadamardQuarticHamiltonian Q w) ∧
      IsLagrangeStableHamiltonian (sosHadamardQuarticHamiltonian Q w) ∧
      ∀ {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
        {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)},
        IsCanonicalHamiltonianTrajectory (sosHadamardQuarticHamiltonian Q w) y₀ y →
        ∀ t : ℝ, 0 ≤ t →
          ‖y t‖ ^ 2 + ‖hadamardSelf (y t)‖ ^ 2 ≤
            sosHadamardQuarticHamiltonian Q w y₀ / Q.singularValue (4 * m) := by
  have hsv_pos : 0 < Q.singularValue (4 * m) := by
    simpa using min_singularValue_pos_of_posDef hQ
  have hlower : ∀ u : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      Q.singularValue (4 * m) * (‖u‖ ^ 2 + ‖hadamardSelf u‖ ^ 2) ≤
        sosHadamardQuarticHamiltonian Q w u := by
    intro u
    rw [sosHadamardQuarticHamiltonian_def]
    have hq : Q.singularValue (4 * m) * ‖hadamardQuarticAugmentedVector u w‖ ^ 2 ≤
        (hadamardQuarticAugmentedVector u w).ofLp ⬝ᵥ
          (Q *ᵥ (hadamardQuarticAugmentedVector u w).ofLp) := by
      simpa using min_singularValue_mul_norm_sq_le_quadForm hQ
        (hadamardQuarticAugmentedVector u w)
    have hnsq : ‖u‖ ^ 2 + ‖hadamardSelf u‖ ^ 2 ≤ ‖hadamardQuarticAugmentedVector u w‖ ^ 2 := by
      rw [norm_sq_hadamardQuarticAugmentedVector]
      linarith [sq_nonneg w]
    exact (mul_le_mul_of_nonneg_left hnsq hsv_pos.le).trans hq
  have hrad : ODE.IsRadiallyUnbounded (sosHadamardQuarticHamiltonian Q w) := by
    rw [ODE.isRadiallyUnbounded_iff]
    intro R
    set B : ℝ := max R 0 / Q.singularValue (4 * m)
    have hB_nonneg : 0 ≤ B := by positivity
    refine ⟨Real.sqrt B + 1, by positivity, fun u hu ↦ ?_⟩
    have hsqrt_le : Real.sqrt B ≤ ‖u‖ := by linarith
    have hB_le_sq : B ≤ ‖u‖ ^ 2 := by
      calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_nonneg).symm
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hR_le : R ≤ Q.singularValue (4 * m) * (‖u‖ ^ 2 + ‖hadamardSelf u‖ ^ 2) := by
      calc R ≤ max R 0 := le_max_left R 0
        _ = Q.singularValue (4 * m) * B := by
            dsimp [B]
            field_simp [hsv_pos.ne']
        _ ≤ Q.singularValue (4 * m) * (‖u‖ ^ 2 + ‖hadamardSelf u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖hadamardSelf u‖]) hsv_pos.le
    exact hR_le.trans (hlower u)
  refine ⟨⟨⟨0, ?_⟩, hrad⟩, isLagrangeStableHamiltonian_of_radiallyUnbounded hrad,
    fun {y₀ y} hy t ht ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hnonneg : 0 ≤ Q.singularValue (4 * m) * (‖u‖ ^ 2 + ‖hadamardSelf u‖ ^ 2) := by
      positivity
    linarith [hlower u]
  · have hcons := energy_const_along_canonical_trajectory hy ht
    have hlow := hlower (y t)
    rw [hcons] at hlow
    exact (le_div_iff₀' hsv_pos).mpr hlow

/-- **Remark 1 stability theorem (positive-semidefinite factored case, Lemma 1 analog)**:
For $\mathbf{Q} = \mathbf{V}^\top \mathbf{Q}_1 \mathbf{V}$ with
$\mathbf{Q}_1 = \mathbf{Q}_1^\top > 0 \in \mathbb{R}^{\hat{m} \times \hat{m}}$ and
$\|\mathbf{V}[\mathbf{y}; \mathbf{y} \circ \mathbf{y}; w]\|_2^2 \ge \mathbf{g}(\mathbf{y})$
with $\mathbf{g}$ radially unbounded, $\mathbf{H}^{(\mathrm{C})}_{\circ}$ is coercive,
Lagrange-stable, and satisfies
$\mathbf{g}(\mathbf{y}(t)) \le \mathbf{H}^{(\mathrm{C})}_{\circ}(\mathbf{y}_0) /
\sigma_{\min}(\mathbf{Q}_1)$ along canonical trajectories. -/
theorem remark_1_hadamard_semidefinite_stable {m mhat : ℕ} [NeZero mhat]
    {Q : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ}
    {V : Matrix (Fin mhat) (Fin (4 * m + 1)) ℝ}
    {Q₁ : Matrix (Fin mhat) (Fin mhat) ℝ}
    (hQ₁ : Q₁.PosDef) (hQ_eq : Q = Vᵀ * Q₁ * V)
    (w : ℝ) {g : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ}
    (hg_rad : ODE.IsRadiallyUnbounded g)
    (hg_le : ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      g y ≤ ‖V.toEuclideanLin (hadamardQuarticAugmentedVector y w)‖ ^ 2) :
    IsCoerciveHamiltonian (sosHadamardQuarticHamiltonian Q w) ∧
      IsLagrangeStableHamiltonian (sosHadamardQuarticHamiltonian Q w) ∧
      ∀ {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
        {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)},
        IsCanonicalHamiltonianTrajectory (sosHadamardQuarticHamiltonian Q w) y₀ y →
        ∀ t : ℝ, 0 ≤ t →
          g (y t) ≤ sosHadamardQuarticHamiltonian Q w y₀ / Q₁.singularValue (mhat - 1) := by
  have hsv_pos : 0 < Q₁.singularValue (mhat - 1) := min_singularValue_pos_of_posDef hQ₁
  have hlower : ∀ u : EuclideanSpace ℝ (Fin m ⊕ Fin m),
      Q₁.singularValue (mhat - 1) * g u ≤ sosHadamardQuarticHamiltonian Q w u := by
    intro u
    let z := hadamardQuarticAugmentedVector u w
    let Vz := V.toEuclideanLin z
    have hquad_eq : sosHadamardQuarticHamiltonian Q w u = Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) := by
      rw [sosHadamardQuarticHamiltonian_def, hQ_eq]
      exact quadForm_transpose_mul_self V Q₁ z.ofLp
    have hsv_bound : Q₁.singularValue (mhat - 1) * ‖Vz‖ ^ 2 ≤ Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) :=
      min_singularValue_mul_norm_sq_le_quadForm hQ₁ Vz
    calc Q₁.singularValue (mhat - 1) * g u
      _ ≤ Q₁.singularValue (mhat - 1) * ‖Vz‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hg_le u) hsv_pos.le
      _ ≤ Vz.ofLp ⬝ᵥ (Q₁ *ᵥ Vz.ofLp) := hsv_bound
      _ = sosHadamardQuarticHamiltonian Q w u := hquad_eq.symm
  have hrad : ODE.IsRadiallyUnbounded (sosHadamardQuarticHamiltonian Q w) := by
    rw [ODE.isRadiallyUnbounded_iff] at hg_rad ⊢
    intro R
    obtain ⟨r, hr_pos, hr⟩ := hg_rad (R / Q₁.singularValue (mhat - 1))
    refine ⟨r, hr_pos, fun u hu ↦ ?_⟩
    have hR_le : R ≤ Q₁.singularValue (mhat - 1) * g u :=
      (div_le_iff₀' hsv_pos).mp (hr u hu)
    exact hR_le.trans (hlower u)
  refine ⟨⟨⟨0, ?_⟩, hrad⟩, isLagrangeStableHamiltonian_of_radiallyUnbounded hrad,
    fun {y₀ y} hy t ht ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [sosHadamardQuarticHamiltonian_def, hQ_eq]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec).mp
      (posSemidef_transpose_mul_posDef_mul V hQ₁)
    simpa using hpsd.2 (hadamardQuarticAugmentedVector u w).ofLp
  · have hcons := energy_const_along_canonical_trajectory hy ht
    have hlow := hlower (y t)
    rw [hcons] at hlow
    exact (le_div_iff₀' hsv_pos).mpr hlow

end Remark1Hadamard

end Papers.arxiv_2308_13835
