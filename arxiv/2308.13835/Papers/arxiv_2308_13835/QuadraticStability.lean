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

public import Papers.arxiv_2308_13835.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of Sum-of-Squares Quadratic Hamiltonians (Theorem 1)

Formalizes Section 3.1, Theorem 1
(`\label{thm:stable_ham_linear}`, lines 294–327) of `arXiv:2308.13835v1`:

For a quadratic Hamiltonian
$$\mathbf{H}^{(\mathrm{L})}(\mathbf{y}) = \mathbf{y}^\top \mathbf{A} \mathbf{y} +
  \mathbf{y}^\top \mathbf{b} + \mathbf{c}$$
parameterized in sum-of-squares form
$$\mathbf{H}^{(\mathrm{L})}(\mathbf{y}) =
  \begin{bmatrix} \mathbf{y} \\ w \end{bmatrix}^\top \mathbf{Q}
  \begin{bmatrix} \mathbf{y} \\ w \end{bmatrix}$$
with a scalar constant $w \in \mathbb{R}$ and symmetric positive-definite
$\mathbf{Q} = \mathbf{Q}^\top > 0 \in \mathbb{R}^{(2m+1) \times (2m+1)}$:
1. **(a)** $\mathbf{H}^{(\mathrm{L})}$ is bounded from below (specifically $\ge 0$);
2. **(b)** $\mathbf{H}^{(\mathrm{L})}$ is radially unbounded, i.e.,
   $\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{L})}(\mathbf{y}) = +\infty$;
3. **(c)** Along any canonical Hamiltonian trajectory $\mathbf{y}(t)$ solving
   $\dot{\mathbf{y}}(t) =
     \mathbf{J}_{2m}\nabla_{\mathbf{y}} \mathbf{H}^{(\mathrm{L})}(\mathbf{y}(t))$
   with initial state $\mathbf{y}(0) = \mathbf{y}_0$,
   $$\|\mathbf{y}(t)\|_2^2 \le
     \frac{\mathbf{H}^{(\mathrm{L})}(\mathbf{y}_0)}{\sigma_{\min}(\mathbf{Q})}
     \quad \forall t \ge 0.$$

## Main declarations

* `Papers.arxiv_2308_13835.quadAugmentedVector`: the augmented state vector
  $[\mathbf{y}; w] \in \mathbb{R}^{2m+1}$.
* `Papers.arxiv_2308_13835.quadraticHamiltonian`,
  `Papers.arxiv_2308_13835.sosQuadraticHamiltonian`: general quadratic Hamiltonian and its
  sum-of-squares matrix parameterization.
* `Papers.arxiv_2308_13835.sosQuadraticHamiltonian_eq_quadraticHamiltonian`: algebraic expansion
  of $[\mathbf{y}; w]^\top \mathbf{Q} [\mathbf{y}; w]$ into
  $\mathbf{y}^\top \mathbf{A} \mathbf{y} + \mathbf{y}^\top \mathbf{b} + \mathbf{c}$.
* `Papers.arxiv_2308_13835.theorem_1a_bddBelow`,
  `Papers.arxiv_2308_13835.theorem_1b_radiallyUnbounded`,
  `Papers.arxiv_2308_13835.theorem_1c_trajectory_norm_sq_bound`,
  `Papers.arxiv_2308_13835.theorem_1_stable_ham_linear`: parts (a), (b), (c), and the full
  combined statement of Theorem 1.

## Source correspondence

* `Canconical_Hamiltonian_Lifting_Stable.tex`, Section 3.1:
  - Eq. `(3.8)` -> `IsCanonicalHamiltonianTrajectory H y₀ y`
  - Theorem 1 (`\label{thm:stable_ham_linear}`, lines 294–327) ->
    `quadAugmentedVector`, `quadraticHamiltonian`, `sosQuadraticHamiltonian`,
    `sosQuadraticHamiltonian_eq_quadraticHamiltonian`, `theorem_1a_bddBelow`,
    `theorem_1b_radiallyUnbounded`, `theorem_1c_trajectory_norm_sq_bound`,
    `theorem_1_stable_ham_linear`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_13835

/-! ### 1. Augmented Vector $[\mathbf{y}; w]$ and Quadratic Hamiltonians -/

section Definitions

/-- Canonical equivalence `Fin (2 * m) ≃ Fin m ⊕ Fin m`. -/
def finTwoMulEquivSum (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (finCongr (two_mul m)).trans finSumFinEquiv.symm

/-- Definitional expansion of `finTwoMulEquivSum`. -/
theorem finTwoMulEquivSum_def (m : ℕ) :
    finTwoMulEquivSum m = (finCongr (two_mul m)).trans finSumFinEquiv.symm := rfl

/-- The augmented vector $[\mathbf{y}; w] \in \mathbb{R}^{2m+1}$ formed by appending a scalar
$w \in \mathbb{R}$ to $\mathbf{y} \in \mathbb{R}^{2m}$. -/
noncomputable def quadAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (2 * m) ↦ y.ofLp (finTwoMulEquivSum m i)))

/-- Definitional expansion of `quadAugmentedVector`. -/
theorem quadAugmentedVector_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    quadAugmentedVector y w =
      WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (2 * m) ↦ y.ofLp (finTwoMulEquivSum m i))) :=
  rfl

/-- Evaluation of `quadAugmentedVector y w` on the first `2 * m` coordinates. -/
@[simp]
theorem quadAugmentedVector_castSucc {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) (i : Fin (2 * m)) :
    (quadAugmentedVector y w).ofLp i.castSucc = y.ofLp (finTwoMulEquivSum m i) := by
  rw [quadAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_castSucc]

/-- Evaluation of `quadAugmentedVector y w` on the last coordinate. -/
@[simp]
theorem quadAugmentedVector_last {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    (quadAugmentedVector y w).ofLp (Fin.last (2 * m)) = w := by
  rw [quadAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_last]

/-- Pythagorean norm identity `‖[y; w]‖₂² = ‖y‖₂² + w²`. -/
theorem norm_sq_quadAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    ‖quadAugmentedVector y w‖ ^ 2 = ‖y‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [quadAugmentedVector_castSucc, quadAugmentedVector_last, Real.norm_eq_abs, sq_abs]
  congr 1
  exact Equiv.sum_comp (finTwoMulEquivSum m) (fun x ↦ y.ofLp x ^ 2)

/-- General quadratic Hamiltonian
$\mathbf{H}^{(\mathrm{L})}(\mathbf{y}) = \mathbf{y}^\top \mathbf{A} \mathbf{y} +
\mathbf{y}^\top \mathbf{b} + \mathbf{c}$ on $\mathbb{R}^{2m}$. -/
def quadraticHamiltonian {m : ℕ}
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (b : Fin m ⊕ Fin m → ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) + y.ofLp ⬝ᵥ b + c

/-- Definitional expansion of `quadraticHamiltonian`. -/
theorem quadraticHamiltonian_def {m : ℕ}
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (b : Fin m ⊕ Fin m → ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    quadraticHamiltonian A b c y = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) + y.ofLp ⬝ᵥ b + c :=
  rfl

/-- Sum-of-squares quadratic Hamiltonian
$\mathbf{H}^{(\mathrm{L})}(\mathbf{y}) =
\begin{bmatrix} \mathbf{y} \\ w \end{bmatrix}^\top \mathbf{Q}
\begin{bmatrix} \mathbf{y} \\ w \end{bmatrix}$ from Theorem 1. -/
noncomputable def sosQuadraticHamiltonian {m : ℕ}
    (Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (quadAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quadAugmentedVector y w).ofLp)

/-- Definitional expansion of `sosQuadraticHamiltonian`. -/
theorem sosQuadraticHamiltonian_def {m : ℕ}
    (Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    sosQuadraticHamiltonian Q w y =
      (quadAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quadAugmentedVector y w).ofLp) :=
  rfl

/-- Every symmetric sum-of-squares quadratic form $[\mathbf{y}; w]^\top \mathbf{Q} [\mathbf{y}; w]$
expands explicitly as $\mathbf{y}^\top \mathbf{A} \mathbf{y} + \mathbf{y}^\top \mathbf{b} +
\mathbf{c}$. -/
theorem sosQuadraticHamiltonian_eq_quadraticHamiltonian {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQsymm : Q.IsSymm) (w : ℝ) :
    ∃ (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (b : Fin m ⊕ Fin m → ℝ) (c : ℝ),
      ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
        sosQuadraticHamiltonian Q w y = quadraticHamiltonian A b c y := by
  let idx : (Fin m ⊕ Fin m) ≃ Fin (2 * m) := (finTwoMulEquivSum m).symm
  refine ⟨Matrix.of fun u v ↦ Q (idx u).castSucc (idx v).castSucc,
    fun u ↦ 2 * w * Q (idx u).castSucc (Fin.last (2 * m)),
    w ^ 2 * Q (Fin.last (2 * m)) (Fin.last (2 * m)), fun y ↦ ?_⟩
  rw [sosQuadraticHamiltonian_def, quadraticHamiltonian_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, quadAugmentedVector_castSucc,
    quadAugmentedVector_last, Matrix.of_apply]
  have hsum_cast : ∀ (f : Fin (2 * m) → ℝ),
      ∑ i : Fin (2 * m), f i = ∑ u : Fin m ⊕ Fin m, f (idx u) := by
    intro f
    have he : ∀ i : Fin (2 * m), idx (finTwoMulEquivSum m i) = i := fun i ↦ idx.apply_symm_apply i
    calc ∑ i : Fin (2 * m), f i
      _ = ∑ i : Fin (2 * m), f (idx (finTwoMulEquivSum m i)) := by simp_rw [he]
      _ = ∑ u : Fin m ⊕ Fin m, f (idx u) :=
          Equiv.sum_comp (finTwoMulEquivSum m) (fun u ↦ f (idx u))
  have hy_idx : ∀ u : Fin m ⊕ Fin m, y.ofLp (finTwoMulEquivSum m (idx u)) = y.ofLp u := by
    intro u
    exact congrArg y.ofLp (idx.symm_apply_apply u)
  simp_rw [hsum_cast, hy_idx]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hsymm_entry : ∀ u : Fin m ⊕ Fin m,
      Q (Fin.last (2 * m)) (idx u).castSucc = Q (idx u).castSucc (Fin.last (2 * m)) := by
    intro u
    exact congrFun (congrFun hQsymm (idx u).castSucc) (Fin.last (2 * m))
  have hsum_eq :
      (∑ u : Fin m ⊕ Fin m, y.ofLp u * (Q (idx u).castSucc (Fin.last (2 * m)) * w)) +
        (∑ u : Fin m ⊕ Fin m, w * (Q (Fin.last (2 * m)) (idx u).castSucc * y.ofLp u)) =
      ∑ u : Fin m ⊕ Fin m, y.ofLp u * (2 * w * Q (idx u).castSucc (Fin.last (2 * m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsymm_entry u]
    ring
  linarith

end Definitions

/-! ### 2. Proof of Theorem 1 -/

section Theorem1

/-- **Theorem 1(a)**: For $\mathbf{Q} = \mathbf{Q}^\top > 0$,
$\mathbf{H}^{(\mathrm{L})}(\mathbf{y}) \ge 0$ for all $\mathbf{y} \in \mathbb{R}^{2m}$, so
$\mathbf{H}^{(\mathrm{L})}$ is bounded from below. -/
theorem theorem_1a_bddBelow {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ) :
    BddBelow (Set.range (sosQuadraticHamiltonian Q w)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [sosQuadraticHamiltonian_def]
  have hsv : 0 ≤ Q.singularValue (2 * m) := Matrix.singularValue_nonneg Q (2 * m)
  have hbound : Q.singularValue (2 * m) * ‖quadAugmentedVector y w‖ ^ 2 ≤
      (quadAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quadAugmentedVector y w).ofLp) := by
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quadAugmentedVector y w)
  have hnonneg : 0 ≤ Q.singularValue (2 * m) * ‖quadAugmentedVector y w‖ ^ 2 := by positivity
  linarith

/-- **Theorem 1(b)**: For $\mathbf{Q} = \mathbf{Q}^\top > 0$,
$\mathbf{H}^{(\mathrm{L})}(\mathbf{y})$ is radially unbounded:
$\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{L})}(\mathbf{y}) = +\infty$. -/
theorem theorem_1b_radiallyUnbounded {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ) :
    ODE.IsRadiallyUnbounded (sosQuadraticHamiltonian Q w) := by
  rw [ODE.isRadiallyUnbounded_iff]
  intro R
  have hsv_pos : 0 < Q.singularValue (2 * m) := by
    simpa using min_singularValue_pos_of_posDef hQ
  set B : ℝ := max R 0 / Q.singularValue (2 * m)
  have hB_nonneg : 0 ≤ B := by positivity
  refine ⟨Real.sqrt B + 1, by positivity, fun y hy ↦ ?_⟩
  have hsqrt_le : Real.sqrt B ≤ ‖y‖ := by linarith
  have hB_le_sq : B ≤ ‖y‖ ^ 2 := by
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_nonneg).symm
      _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hR_le_sv : R ≤ Q.singularValue (2 * m) * ‖y‖ ^ 2 := by
    calc R ≤ max R 0 := le_max_left R 0
      _ = Q.singularValue (2 * m) * B := by
          dsimp [B]
          field_simp [hsv_pos.ne']
      _ ≤ Q.singularValue (2 * m) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hB_le_sq hsv_pos.le
  have hsq_le : ‖y‖ ^ 2 ≤ ‖quadAugmentedVector y w‖ ^ 2 := by
    rw [norm_sq_quadAugmentedVector]
    linarith [sq_nonneg w]
  have hquad_ge : Q.singularValue (2 * m) * ‖quadAugmentedVector y w‖ ^ 2 ≤
      sosQuadraticHamiltonian Q w y := by
    rw [sosQuadraticHamiltonian_def]
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quadAugmentedVector y w)
  calc R ≤ Q.singularValue (2 * m) * ‖y‖ ^ 2 := hR_le_sv
    _ ≤ Q.singularValue (2 * m) * ‖quadAugmentedVector y w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hsv_pos.le
    _ ≤ sosQuadraticHamiltonian Q w y := hquad_ge

/-- Filter divergence reformulation of Theorem 1(b):
$\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{L})}(\mathbf{y}) = +\infty$. -/
theorem theorem_1b_tendsto_atTop {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ) :
    Tendsto (sosQuadraticHamiltonian Q w) (Filter.comap norm atTop) atTop :=
  (radiallyUnbounded_iff_tendsto_atTop (sosQuadraticHamiltonian Q w)).mp
    (theorem_1b_radiallyUnbounded hQ w)

/-- **Theorem 1(c)**: Along any canonical Hamiltonian
trajectory $\mathbf{y}(t)$ of $\mathbf{H}^{(\mathrm{L})}$ starting at $\mathbf{y}_0$,
$$\|\mathbf{y}(t)\|_2^2 \le
  \frac{\mathbf{H}^{(\mathrm{L})}(\mathbf{y}_0)}{\sigma_{\min}(\mathbf{Q})}
  \quad \forall t \ge 0.$$ -/
theorem theorem_1c_trajectory_norm_sq_bound {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hy : IsCanonicalHamiltonianTrajectory (sosQuadraticHamiltonian Q w) y₀ y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ^ 2 ≤ sosQuadraticHamiltonian Q w y₀ / Q.singularValue (2 * m) := by
  have hsv_pos : 0 < Q.singularValue (2 * m) := by
    simpa using min_singularValue_pos_of_posDef hQ
  have hcons : sosQuadraticHamiltonian Q w (y t) = sosQuadraticHamiltonian Q w y₀ :=
    energy_const_along_canonical_trajectory hy ht
  have hquad_ge : Q.singularValue (2 * m) * ‖quadAugmentedVector (y t) w‖ ^ 2 ≤
      sosQuadraticHamiltonian Q w (y t) := by
    rw [sosQuadraticHamiltonian_def]
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quadAugmentedVector (y t) w)
  have hsq_le : ‖y t‖ ^ 2 ≤ ‖quadAugmentedVector (y t) w‖ ^ 2 := by
    rw [norm_sq_quadAugmentedVector]
    linarith [sq_nonneg w]
  have hmul : Q.singularValue (2 * m) * ‖y t‖ ^ 2 ≤ sosQuadraticHamiltonian Q w y₀ := by
    calc Q.singularValue (2 * m) * ‖y t‖ ^ 2
      _ ≤ Q.singularValue (2 * m) * ‖quadAugmentedVector (y t) w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hsv_pos.le
      _ ≤ sosQuadraticHamiltonian Q w (y t) := hquad_ge
      _ = sosQuadraticHamiltonian Q w y₀ := hcons
  exact (le_div_iff₀' hsv_pos).mpr hmul

/-- **Theorem 1**: Combined statement of parts (a), (b),
and (c) together with Lagrange trajectory boundedness for any sum-of-squares quadratic
Hamiltonian with $\mathbf{Q} = \mathbf{Q}^\top > 0$. -/
theorem theorem_1_stable_ham_linear {m : ℕ}
    {Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hQ : Q.PosDef) (w : ℝ) :
    IsCoerciveHamiltonian (sosQuadraticHamiltonian Q w) ∧
      IsLagrangeStableHamiltonian (sosQuadraticHamiltonian Q w) ∧
      ∀ {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
        {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)},
        IsCanonicalHamiltonianTrajectory (sosQuadraticHamiltonian Q w) y₀ y →
        ∀ t : ℝ, 0 ≤ t →
          ‖y t‖ ^ 2 ≤ sosQuadraticHamiltonian Q w y₀ / Q.singularValue (2 * m) :=
  ⟨⟨theorem_1a_bddBelow hQ w, theorem_1b_radiallyUnbounded hQ w⟩,
    isLagrangeStableHamiltonian_of_radiallyUnbounded (theorem_1b_radiallyUnbounded hQ w),
    fun hy _ ht ↦ theorem_1c_trajectory_norm_sq_bound hQ w hy ht⟩

end Theorem1

end Papers.arxiv_2308_13835
