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

public import Papers.arxiv_2308_13835.QuadraticStability

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of Sum-of-Squares Quartic Hamiltonians (Theorem 2)

Formalizes Section 3.2, Eqs. `(3.11)`–`(3.12)` and Theorem 2
(`\label{thm:stable_ham}`, lines 346–375) of `arXiv:2308.13835v1`:

For a quartic polynomial Hamiltonian (`Canconical_Hamiltonian_Lifting_Stable.tex:352`)
$$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) = \mathbf{a}_0 + \mathbf{a}_1^\top \mathbf{y} +
  \mathbf{a}_2^\top (\mathbf{y} \otimes \mathbf{y}) +
  \mathbf{a}_3^\top (\mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y}) +
  \mathbf{a}_4^\top (\mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y})$$
parameterized in sum-of-squares form using the Kronecker self-product
$\mathbf{y} \otimes \mathbf{y} \in \mathbb{R}^{4m^2}$,
$$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) =
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w \end{bmatrix}^\top
  \mathbf{Q}
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w \end{bmatrix}$$
with scalar $w \in \mathbb{R}$ and symmetric positive-definite
$\mathbf{Q} = \mathbf{Q}^\top > 0 \in \mathbb{R}^{(2m + 4m^2 + 1) \times (2m + 4m^2 + 1)}$:
1. **(a)** $\mathbf{H}^{(\mathrm{C})}$ is bounded from below (specifically $\ge 0$);
2. **(b)** $\mathbf{H}^{(\mathrm{C})}$ is radially unbounded, i.e.,
   $\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{C})}(\mathbf{y}) = +\infty$;
3. **(c)** Along any canonical Hamiltonian trajectory $\mathbf{y}(t)$ of
   $\dot{\mathbf{y}}(t) =
     \mathbf{J}_{2m}\nabla_{\mathbf{y}} \mathbf{H}^{(\mathrm{C})}(\mathbf{y}(t))$
   starting at $\mathbf{y}(0) = \mathbf{y}_0$,
   $$\|\mathbf{y}(t)\|_2^2 + \|\mathbf{y}(t)\|_2^4 \le
     \frac{\mathbf{H}^{(\mathrm{C})}(\mathbf{y}_0)}{\sigma_{\min}(\mathbf{Q})}
     \quad \forall t \ge 0,$$
   using the exact Kronecker norm identity
   $\|\mathbf{y} \otimes \mathbf{y}\|_2^2 = \|\mathbf{y}\|_2^4$
   (`norm_sq_kroneckerSelf`).

## Main declarations

* `Papers.arxiv_2308_13835.kroneckerSelf`: the Kronecker self-product
  $\mathbf{y} \otimes \mathbf{y}$ on `(Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)`.
* `Papers.arxiv_2308_13835.norm_sq_kroneckerSelf`: proof that
  $\|\mathbf{y} \otimes \mathbf{y}\|_2^2 = \|\mathbf{y}\|_2^4$.
* `Papers.arxiv_2308_13835.quarticFeatureEquiv`,
  `Papers.arxiv_2308_13835.quarticAugmentedVector`,
  `Papers.arxiv_2308_13835.norm_sq_quarticAugmentedVector`: computable row-major Kronecker
  indexing and the augmented feature vector
  $[\mathbf{y}; \mathbf{y} \otimes \mathbf{y}; w] \in \mathbb{R}^{2m + 4m^2 + 1}$.
* `Papers.arxiv_2308_13835.quarticPolynomialHamiltonian`,
  `Papers.arxiv_2308_13835.sosQuarticHamiltonian`,
  `Papers.arxiv_2308_13835.sosQuarticHamiltonian_eq_quarticPolynomialHamiltonian`: general
  Kronecker quartic polynomial and exact expansion of the sum-of-squares form.
* `Papers.arxiv_2308_13835.theorem_2a_bddBelow`,
  `Papers.arxiv_2308_13835.theorem_2b_radiallyUnbounded`,
  `Papers.arxiv_2308_13835.theorem_2c_trajectory_norm_bound`,
  `Papers.arxiv_2308_13835.theorem_2_stable_ham`: parts (a), (b), (c), and the full combined
  statement of Theorem 2.

## Source correspondence

* `Canconical_Hamiltonian_Lifting_Stable.tex`, Section 3.2:
  - Eqs. `(3.11)`–`(3.12)` and
    Theorem 2 (`\label{thm:stable_ham}`, lines 346–375) -> `kroneckerSelf`,
    `norm_sq_kroneckerSelf`, `quarticFeatureEquiv`, `quarticAugmentedVector`,
    `norm_sq_quarticAugmentedVector`, `quarticPolynomialHamiltonian`, `sosQuarticHamiltonian`,
    `sosQuarticHamiltonian_eq_quarticPolynomialHamiltonian`, `theorem_2a_bddBelow`,
    `theorem_2b_radiallyUnbounded`, `theorem_2c_trajectory_norm_bound`, `theorem_2_stable_ham`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_13835

/-! ### 1. Kronecker Self-Product $\mathbf{y} \otimes \mathbf{y}$ and Augmented Feature Vector -/

section Definitions

/-- The Kronecker self-product $\mathbf{y} \otimes \mathbf{y}$ of
$\mathbf{y} \in \mathbb{R}^{2m}$, indexed by `(Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)`. -/
noncomputable def kroneckerSelf {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    EuclideanSpace ℝ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) :=
  WithLp.toLp 2 (fun p ↦ y.ofLp p.1 * y.ofLp p.2)

/-- Definitional expansion of `kroneckerSelf`. -/
theorem kroneckerSelf_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    kroneckerSelf y = WithLp.toLp 2 (fun p ↦ y.ofLp p.1 * y.ofLp p.2) :=
  rfl

/-- Coordinate evaluation of `kroneckerSelf`. -/
@[simp]
theorem kroneckerSelf_apply {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) :
    (kroneckerSelf y).ofLp p = y.ofLp p.1 * y.ofLp p.2 := by
  rw [kroneckerSelf_def, WithLp.ofLp_toLp]

/-- Exact Euclidean norm relation $\|\mathbf{y} \otimes \mathbf{y}\|_2^2 = \|\mathbf{y}\|_2^4$
used in the proof of Theorem 2 (`Canconical_Hamiltonian_Lifting_Stable.tex:374`). -/
theorem norm_sq_kroneckerSelf {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    ‖kroneckerSelf y‖ ^ 2 = ‖y‖ ^ 4 := by
  rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [kroneckerSelf_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.sum_mul_sum]
  ring

/-- Explicit computable equivalence indexing the linear coordinates $\mathbf{y} \in \mathbb{R}^{2m}$
followed by the Kronecker coordinates $\mathbf{y} \otimes \mathbf{y} \in \mathbb{R}^{4m^2}$
in `quarticAugmentedVector`. -/
def quarticFeatureEquiv (m : ℕ) :
    Fin (2 * m + 4 * m ^ 2) ≃
      (Fin m ⊕ Fin m) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) :=
  have h4 : 4 * m ^ 2 = (2 * m) * (2 * m) := by ring
  (finCongr (by rw [h4])).trans
    (finSumFinEquiv.symm.trans
      ((finTwoMulEquivSum m).sumCongr
        (finProdFinEquiv.symm.trans ((finTwoMulEquivSum m).prodCongr (finTwoMulEquivSum m)))))

/-- Definitional expansion of `quarticFeatureEquiv`. -/
theorem quarticFeatureEquiv_def (m : ℕ) :
    quarticFeatureEquiv m =
      (finCongr (by ring : 2 * m + 4 * m ^ 2 = 2 * m + (2 * m) * (2 * m))).trans
        (finSumFinEquiv.symm.trans
          ((finTwoMulEquivSum m).sumCongr
            (finProdFinEquiv.symm.trans
              ((finTwoMulEquivSum m).prodCongr (finTwoMulEquivSum m))))) :=
  rfl

/-- The augmented quartic feature vector
$[\mathbf{y}; \mathbf{y} \otimes \mathbf{y}; w] \in \mathbb{R}^{2m + 4m^2 + 1}$
of Eq. `(3.12)`. -/
noncomputable def quarticAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    EuclideanSpace ℝ (Fin (2 * m + 4 * m ^ 2 + 1)) :=
  WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (2 * m + 4 * m ^ 2) ↦
    Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p)
      (quarticFeatureEquiv m i)))

/-- Definitional expansion of `quarticAugmentedVector`. -/
theorem quarticAugmentedVector_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    quarticAugmentedVector y w =
      WithLp.toLp 2 (Fin.lastCases w (fun i : Fin (2 * m + 4 * m ^ 2) ↦
        Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p)
          (quarticFeatureEquiv m i))) :=
  rfl

/-- Evaluation of `quarticAugmentedVector y w` on the first `2 * m + 4 * m ^ 2` entries. -/
@[simp]
theorem quarticAugmentedVector_castSucc {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) (i : Fin (2 * m + 4 * m ^ 2)) :
    (quarticAugmentedVector y w).ofLp i.castSucc =
      Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p)
        (quarticFeatureEquiv m i) := by
  rw [quarticAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_castSucc]

/-- Evaluation of `quarticAugmentedVector y w` on the last entry. -/
@[simp]
theorem quarticAugmentedVector_last {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    (quarticAugmentedVector y w).ofLp (Fin.last (2 * m + 4 * m ^ 2)) = w := by
  rw [quarticAugmentedVector_def, WithLp.ofLp_toLp, Fin.lastCases_last]

/-- Exact Euclidean norm-squared identity
$\|[\mathbf{y}; \mathbf{y} \otimes \mathbf{y}; w]\|_2^2 =
\|\mathbf{y}\|_2^2 + \|\mathbf{y}\|_2^4 + w^2$. -/
theorem norm_sq_quarticAugmentedVector {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (w : ℝ) :
    ‖quarticAugmentedVector y w‖ ^ 2 = ‖y‖ ^ 2 + ‖y‖ ^ 4 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [quarticAugmentedVector_castSucc, quarticAugmentedVector_last,
    Real.norm_eq_abs, sq_abs]
  have hsum :
      ∑ i : Fin (2 * m + 4 * m ^ 2),
        (Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p)
          (quarticFeatureEquiv m i)) ^ 2 =
      ‖y‖ ^ 2 + ‖kroneckerSelf y‖ ^ 2 := by
    rw [Equiv.sum_comp (quarticFeatureEquiv m)
      (fun z ↦ (Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p) z) ^ 2),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  rw [hsum, norm_sq_kroneckerSelf]

/-- General Kronecker-expanded quartic Hamiltonian
$$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) = \mathbf{a}_0 + \mathbf{a}_1^\top \mathbf{y} +
  \mathbf{a}_2^\top (\mathbf{y} \otimes \mathbf{y}) +
  \mathbf{a}_3^\top (\mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y}) +
  \mathbf{a}_4^\top (\mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y} \otimes \mathbf{y})$$
from `Canconical_Hamiltonian_Lifting_Stable.tex:352`. -/
def quarticPolynomialHamiltonian {m : ℕ}
    (a0 : ℝ)
    (a1 : Fin m ⊕ Fin m → ℝ)
    (a2 : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) → ℝ)
    (a3 : (Fin m ⊕ Fin m) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) → ℝ)
    (a4 : ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) → ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  a0 +
    (∑ u : Fin m ⊕ Fin m, a1 u * y.ofLp u) +
    (∑ p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m), a2 p * (y.ofLp p.1 * y.ofLp p.2)) +
    (∑ up : (Fin m ⊕ Fin m) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)),
      a3 up * (y.ofLp up.1 * (y.ofLp up.2.1 * y.ofLp up.2.2))) +
    (∑ pq : ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)),
      a4 pq * ((y.ofLp pq.1.1 * y.ofLp pq.1.2) * (y.ofLp pq.2.1 * y.ofLp pq.2.2)))

/-- Definitional expansion of `quarticPolynomialHamiltonian`. -/
theorem quarticPolynomialHamiltonian_def {m : ℕ}
    (a0 : ℝ)
    (a1 : Fin m ⊕ Fin m → ℝ)
    (a2 : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) → ℝ)
    (a3 : (Fin m ⊕ Fin m) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) → ℝ)
    (a4 : ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) → ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    quarticPolynomialHamiltonian a0 a1 a2 a3 a4 y =
      a0 +
        (∑ u : Fin m ⊕ Fin m, a1 u * y.ofLp u) +
        (∑ p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m), a2 p * (y.ofLp p.1 * y.ofLp p.2)) +
        (∑ up : (Fin m ⊕ Fin m) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)),
          a3 up * (y.ofLp up.1 * (y.ofLp up.2.1 * y.ofLp up.2.2))) +
        (∑ pq : ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) × ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)),
          a4 pq * ((y.ofLp pq.1.1 * y.ofLp pq.1.2) * (y.ofLp pq.2.1 * y.ofLp pq.2.2))) :=
  rfl

/-- Sum-of-squares quartic Hamiltonian
$$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) =
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w \end{bmatrix}^\top
  \mathbf{Q}
  \begin{bmatrix} \mathbf{y} \\ \mathbf{y} \otimes \mathbf{y} \\ w \end{bmatrix}$$
from Eq. `(3.12)`. -/
noncomputable def sosQuarticHamiltonian {m : ℕ}
    (Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ)
    (w : ℝ) (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (quarticAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quarticAugmentedVector y w).ofLp)

/-- Definitional expansion of `sosQuarticHamiltonian`. -/
theorem sosQuarticHamiltonian_def {m : ℕ}
    (Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ)
    (w : ℝ) (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    sosQuarticHamiltonian Q w y =
      (quarticAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quarticAugmentedVector y w).ofLp) :=
  rfl

/-- Every sum-of-squares quartic Hamiltonian `sosQuarticHamiltonian Q w` expands into a
Kronecker-product quartic polynomial (`Canconical_Hamiltonian_Lifting_Stable.tex:352`). -/
theorem sosQuarticHamiltonian_eq_quarticPolynomialHamiltonian {m : ℕ}
    (Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ)
    (w : ℝ) :
    ∃ a0 a1 a2 a3 a4,
      ∀ y : EuclideanSpace ℝ (Fin m ⊕ Fin m),
        sosQuarticHamiltonian Q w y = quarticPolynomialHamiltonian a0 a1 a2 a3 a4 y := by
  let e := (quarticFeatureEquiv m).symm
  let lastIdx := Fin.last (2 * m + 4 * m ^ 2)
  refine ⟨w ^ 2 * Q lastIdx lastIdx,
    fun u ↦ w * (Q (e (Sum.inl u)).castSucc lastIdx + Q lastIdx (e (Sum.inl u)).castSucc),
    fun p ↦ Q (e (Sum.inl p.1)).castSucc (e (Sum.inl p.2)).castSucc +
      w * (Q (e (Sum.inr p)).castSucc lastIdx + Q lastIdx (e (Sum.inr p)).castSucc),
    fun up ↦ Q (e (Sum.inl up.1)).castSucc (e (Sum.inr up.2)).castSucc +
      Q (e (Sum.inr up.2)).castSucc (e (Sum.inl up.1)).castSucc,
    fun pq ↦ Q (e (Sum.inr pq.1)).castSucc (e (Sum.inr pq.2)).castSucc,
    fun y ↦ ?_⟩
  rw [sosQuarticHamiltonian_def, quarticPolynomialHamiltonian_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, quarticAugmentedVector_castSucc,
    quarticAugmentedVector_last]
  let feat : (Fin m ⊕ Fin m) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) → ℝ :=
    Sum.elim (fun u ↦ y.ofLp u) (fun p ↦ (kroneckerSelf y).ofLp p)
  have hsum_feat : ∀ (f : Fin (2 * m + 4 * m ^ 2) → ℝ),
      ∑ i : Fin (2 * m + 4 * m ^ 2), f i =
        (∑ u : Fin m ⊕ Fin m, f (e (Sum.inl u))) +
          (∑ p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m), f (e (Sum.inr p))) := by
    intro f
    have hcomp : ∑ i : Fin (2 * m + 4 * m ^ 2), f i =
        ∑ z : (Fin m ⊕ Fin m) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)), f (e z) := by
      have he : ∀ i, e (quarticFeatureEquiv m i) = i := fun i ↦ e.apply_symm_apply i
      calc ∑ i, f i = ∑ i, f (e (quarticFeatureEquiv m i)) := by simp_rw [he]
        _ = ∑ z, f (e z) := Equiv.sum_comp (quarticFeatureEquiv m) (fun z ↦ f (e z))
    rw [hcomp, Fintype.sum_sum_type]
  simp_rw [hsum_feat]
  dsimp only [e, lastIdx]
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, kroneckerSelf_apply, mul_add,
    add_mul, Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
  generalize (quarticFeatureEquiv m).symm = g
  have h1 :
      (∑ x, ∑ i, y.ofLp x * (Q (g (Sum.inl x)).castSucc (g (Sum.inl i)).castSucc * y.ofLp i)) =
      ∑ x, ∑ i, Q (g (Sum.inl x)).castSucc (g (Sum.inl i)).castSucc * (y.ofLp x * y.ofLp i) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ x, ∑ x_1, ∑ i,
        y.ofLp x * (Q (g (Sum.inl x)).castSucc (g (Sum.inr (x_1, i))).castSucc *
          (y.ofLp x_1 * y.ofLp i))) =
      ∑ x, ∑ x_1, ∑ i,
        Q (g (Sum.inl x)).castSucc (g (Sum.inr (x_1, i))).castSucc *
          (y.ofLp x * (y.ofLp x_1 * y.ofLp i)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 :
      (∑ x, y.ofLp x * (Q (g (Sum.inl x)).castSucc (Fin.last (2 * m + 4 * m ^ 2)) * w)) =
      ∑ x, w * Q (g (Sum.inl x)).castSucc (Fin.last (2 * m + 4 * m ^ 2)) * y.ofLp x :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap :
      (∑ x, ∑ x_1, ∑ x_2,
        y.ofLp x * y.ofLp x_1 *
          (Q (g (Sum.inr (x, x_1))).castSucc (g (Sum.inl x_2)).castSucc * y.ofLp x_2)) =
      (∑ x, ∑ x_1, ∑ x_2,
        Q (g (Sum.inr (x_1, x_2))).castSucc (g (Sum.inl x)).castSucc *
          (y.ofLp x * (y.ofLp x_1 * y.ofLp x_2))) := by
    calc (∑ u, ∑ v, ∑ z,
          y.ofLp u * y.ofLp v *
            (Q (g (Sum.inr (u, v))).castSucc (g (Sum.inl z)).castSucc * y.ofLp z))
      _ = ∑ u, ∑ z, ∑ v,
            y.ofLp u * y.ofLp v *
              (Q (g (Sum.inr (u, v))).castSucc (g (Sum.inl z)).castSucc * y.ofLp z) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z, ∑ u, ∑ v,
            y.ofLp u * y.ofLp v *
              (Q (g (Sum.inr (u, v))).castSucc (g (Sum.inl z)).castSucc * y.ofLp z) :=
          Finset.sum_comm
      _ = ∑ z, ∑ u, ∑ v,
            Q (g (Sum.inr (u, v))).castSucc (g (Sum.inl z)).castSucc *
              (y.ofLp z * (y.ofLp u * y.ofLp v)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  have h5 :
      (∑ x, ∑ x_1, ∑ x_2, ∑ x_3,
        y.ofLp x * y.ofLp x_1 *
          (Q (g (Sum.inr (x, x_1))).castSucc (g (Sum.inr (x_2, x_3))).castSucc *
            (y.ofLp x_2 * y.ofLp x_3))) =
      ∑ x, ∑ x_1, ∑ x_2, ∑ x_3,
        Q (g (Sum.inr (x, x_1))).castSucc (g (Sum.inr (x_2, x_3))).castSucc *
          (y.ofLp x * y.ofLp x_1 * (y.ofLp x_2 * y.ofLp x_3)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 :
      (∑ x, ∑ x_1,
        y.ofLp x * y.ofLp x_1 *
          (Q (g (Sum.inr (x, x_1))).castSucc (Fin.last (2 * m + 4 * m ^ 2)) * w)) =
      ∑ x, ∑ x_1,
        w * Q (g (Sum.inr (x, x_1))).castSucc (Fin.last (2 * m + 4 * m ^ 2)) *
          (y.ofLp x * y.ofLp x_1) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h7 :
      (∑ i, w * (Q (Fin.last (2 * m + 4 * m ^ 2)) (g (Sum.inl i)).castSucc * y.ofLp i)) =
      ∑ x, w * Q (Fin.last (2 * m + 4 * m ^ 2)) (g (Sum.inl x)).castSucc * y.ofLp x :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h8 :
      (∑ x, ∑ i,
        w * (Q (Fin.last (2 * m + 4 * m ^ 2)) (g (Sum.inr (x, i))).castSucc *
          (y.ofLp x * y.ofLp i))) =
      ∑ x, ∑ x_1,
        w * Q (Fin.last (2 * m + 4 * m ^ 2)) (g (Sum.inr (x, x_1))).castSucc *
          (y.ofLp x * y.ofLp x_1) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw : w * (Q (Fin.last (2 * m + 4 * m ^ 2)) (Fin.last (2 * m + 4 * m ^ 2)) * w) =
      w ^ 2 * Q (Fin.last (2 * m + 4 * m ^ 2)) (Fin.last (2 * m + 4 * m ^ 2)) := by ring
  rw [h1, h2, h3, hswap, h5, h6, h7, h8, hw]
  abel

end Definitions

/-! ### 2. Proof of Theorem 2 -/

section Theorem2

/-- **Theorem 2(a)**: For $\mathbf{Q} = \mathbf{Q}^\top > 0$,
$\mathbf{H}^{(\mathrm{C})}(\mathbf{y}) \ge 0$ for all $\mathbf{y} \in \mathbb{R}^{2m}$, so
$\mathbf{H}^{(\mathrm{C})}$ is bounded from below. -/
theorem theorem_2a_bddBelow {m : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    (hQ : Q.PosDef) (w : ℝ) :
    BddBelow (Set.range (sosQuarticHamiltonian Q w)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [sosQuarticHamiltonian_def]
  have hsv : 0 ≤ Q.singularValue (2 * m + 4 * m ^ 2) :=
    Matrix.singularValue_nonneg Q (2 * m + 4 * m ^ 2)
  have hbound : Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector y w‖ ^ 2 ≤
      (quarticAugmentedVector y w).ofLp ⬝ᵥ (Q *ᵥ (quarticAugmentedVector y w).ofLp) := by
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quarticAugmentedVector y w)
  have hnonneg : 0 ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector y w‖ ^ 2 := by
    positivity
  linarith

/-- **Theorem 2(b)**: For $\mathbf{Q} = \mathbf{Q}^\top > 0$,
$\mathbf{H}^{(\mathrm{C})}(\mathbf{y})$ is radially unbounded:
$\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{C})}(\mathbf{y}) = +\infty$. -/
theorem theorem_2b_radiallyUnbounded {m : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    (hQ : Q.PosDef) (w : ℝ) :
    ODE.IsRadiallyUnbounded (sosQuarticHamiltonian Q w) := by
  rw [ODE.isRadiallyUnbounded_iff]
  intro R
  have hsv_pos : 0 < Q.singularValue (2 * m + 4 * m ^ 2) := by
    simpa using min_singularValue_pos_of_posDef hQ
  set B : ℝ := max R 0 / Q.singularValue (2 * m + 4 * m ^ 2)
  have hB_nonneg : 0 ≤ B := by positivity
  refine ⟨Real.sqrt B + 1, by positivity, fun y hy ↦ ?_⟩
  have hsqrt_le : Real.sqrt B ≤ ‖y‖ := by linarith
  have hB_le_sq : B ≤ ‖y‖ ^ 2 := by
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_nonneg).symm
      _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hR_le_sv : R ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖y‖ ^ 2 := by
    calc R ≤ max R 0 := le_max_left R 0
      _ = Q.singularValue (2 * m + 4 * m ^ 2) * B := by
          dsimp [B]
          field_simp [hsv_pos.ne']
      _ ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hB_le_sq hsv_pos.le
  have hsq_le : ‖y‖ ^ 2 ≤ ‖quarticAugmentedVector y w‖ ^ 2 := by
    rw [norm_sq_quarticAugmentedVector]
    linarith [pow_nonneg (norm_nonneg y) 4, sq_nonneg w]
  have hquad_ge : Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector y w‖ ^ 2 ≤
      sosQuarticHamiltonian Q w y := by
    rw [sosQuarticHamiltonian_def]
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quarticAugmentedVector y w)
  calc R ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖y‖ ^ 2 := hR_le_sv
    _ ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector y w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hsv_pos.le
    _ ≤ sosQuarticHamiltonian Q w y := hquad_ge

/-- Filter divergence reformulation of Theorem 2(b):
$\lim_{\|\mathbf{y}\| \to \infty} \mathbf{H}^{(\mathrm{C})}(\mathbf{y}) = +\infty$. -/
theorem theorem_2b_tendsto_atTop {m : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    (hQ : Q.PosDef) (w : ℝ) :
    Tendsto (sosQuarticHamiltonian Q w) (Filter.comap norm atTop) atTop :=
  (radiallyUnbounded_iff_tendsto_atTop (sosQuarticHamiltonian Q w)).mp
    (theorem_2b_radiallyUnbounded hQ w)

/-- **Theorem 2(c)**: Along any canonical Hamiltonian trajectory
$\mathbf{y}(t)$ of $\mathbf{H}^{(\mathrm{C})}$ starting at $\mathbf{y}_0$,
$$\|\mathbf{y}(t)\|_2^2 + \|\mathbf{y}(t)\|_2^4 \le
  \frac{\mathbf{H}^{(\mathrm{C})}(\mathbf{y}_0)}{\sigma_{\min}(\mathbf{Q})}
  \quad \forall t \ge 0.$$ -/
theorem theorem_2c_trajectory_norm_bound {m : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    (hQ : Q.PosDef) (w : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hy : IsCanonicalHamiltonianTrajectory (sosQuarticHamiltonian Q w) y₀ y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ^ 2 + ‖y t‖ ^ 4 ≤
      sosQuarticHamiltonian Q w y₀ / Q.singularValue (2 * m + 4 * m ^ 2) := by
  have hsv_pos : 0 < Q.singularValue (2 * m + 4 * m ^ 2) := by
    simpa using min_singularValue_pos_of_posDef hQ
  have hcons : sosQuarticHamiltonian Q w (y t) = sosQuarticHamiltonian Q w y₀ :=
    energy_const_along_canonical_trajectory hy ht
  have hquad_ge :
      Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector (y t) w‖ ^ 2 ≤
        sosQuarticHamiltonian Q w (y t) := by
    rw [sosQuarticHamiltonian_def]
    simpa using min_singularValue_mul_norm_sq_le_quadForm hQ (quarticAugmentedVector (y t) w)
  have hsq_le : ‖y t‖ ^ 2 + ‖y t‖ ^ 4 ≤ ‖quarticAugmentedVector (y t) w‖ ^ 2 := by
    rw [norm_sq_quarticAugmentedVector]
    linarith [sq_nonneg w]
  have hmul : Q.singularValue (2 * m + 4 * m ^ 2) * (‖y t‖ ^ 2 + ‖y t‖ ^ 4) ≤
      sosQuarticHamiltonian Q w y₀ := by
    calc Q.singularValue (2 * m + 4 * m ^ 2) * (‖y t‖ ^ 2 + ‖y t‖ ^ 4)
      _ ≤ Q.singularValue (2 * m + 4 * m ^ 2) * ‖quarticAugmentedVector (y t) w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hsv_pos.le
      _ ≤ sosQuarticHamiltonian Q w (y t) := hquad_ge
      _ = sosQuarticHamiltonian Q w y₀ := hcons
  exact (le_div_iff₀' hsv_pos).mpr hmul

/-- **Theorem 2**: Combined statement of parts (a), (b), and (c)
together with Lagrange trajectory boundedness for any sum-of-squares quartic Hamiltonian with
$\mathbf{Q} = \mathbf{Q}^\top > 0$. -/
theorem theorem_2_stable_ham {m : ℕ}
    {Q : Matrix (Fin (2 * m + 4 * m ^ 2 + 1)) (Fin (2 * m + 4 * m ^ 2 + 1)) ℝ}
    (hQ : Q.PosDef) (w : ℝ) :
    IsCoerciveHamiltonian (sosQuarticHamiltonian Q w) ∧
      IsLagrangeStableHamiltonian (sosQuarticHamiltonian Q w) ∧
      ∀ {y₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
        {y : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)},
        IsCanonicalHamiltonianTrajectory (sosQuarticHamiltonian Q w) y₀ y →
        ∀ t : ℝ, 0 ≤ t →
          ‖y t‖ ^ 2 + ‖y t‖ ^ 4 ≤
            sosQuarticHamiltonian Q w y₀ / Q.singularValue (2 * m + 4 * m ^ 2) :=
  ⟨⟨theorem_2a_bddBelow hQ w, theorem_2b_radiallyUnbounded hQ w⟩,
    isLagrangeStableHamiltonian_of_radiallyUnbounded (theorem_2b_radiallyUnbounded hQ w),
    fun hy _ ht ↦ theorem_2c_trajectory_norm_bound hQ w hy ht⟩

end Theorem2

end Papers.arxiv_2308_13835
