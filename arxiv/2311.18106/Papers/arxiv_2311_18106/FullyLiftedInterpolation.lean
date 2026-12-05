module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2311_18106.BilinearModel
public import Papers.arxiv_2311_18106.LiftedGaussianIBP

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Fully Lifted Random Duality Theory Interpolation Setup (Section 3)

Formalizes the fully lifted (fl) random duality theory interpolating functional $\psi$, its nested
partition cascade $\zeta_r$, multi-replica Gibbs expectation functionals, derivative component
functionals $\phi^{(k_1, \mathbf{p})}$, $\phi^{(k_1, \mathbf{q})}$, $\phi_{k_1}^{(r)}$,
$\phi_{01}^{(r)}$, and $\phi_{02}^{(r)}$, continuity on $[0, 1]$, and the unified channel-sum
Gaussian integration-by-parts master derivative formula from Section 3 of Mihailo Stojnic,
*Generic proving of replica symmetry breaking*, `arXiv:2311.18106v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.flGaussDim`, `Papers.arxiv_2311_18106.flGaussEquiv`,
  `Papers.arxiv_2311_18106.flBasisTable`, `Papers.arxiv_2311_18106.sum_flBasisTable_G`,
  `Papers.arxiv_2311_18106.flBasisTable_u4_mul`, `Papers.arxiv_2311_18106.sum_flBasisTable_u2`,
  `Papers.arxiv_2311_18106.sum_flBasisTable_h`: unified per-level Gaussian disorder space for
  $(G, u^{(4)}, \mathbf{u}^{(2)}, \mathbf{h})$ and channel covariance identities.
- `Papers.arxiv_2311_18106.flStepA`, `Papers.arxiv_2311_18106.flStepB`,
  `Papers.arxiv_2311_18106.flStepC`, `Papers.arxiv_2311_18106.flCascadeM`,
  `Papers.arxiv_2311_18106.flInnerSigma`, `Papers.arxiv_2311_18106.flOuterWeight`,
  `Papers.arxiv_2311_18106.flBaseEnergy`,
  `Papers.arxiv_2311_18106.flBaseEnergy_eq_sum_cascadeShift`: hierarchy step amplitudes
  $(a_k, b_k, c_k)$, reversed Parisi exponent indexing, and equivalence with the explicit base
  energy $D_0^{(i_1, i_2)}$.
- `Papers.arxiv_2311_18106.flZeta`, `Papers.arxiv_2311_18106.flPsi`,
  `Papers.arxiv_2311_18106.flPsi_eq_log_flZeta`, `Papers.arxiv_2311_18106.continuous_flPsi_t`,
  `Papers.arxiv_2311_18106.continuousOn_flPsi_t`: nested partition cascade $\zeta_r$, fully
  lifted interpolating functional $\psi$, and continuity on $[0, 1]$.
- `Papers.arxiv_2311_18106.flGamma01Expect`, `Papers.arxiv_2311_18106.flGamma02Expect`,
  `Papers.arxiv_2311_18106.flGamma02PaperExpect`, `Papers.arxiv_2311_18106.flGammaLevelExpect`,
  `Papers.arxiv_2311_18106.flPhiP`, `Papers.arxiv_2311_18106.flPhiQ`,
  `Papers.arxiv_2311_18106.flPhiLevel`, `Papers.arxiv_2311_18106.flPhi01`,
  `Papers.arxiv_2311_18106.flPhi02`, `Papers.arxiv_2311_18106.flPhi02Paper`: quenched
  multi-replica Gibbs expectations and derivative components.
- `Papers.arxiv_2311_18106.flK02`, `Papers.arxiv_2311_18106.flK2`,
  `Papers.arxiv_2311_18106.hasDerivAt_flCascade_master`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_master`: unified Gaussian IBP parametric derivative
  formula for `liftedCascade` and `flPsi` along differentiable parameter curves.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`), Section 3:
- Eq.: `flPsi`, `flPsi_eq_log_flZeta`.
- Eq.: `flBaseEnergy`, `flBaseEnergy_eq_sum_cascadeShift`.
- Eqs.–: `flZeta`.
- Eq.: `flGamma01Expect`, `flGamma02Expect`, `flGamma02PaperExpect`,
  `flGammaLevelExpect`.
- Eq.: `flPhiP`, `flPhiQ` (lines 1669–1675 print superscript `(1)` in
  `\gamma_{k_1+1}^{(1)}` for `\gamma_{k_1+1}^{(r)}`, matching lines 1664 and 1718).
- Eq.: `flPhiLevel`, `flPhi01`, `flPhi02`, `flPhi02Paper`.

## Formalization Notes

1. In Eq., lines 1642–1643, the second term of $D_0^{(i_1, i_2)}$ prints
   $\|\mathbf{x}^{(i_2)}\|_2$ instead of $\|\mathbf{x}^{(i_1)}\|_2$ (and the fourth term prints
   unbound $\mathbf{x}^{(i)}$ instead of $\mathbf{x}^{(i_1)}$).
2. In Eq., line 1693, $\phi_{02}^{(r)}$ is printed with sign
   $+(s - 1)(1 - \mathbf{p}_0)$ and Gibbs weight $\gamma_{02}^{(r)}$ (`flPhi02Paper`), whereas
   Gaussian integration by parts yields $-(s - 1)(1 - \mathbf{p}_0)$ against the within-row
   conditional pair weight $\tilde{\gamma}_{02}^{(r)}$ (`flPhi02`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Gaussian Environment, Basis Table, and Channel Covariance Sums -/

private lemma prodExpAbs_zero {N : ℕ} (z : Fin N → ℝ) : prodExpAbs 0 z = 1 := by
  simp [prodExpAbs_eq_exp]

private lemma liftedReweight_add_aux {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {G₁ G₂ : (Fin l × Fin l → ℝ) → ℝ}
    (hG₁ : Continuous G₁) {B₁ : ℝ} (hB₁ : ∀ D', |G₁ D'| ≤ B₁)
    (hG₂ : Continuous G₂) {B₂ : ℝ} (hB₂ : ∀ D', |G₂ D'| ≤ B₂) :
    liftedReweight N l β s V r m σ D (fun D' ↦ G₁ D' + G₂ D') =
      liftedReweight N l β s V r m σ D G₁ + liftedReweight N l β s V r m σ D G₂ := by
  rw [liftedReweight_def, liftedReweight_def, liftedReweight_def]
  have h1 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₁) fun z ↦ hB₁ _
  have h2 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₂) fun z ↦ hB₂ _
  simp_rw [mul_add]; rw [integral_add h1 h2, add_div]

private lemma liftedExpectSameRow_add_aux {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (Φ Ψ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRow N l β s V r m σ D (fun i₁ i₂ p₂ ↦ Φ i₁ i₂ p₂ + Ψ i₁ i₂ p₂) =
      liftedExpectSameRow N l β s V r m σ D Φ + liftedExpectSameRow N l β s V r m σ D Ψ := by
  induction r generalizing D with
  | zero => simp_rw [liftedExpectSameRow_zero, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    simp_rw [liftedExpectSameRow_succ, ih (fun i ↦ hm i.succ)]
    exact liftedReweight_add_aux β s V hm σ D
      ((continuous_liftedExpectSameRow β s V (fun i ↦ hm i.succ) Φ).comp
        (continuous_const.prodMk continuous_id))
      (fun _ ↦ abs_liftedExpectSameRow_le β s V (fun i ↦ hm i.succ) _ _ Φ)
      ((continuous_liftedExpectSameRow β s V (fun i ↦ hm i.succ) Ψ).comp
        (continuous_const.prodMk continuous_id))
      (fun _ ↦ abs_liftedExpectSameRow_le β s V (fun i ↦ hm i.succ) _ _ Ψ)

private lemma liftedExpectSameRow_finsetSum {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) {ι : Type*} (S : Finset ι)
    (Φ : ι → Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRow N l β s V r m σ D (fun i₁ i₂ p₂ ↦ ∑ j ∈ S, Φ j i₁ i₂ p₂) =
      ∑ j ∈ S, liftedExpectSameRow N l β s V r m σ D (Φ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa [liftedExpectSameRow_smul 0 _ _ _ _ _ 0] using
      liftedExpectSameRow_smul β s V m σ D (fun _ _ _ ↦ 0) 0
  | @insert j S hj ih => simp only [Finset.sum_insert hj, liftedExpectSameRow_add_aux β s V hm, ih]

private lemma liftedExpect2_add_aux {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      liftedExpect2 N l β s V r c m σ D Φ₂ + liftedExpect2 N l β s V r c m σ D Ψ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c => simp_rw [liftedExpect2_zero_succ, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ hm i.succ)]
      exact liftedReweight_add_aux β s V hm σ D
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Φ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Φ₂)
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Ψ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Ψ₂)

private lemma liftedExpect2_finsetSum {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) {ι : Type*} (S : Finset ι)
    (Φ₂ : ι → (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ ∑ j ∈ S, Φ₂ j q₁ q₂) =
      ∑ j ∈ S, liftedExpect2 N l β s V r c m σ D (Φ₂ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa [liftedExpect2_smul_right] using liftedExpect2_smul_right β s V m σ D (fun _ _ ↦ 0) 0
  | @insert j S hj ih => simp only [Finset.sum_insert hj, liftedExpect2_add_aux β s V hm, ih]

/-- Total Gaussian dimension $m n + (1 + (m + n))$ for one hierarchy level combining matrix entries
$G \in \mathbb{R}^{m \times n}$, scalar $u^{(4)} \in \mathbb{R}$, vector
$\mathbf{u}^{(2)} \in \mathbb{R}^m$, and vector $\mathbf{h} \in \mathbb{R}^n$. -/
def flGaussDim (mDim n : ℕ) : ℕ := mDim * n + (1 + (mDim + n))

/-- Definitional expansion of `flGaussDim`. -/
lemma flGaussDim_def (mDim n : ℕ) : flGaussDim mDim n = mDim * n + (1 + (mDim + n)) := by rfl

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := Subsingleton.elim _ i

/-- Canonical bijection between the four-channel index sum
`(Fin mDim × Fin n) ⊕ Unit ⊕ Fin mDim ⊕ Fin n` and `Fin (flGaussDim mDim n)`. -/
def flGaussEquiv (mDim n : ℕ) :
    (Fin mDim × Fin n) ⊕ Unit ⊕ Fin mDim ⊕ Fin n ≃ Fin (flGaussDim mDim n) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr unitEquivFinOne finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Decomposes a sum over `Fin (flGaussDim mDim n)` into sums over the $G$, $u^{(4)}$,
$\mathbf{u}^{(2)}$, and $\mathbf{h}$ channels. -/
lemma sum_flGaussDim {mDim n : ℕ} (f : Fin (flGaussDim mDim n) → ℝ) :
    ∑ α : Fin (flGaussDim mDim n), f α =
      (∑ ij : Fin mDim × Fin n, f (flGaussEquiv mDim n (Sum.inl ij))) +
      f (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) +
      (∑ i : Fin mDim, f (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i))))) +
      (∑ j : Fin n, f (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) := by
  rw [← (flGaussEquiv mDim n).sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  ring

/-- Basis coupling table $V_\alpha(i_1, i_2)$ for the four Gaussian disorder channels
$(G_{i, j}, u^{(4)}, u^{(2)}_i, h_j)$ on configuration pair `q = (i₁, i₂)`. -/
noncomputable def flBasisTable {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (α : Fin (flGaussDim mDim n)) (q : Fin l × Fin l) : ℝ :=
  match (flGaussEquiv mDim n).symm α with
  | Sum.inl (i, j) => y q.2 i * x q.1 j
  | Sum.inr (Sum.inl ()) => vecNorm (x q.1) * vecNorm (y q.2)
  | Sum.inr (Sum.inr (Sum.inl i)) => vecNorm (x q.1) * y q.2 i
  | Sum.inr (Sum.inr (Sum.inr j)) => vecNorm (y q.2) * x q.1 j

/-- Definitional expansion of `flBasisTable`. -/
lemma flBasisTable_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (α : Fin (flGaussDim mDim n)) (q : Fin l × Fin l) :
    flBasisTable x y α q =
      match (flGaussEquiv mDim n).symm α with
      | Sum.inl (i, j) => y q.2 i * x q.1 j
      | Sum.inr (Sum.inl ()) => vecNorm (x q.1) * vecNorm (y q.2)
      | Sum.inr (Sum.inr (Sum.inl i)) => vecNorm (x q.1) * y q.2 i
      | Sum.inr (Sum.inr (Sum.inr j)) => vecNorm (y q.2) * x q.1 j := by rfl
@[simp] lemma flBasisTable_G {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (ij : Fin mDim × Fin n) (q : Fin l × Fin l) :
    flBasisTable x y (flGaussEquiv mDim n (Sum.inl ij)) q = y q.2 ij.1 * x q.1 ij.2 := by
  simp [flBasisTable_def]
@[simp] lemma flBasisTable_u4 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (q : Fin l × Fin l) :
    flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) q =
      vecNorm (x q.1) * vecNorm (y q.2) := by simp [flBasisTable_def]
@[simp] lemma flBasisTable_u2 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (i : Fin mDim) (q : Fin l × Fin l) :
    flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) q =
      vecNorm (x q.1) * y q.2 i := by simp [flBasisTable_def]
@[simp] lemma flBasisTable_h {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (j : Fin n) (q : Fin l × Fin l) :
    flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) q =
      vecNorm (y q.2) * x q.1 j := by simp [flBasisTable_def]

/-- Covariance sum of `flBasisTable` over the matrix disorder channel
$G \in \mathbb{R}^{m \times n}$. -/
lemma sum_flBasisTable_G {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (q₁ q₂ : Fin l × Fin l) :
    ∑ ij : Fin mDim × Fin n,
      flBasisTable x y (flGaussEquiv mDim n (Sum.inl ij)) q₁ *
        flBasisTable x y (flGaussEquiv mDim n (Sum.inl ij)) q₂ =
      vecDot (y q₂.2) (y q₁.2) * vecDot (x q₂.1) (x q₁.1) := by
  simp only [flBasisTable_G, Fintype.sum_prod_type, vecDot_def, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Covariance product of `flBasisTable` on the scalar disorder channel $u^{(4)}$. -/
lemma flBasisTable_u4_mul {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (q₁ q₂ : Fin l × Fin l) :
    flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) q₁ *
      flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) q₂ =
      vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2) := by
  simp only [flBasisTable_u4]; ring
/-- Covariance sum of `flBasisTable` over the vector channel $\mathbf{u}^{(2)} \in \mathbb{R}^m$. -/
lemma sum_flBasisTable_u2 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (q₁ q₂ : Fin l × Fin l) :
    ∑ i : Fin mDim,
      flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) q₁ *
        flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) q₂ =
      vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2) := by
  simp only [flBasisTable_u2, vecDot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Covariance sum of `flBasisTable` over the vector channel $\mathbf{h} \in \mathbb{R}^n$. -/
lemma sum_flBasisTable_h {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (q₁ q₂ : Fin l × Fin l) :
    ∑ j : Fin n,
      flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) q₁ *
        flBasisTable x y (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) q₂ =
      vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₂.1) (x q₁.1) := by
  simp only [flBasisTable_h, vecDot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma vecDot_self_eq_vecNorm_sq {N : ℕ} (v : Fin N → ℝ) :
    vecDot v v = vecNorm v ^ 2 := by rw [vecDot_self_eq_vecNormSq, vecNorm_sq]

/-! ### 2. Step Weights, Cascade Parameters, and Explicit Base Energy $D_0$ -/

/-- Step amplitude $a_{k+1} = \sqrt{\mathbf{p}_k \mathbf{q}_k - \mathbf{p}_{k+1} \mathbf{q}_{k+1}}$
on the scalar $u^{(4)}$ channel for `k : Fin (r + 1)`. -/
noncomputable def flStepA (r : ℕ) (p q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) : ℝ :=
  √(p k.castSucc * q k.castSucc - p k.succ * q k.succ)
lemma flStepA_def (r : ℕ) (p q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    flStepA r p q k = √(p k.castSucc * q k.castSucc - p k.succ * q k.succ) := by rfl
/-- Step amplitude $b_{k+1} = \sqrt{\mathbf{p}_k - \mathbf{p}_{k+1}}$ on the $\mathbf{u}^{(2)}$
channel for `k : Fin (r + 1)`. -/
noncomputable def flStepB (r : ℕ) (p : Fin (r + 2) → ℝ) (k : Fin (r + 1)) : ℝ :=
  √(p k.castSucc - p k.succ)
lemma flStepB_def (r : ℕ) (p : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    flStepB r p k = √(p k.castSucc - p k.succ) := by rfl
/-- Step amplitude $c_{k+1} = \sqrt{\mathbf{q}_k - \mathbf{q}_{k+1}}$ on the $\mathbf{h}$ channel
for `k : Fin (r + 1)`. -/
noncomputable def flStepC (r : ℕ) (q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) : ℝ :=
  √(q k.castSucc - q k.succ)
lemma flStepC_def (r : ℕ) (q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    flStepC r q k = √(q k.castSucc - q k.succ) := by rfl

private lemma nonneg_of_antitone_last_zero {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp_last : p (Fin.last (r + 1)) = 0)
    (hp_mono : ∀ k : Fin (r + 1), p k.succ ≤ p k.castSucc) (i : Fin (r + 2)) : 0 ≤ p i := by
  suffices ∀ d (j : Fin (r + 2)), r + 1 - j.val = d → 0 ≤ p j from this (r + 1 - i.val) i rfl
  intro d; induction d with
  | zero => intro j hj; rw [show j = Fin.last (r + 1) from Fin.ext (by simp; omega), hp_last]
  | succ d ih =>
    intro j hj; let k : Fin (r + 1) := ⟨j.val, by omega⟩
    rw [show j = k.castSucc from Fin.ext rfl]
    exact (ih k.succ (by simp [k]; omega)).trans (hp_mono k)
private lemma mul_antitone_of_antitone_last_zero {r : ℕ} {p q : Fin (r + 2) → ℝ}
    (hp_last : p (Fin.last (r + 1)) = 0) (hq_last : q (Fin.last (r + 1)) = 0)
    (hp_mono : ∀ k : Fin (r + 1), p k.succ ≤ p k.castSucc)
    (hq_mono : ∀ k : Fin (r + 1), q k.succ ≤ q k.castSucc) (k : Fin (r + 1)) :
    p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc :=
  mul_le_mul (hp_mono k) (hq_mono k) (nonneg_of_antitone_last_zero hq_last hq_mono k.succ)
    (nonneg_of_antitone_last_zero hp_last hp_mono k.castSucc)
lemma sq_flStepA {r : ℕ} {p q : Fin (r + 2) → ℝ} {k : Fin (r + 1)}
    (h : p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc) :
    flStepA r p q k ^ 2 = p k.castSucc * q k.castSucc - p k.succ * q k.succ :=
  Real.sq_sqrt (sub_nonneg.mpr h)
lemma sq_flStepB {r : ℕ} {p : Fin (r + 2) → ℝ} {k : Fin (r + 1)} (h : p k.succ ≤ p k.castSucc) :
    flStepB r p k ^ 2 = p k.castSucc - p k.succ := Real.sq_sqrt (sub_nonneg.mpr h)
lemma sq_flStepC {r : ℕ} {q : Fin (r + 2) → ℝ} {k : Fin (r + 1)} (h : q k.succ ≤ q k.castSucc) :
    flStepC r q k ^ 2 = q k.castSucc - q k.succ := Real.sq_sqrt (sub_nonneg.mpr h)

/-- Reversed inner Parisi parameter vector `i ↦ m (r - i)` mapping `liftedCascade` recursion index
`i : Fin r` (`i = 0` outermost $\mathcal{U}_r$, `i = r - 1` innermost $\mathcal{U}_1$) to
$\mathbf{m}_{r - i}$. -/
def flCascadeM (r : ℕ) (m : Fin (r + 2) → ℝ) : Fin r → ℝ := fun i ↦ m ⟨r - i.val, by omega⟩
lemma flCascadeM_def (r : ℕ) (m : Fin (r + 2) → ℝ) (i : Fin r) :
    flCascadeM r m i = m ⟨r - i.val, by omega⟩ := by rfl
lemma flCascadeM_pos {r : ℕ} {m : Fin (r + 2) → ℝ} (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (i : Fin r) : 0 < flCascadeM r m i := by
  rw [flCascadeM_def]; let j : Fin r := ⟨r - 1 - i.val, by omega⟩
  rw [show (⟨r - i.val, by omega⟩ : Fin (r + 2)) = j.succ.castSucc from
    Fin.ext (by simp [j]; omega)]
  exact hm j
/-- When `m 0 = 1`, `mPad (flCascadeM r m) c` evaluates to `m (r - c)` for all `c : Fin (r + 1)`. -/
lemma mPad_flCascadeM {r : ℕ} {m : Fin (r + 2) → ℝ} (hm0 : m 0 = 1) (c : Fin (r + 1)) :
    mPad (flCascadeM r m) c.val = m ⟨r - c.val, by omega⟩ := by
  by_cases hc : c.val < r
  · rw [mPad_lt _ hc, flCascadeM_def]
  · rw [mPad_ge _ (by omega),
      show (⟨r - c.val, by omega⟩ : Fin (r + 2)) = 0 from Fin.ext (by simp; omega), hm0]
/-- When `m 0 = 1` and `m (Fin.last (r + 1)) = 0`, the Parisi increment weight `parisiDeltaM` at
reversed index `r - k₁` equals `m k₁.castSucc - m k₁.succ` for all `k₁ : Fin (r + 1)`. -/
lemma parisiDeltaM_flCascadeM {r : ℕ} {m : Fin (r + 2) → ℝ}
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0) (k₁ : Fin (r + 1)) :
    parisiDeltaM r (flCascadeM r m) ⟨r - k₁.val, by omega⟩ = m k₁.castSucc - m k₁.succ := by
  have hk_lt := k₁.isLt; let c : Fin (r + 1) := ⟨r - k₁.val, by omega⟩
  change parisiDeltaM r (flCascadeM r m) c = m k₁.castSucc - m k₁.succ
  rw [parisiDeltaM_def, mPad_flCascadeM hm0 c,
    show (⟨r - c.val, by omega⟩ : Fin (r + 2)) = k₁.castSucc from Fin.ext (by simp [c]; omega)]
  by_cases hc0 : r - k₁.val = 0
  · have hcv : c.val = 0 := hc0; simp only [hcv, ↓reduceIte, sub_zero]
    rw [show k₁.succ = Fin.last (r + 1) from Fin.ext (by simp; omega), hm_last, sub_zero]
  · have hcv : c.val ≠ 0 := hc0; simp only [hcv, ↓reduceIte]
    let c_prev : Fin (r + 1) := ⟨c.val - 1, by omega⟩
    change m k₁.castSucc - mPad (flCascadeM r m) c_prev.val = m k₁.castSucc - m k₁.succ
    rw [mPad_flCascadeM hm0 c_prev,
      show (⟨r - c_prev.val, by omega⟩ : Fin (r + 2)) = k₁.succ from
        Fin.ext (by simp only [c_prev, c, Fin.val_succ]; omega)]

/-- Inner-level Gaussian amplitude vector $\sigma_i$ (`i : Fin r`, corresponding to hierarchy
step `k = r - 1 - i`, i.e., $\mathcal{U}_{r - i}$). -/
noncomputable def flInnerSigma (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (α : Fin (flGaussDim mDim n)) : ℝ :=
  let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
  match (flGaussEquiv mDim n).symm α with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ()) => √t * flStepA r p q k
  | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p k
  | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q k
lemma flInnerSigma_def (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (α : Fin (flGaussDim mDim n)) :
    flInnerSigma mDim n r p q t i α =
      let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
      match (flGaussEquiv mDim n).symm α with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl ()) => √t * flStepA r p q k
      | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p k
      | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q k := by rfl
@[simp] lemma flInnerSigma_G (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (ij : Fin mDim × Fin n) :
    flInnerSigma mDim n r p q t i (flGaussEquiv mDim n (Sum.inl ij)) = 0 := by
  simp [flInnerSigma_def]
@[simp] lemma flInnerSigma_u4 (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r) :
    flInnerSigma mDim n r p q t i (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) =
      √t * flStepA r p q ⟨r - 1 - i.val, by omega⟩ := by simp [flInnerSigma_def]
@[simp] lemma flInnerSigma_u2 (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (idx : Fin mDim) :
    flInnerSigma mDim n r p q t i (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl idx)))) =
      √(1 - t) * flStepB r p ⟨r - 1 - i.val, by omega⟩ := by simp [flInnerSigma_def]
@[simp] lemma flInnerSigma_h (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (idx : Fin n) :
    flInnerSigma mDim n r p q t i (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr idx)))) =
      √(1 - t) * flStepC r q ⟨r - 1 - i.val, by omega⟩ := by simp [flInnerSigma_def]

/-- Outer quenched Gaussian amplitude vector combining $\sqrt{t} G$ and top hierarchy level
$\mathcal{U}_{r+1}$ (`k = Fin.last r`). -/
noncomputable def flOuterWeight (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (α : Fin (flGaussDim mDim n)) : ℝ :=
  match (flGaussEquiv mDim n).symm α with
  | Sum.inl _ => √t
  | Sum.inr (Sum.inl ()) => √t * flStepA r p q (Fin.last r)
  | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p (Fin.last r)
  | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q (Fin.last r)
lemma flOuterWeight_def (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (α : Fin (flGaussDim mDim n)) :
    flOuterWeight mDim n r p q t α =
      match (flGaussEquiv mDim n).symm α with
      | Sum.inl _ => √t
      | Sum.inr (Sum.inl ()) => √t * flStepA r p q (Fin.last r)
      | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p (Fin.last r)
      | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q (Fin.last r) := by rfl
@[simp] lemma flOuterWeight_G (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (ij : Fin mDim × Fin n) :
    flOuterWeight mDim n r p q t (flGaussEquiv mDim n (Sum.inl ij)) = √t := by
  simp [flOuterWeight_def]
@[simp] lemma flOuterWeight_u4 (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) :
    flOuterWeight mDim n r p q t (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) =
      √t * flStepA r p q (Fin.last r) := by simp [flOuterWeight_def]
@[simp] lemma flOuterWeight_u2 (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (idx : Fin mDim) :
    flOuterWeight mDim n r p q t (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl idx)))) =
      √(1 - t) * flStepB r p (Fin.last r) := by simp [flOuterWeight_def]
@[simp] lemma flOuterWeight_h (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (idx : Fin n) :
    flOuterWeight mDim n r p q t (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr idx)))) =
      √(1 - t) * flStepC r q (Fin.last r) := by simp [flOuterWeight_def]

/-- Explicit fully lifted base energy $D_0^{(i_1, i_2)}$ as a function of
the disorder samples $(G, u^{(4)}, \mathbf{u}^{(2)}, \mathbf{h})$ across all $r + 1$ hierarchy
levels. -/
noncomputable def flBaseEnergy {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ) (u4 : Fin (r + 1) → ℝ)
    (u2 : Fin (r + 1) → Fin mDim → ℝ) (h : Fin (r + 1) → Fin n → ℝ)
    (q_idx : Fin l × Fin l) : ℝ :=
  √t * bilinearHamiltonian G (x q_idx.1) (y q_idx.2) +
    √(1 - t) * vecNorm (x q_idx.1) *
      vecDot (y q_idx.2) (fun i ↦ ∑ k : Fin (r + 1), flStepB r p k * u2 k i) +
    √t * vecNorm (x q_idx.1) * vecNorm (y q_idx.2) *
      (∑ k : Fin (r + 1), flStepA r p q k * u4 k) +
    √(1 - t) * vecNorm (y q_idx.2) *
      vecDot (fun j ↦ ∑ k : Fin (r + 1), flStepC r q k * h k j) (x q_idx.1)
lemma flBaseEnergy_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ) (u4 : Fin (r + 1) → ℝ)
    (u2 : Fin (r + 1) → Fin mDim → ℝ) (h : Fin (r + 1) → Fin n → ℝ) (q_idx : Fin l × Fin l) :
    flBaseEnergy x y r p q t G u4 u2 h q_idx =
      √t * bilinearHamiltonian G (x q_idx.1) (y q_idx.2) +
        √(1 - t) * vecNorm (x q_idx.1) *
          vecDot (y q_idx.2) (fun i ↦ ∑ k : Fin (r + 1), flStepB r p k * u2 k i) +
        √t * vecNorm (x q_idx.1) * vecNorm (y q_idx.2) *
          (∑ k : Fin (r + 1), flStepA r p q k * u4 k) +
        √(1 - t) * vecNorm (y q_idx.2) *
          vecDot (fun j ↦ ∑ k : Fin (r + 1), flStepC r q k * h k j) (x q_idx.1) := by rfl

private lemma sum_fin_rev {r : ℕ} (f : Fin r → ℝ) :
    ∑ i : Fin r, f ⟨r - 1 - i.val, by omega⟩ = ∑ k : Fin r, f k := by
  let e : Fin r ≃ Fin r :=
    { toFun := fun i ↦ ⟨r - 1 - i.val, by omega⟩
      invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by simp; omega)
      right_inv := fun k ↦ Fin.ext (by simp; omega) }
  exact e.sum_comp f

/-- Exact decomposition of the explicit base energy $D_0^{(i_1, i_2)}$ (`flBaseEnergy`) as the
outer `cascadeShift` plus the sum of the $r$ inner `cascadeShift`s. -/
theorem flBaseEnergy_eq_sum_cascadeShift {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (zOuter : Fin (flGaussDim mDim n) → ℝ)
    (zInner : Fin r → Fin (flGaussDim mDim n) → ℝ) (q_idx : Fin l × Fin l) :
    let zLvl : Fin (r + 1) → Fin (flGaussDim mDim n) → ℝ := fun k ↦
      if hk : k.val < r then zInner ⟨r - 1 - k.val, by omega⟩ else zOuter
    flBaseEnergy x y r p q t
      (Matrix.of fun i j ↦ zOuter (flGaussEquiv mDim n (Sum.inl (i, j))))
      (fun k ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))))
      (fun k i ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))
      (fun k j ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) q_idx =
      cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) zOuter q_idx +
        ∑ i : Fin r,
          cascadeShift (flBasisTable x y) (flInnerSigma mDim n r p q t i) (zInner i) q_idx := by
  intro zLvl
  have hz_cast (k : Fin r) : zLvl k.castSucc = zInner ⟨r - 1 - k.val, by omega⟩ := by
    simp [zLvl, k.isLt]
  have hz_last : zLvl (Fin.last r) = zOuter := by simp [zLvl]
  set F_step : Fin (r + 1) → ℝ := fun k ↦
    √t * vecNorm (x q_idx.1) * vecNorm (y q_idx.2) *
      (flStepA r p q k * zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inl ())))) +
    √(1 - t) * vecNorm (x q_idx.1) * ∑ i : Fin mDim, y q_idx.2 i * (flStepB r p k *
      zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i))))) +
    √(1 - t) * vecNorm (y q_idx.2) * ∑ j : Fin n, (flStepC r q k *
      zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) * x q_idx.1 j
  have hout : cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) zOuter q_idx =
      √t * bilinearHamiltonian
          (Matrix.of fun i j ↦ zOuter (flGaussEquiv mDim n (Sum.inl (i, j))))
          (x q_idx.1) (y q_idx.2) + F_step (Fin.last r) := by
    dsimp only [F_step]; rw [hz_last, cascadeShift_def, sum_flGaussDim]
    simp only [flOuterWeight_G, flBasisTable_G, flOuterWeight_u4, flBasisTable_u4,
      flOuterWeight_u2, flBasisTable_u2, flOuterWeight_h, flBasisTable_h,
      bilinearHamiltonian_def, Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum]
    have hG : ∀ x₁ x₂, √t * (y q_idx.2 x₁ * x q_idx.1 x₂) *
        zOuter (flGaussEquiv mDim n (Sum.inl (x₁, x₂))) =
        √t * (y q_idx.2 x₁ * zOuter (flGaussEquiv mDim n (Sum.inl (x₁, x₂))) * x q_idx.1 x₂) :=
      fun _ _ ↦ by ring
    have hu2 : ∀ i, √(1 - t) * flStepB r p (Fin.last r) * (vecNorm (x q_idx.1) * y q_idx.2 i) *
        zOuter (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) =
        √(1 - t) * vecNorm (x q_idx.1) * (y q_idx.2 i * (flStepB r p (Fin.last r) *
          zOuter (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))) := fun _ ↦ by ring
    have hh : ∀ j, √(1 - t) * flStepC r q (Fin.last r) * (vecNorm (y q_idx.2) * x q_idx.1 j) *
        zOuter (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) =
        √(1 - t) * vecNorm (y q_idx.2) * ((flStepC r q (Fin.last r) *
          zOuter (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) * x q_idx.1 j) :=
      fun _ ↦ by ring
    simp_rw [hG, hu2, hh]; ring
  have hinn (idx : Fin r) :
      cascadeShift (flBasisTable x y) (flInnerSigma mDim n r p q t idx) (zInner idx) q_idx =
        F_step (⟨r - 1 - idx.val, by omega⟩ : Fin r).castSucc := by
    set k : Fin r := ⟨r - 1 - idx.val, by omega⟩
    have hk_cast : (⟨r - 1 - idx.val, by omega⟩ : Fin (r + 1)) = k.castSucc := Fin.ext rfl
    have hz_eq : zInner idx = zLvl k.castSucc := by
      rw [hz_cast]; congr 1; exact Fin.ext (by simp [k]; omega)
    dsimp only [F_step]; rw [cascadeShift_def, sum_flGaussDim]
    simp only [flInnerSigma_G, zero_mul, sum_const_zero, zero_add, flInnerSigma_u4,
      flBasisTable_u4, flInnerSigma_u2, flBasisTable_u2, flInnerSigma_h, flBasisTable_h,
      hk_cast, hz_eq, Finset.mul_sum]
    have hu2 : ∀ i, √(1 - t) * flStepB r p k.castSucc * (vecNorm (x q_idx.1) * y q_idx.2 i) *
        zLvl k.castSucc (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) =
        √(1 - t) * vecNorm (x q_idx.1) * (y q_idx.2 i * (flStepB r p k.castSucc *
          zLvl k.castSucc (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))) :=
      fun _ ↦ by ring
    have hh : ∀ j, √(1 - t) * flStepC r q k.castSucc * (vecNorm (y q_idx.2) * x q_idx.1 j) *
        zLvl k.castSucc (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) =
        √(1 - t) * vecNorm (y q_idx.2) * ((flStepC r q k.castSucc *
          zLvl k.castSucc (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) * x q_idx.1 j) :=
      fun _ ↦ by ring
    simp_rw [hu2, hh]; ring
  simp_rw [hinn]; rw [sum_fin_rev (fun k : Fin r ↦ F_step k.castSucc), hout]
  have hsum_F : F_step (Fin.last r) + ∑ k : Fin r, F_step k.castSucc =
      ∑ k : Fin (r + 1), F_step k := by rw [Fin.sum_univ_castSucc, add_comm]
  rw [add_assoc, hsum_F]; dsimp only [F_step]
  simp only [flBaseEnergy_def, vecDot_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (r + 1))) (t := Finset.univ (α := Fin mDim)),
    Finset.sum_comm (s := Finset.univ (α := Fin (r + 1))) (t := Finset.univ (α := Fin n))]
  simp only [Finset.mul_sum, Finset.sum_mul]; ring

/-! ### 3. Partition Cascade $\zeta_r$, Interpolating Functional $\psi$, and Gibbs Expectations -/

/-- Nested partition cascade $\zeta_r$ evaluated at outer disorder
sample `z` representing $(G, \mathcal{U}_{r+1})$. -/
noncomputable def flZeta {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (z : Fin (flGaussDim mDim n) → ℝ) : ℝ :=
  liftedZeta (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
    (flInnerSigma mDim n r p q t)
    (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)

lemma flZeta_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (z : Fin (flGaussDim mDim n) → ℝ) :
    flZeta x y r p q m β s t z =
      liftedZeta (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) := by
  rfl

/-- Fully lifted interpolating free-energy functional $\psi(\mathcal{X}, \mathcal{Y}, \mathbf{p},
\mathbf{q}, \mathbf{m}, \beta, s, t)$. -/
noncomputable def flPsi {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flPsi_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPsi x y r p q m β s t =
      (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Equivalence of `flPsi` with the $\frac{1}{\beta |s| \sqrt{n} \mathbf{m}_r} \mathbb{E}[\log
\zeta_r]$ representation in Eq.. -/
theorem flPsi_eq_log_flZeta {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsi x y r p q m β s t =
      (β * |s| * √(n : ℝ) * m ⟨r, by omega⟩)⁻¹ *
        ∫ z : Fin (flGaussDim mDim n) → ℝ,
          Real.log (flZeta x y r p q m β s t z) ∂gaussVecCascade (flGaussDim mDim n) := by
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  have hpad : mPad (flCascadeM r m) 0 = m ⟨r, by omega⟩ := by
    simpa using mPad_flCascadeM hm0 0
  rw [flPsi_def]
  have hcongr : (∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n)) =
      (m ⟨r, by omega⟩)⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
        Real.log (flZeta x y r p q m β s t z) ∂gaussVecCascade (flGaussDim mDim n) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← hpad, flZeta_def, inv_mul_log_liftedZeta_eq_liftedCascade β s (flBasisTable x y) hmc]
  rw [hcongr, ← mul_assoc, mul_inv_rev, mul_inv_rev]
  ring

private lemma continuous_flInnerSigma_t (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) :
    Continuous (fun t : ℝ ↦ flInnerSigma mDim n r p q t) := by
  refine continuous_pi fun i ↦ continuous_pi fun α ↦ ?_
  simp only [flInnerSigma_def]
  cases (flGaussEquiv mDim n).symm α with
  | inl _ => exact continuous_const
  | inr s =>
    cases s with
    | inl _ => exact Real.continuous_sqrt.mul continuous_const
    | inr s' =>
      cases s' <;> exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        continuous_const

private lemma continuous_flOuterWeight_t (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) :
    Continuous (fun t : ℝ ↦ flOuterWeight mDim n r p q t) := by
  refine continuous_pi fun α ↦ ?_
  simp only [flOuterWeight_def]
  cases (flGaussEquiv mDim n).symm α with
  | inl _ => exact Real.continuous_sqrt
  | inr s =>
    cases s with
    | inl _ => exact Real.continuous_sqrt.mul continuous_const
    | inr s' =>
      cases s' <;> exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        continuous_const

/-- Continuity of `t ↦ flPsi x y r p q m β s t` on `ℝ`. -/
theorem continuous_flPsi_t {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    Continuous (fun t : ℝ ↦ flPsi x y r p q m β s t) := by
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  set N := flGaussDim mDim n; set V := flBasisTable x y
  rw [show (fun t : ℝ ↦ flPsi x y r p q m β s t) = fun t ↦ (β * |s| * √(n : ℝ))⁻¹ *
      ∫ z : Fin N → ℝ, liftedCascade N l β s V r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx)
        ∂gaussVecCascade N from funext fun t ↦ flPsi_def x y r p q m β s t]
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]; intro t₀
  have hσ_cont := continuous_flInnerSigma_t mDim n r p q
  have ha_cont := continuous_flOuterWeight_t mDim n r p q
  obtain ⟨Mσ, hMσ_pos, hσ_ball⟩ :
      ∃ Mσ ≥ 0, ∀ᶠ t in 𝓝 t₀, ‖flInnerSigma mDim n r p q t‖ ≤ Mσ := by
    refine ⟨‖flInnerSigma mDim n r p q t₀‖ + 1, by positivity, ?_⟩
    filter_upwards [hσ_cont.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
    rw [dist_eq_norm] at ht
    linarith [norm_le_norm_sub_add (flInnerSigma mDim n r p q t) (flInnerSigma mDim n r p q t₀)]
  obtain ⟨Ma, hMa_pos, ha_ball⟩ :
      ∃ Ma ≥ 0, ∀ᶠ t in 𝓝 t₀, ‖flOuterWeight mDim n r p q t‖ ≤ Ma := by
    refine ⟨‖flOuterWeight mDim n r p q t₀‖ + 1, by positivity, ?_⟩
    filter_upwards [ha_cont.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
    rw [dist_eq_norm] at ht
    linarith [norm_le_norm_sub_add (flOuterWeight mDim n r p q t) (flOuterWeight mDim n r p q t₀)]
  obtain ⟨K, _, hK_spec⟩ := exists_bound_liftedCascade_zero β s V hmc hMσ_pos
  have hF_meas (t : ℝ) : AEStronglyMeasurable
      (fun z : Fin N → ℝ ↦ liftedCascade N l β s V r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx))
      (gaussVecCascade N) := by
    have hcont_z : Continuous (fun z : Fin N → ℝ ↦
        liftedCascade N l β s V r (flCascadeM r m) (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ (0 : Fin l × Fin l → ℝ) q_idx +
            cascadeShift V (flOuterWeight mDim n r p q t) z q_idx)) :=
      continuous_z_shift V (flOuterWeight mDim n r p q t) 0
        ((continuous_liftedCascade β s V hmc).comp (continuous_const.prodMk continuous_id))
    simpa [zero_add] using hcont_z.aestronglyMeasurable
  have hBound_int : Integrable (fun z : Fin N → ℝ ↦ K + |s * β| * Ma * ‖V‖ * vecAbsSum z)
      (gaussVecCascade N) := by
    refine (((integrable_prodExpAbs 0).const_mul K).add
      ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul (|s * β| * Ma * ‖V‖))).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [prodExpAbs_zero, mul_one, mul_one]
  refine continuousAt_of_dominated
    (bound := fun z : Fin N → ℝ ↦ K + |s * β| * Ma * ‖V‖ * vecAbsSum z)
    (Eventually.of_forall hF_meas) ?_ hBound_int (ae_of_all _ fun z ↦ ?_)
  · filter_upwards [hσ_ball, ha_ball] with t htσ hta
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have h := abs_shift_of_lip β s V
      (abs_liftedCascade_sub_le β s V hmc (flInnerSigma mDim n r p q t))
      (hK_spec (flInnerSigma mDim n r p q t) htσ) hta (R := 0)
      (norm_zero (E := Fin l × Fin l → ℝ)).le z
    simpa [zero_add, mul_zero] using h
  · have hjoint : Continuous (fun t : ℝ ↦
        (flInnerSigma mDim n r p q t,
          fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx)) :=
      hσ_cont.prodMk (continuous_pi fun q_idx ↦
        (continuous_cascadeShift V q_idx).comp (ha_cont.prodMk continuous_const))
    exact ((continuous_liftedCascade β s V hmc).comp hjoint).continuousAt

/-- Continuity of `t ↦ flPsi x y r p q m β s t` on the closed interpolation interval `[0, 1]`. -/
theorem continuousOn_flPsi_t {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    ContinuousOn (fun t : ℝ ↦ flPsi x y r p q m β s t) (Icc 0 1) :=
  (continuous_flPsi_t x y r p q m β s hm).continuousOn

/-- Quenched single-replica Gibbs expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}
\langle \Phi \rangle_{\gamma_{01}^{(r)}}$. -/
noncomputable def flGamma01Expect {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l × Fin l → ℝ) : ℝ :=
  ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flGamma01Expect_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l × Fin l → ℝ) :
    flGamma01Expect x y r p q m β s t Φ =
      ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Quenched within-row conditional pair Gibbs expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}
\langle \Phi \rangle_{\tilde{\gamma}_{02}^{(r)}}$. -/
noncomputable def flGamma02Expect {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) : ℝ :=
  ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flGamma02Expect_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    flGamma02Expect x y r p q m β s t Φ =
      ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Literal paper same-row pair Gibbs expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}
\langle \Phi \rangle_{\gamma_{02}^{(r)}}$. -/
noncomputable def flGamma02PaperExpect {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) : ℝ :=
  ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedExpectSameRowPaper (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flGamma02PaperExpect_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    flGamma02PaperExpect x y r p q m β s t Φ =
      ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedExpectSameRowPaper (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Quenched two-replica nested Gibbs expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}
\langle \Phi_2 \rangle_{\gamma_{\mathrm{lvl}+1}^{(r)}}$ for
`lvl : Fin (r + 1)` representing $\gamma_{\mathrm{lvl}+1}^{(r)}$ (`c = r - lvl.val`). -/
noncomputable def flGammaLevelExpect {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) : ℝ :=
  ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - lvl.val) (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ₂
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flGammaLevelExpect_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl Φ₂ =
      ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - lvl.val)
          (flCascadeM r m) (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ₂
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Partial-derivative functional $\phi^{(k_1 + 1, \mathbf{p})}$ for
interior level `k₁ : Fin r` (differentiating in $\mathbf{p}_{k_1 + 1}$). -/
noncomputable def flPhiP {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin r) : ℝ :=
  -(1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) -
    t * q k₁.succ.castSucc * (m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦
          vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2))

lemma flPhiP_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin r) :
    flPhiP x y r p q m β s t k₁ =
      -(1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) *
          flGammaLevelExpect x y r p q m β s t k₁.succ
            (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) -
        t * q k₁.succ.castSucc * (m k₁.succ.castSucc - m k₁.succ.succ) *
          flGammaLevelExpect x y r p q m β s t k₁.succ
            (fun q₁ q₂ ↦
              vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) := by rfl

/-- Partial-derivative functional $\phi^{(k_1 + 1, \mathbf{q})}$ for
interior level `k₁ : Fin r` (differentiating in $\mathbf{q}_{k_1 + 1}$). -/
noncomputable def flPhiQ {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin r) : ℝ :=
  -(1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) -
    t * p k₁.succ.castSucc * (m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦
          vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2))

lemma flPhiQ_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin r) :
    flPhiQ x y r p q m β s t k₁ =
      -(1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) *
          flGammaLevelExpect x y r p q m β s t k₁.succ
            (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) -
        t * p k₁.succ.castSucc * (m k₁.succ.castSucc - m k₁.succ.succ) *
          flGammaLevelExpect x y r p q m β s t k₁.succ
            (fun q₁ q₂ ↦
              vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) := by rfl

/-- Level-$k_1$ overlap fluctuation functional $\phi_{k_1 + 1}^{(r)}$ for
`k₁ : Fin (r + 1)`. -/
noncomputable def flPhiLevel {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin (r + 1)) : ℝ :=
  -s * (m k₁.castSucc - m k₁.succ) *
    flGammaLevelExpect x y r p q m β s t k₁
      (fun q₁ q₂ ↦
        (p k₁.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1)) *
          (q k₁.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) - vecDot (y q₂.2) (y q₁.2)))

lemma flPhiLevel_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (k₁ : Fin (r + 1)) :
    flPhiLevel x y r p q m β s t k₁ =
      -s * (m k₁.castSucc - m k₁.succ) *
        flGammaLevelExpect x y r p q m β s t k₁
          (fun q₁ q₂ ↦
            (p k₁.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1)) *
              (q k₁.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
                vecDot (y q₂.2) (y q₁.2))) := by rfl

/-- Single-replica boundary term $\phi_{01}^{(r)}$. -/
noncomputable def flPhi01 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (1 - p 0) * (1 - q 0) *
    flGamma01Expect x y r p q m β s t
      (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2)

lemma flPhi01_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPhi01 x y r p q m β s t =
      (1 - p 0) * (1 - q 0) *
        flGamma01Expect x y r p q m β s t
          (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) := by rfl

/-- True within-row boundary term $\phi_{02}^{(r)}$ in Theorem 2 (with repaired sign
$-(s - 1)(1 - \mathbf{p}_0)$ and within-row conditional pair weight $\tilde{\gamma}_{02}^{(r)}$). -/
noncomputable def flPhi02 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  -(s - 1) * (1 - p 0) *
    flGamma02Expect x y r p q m β s t
      (fun i₁ i₂ p₂ ↦
        vecNorm (x i₁) ^ 2 * (q 0 * vecNorm (y i₂) * vecNorm (y p₂) - vecDot (y p₂) (y i₂)))

lemma flPhi02_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPhi02 x y r p q m β s t =
      -(s - 1) * (1 - p 0) *
        flGamma02Expect x y r p q m β s t
          (fun i₁ i₂ p₂ ↦
            vecNorm (x i₁) ^ 2 *
              (q 0 * vecNorm (y i₂) * vecNorm (y p₂) - vecDot (y p₂) (y i₂))) := by rfl

/-- Literal printed formula for $\phi_{02}^{(r)}$ in Eq., line 1693, using
$+(s - 1)(1 - \mathbf{p}_0)$ and `flGamma02PaperExpect`. -/
noncomputable def flPhi02Paper {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (s - 1) * (1 - p 0) *
    flGamma02PaperExpect x y r p q m β s t
      (fun i₁ i₂ p₂ ↦
        vecNorm (x i₁) ^ 2 * (q 0 * vecNorm (y i₂) * vecNorm (y p₂) - vecDot (y p₂) (y i₂)))

lemma flPhi02Paper_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPhi02Paper x y r p q m β s t =
      (s - 1) * (1 - p 0) *
        flGamma02PaperExpect x y r p q m β s t
          (fun i₁ i₂ p₂ ↦
            vecNorm (x i₁) ^ 2 *
              (q 0 * vecNorm (y i₂) * vecNorm (y p₂) - vecDot (y p₂) (y i₂))) := by rfl

/-! ### 4. Unified Channel-Sum Master Derivative Formula -/

private lemma integrable_bdd_gauss {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) : Integrable g (gaussVecCascade N) := by
  refine ((integrable_prodExpAbs 0).const_mul B).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, prodExpAbs_zero, mul_one]; exact hB z
private lemma integrable_flExpect1 {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (Φ : Fin l × Fin l → ℝ) :
    Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
      liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ)
      (gaussVecCascade (flGaussDim mDim n)) :=
  integrable_bdd_gauss
    (by
      simpa [zero_add] using continuous_z_shift (flBasisTable x y)
        (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpect β s (flBasisTable x y)
          (flCascadeM_pos hm) Φ).comp (continuous_const.prodMk continuous_id)))
    fun _ ↦ abs_liftedExpect_le β s (flBasisTable x y) (flCascadeM_pos hm) _ _ Φ
private lemma integrable_flExpectSR {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (Φ : Fin l → Fin l → Fin l → ℝ) :
    Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
      liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ)
      (gaussVecCascade (flGaussDim mDim n)) :=
  integrable_bdd_gauss
    (by
      simpa [zero_add] using continuous_z_shift (flBasisTable x y)
        (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpectSameRow β s (flBasisTable x y)
          (flCascadeM_pos hm) Φ).comp (continuous_const.prodMk continuous_id)))
    fun _ ↦ abs_liftedExpectSameRow_le β s (flBasisTable x y) (flCascadeM_pos hm) _ _ Φ
private lemma integrable_flExpect2 {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r c : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
      liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r c (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ₂)
      (gaussVecCascade (flGaussDim mDim n)) :=
  integrable_bdd_gauss
    (by
      simpa [zero_add] using continuous_z_shift (flBasisTable x y)
        (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpect2 (c := c) β s (flBasisTable x y)
          (flCascadeM_pos hm) Φ₂).comp (continuous_const.prodMk continuous_id)))
    fun _ ↦ abs_liftedExpect2_le β s (flBasisTable x y) (flCascadeM_pos hm) _ _ Φ₂
private lemma flGamma01Expect_linear {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (Φ : ι → Fin l × Fin l → ℝ) :
    ∑ j ∈ S, w j * flGamma01Expect x y r p q m β s t (Φ j) =
      flGamma01Expect x y r p q m β s t (fun q_idx ↦ ∑ j ∈ S, w j * Φ j q_idx) := by
  simp_rw [flGamma01Expect_def, ← integral_const_mul, ← liftedExpect_smul]
  rw [← integral_finsetSum S fun j _ ↦ integrable_flExpect1 x y r p q m β s t hm _]
  exact integral_congr_ae (ae_of_all _ fun _ ↦
    (liftedExpect_finsetSum β s (flBasisTable x y) (flCascadeM_pos hm) _ _ S _).symm)
private lemma flGamma02Expect_linear {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (Φ : ι → Fin l → Fin l → Fin l → ℝ) :
    ∑ j ∈ S, w j * flGamma02Expect x y r p q m β s t (Φ j) =
      flGamma02Expect x y r p q m β s t (fun i₁ i₂ p₂ ↦ ∑ j ∈ S, w j * Φ j i₁ i₂ p₂) := by
  simp_rw [flGamma02Expect_def, ← integral_const_mul, ← liftedExpectSameRow_smul]
  rw [← integral_finsetSum S fun j _ ↦ integrable_flExpectSR x y r p q m β s t hm _]
  exact integral_congr_ae (ae_of_all _ fun _ ↦
    (liftedExpectSameRow_finsetSum β s (flBasisTable x y) (flCascadeM_pos hm) _ _ S _).symm)
private lemma flGammaLevelExpect_linear {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (Φ₂ : ι → (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    ∑ j ∈ S, w j * flGammaLevelExpect x y r p q m β s t lvl (Φ₂ j) =
      flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ ∑ j ∈ S, w j * Φ₂ j q₁ q₂) := by
  simp_rw [flGammaLevelExpect_def, ← integral_const_mul, ← liftedExpect2_smul_right]
  rw [← integral_finsetSum S fun j _ ↦ integrable_flExpect2 x y r (r - lvl.val) p q m β s t hm _]
  exact integral_congr_ae (ae_of_all _ fun _ ↦
    (liftedExpect2_finsetSum β s (flBasisTable x y) (flCascadeM_pos hm) _ _ S _).symm)

/-- Within-row kernel $K_{02}(w_{AC}, w_{GB})(i_1, i_2, p_2)$ appearing in Gaussian IBP. -/
noncomputable def flK02 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (wAC wGB : ℝ) (i₁ i₂ p₂ : Fin l) : ℝ :=
  vecNorm (x i₁) ^ 2 * (wAC * vecNorm (y i₂) * vecNorm (y p₂) + wGB * vecDot (y p₂) (y i₂))

lemma flK02_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (wAC wGB : ℝ) (i₁ i₂ p₂ : Fin l) :
    flK02 x y wAC wGB i₁ i₂ p₂ =
      vecNorm (x i₁) ^ 2 *
        (wAC * vecNorm (y i₂) * vecNorm (y p₂) + wGB * vecDot (y p₂) (y i₂)) := by rfl

/-- Two-replica kernel $K_2(w_G, w_A, w_B, w_C)(q_1, q_2)$ appearing in Gaussian IBP. -/
noncomputable def flK2 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (wG wA wB wC : ℝ) (q₁ q₂ : Fin l × Fin l) : ℝ :=
  wG * (vecDot (y q₂.2) (y q₁.2) * vecDot (x q₂.1) (x q₁.1)) +
    wA * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) +
    wB * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) +
    wC * (vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₂.1) (x q₁.1))

lemma flK2_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (wG wA wB wC : ℝ) (q₁ q₂ : Fin l × Fin l) :
    flK2 x y wG wA wB wC q₁ q₂ =
      wG * (vecDot (y q₂.2) (y q₁.2) * vecDot (x q₂.1) (x q₁.1)) +
        wA * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) +
        wB * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) +
        wC * (vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₂.1) (x q₁.1)) := by rfl

private noncomputable def flIbpCoord {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (P : Fin (r + 1) → Prop) [DecidablePred P] (α : Fin (flGaussDim mDim n))
    (z : Fin (flGaussDim mDim n) → ℝ) : ℝ :=
  let D : Fin l × Fin l → ℝ := fun q_idx ↦
    (0 : ℝ) + cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx
  liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t) D
      (fun q_idx ↦ flBasisTable x y α q_idx * flBasisTable x y α q_idx) +
    (s - 1) * liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r
      (flCascadeM r m) (flInnerSigma mDim n r p q t) D
      (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂)) -
    s * ∑ c : Fin (r + 1), if P c then
      parisiDeltaM r (flCascadeM r m) c *
        liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r c (flCascadeM r m)
          (flInnerSigma mDim n r p q t) D
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂)
    else 0

private lemma sum_channel_ibp_eq {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (P : Fin (r + 1) → Prop) [DecidablePred P]
    {w : Fin (flGaussDim mDim n) → ℝ} {wG wA wB wC : ℝ}
    (hwG : ∀ ij, w (flGaussEquiv mDim n (Sum.inl ij)) = wG)
    (hwA : w (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) = wA)
    (hwB : ∀ i, w (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) = wB)
    (hwC : ∀ j, w (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) = wC) :
    (∑ α : Fin (flGaussDim mDim n), s * β ^ 2 * w α *
      ∫ z : Fin (flGaussDim mDim n) → ℝ,
        flIbpCoord x y r p q m β s t P α z ∂gaussVecCascade (flGaussDim mDim n)) =
    s * β ^ 2 * (
      (wG + wA + wB + wC) *
        flGamma01Expect x y r p q m β s t
          (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
      (s - 1) * flGamma02Expect x y r p q m β s t (flK02 x y (wA + wC) (wG + wB)) -
      s * ∑ lvl : Fin (r + 1), if P ⟨r - lvl.val, by omega⟩ then
        (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl (flK2 x y wG wA wB wC)
      else 0) := by
  have hcoord (α : Fin (flGaussDim mDim n)) :
      (∫ z : Fin (flGaussDim mDim n) → ℝ,
        flIbpCoord x y r p q m β s t P α z ∂gaussVecCascade (flGaussDim mDim n)) =
      flGamma01Expect x y r p q m β s t
          (fun q_idx ↦ flBasisTable x y α q_idx * flBasisTable x y α q_idx) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂)) -
        s * ∑ lvl : Fin (r + 1), if P ⟨r - lvl.val, by omega⟩ then
          (m lvl.castSucc - m lvl.succ) *
            flGammaLevelExpect x y r p q m β s t lvl
              (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂) else 0 := by
    set f₁ : (Fin (flGaussDim mDim n) → ℝ) → ℝ := fun z ↦
      liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
        (fun q_idx ↦ flBasisTable x y α q_idx * flBasisTable x y α q_idx)
    set f₂ : (Fin (flGaussDim mDim n) → ℝ) → ℝ := fun z ↦
      (s - 1) * liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r
        (flCascadeM r m) (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
        (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂))
    set fc : Fin (r + 1) → (Fin (flGaussDim mDim n) → ℝ) → ℝ := fun c z ↦
      if P c then parisiDeltaM r (flCascadeM r m) c *
        liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r c (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂) else 0
    have hI1 := integrable_flExpect1 x y r p q m β s t hm
      (fun q_idx ↦ flBasisTable x y α q_idx * flBasisTable x y α q_idx)
    have hI2 := (integrable_flExpectSR x y r p q m β s t hm
      (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂))).const_mul (s - 1)
    have hIc (c : Fin (r + 1)) : Integrable (fc c) (gaussVecCascade (flGaussDim mDim n)) := by
      by_cases hPc : P c
      · simpa [fc, hPc] using (integrable_flExpect2 x y r c.val p q m β s t hm
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂)).const_mul _
      · simp [fc, hPc]
    have hfl_eq : (fun z ↦ flIbpCoord x y r p q m β s t P α z) =
        fun z ↦ (f₁ z + f₂ z) - s * ∑ c : Fin (r + 1), fc c z := by
      ext z; simp only [flIbpCoord, zero_add, f₁, f₂, fc]
    rw [hfl_eq,
      integral_sub (f := fun z ↦ f₁ z + f₂ z) (g := fun z ↦ s * ∑ c : Fin (r + 1), fc c z)
        (hI1.add hI2) ((integrable_finsetSum Finset.univ fun c _ ↦ hIc c).const_mul s),
      integral_add (f := f₁) (g := f₂) hI1 hI2, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun c _ ↦ hIc c, ← flGamma01Expect_def, ← flGamma02Expect_def]
    congr 2
    let e : Fin (r + 1) ≃ Fin (r + 1) :=
      { toFun := fun lvl ↦ ⟨r - lvl.val, by omega⟩, invFun := fun c ↦ ⟨r - c.val, by omega⟩
        left_inv := fun _ ↦ Fin.ext (by simp; omega)
        right_inv := fun _ ↦ Fin.ext (by simp; omega) }
    rw [← e.sum_comp (fun c : Fin (r + 1) ↦ ∫ a, fc c a ∂gaussVecCascade (flGaussDim mDim n))]
    refine Finset.sum_congr rfl fun lvl _ ↦ ?_
    change (∫ a, fc ⟨r - lvl.val, by omega⟩ a ∂gaussVecCascade (flGaussDim mDim n)) = _
    dsimp only [fc]
    by_cases hPl : P ⟨r - lvl.val, by omega⟩
    · simp only [hPl, ↓reduceIte, integral_const_mul,
        parisiDeltaM_flCascadeM hm0 hm_last lvl, flGammaLevelExpect_def]
    · simp only [hPl, ↓reduceIte, integral_zero]
  simp_rw [hcoord, mul_assoc (s * β ^ 2), ← Finset.mul_sum]; congr 1
  have hstep1 (α : Fin (flGaussDim mDim n)) : w α * (s * ∑ lvl : Fin (r + 1),
      if P ⟨r - lvl.val, by omega⟩ then (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂) else 0) =
      s * ∑ lvl : Fin (r + 1), if P ⟨r - lvl.val, by omega⟩ then (m lvl.castSucc - m lvl.succ) *
        (w α * flGammaLevelExpect x y r p q m β s t lvl
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂)) else 0 := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lvl _ ↦ ?_
    split_ifs <;> ring
  have hS1 : (∑ α, w α * flGamma01Expect x y r p q m β s t
      (fun q_idx ↦ flBasisTable x y α q_idx * flBasisTable x y α q_idx)) =
      (wG + wA + wB + wC) * flGamma01Expect x y r p q m β s t
        (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) := by
    rw [flGamma01Expect_linear x y r p q m β s t hm,
      show (wG + wA + wB + wC) * flGamma01Expect x y r p q m β s t
        (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) =
        ∑ _i ∈ ({0} : Finset ℕ), (wG + wA + wB + wC) * flGamma01Expect x y r p q m β s t
          (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) by simp,
      flGamma01Expect_linear x y r p q m β s t hm]
    congr 1; ext q_idx; rw [Finset.sum_singleton, sum_flGaussDim]
    simp only [hwG, hwA, hwB, hwC, ← Finset.mul_sum, sum_flBasisTable_G, flBasisTable_u4_mul,
      sum_flBasisTable_u2, sum_flBasisTable_h, vecDot_self_eq_vecNorm_sq]; ring
  have hS2 : (∑ α, w α * flGamma02Expect x y r p q m β s t
      (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂))) =
      flGamma02Expect x y r p q m β s t (flK02 x y (wA + wC) (wG + wB)) := by
    rw [flGamma02Expect_linear x y r p q m β s t hm]; congr 1; ext i₁ i₂ p₂; rw [sum_flGaussDim]
    simp only [flK02, hwG, hwA, hwB, hwC, ← Finset.mul_sum, sum_flBasisTable_G, flBasisTable_u4_mul,
      sum_flBasisTable_u2, sum_flBasisTable_h, vecDot_self_eq_vecNorm_sq]; ring
  have hS3 (lvl : Fin (r + 1)) : (∑ α, w α * flGammaLevelExpect x y r p q m β s t lvl
      (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂)) =
      flGammaLevelExpect x y r p q m β s t lvl (flK2 x y wG wA wB wC) := by
    rw [flGammaLevelExpect_linear x y r p q m β s t lvl hm]; congr 1; ext q₁ q₂; rw [sum_flGaussDim]
    simp only [flK2, hwG, hwA, hwB, hwC, ← Finset.mul_sum, sum_flBasisTable_G, flBasisTable_u4_mul,
      sum_flBasisTable_u2, sum_flBasisTable_h]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmul2 : (∑ α : Fin (flGaussDim mDim n), w α * ((s - 1) * flGamma02Expect x y r p q m β s t
      (fun i₁ i₂ p₂ ↦ flBasisTable x y α (i₁, i₂) * flBasisTable x y α (i₁, p₂)))) =
      (s - 1) * flGamma02Expect x y r p q m β s t (flK02 x y (wA + wC) (wG + wB)) := by
    rw [← hS2, Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hmul3 : (∑ α : Fin (flGaussDim mDim n), w α * (s * ∑ lvl : Fin (r + 1),
      if P ⟨r - lvl.val, by omega⟩ then (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (fun q₁ q₂ ↦ flBasisTable x y α q₁ * flBasisTable x y α q₂) else 0)) =
      s * ∑ lvl : Fin (r + 1), if P ⟨r - lvl.val, by omega⟩ then (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl (flK2 x y wG wA wB wC) else 0 := by
    simp_rw [hstep1, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm (s := Finset.univ (α := Fin (flGaussDim mDim n)))]
    refine Finset.sum_congr rfl fun lvl _ ↦ ?_
    by_cases hPl : P ⟨r - lvl.val, by omega⟩
    · simp only [hPl, ↓reduceIte, ← Finset.mul_sum, hS3 lvl]
    · simp [hPl]
  rw [hS1, hmul2, hmul3]

/-- Unified Gaussian integration-by-parts derivative formula for the quenched `liftedCascade`
expectation along any differentiable parameter curve `u ↦ (p_u u, q_u u, t_u u)` with locally
bounded channel amplitude derivatives. -/
theorem hasDerivAt_flCascade_master {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    {p_u q_u : ℝ → Fin (r + 2) → ℝ} {t_u : ℝ → ℝ}
    {dG : ℝ → ℝ} {dA dB dC : ℝ → Fin (r + 1) → ℝ}
    {u₀ η C_bnd wG : ℝ} {wA wB wC : Fin (r + 1) → ℝ} (hη : 0 < η)
    (hp0 : p_u u₀ = p) (hq0 : q_u u₀ = q) (ht0 : t_u u₀ = t)
    (hdG : ∀ u ∈ Metric.ball u₀ η, HasDerivAt (fun v ↦ √(t_u v)) (dG u) u)
    (hdA : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(t_u v) * flStepA r (p_u v) (q_u v) k) (dA u k) u)
    (hdB : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepB r (p_u v) k) (dB u k) u)
    (hdC : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepC r (q_u v) k) (dC u k) u)
    (hBnd : ∀ u ∈ Metric.ball u₀ η, |dG u| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |dB u k| ≤ C_bnd ∧ |dC u k| ≤ C_bnd)
    (hwG : dG u₀ * √t = wG)
    (hwA : ∀ k, dA u₀ k * (√t * flStepA r p q k) = wA k)
    (hwB : ∀ k, dB u₀ k * (√(1 - t) * flStepB r p k) = wB k)
    (hwC : ∀ k, dC u₀ k * (√(1 - t) * flStepC r q k) = wC k) :
    HasDerivAt (fun u ↦ ∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
        (fun q_idx ↦ cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
      ∂gaussVecCascade (flGaussDim mDim n))
      (s * β ^ 2 * (
        (wG + ∑ k : Fin (r + 1), (wA k + wB k + wC k)) *
          flGamma01Expect x y r p q m β s t
            (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (wG + ∑ k : Fin (r + 1), wB k)) -
        s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl
            (flK2 x y wG (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0)))) u₀ := by
  have hmc := flCascadeM_pos hm
  set a' : ℝ → Fin (flGaussDim mDim n) → ℝ := fun u α ↦
    match (flGaussEquiv mDim n).symm α with
    | Sum.inl _ => dG u | Sum.inr (Sum.inl ()) => dA u (Fin.last r)
    | Sum.inr (Sum.inr (Sum.inl _)) => dB u (Fin.last r)
    | Sum.inr (Sum.inr (Sum.inr _)) => dC u (Fin.last r)
  set σ' : ℝ → Fin r → Fin (flGaussDim mDim n) → ℝ := fun u i α ↦
    let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
    match (flGaussEquiv mDim n).symm α with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl ()) => dA u k
    | Sum.inr (Sum.inr (Sum.inl _)) => dB u k | Sum.inr (Sum.inr (Sum.inr _)) => dC u k
  have hC0 : 0 ≤ max C_bnd 0 := le_max_right _ _
  have hibp := hasDerivAt_integral_liftedCascade_ibp β s (flBasisTable x y) hmc
    (a := fun u ↦ flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) (a' := a')
    (σ := fun u ↦ flInnerSigma mDim n r (p_u u) (q_u u) (t_u u)) (σ' := σ')
    (D := fun _ _ ↦ (0 : ℝ)) (D' := fun _ _ ↦ (0 : ℝ)) (t₀ := u₀) hη
    (fun α u hu ↦ by
      simp only [flOuterWeight_def, a']
      rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      exacts [hdG u hu, hdA _ u hu, hdB _ u hu, hdC _ u hu])
    (fun i α u hu ↦ by
      simp only [flInnerSigma_def, σ']
      rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      exacts [hasDerivAt_const u 0, hdA _ u hu, hdB _ u hu, hdC _ u hu])
    (fun _ u _ ↦ hasDerivAt_const u (0 : ℝ))
    ⟨max C_bnd 0, fun u hu α ↦ by
      dsimp only [a']; rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · exact (hBnd u hu).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.2.trans (le_max_left _ _)⟩
    ⟨max C_bnd 0, fun u hu i α ↦ by
      dsimp only [σ']; rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · rw [abs_zero]; exact hC0
      · exact ((hBnd u hu).2 _).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.2.trans (le_max_left _ _)⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
  have hfn_eq : (fun u ↦ ∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
        (fun q_idx ↦ (0 : ℝ) + cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
      ∂gaussVecCascade (flGaussDim mDim n)) =
      fun u ↦ ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
          (fun q_idx ↦ cascadeShift (flBasisTable x y)
            (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n) := by
    ext u; exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [zero_add])
  rw [hfn_eq] at hibp; simp only [hp0, hq0, ht0] at hibp; refine hibp.congr_deriv ?_
  have hD0 : s * β * (∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedExpect (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ (0 : ℝ) + cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r p q t) z q_idx) (fun _ ↦ (0 : ℝ))
      ∂gaussVecCascade (flGaussDim mDim n)) = 0 := by
    simp_rw [liftedExpect_const β s (flBasisTable x y) hmc, integral_zero, mul_zero]
  rw [hD0, zero_add]
  have hout := sum_channel_ibp_eq x y r p q m β s t hm0 hm_last hm (fun _ ↦ True)
    (w := fun α ↦ a' u₀ α * flOuterWeight mDim n r p q t α)
    (wG := wG) (wA := wA (Fin.last r)) (wB := wB (Fin.last r)) (wC := wC (Fin.last r))
    (fun _ ↦ by simp [a', hwG]) (by simp [a', hwA])
    (fun _ ↦ by simp [a', hwB]) (fun _ ↦ by simp [a', hwC])
  simp only [flIbpCoord, ↓reduceIte] at hout
  have hmul_out : ∀ α R, s * β ^ 2 * a' u₀ α * flOuterWeight mDim n r p q t α * R =
      s * β ^ 2 * (a' u₀ α * flOuterWeight mDim n r p q t α) * R := fun _ _ ↦ by ring
  simp_rw [hmul_out]; rw [hout]
  have hinn (i : Fin r) : (∑ α : Fin (flGaussDim mDim n),
      s * β ^ 2 * σ' u₀ i α * flInnerSigma mDim n r p q t i α *
        ∫ z : Fin (flGaussDim mDim n) → ℝ, flIbpCoord x y r p q m β s t
          (fun c ↦ i.val < c.val) α z ∂gaussVecCascade (flGaussDim mDim n)) =
      let k : Fin r := ⟨r - 1 - i.val, by omega⟩
      s * β ^ 2 * (
        (wA k.castSucc + wB k.castSucc + wC k.castSucc) *
          flGamma01Expect x y r p q m β s t
            (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) -
        s * ∑ lvl : Fin (r + 1), if lvl ≤ k.castSucc then (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl
            (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) else 0) := by
    set k : Fin r := ⟨r - 1 - i.val, by omega⟩
    have hk_cast : (⟨r - 1 - i.val, by omega⟩ : Fin (r + 1)) = k.castSucc := Fin.ext rfl
    have hmul_in : ∀ α R, s * β ^ 2 * σ' u₀ i α * flInnerSigma mDim n r p q t i α * R =
        s * β ^ 2 * (σ' u₀ i α * flInnerSigma mDim n r p q t i α) * R := fun _ _ ↦ by ring
    simp_rw [hmul_in]
    have hi := sum_channel_ibp_eq x y r p q m β s t hm0 hm_last hm (fun c ↦ i.val < c.val)
      (w := fun α ↦ σ' u₀ i α * flInnerSigma mDim n r p q t i α)
      (wG := 0) (wA := wA k.castSucc) (wB := wB k.castSucc) (wC := wC k.castSucc)
      (fun _ ↦ by simp [σ']) (by simp [σ', hk_cast, hwA])
      (fun _ ↦ by simp [σ', hk_cast, hwB]) (fun _ ↦ by simp [σ', hk_cast, hwC])
    simp only [zero_add] at hi; rw [hi]; congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun lvl _ ↦ ?_
    have hiff : (i.val < r - lvl.val) ↔ lvl ≤ k.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, k]; omega
    by_cases hle : lvl ≤ k.castSucc <;> simp [hiff, hle]
  have hinner_eq : (∑ i : Fin r, ∑ α : Fin (flGaussDim mDim n),
      s * β ^ 2 * σ' u₀ i α * flInnerSigma mDim n r p q t i α *
        ∫ z : Fin (flGaussDim mDim n) → ℝ, flIbpCoord x y r p q m β s t
          (fun c ↦ i.val < c.val) α z ∂gaussVecCascade (flGaussDim mDim n)) =
      ∑ k : Fin r, s * β ^ 2 * (
        (wA k.castSucc + wB k.castSucc + wC k.castSucc) *
          flGamma01Expect x y r p q m β s t
            (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) -
        s * ∑ lvl : Fin (r + 1), if lvl ≤ k.castSucc then (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl
            (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) else 0) := by
    simp only [hinn]
    exact sum_fin_rev (fun k : Fin r ↦ s * β ^ 2 * (
      (wA k.castSucc + wB k.castSucc + wC k.castSucc) *
        flGamma01Expect x y r p q m β s t
          (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
      (s - 1) * flGamma02Expect x y r p q m β s t
        (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) -
      s * ∑ lvl : Fin (r + 1), if lvl ≤ k.castSucc then (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) else 0))
  change _ + (∑ i : Fin r, ∑ α : Fin (flGaussDim mDim n),
      s * β ^ 2 * σ' u₀ i α * flInnerSigma mDim n r p q t i α *
        ∫ z : Fin (flGaussDim mDim n) → ℝ, flIbpCoord x y r p q m β s t
          (fun c ↦ i.val < c.val) α z ∂gaussVecCascade (flGaussDim mDim n)) = _
  rw [hinner_eq, ← Finset.mul_sum, ← mul_add]; congr 1
  set G01 := flGamma01Expect x y r p q m β s t
    (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2)
  have h1 : (wG + wA (Fin.last r) + wB (Fin.last r) + wC (Fin.last r)) * G01 +
      (∑ k : Fin r, (wA k.castSucc + wB k.castSucc + wC k.castSucc)) * G01 =
      (wG + ∑ k : Fin (r + 1), (wA k + wB k + wC k)) * G01 := by
    rw [← add_mul]; congr 1; rw [Fin.sum_univ_castSucc]; ring
  have h2 : flGamma02Expect x y r p q m β s t
        (flK02 x y (wA (Fin.last r) + wC (Fin.last r)) (wG + wB (Fin.last r))) +
      ∑ k : Fin r, flGamma02Expect x y r p q m β s t
        (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) =
      flGamma02Expect x y r p q m β s t
        (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (wG + ∑ k : Fin (r + 1), wB k)) := by
    rw [show ∑ k : Fin r, flGamma02Expect x y r p q m β s t
        (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) =
        ∑ k : Fin r, (1 : ℝ) * flGamma02Expect x y r p q m β s t
          (flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc)) from
      Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm, flGamma02Expect_linear x y r p q m β s t hm]
    have hadd := flGamma02Expect_linear x y r p q m β s t hm ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℝ))
      (fun idx ↦ if idx = 0 then
          flK02 x y (wA (Fin.last r) + wC (Fin.last r)) (wG + wB (Fin.last r))
        else fun i₁ i₂ p₂ ↦ ∑ k : Fin r, (1 : ℝ) *
          flK02 x y (wA k.castSucc + wC k.castSucc) (wB k.castSucc) i₁ i₂ p₂)
    simp only [Finset.sum_pair zero_ne_one, ↓reduceIte, one_ne_zero, one_mul] at hadd
    simp only [one_mul] at hadd ⊢; rw [hadd]; congr 1; ext i₁ i₂ p₂
    simp only [flK02, Fin.sum_univ_castSucc, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]; ring
  have h3 (lvl : Fin (r + 1)) :
      flGammaLevelExpect x y r p q m β s t lvl
        (flK2 x y wG (wA (Fin.last r)) (wB (Fin.last r)) (wC (Fin.last r))) +
      ∑ k : Fin r, (if lvl ≤ k.castSucc then (1 : ℝ) else 0) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) =
      flGammaLevelExpect x y r p q m β s t lvl
        (flK2 x y wG (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0)) := by
    rw [flGammaLevelExpect_linear x y r p q m β s t lvl hm]
    have hadd := flGammaLevelExpect_linear x y r p q m β s t lvl hm ({0, 1} : Finset ℕ)
      (fun _ ↦ (1 : ℝ)) (fun idx ↦ if idx = 0 then
          flK2 x y wG (wA (Fin.last r)) (wB (Fin.last r)) (wC (Fin.last r))
        else fun q₁ q₂ ↦ ∑ k : Fin r, (if lvl ≤ k.castSucc then (1 : ℝ) else 0) *
          flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc) q₁ q₂)
    simp only [Finset.sum_pair zero_ne_one, ↓reduceIte, one_ne_zero, one_mul] at hadd
    rw [hadd]; congr 1; ext q₁ q₂
    simp only [flK2, Fin.sum_univ_castSucc, Fin.le_last lvl, ↓reduceIte, zero_mul, zero_add]
    have hsum_k : ∀ (wX : Fin (r + 1) → ℝ) (v : ℝ),
        (∑ k : Fin r, (if lvl ≤ k.castSucc then (1 : ℝ) else 0) * (wX k.castSucc * v)) =
          (∑ k : Fin r, if lvl ≤ k.castSucc then wX k.castSucc else 0) * v := by
      intro wX v; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    simp only [mul_add, Finset.sum_add_distrib, hsum_k]; ring
  have h3_sum : (∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y wG (wA (Fin.last r)) (wB (Fin.last r)) (wC (Fin.last r)))) +
      (∑ k : Fin r, ∑ lvl : Fin (r + 1), if lvl ≤ k.castSucc then
        (m lvl.castSucc - m lvl.succ) * flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) else 0) =
      ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y wG (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0)) := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin r)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lvl _ ↦ ?_
    rw [← h3 lvl, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum] at h1 h2 ⊢
  have h3_sum' : (∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y wG (wA (Fin.last r)) (wB (Fin.last r)) (wC (Fin.last r)))) +
      (∑ k : Fin r, ∑ lvl : Fin (r + 1), if lvl ≤ k.castSucc then
        (m lvl.castSucc - m lvl.succ) * flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (wA k.castSucc) (wB k.castSucc) (wC k.castSucc)) else 0) = _ := h3_sum
  linear_combination h1 + (s - 1) * h2 - s * h3_sum'

/-- Unified Gaussian integration-by-parts derivative formula for `flPsi` along any differentiable
parameter curve `u ↦ (p_u u, q_u u, t_u u)`. -/
theorem hasDerivAt_flPsi_master {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    {p_u q_u : ℝ → Fin (r + 2) → ℝ} {t_u : ℝ → ℝ}
    {dG : ℝ → ℝ} {dA dB dC : ℝ → Fin (r + 1) → ℝ}
    {u₀ η C_bnd wG : ℝ} {wA wB wC : Fin (r + 1) → ℝ} (hη : 0 < η)
    (hp0 : p_u u₀ = p) (hq0 : q_u u₀ = q) (ht0 : t_u u₀ = t)
    (hdG : ∀ u ∈ Metric.ball u₀ η, HasDerivAt (fun v ↦ √(t_u v)) (dG u) u)
    (hdA : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(t_u v) * flStepA r (p_u v) (q_u v) k) (dA u k) u)
    (hdB : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepB r (p_u v) k) (dB u k) u)
    (hdC : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepC r (q_u v) k) (dC u k) u)
    (hBnd : ∀ u ∈ Metric.ball u₀ η, |dG u| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |dB u k| ≤ C_bnd ∧ |dC u k| ≤ C_bnd)
    (hwG : dG u₀ * √t = wG)
    (hwA : ∀ k, dA u₀ k * (√t * flStepA r p q k) = wA k)
    (hwB : ∀ k, dB u₀ k * (√(1 - t) * flStepB r p k) = wB k)
    (hwC : ∀ k, dC u₀ k * (√(1 - t) * flStepC r q k) = wC k) :
    HasDerivAt (fun u ↦ flPsi x y r (p_u u) (q_u u) m β s (t_u u))
      ((β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (
        (wG + ∑ k : Fin (r + 1), (wA k + wB k + wC k)) *
          flGamma01Expect x y r p q m β s t
            (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (wG + ∑ k : Fin (r + 1), wB k)) -
        s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl
            (flK2 x y wG (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))))) u₀ := by
  have h := hasDerivAt_flCascade_master x y r p q m β s t hm0 hm_last hm hη hp0 hq0 ht0
    hdG hdA hdB hdC hBnd hwG hwA hwB hwC
  simpa only [flPsi_def] using h.const_mul (β * |s| * √(n : ℝ))⁻¹

end Papers.arxiv_2311_18106
