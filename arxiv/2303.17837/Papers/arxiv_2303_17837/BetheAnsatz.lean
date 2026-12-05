module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.ComputeDegree
public import Papers.arxiv_2303_17837.Defs
public import Papers.arxiv_2303_17837.QuadraticRelations

/-!
# Bethe Ansatz Equations, Lagrange Interpolation, and Energy Spectrum

This module formalizes the polynomial factorization, Bethe Ansatz equations, Lagrange interpolation
sum rule, and energy spectrum formulas over $\mathbb{C}$ from Section 4 of W. J. P. van Tonder and
J. Links, *"Supersymmetry and integrability for a class of $XY$ central spin models"*,
`arXiv:2303.17837v1` (lines 239–314 of `draft_v3.tex`):

1. **Boundary values $S(\pm\beta)$ and polynomial factorization $S(u) = f(u)\frac{P(u)}{Q(u)}$**
   (`natDegree_bethePolyQS_le`, `eval_bethePolyQS_eq_mul_betheRatS`, `eval_bethePolyQS_beta`,
   `eval_bethePolyQS_neg_beta`, `betheRatS_eval_beta`, `betheRatS_eval_neg_beta`,
   `continuousAt_betheRatS`, `tendsto_betheRatS_beta`, `tendsto_betheRatS_neg_beta`,
   `bethePolyQS_eq_betheLinearF_mul_bethePolyP`, `betheRatS_eq_betheLinearF_mul_div`).
2. **Residue evaluation at $u = v_l$ and derivation of the Bethe Ansatz equations (Eq. (11))**
   (`mul_betheLinearF_mul_div_eq`, `mul_betheRatS_eq_div_prod_erase`,
   `betheLinearF_mul_bethePolyP_div_prod_erase_eq`, `betheResidueCoeff_eq_betheEquationRHS`,
   `eval_bethePolyQS_div_prod_erase_eq`, `betheAnsatzEquation_of_bethePolyQS_eq`).
3. **Lagrange interpolation of $P(u) - Q(u)$, the summed Bethe equation (Eq. (12)), the eigenvalue
   $\mathcal{Q}$ of $Q$, the squared energy formula $E^2$ (Eq. (13)), and the isotropic $XX$ limit**
   (`eval_bethePolyP_sub_bethePolyQ_eq_lagrange`, `summedBetheEquation_of_betheAnsatzEquation`,
   `eigenvalueQ_paramEigenvalue_eq`, `energySq_eq_energySqFormula`,
   `tendsto_energySqFormula_xx_limit`, `tendsto_energySqFormula_xx_limit_dark`,
   `tendsto_energySqFormula_xx_limit_bright`, `energySqFormula_xx_limit_dark`,
   `energySqFormula_xx_limit_bright`, `tendsto_betheEquationLHS_xx_limit`,
   `tendsto_betheEquationRHS_xx_limit`, `betheAnsatzEquation_xx_limit_iff`,
   `betheAnsatzEquation_xx_limit_dark_iff`, `betheAnsatzEquation_xx_limit_bright_iff`).
-/

public section

namespace Papers.arxiv_2303_17837

open Polynomial BigOperators Finset
open scoped Polynomial Topology

/-! ## Section 4.3: Boundary Values $S(\pm\beta)$ and Factorization $S(u) = f(u) P(u) / Q(u)$ -/

/-- The cleared-denominator polynomial $Q(u)S(u) \in \mathbb{C}[X]$ has degree at most $L + 1$
(Section 4). -/
theorem natDegree_bethePolyQS_le {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    (bethePolyQS p α v).natDegree ≤ L + 1 := by
  rw [bethePolyQS_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    rw [bethePolyQ_natDegree, add_comm]
    gcongr
    compute_degree
  · by_cases hL : L = 0
    · subst hL; simp
    · refine (natDegree_mul_le).trans ?_
      have hdeg2 : (X ^ 2 - C ((p.β : ℂ) ^ 2)).natDegree ≤ 2 := by compute_degree
      have hsum :
          (∑ m : Fin L, C (betheResidueCoeff p α v m) *
              ∏ k ∈ univ.erase m, (X - C (v k))).natDegree ≤ L - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_prod_X_sub_C, card_erase_of_mem (mem_univ m), card_fin]
      omega

/-- For $u \in \mathbb{C} \setminus \{v_1, \dots, v_L\}$, evaluating `bethePolyQS p α v` at $u$
equals $Q(u) S(u)$ (Section 4). -/
theorem eval_bethePolyQS_eq_mul_betheRatS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    (bethePolyQS p α v).eval u = (bethePolyQ v).eval u * betheRatS p α v u := by
  rw [bethePolyQS_def, betheRatS_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_sum]
  have hsum :
      (∑ m : Fin L, betheResidueCoeff p α v m *
          (∏ k ∈ univ.erase m, (X - C (v k))).eval u) =
        (bethePolyQ v).eval u * ∑ m : Fin L, betheResidueCoeff p α v m / (u - v m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [eval_prod, eval_bethePolyQ,
      ← mul_prod_erase univ (fun k => u - v k) (mem_univ m)]
    simp only [eval_sub, eval_X, eval_C]
    have hne : u - v m ≠ 0 := sub_ne_zero.mpr (hu m)
    field_simp
  have hres :
      ∑ m : Fin L, betheResidueCoeff p α v m / (u - v m) =
        (2 * (L : ℂ) - 2 * α) * (∑ m : Fin L, v m / (u - v m)) +
          (∑ j : Fin L, ∑ m : Fin L,
            (v m ^ 2 - (p.β : ℂ) ^ 2) / ((u - v m) * ((p.ε j : ℂ) - v m))) +
          2 * ∑ m : Fin L, ∑ n ∈ univ.erase m,
            (v m * v n - (p.β : ℂ) ^ 2) / ((u - v m) * (v m - v n)) := by
    simp only [betheResidueCoeff_def]
    have h1 :
        ∑ m : Fin L,
            ((2 * (L : ℂ) - 2 * α) * v m +
              (∑ j : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m)) +
              2 * ∑ n ∈ univ.erase m, (v m * v n - (p.β : ℂ) ^ 2) / (v m - v n)) / (u - v m) =
          (2 * (L : ℂ) - 2 * α) * (∑ m : Fin L, v m / (u - v m)) +
            (∑ m : Fin L,
              (∑ j : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m)) / (u - v m)) +
            2 * ∑ m : Fin L,
              (∑ n ∈ univ.erase m, (v m * v n - (p.β : ℂ) ^ 2) / (v m - v n)) / (u - v m) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => by ring
    rw [h1]
    have h2 :
        ∑ m : Fin L,
            (∑ j : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m)) / (u - v m) =
          ∑ j : Fin L, ∑ m : Fin L,
            (v m ^ 2 - (p.β : ℂ) ^ 2) / ((u - v m) * ((p.ε j : ℂ) - v m)) := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => by rw [div_div, mul_comm]
    have h3 :
        ∑ m : Fin L,
            (∑ n ∈ univ.erase m, (v m * v n - (p.β : ℂ) ^ 2) / (v m - v n)) / (u - v m) =
          ∑ m : Fin L, ∑ n ∈ univ.erase m,
            (v m * v n - (p.β : ℂ) ^ 2) / ((u - v m) * (v m - v n)) := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun n _ => by rw [div_div, mul_comm (v m - v n)]
    rw [h2, h3]
  rw [hsum, hres]
  ring

/-- Evaluating `bethePolyQS p α v` at $u = \beta$ gives
$Q(\beta)(\alpha_\pm^2 \beta^2 - 2\lambda^2 \beta)$ (Section 4). -/
@[simp]
theorem eval_bethePolyQS_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    (bethePolyQS p α v).eval (p.β : ℂ) =
      (bethePolyQ v).eval (p.β : ℂ) *
        (α ^ 2 * (p.β : ℂ) ^ 2 - 2 * (p.«λ» : ℂ) ^ 2 * (p.β : ℂ)) := by
  rw [bethePolyQS_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Evaluating `bethePolyQS p α v` at $u = -\beta$ gives
$Q(-\beta)(\alpha_\pm^2 \beta^2 + 2\gamma^2 \beta)$ (Section 4). -/
@[simp]
theorem eval_bethePolyQS_neg_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    (bethePolyQS p α v).eval (-(p.β : ℂ)) =
      (bethePolyQ v).eval (-(p.β : ℂ)) *
        (α ^ 2 * (p.β : ℂ) ^ 2 + 2 * (p.γ : ℂ) ^ 2 * (p.β : ℂ)) := by
  rw [bethePolyQS_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Away from the Bethe roots $\{v_m\}$ (with $v$ injective and $\epsilon_j \ne v_m$),
$u \mapsto S(u)$ is continuous at $u$ (Section 4). -/
theorem continuousAt_betheRatS {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    ContinuousAt (fun z : ℂ => betheRatS p α v z) u := by
  have hfun :
      (fun z : ℂ => betheRatS p α v z) = fun z : ℂ =>
        α ^ 2 * (p.β : ℂ) ^ 2 - (p.γ : ℂ) ^ 2 * (z - (p.β : ℂ)) -
            (p.«λ» : ℂ) ^ 2 * (z + (p.β : ℂ)) +
          (z ^ 2 - (p.β : ℂ) ^ 2) *
            ((2 * (L : ℂ) - 2 * α) * ∑ m : Fin L, v m / (z - v m) +
              ∑ j : Fin L, ∑ m : Fin L,
                (v m ^ 2 - (p.β : ℂ) ^ 2) / ((z - v m) * ((p.ε j : ℂ) - v m))) +
          2 * (z ^ 2 - (p.β : ℂ) ^ 2) *
            ∑ m : Fin L, ∑ n ∈ univ.erase m,
              (v m * v n - (p.β : ℂ) ^ 2) / ((z - v m) * (v m - v n)) :=
    funext (betheRatS_def p α v)
  rw [hfun]
  have hpoly : ContinuousAt
      (fun z : ℂ => α ^ 2 * (p.β : ℂ) ^ 2 - (p.γ : ℂ) ^ 2 * (z - (p.β : ℂ)) -
        (p.«λ» : ℂ) ^ 2 * (z + (p.β : ℂ))) u :=
    ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).sub
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)))
  have hfac : ContinuousAt (fun z : ℂ => z ^ 2 - (p.β : ℂ) ^ 2) u :=
    (continuousAt_id.pow 2).sub continuousAt_const
  have hsum1 : ContinuousAt (fun z : ℂ => ∑ m : Fin L, v m / (z - v m)) u :=
    tendsto_finsetSum _ fun m _ =>
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (hu m))
  have hsum2 : ContinuousAt
      (fun z : ℂ => ∑ j : Fin L, ∑ m : Fin L,
        (v m ^ 2 - (p.β : ℂ) ^ 2) / ((z - v m) * ((p.ε j : ℂ) - v m))) u :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun m _ =>
      continuousAt_const.div ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
        (mul_ne_zero (sub_ne_zero.mpr (hu m)) (sub_ne_zero.mpr (hεv j m)))
  have hsum3 : ContinuousAt
      (fun z : ℂ => ∑ m : Fin L, ∑ n ∈ univ.erase m,
        (v m * v n - (p.β : ℂ) ^ 2) / ((z - v m) * (v m - v n))) u :=
    tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n hn =>
      continuousAt_const.div ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
        (mul_ne_zero (sub_ne_zero.mpr (hu m))
          (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm)))
  exact (hpoly.add (hfac.mul ((continuousAt_const.mul hsum1).add hsum2))).add
    ((continuousAt_const.mul hfac).mul hsum3)

private theorem eventually_forall_ne_nhds {L : ℕ} (v : Fin L → ℂ) (u : ℂ)
    (hu : ∀ m : Fin L, u ≠ v m) : ∀ᶠ z in 𝓝 u, ∀ m : Fin L, z ≠ v m :=
  Filter.eventually_all.mpr fun m => isOpen_ne.mem_nhds (hu m)

private theorem tendsto_betheRatS_eq_div {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    Filter.Tendsto (fun z : ℂ => betheRatS p α v z) (𝓝 u)
      (𝓝 ((bethePolyQS p α v).eval u / (bethePolyQ v).eval u)) := by
  have hQu : (bethePolyQ v).eval u ≠ 0 := by
    rw [eval_bethePolyQ]
    exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hu m)
  have hdiv : Filter.Tendsto (fun z : ℂ => (bethePolyQS p α v).eval z / (bethePolyQ v).eval z)
      (𝓝 u) (𝓝 ((bethePolyQS p α v).eval u / (bethePolyQ v).eval u)) :=
    (bethePolyQS p α v).continuousAt.tendsto.div (bethePolyQ v).continuousAt.tendsto hQu
  have hev : (fun z : ℂ => (bethePolyQS p α v).eval z / (bethePolyQ v).eval z) =ᶠ[𝓝 u]
      fun z : ℂ => betheRatS p α v z := by
    filter_upwards [eventually_forall_ne_nhds v u hu] with z hz
    have hQz : (bethePolyQ v).eval z ≠ 0 := by
      rw [eval_bethePolyQ]
      exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hz m)
    rw [eval_bethePolyQS_eq_mul_betheRatS p α v z hz, mul_div_cancel_left₀ _ hQz]
  exact hdiv.congr' hev

/-- Boundary evaluation $S(\beta) = \alpha_\pm^2 \beta^2 - 2\lambda^2 \beta$ under the
rational-function domain guards ($v$ injective, $\epsilon_j \ne v_m$, and $v_m \ne \beta$)
(Section 4). -/
theorem betheRatS_eval_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hβv : ∀ m : Fin L, v m ≠ (p.β : ℂ)) :
    betheRatS p α v (p.β : ℂ) =
      α ^ 2 * (p.β : ℂ) ^ 2 - 2 * (p.«λ» : ℂ) ^ 2 * (p.β : ℂ) := by
  have hβv' : ∀ m : Fin L, (p.β : ℂ) ≠ v m := fun m => (hβv m).symm
  have hQne : (bethePolyQ v).eval (p.β : ℂ) ≠ 0 := by
    rw [eval_bethePolyQ]
    exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hβv' m)
  have hScont := continuousAt_betheRatS p α v hv hεv (p.β : ℂ) hβv'
  have heq := tendsto_nhds_unique hScont.tendsto
    (tendsto_betheRatS_eq_div p α v (p.β : ℂ) hβv')
  have hdiv :
      (bethePolyQS p α v).eval (p.β : ℂ) / (bethePolyQ v).eval (p.β : ℂ) =
        α ^ 2 * (p.β : ℂ) ^ 2 - 2 * (p.«λ» : ℂ) ^ 2 * (p.β : ℂ) := by
    apply mul_left_cancel₀ hQne
    rw [mul_div_cancel₀ _ hQne, eval_bethePolyQS_beta]
  exact heq.trans hdiv

/-- Boundary evaluation $S(-\beta) = \alpha_\pm^2 \beta^2 + 2\gamma^2 \beta$ under the
rational-function domain guards ($v$ injective, $\epsilon_j \ne v_m$, and $v_m \ne -\beta$)
(Section 4). -/
theorem betheRatS_eval_neg_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hβv : ∀ m : Fin L, v m ≠ -(p.β : ℂ)) :
    betheRatS p α v (-(p.β : ℂ)) =
      α ^ 2 * (p.β : ℂ) ^ 2 + 2 * (p.γ : ℂ) ^ 2 * (p.β : ℂ) := by
  have hβv' : ∀ m : Fin L, -(p.β : ℂ) ≠ v m := fun m => (hβv m).symm
  have hQne : (bethePolyQ v).eval (-(p.β : ℂ)) ≠ 0 := by
    rw [eval_bethePolyQ]
    exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hβv' m)
  have hScont := continuousAt_betheRatS p α v hv hεv (-(p.β : ℂ)) hβv'
  have heq := tendsto_nhds_unique hScont.tendsto
    (tendsto_betheRatS_eq_div p α v (-(p.β : ℂ)) hβv')
  have hdiv :
      (bethePolyQS p α v).eval (-(p.β : ℂ)) / (bethePolyQ v).eval (-(p.β : ℂ)) =
        α ^ 2 * (p.β : ℂ) ^ 2 + 2 * (p.γ : ℂ) ^ 2 * (p.β : ℂ) := by
    apply mul_left_cancel₀ hQne
    rw [mul_div_cancel₀ _ hQne, eval_bethePolyQS_neg_beta]
  exact heq.trans hdiv

/-- Continuous limit $\lim_{u \to \beta} S(u) = \alpha_\pm^2 \beta^2 - 2\lambda^2 \beta$
when $v$ is injective, $\epsilon_j \ne v_m$, and $v_m \ne \beta$ (Section 4). -/
theorem tendsto_betheRatS_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hβv : ∀ m : Fin L, v m ≠ (p.β : ℂ)) :
    Filter.Tendsto (fun z : ℂ => betheRatS p α v z) (𝓝 (p.β : ℂ))
      (𝓝 (α ^ 2 * (p.β : ℂ) ^ 2 - 2 * (p.«λ» : ℂ) ^ 2 * (p.β : ℂ))) := by
  rw [← betheRatS_eval_beta p α v hv hεv hβv]
  exact (continuousAt_betheRatS p α v hv hεv (p.β : ℂ) fun m => (hβv m).symm).tendsto

/-- Continuous limit $\lim_{u \to -\beta} S(u) = \alpha_\pm^2 \beta^2 + 2\gamma^2 \beta$
when $v$ is injective, $\epsilon_j \ne v_m$, and $v_m \ne -\beta$ (Section 4). -/
theorem tendsto_betheRatS_neg_beta {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hβv : ∀ m : Fin L, v m ≠ -(p.β : ℂ)) :
    Filter.Tendsto (fun z : ℂ => betheRatS p α v z) (𝓝 (-(p.β : ℂ)))
      (𝓝 (α ^ 2 * (p.β : ℂ) ^ 2 + 2 * (p.γ : ℂ) ^ 2 * (p.β : ℂ))) := by
  rw [← betheRatS_eval_neg_beta p α v hv hεv hβv]
  exact (continuousAt_betheRatS p α v hv hεv (-(p.β : ℂ)) fun m => (hβv m).symm).tendsto

/-- Under `p.WellFormed`, $P(\beta) = \prod_{j=1}^L (\beta - \epsilon_j) \ne 0$. -/
theorem eval_bethePolyP_beta_ne_zero {L : ℕ} (p : ModelParams L) (hp : p.WellFormed) :
    (bethePolyP p.ε).eval (p.β : ℂ) ≠ 0 := by
  rw [eval_bethePolyP]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  exact_mod_cast ne_of_lt (by linarith [hp.sub_pos j] : p.β - p.ε j < 0)

/-- Under `p.WellFormed`, $P(-\beta) = \prod_{j=1}^L (-\beta - \epsilon_j) \ne 0$. -/
theorem eval_bethePolyP_neg_beta_ne_zero {L : ℕ} (p : ModelParams L) (hp : p.WellFormed) :
    (bethePolyP p.ε).eval (-(p.β : ℂ)) ≠ 0 := by
  rw [eval_bethePolyP]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  exact_mod_cast ne_of_lt (by linarith [hp.add_pos j] : -p.β - p.ε j < 0)

private theorem eq_zero_of_natDegree_lt_card_roots (D : ℂ[X]) (S : Finset ℂ)
    (hroot : ∀ x ∈ S, D.eval x = 0) (hdeg : D.natDegree < S.card) : D = 0 := by
  by_contra hD
  have hsub : S.val ≤ D.roots :=
    (Multiset.le_iff_subset S.nodup).mpr fun x hx => (mem_roots hD).mpr (hroot x hx)
  exact not_le_of_gt hdeg ((Multiset.card_le_card hsub).trans (card_roots' D))

/-- When $Q(u)S(u)$ vanishes at $\epsilon_1, \dots, \epsilon_L$ and $\beta \ne 0$, the degree
bound $\deg(Q S) \le L + 1$ and the boundary values at $\pm\beta$ force the exact polynomial
identity $Q(u)S(u) = f(u)P(u)$ in $\mathbb{C}[X]$ (Section 4). -/
theorem bethePolyQS_eq_betheLinearF_mul_bethePolyP {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (hβ : p.β ≠ 0) (α : ℂ) (v : Fin L → ℂ)
    (hzeros : ∀ j : Fin L, (bethePolyQS p α v).eval (p.ε j : ℂ) = 0) :
    bethePolyQS p α v = betheLinearF p α v * bethePolyP p.ε := by
  set D := bethePolyQS p α v - betheLinearF p α v * bethePolyP p.ε
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  set S : Finset ℂ := insert (p.β : ℂ) (insert (-(p.β : ℂ)) (univ.image (fun j => (p.ε j : ℂ))))
  have h_neg_notMem : -(p.β : ℂ) ∉ univ.image (fun j => (p.ε j : ℂ)) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro j hj
    have hreal : p.ε j = -p.β := Complex.ofReal_injective (by simpa using hj)
    linarith [hp.add_pos j]
  have h_pos_notMem :
      (p.β : ℂ) ∉ insert (-(p.β : ℂ)) (univ.image (fun j => (p.ε j : ℂ))) := by
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
    refine ⟨fun h => hβ ?_, fun j hj => ?_⟩
    · have hreal : p.β = -p.β := Complex.ofReal_injective (by simpa using h)
      linarith
    · have hreal : p.ε j = p.β := Complex.ofReal_injective hj
      linarith [hp.sub_pos j]
  have hcard : S.card = L + 2 := by
    dsimp [S]
    rw [card_insert_of_notMem h_pos_notMem, card_insert_of_notMem h_neg_notMem,
      card_image_of_injective _ (fun i j h => hp.ε_injective (Complex.ofReal_injective h)),
      card_fin]
  have hdegD : D.natDegree ≤ L + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_bethePolyQS_le p α v) ?_)
    refine (natDegree_mul_le).trans ?_
    rw [bethePolyP_natDegree, add_comm, betheLinearF_def]
    gcongr
    compute_degree
  refine eq_zero_of_natDegree_lt_card_roots D S (fun x hx => ?_) (by omega)
  dsimp [S] at hx
  rcases mem_insert.mp hx with rfl | hx
  · have hPβ := eval_bethePolyP_beta_ne_zero p hp
    dsimp [D]
    rw [eval_sub, eval_mul, eval_bethePolyQS_beta, betheLinearF_def]
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
    field_simp
    ring
  · rcases mem_insert.mp hx with rfl | hx
    · have hPnβ := eval_bethePolyP_neg_beta_ne_zero p hp
      dsimp [D]
      rw [eval_sub, eval_mul, eval_bethePolyQS_neg_beta, betheLinearF_def]
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
      field_simp
      ring
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      dsimp [D]
      rw [eval_sub, eval_mul, hzeros j, eval_bethePolyP,
        prod_eq_zero (mem_univ j) (sub_self (p.ε j : ℂ)), mul_zero, sub_zero]

/-- Rational factorization $S(u) = f(u)\frac{P(u)}{Q(u)}$ for all
$u \in \mathbb{C} \setminus \{v_1, \dots, v_L\}$ when $v$ is injective, $\epsilon_j \ne v_m$,
$S(\epsilon_j) = 0$ for all $j$, and $\beta \ne 0$ (Section 4). -/
theorem betheRatS_eq_betheLinearF_mul_div {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (hβ : p.β ≠ 0) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v)
    (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hS : ∀ j : Fin L, betheRatS p α v (p.ε j : ℂ) = 0)
    (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    betheRatS p α v u =
      (betheLinearF p α v).eval u * ((bethePolyP p.ε).eval u / (bethePolyQ v).eval u) := by
  have hzeros : ∀ j : Fin L, (bethePolyQS p α v).eval (p.ε j : ℂ) = 0 := fun j => by
    rw [eval_bethePolyQS_eq_mul_betheRatS p α v (p.ε j : ℂ) (hεv j), hS j, mul_zero]
  have hpoly := bethePolyQS_eq_betheLinearF_mul_bethePolyP p hp hβ α v hzeros
  have hQne : ∀ z : ℂ, (∀ m : Fin L, z ≠ v m) → (bethePolyQ v).eval z ≠ 0 := fun z hz => by
    rw [eval_bethePolyQ]
    exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hz m)
  have hScont := continuousAt_betheRatS p α v hv hεv u hu
  have hgcont : ContinuousAt
      (fun z : ℂ =>
        (betheLinearF p α v).eval z * ((bethePolyP p.ε).eval z / (bethePolyQ v).eval z)) u :=
    (betheLinearF p α v).continuousAt.mul
      ((bethePolyP p.ε).continuousAt.div (bethePolyQ v).continuousAt (hQne u hu))
  have hev : (fun z : ℂ => betheRatS p α v z) =ᶠ[𝓝 u]
      fun z : ℂ =>
        (betheLinearF p α v).eval z * ((bethePolyP p.ε).eval z / (bethePolyQ v).eval z) := by
    filter_upwards [eventually_forall_ne_nhds v u hu] with z hz
    have hQz := hQne z hz
    have heval := congrArg (fun P : ℂ[X] => P.eval z) hpoly
    rw [eval_bethePolyQS_eq_mul_betheRatS p α v z hz, eval_mul] at heval
    apply mul_left_cancel₀ hQz
    rw [heval]
    field_simp
  exact tendsto_nhds_unique hScont.tendsto (hgcont.tendsto.congr' hev.symm)

/-! ## Section 4.4: Residue Evaluation and the Bethe Ansatz Equations (Eq. (11)) -/

/-- For $u \in \mathbb{C} \setminus \{v_1, \dots, v_L\}$, multiplying $f(u)\frac{P(u)}{Q(u)}$ by
$u - v_l$ cancels the factor $u - v_l$ of $Q(u)$ (Section 4). -/
theorem mul_betheLinearF_mul_div_eq {L : ℕ} (p : ModelParams L) (hp : p.WellFormed) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    (u - v l) *
        ((betheLinearF p α v).eval u * ((bethePolyP p.ε).eval u / (bethePolyQ v).eval u)) =
      (betheLinearF p α v).eval u * (bethePolyP p.ε).eval u /
        ∏ n ∈ univ.erase l, (u - v n) := by
  have hne : u - v l ≠ 0 := sub_ne_zero.mpr (hu l)
  have hprod : (∏ n ∈ univ.erase l, (u - v n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hu n)
  have hPβ : (bethePolyP p.ε).eval (p.β : ℂ) ≠ 0 := eval_bethePolyP_beta_ne_zero p hp
  have hPnβ : (bethePolyP p.ε).eval (-(p.β : ℂ)) ≠ 0 := eval_bethePolyP_neg_beta_ne_zero p hp
  rw [eval_bethePolyQ, ← mul_prod_erase univ (fun n => u - v n) (mem_univ l), betheLinearF_def]
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
  field_simp

/-- For $u \notin \{v_1, \dots, v_L\}$, $(u - v_l) S(u) = \frac{(Q S)(u)}{\prod_{n \ne l}(u - v_n)}$
(Section 4). -/
theorem mul_betheRatS_eq_div_prod_erase {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) (u : ℂ) (hu : ∀ m : Fin L, u ≠ v m) :
    (u - v l) * betheRatS p α v u =
      (bethePolyQS p α v).eval u / ∏ n ∈ univ.erase l, (u - v n) := by
  rw [eval_bethePolyQS_eq_mul_betheRatS p α v u hu, eval_bethePolyQ,
    ← mul_prod_erase univ (fun n => u - v n) (mem_univ l)]
  have hprod : (∏ n ∈ univ.erase l, (u - v n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hu n)
  field_simp

/-- Evaluating $\frac{f(v_l)P(v_l)}{\prod_{n \ne l}(v_l - v_n)}$ gives $(v_l^2 - \beta^2)$ times the
left-hand side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)). -/
theorem betheLinearF_mul_bethePolyP_div_prod_erase_eq {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v) (l : Fin L)
    (hβ1 : v l ≠ (p.β : ℂ)) (hβ2 : v l ≠ -(p.β : ℂ)) :
    (betheLinearF p α v).eval (v l) * (bethePolyP p.ε).eval (v l) /
        (∏ n ∈ univ.erase l, (v l - v n)) =
      (v l ^ 2 - (p.β : ℂ) ^ 2) * betheEquationLHS p α v l := by
  have h1 : v l - (p.β : ℂ) ≠ 0 := sub_ne_zero.mpr hβ1
  have h2 : v l + (p.β : ℂ) ≠ 0 := fun h => hβ2 (eq_neg_of_add_eq_zero_left h)
  have hPβ : (bethePolyP p.ε).eval (p.β : ℂ) ≠ 0 := eval_bethePolyP_beta_ne_zero p hp
  have hPnβ : (bethePolyP p.ε).eval (-(p.β : ℂ)) ≠ 0 := eval_bethePolyP_neg_beta_ne_zero p hp
  have hprod_ne : (∏ n ∈ univ.erase l, (v l - v n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n hn => sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm)
  have hprod : (∏ n ∈ univ.erase l, (1 / (v l - v n))) =
      1 / ∏ n ∈ univ.erase l, (v l - v n) := by
    simp [prod_inv_distrib]
  rw [betheEquationLHS_def, hprod, eval_bethePolyP, betheLinearF_def]
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
  field_simp
  ring

/-- The residue coefficient `betheResidueCoeff p α v l` equals the right-hand side
`betheEquationRHS p α v l` of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)). -/
theorem betheResidueCoeff_eq_betheEquationRHS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) (hεv : ∀ j : Fin L, (p.ε j : ℂ) ≠ v l) :
    betheResidueCoeff p α v l = betheEquationRHS p α v l := by
  rw [betheResidueCoeff_def, betheEquationRHS_def]
  have hsum :
      ∑ j : Fin L, (v l ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) =
        -(L : ℂ) * v l - (∑ j : Fin L, (p.ε j : ℂ)) +
          ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) := by
    have h1 :
        ∑ j : Fin L, (v l ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) =
          ∑ j : Fin L,
            (-v l - (p.ε j : ℂ) + ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l)) := by
      refine sum_congr rfl fun j _ => ?_
      have hj : (p.ε j : ℂ) - v l ≠ 0 := sub_ne_zero.mpr (hεv j)
      field_simp
      ring
    rw [h1, sum_add_distrib, sum_sub_distrib]
    simp [neg_mul]
  linear_combination hsum

/-- Evaluating $\frac{(Q S)(v_l)}{\prod_{n \ne l}(v_l - v_n)}$ gives $(v_l^2 - \beta^2)$ times the
right-hand side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)). -/
theorem eval_bethePolyQS_div_prod_erase_eq {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) (hv : Function.Injective v)
    (hεv : ∀ j : Fin L, (p.ε j : ℂ) ≠ v l) :
    (bethePolyQS p α v).eval (v l) / (∏ n ∈ univ.erase l, (v l - v n)) =
      (v l ^ 2 - (p.β : ℂ) ^ 2) * betheEquationRHS p α v l := by
  rw [bethePolyQS_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_sum]
  have hQ0 : (bethePolyQ v).eval (v l) = 0 := by
    rw [eval_bethePolyQ]
    exact prod_eq_zero (mem_univ l) (sub_self (v l))
  have hsum :
      (∑ m : Fin L, betheResidueCoeff p α v m *
          (∏ k ∈ univ.erase m, (X - C (v k))).eval (v l)) =
        betheResidueCoeff p α v l * ∏ n ∈ univ.erase l, (v l - v n) := by
    rw [sum_eq_single l]
    · simp [eval_prod]
    · intro m _ hml
      rw [eval_prod]
      have hl : l ∈ univ.erase m := mem_erase.mpr ⟨hml.symm, mem_univ l⟩
      rw [prod_eq_zero hl (by simp), mul_zero]
    · intro hl; exact (hl (mem_univ l)).elim
  have hprod : (∏ n ∈ univ.erase l, (v l - v n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n hn => sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm)
  rw [hQ0, mul_zero, zero_add, hsum, ← mul_assoc, mul_div_cancel_right₀ _ hprod,
    betheResidueCoeff_eq_betheEquationRHS p α v l hεv]

/-- Comparing the residues at $u = v_l$ of $Q(u)S(u) = f(u)P(u)$ yields the Bethe Ansatz equations
(Section 4, Eq. (11)). -/
theorem betheAnsatzEquation_of_bethePolyQS_eq {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (α : ℂ) (v : Fin L → ℂ)
    (hQS : bethePolyQS p α v = betheLinearF p α v * bethePolyP p.ε)
    (hv : Function.Injective v)
    (hβ : ∀ l : Fin L, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ))
    (hεv : ∀ j l : Fin L, (p.ε j : ℂ) ≠ v l) :
    BetheAnsatzEquation p α v := by
  rw [betheAnsatzEquation_iff]
  intro l
  have h1 := eval_bethePolyQS_div_prod_erase_eq p α v l hv (fun j => hεv j l)
  have h2 := betheLinearF_mul_bethePolyP_div_prod_erase_eq p hp α v hv l (hβ l).1 (hβ l).2
  rw [hQS, eval_mul] at h1
  have hne : v l ^ 2 - (p.β : ℂ) ^ 2 ≠ 0 := by
    have ha : v l - (p.β : ℂ) ≠ 0 := sub_ne_zero.mpr (hβ l).1
    have hb : v l + (p.β : ℂ) ≠ 0 := fun h => (hβ l).2 (eq_neg_of_add_eq_zero_left h)
    have hfac : v l ^ 2 - (p.β : ℂ) ^ 2 = (v l - (p.β : ℂ)) * (v l + (p.β : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero ha hb
  exact mul_left_cancel₀ hne (h2.symm.trans h1)

/-! ## Section 4.5: Lagrange Interpolation, Summed Bethe Equation, $\mathcal{Q}$, and $E^2$ -/

/-- Lagrange basis polynomial expansion of $P(u) - Q(u)$ for distinct complex Bethe roots $\{v_j\}$
(Section 4):
$$P(u) - Q(u) = \sum_{j=1}^L P(v_j) \prod_{k \ne j} \frac{u - v_k}{v_j - v_k}.$$ -/
theorem eval_bethePolyP_sub_bethePolyQ_eq_lagrange {L : ℕ} (ε : Fin L → ℝ) (v : Fin L → ℂ)
    (hv : Function.Injective v) (u : ℂ) :
    (bethePolyP ε).eval u - (bethePolyQ v).eval u =
      ∑ j : Fin L, (bethePolyP ε).eval (v j) *
        ∏ k ∈ univ.erase j, ((u - v k) / (v j - v k)) := by
  by_cases hL : L = 0
  · subst hL
    simp [bethePolyP_def, bethePolyQ_def]
  set R : ℂ[X] :=
    ∑ j : Fin L,
      C ((bethePolyP ε).eval (v j) * ∏ k ∈ univ.erase j, (1 / (v j - v k))) *
        ∏ k ∈ univ.erase j, (X - C (v k))
  have hReval : ∀ x : ℂ, R.eval x =
      ∑ j : Fin L, (bethePolyP ε).eval (v j) *
        ∏ k ∈ univ.erase j, ((x - v k) / (v j - v k)) := fun x => by
    dsimp [R]
    rw [eval_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_prod, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun k _ => by simp [div_eq_inv_mul, mul_comm]
  rw [← hReval u]
  set D : ℂ[X] := (bethePolyP ε - bethePolyQ v) - R
  suffices hD : D = 0 by
    have hev := congrArg (fun P : ℂ[X] => P.eval u) (sub_eq_zero.mp hD)
    simpa [eval_sub] using hev
  set S : Finset ℂ := univ.image v
  have hcard : S.card = L := by
    dsimp [S]
    rw [card_image_of_injective _ hv, card_fin]
  have hdegPQ : (bethePolyP ε - bethePolyQ v).natDegree < L := by
    have hmonP := bethePolyP_monic ε
    have hmonQ := bethePolyQ_monic v
    have hdeg_eq : (bethePolyP ε).degree = (bethePolyQ v).degree := by
      rw [degree_eq_natDegree hmonP.ne_zero, degree_eq_natDegree hmonQ.ne_zero,
        bethePolyP_natDegree, bethePolyQ_natDegree]
    have hlead : (bethePolyP ε).leadingCoeff = (bethePolyQ v).leadingCoeff := by
      rw [hmonP.leadingCoeff, hmonQ.leadingCoeff]
    by_cases hsub : bethePolyP ε - bethePolyQ v = 0
    · rw [hsub, natDegree_zero]; omega
    · have hlt := degree_sub_lt_left hdeg_eq hmonP.ne_zero hlead
      rw [degree_eq_natDegree hsub, degree_eq_natDegree hmonP.ne_zero,
        bethePolyP_natDegree] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hdegR : R.natDegree < L := by
    have hle : R.natDegree ≤ L - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_X_sub_C, card_erase_of_mem (mem_univ j), card_fin]
    omega
  have hdegD : D.natDegree < S.card := by
    rw [hcard]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hdegPQ hdegR)
  refine eq_zero_of_natDegree_lt_card_roots D S (fun x hx => ?_) hdegD
  obtain ⟨l, _, rfl⟩ := mem_image.mp hx
  dsimp [D]
  rw [eval_sub, eval_sub, hReval (v l)]
  have hQl : (bethePolyQ v).eval (v l) = 0 := by
    rw [eval_bethePolyQ]
    exact prod_eq_zero (mem_univ l) (sub_self (v l))
  have hRl :
      (∑ j : Fin L, (bethePolyP ε).eval (v j) *
          ∏ k ∈ univ.erase j, ((v l - v k) / (v j - v k))) =
        (bethePolyP ε).eval (v l) := by
    rw [sum_eq_single l]
    · have hprod1 : (∏ k ∈ univ.erase l, ((v l - v k) / (v l - v k))) = 1 :=
        prod_eq_one fun k hk => div_self (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hk).symm))
      rw [hprod1, mul_one]
    · intro j _ hjl
      have hl : l ∈ univ.erase j := mem_erase.mpr ⟨hjl.symm, mem_univ l⟩
      rw [prod_eq_zero hl (by simp), mul_zero]
    · intro hl; exact (hl (mem_univ l)).elim
  rw [hQl, hRl, sub_zero, sub_self]

private theorem one_sub_eval_bethePolyQ_div_eval_bethePolyP {L : ℕ} (ε : Fin L → ℝ)
    (v : Fin L → ℂ) (hv : Function.Injective v) (u : ℂ)
    (hPu : (bethePolyP ε).eval u ≠ 0) (hu : ∀ l : Fin L, v l ≠ u) :
    1 - (bethePolyQ v).eval u / (bethePolyP ε).eval u =
      -∑ l : Fin L,
        ((bethePolyQ v).eval u / (bethePolyP ε).eval u) *
          (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
          ((bethePolyP ε).eval (v l) / (v l - u)) := by
  have hlag := eval_bethePolyP_sub_bethePolyQ_eq_lagrange ε v hv u
  have hdiv :
      1 - (bethePolyQ v).eval u / (bethePolyP ε).eval u =
        ((bethePolyP ε).eval u - (bethePolyQ v).eval u) / (bethePolyP ε).eval u := by
    rw [sub_div, div_self hPu]
  rw [hdiv, hlag, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hprod :
      ∏ k ∈ univ.erase l, ((u - v k) / (v l - v k)) =
        (-(bethePolyQ v).eval u / (v l - u)) * ∏ n ∈ univ.erase l, (1 / (v l - v n)) := by
    rw [prod_div_distrib, eval_bethePolyQ,
      ← mul_prod_erase univ (fun k => u - v k) (mem_univ l)]
    have hne : v l - u ≠ 0 := sub_ne_zero.mpr (hu l)
    have hsub : u - v l = -(v l - u) := by ring
    have hinv : (∏ k ∈ univ.erase l, (1 / (v l - v k))) =
        1 / ∏ k ∈ univ.erase l, (v l - v k) := by simp [prod_inv_distrib]
    rw [hinv, hsub]
    field_simp
  rw [hprod]
  ring

/-- Summing the Bethe Ansatz equations (Eq. (11)) over $l = 1, \dots, L$ and applying the Lagrange
interpolation identity for $P(u) - Q(u)$ at $u = \pm\beta$ yields the summed Bethe equation
(Section 4, Eq. (12)). -/
theorem summedBetheEquation_of_betheAnsatzEquation {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ)
    (hv : Function.Injective v)
    (hβ : ∀ l : Fin L, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ))
    (hεv : ∀ j l : Fin L, (p.ε j : ℂ) ≠ v l)
    (hbae : BetheAnsatzEquation p α v) :
    SummedBetheEquation p α v := by
  rw [betheAnsatzEquation_iff] at hbae
  rw [summedBetheEquation_def]
  have hsum_eq : ∑ l : Fin L, betheEquationLHS p α v l = ∑ l : Fin L, betheEquationRHS p α v l :=
    sum_congr rfl fun l _ => hbae l
  have hLHS :
      ∑ l : Fin L, betheEquationLHS p α v l =
        (1 / 2 : ℂ) *
          ((2 * (p.«λ» : ℂ) ^ 2 - α ^ 2 * (p.β : ℂ)) *
              (1 - (bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) +
            (2 * (p.γ : ℂ) ^ 2 + α ^ 2 * (p.β : ℂ)) *
              (1 - (bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) := by
    have h1 := one_sub_eval_bethePolyQ_div_eval_bethePolyP p.ε v hv (p.β : ℂ)
      (eval_bethePolyP_beta_ne_zero p hp) (fun l => (hβ l).1)
    have h2 := one_sub_eval_bethePolyQ_div_eval_bethePolyP p.ε v hv (-(p.β : ℂ))
      (eval_bethePolyP_neg_beta_ne_zero p hp) (fun l => (hβ l).2)
    rw [h1, h2, mul_neg, mul_neg, mul_sum, mul_sum, ← neg_add, mul_neg,
      ← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [betheEquationLHS_def, ← eval_bethePolyP]
    have hsub : v l - -(p.β : ℂ) = v l + (p.β : ℂ) := by ring
    rw [hsub]
    ring
  have hRHS :
      ∑ l : Fin L, betheEquationRHS p α v l =
        (∑ l : Fin L, ((L : ℂ) - 2 * α) * v l) - (L : ℂ) * (∑ j : Fin L, (p.ε j : ℂ)) +
          ∑ l : Fin L, ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) := by
    have hres : ∑ l : Fin L, betheEquationRHS p α v l = ∑ l : Fin L, betheResidueCoeff p α v l :=
      sum_congr rfl fun l _ => (betheResidueCoeff_eq_betheEquationRHS p α v l fun j => hεv j l).symm
    rw [hres]
    simp only [betheResidueCoeff_def, sum_add_distrib]
    have hanti :
        ∑ l : Fin L, ∑ m ∈ univ.erase l, (v l * v m - (p.β : ℂ) ^ 2) / (v l - v m) = 0 := by
      rw [sum_erase_eq_half_sum_add univ]
      convert mul_zero (1 / 2 : ℂ)
      refine sum_eq_zero fun l _ => sum_eq_zero fun m hm => ?_
      have hlm : v l - v m ≠ 0 := sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hm).symm)
      have hml : v m - v l = -(v l - v m) := by ring
      rw [hml]
      field_simp
      ring
    have hanti2 :
        ∑ l : Fin L, 2 * ∑ m ∈ univ.erase l, (v l * v m - (p.β : ℂ) ^ 2) / (v l - v m) = 0 := by
      rw [← mul_sum, hanti, mul_zero]
    have hshift :
        ∑ l : Fin L, (2 * (L : ℂ) - 2 * α) * v l +
            ∑ l : Fin L, ∑ j : Fin L, (v l ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) =
          (∑ l : Fin L, ((L : ℂ) - 2 * α) * v l) - (L : ℂ) * (∑ j : Fin L, (p.ε j : ℂ)) +
            ∑ l : Fin L, ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) := by
      have h1 :
          ∑ l : Fin L, ∑ j : Fin L, (v l ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) =
            ∑ l : Fin L,
              (-(L : ℂ) * v l - (∑ j : Fin L, (p.ε j : ℂ)) +
                ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l)) := by
        refine sum_congr rfl fun l _ => ?_
        have hinner :
            ∑ j : Fin L, (v l ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) =
              ∑ j : Fin L,
                (-v l - (p.ε j : ℂ) +
                  ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l)) := by
          refine sum_congr rfl fun j _ => ?_
          have hj : (p.ε j : ℂ) - v l ≠ 0 := sub_ne_zero.mpr (hεv j l)
          field_simp
          ring
        rw [hinner, sum_add_distrib, sum_sub_distrib]
        simp [neg_mul]
      rw [h1, ← sum_add_distrib]
      simp_rw [sum_add_distrib, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
      have hvl :
          (∑ l : Fin L, (2 * (L : ℂ) - 2 * α) * v l) + ∑ l : Fin L, -(L : ℂ) * v l =
            ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => by ring
      linear_combination hvl
    rw [hanti2, add_zero]
    exact hshift
  rw [← hLHS, hsum_eq, hRHS]

/-- Under the complex Bethe root parametrization (Eq. (10)), the eigenvalue $\mathcal{Q}$ of the
operator $Q$ takes the parameterized form `eigenvalueQParam p α v` (Section 4). -/
theorem eigenvalueQ_paramEigenvalue_eq {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ)
    (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) :
    eigenvalueQ p (paramEigenvalue p α v) = eigenvalueQParam p α v := by
  rw [eigenvalueQ_def, eigenvalueQParam_def]
  have hterm :
      ∀ j : Fin L,
        (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
            (paramEigenvalue p α v j + (p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
              (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ))) =
          (α + 1 / 2) * (p.ε j : ℂ) -
            (∑ m : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m)) +
            (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
              (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
                ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ))) /
                ((p.ε j : ℂ) - (p.ε k : ℂ)) := fun j => by
    have hFq := fPlus_mul_fMinus_mul_paramEigenvalue p hp α v j
    have hshift :
        (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
            ((p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
              (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ))) =
          (1 / 2 : ℂ) * (p.ε j : ℂ) := by
      have hreal :
          p.fPlus j * p.fMinus j *
              (p.fMinus j / (4 * p.fPlus j) + p.fPlus j / (4 * p.fMinus j)) =
            (1 / 2 : ℝ) * p.ε j := by
        have hfp_ne := p.fPlus_ne_zero (hp := hp) j
        have hfm_ne := p.fMinus_ne_zero (hp := hp) j
        have hfp_sq := p.fPlus_sq (hp := hp) j
        have hfm_sq := p.fMinus_sq (hp := hp) j
        field_simp
        linarith
      simpa using congrArg Complex.ofReal hreal
    have hleft :
        (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
            (paramEigenvalue p α v j + (p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
              (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ))) =
          (p.fPlus j : ℂ) * (p.fMinus j : ℂ) * paramEigenvalue p α v j +
            (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
              ((p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
                (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ))) := by ring
    rw [hleft, hFq, hshift, betheRatPartR_def]
    have h1 :
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) =
          ∑ m : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have hjm : (p.ε j : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv j m)
      field_simp
    have h2 :
        (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
          (1 / 2 : ℂ) * ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) *
            (∑ k ∈ univ.erase j,
              ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
          (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
            (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
              ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ))) /
              ((p.ε j : ℂ) - (p.ε k : ℂ)) := by
      rw [mul_assoc (1 / 2 : ℂ), mul_assoc (1 / 2 : ℂ), ← mul_sub]
      congr 1
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => by ring
    linear_combination -h1 + h2
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hdouble :
      ∑ j : Fin L, ∑ k ∈ univ.erase j,
          (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
            ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ))) /
            ((p.ε j : ℂ) - (p.ε k : ℂ)) =
        ((L : ℂ) - 1) * ∑ j : Fin L, (p.ε j : ℂ) := by
    rw [sum_erase_eq_half_sum_add univ]
    have hpair :
        ∑ j : Fin L, ∑ k ∈ univ.erase j,
            ((((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
                ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ))) /
                ((p.ε j : ℂ) - (p.ε k : ℂ)) +
              (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
                ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) * ((p.fPlus j : ℂ) * (p.fMinus j : ℂ))) /
                ((p.ε k : ℂ) - (p.ε j : ℂ))) =
          ∑ j : Fin L, ∑ k ∈ univ.erase j, ((p.ε j : ℂ) + (p.ε k : ℂ)) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun k hk => ?_
      have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
      have hkj : (p.ε k : ℂ) - (p.ε j : ℂ) = -((p.ε j : ℂ) - (p.ε k : ℂ)) := by ring
      rw [hkj]
      field_simp
      ring
    rw [hpair]
    simp_rw [sum_add_distrib]
    have h_left := sum_univ_erase_const_left (fun j : Fin L => (p.ε j : ℂ))
    have h_right :
        ∑ j : Fin L, ∑ k ∈ univ.erase j, (p.ε k : ℂ) =
          ((L : ℂ) - 1) * ∑ j : Fin L, (p.ε j : ℂ) := by
      rw [sum_erase_symm univ (fun _ k => (p.ε k : ℂ)), h_left]
    linear_combination (1 / 2 : ℂ) * (h_left + h_right)
  linear_combination (1 / 2 : ℂ) * hdouble

/-- Combining $E^2 = \gamma^2 + \lambda^2 + \mu^2 + \mathcal{Q}$ with the summed Bethe equation
(Eq. (12)) yields the squared energy formula (Section 4, Eq. (13)). -/
theorem energySq_eq_energySqFormula {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ)
    (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m)
    (hsum : SummedBetheEquation p α v) :
    (p.γ : ℂ) ^ 2 + (p.«λ» : ℂ) ^ 2 + (p.μ : ℂ) ^ 2 +
        eigenvalueQ p (paramEigenvalue p α v) =
      energySqFormula p α v := by
  rw [eigenvalueQ_paramEigenvalue_eq p hp α v hεv, eigenvalueQParam_def, energySqFormula_def]
  rw [summedBetheEquation_def] at hsum
  have hcomm :
      ∑ j : Fin L, ∑ m : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) =
        ∑ l : Fin L, ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) :=
    sum_comm
  linear_combination hsum - hcomm

/-! ## Section 4.6: Isotropic $XX$ Limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ -/

private theorem eval_bethePolyP_zero_ne_zero {L : ℕ} (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) : (bethePolyP ε).eval (0 : ℂ) ≠ 0 := by
  rw [eval_bethePolyP]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [zero_sub, neg_ne_zero]
  exact Complex.ofReal_ne_zero.mpr (hε j)

private theorem tendsto_xx_β :
    Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
  have h : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).tendsto
  rwa [Complex.ofReal_zero] at h

private theorem tendsto_xx_γ :
    Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.2.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
  have h : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.2.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp continuousAt_snd)).tendsto
  rwa [Complex.ofReal_zero] at h

private theorem tendsto_xx_lam :
    Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.2.2 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
  have h : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (x.2.2 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_snd.comp continuousAt_snd)).tendsto
  rwa [Complex.ofReal_zero] at h

private theorem tendsto_xx_neg_β :
    Filter.Tendsto (fun x : ℝ × ℝ × ℝ => -(x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
  simpa only [neg_zero] using tendsto_xx_β.neg

private theorem continuousAt_energySqFormula_xx {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (α : ℂ) (v : Fin L → ℂ) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v)
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v) =
        fun x : ℝ × ℝ × ℝ =>
          (μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l +
            (1 / 2 : ℂ) * (2 * α - (L : ℂ)) * (∑ j : Fin L, (ε j : ℂ)) +
            (1 / 2 : ℂ) *
              ((2 * (x.2.2 : ℂ) ^ 2 - α ^ 2 * (x.1 : ℂ)) *
                  ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)) +
                (2 * (x.2.1 : ℂ) ^ 2 + α ^ 2 * (x.1 : ℂ)) *
                  ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))) :=
    funext fun x => energySqFormula_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v
  rw [hfun]
  have hβ : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.1 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hγ : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.2.1 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp continuousAt_snd)
  have hlam : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.2.2 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_snd.comp continuousAt_snd)
  have hP0 : (bethePolyP ε).eval (0 : ℂ) ≠ 0 := eval_bethePolyP_zero_ne_zero ε hε
  have hP_pos : (bethePolyP ε).eval (((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero] using hP0
  have hP_neg : (bethePolyP ε).eval (-(((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ)) ≠ 0 := by
    simpa only [Complex.ofReal_zero, neg_zero] using hP0
  have hq1 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ => (bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    ((bethePolyQ v).continuousAt.comp hβ).div ((bethePolyP ε).continuousAt.comp hβ) hP_pos
  have hq2 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ =>
        (bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    ((bethePolyQ v).continuousAt.comp hβ.neg).div ((bethePolyP ε).continuousAt.comp hβ.neg) hP_neg
  have hc1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => 2 * (x.2.2 : ℂ) ^ 2 - α ^ 2 * (x.1 : ℂ))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (continuousAt_const.mul (hlam.pow 2)).sub (continuousAt_const.mul hβ)
  have hc2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => 2 * (x.2.1 : ℂ) ^ 2 + α ^ 2 * (x.1 : ℂ))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (continuousAt_const.mul (hγ.pow 2)).add (continuousAt_const.mul hβ)
  exact continuousAt_const.add (continuousAt_const.mul ((hc1.mul hq1).add (hc2.mul hq2)))

/-- Continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ of the squared
energy formula (Section 4, Eq. (13)) for general $\alpha \in \mathbb{C}$ when $\epsilon_j \ne 0$.
-/
theorem tendsto_energySqFormula_xx_limit {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (α : ℂ) (v : Fin L → ℂ) :
    Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l +
        (1 / 2 : ℂ) * (2 * α - (L : ℂ)) * ∑ j : Fin L, (ε j : ℂ))) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v) =
        fun x : ℝ × ℝ × ℝ =>
          (μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l +
            (1 / 2 : ℂ) * (2 * α - (L : ℂ)) * (∑ j : Fin L, (ε j : ℂ)) +
            (1 / 2 : ℂ) *
              ((2 * (x.2.2 : ℂ) ^ 2 - α ^ 2 * (x.1 : ℂ)) *
                  ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)) +
                (2 * (x.2.1 : ℂ) ^ 2 + α ^ 2 * (x.1 : ℂ)) *
                  ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))) :=
    funext fun x => energySqFormula_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v
  rw [hfun]
  have hP0 : (bethePolyP ε).eval (0 : ℂ) ≠ 0 := eval_bethePolyP_zero_ne_zero ε hε
  have hq1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ))) :=
    ((bethePolyQ v).continuousAt.tendsto.comp tendsto_xx_β).div
      ((bethePolyP ε).continuousAt.tendsto.comp tendsto_xx_β) hP0
  have hq2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ =>
        (bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ))) :=
    ((bethePolyQ v).continuousAt.tendsto.comp tendsto_xx_neg_β).div
      ((bethePolyP ε).continuousAt.tendsto.comp tendsto_xx_neg_β) hP0
  have hc1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => 2 * (x.2.2 : ℂ) ^ 2 - α ^ 2 * (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa using
      (tendsto_const_nhds.mul (tendsto_xx_lam.pow 2)).sub (tendsto_const_nhds.mul tendsto_xx_β)
  have hc2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => 2 * (x.2.1 : ℂ) ^ 2 + α ^ 2 * (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa using
      (tendsto_const_nhds.mul (tendsto_xx_γ.pow 2)).add (tendsto_const_nhds.mul tendsto_xx_β)
  have ht1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (2 * (x.2.2 : ℂ) ^ 2 - α ^ 2 * (x.1 : ℂ)) *
        ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa only [zero_mul] using hc1.mul hq1
  have ht2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (2 * (x.2.1 : ℂ) ^ 2 + α ^ 2 * (x.1 : ℂ)) *
        ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ))))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa only [zero_mul] using hc2.mul hq2
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (ht1.add ht2))

/-- Continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ of $E^2$ for the
dark-state choice $\alpha_- = L / 2$, yielding $\mu^2$ when $\epsilon_j \ne 0$ (Section 4). -/
theorem tendsto_energySqFormula_xx_limit_dark {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (v : Fin L → ℂ) :
    Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ (alphaMinus L : ℂ) v)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((μ : ℂ) ^ 2)) := by
  have h := tendsto_energySqFormula_xx_limit μ ε hε (alphaMinus L : ℂ) v
  have hlim :
      (μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * (alphaMinus L : ℂ)) * v l +
          (1 / 2 : ℂ) * (2 * (alphaMinus L : ℂ) - (L : ℂ)) * ∑ j : Fin L, (ε j : ℂ) =
        (μ : ℂ) ^ 2 := by
    rw [alphaMinus_def]
    push_cast
    rw [← mul_sum]
    ring
  rw [hlim] at h
  exact h

/-- Continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ of $E^2$ for the
bright-state choice $\alpha_+ = (L + 2) / 2$, yielding $\mu^2 - 2\sum_l v_l + \sum_j \epsilon_j$
when $\epsilon_j \ne 0$ (Section 4). -/
theorem tendsto_energySqFormula_xx_limit_bright {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (v : Fin L → ℂ) :
    Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => energySqFormula ⟨x.2.1, x.2.2, μ, x.1, ε⟩ (alphaPlus L : ℂ) v)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((μ : ℂ) ^ 2 - 2 * (∑ l : Fin L, v l) + ∑ j : Fin L, (ε j : ℂ))) := by
  have h := tendsto_energySqFormula_xx_limit μ ε hε (alphaPlus L : ℂ) v
  have hlim :
      (μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * (alphaPlus L : ℂ)) * v l +
          (1 / 2 : ℂ) * (2 * (alphaPlus L : ℂ) - (L : ℂ)) * ∑ j : Fin L, (ε j : ℂ) =
        (μ : ℂ) ^ 2 - 2 * (∑ l : Fin L, v l) + ∑ j : Fin L, (ε j : ℂ) := by
    rw [alphaPlus_def]
    push_cast
    have h1 : (L : ℂ) - 2 * (((L : ℂ) + 1 + 1) / 2) = -2 := by ring
    rw [h1, ← mul_sum]
    ring
  rw [hlim] at h
  exact h

/-- In the isotropic $XX$ limit $\beta = \gamma = \lambda = 0$ (under `p.WellFormed`), the
dark-state choice $\alpha_- = L / 2$ yields $E^2 = \mu^2$ (Section 4). -/
theorem energySqFormula_xx_limit_dark {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (v : Fin L → ℂ) (hβ : p.β = 0) (hγ : p.γ = 0) (hlam : p.«λ» = 0) :
    energySqFormula p (alphaMinus L : ℂ) v = (p.μ : ℂ) ^ 2 := by
  have hε : ∀ j : Fin L, p.ε j ≠ 0 :=
    fun j => ne_of_gt (by linarith [hp.sub_pos j] : 0 < p.ε j)
  have hp0 : (⟨(0 : ℝ), (0 : ℝ), p.μ, (0 : ℝ), p.ε⟩ : ModelParams L) = p := by
    cases p; simp_all
  rw [← hp0]
  exact tendsto_nhds_unique
    (continuousAt_energySqFormula_xx p.μ p.ε hε (alphaMinus L : ℂ) v).tendsto
    (tendsto_energySqFormula_xx_limit_dark p.μ p.ε hε v)

/-- In the isotropic $XX$ limit $\beta = \gamma = \lambda = 0$ (under `p.WellFormed`), the
bright-state choice $\alpha_+ = (L + 2) / 2$ yields
$E^2 = \mu^2 - 2\sum_{l=1}^L v_l + \sum_{j=1}^L \epsilon_j$ (Section 4). -/
theorem energySqFormula_xx_limit_bright {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (v : Fin L → ℂ) (hβ : p.β = 0) (hγ : p.γ = 0) (hlam : p.«λ» = 0) :
    energySqFormula p (alphaPlus L : ℂ) v =
      (p.μ : ℂ) ^ 2 - 2 * (∑ l : Fin L, v l) + ∑ j : Fin L, (p.ε j : ℂ) := by
  have hε : ∀ j : Fin L, p.ε j ≠ 0 :=
    fun j => ne_of_gt (by linarith [hp.sub_pos j] : 0 < p.ε j)
  have hp0 : (⟨(0 : ℝ), (0 : ℝ), p.μ, (0 : ℝ), p.ε⟩ : ModelParams L) = p := by
    cases p; simp_all
  rw [← hp0]
  exact tendsto_nhds_unique
    (continuousAt_energySqFormula_xx p.μ p.ε hε (alphaPlus L : ℂ) v).tendsto
    (tendsto_energySqFormula_xx_limit_bright p.μ p.ε hε v)

private theorem continuousAt_betheEquationLHS_xx {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v)
    (l : Fin L) (hl0 : v l ≠ 0) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => betheEquationLHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l)
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => betheEquationLHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l) =
        fun x : ℝ × ℝ × ℝ =>
          (1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
              (∏ m : Fin L, (v l - (ε m : ℂ))) *
            (((α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2) / (v l - (x.1 : ℂ))) *
                ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)) -
              ((α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2) / (v l + (x.1 : ℂ))) *
                ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))) :=
    funext fun x => betheEquationLHS_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l
  rw [hfun]
  have hβ : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.1 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hγ : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.2.1 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp continuousAt_snd)
  have hlam : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.2.2 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_snd.comp continuousAt_snd)
  have hP0 : (bethePolyP ε).eval (0 : ℂ) ≠ 0 := eval_bethePolyP_zero_ne_zero ε hε
  have hP_pos : (bethePolyP ε).eval (((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero] using hP0
  have hP_neg : (bethePolyP ε).eval (-(((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ)) ≠ 0 := by
    simpa only [Complex.ofReal_zero, neg_zero] using hP0
  have hsub0 : v l - (((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero, sub_zero] using hl0
  have hadd0 : v l + (((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero, add_zero] using hl0
  have hprod_v : ContinuousAt
      (fun _ : ℝ × ℝ × ℝ => ∏ n ∈ univ.erase l, (1 / (v l - v n)))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    tendsto_finsetProd _ fun n hn =>
      continuousAt_const.div continuousAt_const (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm))
  have ht1 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ =>
        ((α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2) / (v l - (x.1 : ℂ))) *
          ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (((continuousAt_const.mul hβ).sub (continuousAt_const.mul (hlam.pow 2))).div
      (continuousAt_const.sub hβ) hsub0).mul
      (((bethePolyQ v).continuousAt.comp hβ).div ((bethePolyP ε).continuousAt.comp hβ) hP_pos)
  have ht2 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ =>
        ((α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2) / (v l + (x.1 : ℂ))) *
          ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ))))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (((continuousAt_const.mul hβ).add (continuousAt_const.mul (hγ.pow 2))).div
      (continuousAt_const.add hβ) hadd0).mul
      (((bethePolyQ v).continuousAt.comp hβ.neg).div
        ((bethePolyP ε).continuousAt.comp hβ.neg) hP_neg)
  exact ((continuousAt_const.mul hprod_v).mul continuousAt_const).mul (ht1.sub ht2)

/-- Continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ of the left-hand
side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)) when $\epsilon_j \ne 0$, $v$ is
injective, and $v_l \ne 0$. -/
theorem tendsto_betheEquationLHS_xx_limit {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j : Fin L, ε j ≠ 0) (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v)
    (l : Fin L) (hl0 : v l ≠ 0) :
    Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => betheEquationLHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => betheEquationLHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l) =
        fun x : ℝ × ℝ × ℝ =>
          (1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
              (∏ m : Fin L, (v l - (ε m : ℂ))) *
            (((α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2) / (v l - (x.1 : ℂ))) *
                ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)) -
              ((α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2) / (v l + (x.1 : ℂ))) *
                ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))) :=
    funext fun x => betheEquationLHS_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l
  rw [hfun]
  have hP0 : (bethePolyP ε).eval (0 : ℂ) ≠ 0 := eval_bethePolyP_zero_ne_zero ε hε
  have hprod_v : Filter.Tendsto
      (fun _ : ℝ × ℝ × ℝ => ∏ n ∈ univ.erase l, (1 / (v l - v n)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 (∏ n ∈ univ.erase l, (1 / (v l - v n)))) :=
    tendsto_finsetProd _ fun n hn =>
      tendsto_const_nhds.div tendsto_const_nhds (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm))
  have hq1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ))) :=
    ((bethePolyQ v).continuousAt.tendsto.comp tendsto_xx_β).div
      ((bethePolyP ε).continuousAt.tendsto.comp tendsto_xx_β) hP0
  have hq2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ =>
        (bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ))) :=
    ((bethePolyQ v).continuousAt.tendsto.comp tendsto_xx_neg_β).div
      ((bethePolyP ε).continuousAt.tendsto.comp tendsto_xx_neg_β) hP0
  have hsub_v : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => v l - (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (v l)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_xx_β
  have hadd_v : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => v l + (x.1 : ℂ))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (v l)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_xx_β
  have hn1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa using
      (tendsto_const_nhds.mul tendsto_xx_β).sub (tendsto_const_nhds.mul (tendsto_xx_lam.pow 2))
  have hn2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℂ)) := by
    simpa using
      (tendsto_const_nhds.mul tendsto_xx_β).add (tendsto_const_nhds.mul (tendsto_xx_γ.pow 2))
  have hq_lhs1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2) / (v l - (x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℂ) / v l)) :=
    hn1.div hsub_v hl0
  rw [zero_div] at hq_lhs1
  have hq_lhs2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => (α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2) / (v l + (x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℂ) / v l)) :=
    hn2.div hadd_v hl0
  rw [zero_div] at hq_lhs2
  have ht1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ =>
        ((α ^ 2 * (x.1 : ℂ) - 2 * (x.2.2 : ℂ) ^ 2) / (v l - (x.1 : ℂ))) *
          ((bethePolyQ v).eval (x.1 : ℂ) / (bethePolyP ε).eval (x.1 : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((0 : ℂ) * ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ)))) :=
    hq_lhs1.mul hq1
  rw [zero_mul] at ht1
  have ht2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ =>
        ((α ^ 2 * (x.1 : ℂ) + 2 * (x.2.1 : ℂ) ^ 2) / (v l + (x.1 : ℂ))) *
          ((bethePolyQ v).eval (-(x.1 : ℂ)) / (bethePolyP ε).eval (-(x.1 : ℂ))))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((0 : ℂ) * ((bethePolyQ v).eval (0 : ℂ) / (bethePolyP ε).eval (0 : ℂ)))) :=
    hq_lhs2.mul hq2
  rw [zero_mul] at ht2
  have hfront : Filter.Tendsto
      (fun _ : ℝ × ℝ × ℝ =>
        (1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
          ∏ m : Fin L, (v l - (ε m : ℂ)))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 ((1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
        ∏ m : Fin L, (v l - (ε m : ℂ)))) :=
    (tendsto_const_nhds.mul hprod_v).mul tendsto_const_nhds
  simpa only [sub_zero, mul_zero] using hfront.mul (ht1.sub ht2)

private theorem continuousAt_betheEquationRHS_xx {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v) (l : Fin L)
    (hεv : ∀ j : Fin L, (ε j : ℂ) ≠ v l) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => betheEquationRHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l)
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => betheEquationRHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l) =
        fun x : ℝ × ℝ × ℝ =>
          ((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (ε j : ℂ) +
            ∑ j : Fin L, ((ε j : ℂ) ^ 2 - (x.1 : ℂ) ^ 2) / ((ε j : ℂ) - v l) +
            2 * ∑ m ∈ univ.erase l, (v l * v m - (x.1 : ℂ) ^ 2) / (v l - v m) :=
    funext fun x => betheEquationRHS_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l
  rw [hfun]
  have hβ : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.1 : ℂ)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hsum1 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ => ∑ j : Fin L, ((ε j : ℂ) ^ 2 - (x.1 : ℂ) ^ 2) / ((ε j : ℂ) - v l))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    tendsto_finsetSum _ fun j _ =>
      (continuousAt_const.sub (hβ.pow 2)).div continuousAt_const (sub_ne_zero.mpr (hεv j))
  have hsum2 : ContinuousAt
      (fun x : ℝ × ℝ × ℝ => ∑ m ∈ univ.erase l, (v l * v m - (x.1 : ℂ) ^ 2) / (v l - v m))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    tendsto_finsetSum _ fun m hm =>
      (continuousAt_const.sub (hβ.pow 2)).div continuousAt_const
        (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hm).symm))
  exact (continuousAt_const.add hsum1).add (continuousAt_const.mul hsum2)

/-- Continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ of the right-hand
side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)) when $v$ is injective and
$\epsilon_j \ne v_l$. -/
theorem tendsto_betheEquationRHS_xx_limit {L : ℕ} (μ : ℝ) (ε : Fin L → ℝ)
    (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v) (l : Fin L)
    (hεv : ∀ j : Fin L, (ε j : ℂ) ≠ v l) :
    Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => betheEquationRHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l)
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 (((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (ε j : ℂ) +
        ∑ j : Fin L, (ε j : ℂ) ^ 2 / ((ε j : ℂ) - v l) +
        2 * ∑ m ∈ univ.erase l, (v l * v m) / (v l - v m))) := by
  have hfun :
      (fun x : ℝ × ℝ × ℝ => betheEquationRHS ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l) =
        fun x : ℝ × ℝ × ℝ =>
          ((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (ε j : ℂ) +
            ∑ j : Fin L, ((ε j : ℂ) ^ 2 - (x.1 : ℂ) ^ 2) / ((ε j : ℂ) - v l) +
            2 * ∑ m ∈ univ.erase l, (v l * v m - (x.1 : ℂ) ^ 2) / (v l - v m) :=
    funext fun x => betheEquationRHS_def ⟨x.2.1, x.2.2, μ, x.1, ε⟩ α v l
  rw [hfun]
  have hsum1 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => ∑ j : Fin L, ((ε j : ℂ) ^ 2 - (x.1 : ℂ) ^ 2) / ((ε j : ℂ) - v l))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 (∑ j : Fin L, (ε j : ℂ) ^ 2 / ((ε j : ℂ) - v l))) :=
    tendsto_finsetSum _ fun j _ => by
      have hnum : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => (ε j : ℂ) ^ 2 - (x.1 : ℂ) ^ 2)
          (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 ((ε j : ℂ) ^ 2)) := by
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
          tendsto_const_nhds.sub (tendsto_xx_β.pow 2)
      exact hnum.div tendsto_const_nhds (sub_ne_zero.mpr (hεv j))
  have hsum2 : Filter.Tendsto
      (fun x : ℝ × ℝ × ℝ => ∑ m ∈ univ.erase l, (v l * v m - (x.1 : ℂ) ^ 2) / (v l - v m))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (𝓝 (∑ m ∈ univ.erase l, (v l * v m) / (v l - v m))) :=
    tendsto_finsetSum _ fun m hm => by
      have hnum : Filter.Tendsto (fun x : ℝ × ℝ × ℝ => v l * v m - (x.1 : ℂ) ^ 2)
          (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 (v l * v m)) := by
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
          tendsto_const_nhds.sub (tendsto_xx_β.pow 2)
      exact hnum.div tendsto_const_nhds (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hm).symm))
  exact (tendsto_const_nhds.add hsum1).add (tendsto_const_nhds.mul hsum2)

/-- In the isotropic $XX$ limit $\beta = \gamma = \lambda = 0$, the Bethe Ansatz equations
(Eq. (11)) for nonzero roots $\{v_l\}$ reduce to the simplified algebraic form
$\sum_j \frac{\epsilon_j}{\epsilon_j - v_l} + 2\sum_{m \ne l} \frac{v_m}{v_l - v_m}
= 2\alpha - L$ (Section 4). -/
theorem betheAnsatzEquation_xx_limit_iff {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (α : ℂ) (v : Fin L → ℂ) (hv : Function.Injective v)
    (hεv : ∀ j l : Fin L, (p.ε j : ℂ) ≠ v l) (hv0 : ∀ l : Fin L, v l ≠ 0)
    (hβ : p.β = 0) (hγ : p.γ = 0) (hlam : p.«λ» = 0) :
    BetheAnsatzEquation p α v ↔
      ∀ l : Fin L,
        ∑ j : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v l) +
          2 * ∑ m ∈ univ.erase l, v m / (v l - v m) =
        2 * α - (L : ℂ) := by
  have hε : ∀ j : Fin L, p.ε j ≠ 0 :=
    fun j => ne_of_gt (by linarith [hp.sub_pos j] : 0 < p.ε j)
  have hp0 : (⟨(0 : ℝ), (0 : ℝ), p.μ, (0 : ℝ), p.ε⟩ : ModelParams L) = p := by
    cases p; simp_all
  rw [betheAnsatzEquation_iff]
  refine forall_congr' fun l => ?_
  have hLHS : betheEquationLHS p α v l = 0 := by
    rw [← hp0]
    exact tendsto_nhds_unique
      (continuousAt_betheEquationLHS_xx p.μ p.ε hε α v hv l (hv0 l)).tendsto
      (tendsto_betheEquationLHS_xx_limit p.μ p.ε hε α v hv l (hv0 l))
  have hRHS :
      betheEquationRHS p α v l =
        ((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (p.ε j : ℂ) +
          ∑ j : Fin L, (p.ε j : ℂ) ^ 2 / ((p.ε j : ℂ) - v l) +
          2 * ∑ m ∈ univ.erase l, (v l * v m) / (v l - v m) := by
    rw [← hp0]
    exact tendsto_nhds_unique
      (continuousAt_betheEquationRHS_xx p.μ p.ε α v hv l fun j => hεv j l).tendsto
      (tendsto_betheEquationRHS_xx_limit p.μ p.ε α v hv l fun j => hεv j l)
  have hRHS_fac :
      betheEquationRHS p α v l =
        v l * ((L : ℂ) - 2 * α +
          ∑ j : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v l) +
          2 * ∑ m ∈ univ.erase l, v m / (v l - v m)) := by
    rw [hRHS]
    have h1 :
        -(∑ j : Fin L, (p.ε j : ℂ)) + ∑ j : Fin L, (p.ε j : ℂ) ^ 2 / ((p.ε j : ℂ) - v l) =
          v l * ∑ j : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v l) := by
      rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hj : (p.ε j : ℂ) - v l ≠ 0 := sub_ne_zero.mpr (hεv j l)
      field_simp
      ring
    have h2 :
        2 * ∑ m ∈ univ.erase l, (v l * v m) / (v l - v m) =
          v l * (2 * ∑ m ∈ univ.erase l, v m / (v l - v m)) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun m _ => by ring
    linear_combination h1 + h2
  rw [hLHS, hRHS_fac, eq_comm, mul_eq_zero, or_iff_right (hv0 l)]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- In the isotropic $XX$ limit $\beta = \gamma = \lambda = 0$, the dark-state choice
$\alpha_- = L / 2$ reduces the Bethe Ansatz equations (Eq. (11)) for nonzero roots $\{v_l\}$ to
$\sum_{j=1}^L \frac{\epsilon_j}{\epsilon_j - v_l}
+ 2\sum_{m \ne l} \frac{v_m}{v_l - v_m} = 0$ (Section 4). -/
theorem betheAnsatzEquation_xx_limit_dark_iff {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (v : Fin L → ℂ) (hv : Function.Injective v)
    (hεv : ∀ j l : Fin L, (p.ε j : ℂ) ≠ v l) (hv0 : ∀ l : Fin L, v l ≠ 0)
    (hβ : p.β = 0) (hγ : p.γ = 0) (hlam : p.«λ» = 0) :
    BetheAnsatzEquation p (alphaMinus L : ℂ) v ↔
      ∀ l : Fin L,
        ∑ j : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v l) +
          2 * ∑ m ∈ univ.erase l, v m / (v l - v m) = 0 := by
  rw [betheAnsatzEquation_xx_limit_iff p hp (alphaMinus L : ℂ) v hv hεv hv0 hβ hγ hlam,
    alphaMinus_def]
  push_cast
  have h0 : 2 * (((L : ℂ) + 1 - 1) / 2) - (L : ℂ) = 0 := by ring
  rw [h0]

/-- In the isotropic $XX$ limit $\beta = \gamma = \lambda = 0$, the bright-state choice
$\alpha_+ = (L + 2) / 2$ reduces the Bethe Ansatz equations (Eq. (11)) for nonzero roots $\{v_l\}$
to $\sum_{j=1}^L \frac{\epsilon_j}{\epsilon_j - v_l}
+ 2\sum_{m \ne l} \frac{v_m}{v_l - v_m} = 2$ (Section 4). -/
theorem betheAnsatzEquation_xx_limit_bright_iff {L : ℕ} (p : ModelParams L) (hp : p.WellFormed)
    (v : Fin L → ℂ) (hv : Function.Injective v)
    (hεv : ∀ j l : Fin L, (p.ε j : ℂ) ≠ v l) (hv0 : ∀ l : Fin L, v l ≠ 0)
    (hβ : p.β = 0) (hγ : p.γ = 0) (hlam : p.«λ» = 0) :
    BetheAnsatzEquation p (alphaPlus L : ℂ) v ↔
      ∀ l : Fin L,
        ∑ j : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v l) +
          2 * ∑ m ∈ univ.erase l, v m / (v l - v m) = 2 := by
  rw [betheAnsatzEquation_xx_limit_iff p hp (alphaPlus L : ℂ) v hv hεv hv0 hβ hγ hlam,
    alphaPlus_def]
  push_cast
  have h2 : 2 * (((L : ℂ) + 1 + 1) / 2) - (L : ℂ) = 2 := by ring
  rw [h2]

end Papers.arxiv_2303_17837
