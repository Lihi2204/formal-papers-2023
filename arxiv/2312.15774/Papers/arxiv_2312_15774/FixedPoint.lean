module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.SingleSpin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Replica-Symmetric Fixed Point and Target Overlap Matrix

This module proves the existence and uniqueness of the replica-symmetric fixed point
`(fixedPointP, fixedPointQ)` in the high-temperature regime `0 ≤ β < betaTilde S` via Banach's
contraction mapping theorem, and defines the repaired target overlap matrix `targetOverlap`
(`\label{def:q}`).

## Main declarations

- **Replica-symmetric fixed point**: `rsMapP`, `rsMapQ`, `rsMap`, `existsUnique_rsFixedPoint`,
  `fixedPointPQ`, `fixedPointP`, `fixedPointQ`, `targetOverlap`, `nu0Fixed`,
  `nu0Single_spinProd_eq_targetOverlap`, `nuT_zero_lastSpinProd_eq_targetOverlap`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 1 (`\label{prop:ac21}`, `\label{def:q}`, lines 164–192) and Section 3 (line 474):
    `rsMapP`, `rsMapQ`, `existsUnique_rsFixedPoint`, `fixedPointP`, `fixedPointQ`,
    `targetOverlap`, `nuT_zero_lastSpinProd_eq_targetOverlap`.

## Formalization notes

- In `\label{def:q}` (lines 187–190), the cases for $k = l$ and $k \neq l$ are swapped relative
  to line 474 ($Q_{k, l} = \nu_0(\epsilon_{k, l})$) and `\label{claim: basis to overlap}`;
  `targetOverlap` uses $p$ on the diagonal $k = l$ and $q$ off the diagonal $k \neq l$.
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 3. Replica-Symmetric Fixed Point via Banach Contraction -/

/-- First coordinate of the replica-symmetric fixed-point map:
$T_p(p, q) = \nu_0^{\mathrm{single}}(s_0^2)$. -/
noncomputable def rsMapP (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : ℝ :=
  nu0Single (S := S) (n := 1) β D h pq.1 pq.2 (fun s ↦ (Spin.toReal (s 0)) ^ 2)

theorem rsMapP_def (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) :
    rsMapP S β D h pq =
      nu0Single (S := S) (n := 1) β D h pq.1 pq.2 (fun s ↦ (Spin.toReal (s 0)) ^ 2) := rfl

/-- Second coordinate of the replica-symmetric fixed-point map:
$T_q(p, q) = \nu_0^{\mathrm{single}}(s_0 s_1)$. -/
noncomputable def rsMapQ (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : ℝ :=
  nu0Single (S := S) (n := 2) β D h pq.1 pq.2 (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1))

theorem rsMapQ_def (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) :
    rsMapQ S β D h pq =
      nu0Single (S := S) (n := 2) β D h pq.1 pq.2
        (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) := rfl

/-- Replica-symmetric fixed-point map $(p, q) \mapsto (T_p(p, q), T_q(p, q))$. -/
noncomputable def rsMap (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : ℝ × ℝ :=
  (rsMapP S β D h pq, rsMapQ S β D h pq)

theorem rsMap_def (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) :
    rsMap S β D h pq = (rsMapP S β D h pq, rsMapQ S β D h pq) := rfl

private lemma singleSpinQuenched_two_prod_eq_sq {S : ℕ} (β D h p q η : ℝ) :
    singleSpinQuenched (S := S) (n := 2) β D h p q η
        (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) =
      (singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2 := by
  let e₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e₁ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hdisj : ∀ i j : Fin 1, e₀ i ≠ e₁ j := fun _ _ h0 ↦ by
    have : (0 : Fin 2) = 1 := h0; simp at this
  have hsplit := singleSpinQuenched_mul_of_disjoint β D h p q η e₀ e₁ hdisj
    (fun s : Fin 1 → Spin S ↦ Spin.toReal (s 0)) (fun s : Fin 1 → Spin S ↦ Spin.toReal (s 0))
  rw [sq]; exact hsplit

theorem rsMapP_nonneg (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : 0 ≤ rsMapP S β D h pq :=
  nu0Single_nonneg β D h pq.1 pq.2 fun _ ↦ sq_nonneg _

theorem rsMapP_le (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : rsMapP S β D h pq ≤ (S : ℝ) ^ 2 :=
  (abs_le.mp (abs_nu0Single_le_of_bdd β D h pq.1 pq.2 fun s ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact Spin.toReal_sq_le (s 0))).2

theorem rsMapQ_nonneg (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : 0 ≤ rsMapQ S β D h pq := by
  rw [rsMapQ_def, nu0Single_def]
  refine integral_nonneg fun η ↦ ?_
  rw [singleSpinQuenched_two_prod_eq_sq]
  exact sq_nonneg _

theorem rsMapQ_le (S : ℕ) (β D h : ℝ) (pq : ℝ × ℝ) : rsMapQ S β D h pq ≤ (S : ℝ) ^ 2 :=
  (abs_le.mp (abs_nu0Single_le_of_bdd β D h pq.1 pq.2 fun s ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (Spin.abs_toReal_le _) (Spin.abs_toReal_le _)
      (abs_nonneg _) (Nat.cast_nonneg S))).2

private noncomputable def ssWeightAB {S : ℕ} (D h a b : ℝ) (s : Spin S) : ℝ :=
  Real.exp (Spin.toReal s * (a + h) + (Spin.toReal s) ^ 2 * (D + b))

private noncomputable def ssPartAB (S : ℕ) (D h a b : ℝ) : ℝ :=
  ∑ s : Spin S, ssWeightAB D h a b s

private lemma ssPartAB_pos (S : ℕ) (D h a b : ℝ) : 0 < ssPartAB S D h a b :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma ssPartAB_ne_zero (S : ℕ) (D h a b : ℝ) : ssPartAB S D h a b ≠ 0 :=
  (ssPartAB_pos S D h a b).ne'

private noncomputable def ssMom (S : ℕ) (D h a b : ℝ) (k : ℕ) : ℝ :=
  (∑ s : Spin S, (Spin.toReal s) ^ k * ssWeightAB D h a b s) / ssPartAB S D h a b

private lemma abs_ssMom_le (S : ℕ) (D h a b : ℝ) (k : ℕ) : |ssMom S D h a b k| ≤ (S : ℝ) ^ k := by
  rw [ssMom, Finset.sum_div]
  have hwt : ∀ s : Spin S, 0 ≤ ssWeightAB D h a b s / ssPartAB S D h a b := fun s ↦
    div_nonneg (Real.exp_pos _).le (ssPartAB_pos S D h a b).le
  calc
    |∑ s : Spin S, (Spin.toReal s) ^ k * ssWeightAB D h a b s / ssPartAB S D h a b|
      ≤ ∑ s : Spin S, |(Spin.toReal s) ^ k| * (ssWeightAB D h a b s / ssPartAB S D h a b) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_))
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (hwt s)]
    _ ≤ ∑ s : Spin S, (S : ℝ) ^ k * (ssWeightAB D h a b s / ssPartAB S D h a b) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
          (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (Spin.abs_toReal_le s) k) (hwt s)
    _ = (S : ℝ) ^ k := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change (S : ℝ) ^ k * (ssPartAB S D h a b / ssPartAB S D h a b) = (S : ℝ) ^ k
      rw [div_self (ssPartAB_ne_zero S D h a b), mul_one]

private lemma ssMom_one_eq_singleSpinQuenched {S : ℕ} (β D h p q η : ℝ) :
    ssMom S D h (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 1 =
      singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0)) := by
  let e : (Fin 1 → Spin S) ≃ Spin S := Equiv.funUnique (Fin 1) (Spin S)
  rw [ssMom, ssPartAB, singleSpinQuenched_def, pow_one, ← Equiv.sum_comp e.symm]
  simp [e, ssWeightAB, singleSpinWeight_def, singleSpinPart_def]

private lemma ssMom_two_eq_singleSpinQuenched {S : ℕ} (β D h p q η : ℝ) :
    ssMom S D h (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 2 =
      singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) := by
  let e : (Fin 1 → Spin S) ≃ Spin S := Equiv.funUnique (Fin 1) (Spin S)
  rw [ssMom, ssPartAB, singleSpinQuenched_def, pow_one, ← Equiv.sum_comp e.symm]
  simp [e, ssWeightAB, singleSpinWeight_def, singleSpinPart_def]

private lemma ssMom_one_sq_eq_singleSpinQuenched {S : ℕ} (β D h p q η : ℝ) :
    (ssMom S D h (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 1) ^ 2 =
      singleSpinQuenched (S := S) (n := 2) β D h p q η
        (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) := by
  rw [singleSpinQuenched_two_prod_eq_sq, ssMom_one_eq_singleSpinQuenched]

private lemma continuous_ssMom_comp (S : ℕ) (D h : ℝ) (aOf bOf : ℝ → ℝ)
    (ha : Continuous aOf) (hb : Continuous bOf) (k : ℕ) :
    Continuous (fun x ↦ ssMom S D h (aOf x) (bOf x) k) := by
  unfold ssMom ssPartAB ssWeightAB
  refine Continuous.div ?_ (continuous_finsetSum _ fun s _ ↦ ?_)
    (fun x ↦ ssPartAB_ne_zero S D h (aOf x) (bOf x))
  · exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul (by fun_prop)
  · fun_prop

private lemma hasDerivAt_ssMom_of_ab (S : ℕ) (D h : ℝ) {aOf bOf : ℝ → ℝ}
    {q a' b' : ℝ} (ha : HasDerivAt aOf a' q) (hb : HasDerivAt bOf b' q) (k : ℕ) :
    HasDerivAt (fun x ↦ ssMom S D h (aOf x) (bOf x) k)
      (a' * (ssMom S D h (aOf q) (bOf q) (k + 1) -
          ssMom S D h (aOf q) (bOf q) k * ssMom S D h (aOf q) (bOf q) 1) +
        b' * (ssMom S D h (aOf q) (bOf q) (k + 2) -
          ssMom S D h (aOf q) (bOf q) k * ssMom S D h (aOf q) (bOf q) 2)) q := by
  have hw : ∀ s : Spin S, HasDerivAt (fun x ↦ ssWeightAB D h (aOf x) (bOf x) s)
      ((a' * Spin.toReal s + b' * (Spin.toReal s) ^ 2) * ssWeightAB D h (aOf q) (bOf q) s) q := by
    intro s
    have hlin : HasDerivAt (fun x ↦ Spin.toReal s * (aOf x + h)) (Spin.toReal s * a') q :=
      (ha.add_const h).const_mul _
    have hqd : HasDerivAt (fun x ↦ (Spin.toReal s) ^ 2 * (D + bOf x))
        ((Spin.toReal s) ^ 2 * b') q := (hb.const_add D).const_mul _
    exact ((hlin.add hqd).exp).congr_deriv (by simp [ssWeightAB]; ring)
  have hnum : HasDerivAt
      (fun x ↦ ∑ s : Spin S, (Spin.toReal s) ^ k * ssWeightAB D h (aOf x) (bOf x) s)
      (∑ s : Spin S, (Spin.toReal s) ^ k *
        ((a' * Spin.toReal s + b' * (Spin.toReal s) ^ 2) *
          ssWeightAB D h (aOf q) (bOf q) s)) q := by
    convert HasDerivAt.fun_sum (u := Finset.univ)
      (fun s _ ↦ (hw s).const_mul ((Spin.toReal s) ^ k))
  have hden : HasDerivAt (fun x ↦ ssPartAB S D h (aOf x) (bOf x))
      (∑ s : Spin S, (a' * Spin.toReal s + b' * (Spin.toReal s) ^ 2) *
        ssWeightAB D h (aOf q) (bOf q) s) q := by
    change HasDerivAt (fun x ↦ ∑ s : Spin S, ssWeightAB D h (aOf x) (bOf x) s) _ q
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun s _ ↦ hw s)
  have hdiv := hnum.div hden (ssPartAB_ne_zero S D h (aOf q) (bOf q))
  refine hdiv.congr_deriv ?_
  have hZ : ssPartAB S D h (aOf q) (bOf q) ≠ 0 := ssPartAB_ne_zero S D h (aOf q) (bOf q)
  have hnum_exp : (∑ s : Spin S, (Spin.toReal s) ^ k *
        ((a' * Spin.toReal s + b' * (Spin.toReal s) ^ 2) * ssWeightAB D h (aOf q) (bOf q) s)) =
      a' * (∑ s : Spin S, (Spin.toReal s) ^ (k + 1) * ssWeightAB D h (aOf q) (bOf q) s) +
        b' * (∑ s : Spin S, (Spin.toReal s) ^ (k + 2) * ssWeightAB D h (aOf q) (bOf q) s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hden_exp : (∑ s : Spin S, (a' * Spin.toReal s + b' * (Spin.toReal s) ^ 2) *
        ssWeightAB D h (aOf q) (bOf q) s) =
      a' * (∑ s : Spin S, (Spin.toReal s) ^ 1 * ssWeightAB D h (aOf q) (bOf q) s) +
        b' * (∑ s : Spin S, (Spin.toReal s) ^ 2 * ssWeightAB D h (aOf q) (bOf q) s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [pow_one]; ring
  rw [hnum_exp, hden_exp]
  simp only [ssMom]
  field_simp [hZ]
  ring

private lemma hasDerivAt_ssMom_a (S : ℕ) (D h b a : ℝ) (k : ℕ) :
    HasDerivAt (fun x ↦ ssMom S D h x b k)
      (ssMom S D h a b (k + 1) - ssMom S D h a b k * ssMom S D h a b 1) a := by
  simpa using hasDerivAt_ssMom_of_ab S D h (hasDerivAt_id a) (hasDerivAt_const a b) k

private lemma hasDerivAt_ssMom_b (S : ℕ) (D h a b : ℝ) (k : ℕ) :
    HasDerivAt (fun x ↦ ssMom S D h a x k)
      (ssMom S D h a b (k + 2) - ssMom S D h a b k * ssMom S D h a b 2) b := by
  simpa using hasDerivAt_ssMom_of_ab S D h (hasDerivAt_const b a) (hasDerivAt_id b) k

private lemma hasDerivAt_sqrt_of_pos {q : ℝ} (hq : 0 < q) :
    HasDerivAt Real.sqrt (2 * Real.sqrt q)⁻¹ q := by
  have hd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hq.ne')).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hq) fun x _ ↦ Real.sqrt_eq_rpow x)
  refine hd.congr_deriv ?_
  have hpow : q ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt q)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
  rw [hpow, inv_eq_one_div, one_div_mul_one_div, mul_comm (2 : ℝ) (Real.sqrt q), one_div]

private lemma integral_bound_le_of_bdd {g' : ℝ → ℝ} {B : ℝ}
    (hm_g' : AEStronglyMeasurable g' (gaussianReal 0 1)) (hB : ∀ η, |g' η| ≤ B) :
    |∫ η, g' η ∂(gaussianReal 0 1)| ≤ B := by
  refine (abs_integral_le_integral_abs).trans ?_
  have hint_abs : Integrable (fun η ↦ |g' η|) (gaussianReal 0 1) :=
    (Integrable.of_bound hm_g' B (Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs]; exact hB η)).abs
  simpa using integral_mono hint_abs (integrable_const B) hB

private lemma hasDerivAt_integral_gaussian_of_bdd {g g' : ℝ → ℝ → ℝ} {C B : ℝ}
    (hm_g : ∀ x, AEStronglyMeasurable (g x) (gaussianReal 0 1))
    (hm_g' : ∀ x, AEStronglyMeasurable (g' x) (gaussianReal 0 1))
    (hg_bound : ∀ x η, |g x η| ≤ C)
    (hg'_bound : ∀ x η, |g' x η| ≤ B)
    (hg_diff : ∀ η x, HasDerivAt (fun t ↦ g t η) (g' x η) x) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ η, g x η ∂(gaussianReal 0 1))
      (∫ η, g' x₀ η ∂(gaussianReal 0 1)) x₀ := by
  have hint_g : Integrable (g x₀) (gaussianReal 0 1) :=
    Integrable.of_bound (hm_g x₀) C (Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs]; exact hg_bound x₀ η)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hm_g) hint_g (hm_g' x₀)
    (Eventually.of_forall fun η x _ ↦ by rw [Real.norm_eq_abs]; exact hg'_bound x η)
    (integrable_const _) (Eventually.of_forall fun η x _ ↦ hg_diff η x)).2

private lemma integral_ss_lip_q_of_lt {β p q₁ q₂ C CA CA' CB : ℝ}
    (hq₁ : 0 ≤ q₁) (hq : q₁ < q₂)
    (φ : ℝ → ℝ) (f fA dfA fB : ℝ → ℝ → ℝ)
    (hφ_cont : ContinuousOn φ (Set.Icc q₁ q₂))
    (hφ_eq : ∀ q, φ q = ∫ η, f (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) ∂(gaussianReal 0 1))
    (hf_deriv : ∀ η, ∀ q ∈ Set.Ioo q₁ q₂,
      HasDerivAt (fun x ↦ f (β * Real.sqrt x * η) (β ^ 2 / 2 * (p - x)))
        ((β / (2 * Real.sqrt q)) * η * fA (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) -
          (β ^ 2 / 2) * fB (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q))) q)
    (hfA_deriv : ∀ a b, HasDerivAt (fun x ↦ fA x b) (dfA a b) a)
    (hf_cont : ∀ b, Continuous (fun a ↦ f a b))
    (hfA_cont : ∀ b, Continuous (fun a ↦ fA a b))
    (hdfA_cont : ∀ b, Continuous (fun a ↦ dfA a b))
    (hfB_cont : ∀ b, Continuous (fun a ↦ fB a b))
    (hf_bd : ∀ a b, |f a b| ≤ C) (hfA_bd : ∀ a b, |fA a b| ≤ CA)
    (hdfA_bd : ∀ a b, |dfA a b| ≤ CA') (hfB_bd : ∀ a b, |fB a b| ≤ CB) :
    |φ q₂ - φ q₁| ≤ (β ^ 2 / 2) * (CA' + CB) * (q₂ - q₁) := by
  let aOf : ℝ → ℝ → ℝ := fun q η ↦ β * Real.sqrt q * η
  let bOf : ℝ → ℝ := fun q ↦ β ^ 2 / 2 * (p - q)
  let g : ℝ → ℝ → ℝ := fun q η ↦ f (aOf q η) (bOf q)
  let gA : ℝ → ℝ → ℝ := fun q η ↦ fA (aOf q η) (bOf q)
  let gB : ℝ → ℝ → ℝ := fun q η ↦ fB (aOf q η) (bOf q)
  let gA' : ℝ → ℝ → ℝ := fun q η ↦ dfA (aOf q η) (bOf q)
  let g' : ℝ → ℝ → ℝ := fun q η ↦ (β / (2 * Real.sqrt q)) * η * gA q η - (β ^ 2 / 2) * gB q η
  let g'' : ℝ → ℝ → ℝ := fun q η ↦ (β ^ 2 / 2) * (gA' q η - gB q η)
  have hm_g : ∀ q, AEStronglyMeasurable (g q) (gaussianReal 0 1) := fun q ↦
    ((hf_cont (bOf q)).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hm_gA : ∀ q, AEStronglyMeasurable (gA q) (gaussianReal 0 1) := fun q ↦
    ((hfA_cont (bOf q)).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hm_gB : ∀ q, AEStronglyMeasurable (gB q) (gaussianReal 0 1) := fun q ↦
    ((hfB_cont (bOf q)).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hm_gA' : ∀ q, AEStronglyMeasurable (gA' q) (gaussianReal 0 1) := fun q ↦
    ((hdfA_cont (bOf q)).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hCA_nonneg : 0 ≤ CA := (abs_nonneg _).trans (hfA_bd 0 0)
  have hg'_bd : ∀ q, ∀ η,
      |g' q η| ≤ (|β| / (2 * Real.sqrt q) * CA) * |η| + (β ^ 2 / 2) * CB := fun q η ↦ by
    calc
      |g' q η| ≤ |β / (2 * Real.sqrt q) * η * gA q η| + |(β ^ 2 / 2) * gB q η| := abs_sub _ _
      _ = |β| / (2 * Real.sqrt q) * |η| * |gA q η| + (β ^ 2 / 2) * |gB q η| := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt q),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      _ ≤ |β| / (2 * Real.sqrt q) * |η| * CA + (β ^ 2 / 2) * CB := by
        have hA := hfA_bd (aOf q η) (bOf q)
        have hB := hfB_bd (aOf q η) (bOf q)
        gcongr
      _ = (|β| / (2 * Real.sqrt q) * CA) * |η| + (β ^ 2 / 2) * CB := by ring
  have hIBP : ∀ q ∈ Set.Ioo q₁ q₂,
      ∫ η, (β / (2 * Real.sqrt q)) * η * gA q η ∂(gaussianReal 0 1) =
        ∫ η, (β ^ 2 / 2) * gA' q η ∂(gaussianReal 0 1) := fun q hq_mem ↦ by
    have hq_pos : 0 < q := lt_of_le_of_lt hq₁ hq_mem.1
    let F : ℝ → ℝ := fun η ↦ gA q η
    have hF_deriv : ∀ η, HasDerivAt F ((β * Real.sqrt q) * gA' q η) η := fun η ↦ by
      have ha : HasDerivAt (fun x ↦ β * Real.sqrt q * x) (β * Real.sqrt q) η := by
        simpa using (hasDerivAt_id η).const_mul (β * Real.sqrt q)
      exact ((hfA_deriv (aOf q η) (bOf q)).comp η ha).congr_deriv (by simp [gA']; ring)
    have hF_der : deriv F = fun η ↦ (β * Real.sqrt q) * gA' q η :=
      funext fun η ↦ (hF_deriv η).deriv
    have hxf : Integrable (fun η ↦ η * F η) (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul CA).mono'
        (continuous_id.aestronglyMeasurable.mul (hm_gA q)) (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm CA]
      exact mul_le_mul_of_nonneg_left (hfA_bd (aOf q η) (bOf q)) (abs_nonneg η)
    have hdf : Integrable (deriv F) (gaussianReal 0 1) := by
      rw [hF_der]
      exact Integrable.of_bound ((hm_gA' q).const_mul _) (|β * Real.sqrt q| * CA')
        (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hdfA_bd (aOf q η) (bOf q)) (abs_nonneg _))
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal F
      (fun η ↦ (hF_deriv η).differentiableAt) hxf hdf
    rw [hF_der, integral_const_mul] at hibp
    have hL : (fun η ↦ (β / (2 * Real.sqrt q)) * η * gA q η) =
        fun η ↦ (β / (2 * Real.sqrt q)) * (η * F η) := by ext η; ring
    rw [hL, integral_const_mul, hibp, ← mul_assoc]
    have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hcoef : β / (2 * Real.sqrt q) * (β * Real.sqrt q) = β ^ 2 / 2 := by
      field_simp [hsqrt_ne]
    rw [hcoef, ← integral_const_mul]
  have hφ_deriv : ∀ q ∈ Set.Ioo q₁ q₂,
      HasDerivAt φ (∫ η, g'' q η ∂(gaussianReal 0 1)) q := fun q hq_mem ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo q hq_mem
    let s₀ := Metric.ball q (δ / 2)
    have hq_sub : s₀ ⊆ Set.Ioo q₁ q₂ := (Metric.ball_subset_ball (by linarith)).trans hδ_sub
    have hq_min : 0 < q - δ / 2 := by
      have : q - δ / 2 ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, Real.dist_eq, show (q - δ / 2) - q = -(δ / 2) by ring,
          abs_neg, abs_of_pos (by linarith)]
        linarith
      exact lt_of_le_of_lt hq₁ (hδ_sub this).1
    let C0 := |β| / (2 * Real.sqrt (q - δ / 2)) * CA
    have hbound_int : Integrable (fun η ↦ C0 * |η| + (β ^ 2 / 2) * CB) (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul C0).add
        (integrable_const _)
    have hm_g' : AEStronglyMeasurable (g' q) (gaussianReal 0 1) :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable.mul (hm_gA q)).sub
        ((hm_gB q).const_mul _)
    have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := s₀)
      (Metric.ball_mem_nhds q (by positivity))
      (Eventually.of_forall hm_g)
      (Integrable.of_bound (hm_g q) C (Eventually.of_forall fun η ↦ by
        rw [Real.norm_eq_abs]; exact hf_bd (aOf q η) (bOf q)))
      hm_g'
      (Eventually.of_forall fun η x hx ↦ by
        rw [Real.norm_eq_abs]
        have hx_gt : q - δ / 2 < x := by
          rw [Metric.mem_ball, Real.dist_eq] at hx
          linarith [(abs_lt.mp hx).1]
        have hsqrt_le : Real.sqrt (q - δ / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_gt.le
        have hinv : |β| / (2 * Real.sqrt x) ≤ |β| / (2 * Real.sqrt (q - δ / 2)) :=
          div_le_div_of_nonneg_left (abs_nonneg β) (mul_pos two_pos (Real.sqrt_pos.mpr hq_min))
            (mul_le_mul_of_nonneg_left hsqrt_le two_pos.le)
        have hcoeff : |β| / (2 * Real.sqrt x) * CA ≤ C0 :=
          mul_le_mul_of_nonneg_right hinv hCA_nonneg
        have hmul : |β| / (2 * Real.sqrt x) * CA * |η| ≤ C0 * |η| :=
          mul_le_mul_of_nonneg_right hcoeff (abs_nonneg η)
        exact (hg'_bd x η).trans (by linarith))
      hbound_int (Eventually.of_forall fun η x hx ↦ hf_deriv η x (hq_sub hx))
    have hint1 : Integrable (fun η ↦ (β / (2 * Real.sqrt q)) * η * gA q η) (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
        (|β| / (2 * Real.sqrt q) * CA)).mono'
        ((continuous_const.mul continuous_id).aestronglyMeasurable.mul (hm_gA q))
        (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt q)]
      have hA := hfA_bd (aOf q η) (bOf q)
      calc
        |β| / (2 * Real.sqrt q) * |η| * |gA q η| ≤
            |β| / (2 * Real.sqrt q) * |η| * CA := by gcongr
        _ = |β| / (2 * Real.sqrt q) * CA * |η| := by ring
    have hint2 : Integrable (fun η ↦ (β ^ 2 / 2) * gB q η) (gaussianReal 0 1) :=
      Integrable.of_bound ((hm_gB q).const_mul _) ((β ^ 2 / 2) * CB)
        (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
          exact mul_le_mul_of_nonneg_left (hfB_bd (aOf q η) (bOf q)) (by positivity))
    have hint3 : Integrable (fun η ↦ (β ^ 2 / 2) * gA' q η) (gaussianReal 0 1) :=
      Integrable.of_bound ((hm_gA' q).const_mul _) ((β ^ 2 / 2) * CA')
        (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
          exact mul_le_mul_of_nonneg_left (hdfA_bd (aOf q η) (bOf q)) (by positivity))
    have hderiv_eq : (∫ η, g' q η ∂(gaussianReal 0 1)) = ∫ η, g'' q η ∂(gaussianReal 0 1) := by
      have h2 : (fun η ↦ g'' q η) =
          fun η ↦ (β ^ 2 / 2) * gA' q η - (β ^ 2 / 2) * gB q η :=
        funext fun η ↦ by simp [g'']; ring
      change (∫ η, (β / (2 * Real.sqrt q)) * η * gA q η - (β ^ 2 / 2) * gB q η
          ∂(gaussianReal 0 1)) =
        ∫ η, g'' q η ∂(gaussianReal 0 1)
      rw [integral_sub hint1 hint2, hIBP q hq_mem, h2, integral_sub hint3 hint2]
    have hφ_fn : φ = fun x ↦ ∫ η, g x η ∂(gaussianReal 0 1) := funext hφ_eq
    rw [hφ_fn, ← hderiv_eq]
    exact hkey.2
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
    (fun q ↦ ∫ η, g'' q η ∂(gaussianReal 0 1)) hq hφ_cont hφ_deriv
  have hc_bd : |∫ η, g'' c η ∂(gaussianReal 0 1)| ≤ (β ^ 2 / 2) * (CA' + CB) := by
    refine integral_bound_le_of_bdd (((hm_gA' c).sub (hm_gB c)).const_mul _) fun η ↦ ?_
    calc
      |g'' c η| = (β ^ 2 / 2) * |gA' c η - gB c η| := by
        simp only [g'', abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      _ ≤ (β ^ 2 / 2) * (|gA' c η| + |gB c η|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ (β ^ 2 / 2) * (CA' + CB) := by
        have hA' := hdfA_bd (aOf c η) (bOf c)
        have hB := hfB_bd (aOf c η) (bOf c)
        gcongr
  have hslope : |φ q₂ - φ q₁| / (q₂ - q₁) = |∫ η, g'' c η ∂(gaussianReal 0 1)| := by
    rw [hc_eq, abs_div, abs_of_pos (sub_pos.mpr hq)]
  rw [← hslope] at hc_bd
  exact (div_le_iff₀ (sub_pos.mpr hq)).mp hc_bd

private lemma continuous_rsMapP_q (S : ℕ) (β D h p : ℝ) :
    Continuous (fun q : ℝ ↦ rsMapP S β D h (p, q)) := by
  have h_eq : (fun q : ℝ ↦ rsMapP S β D h (p, q)) =
      fun q ↦ ∫ η, ssMom S D h (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 2
        ∂(gaussianReal 0 1) := funext fun q ↦ by
    rw [rsMapP_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦
      (ssMom_two_eq_singleSpinQuenched β D h p q η).symm)
  rw [h_eq]
  refine continuous_of_dominated
    (fun q ↦ (continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
      continuous_const 2).aestronglyMeasurable)
    (fun q ↦ Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs]; exact abs_ssMom_le S D h _ _ 2)
    (integrable_const ((S : ℝ) ^ 2))
    (Eventually.of_forall fun η ↦ continuous_ssMom_comp S D h _ _
      ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)
      (continuous_const.mul (continuous_const.sub continuous_id)) 2)

private lemma continuous_rsMapQ_q (S : ℕ) (β D h p : ℝ) :
    Continuous (fun q : ℝ ↦ rsMapQ S β D h (p, q)) := by
  have h_eq : (fun q : ℝ ↦ rsMapQ S β D h (p, q)) =
      fun q ↦ ∫ η, (ssMom S D h (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 1) ^ 2
        ∂(gaussianReal 0 1) := funext fun q ↦ by
    rw [rsMapQ_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦
      (ssMom_one_sq_eq_singleSpinQuenched β D h p q η).symm)
  rw [h_eq]
  refine continuous_of_dominated
    (fun q ↦ ((continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
      continuous_const 1).pow 2).aestronglyMeasurable)
    (fun q ↦ Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_ssMom_le S D h
        (β * Real.sqrt q * η) (β ^ 2 / 2 * (p - q)) 1) 2)
    (integrable_const ((S : ℝ) ^ 2))
    (Eventually.of_forall fun η ↦ (continuous_ssMom_comp S D h _ _
      ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)
      (continuous_const.mul (continuous_const.sub continuous_id)) 1).pow 2)

private lemma rsMapP_lip_p (S : ℕ) (β D h q p₁ p₂ : ℝ) :
    |rsMapP S β D h (p₁, q) - rsMapP S β D h (p₂, q)| ≤
      β ^ 2 * (S : ℝ) ^ 4 * |p₁ - p₂| := by
  let φ : ℝ → ℝ := fun p ↦ rsMapP S β D h (p, q)
  let bOf : ℝ → ℝ := fun p ↦ β ^ 2 / 2 * (p - q)
  let g : ℝ → ℝ → ℝ := fun p η ↦ ssMom S D h (β * Real.sqrt q * η) (bOf p) 2
  let g' : ℝ → ℝ → ℝ := fun p η ↦ (β ^ 2 / 2) *
    (ssMom S D h (β * Real.sqrt q * η) (bOf p) 4 -
      (ssMom S D h (β * Real.sqrt q * η) (bOf p) 2) ^ 2)
  have hφ_eq : ∀ p, φ p = ∫ η, g p η ∂(gaussianReal 0 1) := fun p ↦ by
    rw [show φ p = rsMapP S β D h (p, q) from rfl, rsMapP_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦
      (ssMom_two_eq_singleSpinQuenched β D h p q η).symm)
  have hg'_bd : ∀ p η, |g' p η| ≤ β ^ 2 * (S : ℝ) ^ 4 := fun p η ↦ by
    have h4 := abs_ssMom_le S D h (β * Real.sqrt q * η) (bOf p) 4
    have h2 := abs_ssMom_le S D h (β * Real.sqrt q * η) (bOf p) 2
    have hsq : (ssMom S D h (β * Real.sqrt q * η) (bOf p) 2) ^ 2 ≤ (S : ℝ) ^ 4 := by
      simpa [sq_abs, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring] using
        pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hdiff : |ssMom S D h (β * Real.sqrt q * η) (bOf p) 4 -
        (ssMom S D h (β * Real.sqrt q * η) (bOf p) 2) ^ 2| ≤ 2 * (S : ℝ) ^ 4 :=
      (abs_sub _ _).trans (by
        rw [abs_sq (ssMom S D h (β * Real.sqrt q * η) (bOf p) 2)]; linarith)
    calc
      |g' p η| = (β ^ 2 / 2) * |ssMom S D h (β * Real.sqrt q * η) (bOf p) 4 -
          (ssMom S D h (β * Real.sqrt q * η) (bOf p) 2) ^ 2| := by
        simp only [g', abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      _ ≤ (β ^ 2 / 2) * (2 * (S : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = β ^ 2 * (S : ℝ) ^ 4 := by ring
  have hm_g : ∀ p, AEStronglyMeasurable (g p) (gaussianReal 0 1) := fun p ↦
    (continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
      continuous_const 2).aestronglyMeasurable
  have hm_g' : ∀ p, AEStronglyMeasurable (g' p) (gaussianReal 0 1) := fun p ↦
    (continuous_const.mul ((continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
      continuous_const 4).sub ((continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
        continuous_const 2).pow 2))).aestronglyMeasurable
  have hφ_deriv : ∀ p₀, HasDerivAt φ (∫ η, g' p₀ η ∂(gaussianReal 0 1)) p₀ := fun p₀ ↦ by
    simpa only [← hφ_eq] using hasDerivAt_integral_gaussian_of_bdd hm_g hm_g'
      (fun p _ ↦ abs_ssMom_le S D h _ _ 2) hg'_bd
      (fun η p ↦ by
        have hb : HasDerivAt bOf (β ^ 2 / 2) p := by
          simpa using ((hasDerivAt_id p).sub_const q).const_mul (β ^ 2 / 2)
        have hcomp := (hasDerivAt_ssMom_b S D h (β * Real.sqrt q * η) (bOf p) 2).comp p hb
        change HasDerivAt (fun x ↦ g x η) _ p at hcomp
        exact hcomp.congr_deriv (by simp [g', sq]; ring)) p₀
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p _ ↦ (hφ_deriv p).hasDerivWithinAt)
    (fun p _ ↦ by rw [Real.norm_eq_abs]; exact integral_bound_le_of_bdd (hm_g' p) (hg'_bd p))
    convex_univ (Set.mem_univ p₂) (Set.mem_univ p₁)
  simpa [φ, Real.norm_eq_abs] using hnorm

private lemma rsMapQ_lip_p (S : ℕ) (β D h q p₁ p₂ : ℝ) :
    |rsMapQ S β D h (p₁, q) - rsMapQ S β D h (p₂, q)| ≤
      2 * β ^ 2 * (S : ℝ) ^ 4 * |p₁ - p₂| := by
  let φ : ℝ → ℝ := fun p ↦ rsMapQ S β D h (p, q)
  let bOf : ℝ → ℝ := fun p ↦ β ^ 2 / 2 * (p - q)
  let g : ℝ → ℝ → ℝ := fun p η ↦ (ssMom S D h (β * Real.sqrt q * η) (bOf p) 1) ^ 2
  let g' : ℝ → ℝ → ℝ := fun p η ↦ β ^ 2 * ssMom S D h (β * Real.sqrt q * η) (bOf p) 1 *
    (ssMom S D h (β * Real.sqrt q * η) (bOf p) 3 -
      ssMom S D h (β * Real.sqrt q * η) (bOf p) 1 * ssMom S D h (β * Real.sqrt q * η) (bOf p) 2)
  have hφ_eq : ∀ p, φ p = ∫ η, g p η ∂(gaussianReal 0 1) := fun p ↦ by
    rw [show φ p = rsMapQ S β D h (p, q) from rfl, rsMapQ_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦
      (ssMom_one_sq_eq_singleSpinQuenched β D h p q η).symm)
  have hg'_bd : ∀ p η, |g' p η| ≤ 2 * β ^ 2 * (S : ℝ) ^ 4 := fun p η ↦ by
    have h1 := abs_ssMom_le S D h (β * Real.sqrt q * η) (bOf p) 1
    have h2 := abs_ssMom_le S D h (β * Real.sqrt q * η) (bOf p) 2
    have h3 := abs_ssMom_le S D h (β * Real.sqrt q * η) (bOf p) 3
    simp only [pow_one] at h1
    have hdiff : |ssMom S D h (β * Real.sqrt q * η) (bOf p) 3 -
        ssMom S D h (β * Real.sqrt q * η) (bOf p) 1 *
          ssMom S D h (β * Real.sqrt q * η) (bOf p) 2| ≤ 2 * (S : ℝ) ^ 3 :=
      (abs_sub _ _).trans (by
        rw [abs_mul]
        have hm := mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg S)
        linarith)
    calc
      |g' p η| = β ^ 2 * |ssMom S D h (β * Real.sqrt q * η) (bOf p) 1| *
          |ssMom S D h (β * Real.sqrt q * η) (bOf p) 3 -
            ssMom S D h (β * Real.sqrt q * η) (bOf p) 1 *
              ssMom S D h (β * Real.sqrt q * η) (bOf p) 2| := by
        simp only [g', abs_mul, abs_sq]
      _ ≤ β ^ 2 * (S : ℝ) * (2 * (S : ℝ) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg β)) hdiff (abs_nonneg _) (by positivity)
      _ = 2 * β ^ 2 * (S : ℝ) ^ 4 := by ring
  have hm_g : ∀ p, AEStronglyMeasurable (g p) (gaussianReal 0 1) := fun p ↦
    ((continuous_ssMom_comp S D h _ _ (continuous_const.mul continuous_id)
      continuous_const 1).pow 2).aestronglyMeasurable
  have hm_g' : ∀ p, AEStronglyMeasurable (g' p) (gaussianReal 0 1) := fun p ↦ by
    have c1 := continuous_ssMom_comp S D h (fun η ↦ β * Real.sqrt q * η)
      (fun _ ↦ bOf p) (continuous_const.mul continuous_id) continuous_const 1
    have c2 := continuous_ssMom_comp S D h (fun η ↦ β * Real.sqrt q * η)
      (fun _ ↦ bOf p) (continuous_const.mul continuous_id) continuous_const 2
    have c3 := continuous_ssMom_comp S D h (fun η ↦ β * Real.sqrt q * η)
      (fun _ ↦ bOf p) (continuous_const.mul continuous_id) continuous_const 3
    exact ((continuous_const.mul c1).mul (c3.sub (c1.mul c2))).aestronglyMeasurable
  have hφ_deriv : ∀ p₀, HasDerivAt φ (∫ η, g' p₀ η ∂(gaussianReal 0 1)) p₀ := fun p₀ ↦ by
    simpa only [← hφ_eq] using hasDerivAt_integral_gaussian_of_bdd hm_g hm_g'
      (fun p η ↦ by
        rw [abs_sq]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_ssMom_le S D h
          (β * Real.sqrt q * η) (bOf p) 1) 2)
      hg'_bd
      (fun η p ↦ by
        have hb : HasDerivAt bOf (β ^ 2 / 2) p := by
          simpa using ((hasDerivAt_id p).sub_const q).const_mul (β ^ 2 / 2)
        have hcomp := ((hasDerivAt_ssMom_b S D h (β * Real.sqrt q * η) (bOf p) 1).comp p hb).pow 2
        change HasDerivAt (fun x ↦ g x η) _ p at hcomp
        exact hcomp.congr_deriv (by simp [g']; ring)) p₀
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p _ ↦ (hφ_deriv p).hasDerivWithinAt)
    (fun p _ ↦ by rw [Real.norm_eq_abs]; exact integral_bound_le_of_bdd (hm_g' p) (hg'_bd p))
    convex_univ (Set.mem_univ p₂) (Set.mem_univ p₁)
  simpa [φ, Real.norm_eq_abs] using hnorm

private lemma rsMapP_lip_q (S : ℕ) (β D h p : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    |rsMapP S β D h (p, q₂) - rsMapP S β D h (p, q₁)| ≤
      6 * β ^ 2 * (S : ℝ) ^ 4 * |q₂ - q₁| := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      |rsMapP S β D h (p, b) - rsMapP S β D h (p, a)| ≤ 6 * β ^ 2 * (S : ℝ) ^ 4 * (b - a) := by
    intro a b ha hab
    let f : ℝ → ℝ → ℝ := fun x y ↦ ssMom S D h x y 2
    let fA : ℝ → ℝ → ℝ := fun x y ↦ ssMom S D h x y 3 - ssMom S D h x y 2 * ssMom S D h x y 1
    let dfA : ℝ → ℝ → ℝ := fun x y ↦ ssMom S D h x y 4 -
      2 * ssMom S D h x y 3 * ssMom S D h x y 1 - (ssMom S D h x y 2) ^ 2 +
      2 * ssMom S D h x y 2 * (ssMom S D h x y 1) ^ 2
    let fB : ℝ → ℝ → ℝ := fun x y ↦ ssMom S D h x y 4 - (ssMom S D h x y 2) ^ 2
    have hkey := integral_ss_lip_q_of_lt (β := β) (p := p)
      (C := (S : ℝ) ^ 2) (CA := 2 * (S : ℝ) ^ 3) (CA' := 6 * (S : ℝ) ^ 4) (CB := 2 * (S : ℝ) ^ 4)
      ha hab (fun q ↦ rsMapP S β D h (p, q)) f fA dfA fB
      (continuous_rsMapP_q S β D h p).continuousOn
      (fun q ↦ by
        rw [rsMapP_def, nu0Single_def]
        exact integral_congr_ae (Eventually.of_forall fun η ↦
          (ssMom_two_eq_singleSpinQuenched β D h p q η).symm))
      (fun η q hq ↦ by
        have hq_pos : 0 < q := lt_of_le_of_lt ha hq.1
        have ha' : HasDerivAt (fun x ↦ β * Real.sqrt x * η) (β / (2 * Real.sqrt q) * η) q :=
          (((hasDerivAt_sqrt_of_pos hq_pos).const_mul β).mul_const η).congr_deriv (by ring)
        have hb' : HasDerivAt (fun x ↦ β ^ 2 / 2 * (p - x)) (-(β ^ 2 / 2)) q :=
          ((((hasDerivAt_const q p).sub (hasDerivAt_id q)).const_mul (β ^ 2 / 2)).congr_deriv
            (by ring))
        exact (hasDerivAt_ssMom_of_ab S D h ha' hb' 2).congr_deriv
          (by simp only [fA, fB]; ring))
      (fun x y ↦ ((hasDerivAt_ssMom_a S D h y x 3).sub
        ((hasDerivAt_ssMom_a S D h y x 2).mul (hasDerivAt_ssMom_a S D h y x 1))).congr_deriv
        (by simp [dfA]; ring))
      (fun y ↦ continuous_ssMom_comp S D h _ _ continuous_id continuous_const 2)
      (fun y ↦ (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 3).sub
        ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 2).mul
          (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1)))
      (fun y ↦ by
        have c1 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 1
        have c2 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 2
        have c3 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 3
        have c4 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 4
        exact (((c4.sub ((continuous_const.mul c3).mul c1)).sub (c2.pow 2)).add
          ((continuous_const.mul c2).mul (c1.pow 2))))
      (fun y ↦ (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 4).sub
        ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 2).pow 2))
      (fun x y ↦ abs_ssMom_le S D h x y 2)
      (fun x y ↦ by
        have h1 := abs_ssMom_le S D h x y 1; simp only [pow_one] at h1
        have h2 := abs_ssMom_le S D h x y 2
        have h3 := abs_ssMom_le S D h x y 3
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        linarith [mul_le_mul h2 h1 (abs_nonneg _) (by positivity)])
      (fun x y ↦ by
        have h1 := abs_ssMom_le S D h x y 1; simp only [pow_one] at h1
        have h2 := abs_ssMom_le S D h x y 2
        have h3 := abs_ssMom_le S D h x y 3
        have h4 := abs_ssMom_le S D h x y 4
        have hsq2 : (ssMom S D h x y 2) ^ 2 ≤ (S : ℝ) ^ 4 := by
          simpa [sq_abs, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring] using
            pow_le_pow_left₀ (abs_nonneg _) h2 2
        have hsq1 : (ssMom S D h x y 1) ^ 2 ≤ (S : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc
          |dfA x y| ≤ |ssMom S D h x y 4 - 2 * ssMom S D h x y 3 * ssMom S D h x y 1 -
              (ssMom S D h x y 2) ^ 2| + |2 * ssMom S D h x y 2 * (ssMom S D h x y 1) ^ 2| :=
            abs_add_le _ _
          _ ≤ (|ssMom S D h x y 4| + 2 * |ssMom S D h x y 3| * |ssMom S D h x y 1| +
                |(ssMom S D h x y 2) ^ 2|) +
              2 * |ssMom S D h x y 2| * |(ssMom S D h x y 1) ^ 2| := by
            refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)) ?_
            · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
            · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
          _ ≤ ((S : ℝ) ^ 4 + 2 * (S : ℝ) ^ 3 * (S : ℝ) + (S : ℝ) ^ 4) +
              2 * (S : ℝ) ^ 2 * (S : ℝ) ^ 2 := by
            rw [abs_sq (ssMom S D h x y 2), abs_sq (ssMom S D h x y 1)]
            have hm1 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
            have hm2 := mul_le_mul h2 hsq1 (sq_nonneg _) (by positivity)
            linarith
          _ = 6 * (S : ℝ) ^ 4 := by ring)
      (fun x y ↦ by
        have h2 := abs_ssMom_le S D h x y 2
        have h4 := abs_ssMom_le S D h x y 4
        have hsq2 : (ssMom S D h x y 2) ^ 2 ≤ (S : ℝ) ^ 4 := by
          simpa [sq_abs, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring] using
            pow_le_pow_left₀ (abs_nonneg _) h2 2
        exact (abs_sub _ _).trans (by rw [abs_sq (ssMom S D h x y 2)]; linarith))
    have hcoeff : β ^ 2 / 2 * (6 * (S : ℝ) ^ 4 + 2 * (S : ℝ) ^ 4) * (b - a) ≤
        6 * β ^ 2 * (S : ℝ) ^ 4 * (b - a) := by
      have hpos : 0 ≤ β ^ 2 * (S : ℝ) ^ 4 * (b - a) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hab.le)
      linarith
    exact hkey.trans hcoeff
  rcases lt_trichotomy q₁ q₂ with h12 | rfl | h21
  · rw [abs_of_pos (sub_pos.mpr h12)]; exact hlt hq₁ h12
  · simp
  · rw [abs_sub_comm (rsMapP S β D h (p, q₂)), abs_sub_comm q₂ q₁, abs_of_pos (sub_pos.mpr h21)]
    exact hlt hq₂ h21

private lemma rsMapQ_lip_q (S : ℕ) (β D h p : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    |rsMapQ S β D h (p, q₂) - rsMapQ S β D h (p, q₁)| ≤
      12 * β ^ 2 * (S : ℝ) ^ 4 * |q₂ - q₁| := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      |rsMapQ S β D h (p, b) - rsMapQ S β D h (p, a)| ≤ 12 * β ^ 2 * (S : ℝ) ^ 4 * (b - a) := by
    intro a b ha hab
    let f : ℝ → ℝ → ℝ := fun x y ↦ (ssMom S D h x y 1) ^ 2
    let fA : ℝ → ℝ → ℝ := fun x y ↦
      2 * ssMom S D h x y 1 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2)
    let dfA : ℝ → ℝ → ℝ := fun x y ↦
      2 * ssMom S D h x y 1 * (ssMom S D h x y 3 - ssMom S D h x y 2 * ssMom S D h x y 1) +
        2 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2) ^ 2 -
        4 * (ssMom S D h x y 1) ^ 2 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2)
    let fB : ℝ → ℝ → ℝ := fun x y ↦
      2 * ssMom S D h x y 1 * (ssMom S D h x y 3 - ssMom S D h x y 1 * ssMom S D h x y 2)
    have hkey := integral_ss_lip_q_of_lt (β := β) (p := p)
      (C := (S : ℝ) ^ 2) (CA := 4 * (S : ℝ) ^ 3) (CA' := 20 * (S : ℝ) ^ 4) (CB := 4 * (S : ℝ) ^ 4)
      ha hab (fun q ↦ rsMapQ S β D h (p, q)) f fA dfA fB
      (continuous_rsMapQ_q S β D h p).continuousOn
      (fun q ↦ by
        rw [rsMapQ_def, nu0Single_def]
        exact integral_congr_ae (Eventually.of_forall fun η ↦
          (ssMom_one_sq_eq_singleSpinQuenched β D h p q η).symm))
      (fun η q hq ↦ by
        have hq_pos : 0 < q := lt_of_le_of_lt ha hq.1
        have ha' : HasDerivAt (fun x ↦ β * Real.sqrt x * η) (β / (2 * Real.sqrt q) * η) q :=
          (((hasDerivAt_sqrt_of_pos hq_pos).const_mul β).mul_const η).congr_deriv (by ring)
        have hb' : HasDerivAt (fun x ↦ β ^ 2 / 2 * (p - x)) (-(β ^ 2 / 2)) q :=
          ((((hasDerivAt_const q p).sub (hasDerivAt_id q)).const_mul (β ^ 2 / 2)).congr_deriv
            (by ring))
        exact ((hasDerivAt_ssMom_of_ab S D h ha' hb' 1).pow 2).congr_deriv
          (by simp only [fA, fB]; ring))
      (fun x y ↦ (((hasDerivAt_ssMom_a S D h y x 1).const_mul 2).mul
        ((hasDerivAt_ssMom_a S D h y x 2).sub ((hasDerivAt_ssMom_a S D h y x 1).pow 2))).congr_deriv
        (by simp [dfA]; ring))
      (fun y ↦ (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1).pow 2)
      (fun y ↦ (continuous_const.mul
        (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1)).mul
        ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 2).sub
          ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1).pow 2)))
      (fun y ↦ by
        have c1 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 1
        have c2 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 2
        have c3 := continuous_ssMom_comp S D h id (fun _ ↦ y) continuous_id continuous_const 3
        exact (((continuous_const.mul c1).mul (c3.sub (c2.mul c1))).add
          (continuous_const.mul ((c2.sub (c1.pow 2)).pow 2))).sub
          ((continuous_const.mul (c1.pow 2)).mul (c2.sub (c1.pow 2))))
      (fun y ↦ (continuous_const.mul
        (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1)).mul
        ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 3).sub
          ((continuous_ssMom_comp S D h _ _ continuous_id continuous_const 1).mul
            (continuous_ssMom_comp S D h _ _ continuous_id continuous_const 2))))
      (fun x y ↦ by
        rw [abs_sq]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_ssMom_le S D h x y 1) 2)
      (fun x y ↦ by
        have h1 := abs_ssMom_le S D h x y 1; simp only [pow_one] at h1
        have h2 := abs_ssMom_le S D h x y 2
        have hsq1 : (ssMom S D h x y 1) ^ 2 ≤ (S : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hd : |ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2| ≤ 2 * (S : ℝ) ^ 2 :=
          (abs_sub _ _).trans (by rw [abs_sq (ssMom S D h x y 1)]; linarith)
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have := mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) hd (abs_nonneg _)
          (by positivity)
        linarith)
      (fun x y ↦ by
        have h1 := abs_ssMom_le S D h x y 1; simp only [pow_one] at h1
        have h2 := abs_ssMom_le S D h x y 2
        have h3 := abs_ssMom_le S D h x y 3
        have hsq1 : (ssMom S D h x y 1) ^ 2 ≤ (S : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hd1 : |ssMom S D h x y 3 - ssMom S D h x y 2 * ssMom S D h x y 1| ≤ 2 * (S : ℝ) ^ 3 :=
          (abs_sub _ _).trans (by
            rw [abs_mul]; linarith [mul_le_mul h2 h1 (abs_nonneg _) (by positivity)])
        have hd2 : |ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2| ≤ 2 * (S : ℝ) ^ 2 :=
          (abs_sub _ _).trans (by rw [abs_sq (ssMom S D h x y 1)]; linarith)
        have hd2sq : (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2) ^ 2 ≤ 4 * (S : ℝ) ^ 4 := by
          simpa [sq_abs, show (2 * (S : ℝ) ^ 2) ^ 2 = 4 * (S : ℝ) ^ 4 by ring] using
            pow_le_pow_left₀ (abs_nonneg _) hd2 2
        calc
          |dfA x y| ≤ |2 * ssMom S D h x y 1 * (ssMom S D h x y 3 - ssMom S D h x y 2 *
                ssMom S D h x y 1) +
                2 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2) ^ 2| +
              |4 * (ssMom S D h x y 1) ^ 2 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2)| :=
            abs_sub _ _
          _ ≤ (|2 * ssMom S D h x y 1 * (ssMom S D h x y 3 - ssMom S D h x y 2 *
                  ssMom S D h x y 1)| + |2 * (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2) ^ 2|) +
              4 * |(ssMom S D h x y 1) ^ 2| * |ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2| := by
            refine add_le_add (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          _ ≤ (2 * (S : ℝ) * (2 * (S : ℝ) ^ 3) + 2 * (4 * (S : ℝ) ^ 4)) +
              4 * (S : ℝ) ^ 2 * (2 * (S : ℝ) ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_sq (ssMom S D h x y 2 - (ssMom S D h x y 1) ^ 2), abs_sq (ssMom S D h x y 1)]
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) hd1 (abs_nonneg _)
              (by positivity)
            have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by norm_num : (0 : ℝ) ≤ 4)) hd2
              (abs_nonneg _) (by positivity)
            linarith
          _ = 20 * (S : ℝ) ^ 4 := by ring)
      (fun x y ↦ by
        have h1 := abs_ssMom_le S D h x y 1; simp only [pow_one] at h1
        have h2 := abs_ssMom_le S D h x y 2
        have h3 := abs_ssMom_le S D h x y 3
        have hd : |ssMom S D h x y 3 - ssMom S D h x y 1 * ssMom S D h x y 2| ≤ 2 * (S : ℝ) ^ 3 :=
          (abs_sub _ _).trans (by
            rw [abs_mul]; linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)])
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        linarith [mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) hd (abs_nonneg _)
          (by positivity)])
    refine hkey.trans_eq ?_
    ring
  rcases lt_trichotomy q₁ q₂ with h12 | rfl | h21
  · rw [abs_of_pos (sub_pos.mpr h12)]; exact hlt hq₁ h12
  · simp
  · rw [abs_sub_comm (rsMapQ S β D h (p, q₂)), abs_sub_comm q₂ q₁, abs_of_pos (sub_pos.mpr h21)]
    exact hlt hq₂ h21

private lemma beta_sq_mul_S_pow_four_lt (S : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    β ^ 2 * (S : ℝ) ^ 4 < 1 / 256 := by
  have hS_lt : (S : ℝ) < (S : ℝ) + 1 := lt_add_one _
  have hβ_lt : β < 1 / (16 * ((S : ℝ) + 1) ^ 2) := by
    rw [← betaTilde_def]; exact hβ
  have hsq : β ^ 2 < (1 / (16 * ((S : ℝ) + 1) ^ 2)) ^ 2 :=
    pow_lt_pow_left₀ hβ_lt hβ0 (by decide)
  have h4 : (S : ℝ) ^ 4 < ((S : ℝ) + 1) ^ 4 :=
    pow_lt_pow_left₀ hS_lt (Nat.cast_nonneg S) (by decide)
  calc
    β ^ 2 * (S : ℝ) ^ 4 ≤ β ^ 2 * ((S : ℝ) + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left h4.le (sq_nonneg β)
    _ < (1 / (16 * ((S : ℝ) + 1) ^ 2)) ^ 2 * ((S : ℝ) + 1) ^ 4 :=
      mul_lt_mul_of_pos_right hsq (by positivity)
    _ = 1 / 256 := by
      have hne : ((S : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring

private lemma rsMap_contracting_of_nonneg (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    ContractingWith (1 / 2 : ℝ≥0)
      (fun x : {pq : ℝ × ℝ // 0 ≤ pq.1 ∧ 0 ≤ pq.2} ↦
        (⟨rsMap S β D h x.1,
          ⟨rsMapP_nonneg S β D h x.1, rsMapQ_nonneg S β D h x.1⟩⟩ :
          {pq : ℝ × ℝ // 0 ≤ pq.1 ∧ 0 ≤ pq.2})) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hbd := beta_sq_mul_S_pow_four_lt S hβ0 hβ
  have hd1 : |x.1.1 - y.1.1| ≤ dist x y := by
    change |x.1.1 - y.1.1| ≤ dist x.1 y.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |x.1.2 - y.1.2| ≤ dist x y := by
    change |x.1.2 - y.1.2| ≤ dist x.1 y.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hP : |rsMapP S β D h x.1 - rsMapP S β D h y.1| ≤ (1 / 2 : ℝ) * dist x y := by
    have h1 := rsMapP_lip_p S β D h x.1.2 x.1.1 y.1.1
    have h2 : |rsMapP S β D h (y.1.1, x.1.2) - rsMapP S β D h (y.1.1, y.1.2)| ≤
        6 * β ^ 2 * (S : ℝ) ^ 4 * |x.1.2 - y.1.2| :=
      rsMapP_lip_q S β D h y.1.1 y.2.2 x.2.2
    have hsum : |rsMapP S β D h x.1 - rsMapP S β D h y.1| ≤
        7 * (β ^ 2 * (S : ℝ) ^ 4) * dist x y := by
      calc
        |rsMapP S β D h x.1 - rsMapP S β D h y.1|
          = |(rsMapP S β D h (x.1.1, x.1.2) - rsMapP S β D h (y.1.1, x.1.2)) +
              (rsMapP S β D h (y.1.1, x.1.2) - rsMapP S β D h (y.1.1, y.1.2))| := by
            congr 1; ring
        _ ≤ |rsMapP S β D h (x.1.1, x.1.2) - rsMapP S β D h (y.1.1, x.1.2)| +
              |rsMapP S β D h (y.1.1, x.1.2) - rsMapP S β D h (y.1.1, y.1.2)| := abs_add_le _ _
        _ ≤ β ^ 2 * (S : ℝ) ^ 4 * dist x y + 6 * β ^ 2 * (S : ℝ) ^ 4 * dist x y :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left hd1 (by positivity)))
              (h2.trans (mul_le_mul_of_nonneg_left hd2 (by positivity)))
        _ = 7 * (β ^ 2 * (S : ℝ) ^ 4) * dist x y := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hQ : |rsMapQ S β D h x.1 - rsMapQ S β D h y.1| ≤ (1 / 2 : ℝ) * dist x y := by
    have h1 := rsMapQ_lip_p S β D h x.1.2 x.1.1 y.1.1
    have h2 : |rsMapQ S β D h (y.1.1, x.1.2) - rsMapQ S β D h (y.1.1, y.1.2)| ≤
        12 * β ^ 2 * (S : ℝ) ^ 4 * |x.1.2 - y.1.2| :=
      rsMapQ_lip_q S β D h y.1.1 y.2.2 x.2.2
    have hsum : |rsMapQ S β D h x.1 - rsMapQ S β D h y.1| ≤
        14 * (β ^ 2 * (S : ℝ) ^ 4) * dist x y := by
      calc
        |rsMapQ S β D h x.1 - rsMapQ S β D h y.1|
          = |(rsMapQ S β D h (x.1.1, x.1.2) - rsMapQ S β D h (y.1.1, x.1.2)) +
              (rsMapQ S β D h (y.1.1, x.1.2) - rsMapQ S β D h (y.1.1, y.1.2))| := by
            congr 1; ring
        _ ≤ |rsMapQ S β D h (x.1.1, x.1.2) - rsMapQ S β D h (y.1.1, x.1.2)| +
              |rsMapQ S β D h (y.1.1, x.1.2) - rsMapQ S β D h (y.1.1, y.1.2)| := abs_add_le _ _
        _ ≤ 2 * β ^ 2 * (S : ℝ) ^ 4 * dist x y + 12 * β ^ 2 * (S : ℝ) ^ 4 * dist x y :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left hd1 (by positivity)))
              (h2.trans (mul_le_mul_of_nonneg_left hd2 (by positivity)))
        _ = 14 * (β ^ 2 * (S : ℝ) ^ 4) * dist x y := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  change dist (rsMap S β D h x.1) (rsMap S β D h y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le hP hQ

/-- Existence and uniqueness of the replica-symmetric fixed point `(p, q) : ℝ × ℝ` of `rsMap`
for `0 ≤ β < betaTilde S` and arbitrary `D, h : ℝ`. -/
theorem existsUnique_rsFixedPoint (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    ∃! pq : ℝ × ℝ, rsMap S β D h pq = pq := by
  let s : Set (ℝ × ℝ) := {pq : ℝ × ℝ | 0 ≤ pq.1 ∧ 0 ≤ pq.2}
  have hclosed : IsClosed s :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  have : CompleteSpace s := hclosed.completeSpace_coe
  have : Nonempty s := ⟨⟨(0, 0), le_rfl, le_rfl⟩⟩
  let T : s → s := fun x ↦
    ⟨rsMap S β D h x.1, ⟨rsMapP_nonneg S β D h x.1, rsMapQ_nonneg S β D h x.1⟩⟩
  have hT := rsMap_contracting_of_nonneg S D h hβ0 hβ
  refine ⟨(ContractingWith.fixedPoint T hT).1, ?_, ?_⟩
  · exact Subtype.ext_iff.mp (ContractingWith.fixedPoint_isFixedPt hT)
  · intro pq hpq
    have hpq_mem : pq ∈ s := by
      rw [← hpq]; exact ⟨rsMapP_nonneg S β D h pq, rsMapQ_nonneg S β D h pq⟩
    have hfp := ContractingWith.fixedPoint_unique hT (x := (⟨pq, hpq_mem⟩ : s))
      (Subtype.ext hpq)
    exact congrArg Subtype.val hfp

/-- Canonical replica-symmetric fixed-point pair `(fixedPointP, fixedPointQ)` for
`0 ≤ β < betaTilde S`, defaulting to `(0, 0)` outside the high-temperature regime. -/
noncomputable def fixedPointPQ (S : ℕ) (β D h : ℝ) : ℝ × ℝ :=
  if hcond : 0 ≤ β ∧ β < betaTilde S then
    (existsUnique_rsFixedPoint S D h hcond.1 hcond.2).choose
  else (0, 0)

theorem fixedPointPQ_def (S : ℕ) (β D h : ℝ) :
    fixedPointPQ S β D h =
      if hcond : 0 ≤ β ∧ β < betaTilde S then
        (existsUnique_rsFixedPoint S D h hcond.1 hcond.2).choose
      else (0, 0) := rfl

/-- Replica-symmetric self-overlap fixed point $p = p(\beta, D, h)$. -/
noncomputable def fixedPointP (S : ℕ) (β D h : ℝ) : ℝ :=
  (fixedPointPQ S β D h).1

theorem fixedPointP_def (S : ℕ) (β D h : ℝ) :
    fixedPointP S β D h = (fixedPointPQ S β D h).1 := rfl

/-- Replica-symmetric overlap fixed point $q = q(\beta, D, h)$. -/
noncomputable def fixedPointQ (S : ℕ) (β D h : ℝ) : ℝ :=
  (fixedPointPQ S β D h).2

theorem fixedPointQ_def (S : ℕ) (β D h : ℝ) :
    fixedPointQ S β D h = (fixedPointPQ S β D h).2 := rfl

theorem rsMap_fixedPoint (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    rsMap S β D h (fixedPointP S β D h, fixedPointQ S β D h) =
      (fixedPointP S β D h, fixedPointQ S β D h) := by
  have hcond : 0 ≤ β ∧ β < betaTilde S := ⟨hβ0, hβ⟩
  have hspec := (existsUnique_rsFixedPoint S D h hβ0 hβ).choose_spec.1
  simpa [fixedPointP_def, fixedPointQ_def, fixedPointPQ_def, hcond] using hspec

theorem fixedPointP_eq (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    nu0Single (S := S) (n := 1) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s ↦ (Spin.toReal (s 0)) ^ 2) =
      fixedPointP S β D h :=
  congrArg Prod.fst (rsMap_fixedPoint S D h hβ0 hβ)

theorem fixedPointQ_eq (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    nu0Single (S := S) (n := 2) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) =
      fixedPointQ S β D h :=
  congrArg Prod.snd (rsMap_fixedPoint S D h hβ0 hβ)

theorem eq_fixedPoint_of_rsMap_eq (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) {pq : ℝ × ℝ} (hpq : rsMap S β D h pq = pq) :
    pq = (fixedPointP S β D h, fixedPointQ S β D h) := by
  have hcond : 0 ≤ β ∧ β < betaTilde S := ⟨hβ0, hβ⟩
  have huniq := (existsUnique_rsFixedPoint S D h hβ0 hβ).choose_spec.2 pq hpq
  simpa [fixedPointP_def, fixedPointQ_def, fixedPointPQ_def, hcond] using huniq

theorem fixedPointP_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ fixedPointP S β D h := by
  by_cases hcond : 0 ≤ β ∧ β < betaTilde S
  · rw [← fixedPointP_eq S D h hcond.1 hcond.2]; exact rsMapP_nonneg S β D h _
  · simp [fixedPointP_def, fixedPointPQ_def, hcond]

theorem fixedPointP_le (S : ℕ) (β D h : ℝ) : fixedPointP S β D h ≤ (S : ℝ) ^ 2 := by
  by_cases hcond : 0 ≤ β ∧ β < betaTilde S
  · rw [← fixedPointP_eq S D h hcond.1 hcond.2]; exact rsMapP_le S β D h _
  · simp [fixedPointP_def, fixedPointPQ_def, hcond]

theorem fixedPointQ_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ fixedPointQ S β D h := by
  by_cases hcond : 0 ≤ β ∧ β < betaTilde S
  · rw [← fixedPointQ_eq S D h hcond.1 hcond.2]; exact rsMapQ_nonneg S β D h _
  · simp [fixedPointQ_def, fixedPointPQ_def, hcond]

theorem fixedPointQ_le (S : ℕ) (β D h : ℝ) : fixedPointQ S β D h ≤ (S : ℝ) ^ 2 := by
  by_cases hcond : 0 ≤ β ∧ β < betaTilde S
  · rw [← fixedPointQ_eq S D h hcond.1 hcond.2]; exact rsMapQ_le S β D h _
  · simp [fixedPointQ_def, fixedPointPQ_def, hcond]

/-- Repaired target overlap matrix (`\label{def:q}`): $Q_{k, l} = p$ if $k = l$, and $Q_{k, l} = q$
if $k \ne l$. -/
noncomputable def targetOverlap (S : ℕ) (β D h : ℝ) {n : ℕ} (k l : Fin n) : ℝ :=
  targetOverlapGen (fixedPointP S β D h) (fixedPointQ S β D h) k l

theorem targetOverlap_def (S : ℕ) (β D h : ℝ) {n : ℕ} (k l : Fin n) :
    targetOverlap S β D h k l =
      targetOverlapGen (fixedPointP S β D h) (fixedPointQ S β D h) k l := rfl

@[simp, grind =]
theorem targetOverlap_self (S : ℕ) (β D h : ℝ) {n : ℕ} (k : Fin n) :
    targetOverlap S β D h k k = fixedPointP S β D h := by
  simp [targetOverlap_def]

@[simp, grind =]
theorem targetOverlap_of_ne (S : ℕ) (β D h : ℝ) {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    targetOverlap S β D h k l = fixedPointQ S β D h := by
  simp [targetOverlap_def, hkl]

theorem abs_targetOverlap_le (S : ℕ) (β D h : ℝ) {n : ℕ} (k l : Fin n) :
    |targetOverlap S β D h k l| ≤ (S : ℝ) ^ 2 := by
  by_cases hkl : k = l
  · subst hkl; rw [targetOverlap_self, abs_of_nonneg (fixedPointP_nonneg S β D h)]
    exact fixedPointP_le S β D h
  · rw [targetOverlap_of_ne S β D h hkl, abs_of_nonneg (fixedPointQ_nonneg S β D h)]
    exact fixedPointQ_le S β D h

/-- Single-spin cavity expectation evaluated at the replica-symmetric fixed point `(p, q)`. -/
noncomputable def nu0Fixed {S n : ℕ} (β D h : ℝ) (F : (Fin n → Spin S) → ℝ) : ℝ :=
  nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h) F

theorem nu0Fixed_def {S n : ℕ} (β D h : ℝ) (F : (Fin n → Spin S) → ℝ) :
    nu0Fixed β D h F = nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h) F := rfl

theorem nu0Single_spinProd_eq_targetOverlap (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) {n : ℕ} (k l : Fin n) :
    nu0Fixed (S := S) β D h (fun s ↦ Spin.toReal (s k) * Spin.toReal (s l)) =
      targetOverlap S β D h k l := by
  by_cases hkl : k = l
  · subst hkl
    let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hrew := nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e
      (fun s : Fin 1 → Spin S ↦ (Spin.toReal (s 0)) ^ 2)
    have hfun : (fun s : Fin n → Spin S ↦ (Spin.toReal ((s ∘ e) 0)) ^ 2) =
        fun s ↦ Spin.toReal (s k) * Spin.toReal (s k) := funext fun s ↦ sq _
    rw [nu0Fixed_def, ← hfun, hrew, fixedPointP_eq S D h hβ0 hβ, targetOverlap_self]
  · let e : Fin 2 ↪ Fin n :=
      ⟨![k, l], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    have hrew := nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e
      (fun s : Fin 2 → Spin S ↦ Spin.toReal (s 0) * Spin.toReal (s 1))
    have hfun : (fun s : Fin n → Spin S ↦ Spin.toReal ((s ∘ e) 0) * Spin.toReal ((s ∘ e) 1)) =
        fun s ↦ Spin.toReal (s k) * Spin.toReal (s l) := rfl
    rw [nu0Fixed_def, ← hfun, hrew, fixedPointQ_eq S D h hβ0 hβ, targetOverlap_of_ne S β D h hkl]

theorem nuT_zero_lastSpinProd_eq_targetOverlap {N S n : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (k l : Fin n) :
    nuT (N := N) (S := S) hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) 0
        (lastSpinProd hN k l) =
      targetOverlap S β D h k l := by
  have hfun : (lastSpinProd (N := N) (S := S) hN k l) =
      fun σ : Fin n → Config N S ↦
        (fun s : Fin n → Spin S ↦ Spin.toReal (s k) * Spin.toReal (s l))
          (fun r ↦ σ r (lastSiteIdx hN)) := by
    ext σ; simp [lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
  rw [hfun]
  exact (nuT_zero_lastSpin_eq hN β D h (fixedPointP S β D h) (fixedPointQ S β D h)
    (fun s ↦ Spin.toReal (s k) * Spin.toReal (s l))).trans
    (nu0Single_spinProd_eq_targetOverlap S D h hβ0 hβ k l)

end Papers.arxiv_2312_15774
