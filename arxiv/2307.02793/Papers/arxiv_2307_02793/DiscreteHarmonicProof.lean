module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.DiscreteHarmonicProductMGF

import PaperLib.Probability.Moments.GeneratingFunctionUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of Theorem 2.1 for the Discrete Harmonic Model (`s = 1/2`)

This module formalizes Section 3 of Gioia Carinci, Chiara Franceschini, Davide
Gabrielli, Cristian Giardinà, and Dimitrios Tsagkarogiannis, *Solvable stationary non equilibrium
states* (`arXiv:2307.02793v2`), proving Theorem 2.1 (`\label{ilth}`, `\eqref{formulasuper}`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the
reversible equilibrium specialization $\beta_A = \beta_B = \beta$ and a concrete $N = 2$ joint
satisfiability witness.

## Main declarations

- `Papers.arxiv_2307_02793.discreteInvariantWeight_isDiscreteStationary` and
  `Papers.arxiv_2307_02793.discreteInvariantWeight_isDiscreteStationary_one`: Theorem 2.1
  (`\label{ilth}`, `\eqref{formulasuper}`) for all $N \ge 1$ and its $N = 1$ specialization.
- `Papers.arxiv_2307_02793.discreteInvariantMeasure_tsum_generator_eq_zero`: adjoint
  generator-expectation invariance $\sum_\eta \mu_N^{\rho_A,\rho_B}(\eta) L_N f(\eta) = 0$ for
  finitely supported observables $f$.
- `Papers.arxiv_2307_02793.prodGeometricWeight_isDiscreteStationary`: reversible equilibrium
  product geometric measure for $\beta_A = \beta_B = \beta \in (0, 1)$.
- `Papers.arxiv_2307_02793.discreteHarmonic_joint_satisfiability_witness`: concrete
  non-degenerate joint satisfiability witness at $N = 2$, $\beta_A = 1/3$, $\beta_B = 1/2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set

/-! ## Section 1: Ordered-Simplex Mixture Integrals and Dominated Summation -/

private lemma hasSum_integral_orderSimplex_of_dom {n : ℕ} {ρA ρB : ℝ}
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℕ) → ℝ}
    {B : (Fin (n + 1) → ℕ) → ℝ} {S : (Fin (n + 1) → ℝ) → ℝ}
    (hcont : ∀ η, ContinuousOn (fun m ↦ F m η) (orderSimplex (n + 1) ρA ρB))
    (hdom : ∀ m ∈ orderSimplex (n + 1) ρA ρB, ∀ η, 0 ≤ F m η ∧ F m η ≤ B η)
    (hB : Summable B)
    (hsum : ∀ m ∈ orderSimplex (n + 1) ρA ρB, HasSum (F m) (S m)) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (volume.real (orderSimplex (n + 1) ρA ρB))⁻¹ *
          ∫ m in orderSimplex (n + 1) ρA ρB, F m η)
      ((volume.real (orderSimplex (n + 1) ρA ρB))⁻¹ *
        ∫ m in orderSimplex (n + 1) ρA ρB, S m) := by
  let Δ := orderSimplex (n + 1) ρA ρB
  have hf_int : ∀ η, Integrable (fun m ↦ F m η) (volume.restrict Δ) :=
    fun η ↦ (hcont η).integrableOn_compact (isCompact_orderSimplex (n + 1) ρA ρB)
  have hf_norm : ∀ η, (∫ m in Δ, ‖F m η‖) ≤ volume.real Δ * B η := fun η ↦
    (setIntegral_mono_on (hf_int η).norm
      (integrableOn_const (hs := (isCompact_orderSimplex (n + 1) ρA ρB).measure_lt_top.ne))
      (measurableSet_orderSimplex (n + 1) ρA ρB) fun m hm ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hdom m hm η).1]; exact (hdom m hm η).2).trans_eq
      (by simp [smul_eq_mul])
  have hf_sum : Summable fun η ↦ ∫ m in Δ, ‖F m η‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hf_norm
      (hB.mul_left _)
  have htsum_eq : (∑' η : Fin (n + 1) → ℕ, ∫ m in Δ, F m η) = ∫ m in Δ, S m := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm (F := fun η m ↦ F m η)
      hf_int hf_sum]
    exact setIntegral_congr_fun (measurableSet_orderSimplex (n + 1) ρA ρB) fun m hm ↦
      (hsum m hm).tsum_eq
  have hsummable_lhs : Summable fun η : Fin (n + 1) → ℕ ↦ (volume.real Δ)⁻¹ * ∫ m in Δ, F m η :=
    Summable.of_nonneg_of_le
      (fun η ↦ mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg (measurableSet_orderSimplex (n + 1) ρA ρB) fun m hm ↦
          (hdom m hm η).1))
      (fun η ↦ mul_le_mul_of_nonneg_left
        (integral_mono (hf_int η) (hf_int η).norm fun _ ↦ le_abs_self _)
        (inv_nonneg.mpr ENNReal.toReal_nonneg))
      (hf_sum.mul_left _)
  rw [← htsum_eq, ← tsum_mul_left]
  exact hsummable_lhs.hasSum

private lemma prodGeometricWeight_le_mul_const {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 ≤ ρA) (hρB0 : 0 < ρB) {m : Fin (n + 1) → ℝ}
    (hm : m ∈ orderSimplex (n + 1) ρA ρB) (ζ : Fin (n + 1) → ℕ) :
    prodGeometricWeight m ζ ≤ (1 + ρB) ^ (n + 1) * prodGeometricWeight (fun _ ↦ ρB) ζ := by
  have h1 := prodGeometricWeight_le_prod_pow (fun z ↦ hρA0.trans (hm.2 z).1)
    (fun z ↦ (hm.2 z).2) ζ
  have h2 : (1 + ρB) ^ (n + 1) * prodGeometricWeight (fun _ ↦ ρB) ζ =
      ∏ z : Fin (n + 1), (ρB / (1 + ρB)) ^ ζ z := by
    rw [show (1 + ρB) ^ (n + 1) = ∏ _ : Fin (n + 1), (1 + ρB) by simp,
      prodGeometricWeight_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    rw [geometricMeanWeight_apply]
    have h1B : 1 + ρB ≠ 0 := by linarith
    field_simp [h1B]
  exact h1.trans_eq h2.symm

private lemma discreteInvariantWeight_tsum_shift_div {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 ≤ ρA) (hρB0 : 0 < ρB) (z : Fin (n + 1)) (η : Fin (n + 1) → ℕ) :
    (∑' k : ℕ,
        discreteInvariantWeight (n + 1) ρA ρB (η + (k + 1) • siteDelta z) *
          (1 / ((k + 1 : ℕ) : ℝ))) =
      (volume.real (orderSimplex (n + 1) ρA ρB))⁻¹ *
        ∫ m in orderSimplex (n + 1) ρA ρB,
          ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta z) *
            (1 / ((k + 1 : ℕ) : ℝ)) := by
  let Δ := orderSimplex (n + 1) ρA ρB
  have hmul : ∀ k : ℕ,
      discreteInvariantWeight (n + 1) ρA ρB (η + (k + 1) • siteDelta z) *
          (1 / ((k + 1 : ℕ) : ℝ)) =
        (volume.real Δ)⁻¹ * ∫ m in Δ,
          prodGeometricWeight m (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)) :=
    fun k ↦ by rw [discreteInvariantWeight_def, mul_assoc, ← integral_mul_const]
  simp_rw [hmul, tsum_mul_left]
  congr 1
  let g : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k m ↦
    prodGeometricWeight m (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ))
  have hg_int : ∀ k : ℕ, Integrable (g k) (volume.restrict Δ) :=
    fun k ↦ (integrableOn_prodGeometricWeight (n + 1) hρA0 _).mul_const _
  have hg_bound : ∀ k : ℕ, (∫ m in Δ, ‖g k m‖) ≤ volume.real Δ * ((1 + ρB) ^ (n + 1) *
      (prodGeometricWeight (fun _ ↦ ρB) (η + (k + 1) • siteDelta z) *
        (1 / ((k + 1 : ℕ) : ℝ)))) := by
    intro k
    have hle : ∀ m ∈ Δ, ‖g k m‖ ≤ (1 + ρB) ^ (n + 1) *
        (prodGeometricWeight (fun _ ↦ ρB) (η + (k + 1) • siteDelta z) *
          (1 / ((k + 1 : ℕ) : ℝ))) := fun m hm ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (prodGeometricWeight_nonneg
        (fun y ↦ hρA0.trans (hm.2 y).1) _) (by positivity))]
      have h1 := mul_le_mul_of_nonneg_right
        (prodGeometricWeight_le_mul_const hρA0 hρB0 hm (η + (k + 1) • siteDelta z))
        (by positivity : 0 ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      linarith
    exact (setIntegral_mono_on (hg_int k).norm
      (integrableOn_const (hs := (isCompact_orderSimplex (n + 1) ρA ρB).measure_lt_top.ne))
      (measurableSet_orderSimplex (n + 1) ρA ρB) hle).trans_eq (by simp [smul_eq_mul])
  have hg_sum : Summable fun k : ℕ ↦ ∫ m in Δ, ‖g k m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_bound
      ((hasSum_prodGeometricWeight_shift_div (fun _ ↦ hρB0.le) z η).summable.mul_left
        (volume.real Δ * (1 + ρB) ^ (n + 1)) |>.congr fun k ↦ mul_assoc _ _ _)
  dsimp only [g] at hg_int hg_sum
  exact MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun k m ↦ prodGeometricWeight m (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)))
    hg_int hg_sum

private lemma discreteStationaryLHS_discreteInvariantWeight_eq_integral {n : ℕ}
    (βA βB ρA ρB : ℝ) (η : Fin (n + 1) → ℕ) :
    discreteStationaryLHS βA βB (discreteInvariantWeight (n + 1) ρA ρB) η =
      (volume.real (orderSimplex (n + 1) ρA ρB))⁻¹ *
        ∫ m in orderSimplex (n + 1) ρA ρB,
          discreteStationaryLHS βA βB (prodGeometricWeight m) η := by
  simp_rw [discreteStationaryLHS_apply, discreteInvariantWeight_def]
  rw [mul_assoc, ← integral_mul_const]

private lemma discreteStationaryRHS_discreteInvariantWeight_eq_integral {n : ℕ}
    {βA βB ρA ρB : ℝ} (hρA0 : 0 ≤ ρA) (hρB0 : 0 < ρB) (η : Fin (n + 1) → ℕ) :
    discreteStationaryRHS βA βB (discreteInvariantWeight (n + 1) ρA ρB) η =
      (volume.real (orderSimplex (n + 1) ρA ρB))⁻¹ *
        ∫ m in orderSimplex (n + 1) ρA ρB,
          discreteStationaryRHS βA βB (prodGeometricWeight m) η := by
  let Δ := orderSimplex (n + 1) ρA ρB
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hint_prod : ∀ ζ : Fin (n + 1) → ℕ, IntegrableOn (fun m ↦ prodGeometricWeight m ζ) Δ volume :=
    fun ζ ↦ integrableOn_prodGeometricWeight (n + 1) hρA0 ζ
  have hfin : ∀ {ι : Type} (s : Finset ι) (ζ : ι → Fin (n + 1) → ℕ) (c : ι → ℝ),
      (∑ i ∈ s, discreteInvariantWeight (n + 1) ρA ρB (ζ i) * c i) =
      (volume.real Δ)⁻¹ * ∫ m in Δ, ∑ i ∈ s, prodGeometricWeight m (ζ i) * c i := by
    intro ι s ζ c
    rw [integral_finsetSum s fun i _ ↦ (hint_prod (ζ i)).mul_const _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [discreteInvariantWeight_def, mul_assoc, ← integral_mul_const]
  have hfin2 : ∀ (b : Fin n → ℕ) (ζ : Fin n → ℕ → Fin (n + 1) → ℕ) (c : Fin n → ℕ → ℝ),
      (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (b x),
        discreteInvariantWeight (n + 1) ρA ρB (ζ x r) * c x r) =
      (volume.real Δ)⁻¹ * ∫ m in Δ, ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (b x),
        prodGeometricWeight m (ζ x r) * c x r := fun b ζ c ↦ by
    rw [integral_finsetSum Finset.univ fun x _ ↦
      integrable_finsetSum _ fun r _ ↦ (hint_prod _).mul_const _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hfin _ _ _
  let t₁ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑ r ∈ Finset.Icc 1 (η x₀), prodGeometricWeight m (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ))
  let t₂ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))
  let t₃ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
      prodGeometricWeight m
        (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
        (1 / (r : ℝ))
  let t₄ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
      prodGeometricWeight m
        (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
        (1 / (r : ℝ))
  let t₅ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑ r ∈ Finset.Icc 1 (η xN), prodGeometricWeight m (η - r • siteDelta xN) * (βB ^ r / (r : ℝ))
  let t₆ : (Fin (n + 1) → ℝ) → ℝ := fun m ↦
    ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ))
  have h1 := hfin (Finset.Icc 1 (η x₀)) (fun r ↦ η - r • siteDelta x₀) (fun r ↦ βA ^ r / (r : ℝ))
  have h5 := hfin (Finset.Icc 1 (η xN)) (fun r ↦ η - r • siteDelta xN) (fun r ↦ βB ^ r / (r : ℝ))
  have h2 : (∑' k : ℕ, discreteInvariantWeight (n + 1) ρA ρB (η + (k + 1) • siteDelta x₀) *
        (1 / ((k + 1 : ℕ) : ℝ))) = (volume.real Δ)⁻¹ * ∫ m in Δ, t₂ m :=
    discreteInvariantWeight_tsum_shift_div hρA0 hρB0 x₀ η
  have h6 : (∑' k : ℕ, discreteInvariantWeight (n + 1) ρA ρB (η + (k + 1) • siteDelta xN) *
        (1 / ((k + 1 : ℕ) : ℝ))) = (volume.real Δ)⁻¹ * ∫ m in Δ, t₆ m :=
    discreteInvariantWeight_tsum_shift_div hρA0 hρB0 xN η
  have h3 := hfin2 (fun x ↦ η ⟨x.val + 1, by omega⟩)
    (fun x r ↦ η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩)
    (fun _ r ↦ 1 / (r : ℝ))
  have h4 := hfin2 (fun x ↦ η ⟨x.val, by omega⟩)
    (fun x r ↦ η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩)
    (fun _ r ↦ 1 / (r : ℝ))
  have hint1 : IntegrableOn t₁ Δ volume :=
    integrable_finsetSum _ fun r _ ↦ (hint_prod _).mul_const _
  have hint5 : IntegrableOn t₅ Δ volume :=
    integrable_finsetSum _ fun r _ ↦ (hint_prod _).mul_const _
  have hint2 : IntegrableOn t₂ Δ volume :=
    (continuousOn_orderSimplex_prodGeometricWeight_shift_div hρA0 x₀ η).integrableOn_compact
      (isCompact_orderSimplex (n + 1) ρA ρB)
  have hint6 : IntegrableOn t₆ Δ volume :=
    (continuousOn_orderSimplex_prodGeometricWeight_shift_div hρA0 xN η).integrableOn_compact
      (isCompact_orderSimplex (n + 1) ρA ρB)
  have hint3 : IntegrableOn t₃ Δ volume :=
    integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun r _ ↦ (hint_prod _).mul_const _
  have hint4 : IntegrableOn t₄ Δ volume :=
    integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun r _ ↦ (hint_prod _).mul_const _
  simp_rw [discreteStationaryRHS_apply]
  change _ = (volume.real Δ)⁻¹ * ∫ m in Δ, t₁ m + t₂ m + t₃ m + t₄ m + t₅ m + t₆ m
  rw [h1, h2, h3, h4, h5, h6, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← integral_add hint1 hint2, ← integral_add (hint1.fun_add hint2) hint3,
    ← integral_add ((hint1.fun_add hint2).fun_add hint3) hint4,
    ← integral_add (((hint1.fun_add hint2).fun_add hint3).fun_add hint4) hint5,
    ← integral_add ((((hint1.fun_add hint2).fun_add hint3).fun_add hint4).fun_add hint5) hint6]

/-! ## Section 2: Proof of Theorem 2.1 for All $N \ge 1$ and $N = 1$ -/

/-- For every $N \ge 1$ and boundary parameters $0 < \beta_A < \beta_B < 1$, the ordered-simplex
geometric mixture weight `discreteInvariantWeight N (reservoirDensity βA) (reservoirDensity βB)`
satisfies the pointwise stationarity condition `IsDiscreteStationary`. -/
theorem discreteInvariantWeight_isDiscreteStationary {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1) :
    IsDiscreteStationary N hN βA βB
      (discreteInvariantWeight N (reservoirDensity βA) (reservoirDensity βB)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  set ρA := reservoirDensity βA
  set ρB := reservoirDensity βB
  set μ := discreteInvariantWeight (n + 1) ρA ρB
  let Δ := orderSimplex (n + 1) ρA ρB
  have hρA0 : 0 < ρA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρB0 : 0 < ρB := reservoirDensity_pos (hβA0.trans hβAB) hβB1
  have hρAB : ρA < ρB := reservoirDensity_lt_of_lt hβAB hβB1
  set R : ℝ := (1 + ρB) / ρB
  have hR : 0 < R := div_pos (by linarith) hρB0
  have hR_le_m : ∀ {u : ℝ}, 0 < u → u ≤ ρB → R ≤ (1 + u) / u := fun hu0 huB ↦ by
    rw [div_le_div_iff₀ hρB0 hu0]
    nlinarith
  let cB : ℝ := (1 + ρB) ^ (n + 1)
  have hFL_sum : ∀ {lam : Fin (n + 1) → ℝ}, (∀ z, 0 ≤ lam z) → (∀ z, lam z < R) →
      HasSum (fun η : Fin (n + 1) → ℕ ↦ discreteStationaryLHS βA βB μ η * ∏ z, lam z ^ η z)
        ((volume.real Δ)⁻¹ * ∫ m in Δ, prodGeometricStationaryLHSMGF βA βB m lam) := by
    intro lam hlam0 hlam1
    have hcongr :
        (fun η : Fin (n + 1) → ℕ ↦ discreteStationaryLHS βA βB μ η * ∏ z, lam z ^ η z) =
        fun η ↦ (volume.real Δ)⁻¹ *
          ∫ m in Δ, discreteStationaryLHS βA βB (prodGeometricWeight m) η * ∏ z, lam z ^ η z := by
      ext η
      dsimp only [Δ]
      rw [discreteStationaryLHS_discreteInvariantWeight_eq_integral βA βB ρA ρB η,
        mul_assoc, ← integral_mul_const]
    rw [hcongr]
    refine hasSum_integral_orderSimplex_of_dom
      (B := fun η ↦ cB * discreteStationaryLHS βA βB (prodGeometricWeight (fun _ ↦ ρB)) η *
        ∏ z, lam z ^ η z)
      (fun η ↦ ?_) (fun m hm η ↦ ?_) ?_ (fun m hm ↦ ?_)
    · simp_rw [discreteStationaryLHS_apply]
      exact (((continuousOn_prodGeometricWeight η).mono (fun _ hm y _ ↦
        hρA0.le.trans (hm.2 y).1)).mul continuousOn_const).mul continuousOn_const
    · refine ⟨mul_nonneg (discreteStationaryLHS_nonneg hβA0.le (hβA0.trans hβAB).le
        (fun ζ ↦ prodGeometricWeight_nonneg (fun z ↦ hρA0.le.trans (hm.2 z).1) ζ) η)
        (Finset.prod_nonneg fun z _ ↦ pow_nonneg (hlam0 z) (η z)), ?_⟩
      exact mul_le_mul_of_nonneg_right (discreteStationaryLHS_le_mul hβA0.le (hβA0.trans hβAB).le
        (fun ζ ↦ prodGeometricWeight_le_mul_const hρA0.le hρB0 hm ζ) η)
        (Finset.prod_nonneg fun z _ ↦ pow_nonneg (hlam0 z) (η z))
    · exact ((summable_prodGeometricWeight_discreteStationaryLHS hβA0 (hβAB.trans hβB1)
        (hβA0.trans hβAB) hβB1 (fun _ ↦ hρB0.le) hlam0 hlam1).mul_left cB).congr fun η ↦
          (mul_assoc _ _ _).symm
    · exact hasSum_prodGeometricWeight_discreteStationaryLHS hβA0 (hβAB.trans hβB1)
        (hβA0.trans hβAB) hβB1 (fun z ↦ hρA0.le.trans (hm.2 z).1) hlam0
        (fun z ↦ (hlam1 z).trans_le (hR_le_m (lt_of_lt_of_le hρA0 (hm.2 z).1) (hm.2 z).2))
  have hFR_sum : ∀ {lam : Fin (n + 1) → ℝ}, (∀ z, 0 ≤ lam z) → (∀ z, lam z < R) →
      HasSum (fun η : Fin (n + 1) → ℕ ↦ discreteStationaryRHS βA βB μ η * ∏ z, lam z ^ η z)
        ((volume.real Δ)⁻¹ * ∫ m in Δ, prodGeometricStationaryRHSMGF βA βB m lam) := by
    intro lam hlam0 hlam1
    have hcongr :
        (fun η : Fin (n + 1) → ℕ ↦ discreteStationaryRHS βA βB μ η * ∏ z, lam z ^ η z) =
        fun η ↦ (volume.real Δ)⁻¹ *
          ∫ m in Δ, discreteStationaryRHS βA βB (prodGeometricWeight m) η * ∏ z, lam z ^ η z := by
      ext η
      dsimp only [Δ]
      rw [discreteStationaryRHS_discreteInvariantWeight_eq_integral hρA0.le hρB0 η,
        mul_assoc, ← integral_mul_const]
    rw [hcongr]
    refine hasSum_integral_orderSimplex_of_dom
      (B := fun η ↦ cB * discreteStationaryRHS βA βB (prodGeometricWeight (fun _ ↦ ρB)) η *
        ∏ z, lam z ^ η z)
      (fun η ↦ ?_) (fun m hm η ↦ ?_) ?_ (fun m hm ↦ ?_)
    · simp_rw [discreteStationaryRHS_apply]
      have hc : ∀ ζ, ContinuousOn (fun m ↦ prodGeometricWeight m ζ) Δ := fun ζ ↦
        (continuousOn_prodGeometricWeight ζ).mono (fun _ hm y _ ↦ hρA0.le.trans (hm.2 y).1)
      refine ((((((continuousOn_finsetSum _ fun r _ ↦ (hc _).mul continuousOn_const).add
        (continuousOn_orderSimplex_prodGeometricWeight_shift_div hρA0.le _ η)).add
        (continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun r _ ↦
          (hc _).mul continuousOn_const)).add
        (continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun r _ ↦
          (hc _).mul continuousOn_const)).add
        (continuousOn_finsetSum _ fun r _ ↦ (hc _).mul continuousOn_const)).add
        (continuousOn_orderSimplex_prodGeometricWeight_shift_div hρA0.le _ η)).mul
        continuousOn_const
    · refine ⟨mul_nonneg (discreteStationaryRHS_nonneg hβA0.le (hβA0.trans hβAB).le
        (fun ζ ↦ prodGeometricWeight_nonneg (fun z ↦ hρA0.le.trans (hm.2 z).1) ζ) η)
        (Finset.prod_nonneg fun z _ ↦ pow_nonneg (hlam0 z) (η z)), ?_⟩
      exact mul_le_mul_of_nonneg_right (discreteStationaryRHS_le_mul hβA0.le (hβA0.trans hβAB).le
        (fun ζ ↦ prodGeometricWeight_nonneg (fun z ↦ hρA0.le.trans (hm.2 z).1) ζ)
        (fun ζ ↦ prodGeometricWeight_le_mul_const hρA0.le hρB0 hm ζ)
        (fun z ↦ (hasSum_prodGeometricWeight_shift_div (fun _ ↦ hρB0.le) z η).summable.mul_left
          cB))
        (Finset.prod_nonneg fun z _ ↦ pow_nonneg (hlam0 z) (η z))
    · exact ((summable_prodGeometricWeight_discreteStationaryRHS hβA0 (hβAB.trans hβB1)
        (hβA0.trans hβAB) hβB1 (fun _ ↦ hρB0) hlam0 hlam1
        ((hlam1 _).trans_le (hR_le_m hρA0 hρAB.le)) (hlam1 _)
        (fun _ ↦ ⟨hlam1 _, hlam1 _⟩)).mul_left cB).congr fun η ↦ (mul_assoc _ _ _).symm
    · have hm_pos : ∀ z, 0 < m z := fun z ↦ lt_of_lt_of_le hρA0 (hm.2 z).1
      have hlam_m : ∀ z w, lam z < (1 + m w) / m w := fun z w ↦
        (hlam1 z).trans_le (hR_le_m (hm_pos w) (hm.2 w).2)
      exact hasSum_prodGeometricWeight_discreteStationaryRHS hβA0 (hβAB.trans hβB1)
        (hβA0.trans hβAB) hβB1 hm_pos hlam0 (fun z ↦ hlam_m z z)
        ((hlam1 _).trans_le (hR_le_m hρA0 hρAB.le)) (hlam1 _)
        (fun _ ↦ ⟨hlam_m _ _, hlam_m _ _⟩)
  rw [isDiscreteStationary_succ_iff_eq βA βB μ]
  refine eq_of_tsum_prod_pow_eq_on_pi hR
    (fun lam hlam ↦ (hFL_sum (fun z ↦ (hlam z (Set.mem_univ z)).1)
      (fun z ↦ (hlam z (Set.mem_univ z)).2)).summable)
    (fun lam hlam ↦ (hFR_sum (fun z ↦ (hlam z (Set.mem_univ z)).1)
      (fun z ↦ (hlam z (Set.mem_univ z)).2)).summable)
    fun lam hlam ↦ ?_
  have hlam0 : ∀ z, 0 ≤ lam z := fun z ↦ (hlam z (Set.mem_univ z)).1
  have hlam1 : ∀ z, lam z < R := fun z ↦ (hlam z (Set.mem_univ z)).2
  rw [(hFL_sum hlam0 hlam1).tsum_eq, (hFR_sum hlam0 hlam1).tsum_eq]
  have h_int_diff :
      (∫ m in Δ, prodGeometricStationaryRHSMGF βA βB m lam) -
      (∫ m in Δ, prodGeometricStationaryLHSMGF βA βB m lam) = 0 := by
    rw [← integral_sub
      (integrableOn_orderSimplex_prodGeometricStationaryRHSMGF hβA0 hβAB hβB1 hlam0 hlam1)
      (integrableOn_orderSimplex_prodGeometricStationaryLHSMGF hβA0 hβAB hβB1 hlam0 hlam1)]
    simp_rw [prodGeometricStationaryRHSMGF_sub_LHSMGF]
    rw [integral_finsetSum _ fun x _ ↦
      integrableOn_orderSimplex_log_telescoping_term hβA0 hβAB hβB1 x hlam0 hlam1]
    exact Finset.sum_eq_zero fun x _ ↦
      setIntegral_orderSimplex_log_geometricMGF_telescoping hβA0 hβAB hβB1 x hlam0 hlam1
  linear_combination -(volume.real Δ)⁻¹ * h_int_diff

/-- Pointwise stationarity of the ordered-simplex geometric mixture weight
`discreteInvariantWeight 1 (reservoirDensity βA) (reservoirDensity βB)` on `N = 1` site for
`0 < βA < βB < 1`. -/
theorem discreteInvariantWeight_isDiscreteStationary_one {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1) :
    IsDiscreteStationary 1 Nat.one_pos βA βB
      (discreteInvariantWeight 1 (reservoirDensity βA) (reservoirDensity βB)) :=
  discreteInvariantWeight_isDiscreteStationary Nat.one_pos hβA0 hβAB hβB1

/-- For every $N \ge 1$, $0 < \beta_A < \beta_B < 1$, and finitely supported observable $f$, the
ordered-simplex mixture satisfies $\sum_\eta \mu_N^{\rho_A,\rho_B}(\eta) L_N f(\eta) = 0$. -/
theorem discreteInvariantMeasure_tsum_generator_eq_zero {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    {f : (Fin N → ℕ) → ℝ} (hf : (Function.support f).Finite) :
    ∑' η : Fin N → ℕ,
      discreteInvariantWeight N (reservoirDensity βA) (reservoirDensity βB) η *
        discreteGenerator N hN βA βB f η = 0 := by
  have hρA0 : 0 < reservoirDensity βA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρAB : reservoirDensity βA < reservoirDensity βB := reservoirDensity_lt_of_lt hβAB hβB1
  have hβA1 : |βA| < 1 := by rw [abs_of_pos hβA0]; exact hβAB.trans hβB1
  have hβB1_abs : |βB| < 1 := by rw [abs_of_pos (hβA0.trans hβAB)]; exact hβB1
  have hμ : Summable fun η : Fin N → ℕ ↦
      |discreteInvariantWeight N (reservoirDensity βA) (reservoirDensity βB) η| :=
    (hasSum_discreteInvariantWeight N hρA0.le hρAB).summable.congr fun η ↦
      (abs_of_nonneg (discreteInvariantWeight_nonneg N hρA0.le η)).symm
  exact tsum_mul_discreteGenerator_eq_zero hN hβA1 hβB1_abs hμ
    (discreteInvariantWeight_isDiscreteStationary hN hβA0 hβAB hβB1) hf

/-! ## Section 3: Equilibrium Specialization ($\beta_A = \beta_B = \beta$) and $N = 2$ Witness -/

/-- Reversible equilibrium specialization ($\beta_A = \beta_B = \beta \in (0, 1)$): the
homogeneous product geometric weight `prodGeometricWeight (fun _ ↦ reservoirDensity β)`
satisfies `IsDiscreteStationary N hN β β`. -/
theorem prodGeometricWeight_isDiscreteStationary {N : ℕ} (hN : 0 < N) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsDiscreteStationary N hN β β (prodGeometricWeight (fun _ : Fin N ↦ reservoirDensity β)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  set ρ := reservoirDensity β
  let m : Fin (n + 1) → ℝ := fun _ ↦ ρ
  have hρ0 : 0 < ρ := reservoirDensity_pos hβ0 hβ1
  set R : ℝ := (1 + ρ) / ρ
  have hR : 0 < R := div_pos (by linarith) hρ0
  rw [isDiscreteStationary_succ_iff_eq β β (prodGeometricWeight m)]
  refine eq_of_tsum_prod_pow_eq_on_pi hR
    (fun lam hlam ↦ summable_prodGeometricWeight_discreteStationaryLHS hβ0 hβ1 hβ0 hβ1
      (fun _ ↦ hρ0.le) (fun z ↦ (hlam z (Set.mem_univ z)).1)
      (fun z ↦ (hlam z (Set.mem_univ z)).2))
    (fun lam hlam ↦ by
      have hlam0 : ∀ z, 0 ≤ lam z := fun z ↦ (hlam z (Set.mem_univ z)).1
      have hlam1 : ∀ z, lam z < R := fun z ↦ (hlam z (Set.mem_univ z)).2
      exact summable_prodGeometricWeight_discreteStationaryRHS hβ0 hβ1 hβ0 hβ1 (fun _ ↦ hρ0)
        hlam0 hlam1 (hlam1 _) (hlam1 _) (fun _ ↦ ⟨hlam1 _, hlam1 _⟩))
    fun lam hlam ↦ ?_
  have hlam0 : ∀ z, 0 ≤ lam z := fun z ↦ (hlam z (Set.mem_univ z)).1
  have hlam1 : ∀ z, lam z < R := fun z ↦ (hlam z (Set.mem_univ z)).2
  rw [(hasSum_prodGeometricWeight_discreteStationaryLHS hβ0 hβ1 hβ0 hβ1 (fun _ ↦ hρ0.le)
      hlam0 hlam1).tsum_eq,
    (hasSum_prodGeometricWeight_discreteStationaryRHS hβ0 hβ1 hβ0 hβ1 (fun _ ↦ hρ0)
      hlam0 hlam1 (hlam1 _) (hlam1 _) (fun _ ↦ ⟨hlam1 _, hlam1 _⟩)).tsum_eq]
  refine (sub_eq_zero.mp ?_).symm
  rw [prodGeometricStationaryRHSMGF_sub_LHSMGF]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hl : leftNeighborParam ρ m x = ρ := by
    rw [leftNeighborParam_def]; split_ifs <;> rfl
  have hr : rightNeighborParam ρ m x = ρ := by
    rw [rightNeighborParam_def]; split_ifs <;> rfl
  rw [hl, hr]
  change (Real.log (geometricMGF ρ (lam x)) - 2 * Real.log (geometricMGF ρ (lam x)) +
    Real.log (geometricMGF ρ (lam x))) * prodGeometricMGF m lam = 0
  ring

/-- Concrete non-degenerate joint satisfiability witness at $N = 2$, $\beta_A = 1/3$,
$\beta_B = 1/2$ ($\rho_A = 1/2$, $\rho_B = 1$): the parameters, stationarity condition,
probability-measure normalization, positive simplex volume, and strictly positive ground-state
weight at $\eta = 0$ all hold simultaneously. -/
theorem discreteHarmonic_joint_satisfiability_witness :
    0 < (2 : ℕ) ∧
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    reservoirDensity (1 / 3) < reservoirDensity (1 / 2) ∧
    0 < MeasureTheory.volume.real
      (MeasureTheory.orderSimplex 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))) ∧
    IsDiscreteStationary 2 (by omega) (1 / 3) (1 / 2)
      (discreteInvariantWeight 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))) ∧
    MeasureTheory.IsProbabilityMeasure
      (discreteInvariantMeasure 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))) ∧
    0 < discreteInvariantWeight 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))
      (fun _ : Fin 2 ↦ 0) := by
  have hβA0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hβAB : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  have hβB1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hρA : reservoirDensity (1 / 3) = 1 / 2 := by rw [reservoirDensity_apply]; norm_num
  have hρB : reservoirDensity (1 / 2) = 1 := by rw [reservoirDensity_apply]; norm_num
  have hρAB : reservoirDensity (1 / 3) < reservoirDensity (1 / 2) :=
    reservoirDensity_lt_of_lt hβAB hβB1
  have hvol : 0 < volume.real
      (orderSimplex 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))) := by
    rw [volume_real_orderSimplex 2 hρAB.le, hρA, hρB]
    norm_num
  refine ⟨by omega, hβA0, hβAB, hβB1, hρAB, hvol,
    discreteInvariantWeight_isDiscreteStationary (by omega) hβA0 hβAB hβB1,
    isProbabilityMeasure_discreteInvariantMeasure 2 (by rw [hρA]; norm_num) hρAB, ?_⟩
  rw [discreteInvariantWeight_def]
  refine mul_pos (inv_pos.mpr hvol) ?_
  let Δ := orderSimplex 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))
  have hlow : ∀ m ∈ Δ, (1 / 4 : ℝ) ≤ prodGeometricWeight m (fun _ : Fin 2 ↦ 0) := by
    intro m hm
    rw [prodGeometricWeight_apply, Fin.prod_univ_two, geometricMeanWeight_apply,
      geometricMeanWeight_apply, pow_zero, pow_zero, mul_one, mul_one]
    have hc : ∀ i : Fin 2, (1 / 2 : ℝ) ≤ 1 / (1 + m i) := fun i ↦ by
      have hge : 1 / 2 ≤ m i := hρA ▸ (hm.2 i).1
      have hle : m i ≤ 1 := hρB ▸ (hm.2 i).2
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) * (1 / 2)).trans_le
      (mul_le_mul (hc 0) (hc 1) (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hc 0)))
  have hint_ge : volume.real Δ * (1 / 4 : ℝ) ≤
      ∫ m in Δ, prodGeometricWeight m (fun _ : Fin 2 ↦ 0) :=
    (by simp [smul_eq_mul] : volume.real Δ * (1 / 4 : ℝ) = ∫ _ in Δ, (1 / 4 : ℝ)).trans_le
      (setIntegral_mono_on
        (integrableOn_const (hs := (isCompact_orderSimplex 2 _ _).measure_lt_top.ne))
        (integrableOn_prodGeometricWeight 2 (by rw [hρA]; norm_num) _)
        (measurableSet_orderSimplex 2 _ _) hlow)
  exact lt_of_lt_of_le (mul_pos hvol (by norm_num)) hint_ge

end Papers.arxiv_2307_02793
