module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n
   $", arXiv:2307.05549, https://arxiv.org/abs/2307.05549. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrderEntire
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.SliceRootBounds
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic

/-!
# Section 4 Key Lemmas, Growth-Order Closure, and Shift-Polynomial Cancellation

This module formalizes the four value-distribution and polynomial-exponential lemmas from
Section 4 of `arXiv:2307.05549v1` (Lemmas 4.1–4.4 at `main.tex:686-710`), together with
multivariate growth-order closure for partial derivatives and functional-equation factors,
transcendence non-degeneracy lemmas, and polynomial shift-cancellation identities used in the
proofs of Theorems 3.1–3.4.

## Main declarations

* `Papers.arxiv_2307_05549.lemma41_finite_order_product_factor`,
  `Papers.arxiv_2307_05549.lemma41_finite_order_ne_zero`: Hadamard-type finite-order divisor
  factorization in $\mathbb{C}^n$ (Lemma 4.1 at `main.tex:686-688`, Ronkin / Stoll).
* `Papers.arxiv_2307_05549.lemma42_cexp_finite_order_poly`: Pólya's finite-order exponential
  composition criterion (Lemma 4.2 at `main.tex:689-695`): if $\alpha$ is entire on
  $\mathbb{C}^n$ and $e^{\alpha(z)}$ has finite multivariate order, then $\alpha$ is a
  multivariate polynomial.
* `Papers.arxiv_2307_05549.lemma43_borel_unit_sum`: three-term polynomial-exponential unit-sum
  splitting (Lemma 4.3 at `main.tex:696-702`, Hu–Li–Yang).
* `Papers.arxiv_2307_05549.lemma44_borel_linear_indep`: linear independence of
  polynomial-exponential sums with pairwise non-constant exponent differences (Lemma 4.4 at
  `main.tex:704-710`, Hu–Li–Yang).
* `Papers.arxiv_2307_05549.isFiniteMvOrder_partialDeriv`: partial derivatives of finite-order
  entire functions on $\mathbb{C}^n$ have finite multivariate order.
* `Papers.arxiv_2307_05549.isTranscendental_ne_zero`,
  `Papers.arxiv_2307_05549.not_isConst_of_transcendental_eq_poly_mul_exp`: transcendence
  non-degeneracy lemmas.
* `Papers.arxiv_2307_05549.eq_one_and_isShiftInvariant_of_shiftAlgEquiv_eq_C_mul`,
  `Papers.arxiv_2307_05549.eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq`: shift-difference
  degree-drop and polynomial cancellation lemmas.

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`, Section 4):

* Lemma 4.1 (`main.tex:686-688`): `lemma41_finite_order_product_factor`,
  `lemma41_finite_order_ne_zero`.
* Lemma 4.2 (`main.tex:689-695`): `lemma42_cexp_finite_order_poly`.
* Lemma 4.3 (`main.tex:696-702`): `lemma43_borel_unit_sum`.
* Lemma 4.4 (`main.tex:704-710`): `lemma44_borel_linear_indep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial Filter Topology Metric Set

/-! ### Section 4 Key Lemmas (Lemmas 4.1–4.4 at `main.tex:686-710`) -/

/-- **Lemma 4.1 (`main.tex:686-688`, Ronkin / Stoll — product factorization).**
If entire functions `u, v : (Fin n → ℂ) → ℂ` of finite multivariate order satisfy
`u z * v z = eval z Q * exp (eval z g)` for polynomials `Q, g` with `Q ≠ 0`, then `u` and `v`
factor as `eval z Q₁ * exp (eval z h₁)` and `eval z Q₂ * exp (eval z h₂)` with `Q₁ * Q₂ = Q`
and `h₁ + h₂ = g`. -/
theorem lemma41_finite_order_product_factor {n : ℕ} {u v : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (hfu : IsFiniteMvOrder u) (hfv : IsFiniteMvOrder v)
    {Q g : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (huv : ∀ z, u z * v z = eval z Q * exp (eval z g)) :
    ∃ (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
      Q₁ * Q₂ = Q ∧
      h₁ + h₂ = g ∧
      (∀ z, u z = eval z Q₁ * exp (eval z h₁)) ∧
      (∀ z, v z = eval z Q₂ * exp (eval z h₂)) :=
  exists_poly_mul_exp_of_mul_eq_poly_mul_exp hu hv hfu hfv hQ huv

/-- **Lemma 4.1 (`main.tex:686-688`, Ronkin / Stoll — zero-free case).**
If an entire function `u : (Fin n → ℂ) → ℂ` of finite multivariate order is nowhere zero, then
`u z = exp (eval z P)` for some multivariate polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem lemma41_finite_order_ne_zero {n : ℕ} {u : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hne : ∀ z, u z ≠ 0) (hfu : IsFiniteMvOrder u) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, u z = exp (eval z P) :=
  exists_poly_eq_exp_of_ne_zero hu hne hfu

private lemma differentiable_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have heq : (fun z : Fin n → ℂ ↦ eval z (monomial d c)) =
        fun z ↦ c * ∏ i ∈ (Finset.univ : Finset (Fin n)), z i ^ d i := by
      ext z; simp [eval_monomial]
    rw [heq]
    have hprod :
        Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)), z i ^ d i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have heq_ins : (fun z : Fin n → ℂ ↦ ∏ i ∈ insert a s, z i ^ d i) =
            fun z ↦ z a ^ d a * ∏ i ∈ s, z i ^ d i := by
          ext z; rw [Finset.prod_insert ha]
        rw [heq_ins]
        exact ((differentiable_apply a).pow _).mul ih
    exact hprod.const_mul c
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext z; simp

/-- **Lemma 4.2 (`main.tex:689-695`, Pólya).**
If `α : (Fin n → ℂ) → ℂ` is entire and `z ↦ exp (α z)` has finite multivariate order, then `α`
coincides with the evaluation of a multivariate polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem lemma42_cexp_finite_order_poly {n : ℕ} {α : (Fin n → ℂ) → ℂ}
    (hα : Differentiable ℂ α) (hord : IsFiniteMvOrder (fun z ↦ exp (α z))) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, α z = eval z P := by
  obtain ⟨P₀, hP₀⟩ := exists_poly_eq_exp_of_ne_zero hα.cexp (fun _ ↦ exp_ne_zero _) hord
  let q : (Fin n → ℂ) → ℂ := fun z ↦ (α z - eval z P₀) / (2 * Real.pi * I)
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hq_int : ∀ z : Fin n → ℂ, ∃ k : ℤ, q z = (k : ℂ) := by
    intro z
    have hexp1 : exp (α z - eval z P₀) = 1 := by
      rw [exp_sub, hP₀ z, div_self (exp_ne_zero _)]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hexp1
    refine ⟨k, ?_⟩
    rw [div_eq_iff h2piI, hk]
  let kfn : (Fin n → ℂ) → ℤ := fun z ↦ (hq_int z).choose
  have hkfn_spec : ∀ z, q z = (kfn z : ℂ) := fun z ↦ (hq_int z).choose_spec
  have hq_cont : Continuous q :=
    (hα.continuous.sub (differentiable_eval P₀).continuous).div_const _
  have hkfn_cont : Continuous kfn := by
    rw [continuous_discrete_rng]
    intro k
    rw [isOpen_iff_mem_nhds]
    intro z₀ hz₀
    have hmem0 : kfn z₀ = k := hz₀
    filter_upwards [(Metric.isOpen_ball.preimage hq_cont).mem_nhds
      (by simp : q z₀ ∈ Metric.ball (q z₀) 1)] with z hz
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hkfn_spec z, hkfn_spec z₀,
      ← Int.cast_sub, Complex.norm_intCast] at hz
    have habs : |kfn z - kfn z₀| < 1 := by exact_mod_cast hz
    have hdiff0 : kfn z - kfn z₀ = 0 := by
      have h1 := (abs_lt.mp habs).1
      have h2 := (abs_lt.mp habs).2
      omega
    exact (sub_eq_zero.mp hdiff0).trans hmem0
  have hk0 : ∀ z, kfn z = kfn 0 := fun z ↦
    IsPreconnected.constant PreconnectedSpace.isPreconnected_univ hkfn_cont.continuousOn
      (mem_univ z) (mem_univ 0)
  refine ⟨P₀ + C ((2 * Real.pi * I) * (kfn 0 : ℂ)), fun z ↦ ?_⟩
  have hdiff : α z - eval z P₀ = (2 * Real.pi * I) * (kfn 0 : ℂ) := by
    have h1 := hkfn_spec z
    rw [hk0 z, div_eq_iff h2piI, mul_comm] at h1
    exact h1
  simp only [map_add, eval_C]
  linear_combination hdiff

/-- **Lemma 4.3 (`main.tex:696-702`, Hu–Li–Yang three-term unit-sum splitting).**
If `N₁(z) exp(d₁(z)) + N₂(z) exp(d₂(z)) + N₃(z) exp(d₃(z)) = D(z)` for all `z : Fin n → ℂ`,
where `D ≠ 0`, `N₃ ≠ 0`, and `d₃` is non-constant, then either `d₁` and `d₂ - d₃` are constant
with `N₁ exp(d₁) = D` and `N₂ exp(d₂) + N₃ exp(d₃) = 0`, or `d₂` and `d₁ - d₃` are constant with
`N₂ exp(d₂) = D` and `N₁ exp(d₁) + N₃ exp(d₃) = 0`. -/
theorem lemma43_borel_unit_sum {n : ℕ} {N₁ N₂ N₃ D d₁ d₂ d₃ : MvPolynomial (Fin n) ℂ}
    (hD : D ≠ 0) (hN₃ : N₃ ≠ 0) (hd₃ : ∀ c : ℂ, d₃ ≠ C c)
    (hsum : ∀ z : Fin n → ℂ, eval z N₁ * exp (eval z d₁) +
      eval z N₂ * exp (eval z d₂) +
      eval z N₃ * exp (eval z d₃) = eval z D) :
    ((∃ c₁ : ℂ, d₁ = C c₁) ∧ (∃ c₂ : ℂ, d₂ - d₃ = C c₂) ∧
      (∀ z : Fin n → ℂ, eval z N₁ * exp (eval z d₁) = eval z D) ∧
      (∀ z : Fin n → ℂ, eval z N₂ * exp (eval z d₂) +
        eval z N₃ * exp (eval z d₃) = 0)) ∨
    ((∃ c₂ : ℂ, d₂ = C c₂) ∧ (∃ c₁ : ℂ, d₁ - d₃ = C c₁) ∧
      (∀ z : Fin n → ℂ, eval z N₂ * exp (eval z d₂) = eval z D) ∧
      (∀ z : Fin n → ℂ, eval z N₁ * exp (eval z d₁) +
        eval z N₃ * exp (eval z d₃) = 0)) :=
  borel_unit_sum_three_split hD hN₃ hd₃ hsum

/-- **Lemma 4.4 (`main.tex:704-710`, Hu–Li–Yang linear independence).**
If `∑ i ∈ s, eval z (P i) * exp (eval z (g i)) = 0` for all `z : Fin n → ℂ` and `g i - g j` is
non-constant whenever `i ≠ j` in `s`, then `P i = 0` for all `i ∈ s`. -/
theorem lemma44_borel_linear_indep {ι : Type*} {n : ℕ} (s : Finset ι)
    {P g : ι → MvPolynomial (Fin n) ℂ}
    (hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c : ℂ, g i - g j ≠ C c)
    (hsum : ∀ z : Fin n → ℂ, ∑ i ∈ s, eval z (P i) * exp (eval z (g i)) = 0) :
    ∀ i ∈ s, P i = 0 :=
  eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero s hdiff hsum

/-! ### Transcendence non-degeneracy and partial-derivative growth order -/

/-- A transcendental entire function on `Fin n → ℂ` is not identically zero. -/
theorem isTranscendental_ne_zero {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (htrans : IsTranscendentalMvEntire f) : ∃ z : Fin n → ℂ, f z ≠ 0 := by
  by_contra h0; push Not at h0
  exact (isTranscendentalMvEntire_def.mp htrans).2 0 (funext fun z ↦ by simp [h0 z])

/-- If `f` is transcendental entire on `Fin n → ℂ` and `f z = eval z Q * exp (eval z P)` for
polynomials `Q, P`, then `Q ≠ 0` and `P` is not a constant polynomial. -/
theorem ne_zero_and_not_isConst_of_transcendental_eq_poly_mul_exp {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f)
    {Q P : MvPolynomial (Fin n) ℂ}
    (hf : ∀ z : Fin n → ℂ, f z = eval z Q * exp (eval z P)) :
    Q ≠ 0 ∧ ∀ c : ℂ, P ≠ C c := by
  have hnot_poly := (isTranscendentalMvEntire_def.mp htrans).2
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hnot_poly 0 (funext fun z ↦ by simp [hf z])
  · intro c rfl
    exact hnot_poly (C (exp c) * Q) (funext fun z ↦ by
      rw [hf z, map_mul, eval_C, eval_C, mul_comm])

/-- Every coordinate partial derivative `TauCeti.partialDeriv i f` of an entire function of
finite multivariate order on `Fin n → ℂ` has finite multivariate order. -/
theorem isFiniteMvOrder_partialDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hfin : IsFiniteMvOrder f) (i : Fin n) :
    IsFiniteMvOrder (TauCeti.partialDeriv i f) := by
  obtain ⟨A, hA0, C, hC, hbound⟩ :=
    (isFiniteMvOrder_iff_exists_bound hf.continuous).mp hfin
  have hnorm_ci : ∀ z : Fin n → ℂ,
      ‖TauCeti.partialDeriv i f z‖ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := by
    intro z
    let g : ℂ → ℂ := fun t ↦ f (z + t • Pi.single i 1)
    have hg_diff : Differentiable ℂ g :=
      hf.comp ((differentiable_const z).add (differentiable_id.smul_const (Pi.single i 1)))
    have hderiv0 : deriv g 0 = TauCeti.partialDeriv i f z := by
      rw [TauCeti.partialDeriv_apply]
      have hd1 : HasDerivAt (fun t : ℂ ↦ z + t • Pi.single i 1) (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1)).const_add z
      have hd2 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • Pi.single i 1) := by
        simpa using (hf z).hasFDerivAt
      exact (hd2.comp_hasDerivAt 0 hd1).deriv
    have hci : TauCeti.partialDeriv i f z =
        (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, 1), ζ ^ (-2 : ℤ) * g ζ := by
      have h1 := iteratedDeriv_eq_circleIntegral zero_lt_one hg_diff.differentiableOn 1
      rw [iteratedDeriv_one, hderiv0] at h1
      simpa using h1
    have hM : ∀ ζ ∈ sphere (0 : ℂ) 1,
        ‖ζ ^ (-2 : ℤ) * g ζ‖ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [norm_mul, norm_zpow, hζ, one_zpow, one_mul]
      refine (hbound _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hA0.le)) hC.le)
      calc ‖z + ζ • Pi.single i 1‖ ≤ ‖z‖ + ‖ζ • Pi.single i 1‖ := norm_add_le _ _
        _ = ‖z‖ + ‖ζ‖ * ‖(Pi.single i 1 : Fin n → ℂ)‖ := by rw [norm_smul]
        _ ≤ ‖z‖ + 1 * 1 := by
            rw [hζ]
            refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_one) _
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro j; by_cases hji : j = i <;> simp [hji]
        _ = ‖z‖ + 1 := by ring
    rw [hci, norm_mul]
    have hnorm_pref : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnorm_int := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hM
    rw [mul_one] at hnorm_int
    rw [hnorm_pref]
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, 1), ζ ^ (-2 : ℤ) * g ζ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (C * Real.exp ((‖z‖ + 1) ^ A))) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr h2pi.le)
      _ = C * Real.exp ((‖z‖ + 1) ^ A) := by field_simp [h2pi.ne']
  have hpow_le : ∀ z : Fin n → ℂ, (‖z‖ + 1) ^ A ≤ 2 ^ A * ‖z‖ ^ A + 2 ^ A := by
    intro z
    have hmax : ‖z‖ + 1 ≤ 2 * max ‖z‖ 1 := by
      rcases le_total ‖z‖ 1 with h1 | h1
      · rw [max_eq_right h1]; linarith
      · rw [max_eq_left h1]; linarith
    calc (‖z‖ + 1) ^ A ≤ (2 * max ‖z‖ 1) ^ A := Real.rpow_le_rpow (by positivity) hmax hA0.le
      _ = 2 ^ A * (max ‖z‖ 1) ^ A := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 ^ A * (‖z‖ ^ A + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two A)
          rcases le_total ‖z‖ 1 with h1 | h1
          · rw [max_eq_right h1, Real.one_rpow]
            linarith [Real.rpow_nonneg (norm_nonneg z) A]
          · rw [max_eq_left h1]; linarith
      _ = 2 ^ A * ‖z‖ ^ A + 2 ^ A := by ring
  rw [isFiniteMvOrder_def]
  refine ⟨A, mvOrderLE_def.mpr fun B hB ↦ ?_⟩
  have hO : TauCeti.partialDeriv i f =O[Bornology.cobounded (Fin n → ℂ)]
      fun z ↦ Real.exp (2 ^ A * ‖z‖ ^ A) :=
    Asymptotics.IsBigO.of_bound (C * Real.exp (2 ^ A)) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      calc ‖TauCeti.partialDeriv i f z‖ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := hnorm_ci z
        _ ≤ C * Real.exp (2 ^ A * ‖z‖ ^ A + 2 ^ A) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpow_le z)) hC.le
        _ = (C * Real.exp (2 ^ A)) * Real.exp (2 ^ A * ‖z‖ ^ A) := by
            rw [Real.exp_add]; ring)
  exact hO.trans (TauCeti.isBigO_exp_mul_norm_rpow (E := Fin n → ℂ) (2 ^ A) hB)

/-! ### Polynomial shift degree-drop and cancellation lemmas -/

private lemma totalDegree_C_mul_le {n : ℕ} (r : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    (C r * P).totalDegree ≤ P.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

private lemma totalDegree_C_mul {n : ℕ} {r : ℂ} (hr : r ≠ 0) (P : MvPolynomial (Fin n) ℂ) :
    (C r * P).totalDegree = P.totalDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hr) hP, totalDegree_C, zero_add]

private lemma eq_C_of_totalDegree_eq_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hdeg : P.totalDegree = 0) : P = C (P.coeff 0) := by
  rw [P.as_sum]
  have hsupp : ∀ m ∈ P.support, m = 0 := fun m hm ↦
    Finsupp.ext fun x ↦ (totalDegree_eq_zero_iff (p := P)).mp hdeg m hm x
  by_cases h0 : (0 : Fin n →₀ ℕ) ∈ P.support
  · have hsub : P.support = {0} := Finset.Subset.antisymm
      (fun m hm ↦ Finset.mem_singleton.mpr (hsupp m hm))
      (Finset.singleton_subset_iff.mpr h0)
    simp [hsub]
  · have hemp : P.support = ∅ := Finset.eq_empty_of_forall_notMem fun m hm ↦
      h0 (hsupp m hm ▸ hm)
    simp [hemp]

private lemma totalDegree_shiftAlgEquiv_sub_lt_of_monomial {n : ℕ} (c : Fin n → ℂ)
    (d : Fin n →₀ ℕ) (r : ℂ) (hne : shiftAlgEquiv c (monomial d r) - monomial d r ≠ 0) :
    (shiftAlgEquiv c (monomial d r) - monomial d r).totalDegree < d.sum fun _ e ↦ e := by
  have hd_pos : 0 < d.sum fun _ e ↦ e := by
    by_contra hd0
    have hd_zero : d = 0 := by
      ext i
      by_cases hdi : d i = 0
      · exact hdi
      · have hi : d i ≤ d.sum fun _ e ↦ e :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hdi)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    subst hd_zero
    simp at hne
  have h_ind : ∀ (s : Finset (Fin n)),
      (∀ i ∈ s, i ∈ d.support) →
      (∏ i ∈ s, (X i + C (c i)) ^ d i - ∏ i ∈ s, X i ^ d i).totalDegree <
        ∑ i ∈ s, d i ∨
      ∏ i ∈ s, (X i + C (c i)) ^ d i - ∏ i ∈ s, X i ^ d i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact Or.inr (by simp)
    | insert i s hi ih =>
      intro hs
      have hdi_pos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (hs i (Finset.mem_insert_self i s)))
      have hfactor : ∀ (m : ℕ),
          ((X i + C (c i) : MvPolynomial (Fin n) ℂ) ^ m - X i ^ m).totalDegree < m ∨
          (X i + C (c i) : MvPolynomial (Fin n) ℂ) ^ m - X i ^ m = 0 := by
        intro m
        induction m with
        | zero => exact Or.inr (by simp)
        | succ m ihm =>
          have hdecomp : (X i + C (c i) : MvPolynomial (Fin n) ℂ) ^ (m + 1) - X i ^ (m + 1) =
              X i * ((X i + C (c i)) ^ m - X i ^ m) + C (c i) * (X i + C (c i)) ^ m := by
            rw [pow_succ', pow_succ']; ring
          by_cases hzero : (X i + C (c i) : MvPolynomial (Fin n) ℂ) ^ (m + 1) - X i ^ (m + 1) = 0
          · exact Or.inr hzero
          refine Or.inl ?_
          rw [hdecomp]
          refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
          · rcases ihm with hlt | h0
            · refine (totalDegree_mul _ _).trans_lt ?_
              rw [totalDegree_X]
              omega
            · rw [h0, mul_zero, totalDegree_zero]; omega
          · refine (totalDegree_C_mul_le _ _).trans_lt ?_
            have h1 : (X i + C (c i) : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 := by
              refine (totalDegree_add _ _).trans (max_le ?_ ?_)
              · rw [totalDegree_X]
              · simp
            exact ((totalDegree_pow _ _).trans (by nlinarith)).trans_lt (Nat.lt_succ_self m)
      have hsplit : ∏ j ∈ insert i s, (X j + C (c j)) ^ d j - ∏ j ∈ insert i s, X j ^ d j =
          ((X i + C (c i)) ^ d i - X i ^ d i) * ∏ j ∈ s, (X j + C (c j)) ^ d j +
          X i ^ d i * (∏ j ∈ s, (X j + C (c j)) ^ d j - ∏ j ∈ s, X j ^ d j) := by
        rw [Finset.prod_insert hi, Finset.prod_insert hi]; ring
      by_cases hzero_ins :
          ∏ j ∈ insert i s, (X j + C (c j)) ^ d j - ∏ j ∈ insert i s, X j ^ d j = 0
      · exact Or.inr hzero_ins
      refine Or.inl ?_
      rw [hsplit, Finset.sum_insert hi]
      have hdeg_s : (∏ j ∈ s, (X j + C (c j)) ^ d j).totalDegree ≤ ∑ j ∈ s, d j := by
        refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (totalDegree_pow _ _).trans ?_
        have h1 : (X j + C (c j) : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]) (by simp))
        nlinarith
      have hdeg_Xi : ((X i : MvPolynomial (Fin n) ℂ) ^ d i).totalDegree ≤ d i := by
        rw [totalDegree_X_pow]
      refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
      · rcases hfactor (d i) with hlt | h0
        · exact ((totalDegree_mul _ _).trans_lt (by omega))
        · rw [h0, zero_mul, totalDegree_zero]; omega
      · rcases ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) with hlt | h0
        · exact ((totalDegree_mul _ _).trans_lt (by omega))
        · rw [h0, mul_zero, totalDegree_zero]; omega
  have hprod_eq : shiftAlgEquiv c (monomial d r) - monomial d r =
      C r * (∏ i ∈ d.support, (X i + C (c i)) ^ d i - ∏ i ∈ d.support, X i ^ d i) := by
    rw [monomial_eq, map_mul, shiftAlgEquiv_C, Finsupp.prod, map_prod]
    have h1 : ∏ i ∈ d.support, shiftAlgEquiv c (X i ^ d i) =
        ∏ i ∈ d.support, (X i + C (c i)) ^ d i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, shiftAlgEquiv_X]
    rw [h1]; ring
  rcases h_ind d.support (fun _ h ↦ h) with hlt | h0
  · rw [hprod_eq]
    exact (totalDegree_C_mul_le _ _).trans_lt hlt
  · exfalso; apply hne; rw [hprod_eq, h0, mul_zero]

/-- For any `P : MvPolynomial (Fin n) ℂ` and shift `c`, if `shiftAlgEquiv c P ≠ P`, then
`(shiftAlgEquiv c P - P).totalDegree < P.totalDegree`. -/
theorem totalDegree_shiftAlgEquiv_sub_lt {n : ℕ} (c : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ)
    (hne : shiftAlgEquiv c P ≠ P) :
    (shiftAlgEquiv c P - P).totalDegree < P.totalDegree := by
  have hP_pos : 0 < P.totalDegree := by
    by_contra h0
    have hdeg0 : P.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [eq_C_of_totalDegree_eq_zero hdeg0] at hne
    exact hne (shiftAlgEquiv_C c _)
  have hsum : shiftAlgEquiv c P - P =
      ∑ d ∈ P.support, (shiftAlgEquiv c (monomial d (P.coeff d)) - monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine (totalDegree_finsetSum _ _).trans_lt ?_
  rw [Finset.sup_lt_iff hP_pos]
  refine fun d hd ↦ ?_
  by_cases hmd : shiftAlgEquiv c (monomial d (P.coeff d)) - monomial d (P.coeff d) = 0
  · rw [hmd, totalDegree_zero]; exact hP_pos
  · exact (totalDegree_shiftAlgEquiv_sub_lt_of_monomial c d (P.coeff d) hmd).trans_le
      (le_totalDegree hd)

/-- If a nonzero polynomial `P : MvPolynomial (Fin n) ℂ` satisfies
`eval (z + c) P = lam * eval z P` for all `z : Fin n → ℂ`, then `lam = 1` and `P` is
`c`-shift-invariant. -/
theorem eq_one_and_isShiftInvariant_of_forall_eval_add_eq_mul {n : ℕ} {c : Fin n → ℂ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) {lam : ℂ}
    (h : ∀ z : Fin n → ℂ, eval (z + c) P = lam * eval z P) :
    lam = 1 ∧ P.IsShiftInvariant c := by
  have hpoly : shiftAlgEquiv c P = C lam * P := MvPolynomial.funext fun z ↦ by
    rw [eval_shiftAlgEquiv, map_mul, eval_C, h z]
  by_cases hlam : lam = 1
  · subst hlam
    refine ⟨rfl, isShiftInvariant_iff.mpr ?_⟩
    simpa using hpoly
  · exfalso
    have hsub : shiftAlgEquiv c P - P = C (lam - 1) * P := by
      rw [hpoly, map_sub, map_one]; ring
    have hne : shiftAlgEquiv c P ≠ P := by
      intro heq
      have h0 : C (lam - 1) * P = 0 := by rw [← hsub, heq, sub_self]
      rcases mul_eq_zero.mp h0 with hC | hP0
      · exact hlam (sub_eq_zero.mp (C_eq_zero.mp hC))
      · exact hP hP0
    have hlt := totalDegree_shiftAlgEquiv_sub_lt c P hne
    rw [hsub, totalDegree_C_mul (sub_ne_zero.mpr hlam)] at hlt
    exact lt_irrefl _ hlt

/-- Cancellation identity for `(C α * P) * shiftAlgEquiv c Q₁ = (C β - C γ * P) * Q₁` when
`α ≠ 0`, `α + γ ≠ 0`, `P ≠ 0`, and `Q₁ ≠ 0`: forces `P = C (β / (α + γ))` and
`Q₁.IsShiftInvariant c`. -/
theorem eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq {n : ℕ} {c : Fin n → ℂ}
    {P Q₁ : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ₁ : Q₁ ≠ 0)
    {α β γ : ℂ} (hα : α ≠ 0) (hαγ : α + γ ≠ 0)
    (heq : (C α * P) * shiftAlgEquiv c Q₁ = (C β - C γ * P) * Q₁) :
    P = C (β / (α + γ)) ∧ Q₁.IsShiftInvariant c := by
  have hA_ne : C α * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hα) hP
  have hrearr : (C (α + γ) * P - C β) * Q₁ = -(C α * P) * (shiftAlgEquiv c Q₁ - Q₁) := by
    have h1 : (C (α + γ) * P - C β) * Q₁ = (C α * P) * Q₁ - (C β - C γ * P) * Q₁ := by
      rw [map_add]; ring
    rw [h1, ← heq]; ring
  have hAB_zero : C (α + γ) * P - C β = 0 := by
    by_contra hAB_ne
    have hlhs_deg : ((C (α + γ) * P - C β) * Q₁).totalDegree =
        (C (α + γ) * P - C β).totalDegree + Q₁.totalDegree :=
      totalDegree_mul_of_isDomain hAB_ne hQ₁
    by_cases hQ₁_inv : shiftAlgEquiv c Q₁ = Q₁
    · rw [hQ₁_inv, sub_self, mul_zero] at hrearr
      rcases mul_eq_zero.mp hrearr with h1 | h2
      · exact hAB_ne h1
      · exact hQ₁ h2
    · have hlt := totalDegree_shiftAlgEquiv_sub_lt c Q₁ hQ₁_inv
      have hrhs_le : (-(C α * P) * (shiftAlgEquiv c Q₁ - Q₁)).totalDegree ≤
          (C α * P).totalDegree + (shiftAlgEquiv c Q₁ - Q₁).totalDegree := by
        rw [neg_mul, totalDegree_neg]
        exact totalDegree_mul _ _
      rw [hrearr] at hlhs_deg
      rw [totalDegree_C_mul hα] at hrhs_le
      have hAB_deg : (C (α + γ) * P - C β).totalDegree = P.totalDegree := by
        by_cases hP0 : P.totalDegree = 0
        · have hP_eq_C := eq_C_of_totalDegree_eq_zero hP0
          rw [hP_eq_C, ← map_mul, ← map_sub, totalDegree_C, totalDegree_C]
        · have h1 : (C (α + γ) * P).totalDegree = P.totalDegree := totalDegree_C_mul hαγ P
          have h2 : (C β : MvPolynomial (Fin n) ℂ).totalDegree < (C (α + γ) * P).totalDegree := by
            rw [totalDegree_C, h1]; omega
          rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simpa using h2), h1]
      rw [hAB_deg] at hlhs_deg
      omega
  have hP_eq : P = C (β / (α + γ)) := by
    have h1 : C (α + γ) * P = C β := sub_eq_zero.mp hAB_zero
    calc P = C ((α + γ)⁻¹ * (α + γ)) * P := by rw [inv_mul_cancel₀ hαγ, map_one, one_mul]
      _ = C (α + γ)⁻¹ * (C (α + γ) * P) := by rw [map_mul, mul_assoc]
      _ = C (α + γ)⁻¹ * C β := by rw [h1]
      _ = C (β / (α + γ)) := by rw [← map_mul, div_eq_inv_mul]
  have hQ₁_inv : Q₁.IsShiftInvariant c := by
    rw [hAB_zero, zero_mul, eq_comm, neg_mul, neg_eq_zero] at hrearr
    rcases mul_eq_zero.mp hrearr with hA0 | hsub0
    · exact False.elim (hA_ne hA0)
    · exact isShiftInvariant_iff.mpr (sub_eq_zero.mp hsub0)
  exact ⟨hP_eq, hQ₁_inv⟩

private lemma univariate_shift_pow_deg_coeff (m : ℕ) (hm : 1 ≤ m) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ m - Polynomial.X ^ m).natDegree = m - 1 ∧
    ((Polynomial.X + 1 : Polynomial ℂ) ^ m - Polynomial.X ^ m).coeff (m - 1) = (m : ℂ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hdecomp : (Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) - Polynomial.X ^ (m + 1) =
        Polynomial.X * ((Polynomial.X + 1 : Polynomial ℂ) ^ m - Polynomial.X ^ m) +
        (Polynomial.X + 1 : Polynomial ℂ) ^ m := by
      rw [pow_succ', pow_succ']; ring
    have hmon : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).Monic :=
      (Polynomial.monic_X_add_C (1 : ℂ)).pow m
    have hmon_deg : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree = m := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have hmon_c : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).coeff m = 1 := by
      simpa [hmon_deg] using hmon.coeff_natDegree
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hcoeff_m : ((Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) - Polynomial.X ^ (m + 1)).coeff m =
        ((m + 1 : ℕ) : ℂ) := by
      conv_lhs =>
        rw [hdecomp, Polynomial.coeff_add, ← hm1, Polynomial.coeff_X_mul, hm1]
      rw [ih.2, hmon_c, Nat.cast_add, Nat.cast_one]
    have hcoeff_gt : ∀ k : ℕ, m < k →
        ((Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) - Polynomial.X ^ (m + 1)).coeff k = 0 := by
      intro k hk
      rw [hdecomp, Polynomial.coeff_add]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X + 1 : Polynomial ℂ) ^ m - Polynomial.X ^ m) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X + 1 : Polynomial ℂ) ^ m) (by omega),
        add_zero]
    have hne_coeff :
        ((Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) - Polynomial.X ^ (m + 1)).coeff m ≠ 0 := by
      rw [hcoeff_m]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hdeg :
        ((Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) - Polynomial.X ^ (m + 1)).natDegree = m :=
      le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
        (Polynomial.le_natDegree_of_ne_zero hne_coeff)
    exact ⟨by simpa using hdeg, by simpa using hcoeff_m⟩

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (j : ℕ) :
    (∑ k ∈ s, f k).coeff j = ∑ k ∈ s, (f k).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma poly_finset_sum_eval {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ k ∈ s, f k).eval t = ∑ k ∈ s, (f k).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma univariate_shift_sub_deg_coeff (q : Polynomial ℂ)
    (hne : q.comp (Polynomial.X + 1) - q ≠ 0) :
    1 ≤ q.natDegree ∧
    (q.comp (Polynomial.X + 1) - q).natDegree = q.natDegree - 1 ∧
    (q.comp (Polynomial.X + 1) - q).leadingCoeff = (q.natDegree : ℂ) * q.leadingCoeff := by
  have hsum : q.comp (Polynomial.X + 1) - q =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff k) * ((Polynomial.X + 1 : Polynomial ℂ) ^ k - Polynomial.X ^ k) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_sub_distrib, poly_finset_sum_eval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_sub]
  have hd_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    apply hne
    rw [hsum, hd0, Finset.range_one, Finset.sum_singleton]
    simp
  have hcoeff_top : (q.comp (Polynomial.X + 1) - q).coeff (q.natDegree - 1) =
      (q.natDegree : ℂ) * q.leadingCoeff := by
    rw [hsum, poly_finset_sum_coeff, Finset.sum_eq_single q.natDegree]
    · rw [Polynomial.coeff_C_mul, (univariate_shift_pow_deg_coeff q.natDegree hd_pos).2,
        Polynomial.leadingCoeff, mul_comm]
    · intro k hk hkne
      have hk_lt : k < q.natDegree := by
        have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hdeg_k := (univariate_shift_pow_deg_coeff k (Nat.one_le_iff_ne_zero.mpr hk0)).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X + 1 : Polynomial ℂ) ^ k - Polynomial.X ^ k) (by omega),
          mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hcoeff_gt : ∀ j : ℕ, q.natDegree - 1 < j → (q.comp (Polynomial.X + 1) - q).coeff j = 0 := by
    intro j hj
    rw [hsum, poly_finset_sum_coeff, Finset.sum_eq_zero]
    intro k hk
    have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hdeg_k := (univariate_shift_pow_deg_coeff k (Nat.one_le_iff_ne_zero.mpr hk0)).1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := (Polynomial.X + 1 : Polynomial ℂ) ^ k - Polynomial.X ^ k) (by omega),
        mul_zero]
  have hq_ne : q ≠ 0 := by
    intro h0; subst h0; simp at hne
  have htop_ne : (q.comp (Polynomial.X + 1) - q).coeff (q.natDegree - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have hdeg : (q.comp (Polynomial.X + 1) - q).natDegree = q.natDegree - 1 :=
    le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero htop_ne)
  refine ⟨hd_pos, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

/-- Coupled cancellation identity for two shift-polynomial equations with opposite scalar terms
`±β` and nonzero `γ`: forces `α₁ + γ ≠ 0`, `α₂ + γ ≠ 0`, constant `P`, and shift-invariance
of both `Q₁` and `Q₂`. -/
theorem eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_pair {n : ℕ} {c : Fin n → ℂ}
    {P Q₁ Q₂ : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    {α₁ α₂ β γ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (heq₁ : (C α₁ * P) * shiftAlgEquiv c Q₁ = (C β - C γ * P) * Q₁)
    (heq₂ : (C α₂ * P) * shiftAlgEquiv c Q₂ = (C (-β) - C γ * P) * Q₂) :
    α₁ + γ ≠ 0 ∧ α₂ + γ ≠ 0 ∧
      P = C (β / (α₁ + γ)) ∧ P = C (-β / (α₂ + γ)) ∧
      Q₁.IsShiftInvariant c ∧ Q₂.IsShiftInvariant c := by
  have h_imp : ∀ {α' β' : ℂ} {Q' : MvPolynomial (Fin n) ℂ},
      Q' ≠ 0 → α' ≠ 0 → β' ≠ 0 →
      (C α' * P) * shiftAlgEquiv c Q' = (C β' - C γ * P) * Q' →
      (∃ p₀ : ℂ, P = C p₀) → α' + γ ≠ 0 := by
    intro α' β' Q' hQ' hα' hβ' heq' ⟨p₀, hP_eq⟩ h0
    have hp₀ : p₀ ≠ 0 := fun h ↦ hP (by rw [hP_eq, h, map_zero])
    have hrearr : (-C β') * Q' = -(C (α' * p₀)) * (shiftAlgEquiv c Q' - Q') := by
      have h1 : (C (α' + γ) * P - C β') * Q' = -(C α' * P) * (shiftAlgEquiv c Q' - Q') := by
        have h2 : (C (α' + γ) * P - C β') * Q' = (C α' * P) * Q' - (C β' - C γ * P) * Q' := by
          rw [map_add]; ring
        rw [h2, ← heq']; ring
      rw [h0, hP_eq, map_zero, zero_mul, zero_sub, ← map_mul] at h1
      exact h1
    by_cases hinv : shiftAlgEquiv c Q' = Q'
    · rw [hinv, sub_self, mul_zero] at hrearr
      rcases mul_eq_zero.mp hrearr with hC0 | hQ0
      · exact hβ' (C_eq_zero.mp (neg_eq_zero.mp hC0))
      · exact hQ' hQ0
    · have hlt := totalDegree_shiftAlgEquiv_sub_lt c Q' hinv
      have hdeg_lhs : ((-C β') * Q').totalDegree = Q'.totalDegree := by
        rw [neg_mul, totalDegree_neg, totalDegree_C_mul hβ']
      rw [hrearr, neg_mul, totalDegree_neg,
        totalDegree_C_mul (mul_ne_zero hα' hp₀)] at hdeg_lhs
      omega
  have h_not_both : ¬ (α₁ + γ = 0 ∧ α₂ + γ = 0) := by
    rintro ⟨h1_0, h2_0⟩
    have hα₁_eq : α₁ = -γ := eq_neg_of_add_eq_zero_left h1_0
    have hα₂_eq : α₂ = -γ := eq_neg_of_add_eq_zero_left h2_0
    have hprod_ne : P * Q₁ * Q₂ ≠ 0 := mul_ne_zero (mul_ne_zero hP hQ₁) hQ₂
    have hex_z : ∃ z : Fin n → ℂ, eval z (P * Q₁ * Q₂) ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hprod_ne (MvPolynomial.funext fun z ↦ by simp [h_all z])
    obtain ⟨z, hz⟩ := hex_z
    simp only [eval_mul, mul_ne_zero_iff] at hz
    rcases hz with ⟨⟨hzP, hzQ₁⟩, hzQ₂⟩
    let p : Polynomial ℂ := mvToLine z c P
    let q₁ : Polynomial ℂ := mvToLine z c Q₁
    let q₂ : Polynomial ℂ := mvToLine z c Q₂
    have hp_ne : p ≠ 0 := fun h0 ↦
      hzP (by have := congrArg (Polynomial.eval 0) h0; simpa [p] using this)
    have hq₁_ne : q₁ ≠ 0 := fun h0 ↦
      hzQ₁ (by have := congrArg (Polynomial.eval 0) h0; simpa [q₁] using this)
    have hq₂_ne : q₂ ≠ 0 := fun h0 ↦
      hzQ₂ (by have := congrArg (Polynomial.eval 0) h0; simpa [q₂] using this)
    have hshift_line : ∀ Q : MvPolynomial (Fin n) ℂ,
        mvToLine z c (shiftAlgEquiv c Q) = (mvToLine z c Q).comp (Polynomial.X + 1) := by
      intro Q
      refine Polynomial.funext fun t ↦ ?_
      simp only [eval_mvToLine, eval_shiftAlgEquiv, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      congr 2; ext i; dsimp; ring
    have hline₁ : Polynomial.C (-γ) * p * (q₁.comp (Polynomial.X + 1) - q₁) =
        Polynomial.C β * q₁ := by
      have h1 : mvToLine z c ((C α₁ * P) * (shiftAlgEquiv c Q₁ - Q₁)) =
          mvToLine z c (C β * Q₁) := by
        congr 1
        calc (C α₁ * P) * (shiftAlgEquiv c Q₁ - Q₁)
            = (C α₁ * P) * shiftAlgEquiv c Q₁ - (C α₁ * P) * Q₁ := by ring
          _ = (C β - C γ * P) * Q₁ - (C (-γ) * P) * Q₁ := by rw [heq₁, hα₁_eq]
          _ = C β * Q₁ := by rw [map_neg]; ring
      simpa [p, q₁, hα₁_eq, hshift_line] using h1
    have hline₂ : Polynomial.C (-γ) * p * (q₂.comp (Polynomial.X + 1) - q₂) =
        Polynomial.C (-β) * q₂ := by
      have h2 : mvToLine z c ((C α₂ * P) * (shiftAlgEquiv c Q₂ - Q₂)) =
          mvToLine z c (C (-β) * Q₂) := by
        congr 1
        calc (C α₂ * P) * (shiftAlgEquiv c Q₂ - Q₂)
            = (C α₂ * P) * shiftAlgEquiv c Q₂ - (C α₂ * P) * Q₂ := by ring
          _ = (C (-β) - C γ * P) * Q₂ - (C (-γ) * P) * Q₂ := by rw [heq₂, hα₂_eq]
          _ = C (-β) * Q₂ := by
              have hCγ : (C (-γ) : MvPolynomial (Fin n) ℂ) = -C γ := map_neg C γ
              rw [hCγ]; ring
      simpa [p, q₂, hα₂_eq, hshift_line] using h2
    have hΔ₁_ne : q₁.comp (Polynomial.X + 1) - q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hline₁
      rcases mul_eq_zero.mp hline₁.symm with hC0 | hq0
      · exact hβ (Polynomial.C_eq_zero.mp hC0)
      · exact hq₁_ne hq0
    have hΔ₂_ne : q₂.comp (Polynomial.X + 1) - q₂ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hline₂
      rcases mul_eq_zero.mp hline₂.symm with hC0 | hq0
      · exact neg_ne_zero.mpr hβ (Polynomial.C_eq_zero.mp hC0)
      · exact hq₂_ne hq0
    obtain ⟨hd₁_pos, _, hlc₁⟩ := univariate_shift_sub_deg_coeff q₁ hΔ₁_ne
    obtain ⟨hd₂_pos, _, hlc₂⟩ := univariate_shift_sub_deg_coeff q₂ hΔ₂_ne
    have hlead₁ : (-γ) * p.leadingCoeff * ((q₁.natDegree : ℂ) * q₁.leadingCoeff) =
        β * q₁.leadingCoeff := by
      have h := congrArg Polynomial.leadingCoeff hline₁
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hlc₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h
      exact h
    have hlead₂ : (-γ) * p.leadingCoeff * ((q₂.natDegree : ℂ) * q₂.leadingCoeff) =
        (-β) * q₂.leadingCoeff := by
      have h := congrArg Polynomial.leadingCoeff hline₂
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hlc₂, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h
      exact h
    have hsc₁ : (-γ) * p.leadingCoeff * (q₁.natDegree : ℂ) = β :=
      mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne) (by linear_combination hlead₁)
    have hsc₂ : (-γ) * p.leadingCoeff * (q₂.natDegree : ℂ) = -β :=
      mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₂_ne) (by linear_combination hlead₂)
    have hsum_sc : (-γ) * p.leadingCoeff * ((q₁.natDegree + q₂.natDegree : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add]; linear_combination hsc₁ + hsc₂
    rcases mul_eq_zero.mp hsum_sc with h1 | h2
    · rcases mul_eq_zero.mp h1 with hγ0 | hp0
      · exact hγ (neg_eq_zero.mp hγ0)
      · exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne hp0
    · exact Nat.cast_ne_zero.mpr (by omega) h2
  have hαγ₁ : α₁ + γ ≠ 0 := by
    by_cases h1 : α₁ + γ = 0
    · have h2 : α₂ + γ ≠ 0 := fun h2 ↦ h_not_both ⟨h1, h2⟩
      obtain ⟨hP_eq2, _⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
        hP hQ₂ hα₂ h2 heq₂
      exact h_imp hQ₁ hα₁ hβ heq₁ ⟨_, hP_eq2⟩
    · exact h1
  have hαγ₂ : α₂ + γ ≠ 0 := by
    obtain ⟨hP_eq1, _⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
      hP hQ₁ hα₁ hαγ₁ heq₁
    exact h_imp hQ₂ hα₂ (neg_ne_zero.mpr hβ) heq₂ ⟨_, hP_eq1⟩
  obtain ⟨hP_eq1, hQ₁_inv⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
    hP hQ₁ hα₁ hαγ₁ heq₁
  obtain ⟨hP_eq2, hQ₂_inv⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
    hP hQ₂ hα₂ hαγ₂ heq₂
  exact ⟨hαγ₁, hαγ₂, hP_eq1, hP_eq2, hQ₁_inv, hQ₂_inv⟩

/-- Multivariate polynomial evaluation is complex-differentiable everywhere on `Fin n → ℂ`. -/
theorem differentiable_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (C a)) = fun _ ↦ a :=
      funext fun _ ↦ eval_C a
    rw [h]
    exact differentiable_const a
  | add P Q hP hQ =>
    have h : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (P + Q)) =
        fun z ↦ MvPolynomial.eval z P + MvPolynomial.eval z Q :=
      funext fun z ↦ map_add _ _ _
    rw [h]
    exact hP.add hQ
  | mul_X P i hP =>
    have h : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (P * X i)) =
        fun z ↦ MvPolynomial.eval z P * z i :=
      funext fun z ↦ by simp
    rw [h]
    exact hP.mul (differentiable_apply i)

/-- Partial differentiation strictly decreases `totalDegree` whenever `pderiv i P ≠ 0`. -/
theorem totalDegree_pderiv_lt {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℂ)
    (hne : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hP_pos : 0 < P.totalDegree := by
    by_contra h0
    have hd0 : P.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [eq_C_of_totalDegree_eq_zero hd0, pderiv_C] at hne
    exact hne rfl
  have hsum : pderiv i P = ∑ d ∈ P.support, pderiv i (monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum]
  refine (totalDegree_finsetSum _ _).trans_lt ?_
  rw [Finset.sup_lt_iff hP_pos]
  intro d hd
  by_cases hdi : d i = 0
  · rw [pderiv_monomial, hdi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact hP_pos
  · rw [pderiv_monomial]
    refine (totalDegree_monomial_le (d - Finsupp.single i 1) _).trans_lt ?_
    have hsub_sum : ((d - Finsupp.single i 1).sum fun _ ↦ id) + 1 = d.sum fun _ ↦ id := by
      have h1 : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hdi))
      conv_rhs => rw [← h1]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
    have hlt_d : ((d - Finsupp.single i 1).sum fun _ ↦ id) < d.sum fun _ ↦ id := by omega
    exact hlt_d.trans_le (le_totalDegree hd)

/-- When `Q ≠ 0` and `pderiv i h ≠ 0`, `pderiv i Q + Q * pderiv i h` is nonzero with total degree
`Q.totalDegree + (pderiv i h).totalDegree`. -/
theorem totalDegree_pderiv_add_mul_eq {n : ℕ} (i : Fin n) {Q h : MvPolynomial (Fin n) ℂ}
    (hQ : Q ≠ 0) (hh : pderiv i h ≠ 0) :
    pderiv i Q + Q * pderiv i h ≠ 0 ∧
      (pderiv i Q + Q * pderiv i h).totalDegree = Q.totalDegree + (pderiv i h).totalDegree := by
  have hmul_ne : Q * pderiv i h ≠ 0 := mul_ne_zero hQ hh
  have hmul_deg : (Q * pderiv i h).totalDegree = Q.totalDegree + (pderiv i h).totalDegree :=
    totalDegree_mul_of_isDomain hQ hh
  by_cases hdQ : pderiv i Q = 0
  · simp [hdQ, hmul_ne, hmul_deg]
  · have hlt : (pderiv i Q).totalDegree < (Q * pderiv i h).totalDegree := by
      rw [hmul_deg]
      have hltQ := totalDegree_pderiv_lt i Q hdQ
      omega
    have hdeg := totalDegree_add_eq_right_of_totalDegree_lt hlt
    rw [hmul_deg] at hdeg
    refine ⟨fun h0 ↦ ?_, hdeg⟩
    rw [h0, totalDegree_zero] at hdeg
    omega

/-- In dimension `1` (`Fin 1 → ℂ`), any polynomial invariant under a nonzero shift `c` is
constant. -/
theorem isShiftInvariant_fin_one_eq_C {c : Fin 1 → ℂ} (hc : c ≠ 0)
    {H : MvPolynomial (Fin 1) ℂ} (hH : H.IsShiftInvariant c) :
    ∃ c₀ : ℂ, H = C c₀ := by
  have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun j ↦ by fin_cases j; exact h0)
  refine ⟨eval 0 H, MvPolynomial.funext fun z ↦ ?_⟩
  have hnat : ∀ m : ℕ, (mvToLine (0 : Fin 1 → ℂ) c H).eval (m : ℂ) = eval 0 H := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [eval_mvToLine] at ih ⊢
      have hstep : (0 : Fin 1 → ℂ) + ((m + 1 : ℕ) : ℂ) • c =
          ((0 : Fin 1 → ℂ) + (m : ℂ) • c) + c := by
        ext j; simp [add_smul]
      rw [hstep, isShiftInvariant_iff_forall_eval.mp hH, ih]
  have hpoly_const : mvToLine (0 : Fin 1 → ℂ) c H = Polynomial.C (eval 0 H) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    exact hnat m
  have hz_eq : z = (0 : Fin 1 → ℂ) + (z 0 / c 0) • c := by
    ext j; fin_cases j; simp [div_mul_cancel₀ _ hc0]
  rw [hz_eq, ← eval_mvToLine, hpoly_const, Polynomial.eval_C, eval_C]

end Papers.arxiv_2307_05549
