module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v1), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09616.Defs
public import PaperLib.Optimization.Combinatorial.DRSubmodular
public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Lyapunov Framework and Table 3 Parameter Functions

Section 4 (Subsection 4.1 and Subsection 4.2 setup) of `arXiv:2307.09616v1` (*Continuous
Non-monotone DR-submodular Maximization with Down-closed Convex Constraint*), formalizing
partition join lower bounds, the continuous-time Lyapunov framework, Lemma 16, the Eq. (27)
Bernoulli-expectation counterexample, Grönwall coordinate bounds, trajectory feasibility, Table 3
parameter functions, and the Eq. (34) `0.385` univariate approximation ratio bound under standard
Lean axioms. Variational optimality and continuous-time Algorithm 1 guarantees are completed in
`ContinuousAlgorithm.lean`.

## Source correspondence

- `sample.tex`, Section `\label{section 4}`, Lemma `\label{lemma 14}`, Eq. (19) (lines 493--527):
  `coordSupNorm` (`_nonneg`, `_le_one`, `le_coordSupNorm_of_mem`, `_le_iff`,
  `_eq_sup'_of_nonneg`), `partition_sup_lower_bound`, `partition_sup_lower_bound_norm`.
- `sample.tex`, Subsection `\label{subsection 4.1}`, Eqs. (20)--(23) (`\label{lyapunov}`,
  `\label{eq:up-bound}`, `\label{approximation ratio}`, `\label{variation problem in lyapunov}`,
  lines 529--590): `lyapunovFn`, `lyapunov_approx_of_le`, `lyapunov_approx_of_le_nonneg`,
  `hasDerivAt_lyapunovFn`, `lyapunovFn_deriv_nonneg`, `lyapunovFn_monotoneOn`.
- `sample.tex`, Subsection 4.2, Eqs. (24)--(28) (`\label{eq:pi}`, Lemma `\label{lemma 16}`,
  `\label{variation problem bound}`, `\label{ upper bound of x^*}`, `\label{eq:para}`,
  lines 604--694): `partition_upper_bound_of_lt_one`, `piControlVec`,
  `aided_sup_inf_lower_bound`, `piControlVec_inf_sup_charVec_of_eq_one`,
  `aided_sup_inf_lower_bound_of_piAc_eq_one`,
  `exists_counterexample_bernoulli_sup_gt_lattice_sup`, `coord_ode_le_one_sub_exp_neg_integral`,
  `coord_ode_le_one_sub_exp_neg_integral_piecewise`, `trajectory_one_mem_of_deriv_mem`,
  `trajectory_mem_of_piecewise_deriv_mem`.
- `sample.tex`, Subsection 4.2, Eq. (33) (`\label{pi1}`), Table `\label{Parameter Function in
  Lyapunov Function}`, Eq. (34) (lines 731--761): `thresholdPiA`, `table3_a`, `table3_h`,
  `table3_d`, `table3_p`, `table3_q`, `table3_r`, `table3_thetaA`, `table3_thetaAc`,
  `hasDerivAt_table3_d`, `hasDerivAt_table3_h`, `table3_d_mul_p_eq_deriv_a`,
  `table3_d_mul_r_eq_deriv_h`, `aidedApproxRatio`, `three_sub_mul_exp_sub_three_nonneg`,
  `aidedApproxRatio_denom_pos`, `aidedApproxRatio_num_nonneg`,
  `aidedApproxRatio_gt_0385_on_Icc`, `aidedApproxRatio_ge_0385_on_Icc`,
  `aidedApproxRatio_0372_gt_0385`.

## Formalization notes

In Eq. (27) (`\label{ upper bound of x^*}`, `sample.tex`, lines 661--663), taking expectation over
$A \sim \mathrm{Bern}(\mathbf{y})$ via Lemma `\label{lemma 5}` bounds
$\mathbb{E}_A[F((\mathbf{x}^* \wedge \pi(t)) \vee \mathbf{1}_A)]$ and
$\mathbb{E}_A[F(\mathbf{x}^* \wedge \mathbf{1}_A)]$ by the multilinear Hadamard combinations
$F((\mathbf{x}^* \wedge \pi(t)) + \mathbf{y} \odot (\mathbf{1} - (\mathbf{x}^* \wedge \pi(t))))$
and $F(\mathbf{y} \odot \mathbf{x}^*)$, rather than the lattice expressions
$F((\mathbf{x}^* \wedge \pi(t)) \vee \mathbf{y})$ and $F(\mathbf{x}^* \wedge \mathbf{y})$
(`exists_counterexample_bernoulli_sup_gt_lattice_sup`). Combining those Hadamard expressions via
`stationary_ge_weighted_hadamard` yields the exact downstream bound on $F(\mathbf{y})$ in
Eq. (27), Table 3, and the $0.385$ approximation guarantee in `ContinuousAlgorithm.lean`.
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators Topology

/-! ### Coordinate sup-norms and partition join lower bounds -/

/-- Restricted coordinate sup-norm `‖coordRestrict A x‖` on `Fin n → ℝ`, equal to `0` on `A = ∅`
and `max_{i ∈ A} |x i|` on nonempty `A`. -/
noncomputable def coordSupNorm {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ‖coordRestrict A x‖
/-- Unfolding equation for `coordSupNorm`. -/
theorem coordSupNorm_def {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) :
    coordSupNorm A x = ‖coordRestrict A x‖ := by rfl
/-- `coordSupNorm` is nonnegative for every subset `A` and vector `x`. -/
theorem coordSupNorm_nonneg {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) :
    0 ≤ coordSupNorm A x := norm_nonneg _
/-- `coordSupNorm` vanishes on the empty coordinate set. -/
@[simp] theorem coordSupNorm_empty {n : ℕ} (x : Fin n → ℝ) :
    coordSupNorm (∅ : Finset (Fin n)) x = 0 := by simp [coordSupNorm_def]
/-- `coordSupNorm` vanishes on the zero vector. -/
@[simp] theorem coordSupNorm_zero {n : ℕ} (A : Finset (Fin n)) :
    coordSupNorm A (0 : Fin n → ℝ) = 0 := by simp [coordSupNorm_def]
/-- For a nonnegative vector `0 ≤ x`, every coordinate `i ∈ A` is bounded above by
`coordSupNorm A x`. -/
theorem le_coordSupNorm_of_mem {n : ℕ} {A : Finset (Fin n)} {x : Fin n → ℝ} (hx : 0 ≤ x)
    {i : Fin n} (hi : i ∈ A) : x i ≤ coordSupNorm A x := by
  have hle := norm_le_pi_norm (coordRestrict A x) i
  rwa [coordRestrict_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    Real.norm_eq_abs, abs_of_nonneg (hx i)] at hle
/-- For `0 ≤ x` and `0 ≤ r`, `coordSupNorm A x ≤ r` holds iff `x i ≤ r` for all `i ∈ A`. -/
theorem coordSupNorm_le_iff {n : ℕ} {A : Finset (Fin n)} {x : Fin n → ℝ} (hx : 0 ≤ x)
    {r : ℝ} (hr : 0 ≤ r) : coordSupNorm A x ≤ r ↔ ∀ i ∈ A, x i ≤ r := by
  rw [coordSupNorm_def, pi_norm_le_iff_of_nonneg hr]; refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i; rwa [coordRestrict_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hi h',
      Real.norm_eq_abs, abs_of_nonneg (hx i)] at hi'
  · simp only [coordRestrict_apply]; split_ifs with hi
    · rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]; exact h i hi
    · simpa using hr
/-- Every vector `x ∈ unitCube n` has `coordSupNorm A x ≤ 1`. -/
theorem coordSupNorm_le_one {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    coordSupNorm A x ≤ 1 := (coordSupNorm_le_iff (mem_unitCube_iff.mp hx).1 zero_le_one).mpr
  fun i _ ↦ (mem_unitCube_iff.mp hx).2 i
/-- On a nonempty set `A` and `0 ≤ x`, `coordSupNorm A x` equals `A.sup' hA x`. -/
theorem coordSupNorm_eq_sup'_of_nonneg {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    {x : Fin n → ℝ} (hx : 0 ≤ x) : coordSupNorm A x = A.sup' hA x := by
  obtain ⟨i₀, hi₀⟩ := hA; exact le_antisymm
    ((coordSupNorm_le_iff hx ((hx i₀).trans (Finset.le_sup' x hi₀))).mpr fun _ hi ↦
      Finset.le_sup' x hi) (Finset.sup'_le ⟨i₀, hi₀⟩ x fun _ hi ↦ le_coordSupNorm_of_mem hx hi)

/-- General upper-bound form of the partition join lower bound: for continuous nonnegative
DR-submodular `F` on `unitCube n`, `x, z ∈ unitCube n`, and `0 ≤ θA ≤ θAc ≤ 1` bounding `x` on
`A` and `Aᶜ`, `(1 - θA) * F z - (θAc - θA) * F (z ⊔ charVec A) ≤ F (x ⊔ z)`. -/
theorem partition_sup_lower_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {x z : Fin n → ℝ} (hx : x ∈ unitCube n)
    (hz : z ∈ unitCube n) (A : Finset (Fin n)) {θA θAc : ℝ} (hθA0 : 0 ≤ θA) (hθ : θA ≤ θAc)
    (hθAc1 : θAc ≤ 1) (hA : ∀ i ∈ A, x i ≤ θA) (hAc : ∀ i ∈ Aᶜ, x i ≤ θAc) :
    (1 - θA) * F z - (θAc - θA) * F (z ⊔ charVec A) ≤ F (x ⊔ z) := by
  classical
  have hx' := mem_unitCube_iff.mp hx; have hz' := mem_unitCube_iff.mp hz
  have hx_le_Ac : ∀ i, x i ≤ θAc := fun i ↦
    if hi : i ∈ A then (hA i hi).trans hθ else hAc i (Finset.mem_compl.mpr hi)
  by_cases hθAc0 : θAc = 0
  · have hx_eq : x = 0 := funext fun i ↦ le_antisymm ((hx_le_Ac i).trans_eq hθAc0) (hx'.1 i)
    rw [hθAc0, le_antisymm (hθ.trans_eq hθAc0) hθA0, hx_eq, sup_eq_right.mpr hz'.1]; ring_nf; rfl
  have hθAc_pos : 0 < θAc := lt_of_le_of_ne (hθA0.trans hθ) (Ne.symm hθAc0)
  let d : Fin n → ℝ := θAc⁻¹ • (x ⊔ z - z); let q : Fin n → ℝ := z + d
  have hd_nonneg : 0 ≤ d := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hθAc_pos.le) (sub_nonneg.mpr le_sup_right)
  have hzq : z ≤ q := fun i ↦ le_add_of_nonneg_right (hd_nonneg i)
  have hmul_id : ∀ i, θAc * (z i + θAc⁻¹ * (x i - z i)) = x i - (1 - θAc) * z i := fun i ↦ by
    field_simp [hθAc_pos.ne']; ring
  have hq_cube : q ∈ unitCube n := (mem_unitCube_iff).mpr ⟨hz'.1.trans hzq, fun i ↦ by
    simp only [q, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.sup_apply, smul_eq_mul]
    by_cases hle : x i ≤ z i
    · rw [max_eq_right hle, sub_self, mul_zero, add_zero]; exact hz'.2 i
    · rw [max_eq_left (le_of_not_ge hle)]; refine le_of_mul_le_mul_left ?_ hθAc_pos
      change θAc * (z i + θAc⁻¹ * (x i - z i)) ≤ θAc * 1; rw [hmul_id]
      linarith [mul_nonneg (sub_nonneg.mpr hθAc1) (hz'.1 i), hx_le_Ac i]⟩
  have hq' := mem_unitCube_iff.mp hq_cube
  have hq_le_on_A : ∀ i ∈ A, z i < x i → q i ≤ θA / θAc := fun i hi hlt ↦ by
    simp only [q, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.sup_apply, smul_eq_mul,
      max_eq_left hlt.le]; rw [le_div_iff₀ hθAc_pos, mul_comm, hmul_id]
    linarith [mul_nonneg (sub_nonneg.mpr hθAc1) (hz'.1 i), hA i hi]
  have hcomb : z + θAc • d = x ⊔ z := funext fun i ↦ by
    simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hθAc_pos.ne']; ring
  have hstep1 : (1 - θAc) * F z + θAc * F q ≤ F (x ⊔ z) := by
    simpa [hcomb] using (hf.mono (by rw [unitCube_def])).le_add_mul_of_mem_Icc
      (by rwa [← unitCube_def]) hz' hd_nonneg hq' ⟨hθAc_pos.le, hθAc1⟩
  let B₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ z i < x i ∧ q i ≤ θA / θAc
  let r : Fin n → ℝ := fun i ↦ if z i < x i ∧ θA / θAc < q i then q i else z i
  have hr' : r ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [r]; split_ifs <;> [exact hq'.1 i; exact hz'.1 i],
     fun i ↦ by dsimp only [r]; split_ifs <;> [exact hq'.2 i; exact hz'.2 i]⟩
  have hsr : coordRestrict B₂ q ⊔ r = q := funext fun i ↦ by
    simp only [r, B₂, Pi.sup_apply, coordRestrict_apply, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hlt : z i < x i
    · by_cases hle : q i ≤ θA / θAc
      · simp only [hlt, hle, not_lt.mpr hle, and_self, ↓reduceIte, and_false, sup_eq_left]
        exact hzq i
      · simp only [hlt, hle, not_le.mp hle, and_false, ↓reduceIte, and_self, sup_eq_right]
        exact hq'.1 i
    · have hz_eq : q i = z i := by simp [q, d, max_eq_right (not_lt.mp hlt)]
      simp only [hlt, hz_eq, false_and, ↓reduceIte, sup_eq_right]; exact hz'.1 i
  have hstep2 : (1 - θA / θAc) * F r ≤ F q := by
    rw [← hsr]; refine drSubmodular_sup_ge_one_sub_mul_unitCube hf hcont hnonneg
      (coordRestrict_mem_unitCube B₂ hq_cube) ((mem_unitCube_iff).mpr hr')
      (div_nonneg hθA0 hθAc_pos.le) fun i ↦ ?_
    simp only [B₂, coordRestrict_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi <;> [exact hi.2; exact div_nonneg hθA0 hθAc_pos.le]
  have hzA' : z ⊔ charVec A ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨hz'.1.trans le_sup_left, sup_le hz'.2 (mem_unitCube_iff.mp (charVec_mem_unitCube A)).2⟩
  have hr_inf : r ⊓ (z ⊔ charVec A) = z := funext fun i ↦ by
    simp only [r, Pi.inf_apply, Pi.sup_apply, charVec_apply]; by_cases hi : i ∈ A
    · simp [hi, show ¬ (z i < x i ∧ θA / θAc < q i) from fun h ↦
        (not_le_of_gt h.2) (hq_le_on_A i hi h.1)]
    · have hz0 : 0 ≤ z i := hz'.1 i; simp only [hi, ↓reduceIte, max_eq_left hz0]
      split_ifs <;> [exact min_eq_right (hzq i); exact min_self (z i)]
  have hsub := (hf.mono (by rw [unitCube_def])).isSubmodularOn_Icc.apply hr' hzA'
  rw [hr_inf] at hsub
  have hstep3 : F z - F (z ⊔ charVec A) ≤ F r := by
    linarith [hnonneg _ ((mem_unitCube_iff).mpr ⟨hr'.1.trans le_sup_left, sup_le hr'.2 hzA'.2⟩)]
  have hmul2 : (θAc - θA) * F r ≤ θAc * F q := by
    simpa only [← mul_assoc, show θAc * (1 - θA / θAc) = θAc - θA by field_simp [hθAc_pos.ne']]
      using mul_le_mul_of_nonneg_left hstep2 hθAc_pos.le
  linarith [mul_le_mul_of_nonneg_left hstep3 (sub_nonneg.mpr hθ)]

/-- Norm form of the partition join lower bound: when `coordSupNorm A x ≤ coordSupNorm Aᶜ x` for
`x, z ∈ unitCube n`, `(1 - coordSupNorm A x) * F z - (coordSupNorm Aᶜ x - coordSupNorm A x) *
F (z ⊔ charVec A) ≤ F (x ⊔ z)`. -/
theorem partition_sup_lower_bound_norm {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {x z : Fin n → ℝ} (hx : x ∈ unitCube n)
    (hz : z ∈ unitCube n) (A : Finset (Fin n)) (hnorm : coordSupNorm A x ≤ coordSupNorm Aᶜ x) :
    (1 - coordSupNorm A x) * F z - (coordSupNorm Aᶜ x - coordSupNorm A x) * F (z ⊔ charVec A) ≤
      F (x ⊔ z) :=
  partition_sup_lower_bound hf hcont hnonneg hx hz A (coordSupNorm_nonneg A x) hnorm
    (coordSupNorm_le_one Aᶜ hx) (fun _ hi ↦ le_coordSupNorm_of_mem (mem_unitCube_iff.mp hx).1 hi)
    (fun _ hi ↦ le_coordSupNorm_of_mem (mem_unitCube_iff.mp hx).1 hi)

/-- First-order upper bound on `F gz` derived from `partition_sup_lower_bound` when `θA < 1` and
`F` is differentiable at `x`. -/
theorem partition_upper_bound_of_lt_one {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {x gz : Fin n → ℝ} (hx : x ∈ unitCube n)
    (hgz : gz ∈ unitCube n) (hdiff : DifferentiableAt ℝ F x) (A : Finset (Fin n)) {θA θAc : ℝ}
    (hθA0 : 0 ≤ θA) (hθ : θA ≤ θAc) (hθAc1 : θAc ≤ 1) (hθA1 : θA < 1)
    (hA : ∀ i ∈ A, x i ≤ θA) (hAc : ∀ i ∈ Aᶜ, x i ≤ θAc) :
    F gz ≤ (F x + dotProduct (gradVec F x) (x ⊔ gz - x) +
      (θAc - θA) * F (gz ⊔ charVec A)) / (1 - θA) := by
  have hx' := mem_unitCube_iff.mp hx; have hgz' := mem_unitCube_iff.mp hgz
  have hlow := partition_sup_lower_bound hf hcont hnonneg hx hgz A hθA0 hθ hθAc1 hA hAc
  have htan := drSubmodular_sub_le_dotProduct_gradVec_of_le (hf.mono (by rw [unitCube_def]))
    (hcont.mono (by rw [unitCube_def])) hx' ⟨hx'.1.trans le_sup_left, sup_le hx'.2 hgz'.2⟩
    le_sup_left hdiff; rw [le_div_iff₀ (sub_pos.mpr hθA1)]; linarith

/-! ### Continuous-time Lyapunov function and ODE monotonicity -/

/-- Parametric continuous-time Lyapunov function
`E(t) = a(t) F(x(t)) + h(t) F(y) - d(t) F(xStar)`. -/
def lyapunovFn {n : ℕ} (a h d : ℝ → ℝ) (F : (Fin n → ℝ) → ℝ) (y xStar : Fin n → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t : ℝ) : ℝ := a t * F (x t) + h t * F y - d t * F xStar
/-- Unfolding equation for `lyapunovFn`. -/
theorem lyapunovFn_def {n : ℕ} (a h d : ℝ → ℝ) (F : (Fin n → ℝ) → ℝ) (y xStar : Fin n → ℝ)
    (x : ℝ → (Fin n → ℝ)) :
    lyapunovFn a h d F y xStar x = fun t ↦ a t * F (x t) + h t * F y - d t * F xStar := by rfl
/-- Evaluation formula for `lyapunovFn`. -/
@[simp] theorem lyapunovFn_apply {n : ℕ} (a h d : ℝ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (y xStar : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    lyapunovFn a h d F y xStar x t = a t * F (x t) + h t * F y - d t * F xStar := by rfl
/-- Monotonicity `E(0) ≤ E(t)` of `lyapunovFn` implies the convex-combination approximation
bound between `F (x t)` and `F y` when `0 < a t + h t - h 0`. -/
theorem lyapunov_approx_of_le {n : ℕ} {a h d : ℝ → ℝ} {F : (Fin n → ℝ) → ℝ}
    {y xStar : Fin n → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hle : lyapunovFn a h d F y xStar x 0 ≤ lyapunovFn a h d F y xStar x t)
    (hden : 0 < a t + h t - h 0) :
    (d t - d 0) / (a t + h t - h 0) * F xStar + a 0 / (a t + h t - h 0) * F (x 0) ≤
      a t / (a t + h t - h 0) * F (x t) + (h t - h 0) / (a t + h t - h 0) * F y := by
  simp only [lyapunovFn_apply] at hle
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hden.le
/-- Dropping the initial term `(a 0 / (a t + h t - h 0)) * F (x 0)` when `0 ≤ a 0` and
`0 ≤ F (x 0)`. -/
theorem lyapunov_approx_of_le_nonneg {n : ℕ} {a h d : ℝ → ℝ} {F : (Fin n → ℝ) → ℝ}
    {y xStar : Fin n → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hle : lyapunovFn a h d F y xStar x 0 ≤ lyapunovFn a h d F y xStar x t)
    (hden : 0 < a t + h t - h 0) (ha0 : 0 ≤ a 0) (hx0 : 0 ≤ F (x 0)) :
    (d t - d 0) / (a t + h t - h 0) * F xStar ≤
      a t / (a t + h t - h 0) * F (x t) + (h t - h 0) / (a t + h t - h 0) * F y := by
  linarith [lyapunov_approx_of_le hle hden, mul_nonneg (div_nonneg ha0 hden.le) hx0]
private lemma hasDerivAt_comp_gradVec {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x : ℝ → (Fin n → ℝ)}
    {x' : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) (hF : DifferentiableAt ℝ F (x t)) :
    HasDerivAt (fun s ↦ F (x s)) (dotProduct (gradVec F (x t)) x') t := by
  rw [dotProduct_gradVec_eq_fderiv]; exact hF.hasFDerivAt.comp_hasDerivAt t hx
/-- Chain-rule derivative formula for `lyapunovFn`. -/
theorem hasDerivAt_lyapunovFn {n : ℕ} {a h d : ℝ → ℝ} {a' h' d' : ℝ} {F : (Fin n → ℝ) → ℝ}
    {y xStar : Fin n → ℝ} {x : ℝ → (Fin n → ℝ)} {x' : Fin n → ℝ} {t : ℝ} (ha : HasDerivAt a a' t)
    (hh : HasDerivAt h h' t) (hd : HasDerivAt d d' t) (hx : HasDerivAt x x' t)
    (hF : DifferentiableAt ℝ F (x t)) : HasDerivAt (lyapunovFn a h d F y xStar x)
      (a' * F (x t) + a t * dotProduct (gradVec F (x t)) x' + h' * F y - d' * F xStar) t := by
  rw [lyapunovFn_def]; exact ((ha.mul (hasDerivAt_comp_gradVec hx hF)).add
    (hh.mul_const (F y))).sub (hd.mul_const (F xStar))
/-- Sufficient ODE conditions ensuring nonnegativity of the instantaneous derivative of
`lyapunovFn`. -/
theorem lyapunovFn_deriv_nonneg {n : ℕ} {a : ℝ → ℝ} {a' h' d' p q r : ℝ}
    {F : (Fin n → ℝ) → ℝ} {y xStar : Fin n → ℝ} {x : ℝ → (Fin n → ℝ)} {x' v : Fin n → ℝ} {t : ℝ}
    (hup : F xStar ≤ p * F (x t) + q * dotProduct (gradVec F (x t)) v + r * F y)
    (hd' : 0 ≤ d') (hFx : 0 ≤ F (x t)) (hFy : 0 ≤ F y) (hp : d' * p ≤ a') (hr : d' * r ≤ h')
    (hv : a t • x' = (d' * q) • v) :
    0 ≤ a' * F (x t) + a t * dotProduct (gradVec F (x t)) x' + h' * F y - d' * F xStar := by
  have hvel : a t * dotProduct (gradVec F (x t)) x' =
      d' * q * dotProduct (gradVec F (x t)) v := by
    rw [← smul_eq_mul, ← dotProduct_smul, hv, dotProduct_smul, smul_eq_mul]
  have hd_up := mul_le_mul_of_nonneg_left hup hd'
  linarith [mul_nonneg (sub_nonneg.mpr hp) hFx, mul_nonneg (sub_nonneg.mpr hr) hFy]
/-- Interval monotonicity of `lyapunovFn` on a convex time domain `D ⊆ ℝ` when the sufficient ODE
conditions hold at every interior point of `D`. -/
theorem lyapunovFn_monotoneOn {n : ℕ} {D : Set ℝ} (hD : Convex ℝ D)
    {a h d a' h' d' p q r : ℝ → ℝ} {F : (Fin n → ℝ) → ℝ} {y xStar : Fin n → ℝ}
    {x x' v : ℝ → (Fin n → ℝ)} (hcont : ContinuousOn (lyapunovFn a h d F y xStar x) D)
    (ha : ∀ t ∈ interior D, HasDerivAt a (a' t) t) (hh : ∀ t ∈ interior D, HasDerivAt h (h' t) t)
    (hd : ∀ t ∈ interior D, HasDerivAt d (d' t) t) (hx : ∀ t ∈ interior D, HasDerivAt x (x' t) t)
    (hF : ∀ t ∈ interior D, DifferentiableAt ℝ F (x t)) (hup : ∀ t ∈ interior D,
      F xStar ≤ p t * F (x t) + q t * dotProduct (gradVec F (x t)) (v t) + r t * F y)
    (hd'_nonneg : ∀ t ∈ interior D, 0 ≤ d' t) (hFx : ∀ t ∈ interior D, 0 ≤ F (x t))
    (hFy : 0 ≤ F y) (hp : ∀ t ∈ interior D, d' t * p t ≤ a' t)
    (hr : ∀ t ∈ interior D, d' t * r t ≤ h' t)
    (hv : ∀ t ∈ interior D, a t • x' t = (d' t * q t) • v t) :
    MonotoneOn (lyapunovFn a h d F y xStar x) D := by
  have hderiv : ∀ t ∈ interior D, HasDerivAt (lyapunovFn a h d F y xStar x)
      (a' t * F (x t) + a t * dotProduct (gradVec F (x t)) (x' t) + h' t * F y - d' t * F xStar)
      t := fun t ht ↦ hasDerivAt_lyapunovFn (ha t ht) (hh t ht) (hd t ht) (hx t ht) (hF t ht)
  refine monotoneOn_of_deriv_nonneg hD hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hderiv t ht).deriv]; exact lyapunovFn_deriv_nonneg (hup t ht) (hd'_nonneg t ht)
    (hFx t ht) hFy (hp t ht) (hr t ht) (hv t ht)

/-! ### Control vector `π(t)`, aided join-meet bound, counterexample, and ODE dynamics -/

/-- Partition-constant control vector `π(t) = piA(t) • 1_A + piAc(t) • 1_{Aᶜ}`. -/
def piControlVec {n : ℕ} (A : Finset (Fin n)) (piA piAc : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  piA t • charVec A + piAc t • charVec Aᶜ
/-- Unfolding equation for `piControlVec`. -/
theorem piControlVec_def {n : ℕ} (A : Finset (Fin n)) (piA piAc : ℝ → ℝ) :
    piControlVec A piA piAc = fun t ↦ piA t • charVec A + piAc t • charVec Aᶜ := by rfl
/-- Pointwise additive expansion of `piControlVec`. -/
theorem piControlVec_eq_add {n : ℕ} (A : Finset (Fin n)) (piA piAc : ℝ → ℝ) (t : ℝ) :
    piControlVec A piA piAc t = piA t • charVec A + piAc t • charVec Aᶜ := by rfl
/-- Coordinate evaluation of `piControlVec`. -/
@[simp] theorem piControlVec_apply {n : ℕ} (A : Finset (Fin n)) (piA piAc : ℝ → ℝ) (t : ℝ)
    (i : Fin n) : piControlVec A piA piAc t i = if i ∈ A then piA t else piAc t := by
  rw [piControlVec_eq_add]; by_cases hi : i ∈ A <;> simp [hi]
/-- When `piA t, piAc t ∈ [0, 1]`, `piControlVec A piA piAc t` belongs to `unitCube n`. -/
theorem piControlVec_mem_unitCube {n : ℕ} (A : Finset (Fin n)) {piA piAc : ℝ → ℝ} {t : ℝ}
    (hA : piA t ∈ Set.Icc (0 : ℝ) 1) (hAc : piAc t ∈ Set.Icc (0 : ℝ) 1) :
    piControlVec A piA piAc t ∈ unitCube n := (mem_unitCube_iff).mpr
  ⟨fun i ↦ by simp only [piControlVec_apply]; split_ifs <;> [exact hA.1; exact hAc.1],
   fun i ↦ by simp only [piControlVec_apply]; split_ifs <;> [exact hA.2; exact hAc.2]⟩

/-- Aided join-meet lower bound for continuous nonnegative DR-submodular `F` on `unitCube n`:
for `π = piControlVec A piA piAc t` with `piA t, piAc t ∈ [0, 1]` and `0 ≤ θA ≤ θAc ≤ 1`
bounding `x` on `A` and `Aᶜ`,
`piAc t * (1 - θA) * F xStar - (1 - piA t) * (1 - θA) * F (xStar ⊓ charVec A) -
(θAc - θA) * F ((π ⊓ xStar) ⊔ charVec A) ≤ F (x ⊔ (π ⊓ xStar))`. -/
theorem aided_sup_inf_lower_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {x xStar : Fin n → ℝ} (hx : x ∈ unitCube n)
    (hxStar : xStar ∈ unitCube n) (A : Finset (Fin n)) {θA θAc : ℝ} (hθA0 : 0 ≤ θA)
    (hθ : θA ≤ θAc) (hθAc1 : θAc ≤ 1) (hA : ∀ i ∈ A, x i ≤ θA) (hAc : ∀ i ∈ Aᶜ, x i ≤ θAc)
    {piA piAc : ℝ → ℝ} {t : ℝ} (hpiA : piA t ∈ Set.Icc (0 : ℝ) 1)
    (hpiAc : piAc t ∈ Set.Icc (0 : ℝ) 1) :
    piAc t * (1 - θA) * F xStar - (1 - piA t) * (1 - θA) * F (xStar ⊓ charVec A) -
        (θAc - θA) * F ((piControlVec A piA piAc t ⊓ xStar) ⊔ charVec A) ≤
      F (x ⊔ (piControlVec A piA piAc t ⊓ xStar)) := by
  let π := piControlVec A piA piAc t; let u := π ⊓ xStar; let v := xStar ⊓ charVec A
  have hπ' := mem_unitCube_iff.mp (piControlVec_mem_unitCube A hpiA hpiAc)
  have hxStar' := mem_unitCube_iff.mp hxStar
  have hchar' := mem_unitCube_iff.mp (charVec_mem_unitCube A)
  have hu' : u ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨le_inf hπ'.1 hxStar'.1, inf_le_of_left_le hπ'.2⟩
  have hv' : v ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨le_inf hxStar'.1 hchar'.1, inf_le_of_left_le hxStar'.2⟩
  have hstep1 := partition_sup_lower_bound hf hcont hnonneg hx ((mem_unitCube_iff).mpr hu') A
    hθA0 hθ hθAc1 hA hAc
  have hsub := (hf.mono (by rw [unitCube_def])).isSubmodularOn_Icc.apply hu' hv'
  have hinf_eq : u ⊓ v = (fun _ ↦ piA t) ⊓ v := funext fun i ↦ by
    have hx0 : 0 ≤ xStar i := hxStar'.1 i; have hx1 : xStar i ≤ 1 := hxStar'.2 i
    simp only [u, v, π, Pi.inf_apply, piControlVec_apply, charVec_apply]; by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]; rw [min_eq_left hx1, min_assoc, min_self]
    · simp only [hi, ↓reduceIte]
      rw [min_eq_right hx0, min_eq_right (le_min hpiAc.1 hx0), min_eq_right hpiA.1]
  have hinf_lb : piA t * F v ≤ F (u ⊓ v) :=
    hinf_eq ▸ drSubmodular_inf_ge_mul_unitCube hf hcont hnonneg ((mem_unitCube_iff).mpr
      ⟨fun _ ↦ hpiA.1, fun _ ↦ hpiA.2⟩) ((mem_unitCube_iff).mpr hv') hpiA.2 fun _ ↦ le_rfl
  let wAc : Fin n → ℝ := fun i ↦ if i ∈ A then 1 else piAc t
  have hsup_eq : u ⊔ v = wAc ⊓ xStar := funext fun i ↦ by
    have hx0 : 0 ≤ xStar i := hxStar'.1 i; have hx1 : xStar i ≤ 1 := hxStar'.2 i
    simp only [u, v, wAc, π, Pi.sup_apply, Pi.inf_apply, piControlVec_apply, charVec_apply]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]; rw [min_eq_left hx1, max_eq_right (min_le_right _ _),
        min_eq_right hx1]
    · simp only [hi, ↓reduceIte]; rw [min_eq_right hx0, max_eq_left (le_min hpiAc.1 hx0)]
  have hsup_lb : piAc t * F xStar ≤ F (u ⊔ v) :=
    hsup_eq ▸ drSubmodular_inf_ge_mul_unitCube hf hcont hnonneg ((mem_unitCube_iff).mpr
      ⟨fun i ↦ by dsimp only [wAc]; split_ifs <;> [exact zero_le_one; exact hpiAc.1],
       fun i ↦ by dsimp only [wAc]; split_ifs <;> [exact le_rfl; exact hpiAc.2]⟩)
      hxStar hpiAc.2 fun i ↦ by dsimp only [wAc]; split_ifs <;> [exact hpiAc.2; exact le_rfl]
  linarith [mul_le_mul_of_nonneg_left (by linarith : piAc t * F xStar - (1 - piA t) * F v ≤ F u)
    (sub_nonneg.mpr (hθ.trans hθAc1))]

/-- When `piAc t = 1` and `xStar ∈ unitCube n`, `(piControlVec A piA piAc t ⊓ xStar) ⊔ charVec A`
simplifies to `xStar ⊔ charVec A`. -/
theorem piControlVec_inf_sup_charVec_of_eq_one {n : ℕ} (A : Finset (Fin n)) (piA piAc : ℝ → ℝ)
    {t : ℝ} (hpiAc : piAc t = 1) {xStar : Fin n → ℝ} (hxStar : xStar ∈ unitCube n) :
    (piControlVec A piA piAc t ⊓ xStar) ⊔ charVec A = xStar ⊔ charVec A := funext fun i ↦ by
  have hx0 : 0 ≤ xStar i := (mem_unitCube_iff.mp hxStar).1 i
  have hx1 : xStar i ≤ 1 := (mem_unitCube_iff.mp hxStar).2 i
  simp only [Pi.sup_apply, Pi.inf_apply, piControlVec_apply, charVec_apply]; by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]; rw [max_eq_right ((min_le_right _ _).trans hx1), max_eq_right hx1]
  · simp only [hi, ↓reduceIte, hpiAc]; rw [min_eq_right hx1, max_eq_left hx0]

/-- Specialization of `aided_sup_inf_lower_bound` when `piAc t = 1`. -/
theorem aided_sup_inf_lower_bound_of_piAc_eq_one {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (hcont : ContinuousOn F (unitCube n))
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {x xStar : Fin n → ℝ} (hx : x ∈ unitCube n)
    (hxStar : xStar ∈ unitCube n) (A : Finset (Fin n)) {θA θAc : ℝ} (hθA0 : 0 ≤ θA)
    (hθ : θA ≤ θAc) (hθAc1 : θAc ≤ 1) (hA : ∀ i ∈ A, x i ≤ θA) (hAc : ∀ i ∈ Aᶜ, x i ≤ θAc)
    {piA piAc : ℝ → ℝ} {t : ℝ} (hpiA : piA t ∈ Set.Icc (0 : ℝ) 1) (hpiAc : piAc t = 1) :
    (1 - θA) * F xStar - (1 - piA t) * (1 - θA) * F (xStar ⊓ charVec A) -
        (θAc - θA) * F (xStar ⊔ charVec A) ≤ F (x ⊔ (piControlVec A piA piAc t ⊓ xStar)) := by
  have h1 : piAc t ∈ Set.Icc (0 : ℝ) 1 := by rw [hpiAc]; exact ⟨zero_le_one, le_rfl⟩
  have h := aided_sup_inf_lower_bound hf hcont hnonneg hx hxStar A hθA0 hθ hθAc1 hA hAc hpiA h1
  rwa [hpiAc, one_mul, piControlVec_inf_sup_charVec_of_eq_one A piA piAc hpiAc hxStar] at h

/-- Counterexample showing that for a stationary point `y ∈ P` and global maximizer `xStar ∈ P`
of a continuous nonnegative non-monotone DR-submodular function `F` on a down-closed convex
polytope `P ⊆ unitCube 2`, the product-Bernoulli expectation
`∑ A, bernoulliSetDist y A * F (xStar ⊔ charVec A)` (`= 41 / 64`) can strictly exceed the lattice
join value `F (xStar ⊔ y)` (`= 9 / 16`), while remaining bounded above by the Hadamard expression
`F (xStar + y * (1 - xStar))`. -/
theorem exists_counterexample_bernoulli_sup_gt_lattice_sup :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (y xStar : Fin 2 → ℝ),
      IsDownClosedConvexDomain P ∧ Continuous F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧ (∀ z ∈ unitCube 2, 0 ≤ F z) ∧
      ¬ MonotoneOn F (unitCube 2) ∧ IsStationaryPoint P F y ∧ xStar ∈ P ∧ IsMaxOn F P xStar ∧
      F (xStar ⊔ y) <
        ∑ A : Finset (Fin 2), Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A) ∧
      ∑ A : Finset (Fin 2), Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A) ≤
        F (xStar + y * (1 - xStar)) := by
  let P : Set (Fin 2 → ℝ) := {x ∈ unitCube 2 | x 0 + x 1 ≤ 1 / 2}
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1 - (3 / 2 : ℝ) * x 0 * x 1
  let y : Fin 2 → ℝ := ![1 / 4, 1 / 4]; let xStar : Fin 2 → ℝ := ![1 / 2, 0]
  have hP : IsDownClosedConvexDomain P := by
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    have hpack := isDownClosedConvexDomain_linearPacking M ![1 / 2] (fun _ _ ↦ zero_le_one)
      (fun i ↦ by fin_cases i; norm_num)
    rwa [show {x ∈ unitCube 2 | M.mulVec x ≤ ![1 / 2]} = P from Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, P, M, Pi.le_def, Fin.forall_fin_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_mul, Matrix.cons_val_zero]] at hpack
  have hdiff : Differentiable ℝ F := by fun_prop
  have hdr : Optimization.IsDRSubmodularOn (unitCube 2) F := by
    rw [Optimization.isDRSubmodularOn_iff]; intro a _ b _ hab i k hk _ _
    fin_cases i <;> simp only [F, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] <;>
      [nlinarith [hab 1, hk]; nlinarith [hab 0, hk]]
  have hnonneg : ∀ z ∈ unitCube 2, 0 ≤ F z := fun z hz ↦ by
    have hz' := mem_unitCube_iff.mp hz; have h0 : 0 ≤ z 0 := hz'.1 0
    have h1 : 0 ≤ z 1 := hz'.1 1; have h0' : z 0 ≤ 1 := hz'.2 0; have h1' : z 1 ≤ 1 := hz'.2 1
    simp only [F]; nlinarith
  have hnot_mono : ¬ MonotoneOn F (unitCube 2) := fun hmono ↦ by
    have hc : ∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ![a, b] ∈ unitCube 2 :=
      fun _ _ _ _ _ _ ↦ (mem_unitCube_iff).mpr
        ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩
    have hle := hmono (hc 1 0 zero_le_one le_rfl le_rfl zero_le_one)
      (hc 1 1 zero_le_one le_rfl zero_le_one le_rfl) (fun i ↦ by fin_cases i <;> norm_num)
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle
  have hy_mem : y ∈ P := ⟨(mem_unitCube_iff).mpr ⟨fun i ↦ by fin_cases i <;> norm_num [y],
    fun i ↦ by fin_cases i <;> norm_num [y]⟩, by norm_num [y]⟩
  have hgrad_eq : ∀ j : Fin 2, gradVec F y j = 5 / 8 := fun j ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ F (y + s • Pi.single j 1)) (gradVec F y j) 0 := by
      rw [gradVec_apply, ← dotProduct_gradVec_eq_fderiv]; simpa using hasDerivAt_comp_gradVec
        (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add y) hdiff.differentiableAt
    have hlin : (fun s : ℝ ↦ F (y + s • Pi.single j 1)) = fun s ↦ 13 / 32 + s * (5 / 8) :=
      funext fun s ↦ by fin_cases j <;> simp only [F, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    exact hd0.unique (by rw [hlin]; simpa using
      ((hasDerivAt_id (0 : ℝ)).mul_const (5 / 8 : ℝ)).const_add (13 / 32 : ℝ))
  have hy_stat : IsStationaryPoint P F y := (isStationaryPoint_iff).mpr ⟨hy_mem, fun w hw ↦ by
    rw [dotProduct, Fin.sum_univ_two]; simp only [Fin.isValue, hgrad_eq 0, hgrad_eq 1,
      Pi.sub_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hw.2]⟩
  have hxStar_mem : xStar ∈ P := ⟨(mem_unitCube_iff).mpr ⟨fun i ↦ by fin_cases i <;>
    norm_num [xStar], fun i ↦ by fin_cases i <;> norm_num [xStar]⟩, by norm_num [xStar]⟩
  have hxStar_max : IsMaxOn F P xStar := fun w hw ↦ by
    have hw' := mem_unitCube_iff.mp hw.1; have hw0 : 0 ≤ w 0 := hw'.1 0
    have hw1 : 0 ≤ w 1 := hw'.1 1; simp only [F, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    change w 0 + w 1 - (3 / 2 : ℝ) * w 0 * w 1 ≤ 1 / 2 + 0 - 3 / 2 * (1 / 2) * 0; nlinarith [hw.2]
  have hlt : F (xStar ⊔ y) <
      ∑ A : Finset (Fin 2), Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A) := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [show xStar ⊔ y = ![1 / 2, 1 / 4] from by
        ext i; fin_cases i <;> [norm_num [xStar, y]; simp [xStar, y]], huniv,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Optimization.bernoulliSetDist_eq_prod_ite, Fin.prod_univ_two, Fin.isValue, F,
      xStar, y, Pi.sup_apply, charVec_apply, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hhad : ∑ A : Finset (Fin 2), Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A) ≤
      F (xStar + y * (1 - xStar)) := (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Optimization.bernoulliSetDist_apply]; ring)).trans
    (drSubmodular_sum_bernoulli_sup_charVec_le hdr hdiff.continuous.continuousOn hy_mem.1
      hxStar_mem.1)
  exact ⟨P, F, y, xStar, hP, hdiff.continuous, hdiff, hdr, hnonneg, hnot_mono, hy_stat,
    hxStar_mem, hxStar_max, hlt, hhad⟩

private noncomputable def clamp01 (π : ℝ → ℝ) (s : ℝ) : ℝ := π (max 0 (min 1 s))
private lemma continuous_clamp01 {π : ℝ → ℝ} (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    Continuous (clamp01 π) := hπ.comp_continuous (continuous_const.max
  (continuous_const.min continuous_id)) fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma clamp01_eq {π : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clamp01 π s = π s := by simp only [clamp01, min_eq_right hs.2, max_eq_right hs.1]
private lemma integral_clamp01_eq {π : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, clamp01 π s) = ∫ s in (0 : ℝ)..t, π s :=
  intervalIntegral.integral_congr fun _ hs ↦
    clamp01_eq (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hs)
/-- If `f` is continuous on `[a, b]` and has nonpositive derivative outside a finite set
`S : Finset ℝ` on `(a, b)`, then `f` is antitone on `[a, b]`. -/
theorem antitoneOn_of_hasDerivAt_nonpos_diff_finset {f f' : ℝ → ℝ} (S : Finset ℝ) {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ S → HasDerivAt f (f' s) s)
    (hnonpos : ∀ s ∈ Set.Ioo a b, s ∉ S → f' s ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  induction S using Finset.induction generalizing a b with
  | empty =>
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
      (fun s hs ↦ (hd s (by rwa [interior_Icc] at hs) (by simp)).hasDerivWithinAt)
      (fun s hs ↦ hnonpos s (by rwa [interior_Icc] at hs) (by simp))
  | @insert c S hcS ih =>
    by_cases hc : a < c ∧ c < b
    · have h1 := ih (a := a) (b := c) (hf.mono (Set.Icc_subset_Icc_right hc.2.le))
        (fun s hs hsS ↦ hd s ⟨hs.1, hs.2.trans hc.2⟩ (by
          simp only [Finset.mem_insert, not_or]; exact ⟨hs.2.ne, hsS⟩))
        (fun s hs hsS ↦ hnonpos s ⟨hs.1, hs.2.trans hc.2⟩ (by
          simp only [Finset.mem_insert, not_or]; exact ⟨hs.2.ne, hsS⟩))
      have h2 := ih (a := c) (b := b) (hf.mono (Set.Icc_subset_Icc_left hc.1.le))
        (fun s hs hsS ↦ hd s ⟨hc.1.trans hs.1, hs.2⟩ (by
          simp only [Finset.mem_insert, not_or]; exact ⟨hs.1.ne', hsS⟩))
        (fun s hs hsS ↦ hnonpos s ⟨hc.1.trans hs.1, hs.2⟩ (by
          simp only [Finset.mem_insert, not_or]; exact ⟨hs.1.ne', hsS⟩))
      intro x hx y hy hxy
      rcases le_total y c with hyc | hcy
      · exact h1 ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
      · rcases le_total c x with hcx | hxc
        · exact h2 ⟨hcx, hx.2⟩ ⟨hcx.trans hxy, hy.2⟩ hxy
        · exact (h2 ⟨le_rfl, hc.2.le⟩ ⟨hcy, hy.2⟩ hcy).trans
            (h1 ⟨hx.1, hxc⟩ ⟨hc.1.le, le_rfl⟩ hxc)
    · refine ih hf (fun s hs hsS ↦ hd s hs (fun hmem ↦ ?_))
        (fun s hs hsS ↦ hnonpos s hs (fun hmem ↦ ?_))
      · rcases Finset.mem_insert.mp hmem with rfl | hS
        · exact hc hs
        · exact hsS hS
      · rcases Finset.mem_insert.mp hmem with rfl | hS
        · exact hc hs
        · exact hsS hS

/-- If `f` is continuous on `[a, b]` and has nonnegative derivative outside a finite set
`S : Finset ℝ` on `(a, b)`, then `f` is monotone on `[a, b]`. -/
theorem monotoneOn_of_hasDerivAt_nonneg_diff_finset {f f' : ℝ → ℝ} (S : Finset ℝ) {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ S → HasDerivAt f (f' s) s)
    (hnonneg : ∀ s ∈ Set.Ioo a b, s ∉ S → 0 ≤ f' s) :
    MonotoneOn f (Set.Icc a b) := by
  have hanti : AntitoneOn (fun s ↦ -f s) (Set.Icc a b) :=
    antitoneOn_of_hasDerivAt_nonpos_diff_finset S hf.neg
      (fun s hs hsS ↦ (hd s hs hsS).neg) (fun s hs hsS ↦ neg_nonpos.mpr (hnonneg s hs hsS))
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (hanti hx hy hxy)

/-- Piecewise coordinate ODE Grönwall upper bound avoiding a finite switching set `S : Finset ℝ`:
if `x 0 i ≤ 0`, `s ↦ x s i` is continuous on `[0, 1]`, `πi` is continuous on `[0, 1]`, and
`(x · i)'(s) = v s i ≤ (1 - x s i) * πi s` on `(0, 1) \ S`, then
`x t i ≤ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, πi s)` for every `t ∈ [0, 1]`. -/
theorem coord_ode_le_one_sub_exp_neg_integral_piecewise {n : ℕ} {x v : ℝ → (Fin n → ℝ)}
    {πi : ℝ → ℝ} {i : Fin n} (S : Finset ℝ) (hx0 : x 0 i ≤ 0)
    (hx_cont : ContinuousOn (fun s ↦ x s i) (Set.Icc (0 : ℝ) 1))
    (hπ_cont : ContinuousOn πi (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ S → HasDerivAt (fun u ↦ x u i) (v s i) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ S → v s i ≤ (1 - x s i) * πi s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x t i ≤ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, πi s) := by
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, clamp01 πi u
  have hI_deriv : ∀ s, HasDerivAt I (clamp01 πi s) s := fun s ↦
    ((continuous_clamp01 hπ_cont).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hφ_anti : AntitoneOn (fun s ↦ (x s i - 1) * Real.exp (I s)) (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivAt_nonpos_diff_finset S
      ((hx_cont.sub continuousOn_const).mul (continuous_iff_continuousAt.mpr fun s ↦
        (hI_deriv s).continuousAt).rexp.continuousOn)
      (f' := fun s ↦ v s i * Real.exp (I s) + (x s i - 1) * (Real.exp (I s) * clamp01 πi s))
      (fun s hs hsS ↦ ((hderiv s hs hsS).sub_const 1).mul (hI_deriv s).exp)
      fun s hs hsS ↦ by
        rw [show v s i * Real.exp (I s) + (x s i - 1) * (Real.exp (I s) * clamp01 πi s) =
          (v s i - (1 - x s i) * πi s) * Real.exp (I s) by
            rw [clamp01_eq ⟨hs.1.le, hs.2.le⟩]; ring]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound s hs hsS)) (Real.exp_pos _).le
  have hφt : (x t i - 1) * Real.exp (I t) ≤ -1 :=
    (hφ_anti (Set.left_mem_Icc.mpr zero_le_one) ht ht.1).trans
      (by simp only [I, intervalIntegral.integral_same, Real.exp_zero, mul_one]; linarith)
  have hmul := mul_le_mul_of_nonneg_right hφt (Real.exp_pos (-I t)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  rw [← integral_clamp01_eq ht]; linarith

/-- Coordinate ODE Grönwall upper bound: if `x 0 i ≤ 0`, `s ↦ x s i` is continuous on `[0, 1]`,
`πi` is continuous on `[0, 1]`, and `(x · i)'(s) = v s i ≤ (1 - x s i) * πi s` on `(0, 1)`, then
`x t i ≤ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, πi s)` for every `t ∈ [0, 1]`. -/
theorem coord_ode_le_one_sub_exp_neg_integral {n : ℕ} {x v : ℝ → (Fin n → ℝ)}
    {πi : ℝ → ℝ} {i : Fin n} (hx0 : x 0 i ≤ 0)
    (hx_cont : ContinuousOn (fun s ↦ x s i) (Set.Icc (0 : ℝ) 1))
    (hπ_cont : ContinuousOn πi (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ x u i) (v s i) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s i ≤ (1 - x s i) * πi s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x t i ≤ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, πi s) :=
  coord_ode_le_one_sub_exp_neg_integral_piecewise ∅ hx0 hx_cont hπ_cont
    (fun s hs _ ↦ hderiv s hs) (fun s hs _ ↦ hbound s hs) ht
private lemma mem_closed_of_Ioo_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsClosed P)
    {v : ℝ → (Fin n → ℝ)} {a b s : ℝ} (hab : a < b) (hv : ContinuousOn v (Set.Icc a b))
    (hmem : ∀ u ∈ Set.Ioo a b, v u ∈ P) (hs : s ∈ Set.Icc a b) : v s ∈ P := by
  have hne : (𝓝[Set.Ioo a b] s).NeBot := by
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
    · rcases eq_or_lt_of_le hs.2 with rfl | hsb
      · rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
      · rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds has hsb)]; infer_instance
  exact hP.mem_of_tendsto ((hv s hs).mono_left (nhdsWithin_mono s Set.Ioo_subset_Icc_self))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ hmem u hu)
private lemma intervalIntegral_dual_le_max {n : ℕ} {v : ℝ → (Fin n → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Set.Icc a b)) (l : StrongDual ℝ (Fin n → ℝ)) :
    ∃ s₀ ∈ Set.Icc a b, l (∫ s in a..b, v s) ≤ (b - a) * l (v s₀) := by
  obtain ⟨s₀, hs₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) (l.continuous.comp_continuousOn hv)
  refine ⟨s₀, hs₀, ?_⟩; rw [← l.intervalIntegral_comp_comm (hv.intervalIntegrable_of_Icc hab)]
  exact (intervalIntegral.integral_mono_on hab ((l.continuous.comp_continuousOn
    hv).intervalIntegrable_of_Icc hab) intervalIntegrable_const
    fun _ hs ↦ hmax hs).trans_eq (by simp)

/-- If `x : ℝ → (Fin n → ℝ)` is continuous on `[0, 1]` with `x 0 = 0`, differentiable on `(0, 1)`
with `HasDerivAt x (v s) s`, `v` is continuous on `[0, 1]`, and `v s ∈ P` for all `s ∈ (0, 1)`
where `P` is closed and convex, then `x 1 ∈ P`. -/
theorem trajectory_one_mem_of_deriv_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) {x v : ℝ → (Fin n → ℝ)} (hx0 : x 0 = 0)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt x (v s) s)
    (hv_mem : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s ∈ P) : x 1 ∈ P := by
  have hx1_eq : x 1 = ∫ s in (0 : ℝ)..1, v s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hx_cont hderiv
      (hv_cont.intervalIntegrable_of_Icc zero_le_one); rw [hx0, sub_zero] at hftc; exact hftc.symm
  rw [hx1_eq, ← iInter_halfSpaces_eq hP_conv hP_closed, Set.mem_iInter]
  intro l; obtain ⟨s₀, hs₀, hle⟩ := intervalIntegral_dual_le_max zero_le_one hv_cont l
  exact ⟨v s₀, mem_closed_of_Ioo_mem hP_closed zero_lt_one hv_cont hv_mem hs₀, by linarith⟩

/-- Piecewise-differentiable trajectory feasibility on `[0, 1]`: if `x 0 = 0`, `x` is continuous
on `[0, 1]`, `x` has derivative `v s ∈ P` on `(0, θ)` and `(θ, 1)` where `θ ∈ [0, 1]` and
`v` is piecewise continuous on `[0, θ]` and `[θ, 1]`, then `x 1 ∈ P` for closed convex `P`. -/
theorem trajectory_mem_of_piecewise_deriv_mem {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) {x v : ℝ → (Fin n → ℝ)} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hx0 : x 0 = 0) (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hv_cont1 : ContinuousOn v (Set.Icc 0 θ)) (hv_cont2 : ContinuousOn v (Set.Icc θ 1))
    (hderiv1 : ∀ s ∈ Set.Ioo 0 θ, HasDerivAt x (v s) s)
    (hderiv2 : ∀ s ∈ Set.Ioo θ 1, HasDerivAt x (v s) s)
    (hv_mem : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s ∈ P) (hv_mem_theta : v θ ∈ P) : x 1 ∈ P := by
  have hx1_eq : x 1 = (∫ s in (0 : ℝ)..θ, v s) + ∫ s in θ..1, v s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      (hx_cont.mono (Set.Icc_subset_Icc_right hθ.2)) hderiv1
      (hv_cont1.intervalIntegrable_of_Icc hθ.1)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.2
      (hx_cont.mono (Set.Icc_subset_Icc_left hθ.1)) hderiv2
      (hv_cont2.intervalIntegrable_of_Icc hθ.2); rw [hx0, sub_zero] at h1; rw [h1, h2]; abel
  rw [hx1_eq, ← iInter_halfSpaces_eq hP_conv hP_closed, Set.mem_iInter]; intro l
  obtain ⟨s₁, hs₁, hle1⟩ := intervalIntegral_dual_le_max hθ.1 hv_cont1 l
  obtain ⟨s₂, hs₂, hle2⟩ := intervalIntegral_dual_le_max hθ.2 hv_cont2 l
  refine ⟨θ • v s₁ + (1 - θ) • v s₂, hP_conv
    (by rcases eq_or_lt_of_le hθ.1 with h0θ | h0θ
        · exact (le_antisymm hs₁.2 (h0θ ▸ hs₁.1)) ▸ hv_mem_theta
        · exact mem_closed_of_Ioo_mem hP_closed h0θ hv_cont1
            (fun u hu ↦ hv_mem u ⟨hu.1, hu.2.trans_le hθ.2⟩) hs₁)
    (by rcases eq_or_lt_of_le hθ.2 with hθ1 | hθ1
        · exact (le_antisymm (hθ1 ▸ hs₂.2) hs₂.1) ▸ hv_mem_theta
        · exact mem_closed_of_Ioo_mem hP_closed hθ1 hv_cont2
            (fun u hu ↦ hv_mem u ⟨hθ.1.trans_lt hu.1, hu.2⟩) hs₂)
    hθ.1 (sub_nonneg.mpr hθ.2) (add_sub_cancel _ _), ?_⟩
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linarith

/-! ### Table 3 parameter functions, variational optimality, and `0.385` ratio -/

/-- Optimal threshold control `piA(t) = 0` for `t ≤ θ` and `piA(t) = 1` for `t > θ`. -/
noncomputable def thresholdPiA (θ t : ℝ) : ℝ := if t ≤ θ then 0 else 1
/-- Unfolding equation for `thresholdPiA`. -/
theorem thresholdPiA_def (θ : ℝ) : thresholdPiA θ = fun t ↦ if t ≤ θ then 0 else 1 := by rfl
/-- Evaluation formula for `thresholdPiA`. -/
@[simp] theorem thresholdPiA_apply (θ t : ℝ) : thresholdPiA θ t = if t ≤ θ then 0 else 1 := by rfl
/-- Value of `thresholdPiA θ t` for `t ≤ θ`. -/
theorem thresholdPiA_of_le {θ t : ℝ} (ht : t ≤ θ) : thresholdPiA θ t = 0 := by simp [ht]
/-- Value of `thresholdPiA θ t` for `θ < t`. -/
theorem thresholdPiA_of_gt {θ t : ℝ} (ht : θ < t) : thresholdPiA θ t = 1 := by
  simp [not_le.mpr ht]
/-- `thresholdPiA θ t` always lies in `[0, 1]`. -/
theorem thresholdPiA_mem_Icc (θ t : ℝ) : thresholdPiA θ t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases ht : t ≤ θ <;> simp [ht]

/-- Table 3 Lyapunov weight `a(t) = exp t`. -/
noncomputable def table3_a (t : ℝ) : ℝ := Real.exp t
/-- Unfolding equation for `table3_a`. -/
theorem table3_a_def : table3_a = Real.exp := by rfl
/-- Evaluation formula for `table3_a`. -/
@[simp] theorem table3_a_apply (t : ℝ) : table3_a t = Real.exp t := by rfl
/-- Value of `table3_a` at `t = 0`. -/
theorem table3_a_zero : table3_a 0 = 1 := by simp
/-- Value of `table3_a` at `t = 1`. -/
theorem table3_a_one : table3_a 1 = Real.exp 1 := by simp
/-- Derivative of `table3_a`. -/
theorem hasDerivAt_table3_a (t : ℝ) : HasDerivAt table3_a (table3_a t) t := by
  simpa [table3_a_def] using Real.hasDerivAt_exp t

/-- Table 3 Lyapunov weight `h(t)` from Table 3. -/
noncomputable def table3_h (θ t : ℝ) : ℝ :=
  if t ≤ θ then 2 * Real.exp t - t else Real.exp θ * (t + 2 - θ) - t
/-- Unfolding equation for `table3_h`. -/
theorem table3_h_def (θ : ℝ) : table3_h θ =
    fun t ↦ if t ≤ θ then 2 * Real.exp t - t else Real.exp θ * (t + 2 - θ) - t := by rfl
/-- Evaluation formula for `table3_h`. -/
@[simp] theorem table3_h_apply (θ t : ℝ) : table3_h θ t =
    if t ≤ θ then 2 * Real.exp t - t else Real.exp θ * (t + 2 - θ) - t := by rfl
/-- Value of `table3_h θ t` for `t ≤ θ`. -/
theorem table3_h_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_h θ t = 2 * Real.exp t - t := by simp [ht]
/-- Value of `table3_h θ t` for `θ < t`. -/
theorem table3_h_of_gt {θ t : ℝ} (ht : θ < t) : table3_h θ t = Real.exp θ * (t + 2 - θ) - t := by
  simp [not_le.mpr ht]
/-- Value of `table3_h θ` at `t = 0` for `0 ≤ θ`. -/
theorem table3_h_zero {θ : ℝ} (hθ : 0 ≤ θ) : table3_h θ 0 = 2 := by simp [hθ]
/-- Value of `table3_h θ` at `t = 1` for `θ ≤ 1`. -/
theorem table3_h_one {θ : ℝ} (hθ : θ ≤ 1) : table3_h θ 1 = Real.exp θ * (3 - θ) - 1 := by
  rcases eq_or_lt_of_le hθ with rfl | hlt <;> [simp; simp [not_le.mpr hlt]] <;> ring

/-- Table 3 Lyapunov weight `d(t)` from Table 3. -/
noncomputable def table3_d (θ t : ℝ) : ℝ := if t ≤ θ then Real.exp t else Real.exp θ * (t + 1 - θ)
/-- Unfolding equation for `table3_d`. -/
theorem table3_d_def (θ : ℝ) : table3_d θ =
    fun t ↦ if t ≤ θ then Real.exp t else Real.exp θ * (t + 1 - θ) := by rfl
/-- Evaluation formula for `table3_d`. -/
@[simp] theorem table3_d_apply (θ t : ℝ) :
    table3_d θ t = if t ≤ θ then Real.exp t else Real.exp θ * (t + 1 - θ) := by rfl
/-- Value of `table3_d θ t` for `t ≤ θ`. -/
theorem table3_d_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_d θ t = Real.exp t := by simp [ht]
/-- Value of `table3_d θ t` for `θ < t`. -/
theorem table3_d_of_gt {θ t : ℝ} (ht : θ < t) : table3_d θ t = Real.exp θ * (t + 1 - θ) := by
  simp [not_le.mpr ht]
/-- Value of `table3_d θ` at `t = 0` for `0 ≤ θ`. -/
theorem table3_d_zero {θ : ℝ} (hθ : 0 ≤ θ) : table3_d θ 0 = 1 := by simp [hθ]
/-- Value of `table3_d θ` at `t = 1` for `θ ≤ 1`. -/
theorem table3_d_one {θ : ℝ} (hθ : θ ≤ 1) : table3_d θ 1 = Real.exp θ * (2 - θ) := by
  rcases eq_or_lt_of_le hθ with rfl | hlt <;> [simp; simp [not_le.mpr hlt]] <;> ring

/-- Table 3 coefficient `p(t)`. -/
noncomputable def table3_p (θ t : ℝ) : ℝ := if t ≤ θ then 1 else Real.exp (t - θ)
/-- Unfolding equation for `table3_p`. -/
theorem table3_p_def (θ : ℝ) :
    table3_p θ = fun t ↦ if t ≤ θ then 1 else Real.exp (t - θ) := by rfl
/-- Evaluation formula for `table3_p`. -/
@[simp] theorem table3_p_apply (θ t : ℝ) :
    table3_p θ t = if t ≤ θ then 1 else Real.exp (t - θ) := by rfl
/-- Value of `table3_p θ t` for `t ≤ θ`. -/
theorem table3_p_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_p θ t = 1 := by simp [ht]
/-- Value of `table3_p θ t` for `θ < t`. -/
theorem table3_p_of_gt {θ t : ℝ} (ht : θ < t) : table3_p θ t = Real.exp (t - θ) := by
  simp [not_le.mpr ht]

/-- Table 3 coefficient `q(t)`. -/
noncomputable def table3_q (θ t : ℝ) : ℝ := if t ≤ θ then 1 else Real.exp (t - θ)
/-- Unfolding equation for `table3_q`. -/
theorem table3_q_def (θ : ℝ) :
    table3_q θ = fun t ↦ if t ≤ θ then 1 else Real.exp (t - θ) := by rfl
/-- Evaluation formula for `table3_q`. -/
@[simp] theorem table3_q_apply (θ t : ℝ) :
    table3_q θ t = if t ≤ θ then 1 else Real.exp (t - θ) := by rfl
/-- `table3_q` agrees pointwise with `table3_p`. -/
theorem table3_q_eq_p (θ t : ℝ) : table3_q θ t = table3_p θ t := by rfl
/-- Value of `table3_q θ t` for `t ≤ θ`. -/
theorem table3_q_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_q θ t = 1 := by simp [ht]
/-- Value of `table3_q θ t` for `θ < t`. -/
theorem table3_q_of_gt {θ t : ℝ} (ht : θ < t) : table3_q θ t = Real.exp (t - θ) := by
  simp [not_le.mpr ht]

/-- Table 3 coefficient `r(t)`. -/
noncomputable def table3_r (θ t : ℝ) : ℝ := if t ≤ θ then 2 - Real.exp (-t) else 1 - Real.exp (-θ)
/-- Unfolding equation for `table3_r`. -/
theorem table3_r_def (θ : ℝ) :
    table3_r θ = fun t ↦ if t ≤ θ then 2 - Real.exp (-t) else 1 - Real.exp (-θ) := by rfl
/-- Evaluation formula for `table3_r`. -/
@[simp] theorem table3_r_apply (θ t : ℝ) :
    table3_r θ t = if t ≤ θ then 2 - Real.exp (-t) else 1 - Real.exp (-θ) := by rfl
/-- Value of `table3_r θ t` for `t ≤ θ`. -/
theorem table3_r_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_r θ t = 2 - Real.exp (-t) := by simp [ht]
/-- Value of `table3_r θ t` for `θ < t`. -/
theorem table3_r_of_gt {θ t : ℝ} (ht : θ < t) : table3_r θ t = 1 - Real.exp (-θ) := by
  simp [not_le.mpr ht]

/-- Table 3 threshold upper bound `θ_A(t)` for coordinates in `A`. -/
noncomputable def table3_thetaA (θ t : ℝ) : ℝ := if t ≤ θ then 0 else 1 - Real.exp (-(t - θ))
/-- Unfolding equation for `table3_thetaA`. -/
theorem table3_thetaA_def (θ : ℝ) :
    table3_thetaA θ = fun t ↦ if t ≤ θ then 0 else 1 - Real.exp (-(t - θ)) := by rfl
/-- Evaluation formula for `table3_thetaA`. -/
@[simp] theorem table3_thetaA_apply (θ t : ℝ) :
    table3_thetaA θ t = if t ≤ θ then 0 else 1 - Real.exp (-(t - θ)) := by rfl
/-- Value of `table3_thetaA θ t` for `t ≤ θ`. -/
theorem table3_thetaA_of_le {θ t : ℝ} (ht : t ≤ θ) : table3_thetaA θ t = 0 := by simp [ht]
/-- Value of `table3_thetaA θ t` for `θ < t`. -/
theorem table3_thetaA_of_gt {θ t : ℝ} (ht : θ < t) :
    table3_thetaA θ t = 1 - Real.exp (-(t - θ)) := by simp [not_le.mpr ht]

/-- Table 3 threshold upper bound `θ_{Aᶜ}(t) = 1 - exp (-t)` for coordinates in `Aᶜ`. -/
noncomputable def table3_thetaAc (t : ℝ) : ℝ := 1 - Real.exp (-t)
/-- Unfolding equation for `table3_thetaAc`. -/
theorem table3_thetaAc_def : table3_thetaAc = fun t ↦ 1 - Real.exp (-t) := by rfl
/-- Evaluation formula for `table3_thetaAc`. -/
@[simp] theorem table3_thetaAc_apply (t : ℝ) : table3_thetaAc t = 1 - Real.exp (-t) := by rfl
/-- Nonnegativity of `table3_thetaA θ t`. -/
theorem table3_thetaA_nonneg (θ t : ℝ) : 0 ≤ table3_thetaA θ t := by
  by_cases ht : t ≤ θ
  · simp [ht]
  · rw [table3_thetaA_of_gt (not_le.mp ht)]
    linarith [Real.exp_le_one_iff.mpr (by linarith [not_le.mp ht] : -(t - θ) ≤ 0)]
/-- Ordering `table3_thetaA θ t ≤ table3_thetaAc t` for `0 ≤ θ, 0 ≤ t`. -/
theorem table3_thetaA_le_thetaAc {θ t : ℝ} (hθ : 0 ≤ θ) (ht0 : 0 ≤ t) :
    table3_thetaA θ t ≤ table3_thetaAc t := by
  by_cases ht : t ≤ θ
  · rw [table3_thetaA_of_le ht, table3_thetaAc_apply]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  · rw [table3_thetaA_of_gt (not_le.mp ht), table3_thetaAc_apply]
    linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ -(t - θ))]
/-- Upper bound `table3_thetaAc t ≤ 1`. -/
theorem table3_thetaAc_le_one (t : ℝ) : table3_thetaAc t ≤ 1 := by
  rw [table3_thetaAc_apply]; linarith [Real.exp_pos (-t)]
/-- Strict upper bound `table3_thetaA θ t < 1`. -/
theorem table3_thetaA_lt_one (θ t : ℝ) : table3_thetaA θ t < 1 := by
  by_cases ht : t ≤ θ
  · rw [table3_thetaA_of_le ht]; exact zero_lt_one
  · rw [table3_thetaA_of_gt (not_le.mp ht)]; linarith [Real.exp_pos (-(t - θ))]

/-- Exact Table 3 integral formula for `table3_thetaA θ t`. -/
theorem table3_thetaA_eq_one_sub_exp_neg_integral {θ t : ℝ} (hθ : 0 ≤ θ) (ht0 : 0 ≤ t) :
    table3_thetaA θ t = 1 - Real.exp (- ∫ s in (0 : ℝ)..t, thresholdPiA θ s) := by
  have hzero : ∀ b, 0 ≤ b → b ≤ θ → ∫ s in (0 : ℝ)..b, thresholdPiA θ s = 0 := fun b hb hbθ ↦ by
    rw [intervalIntegral.integral_congr (f := thresholdPiA θ) (g := fun _ ↦ 0) fun s hs ↦ by
      rw [Set.uIcc_of_le hb] at hs; exact thresholdPiA_of_le (hs.2.trans hbθ),
      intervalIntegral.integral_zero]
  have hint : ∫ s in (0 : ℝ)..t, thresholdPiA θ s = max 0 (t - θ) := by
    by_cases ht : t ≤ θ
    · rw [max_eq_left (sub_nonpos.mpr ht), hzero t ht0 ht]
    · have hgt := not_le.mp ht; rw [max_eq_right (sub_nonneg.mpr hgt.le),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ by
            rw [Set.uIoc_of_le hθ] at hs; exact (thresholdPiA_of_le hs.2).symm)
          ((intervalIntegrable_const (c := (1 : ℝ))).congr fun s hs ↦ by
            rw [Set.uIoc_of_le hgt.le] at hs; exact (thresholdPiA_of_gt hs.1).symm),
        hzero θ hθ le_rfl, zero_add, intervalIntegral.integral_of_le hgt.le,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ thresholdPiA_of_gt hs.1,
        ← intervalIntegral.integral_of_le hgt.le]; simp
  rw [hint]; by_cases ht : t ≤ θ
  · rw [table3_thetaA_of_le ht, max_eq_left (sub_nonpos.mpr ht)]; simp
  · rw [table3_thetaA_of_gt (not_le.mp ht), max_eq_right (sub_nonneg.mpr (not_le.mp ht).le)]

/-- Derivative of `table3_d θ` at every `t ≠ θ`. -/
theorem hasDerivAt_table3_d {θ t : ℝ} (ht : t ≠ θ) :
    HasDerivAt (table3_d θ) (if t ≤ θ then Real.exp t else Real.exp θ) t := by
  rw [table3_d_def]; rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (Real.hasDerivAt_exp t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hs ↦ by simp [hs.le])
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact (((((hasDerivAt_id t).add_const 1).sub_const θ).const_mul (Real.exp θ)).congr_deriv
      (by ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ by simp [not_le.mpr hs])

/-- Derivative of `table3_h θ` at every `t ≠ θ`. -/
theorem hasDerivAt_table3_h {θ t : ℝ} (ht : t ≠ θ) :
    HasDerivAt (table3_h θ) (if t ≤ θ then 2 * Real.exp t - 1 else Real.exp θ - 1) t := by
  rw [table3_h_def]; rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (((Real.hasDerivAt_exp t).const_mul 2).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hs ↦ by simp [hs.le])
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact (((((hasDerivAt_id t).add_const 2).sub_const θ).const_mul (Real.exp θ)).sub
      (hasDerivAt_id t)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ by simp [not_le.mpr hs])

/-- Table 3 ODE identity `d'(t) * p(t) = a'(t)`. -/
theorem table3_d_mul_p_eq_deriv_a (θ t : ℝ) :
    (if t ≤ θ then Real.exp t else Real.exp θ) * table3_p θ t = table3_a t := by
  by_cases hle : t ≤ θ <;> simp [hle, ← Real.exp_add]

/-- Table 3 ODE identity `d'(t) * r(t) = h'(t)`. -/
theorem table3_d_mul_r_eq_deriv_h (θ t : ℝ) :
    (if t ≤ θ then Real.exp t else Real.exp θ) * table3_r θ t =
      (if t ≤ θ then 2 * Real.exp t - 1 else Real.exp θ - 1) := by
  by_cases hle : t ≤ θ <;>
    simp [hle, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

/-- Univariate approximation ratio Eq. (34):
`((2 - θ) * Real.exp θ - 1) / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)`. -/
noncomputable def aidedApproxRatio (θ : ℝ) : ℝ :=
  ((2 - θ) * Real.exp θ - 1) / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)
/-- Unfolding equation for `aidedApproxRatio`. -/
theorem aidedApproxRatio_def (θ : ℝ) : aidedApproxRatio θ =
    ((2 - θ) * Real.exp θ - 1) / (Real.exp 1 + (3 - θ) * Real.exp θ - 3) := by rfl
/-- Positivity bound `(3 - θ) * Real.exp θ - 3 ≥ 0` for all `θ ∈ [0, 1]`. -/
theorem three_sub_mul_exp_sub_three_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (3 - θ) * Real.exp θ - 3 := by
  nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp θ] : 1 + θ ≤ Real.exp θ)
    (by linarith [hθ.2] : 0 ≤ 3 - θ), hθ.1, hθ.2]
/-- Strict positivity of the denominator of `aidedApproxRatio θ` on `θ ∈ [0, 1]`. -/
theorem aidedApproxRatio_denom_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.exp 1 + (3 - θ) * Real.exp θ - 3 := by
  linarith [three_sub_mul_exp_sub_three_nonneg hθ, Real.exp_pos 1]
/-- Nonnegativity of the numerator `(2 - θ) * Real.exp θ - 1` on `θ ∈ [0, 1]`. -/
theorem aidedApproxRatio_num_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (2 - θ) * Real.exp θ - 1 := by
  nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp θ] : 1 + θ ≤ Real.exp θ)
    (by linarith [hθ.2] : 0 ≤ 2 - θ), hθ.1, hθ.2]

/-- The univariate approximation ratio Eq. (34) strictly exceeds `0.385` for all
`θ ∈ [0.35, 0.40]`. -/
theorem aidedApproxRatio_gt_0385_on_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (35 / 100 : ℝ) (40 / 100)) :
    (385 / 1000 : ℝ) < aidedApproxRatio θ := by
  have hθ0 : 0 ≤ θ := by linarith [hθ.1]
  rw [aidedApproxRatio_def, lt_div_iff₀ (aidedApproxRatio_denom_pos ⟨hθ0, by linarith [hθ.2]⟩)]
  have hexp_lb : 1 + θ + θ ^ 2 / 2 + θ ^ 3 / 6 ≤ Real.exp θ := by
    have hsum := Real.sum_le_exp_of_nonneg hθ0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, pow_one, Nat.factorial_succ,
      Nat.reduceMul] at hsum; linarith
  have he1 : Real.exp 1 < 27182818286 / 10000000000 := by
    simpa only [show (27182818286 / 10000000000 : ℝ) = 2.7182818286 by norm_num] using
      Real.exp_one_lt_d9
  have hcoef : 0 < (2 - θ) - (385 / 1000 : ℝ) * (3 - θ) := by linarith [hθ.1, hθ.2]
  set u := θ - 372 / 1000; have hu1 : -(28 / 1000 : ℝ) ≤ u := by dsimp [u]; linarith [hθ.1]
  have hu2 : u ≤ 28 / 1000 := by dsimp [u]; linarith [hθ.2]
  have hu_sq : u ^ 2 ≤ (28 / 1000 : ℝ) ^ 2 := by nlinarith
  have hu_4 : u ^ 4 ≤ (28 / 1000 : ℝ) ^ 4 := by nlinarith [sq_nonneg (u ^ 2)]
  have hpoly : (385 / 1000 : ℝ) * (27182818286 / 10000000000 - 3) + 1 <
      ((2 - θ) - (385 / 1000 : ℝ) * (3 - θ)) * (1 + θ + θ ^ 2 / 2 + θ ^ 3 / 6) := by
    rw [show ((2 - θ) - (385 / 1000 : ℝ) * (3 - θ)) * (1 + θ + θ ^ 2 / 2 + θ ^ 3 / 6) =
      (1395903724259 / 1562500000000 : ℝ) + (-5497387 / 1562500000 : ℝ) * u +
        (-5795077 / 12500000 : ℝ) * u ^ 2 + (-23939 / 75000 : ℝ) * u ^ 3 +
        (-41 / 400 : ℝ) * u ^ 4 by dsimp [u]; ring]
    linarith [hu1, hu2, hu_sq, (by nlinarith [sq_nonneg u] : -(28 / 1000 : ℝ) ^ 3 ≤ u ^ 3),
      (by nlinarith [sq_nonneg u] : u ^ 3 ≤ (28 / 1000 : ℝ) ^ 3), hu_4]
  linarith [mul_le_mul_of_nonneg_left hexp_lb hcoef.le]

/-- Non-strict version of `aidedApproxRatio_gt_0385_on_Icc`. -/
theorem aidedApproxRatio_ge_0385_on_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (35 / 100 : ℝ) (40 / 100)) :
    (385 / 1000 : ℝ) ≤ aidedApproxRatio θ := (aidedApproxRatio_gt_0385_on_Icc hθ).le

/-- At `θ = 0.372`, `aidedApproxRatio (372 / 1000) > 0.385`. -/
theorem aidedApproxRatio_0372_gt_0385 : (385 / 1000 : ℝ) < aidedApproxRatio (372 / 1000) :=
  aidedApproxRatio_gt_0385_on_Icc ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2307_09616
end
