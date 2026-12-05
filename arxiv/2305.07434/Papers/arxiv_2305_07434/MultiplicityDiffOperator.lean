module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.ComplexLaplace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Multiplicity Differentiation Operator Identity (`Eq. (7)`)

Formalizes Eq. `(7)` (`eqn:diff:property`, `Univariate_integral_reduced.tex:400-408`) and
disproves both typographical errors in the printed formula.

## Main declarations

* `Papers.«arxiv-2305.07434».scaledTiltedPDF`,
  `Papers.«arxiv-2305.07434».scaledTiltedPDF_eq_sphere_integral`
* `Papers.«arxiv-2305.07434».centralDiffOp`, `Papers.«arxiv-2305.07434».noncentralDiffOp`
* `Papers.«arxiv-2305.07434».diff_property_repaired`
* `Papers.«arxiv-2305.07434».centralDiffOpPrinted`,
  `Papers.«arxiv-2305.07434».diff_property_printed_missing_half_disproof`,
  `Papers.«arxiv-2305.07434».diff_property_printed_wrong_sign_disproof`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2305_07434

section Helpers

private lemma forall_update {ι : Type*} [DecidableEq ι] (P : ι → ℝ → Prop) {f : ι → ℝ}
    {i : ι} {t : ℝ} (ht : P i t) (hf : ∀ j ≠ i, P j (f j)) (j : ι) :
    P j (Function.update f i t j) := by
  by_cases hj : j = i
  · rw [hj, Function.update_self]; exact ht
  · rw [Function.update_of_ne hj]; exact hf j hj

private lemma le_update {ι : Type*} [DecidableEq ι] {a f : ι → ℝ} {i : ι} {t : ℝ}
    (ht : a i ≤ t) (hf : ∀ j, a j ≤ f j) (j : ι) : a j ≤ Function.update f i t j := by
  by_cases hj : j = i <;> [simpa [hj] using ht; simpa [hj] using hf j]

private lemma update_le {ι : Type*} [DecidableEq ι] {f b : ι → ℝ} {i : ι} {t : ℝ}
    (ht : t ≤ b i) (hf : ∀ j, f j ≤ b j) (j : ι) : Function.update f i t j ≤ b j := by
  by_cases hj : j = i <;> [simpa [hj] using ht; simpa [hj] using hf j]

private lemma pos_update {ι : Type*} [DecidableEq ι] {f : ι → ℝ} {i : ι} {t : ℝ}
    (ht : 0 < t) (hf : ∀ j, 0 < f j) (j : ι) : 0 < Function.update f i t j := by
  by_cases hj : j = i <;> [simpa [hj] using ht; simpa [hj] using hf j]

private lemma nonneg_update {ι : Type*} [DecidableEq ι] {f : ι → ℝ} {i : ι} {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ j, 0 ≤ f j) (j : ι) : 0 ≤ Function.update f i t j := by
  by_cases hj : j = i <;> [simpa [hj] using ht; simpa [hj] using hf j]

private lemma iteratedDeriv_of_hasDerivAt_family {U : Set ℝ} (hU : IsOpen U)
    (G : ℕ → ℝ → ℝ) (hG : ∀ q, ∀ t ∈ U, HasDerivAt (G q) (G (q + 1) t) t) :
    ∀ m, ∀ t ∈ U, iteratedDeriv m (G 0) t = G m t
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    rw [iteratedDeriv_succ, (Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (hU.mem_nhds ht)
      (iteratedDeriv_of_hasDerivAt_family hU G hG m))), (hG m t ht).deriv]

private def expSqrtCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => -(m : ℝ) * expSqrtCoeff m 0
  | m + 1, k + 1 =>
    ((k + 1 : ℝ) / 2 - m) * expSqrtCoeff m (k + 1) + (1 / 2 : ℝ) * expSqrtCoeff m k

private lemma expSqrtCoeff_eq_zero_of_lt : ∀ {m k : ℕ}, m < k → expSqrtCoeff m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, hmk => by
    simp only [expSqrtCoeff, expSqrtCoeff_eq_zero_of_lt (m := m) (k := k + 1) (by omega),
      expSqrtCoeff_eq_zero_of_lt (Nat.succ_lt_succ_iff.mp hmk), mul_zero, add_zero]

private def expSqrtFormula (m : ℕ) (c u : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), expSqrtCoeff m k * (c * Real.sqrt u) ^ k) *
    u⁻¹ ^ m * Real.exp (c * Real.sqrt u)

private lemma hasDerivAt_expSqrtFormula (m : ℕ) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ expSqrtFormula m c t) (expSqrtFormula (m + 1) c u) u := by
  let w : ℝ := c * Real.sqrt u
  have hw : HasDerivAt (fun t ↦ c * Real.sqrt t) (w / 2 * u⁻¹) u :=
    ((Real.hasDerivAt_sqrt hu.ne').const_mul c).congr_deriv (by
      dsimp [w]; field_simp [hu.ne', (Real.sqrt_pos.mpr hu).ne']; rw [Real.sq_sqrt hu.le])
  have hpow : ∀ k : ℕ, HasDerivAt (fun t ↦ (c * Real.sqrt t) ^ k)
      ((k : ℝ) / 2 * w ^ k * u⁻¹) u := fun k ↦ by
    cases k with
    | zero => simpa using hasDerivAt_const u (1 : ℝ)
    | succ k => refine (hw.pow (k + 1)).congr_deriv ?_; dsimp [w]; push_cast; rw [pow_succ]; ring
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (m + 1)) ↦
    (hpow k).const_mul (expSqrtCoeff m k)
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ m) (-(m : ℝ) * u⁻¹ ^ (m + 1)) u := by
    cases m with
    | zero => simpa using hasDerivAt_const u (1 : ℝ)
    | succ m =>
      exact (((hasDerivAt_id u).inv hu.ne').pow (m + 1)).congr_deriv (by
        simp only [Pi.inv_apply, id_eq, Nat.add_sub_cancel, pow_succ]; ring)
  refine ((hsum.mul hinv).mul hw.exp).congr_deriv ?_
  dsimp only [expSqrtFormula]
  have hA : ∑ k ∈ Finset.range (m + 2), expSqrtCoeff (m + 1) k * w ^ k =
      ∑ k ∈ Finset.range (m + 1), ((k : ℝ) / 2 - m) * expSqrtCoeff m k * w ^ k +
      ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) * expSqrtCoeff m k * w ^ (k + 1) := by
    rw [Finset.sum_range_succ']; simp only [expSqrtCoeff, pow_zero, add_mul,
      Finset.sum_add_distrib]
    have h0 : ∑ k ∈ Finset.range (m + 1),
        ((k + 1 : ℝ) / 2 - m) * expSqrtCoeff m (k + 1) * w ^ (k + 1) =
        ∑ k ∈ Finset.range (m + 1), ((k : ℝ) / 2 - m) * expSqrtCoeff m k * w ^ k -
          (-(m : ℝ) * expSqrtCoeff m 0 * 1) := by
      rw [Finset.sum_range_succ, expSqrtCoeff_eq_zero_of_lt (Nat.lt_succ_self m),
        mul_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp [pow_zero]
    rw [h0]; ring
  have h12 : (∑ k ∈ Finset.range (m + 1), expSqrtCoeff m k * ((k : ℝ) / 2 * w ^ k * u⁻¹)) *
        u⁻¹ ^ m + (∑ k ∈ Finset.range (m + 1), expSqrtCoeff m k * w ^ k) *
        (-(m : ℝ) * u⁻¹ ^ (m + 1)) =
      (∑ k ∈ Finset.range (m + 1), ((k : ℝ) / 2 - m) * expSqrtCoeff m k * w ^ k) *
        u⁻¹ ^ (m + 1) := by
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ u⁻¹ m]; ring
  have h3 : (∑ k ∈ Finset.range (m + 1), expSqrtCoeff m k * w ^ k) * u⁻¹ ^ m *
        (Real.exp w * (w / 2 * u⁻¹)) =
      (∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) * expSqrtCoeff m k * w ^ (k + 1)) *
        u⁻¹ ^ (m + 1) * Real.exp w := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ w k, pow_succ u⁻¹ m]; ring
  change (_ * _ + _ * _) * Real.exp w + _ * _ * (Real.exp w * (w / 2 * u⁻¹)) = _
  rw [h12, h3, hA, add_mul, add_mul]

private lemma norm_expSqrtFormula_le (m : ℕ) {a b u s L : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (hub : u ≤ b) (hs : 0 < s) (hL : |L| ≤ 1) :
    ‖expSqrtFormula m (2 * Real.sqrt s * L) u‖ ≤
      ((∑ k ∈ Finset.range (m + 1), |expSqrtCoeff m k| * (2 * Real.sqrt b) ^ k) * a⁻¹ ^ m) *
        (1 + s) ^ m * Real.exp (2 * Real.sqrt b * Real.sqrt s) := by
  have hu : 0 < u := lt_of_lt_of_le ha hau
  have hsqrt : Real.sqrt s ≤ 1 + s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hc : |2 * Real.sqrt s * L * Real.sqrt u| ≤ 2 * Real.sqrt b * Real.sqrt s := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (Real.sqrt_nonneg u)]
    calc 2 * Real.sqrt s * |L| * Real.sqrt u ≤ 2 * Real.sqrt s * 1 * Real.sqrt b := by gcongr
      _ = 2 * Real.sqrt b * Real.sqrt s := by ring
  dsimp only [expSqrtFormula]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_pos (inv_pos.mpr hu)]
  have hsum : |∑ k ∈ Finset.range (m + 1),
      expSqrtCoeff m k * (2 * Real.sqrt s * L * Real.sqrt u) ^ k| ≤
      (∑ k ∈ Finset.range (m + 1), |expSqrtCoeff m k| * (2 * Real.sqrt b) ^ k) * (1 + s) ^ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_; rw [abs_mul, abs_pow]
    have hk' := (pow_le_pow_left₀ (abs_nonneg _) hc k).trans ((mul_pow _ _ _).trans_le
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        (by positivity)))
    calc |expSqrtCoeff m k| * |2 * Real.sqrt s * L * Real.sqrt u| ^ k
        ≤ |expSqrtCoeff m k| * ((2 * Real.sqrt b) ^ k * (1 + s) ^ m) := by gcongr
      _ = _ := by ring
  have hp : u⁻¹ ^ m ≤ a⁻¹ ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr hu.le) (inv_anti₀ ha hau) m
  have he : Real.exp (2 * Real.sqrt s * L * Real.sqrt u) ≤
      Real.exp (2 * Real.sqrt b * Real.sqrt s) := Real.exp_le_exp.mpr ((le_abs_self _).trans hc)
  calc _ ≤ ((∑ k ∈ Finset.range (m + 1), |expSqrtCoeff m k| * (2 * Real.sqrt b) ^ k) *
          (1 + s) ^ m) * a⁻¹ ^ m * Real.exp (2 * Real.sqrt b * Real.sqrt s) := by gcongr
    _ = _ := by ring

private lemma iteratedDeriv_rpow_neg_add (m : ℕ) (α k : ℝ) {x : ℝ} (hx : 0 < x + k) :
    iteratedDeriv m (fun t : ℝ ↦ (t + k) ^ (-α)) x =
      (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (α + j)) * (x + k) ^ (-(α + m)) := by
  simpa using iteratedDeriv_of_hasDerivAt_family
    (isOpen_lt continuous_const (continuous_id.add continuous_const))
    (fun q t ↦ (-1 : ℝ) ^ q * (∏ j ∈ Finset.range q, (α + j)) * (t + k) ^ (-(α + q)))
    (fun q t ht ↦ by
      refine ((((hasDerivAt_id' t).add_const k).rpow_const
        (Or.inl (mem_ofPred_eq.mp ht).ne')).const_mul _).congr_deriv ?_
      rw [Finset.prod_range_succ, pow_succ]
      rw [show -(α + (q : ℝ)) - 1 = -(α + ((q + 1 : ℕ) : ℝ)) by push_cast; ring]
      ring)
    m x hx

private lemma foldr_stepDiff_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coeff : ι → ℝ) (m : ι → ℕ) (L : List ι) (hL : L.Nodup) (C : ℝ) (g : ι → ℝ → ℝ)
    (x : ι → ℝ) :
    L.foldr (fun i (G : (ι → ℝ) → ℝ) (y : ι → ℝ) ↦
        coeff i * iteratedDeriv (m i) (fun t ↦ G (Function.update y i t)) (y i))
      (fun w ↦ C * ∏ j : ι, g j (w j)) x =
      C * ∏ j : ι, if j ∈ L then coeff j * iteratedDeriv (m j) (g j) (x j) else g j (x j) := by
  induction L generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hL
    simp only [List.foldr_cons]
    have hfun : (fun t : ℝ ↦ l.foldr (fun k (G : (ι → ℝ) → ℝ) (y : ι → ℝ) ↦ coeff k *
          iteratedDeriv (m k) (fun z ↦ G (Function.update y k z)) (y k))
        (fun w ↦ C * ∏ j : ι, g j (w j)) (Function.update x i t)) =
        fun t : ℝ ↦ (C * ∏ j ∈ Finset.univ.erase i,
          if j ∈ l then coeff j * iteratedDeriv (m j) (g j) (x j) else g j (x j)) * g i t := by
      funext t; rw [ih hl (Function.update x i t),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [hi, ↓reduceIte, Function.update_self]
      rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring
    have hprod_erase :
        (∏ j ∈ Finset.univ.erase i,
          if j ∈ l then coeff j * iteratedDeriv (m j) (g j) (x j) else g j (x j)) =
        ∏ j ∈ Finset.univ.erase i,
          if j ∈ i :: l then coeff j * iteratedDeriv (m j) (g j) (x j) else g j (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [List.mem_cons, Finset.ne_of_mem_erase hj]
    rw [hfun, iteratedDeriv_const_mul_field,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hprod_erase]
    simp only [List.mem_cons, true_or, ↓reduceIte]
    ring

private lemma foldr_congr_open {ι : Type*} [DecidableEq ι]
    (step : ι → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ)
    (hstep : ∀ i G₁ G₂ x,
      ((fun t ↦ G₁ (Function.update x i t)) =ᶠ[𝓝 (x i)] fun t ↦ G₂ (Function.update x i t)) →
      step i G₁ x = step i G₂ x)
    (L : List ι) (hL : L.Nodup) (U : ι → Set ℝ) (hU : ∀ i ∈ L, IsOpen (U i))
    (F₁ F₂ : (ι → ℝ) → ℝ) (x : ι → ℝ) (hx : ∀ i ∈ L, x i ∈ U i)
    (hF : ∀ y, (∀ i ∈ L, y i ∈ U i) → (∀ i ∉ L, y i = x i) → F₁ y = F₂ y) :
    L.foldr step F₁ x = L.foldr step F₂ x := by
  induction L generalizing x with
  | nil => exact hF x (fun _ h ↦ by simp at h) fun _ _ ↦ rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hL
    simp only [List.foldr_cons]
    refine hstep i _ _ x (Filter.Eventually.mono
      ((hU i (List.mem_cons_self ..)).mem_nhds (hx i (List.mem_cons_self ..))) fun t ht ↦
      ih hl (fun j hj ↦ hU j (List.mem_cons_of_mem i hj)) (Function.update x i t)
        (fun j hj ↦ by
          rw [Function.update_of_ne (fun h ↦ by subst h; exact hi hj)]
          exact hx j (List.mem_cons_of_mem i hj))
        fun y hyU hyout ↦ hF y (fun j hj ↦ ?_) (fun j hj ↦ ?_))
    · rcases List.mem_cons.mp hj with rfl | hjl
      · rw [hyout j hi, Function.update_self]; exact ht
      · exact hyU j hjl
    · rw [hyout j fun h ↦ hj (List.mem_cons_of_mem i h),
        Function.update_of_ne fun h ↦ by subst h; exact hj (List.mem_cons_self ..)]

end Helpers

section ScaledTiltedPDF

/-- Normalized and exponentially tilted density
`f_{θ, 2√v, n}(s) * (∏ θ_i^{-n_i/2}) * exp(∑ v_i / θ_i)` on `∀ i, 0 ≤ v i`, vanishing
otherwise. -/
def scaledTiltedPDF {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (v : ι → ℝ) (s : ℝ) : ℝ := by
  classical
  exact if ∀ i : ι, 0 ≤ v i then
    chiSquaredLinCombPDFReal θ n (fun i ↦ 2 * Real.sqrt (v i)) s *
      (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, v i / θ i)
  else 0

/-- Unfolding lemma for `scaledTiltedPDF`. -/
theorem scaledTiltedPDF_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (v : ι → ℝ)
    (s : ℝ) :
    scaledTiltedPDF θ n v s = by
      classical
      exact if ∀ i : ι, 0 ≤ v i then
        chiSquaredLinCombPDFReal θ n (fun i ↦ 2 * Real.sqrt (v i)) s *
          (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, v i / θ i)
      else 0 := by
  rw [scaledTiltedPDF]

/-- Evaluation of `scaledTiltedPDF` when all tilt parameters `v i` are nonnegative. -/
@[simp]
theorem scaledTiltedPDF_of_nonneg {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (s : ℝ) :
    scaledTiltedPDF θ n v s =
      chiSquaredLinCombPDFReal θ n (fun i ↦ 2 * Real.sqrt (v i)) s *
        (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, v i / θ i) := by
  classical
  rw [scaledTiltedPDF_def]
  simp [hv]

private abbrev Sph {ι : Type*} [Fintype ι] (n : ι → ℕ) :=
  sphere (0 : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) 1

private abbrev spMeas {ι : Type*} [Fintype ι] (n : ι → ℕ) : Measure (Sph n) :=
  (volume : Measure (EuclideanSpace ℝ (Σ i : ι, Fin (n i)))).toSphere

private lemma compactSpace_sph {ι : Type*} [Fintype ι] (n : ι → ℕ) : CompactSpace (Sph n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private lemma isFiniteMeasure_spMeas {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    IsFiniteMeasure (spMeas n) :=
  ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩

private def blockSq {ι : Type*} [Fintype ι] {n : ι → ℕ} (x : Sph n) (i : ι) : ℝ :=
  ∑ j : Fin (n i), (x : EuclideanSpace ℝ (Σ k : ι, Fin (n k))) ⟨i, j⟩ ^ 2

private def blockLin {ι : Type*} [Fintype ι] {n : ι → ℕ} (x : Sph n) (i : ι) : ℝ :=
  (∑ j : Fin (n i), (x : EuclideanSpace ℝ (Σ k : ι, Fin (n k))) ⟨i, j⟩) / Real.sqrt (n i)

private lemma blockSq_nonneg {ι : Type*} [Fintype ι] {n : ι → ℕ} (x : Sph n) (i : ι) :
    0 ≤ blockSq x i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_blockSq_eq_one {ι : Type*} [Fintype ι] {n : ι → ℕ} (x : Sph n) :
    ∑ i : ι, blockSq x i = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Σ i : ι, Fin (n i)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma] at hx

private lemma blockSq_le_one {ι : Type*} [Fintype ι] {n : ι → ℕ} (x : Sph n) (i : ι) :
    blockSq x i ≤ 1 := by
  classical
  exact (Finset.single_le_sum (fun k _ ↦ blockSq_nonneg x k) (Finset.mem_univ i)).trans_eq
    (sum_blockSq_eq_one x)

private lemma abs_blockLin_le_one {ι : Type*} [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (x : Sph n) (i : ι) : |blockLin x i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, blockLin, div_pow, Real.sq_sqrt (Nat.cast_nonneg (n i))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n i)))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ (x : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) ⟨i, j⟩)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  exact (div_le_one ((Nat.cast_pos (α := ℝ)).mpr (hn i))).mpr
    (hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (blockSq_le_one x i)))

/-- Spherical Fisher–Bingham integral representation of `scaledTiltedPDF` on
`Metric.sphere (0 : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) 1`. -/
theorem scaledTiltedPDF_eq_sphere_integral {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {s : ℝ} (hs : 0 < s) :
    scaledTiltedPDF θ n v s =
      (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2) *
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) 1,
          (∏ i : ι, Real.exp (-s * θ i * ∑ j : Fin (n i),
              (x : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) ⟨i, j⟩ ^ 2)) *
            (∏ i : ι, Real.exp (2 * Real.sqrt s *
              ((∑ j : Fin (n i),
                (x : EuclideanSpace ℝ (Σ i : ι, Fin (n i))) ⟨i, j⟩) / Real.sqrt (n i)) *
              Real.sqrt (v i)))
          ∂(volume : Measure (EuclideanSpace ℝ (Σ i : ι, Fin (n i)))).toSphere := by
  classical
  rw [scaledTiltedPDF_of_nonneg θ n hv s,
    chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn _ hs]
  have hprod : (∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← Real.rpow_add (hθ i), add_neg_cancel, Real.rpow_zero]
  have hexp : Real.exp (-∑ i : ι, (2 * Real.sqrt (v i)) ^ 2 / (4 * θ i)) *
      Real.exp (∑ i : ι, v i / θ i) = 1 := by
    rw [← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    convert Real.exp_zero
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hv i)]; field_simp [(hθ i).ne']; ring
  let κ := Σ i : ι, Fin (n i)
  have hfb : fisherBinghamConst (Matrix.diagonal fun p : κ ↦ s * θ p.1)
      (WithLp.toLp 2 fun p : κ ↦ Real.sqrt s * (2 * Real.sqrt (v p.1)) / Real.sqrt (n p.1)) =
      ∫ x : Sph n, (∏ i : ι, Real.exp (-s * θ i * blockSq x i)) *
          (∏ i : ι, Real.exp (2 * Real.sqrt s * blockLin x i * Real.sqrt (v i))) ∂spMeas n := by
    rw [fisherBinghamConst_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ)
      (fun p : κ ↦ s * θ p.1) (x : EuclideanSpace ℝ κ)
    simp only [RCLike.re_to_real] at hdiag
    change ⟪(Matrix.diagonal fun p : κ ↦ s * θ p.1).toEuclideanLin (x : EuclideanSpace ℝ κ),
        (x : EuclideanSpace ℝ κ)⟫_ℝ =
      ∑ p : κ, ‖(x : EuclideanSpace ℝ κ) p‖ ^ 2 * (s * θ p.1) at hdiag
    dsimp only
    rw [fisherBinghamWeight_def, real_inner_comm, hdiag, PiLp.inner_apply]
    dsimp only [κ]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs,
      ← Real.exp_sum, ← Real.exp_add, Fintype.sum_sigma]
    congr 1; simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [blockSq, blockLin, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfb]
  calc _ = ((∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * (∏ i : ι, θ i ^ (-((n i : ℝ) / 2)))) *
          (Real.exp (-∑ i : ι, (2 * Real.sqrt (v i)) ^ 2 / (4 * θ i)) *
            Real.exp (∑ i : ι, v i / θ i)) *
          (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2 *
            s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
            ∫ x : Sph n, (∏ i : ι, Real.exp (-s * θ i * blockSq x i)) *
              (∏ i : ι, Real.exp (2 * Real.sqrt s * blockLin x i * Real.sqrt (v i)))
              ∂spMeas n) := by ring
    _ = _ := by rw [hprod, hexp, one_mul, one_mul]; rfl

private lemma integral_Ioi_exp_neg_natCast_mul_tilted_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) *
        (chiSquaredLinCombPDFReal θ n γ s *
          (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i))) =
      ∏ i : ι, (θ i + k) ^ (-((n i : ℝ) / 2)) * Real.exp ((γ i ^ 2 / 4) / (θ i + k)) := by
  have hk : ∀ i : ι, -(θ i) < (k : ℝ) := fun i ↦
    lt_of_lt_of_le (neg_lt_zero.mpr (hθ i)) (Nat.cast_nonneg k)
  rw [show (fun s : ℝ ↦ Real.exp (-(k : ℝ) * s) * (chiSquaredLinCombPDFReal θ n γ s *
        (∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i)))) =
      fun s ↦ ((∏ i : ι, θ i ^ (-((n i : ℝ) / 2))) * Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i))) *
        (Real.exp (-(k : ℝ) * s) * chiSquaredLinCombPDFReal θ n γ s) from funext fun _ ↦ by ring,
    integral_const_mul, integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ hk,
    Real.exp_sum, Finset.prod_mul_distrib, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hθk : 0 < θ i + k := by linarith [hk i]
  rw [Real.div_rpow (hθ i).le hθk.le, Real.rpow_neg (hθ i).le, Real.rpow_neg hθk.le]
  have h1 : (θ i ^ ((n i : ℝ) / 2))⁻¹ * (θ i ^ ((n i : ℝ) / 2) / (θ i + k) ^ ((n i : ℝ) / 2)) =
      ((θ i + k) ^ ((n i : ℝ) / 2))⁻¹ := by
    field_simp [(Real.rpow_pos_of_pos (hθ i) _).ne']
  have h2 : γ i ^ 2 / (4 * θ i) + γ i ^ 2 / (4 * θ i) * (θ i / (θ i + k) - 1) =
      γ i ^ 2 / 4 / (θ i + k) := by
    field_simp [(hθ i).ne', hθk.ne']; ring
  rw [h1, ← Real.exp_add, h2]

/-- Laplace transform of `scaledTiltedPDF` at `k : ℕ`. -/
theorem integral_Ioi_exp_neg_natCast_mul_scaledTiltedPDF {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * scaledTiltedPDF θ n v s =
      ∏ i : ι, (θ i + k) ^ (-((n i : ℝ) / 2)) * Real.exp (v i / (θ i + k)) := by
  simp_rw [scaledTiltedPDF_of_nonneg θ n hv]
  have hsq : (fun i : ι ↦ (2 * Real.sqrt (v i)) ^ 2 / (4 * θ i)) = fun i ↦ v i / θ i := by
    funext i; rw [mul_pow, Real.sq_sqrt (hv i)]; ring
  have hsq' : ∀ i : ι, ((2 * Real.sqrt (v i)) ^ 2 / 4) / (θ i + k) = v i / (θ i + k) := fun i ↦ by
    rw [mul_pow, Real.sq_sqrt (hv i)]; ring
  simpa [hsq, hsq'] using integral_Ioi_exp_neg_natCast_mul_tilted_aux hθ hn
    (fun i ↦ 2 * Real.sqrt (v i)) k

end ScaledTiltedPDF

section MultiplicityOperators

private def centralFactor (n₀ r : ℕ) : ℝ :=
  (∏ k ∈ Finset.range r, ((n₀ : ℝ) / 2 + k))⁻¹ * (-1 : ℝ) ^ r

private abbrev ncStep {ι : Type*} [DecidableEq ι] (r : ι → ℕ) (i : ι)
    (G : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)

private abbrev cStep {ι : Type*} [DecidableEq ι] (n₀ r : ι → ℕ) (i : ι)
    (G : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  centralFactor (n₀ i) (r i) * iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)

/-- Central multiplicity-raising differential operator `D'` acting sequentially on `θ' i` over
`i ∈ S₁` (`Univariate_integral_reduced.tex:405`, with the repaired `n₀_i / 2 + k` factors). -/
def centralDiffOp {ι : Type*} [DecidableEq ι] (S₁ : Finset ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ :=
  S₁.toList.foldr (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
    centralFactor (n₀ i) (r i) * iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i))
    F θ

/-- Unfolding lemma for `centralDiffOp`. -/
theorem centralDiffOp_def {ι : Type*} [DecidableEq ι] (S₁ : Finset ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    centralDiffOp S₁ r n₀ F θ = S₁.toList.foldr (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
      (∏ k ∈ Finset.range (r i), ((n₀ i : ℝ) / 2 + k))⁻¹ * (-1 : ℝ) ^ (r i) *
        iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)) F θ := by
  rw [centralDiffOp]; simp only [centralFactor]

/-- Noncentral multiplicity-raising differential operator `D` acting sequentially on `v i` over
`i ∉ S₁` (`Univariate_integral_reduced.tex:406`). -/
def noncentralDiffOp {ι : Type*} [Fintype ι] [DecidableEq ι] (S₁ : Finset ι) (r : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (v : ι → ℝ) : ℝ :=
  (Finset.univ \ S₁).toList.foldr (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
    iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)) F v

/-- Unfolding lemma for `noncentralDiffOp`. -/
theorem noncentralDiffOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S₁ : Finset ι) (r : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (v : ι → ℝ) :
    noncentralDiffOp S₁ r F v = (Finset.univ \ S₁).toList.foldr
      (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
        iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)) F v := by
  rw [noncentralDiffOp]

@[simp]
private lemma centralDiffOp_empty {ι : Type*} [DecidableEq ι] (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) : centralDiffOp ∅ r n₀ F θ = F θ := by
  rw [centralDiffOp_def, Finset.toList_empty, List.foldr_nil]

@[simp]
private lemma centralDiffOp_singleton {ι : Type*} [DecidableEq ι] (i : ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    centralDiffOp {i} r n₀ F θ =
      (∏ k ∈ Finset.range (r i), ((n₀ i : ℝ) / 2 + k))⁻¹ * (-1 : ℝ) ^ (r i) *
        iteratedDeriv (r i) (fun t ↦ F (Function.update θ i t)) (θ i) := by
  rw [centralDiffOp_def, Finset.toList_singleton, List.foldr_cons, List.foldr_nil]

@[simp]
private lemma noncentralDiffOp_empty_fin_one (r : Fin 1 → ℕ) (F : (Fin 1 → ℝ) → ℝ)
    (v : Fin 1 → ℝ) :
    noncentralDiffOp ∅ r F v =
      iteratedDeriv (r 0) (fun t ↦ F (Function.update v 0 t)) (v 0) := by
  rw [noncentralDiffOp_def, Finset.sdiff_empty, Finset.univ_unique, Fin.default_eq_zero,
    Finset.toList_singleton, List.foldr_cons, List.foldr_nil]

private lemma integrableOn_Ioi_rpow_mul_one_add_pow_exp_neg_mul {α c : ℝ} (hα : 0 < α)
    (hc : 0 < c) (D : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 + s) ^ D * Real.exp (-c * s)) (Ioi 0) := by
  have h1 : ∀ β : ℝ, 0 < β →
      IntegrableOn (fun s : ℝ ↦ s ^ (β - 1) * Real.exp (-c * s)) (Ioi 0) := fun β hβ ↦ by
    have hmap := ((integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent hβ)).comp_mul_left' hc.ne'
    have hpre : (fun s : ℝ ↦ ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x) * x ^ (β - 1))
        (c * s)) = (Ioi (0 : ℝ)).indicator fun s ↦ Real.exp (-(c * s)) * (c * s) ^ (β - 1) := by
      funext s; by_cases hs : 0 < s
      · simp [Set.indicator_of_mem, hs, mul_pos hc hs]
      · have : ¬ 0 < c * s := fun h ↦ hs (pos_of_mul_pos_right h hc.le)
        simp [Set.indicator_of_notMem, hs, this]
    rw [hpre, integrable_indicator_iff measurableSet_Ioi] at hmap
    refine (hmap.const_mul (c ^ (-(β - 1)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hs).le, Real.rpow_neg hc.le]
    field_simp [(Real.rpow_pos_of_pos hc _).ne']
  refine (integrable_finsetSum (Finset.range (D + 1)) fun d _ ↦
    (h1 (α + d) (by positivity)).const_mul (D.choose d : ℝ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [add_comm 1 s, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [one_pow, mul_one, ← Real.rpow_natCast s d, show α + (d : ℝ) - 1 = (α - 1) + d by ring,
    Real.rpow_add (mem_Ioi.mp hs)]; ring

private def ncKernel {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (v : ι → ℝ) (s : ℝ) (x : Sph n₀) :
    ℝ := ∏ j : ι, expSqrtFormula (r j) (2 * Real.sqrt s * blockLin x j) (v j)

private def cKernelPure {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (θ : ι → ℝ) (s : ℝ) (x : Sph n₀) :
    ℝ := ∏ i : ι, (-s * blockSq x i) ^ (r i) * Real.exp (-s * θ i * blockSq x i)

private def sphereInt {ι : Type*} [Fintype ι] (n₀ r_c r_nc : ι → ℕ) (θ v : ι → ℝ)
    (s : ℝ) : ℝ :=
  (Real.pi ^ (-((∑ i : ι, (n₀ i : ℝ)) / 2)) / 2) * s ^ ((∑ i : ι, (n₀ i : ℝ)) / 2 - 1) *
    ∫ x : Sph n₀, cKernelPure n₀ r_c θ s x * ncKernel n₀ r_nc v s x ∂spMeas n₀

private lemma scaledTiltedPDF_eq_sphereInt {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {s : ℝ} (hs : 0 < s) :
    scaledTiltedPDF θ n₀ v s = sphereInt n₀ (fun _ ↦ 0) (fun _ ↦ 0) θ v s := by
  rw [scaledTiltedPDF_eq_sphere_integral hθ hn₀ hv hs]; dsimp [sphereInt]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [cKernelPure, ncKernel, expSqrtFormula, expSqrtCoeff, blockSq, blockLin,
    pow_zero, one_mul, mul_one, zero_add, Finset.range_one, Finset.sum_singleton]

private lemma continuous_blockSq {ι : Type*} [Fintype ι] {n₀ : ι → ℕ} (i : ι) :
    Continuous fun x : Sph n₀ ↦ blockSq x i :=
  continuous_finsetSum _ fun j _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Σ k : ι, Fin (n₀ k) ↦ ℝ) ⟨i, j⟩).comp
      continuous_subtype_val).pow 2

private lemma continuous_blockLin {ι : Type*} [Fintype ι] {n₀ : ι → ℕ} (j : ι) :
    Continuous fun x : Sph n₀ ↦ blockLin x j :=
  (continuous_finsetSum _ fun k _ ↦ (PiLp.continuous_apply 2
    (fun _ : Σ i : ι, Fin (n₀ i) ↦ ℝ) ⟨j, k⟩).comp continuous_subtype_val).div_const _

private lemma continuous_ncKernel {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (v : ι → ℝ) :
    Continuous fun p : ℝ × Sph n₀ ↦ ncKernel n₀ r v p.1 p.2 :=
  continuous_finsetProd _ fun j _ ↦ by
    have hc : Continuous fun p : ℝ × Sph n₀ ↦ 2 * Real.sqrt p.1 * blockLin p.2 j :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).mul
        ((continuous_blockLin j).comp continuous_snd)
    exact ((continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((hc.mul continuous_const).pow k)).mul_const _).mul
      (Real.continuous_exp.comp (hc.mul continuous_const))

private lemma continuous_cKernelPure {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (θ : ι → ℝ) :
    Continuous fun p : ℝ × Sph n₀ ↦ cKernelPure n₀ r θ p.1 p.2 :=
  continuous_finsetProd _ fun i _ ↦
    ((continuous_fst.neg.mul ((continuous_blockSq i).comp continuous_snd)).pow _).mul
      (Real.continuous_exp.comp
        ((continuous_fst.neg.mul_const (θ i)).mul ((continuous_blockSq i).comp continuous_snd)))

private lemma continuous_ncKernel_fixed {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (v : ι → ℝ)
    (s : ℝ) : Continuous fun x : Sph n₀ ↦ ncKernel n₀ r v s x :=
  continuous_finsetProd _ fun j _ ↦
    ((continuous_finsetSum _ fun k _ ↦ continuous_const.mul (((continuous_const.mul
      (continuous_blockLin j)).mul continuous_const).pow k)).mul_const _).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_blockLin j)).mul continuous_const))

private lemma continuous_cKernelPure_fixed {ι : Type*} [Fintype ι] (n₀ r : ι → ℕ) (θ : ι → ℝ)
    (s : ℝ) : Continuous fun x : Sph n₀ ↦ cKernelPure n₀ r θ s x :=
  continuous_finsetProd _ fun i _ ↦ ((continuous_const.mul (continuous_blockSq i)).pow _).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_blockSq i)))

private lemma continuousOn_sphereInt {ι : Type*} [Fintype ι] (n₀ r_c r_nc : ι → ℕ)
    (θ v : ι → ℝ) : ContinuousOn (sphereInt n₀ r_c r_nc θ v) (Ioi 0) := by
  have := compactSpace_sph n₀; have := isFiniteMeasure_spMeas n₀
  exact (continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (mem_Ioi.mp hs).ne')).mul
    (continuousOn_integral_of_compact_support isCompact_univ
      ((continuous_cKernelPure n₀ r_c θ).mul (continuous_ncKernel n₀ r_nc v)).continuousOn
      fun _ _ _ hx ↦ absurd (mem_univ _) hx)

private lemma hasDerivAt_ncKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (n₀ r_nc : ι → ℕ)
    (i : ι) (v : ι → ℝ) (m : ℕ) {s t : ℝ} (ht : 0 < t) (x : Sph n₀) :
    HasDerivAt (fun z ↦ ncKernel n₀ (Function.update r_nc i m) (Function.update v i z) s x)
      (ncKernel n₀ (Function.update r_nc i (m + 1)) (Function.update v i t) s x) t := by
  have h : ∀ q z, ncKernel n₀ (Function.update r_nc i q) (Function.update v i z) s x =
      expSqrtFormula q (2 * Real.sqrt s * blockLin x i) z * ∏ j ∈ Finset.univ.erase i,
        expSqrtFormula (r_nc j) (2 * Real.sqrt s * blockLin x j) (v j) := fun q z ↦ by
    dsimp [ncKernel]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [show (fun z ↦ ncKernel n₀ (Function.update r_nc i m) (Function.update v i z) s x) =
      fun z ↦ expSqrtFormula m (2 * Real.sqrt s * blockLin x i) z * _ from funext (h m),
    h (m + 1) t]
  exact (hasDerivAt_expSqrtFormula m (2 * Real.sqrt s * blockLin x i) ht).mul_const _

private lemma hasDerivAt_cKernelPure {ι : Type*} [Fintype ι] [DecidableEq ι] (n₀ r_c : ι → ℕ)
    (i : ι) (θ : ι → ℝ) (m : ℕ) (s t : ℝ) (x : Sph n₀) :
    HasDerivAt (fun z ↦ cKernelPure n₀ (Function.update r_c i m) (Function.update θ i z) s x)
      (cKernelPure n₀ (Function.update r_c i (m + 1)) (Function.update θ i t) s x) t := by
  have h : ∀ q z, cKernelPure n₀ (Function.update r_c i q) (Function.update θ i z) s x =
      ((-s * blockSq x i) ^ q * Real.exp (-s * blockSq x i * z)) * ∏ j ∈ Finset.univ.erase i,
        (-s * blockSq x j) ^ (r_c j) * Real.exp (-s * θ j * blockSq x j) := fun q z ↦ by
    dsimp [cKernelPure]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, show -s * z * blockSq x i = -s * blockSq x i * z by ring]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [show (fun z ↦ cKernelPure n₀ (Function.update r_c i m) (Function.update θ i z) s x) =
      fun z ↦ ((-s * blockSq x i) ^ m * Real.exp (-s * blockSq x i * z)) * _ from funext (h m),
    h (m + 1) t]
  exact ((((hasDerivAt_id t).const_mul (-s * blockSq x i)).exp.const_mul _).mul_const
    _).congr_deriv (by simp only [id_eq, pow_succ]; ring)

private lemma exists_bound_cKernelPure_ncKernel {ι : Type*} [Fintype ι] [Nonempty ι]
    {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i) (r_c r_nc : ι → ℕ) {θ_lo : ι → ℝ}
    (hθ_lo : ∀ i, 0 < θ_lo i) {v₀ : ι → ℝ} (_hv₀ : ∀ i, 0 ≤ v₀ i)
    (hvR : ∀ j, r_nc j ≠ 0 → 0 < v₀ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ,
      ∀ {θ' v : ι → ℝ}, (∀ i, θ_lo i ≤ θ' i) → (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 2 * v₀ i) →
        (∀ j, r_nc j ≠ 0 → v₀ j / 2 ≤ v j) → ∀ {s : ℝ}, 0 < s → ∀ x : Sph n₀,
          ‖cKernelPure n₀ r_c θ' s x * ncKernel n₀ r_nc v s x‖ ≤
            C * (1 + s) ^ D * Real.exp
              (-((Finset.univ.inf' Finset.univ_nonempty θ_lo) / 2) * s) := by
  let mθ : ℝ := Finset.univ.inf' Finset.univ_nonempty θ_lo
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ_lo
  have hmθ : 0 < mθ := by dsimp [mθ]; rw [hi₀]; exact hθ_lo i₀
  let C_nc : ι → ℝ := fun j ↦ if r_nc j = 0 then 1 else
    (∑ k ∈ Finset.range (r_nc j + 1),
      |expSqrtCoeff (r_nc j) k| * (2 * Real.sqrt (2 * v₀ j)) ^ k) * (v₀ j / 2)⁻¹ ^ r_nc j
  let B : ℝ := ∑ j : ι, 2 * Real.sqrt (2 * v₀ j)
  have hCnc : ∀ j, 0 ≤ C_nc j := fun j ↦ by
    by_cases hj : r_nc j = 0
    · simp only [C_nc, hj, ↓reduceIte]; exact zero_le_one
    · have := (hvR j hj).le; simp only [C_nc, hj, ↓reduceIte]; positivity
  have hprod_Cnc : 0 ≤ ∏ j : ι, C_nc j := Finset.prod_nonneg fun j _ ↦ hCnc j
  refine ⟨(∏ j : ι, C_nc j) * Real.exp (B ^ 2 / (2 * mθ)),
    mul_nonneg hprod_Cnc (Real.exp_pos _).le, (∑ i : ι, r_c i) + ∑ j : ι, r_nc j,
    fun {θ' v} hθ' _ hv_ub hv_lb {s} hs x ↦ ?_⟩
  have hc_prod : ‖cKernelPure n₀ r_c θ' s x‖ ≤
      (1 + s) ^ (∑ i : ι, r_c i) * Real.exp (-mθ * s) := by
    refine (norm_prod _ _).trans_le ((Finset.prod_le_prod₀
      (g := fun i : ι ↦ (1 + s) ^ (r_c i) * Real.exp (-s * mθ * blockSq x i))
      (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_pow,
        neg_mul, abs_neg, abs_mul, abs_of_pos hs, abs_of_nonneg (blockSq_nonneg x i)]
      exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hs.le (blockSq_nonneg x i))
          (by linarith [mul_le_of_le_one_right hs.le (blockSq_le_one x i)]) _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left
          ((Finset.inf'_le θ_lo (Finset.mem_univ i)).trans (hθ' i))
          (neg_nonpos.mpr hs.le)) (blockSq_nonneg x i)))
        (Real.exp_pos _).le (by positivity)
    · simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum,
        ← Finset.mul_sum, sum_blockSq_eq_one x, mul_one, show -s * mθ = -mθ * s by ring]
  have hnc_prod : ‖ncKernel n₀ r_nc v s x‖ ≤
      (∏ j : ι, C_nc j) * (1 + s) ^ (∑ j : ι, r_nc j) * Real.exp (B * Real.sqrt s) := by
    refine (norm_prod _ _).trans_le ((Finset.prod_le_prod₀
      (g := fun j : ι ↦ C_nc j * (1 + s) ^ (r_nc j) *
        Real.exp (2 * Real.sqrt (2 * v₀ j) * Real.sqrt s))
      (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans_eq ?_)
    · by_cases hj : r_nc j = 0
      · simp only [C_nc, hj, ↓reduceIte, expSqrtFormula, zero_add, Finset.range_one,
          Finset.sum_singleton, expSqrtCoeff, pow_zero, mul_one, one_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : 2 * Real.sqrt s * blockLin x j ≤ 2 * Real.sqrt s := mul_le_of_le_one_right
          (by positivity) ((le_abs_self _).trans (abs_blockLin_le_one hn₀ x j))
        have h2 : Real.sqrt (v j) ≤ Real.sqrt (2 * v₀ j) := Real.sqrt_le_sqrt (hv_ub j)
        exact Real.exp_le_exp.mpr (by
          calc 2 * Real.sqrt s * blockLin x j * Real.sqrt (v j)
              ≤ 2 * Real.sqrt s * Real.sqrt (v j) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
            _ ≤ 2 * Real.sqrt s * Real.sqrt (2 * v₀ j) := by gcongr
            _ = 2 * Real.sqrt (2 * v₀ j) * Real.sqrt s := by ring)
      · simp only [C_nc, hj, ↓reduceIte]
        exact norm_expSqrtFormula_le (r_nc j) (half_pos (hvR j hj)) (hv_lb j hj) (hv_ub j)
          hs (abs_blockLin_le_one hn₀ x j)
    · dsimp only [B]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum,
        ← Finset.sum_mul]
  have hcomp : -mθ * s + B * Real.sqrt s ≤ B ^ 2 / (2 * mθ) + -(mθ / 2) * s := by
    have hsq : 0 ≤ (mθ / 2) * (Real.sqrt s - B / mθ) ^ 2 := by positivity
    rw [sub_sq, Real.sq_sqrt hs.le] at hsq
    have : (mθ / 2) * (s - 2 * Real.sqrt s * (B / mθ) + (B / mθ) ^ 2) =
        (mθ / 2) * s - B * Real.sqrt s + B ^ 2 / (2 * mθ) := by field_simp [hmθ.ne']
    linarith
  rw [norm_mul]
  calc ‖cKernelPure n₀ r_c θ' s x‖ * ‖ncKernel n₀ r_nc v s x‖
      ≤ ((1 + s) ^ (∑ i, r_c i) * Real.exp (-mθ * s)) *
          ((∏ j, C_nc j) * (1 + s) ^ (∑ j, r_nc j) * Real.exp (B * Real.sqrt s)) := by gcongr
    _ = (∏ j, C_nc j) * ((1 + s) ^ ((∑ i, r_c i) + ∑ j, r_nc j) *
          Real.exp (-mθ * s + B * Real.sqrt s)) := by rw [pow_add, Real.exp_add]; ring
    _ ≤ (∏ j, C_nc j) * ((1 + s) ^ ((∑ i, r_c i) + ∑ j, r_nc j) *
          Real.exp (B ^ 2 / (2 * mθ) + -(mθ / 2) * s)) := by gcongr
    _ = (∏ j, C_nc j) * Real.exp (B ^ 2 / (2 * mθ)) * (1 + s) ^ ((∑ i, r_c i) + ∑ j, r_nc j) *
          Real.exp (-(mθ / 2) * s) := by rw [Real.exp_add]; ring

private lemma exists_Ioi_bound_sphereInt {ι : Type*} [Fintype ι] [Nonempty ι]
    {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i) (r_c r_nc : ι → ℕ) {θ_lo : ι → ℝ}
    (hθ_lo : ∀ i, 0 < θ_lo i) {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hvR : ∀ j, r_nc j ≠ 0 → 0 < v₀ j) (k : ℕ) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ {θ' v : ι → ℝ}, (∀ i, θ_lo i ≤ θ' i) → (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 2 * v₀ i) →
        (∀ j, r_nc j ≠ 0 → v₀ j / 2 ≤ v j) → ∀ {s : ℝ}, 0 < s →
          ‖Real.exp (-(k : ℝ) * s) * sphereInt n₀ r_c r_nc θ' v s‖ ≤ bound s := by
  have := isFiniteMeasure_spMeas n₀
  obtain ⟨C, _, D, hle⟩ := exists_bound_cKernelPure_ncKernel hn₀ r_c r_nc hθ_lo hv₀ hvR
  have hN₀ : 0 < ∑ i : ι, (n₀ i : ℝ) :=
    Finset.sum_pos (fun i _ ↦ (Nat.cast_pos (α := ℝ)).mpr (hn₀ i)) Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ_lo
  have hmθ : 0 < Finset.univ.inf' Finset.univ_nonempty θ_lo := by rw [hi₀]; exact hθ_lo i₀
  let C' : ℝ :=
    (Real.pi ^ (-((∑ i : ι, (n₀ i : ℝ)) / 2)) / 2) * (C * (spMeas n₀ Set.univ).toReal)
  refine ⟨fun s ↦ C' * (s ^ ((∑ i : ι, (n₀ i : ℝ)) / 2 - 1) * (1 + s) ^ D *
      Real.exp (-(Finset.univ.inf' Finset.univ_nonempty θ_lo / 2) * s)),
    (integrableOn_Ioi_rpow_mul_one_add_pow_exp_neg_mul (by positivity) (half_pos hmθ) D).const_mul
      C', fun {θ' v} hθ' hv_nn hv_ub hv_lb {s} hs ↦ ?_⟩
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hs.le))).trans ?_
  dsimp only [sphereInt]; rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  calc _ ≤ (Real.pi ^ (-((∑ i, (n₀ i : ℝ)) / 2)) / 2) * s ^ ((∑ i, (n₀ i : ℝ)) / 2 - 1) *
          (C * (1 + s) ^ D * Real.exp (-(Finset.univ.inf' Finset.univ_nonempty θ_lo / 2) * s) *
          (spMeas n₀ Set.univ).toReal) := mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦
          hle hθ' hv_nn hv_ub hv_lb hs x)) (by positivity)
    _ = _ := by dsimp [C']; ring

private lemma hasDerivAt_sphere_integral {ι : Type*} [Fintype ι] {n₀ : ι → ℕ}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ} (hu : u ∈ U) (F F' : ℝ → Sph n₀ → ℝ)
    (hF_cont : ∀ t, Continuous (F t)) (hF'_cont : Continuous (F' u))
    {C : ℝ} (hbd : ∀ x, ∀ t ∈ U, ‖F' t x‖ ≤ C)
    (hdiff : ∀ x, ∀ t ∈ U, HasDerivAt (fun z ↦ F z x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x, F t x ∂spMeas n₀) (∫ x, F' u x ∂spMeas n₀) u := by
  have := compactSpace_sph n₀; have := isFiniteMeasure_spMeas n₀
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hu)
    (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont.aestronglyMeasurable) (Filter.Eventually.of_forall hbd) (integrable_const _)
    (Filter.Eventually.of_forall hdiff)).2

private lemma hasDerivAt_sphereInt_nc {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {θ' : ι → ℝ} (hθ' : ∀ i, 0 < θ' i) {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i)
    (r_c r_nc : ι → ℕ) (i : ι) {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hvR : ∀ j, j ≠ i → r_nc j ≠ 0 → 0 < v j) (m : ℕ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt
      (fun t ↦ sphereInt n₀ r_c (Function.update r_nc i m) θ' (Function.update v i t) s)
      (sphereInt n₀ r_c (Function.update r_nc i (m + 1)) θ' (Function.update v i u) s) u := by
  let v₀ : ι → ℝ := Function.update v i u
  obtain ⟨C, -, D, hC⟩ := exists_bound_cKernelPure_ncKernel hn₀ r_c
    (Function.update r_nc i (m + 1)) hθ' (v₀ := v₀) (nonneg_update hu.le hv) fun j hj ↦ by
      dsimp only [v₀]
      by_cases hji : j = i
      · subst hji; simpa using hu
      · simpa [hji] using hvR j hji (by simpa [hji] using hj)
  have hcont : ∀ q t, Continuous (fun x : Sph n₀ ↦ cKernelPure n₀ r_c θ' s x *
      ncKernel n₀ (Function.update r_nc i q) (Function.update v i t) s x) := fun q t ↦
    (continuous_cKernelPure_fixed n₀ r_c θ' s).mul
      (continuous_ncKernel_fixed n₀ (Function.update r_nc i q) (Function.update v i t) s)
  refine (hasDerivAt_sphere_integral (U := Ioo (u / 2) (2 * u)) isOpen_Ioo
    ⟨half_lt_self hu, by linarith⟩ _ _ (hcont m) (hcont (m + 1) u)
    (C := C * (1 + s) ^ D * Real.exp (-((Finset.univ.inf' Finset.univ_nonempty θ') / 2) * s))
    (fun x t ht ↦ hC (fun _ ↦ le_rfl) (nonneg_update (by linarith [ht.1]) hv)
      (fun j ↦ by
        dsimp only [v₀]
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; linarith [ht.2]
        · simp only [Function.update_of_ne hji]; linarith [hv j])
      (fun j _ ↦ by
        dsimp only [v₀]
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; linarith [ht.1]
        · simp only [Function.update_of_ne hji]; linarith [hv j]) hs x)
    (fun x t ht ↦ (hasDerivAt_ncKernel n₀ r_nc i v m (by linarith [ht.1]) x).const_mul
      _)).const_mul _

private lemma hasDerivAt_sphereInt_c {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i) (r_c r_nc : ι → ℕ) (i : ι)
    {θ : ι → ℝ} (hθ : ∀ j, 0 < θ j) {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hvR : ∀ j, r_nc j ≠ 0 → 0 < v j) (m : ℕ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt
      (fun t ↦ sphereInt n₀ (Function.update r_c i m) r_nc (Function.update θ i t) v s)
      (sphereInt n₀ (Function.update r_c i (m + 1)) r_nc (Function.update θ i u) v s) u := by
  let θ_lo : ι → ℝ := Function.update θ i (u / 2)
  obtain ⟨C, -, D, hC⟩ := exists_bound_cKernelPure_ncKernel hn₀ (Function.update r_c i (m + 1)) r_nc
    (pos_update (half_pos hu) hθ) hv hvR
  have hcont : ∀ q t, Continuous (fun x : Sph n₀ ↦
      cKernelPure n₀ (Function.update r_c i q) (Function.update θ i t) s x *
        ncKernel n₀ r_nc v s x) := fun q t ↦
    (continuous_cKernelPure_fixed n₀ (Function.update r_c i q) (Function.update θ i t) s).mul
      (continuous_ncKernel_fixed n₀ r_nc v s)
  refine (hasDerivAt_sphere_integral (U := Ioi (u / 2)) isOpen_Ioi (half_lt_self hu) _ _
    (hcont m) (hcont (m + 1) u)
    (C := C * (1 + s) ^ D * Real.exp
      (-((Finset.univ.inf' Finset.univ_nonempty θ_lo) / 2) * s))
    (fun x t ht ↦ hC (θ' := Function.update θ i t) (v := v)
      (fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [(mem_Ioi.mp ht).le]
        · simp [hji])
      hv (fun j ↦ by linarith [hv j]) (fun j _ ↦ by linarith [hv j]) hs x)
    (fun x t _ ↦ (hasDerivAt_cKernelPure n₀ r_c i θ m s t x).mul_const _)).const_mul _

private lemma iteratedDeriv_Ioi_exp_mul_of_family {U : Set ℝ} (hU : IsOpen U)
    (G : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (hcont : ∀ q, ∀ t ∈ U, ContinuousOn (G q t) (Ioi 0))
    (hbd : ∀ q, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ t ∈ U, ∀ {s : ℝ}, 0 < s → ‖Real.exp (-(k : ℝ) * s) * G q t s‖ ≤ bound s)
    (hdiff : ∀ q, ∀ t ∈ U, ∀ {s : ℝ}, 0 < s →
      HasDerivAt (fun u ↦ G q u s) (G (q + 1) t s) t) :
    ∀ m, ∀ t ∈ U,
      iteratedDeriv m (fun u ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G 0 u s) t =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G m t s := by
  have hint : ∀ q, ∀ t ∈ U,
      Integrable (fun s ↦ Real.exp (-(k : ℝ) * s) * G q t s) (volume.restrict (Ioi 0)) :=
    fun q t ht ↦ by
      obtain ⟨bd, hbd_int, hbd_le⟩ := hbd q
      exact hbd_int.mono' (((Real.continuous_exp.comp
        (continuous_const_mul (-(k : ℝ)))).continuousOn.mul
          (hcont q t ht)).aestronglyMeasurable measurableSet_Ioi)
        (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun s hs ↦
          hbd_le t ht (mem_Ioi.mp hs))
  refine iteratedDeriv_of_hasDerivAt_family hU
    (fun q u ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G q u s) fun q t₀ ht₀ ↦ ?_
  obtain ⟨bd, hbd_int, hbd_le⟩ := hbd (q + 1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t s ↦ Real.exp (-(k : ℝ) * s) * G (q + 1) t s) (hU.mem_nhds ht₀)
    (Filter.Eventually.mono (hU.mem_nhds ht₀) fun t ht ↦ (hint q t ht).aestronglyMeasurable)
    (hint q t₀ ht₀) (hint (q + 1) t₀ ht₀).aestronglyMeasurable
    (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun s hs t ht ↦
      hbd_le t ht (mem_Ioi.mp hs))
    hbd_int (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun s hs t ht ↦
      (hdiff q t ht (mem_Ioi.mp hs)).const_mul _)).2

private lemma foldr_nc_spec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {θ' : ι → ℝ} (hθ' : ∀ i, 0 < θ' i) {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i) (r : ι → ℕ)
    (L : List ι) (hL : L.Nodup) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hvL : ∀ i ∈ L, 0 < v i) :
    (∀ {s : ℝ}, 0 < s → L.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v =
      sphereInt n₀ (fun _ ↦ 0) (fun j ↦ if j ∈ L then r j else 0) θ' v s) ∧
    (∀ k : ℕ, ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) *
        L.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v =
      L.foldr (ncStep r) (fun w ↦ ∫ s in Ioi (0 : ℝ),
        Real.exp (-(k : ℝ) * s) * scaledTiltedPDF θ' n₀ w s) v) := by
  induction L generalizing v with
  | nil =>
    refine ⟨fun {s} hs ↦ ?_, fun _ ↦ by simp⟩
    rw [List.foldr_nil, scaledTiltedPDF_eq_sphereInt hθ' hn₀ hv hs]
    simp only [List.not_mem_nil, ↓reduceIte]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hL
    have hvi := hvL i (List.mem_cons_self ..)
    let r_l : ι → ℕ := fun j ↦ if j ∈ l then r j else 0
    let G : ℕ → ℝ → ℝ → ℝ := fun q t s ↦
      sphereInt n₀ (fun _ ↦ 0) (Function.update r_l i q) θ' (Function.update v i t) s
    have hr0 : Function.update r_l i 0 = r_l := Function.update_eq_self_iff.mpr (by simp [r_l, hi])
    have hr_cons : Function.update r_l i (r i) = fun j ↦ if j ∈ i :: l then r j else 0 := by
      ext j; by_cases hj : j = i <;> simp [r_l, hj]
    have hG_deriv : ∀ q, ∀ t ∈ Ioi (0 : ℝ), ∀ {s : ℝ}, 0 < s →
        HasDerivAt (fun z ↦ G q z s) (G (q + 1) t s) t := fun q t ht {s} hs ↦ by
      have hhd := hasDerivAt_sphereInt_nc hθ' hn₀ (fun _ ↦ 0) r_l i
        (nonneg_update (mem_Ioi.mp ht).le hv) (fun j hji hj ↦ by
          rw [Function.update_of_ne hji]
          exact hvL j (List.mem_cons_of_mem i (by by_contra hn; simp [r_l, hn] at hj)))
        q (u := t) hs ht
      dsimp only [G]; simpa only [Function.update_idem] using hhd
    have h1 : ∀ {s : ℝ}, 0 < s →
        (i :: l).foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v = G (r i) (v i) s :=
      fun {s} hs ↦ by
        have hEq : (fun t ↦ l.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s)
            (Function.update v i t)) =ᶠ[𝓝 (v i)] fun t ↦ G 0 t s :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds hvi) fun t ht ↦ by
            dsimp only [G]; rw [hr0]
            exact (ih hl (nonneg_update (mem_Ioi.mp ht).le hv) fun j hj ↦ by
              rw [Function.update_of_ne (fun h ↦ by subst h; exact hi hj)]
              exact hvL j (List.mem_cons_of_mem i hj)).1 hs
        have hid := iteratedDeriv_of_hasDerivAt_family isOpen_Ioi _
          (fun q t ht ↦ hG_deriv q t ht hs) (r i) (v i) hvi
        rw [List.foldr_cons]; dsimp only [ncStep]; rw [hEq.iteratedDeriv_eq (r i), hid]
    refine ⟨fun {s} hs ↦ (h1 hs).trans (by dsimp [G]; rw [hr_cons, Function.update_eq_self]),
      fun k ↦ ?_⟩
    have hLHS : ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) *
          (i :: l).foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G (r i) (v i) s :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [h1 (mem_Ioi.mp hs)]
    have hRHS : (fun t : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G 0 t s) =ᶠ[𝓝 (v i)]
        fun t ↦ l.foldr (ncStep r) (fun w ↦ ∫ s in Ioi (0 : ℝ),
          Real.exp (-(k : ℝ) * s) * scaledTiltedPDF θ' n₀ w s) (Function.update v i t) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hvi) fun t ht ↦ by
        have ht_nn := nonneg_update (i := i) (mem_Ioi.mp ht).le hv
        have ht_l : ∀ j ∈ l, 0 < Function.update v i t j := fun j hj ↦ by
          rw [Function.update_of_ne (fun h ↦ by subst h; exact hi hj)]
          exact hvL j (List.mem_cons_of_mem i hj)
        dsimp only
        rw [← (ih hl ht_nn ht_l).2 k]
        exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          dsimp only [G]; rw [hr0, (ih hl ht_nn ht_l).1 (mem_Ioi.mp hs)]
    have hid := iteratedDeriv_Ioi_exp_mul_of_family (U := Ioo (v i / 2) (2 * v i)) isOpen_Ioo G k
      (fun _ _ _ ↦ continuousOn_sphereInt n₀ _ _ θ' _)
      (fun q ↦ by
        obtain ⟨bd, hbd_int, hbd_le⟩ := exists_Ioi_bound_sphereInt hn₀ (fun _ ↦ 0)
          (Function.update r_l i q) hθ' hv (fun j hj ↦ by
            by_cases hji : j = i; · exact hji ▸ hvi
            · exact hvL j (List.mem_cons_of_mem i (by by_contra hn; simp [r_l, hji, hn] at hj))) k
        exact ⟨bd, hbd_int, fun t ht {s} hs ↦ hbd_le (fun _ ↦ le_rfl)
          (nonneg_update (by linarith [ht.1]) hv) (update_le ht.2.le fun j ↦ by linarith [hv j])
          (fun j _ ↦ by
            by_cases hji : j = i
            · subst hji; simpa using ht.1.le
            · simpa [hji] using half_le_self (hv j)) hs⟩)
      (fun q t ht {s} hs ↦ hG_deriv q t (mem_Ioi.mpr (by linarith [ht.1, hvi])) hs)
      (r i) (v i) ⟨half_lt_self hvi, by linarith⟩
    rw [hLHS, ← hid, hRHS.iteratedDeriv_eq (r i)]; rfl

private lemma foldr_c_spec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i) (r : ι → ℕ) (L_c L_nc : List ι) (hLc : L_c.Nodup)
    (hLnc : L_nc.Nodup) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hvL : ∀ j ∈ L_nc, 0 < v j) :
    (∀ {s : ℝ}, 0 < s →
      L_c.foldr (cStep n₀ r) (fun θ' ↦
          L_nc.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v) θ =
        (L_c.map fun i ↦ centralFactor (n₀ i) (r i)).prod *
          sphereInt n₀ (fun i ↦ if i ∈ L_c then r i else 0)
            (fun j ↦ if j ∈ L_nc then r j else 0) θ v s) ∧
    (∀ k : ℕ, ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) *
        L_c.foldr (cStep n₀ r) (fun θ' ↦
          L_nc.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v) θ =
      L_c.foldr (cStep n₀ r) (fun θ' ↦ L_nc.foldr (ncStep r) (fun w ↦
        ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * scaledTiltedPDF θ' n₀ w s) v) θ) := by
  induction L_c generalizing θ with
  | nil =>
    refine ⟨fun {s} hs ↦ ?_, fun k ↦ ?_⟩
    · simp only [List.foldr_nil, List.map_nil, List.prod_nil, one_mul, List.not_mem_nil, ↓reduceIte]
      exact (foldr_nc_spec hθ hn₀ r L_nc hLnc hv hvL).1 hs
    · simp only [List.foldr_nil]; exact (foldr_nc_spec hθ hn₀ r L_nc hLnc hv hvL).2 k
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hLc
    let r_l : ι → ℕ := fun q ↦ if q ∈ l then r q else 0
    let r_nc : ι → ℕ := fun j ↦ if j ∈ L_nc then r j else 0
    let P_l : ℝ := (l.map fun q ↦ centralFactor (n₀ q) (r q)).prod
    let G : ℕ → ℝ → ℝ → ℝ := fun q t s ↦
      sphereInt n₀ (Function.update r_l i q) r_nc (Function.update θ i t) v s
    have hr0 : Function.update r_l i 0 = r_l := Function.update_eq_self_iff.mpr (by simp [r_l, hi])
    have hr_cons : Function.update r_l i (r i) = fun q ↦ if q ∈ i :: l then r q else 0 := by
      ext q; by_cases hq : q = i <;> simp [r_l, hq]
    have hvR : ∀ j, r_nc j ≠ 0 → 0 < v j := fun j hj ↦
      hvL j (by by_contra hn; simp [r_nc, hn] at hj)
    have hG_deriv : ∀ q, ∀ t ∈ Ioi (0 : ℝ), ∀ {s : ℝ}, 0 < s →
        HasDerivAt (fun z ↦ G q z s) (G (q + 1) t s) t := fun q t ht {s} hs ↦
      hasDerivAt_sphereInt_c hn₀ r_l r_nc i (θ := θ) hθ hv hvR q (u := t) hs ht
    have h1 : ∀ {s : ℝ}, 0 < s → (i :: l).foldr (cStep n₀ r) (fun θ' ↦
          L_nc.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v) θ =
        centralFactor (n₀ i) (r i) * P_l * G (r i) (θ i) s := fun {s} hs ↦ by
      have hEq : (fun t ↦ l.foldr (cStep n₀ r) (fun θ' ↦
            L_nc.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v)
            (Function.update θ i t)) =ᶠ[𝓝 (θ i)] fun t ↦ P_l * G 0 t s :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (hθ i)) fun t ht ↦ by
          dsimp only [G]; rw [hr0]
          exact (ih hl (pos_update (i := i) (mem_Ioi.mp ht) hθ)).1 hs
      have hid := iteratedDeriv_of_hasDerivAt_family isOpen_Ioi _
        (fun q t ht ↦ hG_deriv q t ht hs) (r i) (θ i) (hθ i)
      rw [List.foldr_cons]; dsimp only [cStep]
      rw [hEq.iteratedDeriv_eq (r i), iteratedDeriv_const_mul_field, hid]; ring
    refine ⟨fun {s} hs ↦ (h1 hs).trans ?_, fun k ↦ ?_⟩
    · dsimp only [G, P_l]; rw [hr_cons, Function.update_eq_self, List.map_cons, List.prod_cons]
    · let θ_lo : ι → ℝ := Function.update θ i (θ i / 2)
      have hθ_lo : ∀ j, 0 < θ_lo j := pos_update (half_pos (hθ i)) hθ
      have hLHS : ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) *
            (i :: l).foldr (cStep n₀ r) (fun θ' ↦
              L_nc.foldr (ncStep r) (fun w ↦ scaledTiltedPDF θ' n₀ w s) v) θ =
          centralFactor (n₀ i) (r i) * P_l *
            ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G (r i) (θ i) s := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [h1 (mem_Ioi.mp hs)]; ring
      have hRHS : (fun t : ℝ ↦ P_l * ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * G 0 t s) =ᶠ[𝓝
            (θ i)] fun t ↦ l.foldr (cStep n₀ r) (fun θ' ↦ L_nc.foldr (ncStep r) (fun w ↦
            ∫ s in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * s) * scaledTiltedPDF θ' n₀ w s) v)
            (Function.update θ i t) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (hθ i)) fun t ht ↦ by
          have hθt : ∀ j, 0 < Function.update θ i t j := pos_update (i := i) (mem_Ioi.mp ht) hθ
          dsimp only
          rw [← (ih hl hθt).2 k, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
            dsimp only [G, P_l]; rw [hr0, (ih hl hθt).1 (mem_Ioi.mp hs)]; ring
      have hid := iteratedDeriv_Ioi_exp_mul_of_family (U := Ioi (θ i / 2)) isOpen_Ioi G k
        (fun _ _ _ ↦ continuousOn_sphereInt n₀ _ r_nc _ v)
        (fun q ↦ by
          obtain ⟨bd, hbd_int, hbd_le⟩ := exists_Ioi_bound_sphereInt hn₀
            (Function.update r_l i q) r_nc hθ_lo hv hvR k
          exact ⟨bd, hbd_int, fun t ht {s} hs ↦ hbd_le
            (le_update (by dsimp only [θ_lo]; rw [Function.update_self]; exact (mem_Ioi.mp ht).le)
              (update_le (by linarith [hθ i]) fun _ ↦ le_rfl))
            hv (fun j ↦ by linarith [hv j]) (fun j _ ↦ by linarith [hv j]) hs⟩)
        (fun q t ht {s} hs ↦ hG_deriv q t (lt_trans (half_pos (hθ i)) ht) hs)
        (r i) (θ i) (half_lt_self (hθ i))
      rw [hLHS, mul_assoc, ← hid, ← iteratedDeriv_const_mul_field, hRHS.iteratedDeriv_eq (r i)]; rfl

/-- **Equation `(7)` (`eqn:diff:property`, repaired)**
(`Univariate_integral_reduced.tex:400-408`): for positive weights `θ`, positive base
multiplicities `n₀`, multiplicity increments `r`, central partition `S₁` (`∀ i ∈ S₁, γ i = 0`,
`∀ i ∉ S₁, γ i ≠ 0`), and `s > 0`, the normalized and exponentially tilted density of
`2 * r + n₀` equals `D D' (scaledTiltedPDF θ' n₀ (γ^2 / 4) s)` evaluated at `θ' = θ`. -/
theorem diff_property_repaired {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (S₁ : Finset ι) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n₀ : ι → ℕ} (hn₀ : ∀ i, 0 < n₀ i)
    (r : ι → ℕ) {γ : ι → ℝ} (hγ₁ : ∀ i ∈ S₁, γ i = 0) (hγ₂ : ∀ i ∉ S₁, γ i ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ (fun i ↦ 2 * r i + n₀ i) γ s *
        (∏ i : ι, θ i ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2))) *
        Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i)) =
      centralDiffOp S₁ r n₀ (fun θ' ↦ noncentralDiffOp S₁ r
        (fun v ↦ scaledTiltedPDF θ' n₀ v s) (fun i ↦ γ i ^ 2 / 4)) θ := by
  let v₀ : ι → ℝ := fun i ↦ γ i ^ 2 / 4
  have hv₀ : ∀ i, 0 ≤ v₀ i := fun i ↦ div_nonneg (sq_nonneg _) (by norm_num)
  have hLc := Finset.nodup_toList S₁; have hLnc := Finset.nodup_toList (Finset.univ \ S₁)
  have hv₀_pos : ∀ j ∈ (Finset.univ \ S₁).toList, 0 < v₀ j := fun j hj ↦
    div_pos (sq_pos_iff.mpr (hγ₂ j (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2))
      (by norm_num)
  have hspec := foldr_c_spec hn₀ r S₁.toList (Finset.univ \ S₁).toList hLc hLnc hθ hv₀ hv₀_pos
  let lhsFn : ℝ → ℝ := fun t ↦ chiSquaredLinCombPDFReal θ (fun i ↦ 2 * r i + n₀ i) γ t *
    (∏ i : ι, θ i ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2))) * Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i))
  let rhsFn : ℝ → ℝ := fun t ↦ centralDiffOp S₁ r n₀
    (fun θ' ↦ noncentralDiffOp S₁ r (fun v ↦ scaledTiltedPDF θ' n₀ v t) v₀) θ
  have hn : ∀ i, 0 < 2 * r i + n₀ i := fun i ↦ Nat.add_pos_right _ (hn₀ i)
  have hcont_lhs : ContinuousOn lhsFn (Ioi 0) :=
    ((continuousOn_chiSquaredLinCombPDFReal_Ioi θ _ γ).mul continuousOn_const).mul
      continuousOn_const
  have hrhs_eq : ∀ t : ℝ, 0 < t → rhsFn t =
      (S₁.toList.map fun i ↦ centralFactor (n₀ i) (r i)).prod *
        sphereInt n₀ (fun i ↦ if i ∈ S₁.toList then r i else 0)
          (fun j ↦ if j ∈ (Finset.univ \ S₁).toList then r j else 0) θ v₀ t := fun t ht ↦ by
    dsimp only [rhsFn]; rw [centralDiffOp_def]; simp_rw [noncentralDiffOp_def]; exact hspec.1 ht
  have hcont_rhs : ContinuousOn rhsFn (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_sphereInt n₀ _ _ θ v₀)).congr
      fun t ht ↦ hrhs_eq t (mem_Ioi.mp ht)
  have hint_lhs : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(k : ℝ) * t) * lhsFn t) (Ioi 0) :=
    fun k ↦ by
      rw [show (fun t ↦ Real.exp (-(k : ℝ) * t) * lhsFn t) = fun t ↦
          ((∏ i : ι, θ i ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2))) *
            Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i))) *
          (Real.exp (-(k : ℝ) * t) * chiSquaredLinCombPDFReal θ _ γ t) from by
        funext t; dsimp [lhsFn]; ring]
      exact ((integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ fun i ↦
        lt_of_lt_of_le (neg_lt_zero.mpr (hθ i)) (Nat.cast_nonneg k)).integrableOn).const_mul _
  have hint_rhs : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(k : ℝ) * t) * rhsFn t) (Ioi 0) :=
    fun k ↦ by
      obtain ⟨bd, hbd_int, hbd_le⟩ := exists_Ioi_bound_sphereInt hn₀ _
        (fun j ↦ if j ∈ (Finset.univ \ S₁).toList then r j else 0) hθ hv₀ (fun j hj ↦
          hv₀_pos j (by by_contra hm; exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hm))) k
      refine (hbd_int.const_mul
        |(S₁.toList.map fun i ↦ centralFactor (n₀ i) (r i)).prod|).mono'
        (((Real.continuous_exp.comp (continuous_const_mul (-(k : ℝ)))).continuousOn.mul
          hcont_rhs).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hrhs_eq t (mem_Ioi.mp ht), mul_left_comm, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbd_le (fun _ ↦ le_rfl) hv₀ (fun j ↦ by linarith [hv₀ j])
        (fun j _ ↦ by linarith [hv₀ j]) (mem_Ioi.mp ht)) (abs_nonneg _)
  refine sub_eq_zero.mp (eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero
    (hcont_lhs.sub hcont_rhs)
    (((hint_lhs 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).sub
      ((hint_rhs 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)) (fun k ↦ ?_) s hs)
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub (hint_lhs k) (hint_rhs k), sub_eq_zero,
    show ∫ t in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * t) * lhsFn t =
      ∏ i : ι, (θ i + k) ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2)) *
        Real.exp (v₀ i / (θ i + k)) from integral_Ioi_exp_neg_natCast_mul_tilted_aux hθ hn γ k,
    show ∫ t in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * t) * rhsFn t = centralDiffOp S₁ r n₀
        (fun θ' ↦ noncentralDiffOp S₁ r (fun v ↦
          ∫ t in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * t) * scaledTiltedPDF θ' n₀ v t) v₀) θ by
      dsimp only [rhsFn]; rw [centralDiffOp_def]; simp_rw [noncentralDiffOp_def]; exact hspec.2 k,
    centralDiffOp_def]
  change _ = S₁.toList.foldr (cStep n₀ r) _ θ
  let g_c : ι → ℝ → ℝ := fun j t ↦ if j ∈ S₁ then (t + k) ^ (-((n₀ j : ℝ) / 2))
    else (t + k) ^ (-(((2 * r j + n₀ j : ℕ) : ℝ) / 2)) * Real.exp (v₀ j / (t + k))
  have hcongr_c := foldr_congr_open (cStep n₀ r)
    (fun i _ _ x h ↦ congrArg (centralFactor (n₀ i) (r i) * ·) (h.iteratedDeriv_eq (r i)))
    S₁.toList hLc (fun _ ↦ Ioi 0) (fun _ _ ↦ isOpen_Ioi)
    (fun θ' ↦ noncentralDiffOp S₁ r
      (fun v ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * t) * scaledTiltedPDF θ' n₀ v t) v₀)
    (fun θ' ↦ 1 * ∏ j : ι, g_c j (θ' j)) θ
    (fun i _ ↦ hθ i) (fun θ' hθ'_in hθ'_out ↦ ?_)
  · rw [hcongr_c, foldr_stepDiff_prod (fun i ↦ centralFactor (n₀ i) (r i)) r S₁.toList hLc 1
      g_c θ, one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S₁
    · simp only [Finset.mem_toList.mpr hj, ↓reduceIte]
      rw [show g_c j = fun t : ℝ ↦ (t + k) ^ (-((n₀ j : ℝ) / 2)) from
          funext fun _ ↦ by dsimp [g_c]; simp [hj],
        iteratedDeriv_rpow_neg_add (r j) ((n₀ j : ℝ) / 2) k (by positivity [hθ j])]
      have hne : ∏ q ∈ Finset.range (r j), ((n₀ j : ℝ) / 2 + q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ by positivity [(Nat.cast_pos (α := ℝ)).mpr (hn₀ j)]
      have hcf : centralFactor (n₀ j) (r j) *
          ((-1 : ℝ) ^ (r j) * ∏ q ∈ Finset.range (r j), ((n₀ j : ℝ) / 2 + q)) = 1 := by
        dsimp [centralFactor]
        rw [mul_assoc, ← mul_assoc ((-1 : ℝ) ^ r j), ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_mul, inv_mul_cancel₀ hne]
      rw [show v₀ j = 0 by simp [v₀, hγ₁ j hj], zero_div, Real.exp_zero, mul_one,
        ← mul_assoc, hcf, one_mul]; congr 1; push_cast; ring
    · simp [g_c, Finset.mem_toList, hj]
  · have hθ' : ∀ j, 0 < θ' j := fun j ↦ by
      by_cases hj : j ∈ S₁.toList; · exact hθ'_in j hj
      · rw [hθ'_out j hj]; exact hθ j
    rw [noncentralDiffOp_def]; change (Finset.univ \ S₁).toList.foldr (ncStep r) _ v₀ = _
    let C_nc : ℝ := ∏ j : ι, (θ' j + k) ^ (-((n₀ j : ℝ) / 2))
    let g_nc : ι → ℝ → ℝ := fun j t ↦ Real.exp (t / (θ' j + k))
    have hstep_eq : ncStep r = fun j (G : (ι → ℝ) → ℝ) (y : ι → ℝ) ↦
        (1 : ℝ) * iteratedDeriv (r j) (fun t ↦ G (Function.update y j t)) (y j) :=
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (one_mul _).symm
    rw [foldr_congr_open (ncStep r) (fun j _ _ x h ↦ h.iteratedDeriv_eq (r j))
        (Finset.univ \ S₁).toList hLnc (fun _ ↦ Ioi 0) (fun _ _ ↦ isOpen_Ioi)
        (fun v ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(k : ℝ) * t) * scaledTiltedPDF θ' n₀ v t)
        (fun v ↦ C_nc * ∏ j : ι, g_nc j (v j)) v₀ hv₀_pos (fun v hv_in hv_out ↦ by
          rw [integral_Ioi_exp_neg_natCast_mul_scaledTiltedPDF hθ' hn₀ (fun j ↦ by
            by_cases hj : j ∈ (Finset.univ \ S₁).toList
            · exact (mem_Ioi.mp (hv_in j hj)).le
            · rw [hv_out j hj]; exact hv₀ j) k, Finset.prod_mul_distrib]),
      hstep_eq,
      foldr_stepDiff_prod (fun _ : ι ↦ (1 : ℝ)) r (Finset.univ \ S₁).toList hLnc C_nc g_nc v₀]
    dsimp only [C_nc]
    simp only [one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S₁
    · simp [g_c, g_nc, hj, (show j ∉ (Finset.univ \ S₁).toList from fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2 hj),
        show v₀ j = 0 by simp [v₀, hγ₁ j hj]]
    · simp only [g_c, hj, ↓reduceIte,
        Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)]
      have hθk : 0 < θ' j + k := by linarith [hθ' j]
      rw [show g_nc j = fun t : ℝ ↦ Real.exp ((θ' j + k)⁻¹ * t) from
          funext fun _ ↦ by dsimp [g_nc]; rw [div_eq_inv_mul],
        show iteratedDeriv (r j) (fun t : ℝ ↦ Real.exp ((θ' j + k)⁻¹ * t)) (v₀ j) =
          (θ' j + k)⁻¹ ^ (r j) * Real.exp ((θ' j + k)⁻¹ * v₀ j) from by simp, ← mul_assoc,
        show (θ' j + k) ^ (-((n₀ j : ℝ) / 2)) * (θ' j + k)⁻¹ ^ (r j) =
          (θ' j + k) ^ (-(((2 * r j + n₀ j : ℕ) : ℝ) / 2)) by
            rw [← Real.rpow_natCast (θ' j + k)⁻¹ (r j), Real.inv_rpow hθk.le,
              ← Real.rpow_neg hθk.le, ← Real.rpow_add hθk]; congr 1; push_cast; ring,
        show (θ' j + k)⁻¹ * v₀ j = v₀ j / (θ' j + k) by ring]

end MultiplicityOperators

section PrintedErrataDisproofs

/-- Printed central differentiation operator `D'` from `Univariate_integral_reduced.tex:405`,
which omits `/ 2` in the denominator factors `n₀_i + k`. -/
def centralDiffOpPrinted {ι : Type*} [DecidableEq ι] (S₁ : Finset ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ :=
  S₁.toList.foldr (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
    (∏ k ∈ Finset.range (r i), ((n₀ i : ℝ) + k))⁻¹ * (-1 : ℝ) ^ (r i) *
      iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)) F θ

/-- Unfolding lemma for `centralDiffOpPrinted`. -/
theorem centralDiffOpPrinted_def {ι : Type*} [DecidableEq ι] (S₁ : Finset ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    centralDiffOpPrinted S₁ r n₀ F θ =
      S₁.toList.foldr (fun i (G : (ι → ℝ) → ℝ) (x : ι → ℝ) ↦
        (∏ k ∈ Finset.range (r i), ((n₀ i : ℝ) + k))⁻¹ * (-1 : ℝ) ^ (r i) *
          iteratedDeriv (r i) (fun t ↦ G (Function.update x i t)) (x i)) F θ := by
  rw [centralDiffOpPrinted]

@[simp]
private lemma centralDiffOpPrinted_empty {ι : Type*} [DecidableEq ι] (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) : centralDiffOpPrinted ∅ r n₀ F θ = F θ := by
  rw [centralDiffOpPrinted_def, Finset.toList_empty, List.foldr_nil]

@[simp]
private lemma centralDiffOpPrinted_singleton {ι : Type*} [DecidableEq ι] (i : ι) (r n₀ : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    centralDiffOpPrinted {i} r n₀ F θ =
      (∏ k ∈ Finset.range (r i), ((n₀ i : ℝ) + k))⁻¹ * (-1 : ℝ) ^ (r i) *
        iteratedDeriv (r i) (fun t ↦ F (Function.update θ i t)) (θ i) := by
  rw [centralDiffOpPrinted_def, Finset.toList_singleton, List.foldr_cons, List.foldr_nil]

/-- **Erratum refutation 1 (missing `/ 2` in `D'`)**: at `ι = Fin 1`, `θ = ![1]`, `n₀ = ![1]`,
`r = ![1]`, `γ = ![0]`, `s = 1`, `S₁ = {0}`, the printed Eq. `(7)` fails by a factor of `2`. -/
theorem diff_property_printed_missing_half_disproof :
    let θ : Fin 1 → ℝ := ![1]; let n₀ : Fin 1 → ℕ := ![1]; let r : Fin 1 → ℕ := ![1]
    let γ : Fin 1 → ℝ := ![0]; let s : ℝ := 1; let S₁ : Finset (Fin 1) := {0}
    chiSquaredLinCombPDFReal θ (fun i ↦ 2 * r i + n₀ i) γ s *
        (∏ i : Fin 1, θ i ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 1, γ i ^ 2 / (4 * θ i)) ≠
      centralDiffOpPrinted S₁ r n₀ (fun θ' ↦ noncentralDiffOp S₁ r (fun v ↦
        chiSquaredLinCombPDFReal θ' n₀ (fun i ↦ 2 * Real.sqrt (v i)) s *
          (∏ i : Fin 1, θ' i ^ (-((n₀ i : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 1, v i / θ' i)) (fun i ↦ γ i ^ 2 / 4)) θ := by
  dsimp only
  have hθ : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hn₀ : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hrep := diff_property_repaired (γ := ![0]) {0} hθ hn₀ ![1]
    (fun i _ ↦ by fin_cases i; rfl) (fun i hi ↦ by fin_cases i; simp at hi) (s := 1) one_pos
  have hpos : 0 < chiSquaredLinCombPDFReal ![1] (fun i ↦ 2 * ![1] i + ![1] i) ![0] 1 *
      (∏ i : Fin 1, (![1] i) ^ (-(((2 * ![1] i + ![1] i : ℕ) : ℝ) / 2))) *
      Real.exp (∑ i : Fin 1, (![0] i) ^ 2 / (4 * ![1] i)) :=
    mul_pos (mul_pos (chiSquaredLinCombPDFReal_pos hθ (fun i ↦ by fin_cases i; norm_num)
      ![0] one_pos) (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _)) (Real.exp_pos _)
  have hrhs_fn : (fun θ' : Fin 1 → ℝ ↦ noncentralDiffOp {0} ![1] (fun v ↦
        chiSquaredLinCombPDFReal θ' ![1] (fun i ↦ 2 * Real.sqrt (v i)) 1 *
          (∏ i : Fin 1, θ' i ^ (-(((![1] i : ℕ) : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 1, v i / θ' i)) (fun i ↦ (![0] i) ^ 2 / 4)) =
      fun θ' ↦ noncentralDiffOp {0} ![1] (fun v ↦ scaledTiltedPDF θ' ![1] v 1)
        (fun i ↦ (![0] i) ^ 2 / 4) := by
    funext θ'; have hS : (Finset.univ \ ({0} : Finset (Fin 1))) = ∅ := by ext i; fin_cases i; simp
    rw [noncentralDiffOp_def, noncentralDiffOp_def, hS, Finset.toList_empty, List.foldr_nil,
      List.foldr_nil, scaledTiltedPDF_of_nonneg θ' ![1] (fun i ↦ by fin_cases i; norm_num) 1]
    simp
  have hfac : centralDiffOp {0} ![1] ![1] (fun θ' ↦ noncentralDiffOp {0} ![1]
        (fun v ↦ scaledTiltedPDF θ' ![1] v 1) (fun i ↦ (![0] i) ^ 2 / 4)) ![1] =
      2 * centralDiffOpPrinted {0} ![1] ![1] (fun θ' ↦ noncentralDiffOp {0} ![1]
        (fun v ↦ scaledTiltedPDF θ' ![1] v 1) (fun i ↦ (![0] i) ^ 2 / 4)) ![1] := by
    simp only [centralDiffOp_singleton, centralDiffOpPrinted_singleton]; norm_num
  have hLHS_eq : chiSquaredLinCombPDFReal ![1] (fun i ↦ 2 * ![1] i + ![1] i) ![0] 1 *
        (∏ i : Fin 1, (![1] i) ^ (-(((2 * ![1] i + ![1] i : ℕ) : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 1, (![0] i) ^ 2 / (4 * ![1] i)) =
      chiSquaredLinCombPDFReal ![1] (fun i ↦ 2 * ![1] i + ![1] i) ![0] 1 *
        (∏ i : Fin 1, (![1] i) ^ (-(((2 * ![1] i + ![1] i : ℕ) : ℝ) / 2))) *
        Real.exp (∑ i : Fin 1, (![0] i) ^ 2 / (4 * ![1] i)) := by simp
  rw [hrhs_fn, hLHS_eq]; rw [hrep, hfac] at hpos ⊢; linarith

/-- **Erratum refutation 2 (wrong sign `-∑ γ_i^2 / (4 θ_i)`)**: at `ι = Fin 1`, `θ = ![1]`,
`n₀ = ![2]`, `r = ![1]`, `γ = ![2]`, `s = 1`, `S₁ = ∅`, the printed Eq. `(7)` fails because of the
negated exponential tilt. -/
theorem diff_property_printed_wrong_sign_disproof :
    let θ : Fin 1 → ℝ := ![1]; let n₀ : Fin 1 → ℕ := ![2]; let r : Fin 1 → ℕ := ![1]
    let γ : Fin 1 → ℝ := ![2]; let s : ℝ := 1; let S₁ : Finset (Fin 1) := ∅
    chiSquaredLinCombPDFReal θ (fun i ↦ 2 * r i + n₀ i) γ s *
        (∏ i : Fin 1, θ i ^ (-(((2 * r i + n₀ i : ℕ) : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 1, γ i ^ 2 / (4 * θ i)) ≠
      centralDiffOpPrinted S₁ r n₀ (fun θ' ↦ noncentralDiffOp S₁ r (fun v ↦
        chiSquaredLinCombPDFReal θ' n₀ (fun i ↦ 2 * Real.sqrt (v i)) s *
          (∏ i : Fin 1, θ' i ^ (-((n₀ i : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 1, v i / θ' i)) (fun i ↦ γ i ^ 2 / 4)) θ := by
  dsimp only
  have hθ : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hn₀ : ∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hrep := diff_property_repaired (γ := ![2]) ∅ hθ hn₀ ![1]
    (fun _ h ↦ by simp at h) (fun i _ ↦ by fin_cases i; norm_num) (s := 1) one_pos
  have hupd : ∀ t : ℝ, Function.update (fun i : Fin 1 ↦ (![2] i : ℝ) ^ 2 / 4) 0 t = ![t] :=
    fun t ↦ by ext i; fin_cases i; norm_num
  let g : ℝ → ℝ := fun t ↦ scaledTiltedPDF ![1] ![2] ![t] 1
  have hg_pos : 0 < g 1 := by
    dsimp only [g]; rw [scaledTiltedPDF_of_nonneg _ _ (fun i ↦ by fin_cases i; norm_num) 1]
    exact mul_pos (mul_pos (chiSquaredLinCombPDFReal_pos hθ hn₀ _ one_pos)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _)) (Real.exp_pos _)
  have hg_diff : HasDerivAt g (sphereInt ![2] (fun _ ↦ 0) ![1] ![1] ![1] 1) 1 := by
    have hsp := hasDerivAt_sphereInt_nc hθ hn₀ (fun _ ↦ 0) (fun _ ↦ 0) 0 (v := ![1])
      (fun i ↦ by fin_cases i; norm_num) (fun _ _ h ↦ by simp at h) 0 (s := 1) (u := 1)
      one_pos one_pos
    have hEq : g =ᶠ[𝓝 (1 : ℝ)] fun t ↦ sphereInt ![2] (fun _ ↦ 0)
        (Function.update (fun _ ↦ 0) 0 0) ![1] (Function.update ![1] 0 t) 1 :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds one_pos) fun t ht ↦ by
        dsimp only
        rw [show Function.update (fun _ : Fin 1 ↦ 0) 0 0 = fun _ ↦ 0 from by
              ext i; fin_cases i; rfl,
          show Function.update (![1] : Fin 1 → ℝ) 0 t = ![t] from by ext i; fin_cases i; rfl]
        dsimp only [g]
        rw [scaledTiltedPDF_eq_sphere_integral hθ hn₀
          (v := ![t]) (fun i ↦ by fin_cases i; exact (mem_Ioi.mp ht).le) one_pos]
        dsimp [sphereInt]; congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [cKernelPure, ncKernel, expSqrtFormula, expSqrtCoeff, blockSq, blockLin,
          pow_zero, one_mul, mul_one, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [show Function.update (fun _ : Fin 1 ↦ 0) 0 1 = ![1] from by ext i; fin_cases i; rfl,
      show Function.update (![1] : Fin 1 → ℝ) 0 1 = ![1] from by ext i; fin_cases i; rfl] at hsp
    exact hsp.congr_of_eventuallyEq hEq
  have hrep' : chiSquaredLinCombPDFReal ![1] (fun i ↦ 2 * ![1] i + ![2] i) ![2] 1 *
        (∏ i : Fin 1, (![1] i) ^ (-(((2 * ![1] i + ![2] i : ℕ) : ℝ) / 2))) *
        Real.exp (∑ i : Fin 1, (![2] i) ^ 2 / (4 * ![1] i)) = deriv g 1 := by
    rw [hrep]; simp only [centralDiffOp_empty, noncentralDiffOp_empty_fin_one]
    simp_rw [hupd]; rw [show (![1] : Fin 1 → ℕ) 0 = 1 from rfl, iteratedDeriv_one,
      show (![2] : Fin 1 → ℝ) 0 ^ 2 / 4 = 1 by norm_num]
  have hLHS : chiSquaredLinCombPDFReal ![1] (fun i ↦ 2 * ![1] i + ![2] i) ![2] 1 *
        (∏ i : Fin 1, (![1] i) ^ (-(((2 * ![1] i + ![2] i : ℕ) : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 1, (![2] i) ^ 2 / (4 * ![1] i)) = Real.exp (-2) * deriv g 1 := by
    have hsum : (∑ i : Fin 1, (![2] i : ℝ) ^ 2 / (4 * ![1] i)) = 1 := by
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]; norm_num
    rw [← hrep', hsum,
      show Real.exp (-(1 : ℝ)) = Real.exp (-2) * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    ring
  have hRHS : centralDiffOpPrinted ∅ ![1] ![2] (fun θ' ↦ noncentralDiffOp ∅ ![1] (fun v ↦
        chiSquaredLinCombPDFReal θ' ![2] (fun i ↦ 2 * Real.sqrt (v i)) 1 *
          (∏ i : Fin 1, θ' i ^ (-(((![2] i : ℕ) : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 1, v i / θ' i)) (fun i ↦ (![2] i) ^ 2 / 4)) ![1] =
      (-2) * Real.exp (-2) * g 1 + Real.exp (-2) * deriv g 1 := by
    simp only [centralDiffOpPrinted_empty, noncentralDiffOp_empty_fin_one]
    rw [show (![1] : Fin 1 → ℕ) 0 = 1 from rfl, iteratedDeriv_one,
      show (![2] : Fin 1 → ℝ) 0 ^ 2 / 4 = 1 by norm_num]
    have hfn : (fun t : ℝ ↦ chiSquaredLinCombPDFReal ![1] ![2]
          (fun i ↦ 2 * Real.sqrt (Function.update (fun i : Fin 1 ↦ (![(2 : ℝ)] i) ^ 2 / 4) 0 t i))
          1 * (∏ i : Fin 1, ![1] i ^ (-(((![2] i : ℕ) : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 1,
            Function.update (fun i : Fin 1 ↦ (![(2 : ℝ)] i) ^ 2 / 4) 0 t i / ![1] i)) =ᶠ[𝓝 1]
        fun t ↦ Real.exp (-2 * t) * g t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds one_pos) fun t ht ↦ by
        dsimp only
        rw [hupd t, show g t = _ from scaledTiltedPDF_of_nonneg ![1] ![2]
            (v := ![t]) (fun i ↦ by fin_cases i; exact (mem_Ioi.mp ht).le) 1]
        simp only [Fin.sum_univ_one, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero]
        rw [show Real.exp (-(t / 1)) = Real.exp (-2 * t) * Real.exp (t / 1) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    have hd := ((hasDerivAt_id' (1 : ℝ)).const_mul (-2)).exp.mul hg_diff
    rw [Filter.EventuallyEq.deriv_eq hfn,
      show (fun t : ℝ ↦ Real.exp (-2 * t) * g t) = (fun x ↦ Real.exp (-2 * x)) * g from rfl,
      hd.deriv, ← hg_diff.deriv, mul_one]
    ring
  rw [hLHS, hRHS]; linarith [mul_pos (Real.exp_pos (-2)) hg_pos]

end PrintedErrataDisproofs

end Papers.arxiv_2305_07434
