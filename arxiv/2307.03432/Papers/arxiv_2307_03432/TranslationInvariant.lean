module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_03432.BoundaryLawMeasure
public import Papers.arxiv_2307_03432.Periodicity

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

/-!
# Translation-Invariant Gibbs Measures for the Countable-State Hard-Core Model

Formalizes Section 2 (Case $q = 2$ and Case $q = 4$) of Rozikov–Khakimov–Makhammadaliev on
translation-invariant non-probability Gibbs measures (TINPGMs) for the $\mathrm{wand}$ Hard-Core
model on a Cayley tree of order $k \ge 2$, under standard Lean axioms.

## Main declarations

* `q2_ti_boundaryLaw_iff`, `existsUnique_pos_root_q2`, `theorem1_q2_ti_uniqueness`:
  characterization of $2$-periodic normalized TI boundary laws (Eq. `e6`–`e7`), uniqueness of the
  positive root $a^*(k; \lambda)$, non-normalisability (Remark 2), and Theorem 1.
* `lemma2_existsUnique_pos_root`: uniqueness of the positive solution $a^*(k; \lambda, \lambda_2)$
  of Eq. `e10` (Lemma 2).
* `q4GeomSum0`, `q4GeomSum1`, `q4LambdaFun`, `q4Theta`, `q4LambdaFun_inv`, `q4LambdaFun_one`,
  `q4Theta_pos_of_one_lt`, `q4LambdaFun_hasDerivAt`, `q4LambdaFun_strictMonoOn_Ici`,
  `proposition1_q4_solutions`: parameterization (Eqs. `s1`–`s5`) and exact solution count of the
  $q = 4$ system `e9` across the critical threshold $\lambda_{cr}^{(1)}(k, \lambda_2)$
  (Proposition 1).
* `q4_ti_boundaryLaw_iff`, `eq16_general_lam2_counterexample`, `theorem2_q4_ti_classification`:
  complete $4$-periodic TI classification (Eqs. `e16`–`e17`, Theorem 2) and counterexample showing
  Eq. `e16` requires $z_{4i+2} = \lambda_2$ rather than $1$ when $\lambda_2 \neq 1$.

## Source correspondence

* Section 2, Case $q = 2$ (`RKhM-jezl-eng.tex`, Remark 2, Theorem 1):
  `q2_ti_boundaryLaw_iff`, `existsUnique_pos_root_q2`, `theorem1_q2_ti_uniqueness`.
* Section 2, Case $q = 4$ (`RKhM-jezl-eng.tex`,
  Lemma 2, `\label{s1}`–`\label{s5}`, Proposition 1, Theorem 2):
  `lemma2_existsUnique_pos_root`, `q4LambdaFun`, `q4Theta`, `q4LambdaFun_inv`, `q4LambdaFun_one`,
  `q4Theta_pos_of_one_lt`, `q4LambdaFun_hasDerivAt`, `q4LambdaFun_strictMonoOn_Ici`,
  `proposition1_q4_solutions`, `q4_ti_boundaryLaw_iff`, `theorem2_q4_ti_classification`.

## Formalization Notes

* Section 2, Eq. `e16` (`arXiv:2307.03432`): for $0 < \lambda \le \lambda_{cr}^{(1)}$ and
  $\lambda_2 \neq 1$, the entry $z_{4i+2}$ must equal $\lambda_2$ (as in Corollary 3 and Eq.
  `e17`) rather than $1$; see `eq16_general_lam2_counterexample`.
-/

public section

namespace Papers.arxiv_2307_03432

open Filter Topology

/-! ### Case `q = 2`: Equations `e6`–`e7`, Remark 2, and Theorem 1 -/

private lemma not_even_two_mul_add_one (i : ℤ) : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
private lemma not_even_two_mul_sub_one (i : ℤ) : ¬ Even (2 * i - 1) := by rintro ⟨m, hm⟩; omega

/-- For $2$-periodic activities `q2Activity lam`, a sequence `z : ℤ → ℝ` is a $2$-periodic
normalized translation-invariant boundary law iff `z = q2Seq a` for a positive root `a > 0`
of $a = \lambda \bigl(\frac{a + 2}{2a}\bigr)^k$. -/
theorem q2_ti_boundaryLaw_iff (k : ℕ) {lam : ℝ} (z : ℤ → ℝ) :
    IsTIBoundaryLaw k (q2Activity lam) z ∧ IsSpinPeriodic 2 z ↔
      ∃ a : ℝ, 0 < a ∧ a = lam * ((a + 2) / (2 * a)) ^ k ∧ z = q2Seq a := by
  constructor
  · rintro ⟨hz, hper⟩
    have hform := hz.two_periodic_form hper
    rw [isTIBoundaryLaw_def, isTISolution_def] at hz
    refine ⟨z 1, hz.1.1 1, ?_, ?_⟩
    · have hodd0 := (hz.1.2 0).1
      norm_num [q2Activity_apply] at hodd0
      have hz2 : z 2 = 1 := by simpa using (hform 1).1
      have hzm1 : z (-1) = z 1 := by simpa using (hform (-1)).2
      rw [hz.2.1, hz2, hzm1, show 1 + z 1 + 1 = z 1 + 2 by ring,
        show z 1 + z 1 = 2 * z 1 by ring] at hodd0
      exact hodd0
    · funext i; rw [q2Seq_apply]
      rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul j) h]
        exact (hform j).1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_even_two_mul_add_one j)]
        exact (hform j).2
  · rintro ⟨a, ha_pos, ha_eq, rfl⟩
    rw [isTIBoundaryLaw_def, isTISolution_def, isSpinPeriodic_iff]
    refine ⟨⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, by simp [q2Seq_apply], by simp [q2Activity_apply]⟩,
      by decide, fun i ↦ ?_⟩
    · rw [q2Seq_apply]; split_ifs; exacts [zero_lt_one, ha_pos]
    · have he2 : Even (2 * i + 2) := ⟨i + 1, by ring⟩
      simp only [q2Seq_apply, q2Activity_apply, even_two_mul i, he2, not_even_two_mul_add_one i,
        not_even_two_mul_sub_one i, (by decide : ¬ Even (-1 : ℤ)), (by decide : ¬ Even (1 : ℤ)),
        ↓reduceIte]
      refine ⟨?_, by rw [div_self (ne_of_gt (add_pos ha_pos ha_pos)), one_pow, mul_one]⟩
      rwa [show (1 : ℝ) + a + 1 = a + 2 by ring, show a + a = 2 * a by ring]
    · simp only [q2Seq_apply]
      have hiff : Even (i + (2 : ℕ)) ↔ Even i :=
        ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
      by_cases hi : Even i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.2 hi) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.1 h) hi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- For $k \ge 2$, $\lambda > 0$, and $\lambda_2 > 0$, the equation
$a = \lambda \bigl(\frac{1 + \lambda_2 + a}{2a}\bigr)^k$ has a unique positive solution. -/
theorem lemma2_existsUnique_pos_root {k : ℕ} (hk : 2 ≤ k) {lam lam2 : ℝ}
    (hlam : 0 < lam) (hlam2 : 0 < lam2) :
    ∃! a : ℝ, 0 < a ∧ a = lam * ((1 + lam2 + a) / (2 * a)) ^ k := by
  let f : ℝ → ℝ := fun x ↦ lam * ((1 + lam2 + x) / (2 * x)) ^ k
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hbase_lt : (1 + lam2 + y) / (2 * y) < (1 + lam2 + x) / (2 * x) := by
      have h1 : (1 + lam2 + y) / (2 * y) = (1 + lam2) / (2 * y) + 1 / 2 := by field_simp
      have h2 : (1 + lam2 + x) / (2 * x) = (1 + lam2) / (2 * x) + 1 / 2 := by field_simp
      rw [h1, h2]
      have hdiv : (1 + lam2) / (2 * y) < (1 + lam2) / (2 * x) :=
        div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      linarith
    have hpow_lt : ((1 + lam2 + y) / (2 * y)) ^ k < ((1 + lam2 + x) / (2 * x)) ^ k :=
      pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
    exact mul_lt_mul_of_pos_left hpow_lt hlam
  let h : ℝ → ℝ := fun x ↦ x - f x
  have hh_mono : StrictMonoOn h (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hfy : f y < f x := hf_anti hx hy hxy
    dsimp only [h]; linarith
  let x₂ : ℝ := max (1 + lam2) (lam + 1)
  have hx₂_ge_c : 1 + lam2 ≤ x₂ := le_max_left _ _
  have hx₂_ge_lam : lam + 1 ≤ x₂ := le_max_right _ _
  have hfx₂_le : f x₂ ≤ lam := by
    dsimp only [f]
    have hbase_le : (1 + lam2 + x₂) / (2 * x₂) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hpow_le : ((1 + lam2 + x₂) / (2 * x₂)) ^ k ≤ 1 := pow_le_one₀ (by positivity) hbase_le
    nlinarith
  have hhx₂_nonneg : 0 ≤ h x₂ := by dsimp only [h]; linarith
  let x₁ : ℝ := min ((1 + lam2) / 2) (min (lam / 2) (1 / 2))
  have hx₁_pos : 0 < x₁ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hx₁_le_lam : x₁ ≤ lam / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hx₁_le_c : x₁ ≤ (1 + lam2) / 2 := min_le_left _ _
  have hx₁_le_x₂ : x₁ ≤ x₂ := by linarith
  have hbase_x₁ : 1 ≤ (1 + lam2 + x₁) / (2 * x₁) := by
    rw [one_le_div (by linarith)]; linarith
  have hfx₁_ge : lam ≤ f x₁ := by
    dsimp only [f]
    have hpow_ge : 1 ≤ ((1 + lam2 + x₁) / (2 * x₁)) ^ k := one_le_pow₀ hbase_x₁
    nlinarith
  have hhx₁_nonpos : h x₁ ≤ 0 := by dsimp only [h]; linarith
  have hh_cont : ContinuousOn h (Set.Icc x₁ x₂) := by
    have hsub : ContinuousOn (fun x : ℝ ↦ (1 + lam2 + x) / (2 * x)) (Set.Icc x₁ x₂) := by
      refine ContinuousOn.div (continuousOn_const.add continuousOn_id)
        (continuousOn_const.mul continuousOn_id) fun x hx ↦ ?_
      have : 0 < x := lt_of_lt_of_le hx₁_pos hx.1
      linarith
    exact continuousOn_id.sub (continuousOn_const.mul (hsub.pow k))
  obtain ⟨a, ha_mem, ha_zero⟩ :=
    intermediate_value_Icc hx₁_le_x₂ hh_cont ⟨hhx₁_nonpos, hhx₂_nonneg⟩
  have ha_pos : 0 < a := lt_of_lt_of_le hx₁_pos ha_mem.1
  have ha_eq : a = lam * ((1 + lam2 + a) / (2 * a)) ^ k := by dsimp only [h, f] at ha_zero; linarith
  refine ⟨a, ⟨ha_pos, ha_eq⟩, ?_⟩
  rintro b ⟨hb_pos, hb_eq⟩
  have hb_zero : h b = 0 := by dsimp only [h, f]; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hh_mono hb_pos ha_pos hlt; linarith
  · have := hh_mono ha_pos hb_pos hgt; linarith

/-- Uniqueness of the positive solution of $a = \lambda ((a + 2)/(2a))^k$ for $k \ge 2$ and
$\lambda > 0$. -/
theorem existsUnique_pos_root_q2 {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ∃! a : ℝ, 0 < a ∧ a = lam * ((a + 2) / (2 * a)) ^ k := by
  have h := lemma2_existsUnique_pos_root hk hlam zero_lt_one
  have heq : ∀ a : ℝ, (1 + 1 + a) / (2 * a) = (a + 2) / (2 * a) := fun a ↦ by ring
  simpa only [heq] using h

/-- Uniqueness of $2$-periodic translation-invariant non-probability Gibbs measures: for $k \ge 2$
and $\lambda > 0$, there is a unique $2$-periodic normalized translation-invariant boundary law `z`
for $\lambda_{2i} = 1$, $\lambda_{2i+1} = \lambda$. Its values alternate `(..., a*, 1, a*, 1, ...)`
where `a*` is the unique positive root of $a = \lambda ((a + 2)/(2a))^k$, it is non-normalisable
(`¬ IsNormalisable z`), and on any Cayley tree `(T, x₀)` of order `k` there is a unique normalized
$2$-periodic translation-invariant non-probability Gibbs measure `μ₀` (`μ₀ Set.univ = ⊤`), with
every $2$-periodic TI Gibbs measure having boundary law `z`. -/
theorem theorem1_q2_ti_uniqueness {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    (∃! z : ℤ → ℝ, IsTIBoundaryLaw k (q2Activity lam) z ∧ IsSpinPeriodic 2 z) ∧
      ∀ z : ℤ → ℝ, IsTIBoundaryLaw k (q2Activity lam) z → IsSpinPeriodic 2 z →
        ¬ IsNormalisable z ∧
          (∃ a : ℝ, 0 < a ∧ a = lam * ((a + 2) / (2 * a)) ^ k ∧
            ∀ i : ℤ, z (2 * i) = 1 ∧ z (2 * i + 1) = a) ∧
          ∀ {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V),
            IsCayleyTree T k →
            (∃! μ₀ : MeasureTheory.Measure (V → ℤ),
              IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 z μ₀ ∧
                μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ₀ Set.univ = ⊤) ∧
            ∀ {z' : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
              IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 z' μ → z' = z ∧ μ Set.univ = ⊤ := by
  obtain ⟨a, ⟨ha_pos, ha_eq⟩, ha_uniq⟩ := existsUnique_pos_root_q2 hk hlam
  have hlam_pos : ∀ i : ℤ, 0 < q2Activity lam i := fun i ↦ by
    rw [q2Activity_apply]; split_ifs; exacts [zero_lt_one, hlam]
  have huniq_z : ∃! z : ℤ → ℝ, IsTIBoundaryLaw k (q2Activity lam) z ∧ IsSpinPeriodic 2 z := by
    refine ⟨q2Seq a, (q2_ti_boundaryLaw_iff k (q2Seq a)).2 ⟨a, ha_pos, ha_eq, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨b, hb_pos, hb_eq, rfl⟩ := (q2_ti_boundaryLaw_iff k z).1 hz
    rw [ha_uniq b ⟨hb_pos, hb_eq⟩]
  refine ⟨huniq_z, ?_⟩
  intro z hz hper
  obtain ⟨b, hb_pos, hb_eq, rfl⟩ := (q2_ti_boundaryLaw_iff k z).1 ⟨hz, hper⟩
  have hnot_norm : ¬ IsNormalisable (q2Seq b) :=
    not_isNormalisable_of_isSpinPeriodic hper (by simp [q2Seq_apply])
  refine ⟨hnot_norm, ⟨b, hb_pos, hb_eq, fun i ↦ ?_⟩, ?_⟩
  · have hev : Even (2 * i) := even_two_mul i
    have hodd : ¬ Even (2 * i + 1) := not_even_two_mul_add_one i
    simp [q2Seq_apply, hev, hodd]
  · intro V T _ x₀ hT
    have hdeg : T.degree x₀ - 1 = k := by
      have hd : T.degree x₀ = k + 1 := ((isCayleyTree_def T k).1 hT).2 x₀
      omega
    obtain ⟨μ₀, ⟨hμ₀_gibbs, hμ₀_norm, hμ₀_top⟩, hμ₀_uniq⟩ :=
      hz.exists_isGibbsMeasure hT x₀ hlam_pos
    refine ⟨⟨μ₀, ⟨by rw [isQPeriodicTIGibbsMeasure_def, hdeg]; exact ⟨hz, hper, hμ₀_gibbs⟩,
      hμ₀_norm, hμ₀_top 2 hper⟩, fun μ' ⟨hμ'_qp, hμ'_norm, _⟩ ↦ by
        have hμ'_g := ((isQPeriodicTIGibbsMeasure_def T x₀ _ 2 _ μ').1 hμ'_qp).2.2
        exact hμ₀_uniq μ' ⟨hμ'_g, hμ'_norm, fun q hq ↦
          hμ'_g.measure_univ_eq_top_of_ti_periodic hlam_pos hz hq⟩⟩, ?_⟩
    intro z' μ hμ
    rw [isQPeriodicTIGibbsMeasure_def, hdeg] at hμ
    obtain ⟨c, hc_pos, hc_eq, rfl⟩ := (q2_ti_boundaryLaw_iff k z').1 ⟨hμ.1, hμ.2.1⟩
    have hbc : c = b := (ha_uniq c ⟨hc_pos, hc_eq⟩).trans (ha_uniq b ⟨hb_pos, hb_eq⟩).symm
    exact ⟨by rw [hbc], hμ.2.2.measure_univ_eq_top_of_ti_periodic hlam_pos hμ.1 hμ.2.1⟩

/-! ### Case `q = 4`: Parameterization and Derivative Positivity -/

/-- The geometric sum $\sum_{i=0}^{k-1} t^i$. -/
def q4GeomSum0 (k : ℕ) (t : ℝ) : ℝ := ∑ i ∈ Finset.range k, t ^ i

/-- Unfolding lemma for `q4GeomSum0`. -/
theorem q4GeomSum0_def (k : ℕ) : q4GeomSum0 k = fun t : ℝ ↦ ∑ i ∈ Finset.range k, t ^ i := by rfl

/-- Application lemma for `q4GeomSum0`. -/
@[simp]
theorem q4GeomSum0_apply (k : ℕ) (t : ℝ) : q4GeomSum0 k t = ∑ i ∈ Finset.range k, t ^ i := by rfl

/-- The shifted geometric sum $\sum_{i=1}^{k-1} t^i$. -/
def q4GeomSum1 (k : ℕ) (t : ℝ) : ℝ := ∑ i ∈ Finset.Ico 1 k, t ^ i

/-- Unfolding lemma for `q4GeomSum1`. -/
theorem q4GeomSum1_def (k : ℕ) : q4GeomSum1 k = fun t : ℝ ↦ ∑ i ∈ Finset.Ico 1 k, t ^ i := by rfl

/-- Application lemma for `q4GeomSum1`. -/
@[simp]
theorem q4GeomSum1_apply (k : ℕ) (t : ℝ) : q4GeomSum1 k t = ∑ i ∈ Finset.Ico 1 k, t ^ i := by rfl

/-- The parameterized activity function
$$\lambda(t) = \frac{(\lambda_2 + 1)(t^k + 1)^k}{\left(\sum_{i=1}^{k-1} t^i\right)
\left(\sum_{i=0}^{k-1} t^i\right)^k}.$$ -/
noncomputable def q4LambdaFun (k : ℕ) (lam2 t : ℝ) : ℝ :=
  (lam2 + 1) * (t ^ k + 1) ^ k / (q4GeomSum1 k t * (q4GeomSum0 k t) ^ k)

/-- Unfolding lemma for `q4LambdaFun`. -/
theorem q4LambdaFun_def (k : ℕ) (lam2 : ℝ) :
    q4LambdaFun k lam2 = fun t : ℝ ↦
      (lam2 + 1) * (t ^ k + 1) ^ k / (q4GeomSum1 k t * (q4GeomSum0 k t) ^ k) := by rfl

/-- Application lemma for `q4LambdaFun`. -/
@[simp]
theorem q4LambdaFun_apply (k : ℕ) (lam2 t : ℝ) :
    q4LambdaFun k lam2 t =
      (lam2 + 1) * (t ^ k + 1) ^ k / (q4GeomSum1 k t * (q4GeomSum0 k t) ^ k) := by rfl

/-- The numerator polynomial $\vartheta(t, k)$ of $\lambda'(t)$:
$$\vartheta(t, k) = (t^k - 1)(t^{2k} - 1) + k t (t^{k-2} - 1)(t^{2k} - 1)
  - 2 k^2 t^k (t - 1)(t^{k-1} - 1).$$ -/
def q4Theta (k : ℕ) (t : ℝ) : ℝ :=
  (t ^ k - 1) * (t ^ (2 * k) - 1) + (k : ℝ) * t * (t ^ (k - 2) - 1) * (t ^ (2 * k) - 1) -
    2 * (k : ℝ) ^ 2 * t ^ k * (t - 1) * (t ^ (k - 1) - 1)

/-- Unfolding lemma for `q4Theta`. -/
theorem q4Theta_def (k : ℕ) :
    q4Theta k = fun t : ℝ ↦
      (t ^ k - 1) * (t ^ (2 * k) - 1) + (k : ℝ) * t * (t ^ (k - 2) - 1) * (t ^ (2 * k) - 1) -
        2 * (k : ℝ) ^ 2 * t ^ k * (t - 1) * (t ^ (k - 1) - 1) := by rfl

/-- Application lemma for `q4Theta`. -/
@[simp]
theorem q4Theta_apply (k : ℕ) (t : ℝ) :
    q4Theta k t =
      (t ^ k - 1) * (t ^ (2 * k) - 1) + (k : ℝ) * t * (t ^ (k - 2) - 1) * (t ^ (2 * k) - 1) -
        2 * (k : ℝ) ^ 2 * t ^ k * (t - 1) * (t ^ (k - 1) - 1) := by rfl

private lemma q4GeomSum0_pos {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    0 < q4GeomSum0 k t := by
  rw [q4GeomSum0_apply]
  exact Finset.sum_pos (fun i _ ↦ pow_pos ht i) (Finset.nonempty_range_iff.2 (by omega))

private lemma q4GeomSum1_pos {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    0 < q4GeomSum1 k t := by
  rw [q4GeomSum1_apply]
  exact Finset.sum_pos (fun i _ ↦ pow_pos ht i) ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩

private lemma q4GeomSum1_eq_mul_geomSum0 {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    q4GeomSum1 k t = t * q4GeomSum0 (k - 1) t := by
  rw [q4GeomSum1_apply, q4GeomSum0_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Ico] at hi
    have : i = (i - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ']

private lemma q4GeomSum0_eq_div {k : ℕ} {t : ℝ} (ht : t ≠ 1) :
    q4GeomSum0 k t = (t ^ k - 1) / (t - 1) := by
  rw [q4GeomSum0_apply]; exact geom_sum_eq ht k

private lemma q4GeomSum1_eq_div {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 1) :
    q4GeomSum1 k t = t * (t ^ (k - 1) - 1) / (t - 1) := by
  rw [q4GeomSum1_eq_mul_geomSum0 hk, q4GeomSum0_eq_div ht, mul_div_assoc]

private lemma q4GeomSum0_add_one {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    q4GeomSum0 k t = 1 + q4GeomSum1 k t := by
  rw [q4GeomSum0_apply, q4GeomSum1_apply]
  have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero]

private lemma q4GeomSum0_one (k : ℕ) : q4GeomSum0 k 1 = (k : ℝ) := by
  simp [q4GeomSum0_apply]

private lemma q4GeomSum1_one {k : ℕ} (hk : 1 ≤ k) : q4GeomSum1 k 1 = (k : ℝ) - 1 := by
  rw [q4GeomSum1_eq_mul_geomSum0 hk, one_mul, q4GeomSum0_one, Nat.cast_sub hk, Nat.cast_one]

private lemma q4GeomSum0_inv {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    q4GeomSum0 k t⁻¹ = t⁻¹ ^ (k - 1) * q4GeomSum0 k t := by
  rw [q4GeomSum0_apply, q4GeomSum0_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k - 1 - j, Finset.mem_range.2 (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hsplit : k - 1 = i + (k - 1 - i) := by omega
    have hpow : t⁻¹ ^ (k - 1) = t⁻¹ ^ i * t⁻¹ ^ (k - 1 - i) := by rw [← pow_add, ← hsplit]
    rw [hpow, mul_assoc, inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht), mul_one]

private lemma q4GeomSum1_inv {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    q4GeomSum1 k t⁻¹ = t⁻¹ ^ k * q4GeomSum1 k t := by
  rw [q4GeomSum1_eq_mul_geomSum0 (by omega), q4GeomSum1_eq_mul_geomSum0 (by omega),
    q4GeomSum0_inv (by omega) ht, show k - 1 - 1 = k - 2 by omega]
  have hpow : t⁻¹ * (t⁻¹ ^ (k - 2)) = t⁻¹ ^ k * t := by
    have hk2 : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hk2, pow_add, pow_two]
    field_simp [ht]
  calc t⁻¹ * (t⁻¹ ^ (k - 2) * q4GeomSum0 (k - 1) t)
      = (t⁻¹ * t⁻¹ ^ (k - 2)) * q4GeomSum0 (k - 1) t := by ring
    _ = t⁻¹ ^ k * (t * q4GeomSum0 (k - 1) t) := by rw [hpow]; ring

/-- Reciprocal symmetry $\lambda(1/t) = \lambda(t)$ for $t > 0$. -/
theorem q4LambdaFun_inv {k : ℕ} (hk : 2 ≤ k) (lam2 : ℝ) {t : ℝ} (ht : 0 < t) :
    q4LambdaFun k lam2 t⁻¹ = q4LambdaFun k lam2 t := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [q4LambdaFun_apply, q4LambdaFun_apply, q4GeomSum1_inv hk ht_ne,
    q4GeomSum0_inv (by omega) ht_ne]
  have hnum : (t⁻¹ ^ k + 1) ^ k = t⁻¹ ^ (k * k) * (t ^ k + 1) ^ k := by
    have hbase : t⁻¹ ^ k + 1 = t⁻¹ ^ k * (1 + t ^ k) := by
      rw [mul_add, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero k ht_ne)]
    rw [hbase, mul_pow, ← pow_mul, add_comm (1 : ℝ)]
  have hden : t⁻¹ ^ k * q4GeomSum1 k t * (t⁻¹ ^ (k - 1) * q4GeomSum0 k t) ^ k =
      t⁻¹ ^ (k * k) * (q4GeomSum1 k t * q4GeomSum0 k t ^ k) := by
    rw [mul_pow, ← pow_mul]
    have hexp : k + (k - 1) * k = k * k := by
      calc k + (k - 1) * k = (1 + (k - 1)) * k := by ring
        _ = k * k := by rw [show 1 + (k - 1) = k by omega]
    calc t⁻¹ ^ k * q4GeomSum1 k t * (t⁻¹ ^ ((k - 1) * k) * q4GeomSum0 k t ^ k)
        = (t⁻¹ ^ k * t⁻¹ ^ ((k - 1) * k)) * (q4GeomSum1 k t * q4GeomSum0 k t ^ k) := by ring
      _ = t⁻¹ ^ (k * k) * (q4GeomSum1 k t * q4GeomSum0 k t ^ k) := by rw [← pow_add, hexp]
  rw [hnum, hden, ← mul_assoc, mul_comm (lam2 + 1), mul_assoc]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ht_ne))

/-- Value at $t = 1$: $\lambda(1) = \lambda_{cr}^{(1)}(k, \lambda_2)$. -/
theorem q4LambdaFun_one {k : ℕ} (hk : 2 ≤ k) (lam2 : ℝ) :
    q4LambdaFun k lam2 1 = lambdaCr1 k lam2 := by
  rw [q4LambdaFun_apply, lambdaCr1_def, q4GeomSum1_one (by omega), q4GeomSum0_one]
  norm_num [mul_comm]

/-- Continuity of $\lambda(t)$ on $(0, \infty)$. -/
theorem q4LambdaFun_continuousOn {k : ℕ} (hk : 2 ≤ k) (lam2 : ℝ) :
    ContinuousOn (q4LambdaFun k lam2) (Set.Ioi 0) := by
  have hsum_cont : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦ ∑ i ∈ s, t ^ i) := by
    classical
    intro s
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, t ^ i) = fun t : ℝ ↦ t ^ a + ∑ i ∈ s, t ^ i :=
      funext fun t ↦ Finset.sum_insert ha
    rw [heq]
    exact (continuous_pow a).add ih
  have h0 : Continuous (q4GeomSum0 k) := by rw [q4GeomSum0_def]; exact hsum_cont _
  have h1 : Continuous (q4GeomSum1 k) := by rw [q4GeomSum1_def]; exact hsum_cont _
  rw [q4LambdaFun_def]
  refine ContinuousOn.div
    (continuousOn_const.mul (((continuous_pow k).add continuous_const).pow k).continuousOn)
    (h1.continuousOn.mul (h0.continuousOn.pow k)) fun t ht ↦ ?_
  exact ne_of_gt (mul_pos (q4GeomSum1_pos hk ht) (pow_pos (q4GeomSum0_pos hk ht) k))

private lemma nat_factorial_eq_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    n.factorial = n * (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [Nat.factorial_succ]

private lemma eq_s5_factorial_ineq {k : ℕ} (hk : 2 ≤ k) :
    ∀ i : ℕ, 3 ≤ i → i ≤ k + 1 →
      i * k.factorial * (2 * k - i).factorial ≤ (2 * k - 1).factorial * (k + 1 - i).factorial := by
  intro i hi3 hik
  induction i with
  | zero => omega
  | succ p ih =>
    by_cases hp : p = 2
    · subst hp
      have hfac1 : (2 * k - 1).factorial =
          (2 * k - 1) * (2 * k - 2) * (2 * k - 3).factorial := by
        rw [nat_factorial_eq_mul_pred (by omega), nat_factorial_eq_mul_pred (by omega),
          show 2 * k - 1 - 1 = 2 * k - 2 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega]; ring
      have hfac2 : k.factorial = k * (k - 1) * (k - 2).factorial := by
        rw [nat_factorial_eq_mul_pred (by omega), nat_factorial_eq_mul_pred (by omega),
          show k - 1 - 1 = k - 2 by omega]; ring
      rw [show k + 1 - 3 = k - 2 by omega, hfac1, hfac2]
      have hcore : 3 * (k * (k - 1)) ≤ (2 * k - 1) * (2 * k - 2) := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega]
        calc 3 * (k * (k - 1)) = (3 * k) * (k - 1) := by ring
          _ ≤ (2 * (2 * k - 1)) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (2 * k - 1) * (2 * (k - 1)) := by ring
      calc 3 * (k * (k - 1) * (k - 2).factorial) * (2 * k - 3).factorial
          = 3 * (k * (k - 1)) * ((k - 2).factorial * (2 * k - 3).factorial) := by ring
        _ ≤ (2 * k - 1) * (2 * k - 2) * ((k - 2).factorial * (2 * k - 3).factorial) :=
            Nat.mul_le_mul_right _ hcore
        _ = (2 * k - 1) * (2 * k - 2) * (2 * k - 3).factorial * (k - 2).factorial := by ring
    · have ihp := ih (by omega) (by omega)
      have hstep1 : (2 * k - p).factorial = (2 * k - p) * (2 * k - (p + 1)).factorial := by
        rw [nat_factorial_eq_mul_pred (by omega), show 2 * k - p - 1 = 2 * k - (p + 1) by omega]
      have hstep2 : (k + 1 - p).factorial = (k + 1 - p) * (k + 1 - (p + 1)).factorial := by
        rw [nat_factorial_eq_mul_pred (by omega), show k + 1 - p - 1 = k + 1 - (p + 1) by omega]
      have hquad : (p + 1) * (k + 1 - p) ≤ p * (2 * k - p) := by
        zify [show p ≤ k + 1 by omega, show p ≤ 2 * k by omega]; nlinarith
      have hmul :
          p * (2 * k - p) * ((p + 1) * k.factorial * (2 * k - (p + 1)).factorial) ≤
            p * (2 * k - p) * ((2 * k - 1).factorial * (k + 1 - (p + 1)).factorial) := by
        calc p * (2 * k - p) * ((p + 1) * k.factorial * (2 * k - (p + 1)).factorial)
            = (p + 1) * (p * k.factorial * (2 * k - p).factorial) := by rw [hstep1]; ring
          _ ≤ (p + 1) * ((2 * k - 1).factorial * (k + 1 - p).factorial) :=
              Nat.mul_le_mul_left _ ihp
          _ = (p + 1) * (k + 1 - p) * ((2 * k - 1).factorial * (k + 1 - (p + 1)).factorial) := by
              rw [hstep2]; ring
          _ ≤ p * (2 * k - p) * ((2 * k - 1).factorial * (k + 1 - (p + 1)).factorial) :=
              Nat.mul_le_mul_right _ hquad
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

private lemma two_mul_k_choose_le {k : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi3 : 3 ≤ i) :
    2 * k * k.choose (i - 1) ≤ (2 * k).choose i := by
  by_cases hik : i ≤ k + 1
  · have hfac := eq_s5_factorial_ineq hk i hi3 hik
    have h1 : (2 * k).choose i * i.factorial * (2 * k - i).factorial = (2 * k).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : k.choose (i - 1) * (i - 1).factorial * (k + 1 - i).factorial = k.factorial := by
      simpa only [show k - (i - 1) = k + 1 - i by omega] using
        Nat.choose_mul_factorial_mul_factorial (show i - 1 ≤ k by omega)
    have h2k_fac : (2 * k).factorial = 2 * k * (2 * k - 1).factorial :=
      nat_factorial_eq_mul_pred (by omega)
    have hi_fac : i.factorial = i * (i - 1).factorial := nat_factorial_eq_mul_pred (by omega)
    have hden_pos : 0 < (i - 1).factorial * (k + 1 - i).factorial * (i * (2 * k - i).factorial) :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.mul_pos (by omega) (Nat.factorial_pos _))
    have hmul :
        2 * k * k.choose (i - 1) *
          ((i - 1).factorial * (k + 1 - i).factorial * (i * (2 * k - i).factorial)) ≤
          (2 * k).choose i *
            ((i - 1).factorial * (k + 1 - i).factorial * (i * (2 * k - i).factorial)) := by
      calc 2 * k * k.choose (i - 1) *
            ((i - 1).factorial * (k + 1 - i).factorial * (i * (2 * k - i).factorial))
          = 2 * k * (i * (k.choose (i - 1) * (i - 1).factorial * (k + 1 - i).factorial) *
              (2 * k - i).factorial) := by ring
        _ ≤ 2 * k * ((2 * k - 1).factorial * (k + 1 - i).factorial) := by
            rw [h2]; exact Nat.mul_le_mul_left _ hfac
        _ = ((2 * k).choose i * i.factorial * (2 * k - i).factorial) * (k + 1 - i).factorial := by
            rw [h1, h2k_fac]; ring
        _ = (2 * k).choose i *
              ((i - 1).factorial * (k + 1 - i).factorial * (i * (2 * k - i).factorial)) := by
            rw [hi_fac]; ring
    exact Nat.le_of_mul_le_mul_right hmul hden_pos
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]; exact Nat.zero_le _

private lemma add_one_pow_sub_one (n : ℕ) (x : ℝ) :
    (x + 1) ^ n - 1 = ∑ i ∈ Finset.Ico 1 (n + 1), ((n.choose i : ℕ) : ℝ) * x ^ i := by
  rw [add_pow]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma second_factor_identity {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    ((x + 1) ^ k - 1) + (k : ℝ) * (x + 1) * ((x + 1) ^ (k - 2) - 1) =
      (k : ℝ) * ((x + 1) ^ (k - 1) - 1) +
        ∑ i ∈ Finset.Ico 2 (k + 1), ((k.choose i : ℕ) : ℝ) * x ^ i := by
  have hpow1 : (x + 1) * (x + 1) ^ (k - 2) = (x + 1) ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hsplit : ((x + 1) ^ k - 1) =
      (k : ℝ) * x + ∑ i ∈ Finset.Ico 2 (k + 1), ((k.choose i : ℕ) : ℝ) * x ^ i := by
    rw [add_one_pow_sub_one]
    have hs : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Nat.choose_one_right, pow_one]
  calc ((x + 1) ^ k - 1) + (k : ℝ) * (x + 1) * ((x + 1) ^ (k - 2) - 1)
      = ((x + 1) ^ k - 1) + (k : ℝ) * ((x + 1) ^ (k - 1) - 1) - (k : ℝ) * x := by
        rw [← hpow1]; ring
    _ = (k : ℝ) * ((x + 1) ^ (k - 1) - 1) +
          ∑ i ∈ Finset.Ico 2 (k + 1), ((k.choose i : ℕ) : ℝ) * x ^ i := by rw [hsplit]; ring

private lemma first_factor_lower_bound {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    ((x + 1) ^ (2 * k) - 1) - 2 * (k : ℝ) * x * (x + 1) ^ k ≥ -(k : ℝ) * x ^ 2 := by
  have hs1 : Finset.Ico 1 (2 * k + 1) = insert 1 (Finset.Ico 2 (2 * k + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hs2 : Finset.Ico 2 (2 * k + 1) = insert 2 (Finset.Ico 3 (2 * k + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hA : (x + 1) ^ (2 * k) - 1 =
      2 * (k : ℝ) * x + (k : ℝ) * (2 * (k : ℝ) - 1) * x ^ 2 +
        ∑ i ∈ Finset.Ico 3 (2 * k + 1), (((2 * k).choose i : ℕ) : ℝ) * x ^ i := by
    rw [add_one_pow_sub_one, hs1, Finset.sum_insert (by simp), hs2, Finset.sum_insert (by simp)]
    have hc1 : (((2 * k).choose 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      rw [Nat.choose_one_right]; push_cast; rfl
    have hc2 : (((2 * k).choose 2 : ℕ) : ℝ) = (k : ℝ) * (2 * (k : ℝ) - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2),
        Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hc1, hc2, pow_one]; ring
  have hC : 2 * (k : ℝ) * x * (x + 1) ^ k =
      2 * (k : ℝ) * x + 2 * (k : ℝ) ^ 2 * x ^ 2 +
        ∑ i ∈ Finset.Ico 3 (2 * k + 1), (2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ)) * x ^ i := by
    rw [add_pow, Finset.mul_sum]
    have hshift :
        ∑ m ∈ Finset.range (k + 1), 2 * (k : ℝ) * x * (x ^ m * 1 ^ (k - m) * (k.choose m : ℝ)) =
          ∑ i ∈ Finset.Ico 1 (k + 2), (2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ)) * x ^ i := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; omega
      · intro i hi; rw [Finset.mem_Ico] at hi
        exact ⟨i - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro m _; simp only [one_pow, mul_one, add_tsub_cancel_right]; rw [pow_succ']; ring
    rw [hshift]
    have hext :
        ∑ i ∈ Finset.Ico 1 (k + 2), (2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ)) * x ^ i =
          ∑ i ∈ Finset.Ico 1 (2 * k + 1), (2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ)) * x ^ i :=
      Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun i hi hni ↦ by
        rw [Finset.mem_Ico] at hi hni; rw [Nat.choose_eq_zero_of_lt (by omega : k < i - 1)]; simp
    rw [hext, hs1, Finset.sum_insert (by simp), hs2, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      show 2 - 1 = 1 by rfl, Nat.choose_one_right]
    ring
  rw [hA, hC]
  have hsum_ge :
      ∑ i ∈ Finset.Ico 3 (2 * k + 1), (2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ)) * x ^ i ≤
        ∑ i ∈ Finset.Ico 3 (2 * k + 1), (((2 * k).choose i : ℕ) : ℝ) * x ^ i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hreal : 2 * (k : ℝ) * ((k.choose (i - 1) : ℕ) : ℝ) ≤ (((2 * k).choose i : ℕ) : ℝ) := by
      exact_mod_cast two_mul_k_choose_le hk (Finset.mem_Ico.1 hi).1
    exact mul_le_mul_of_nonneg_right hreal (le_of_lt (pow_pos hx i))
  linarith

private lemma pow_two_mul_sub_one_gt {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 1 < t) :
    2 * (k : ℝ) * (t - 1) * t ^ (k - 1) < t ^ (2 * k) - 1 := by
  have ht_pos : 0 < t := by linarith
  have hsum : t ^ (2 * k) - 1 = (t - 1) * ∑ i ∈ Finset.range (2 * k), t ^ i := by
    have := geom_sum_eq (ne_of_gt ht) (2 * k)
    field_simp [sub_ne_zero.2 (ne_of_gt ht)] at this; linarith
  rw [hsum]
  have hlt_pow : t ^ (k - 1) < t ^ k := pow_lt_pow_right₀ ht (by omega)
  have hpair : 2 * (k : ℝ) * t ^ (k - 1) < ∑ i ∈ Finset.range (2 * k), t ^ i := by
    have hrev : ∑ i ∈ Finset.range (2 * k), t ^ i =
        ∑ i ∈ Finset.range (2 * k), t ^ (2 * k - 1 - i) := by
      refine Finset.sum_bij (fun i _ ↦ 2 * k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨2 * k - 1 - j, Finset.mem_range.2 (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
    have h2sum : 2 * ∑ i ∈ Finset.range (2 * k), t ^ i =
        ∑ i ∈ Finset.range (2 * k), (t ^ i + t ^ (2 * k - 1 - i)) := by
      rw [two_mul, Finset.sum_add_distrib]
      exact congrArg (∑ i ∈ Finset.range (2 * k), t ^ i + ·) hrev
    have hterm_ge : ∀ i ∈ Finset.range (2 * k), 2 * t ^ (k - 1) ≤ t ^ i + t ^ (2 * k - 1 - i) := by
      intro i hi; rw [Finset.mem_range] at hi
      have hprod : t ^ i * t ^ (2 * k - 1 - i) = t ^ (k - 1) * t ^ k := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hge_sq : (2 * t ^ (k - 1)) ^ 2 ≤ (t ^ i + t ^ (2 * k - 1 - i)) ^ 2 := by
        have h1 : (t ^ i + t ^ (2 * k - 1 - i)) ^ 2 =
            (t ^ i - t ^ (2 * k - 1 - i)) ^ 2 + 4 * (t ^ i * t ^ (2 * k - 1 - i)) := by ring
        rw [h1, hprod]; nlinarith [sq_nonneg (t ^ i - t ^ (2 * k - 1 - i)), pow_pos ht_pos (k - 1)]
      have hnonneg : 0 ≤ t ^ i + t ^ (2 * k - 1 - i) := by positivity
      nlinarith
    have hstrict0 : 2 * t ^ (k - 1) < t ^ 0 + t ^ (2 * k - 1 - 0) := by
      have hlt1 : 1 < t ^ (k - 1) := one_lt_pow₀ ht (by omega)
      have hprod : t ^ (2 * k - 1 - 0) = t ^ (k - 1) * t ^ k := by rw [← pow_add]; congr 1; omega
      rw [pow_zero, hprod]; nlinarith
    have hsum_lt := Finset.sum_lt_sum hterm_ge ⟨0, Finset.mem_range.2 (by omega), hstrict0⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    push_cast at hsum_lt; linarith
  nlinarith [sub_pos.2 ht]

private lemma two_mul_pow_mul_excess_gt {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 1 < t) :
    (k : ℝ) * (t - 1) * (t ^ (k - 1) - 1) < 2 * t ^ (k - 1) * (t ^ k - 1 - (k : ℝ) * (t - 1)) := by
  have ht_pos : 0 < t := by linarith
  have hsub_pos : 0 < t - 1 := sub_pos.2 ht
  have h1 : t ^ k - 1 - (k : ℝ) * (t - 1) =
      (t - 1) ^ 2 * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by
    have hgeom : t ^ k - 1 = (t - 1) * ∑ j ∈ Finset.range k, t ^ j := by
      have := geom_sum_eq (ne_of_gt ht) k; field_simp [ne_of_gt hsub_pos] at this; linarith
    have hdiff : ∑ j ∈ Finset.range k, t ^ j - (k : ℝ) = ∑ j ∈ Finset.Ico 1 k, (t ^ j - 1) := by
      have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hinner : ∑ j ∈ Finset.Ico 1 k, (t ^ j - 1) =
        (t - 1) * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [q4GeomSum0_eq_div (ne_of_gt ht)]; field_simp [ne_of_gt hsub_pos]
    calc t ^ k - 1 - (k : ℝ) * (t - 1)
        = (t - 1) * (∑ j ∈ Finset.range k, t ^ j - (k : ℝ)) := by rw [hgeom]; ring
      _ = (t - 1) ^ 2 * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by rw [hdiff, hinner]; ring
  have h2 : t ^ (k - 1) - 1 = (t - 1) * q4GeomSum0 (k - 1) t := by
    rw [q4GeomSum0_eq_div (ne_of_gt ht)]; field_simp [ne_of_gt hsub_pos]
  rw [h1, h2]
  have hsum_ge : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by
    have hterm : ∀ j ∈ Finset.Ico 1 k, (j : ℝ) ≤ q4GeomSum0 j t := fun j _ ↦ by
      rw [q4GeomSum0_apply]
      calc (j : ℝ) = ∑ _i ∈ Finset.range j, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range j, t ^ i := Finset.sum_le_sum fun i _ ↦ one_le_pow₀ (le_of_lt ht)
    have htri : ∑ j ∈ Finset.Ico 1 k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two k
      have h0 : ∑ j ∈ Finset.range k, j = ∑ j ∈ Finset.Ico 1 k, j := by
        have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), zero_add]
      rw [h0] at hnat
      have hcast : ((2 * ∑ j ∈ Finset.Ico 1 k, j : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hcast; linarith
    exact htri ▸ Finset.sum_le_sum hterm
  have hsum_lt : q4GeomSum0 (k - 1) t < ((k : ℝ) - 1) * t ^ (k - 1) := by
    rw [q4GeomSum0_apply]
    have hne : (Finset.range (k - 1)).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    have hlt : ∑ i ∈ Finset.range (k - 1), t ^ i < ∑ _i ∈ Finset.range (k - 1), t ^ (k - 1) :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ pow_lt_pow_right₀ ht (Finset.mem_range.1 hi)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one] at hlt
    exact hlt
  have hcore : (k : ℝ) * q4GeomSum0 (k - 1) t <
      2 * t ^ (k - 1) * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by
    have hleft : (k : ℝ) * q4GeomSum0 (k - 1) t < (k : ℝ) * (((k : ℝ) - 1) * t ^ (k - 1)) :=
      mul_lt_mul_of_pos_left hsum_lt (by positivity)
    have hright : (k : ℝ) * (((k : ℝ) - 1) * t ^ (k - 1)) ≤
        2 * t ^ (k - 1) * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t := by
      have : (k : ℝ) * (((k : ℝ) - 1) * t ^ (k - 1)) =
          2 * t ^ (k - 1) * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    exact lt_of_lt_of_le hleft hright
  calc (k : ℝ) * (t - 1) * ((t - 1) * q4GeomSum0 (k - 1) t)
      = (t - 1) ^ 2 * ((k : ℝ) * q4GeomSum0 (k - 1) t) := by ring
    _ < (t - 1) ^ 2 * (2 * t ^ (k - 1) * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t) :=
        mul_lt_mul_of_pos_left hcore (sq_pos_of_pos hsub_pos)
    _ = 2 * t ^ (k - 1) * ((t - 1) ^ 2 * ∑ j ∈ Finset.Ico 1 k, q4GeomSum0 j t) := by ring

/-- Positivity of the numerator polynomial $\vartheta(t, k)$ for all $k \ge 2$ and $t > 1$. -/
theorem q4Theta_pos_of_one_lt {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 1 < t) :
    0 < q4Theta k t := by
  let x : ℝ := t - 1
  have hx : 0 < x := sub_pos.2 ht
  have ht_eq : t = x + 1 := by dsimp [x]; ring
  rw [q4Theta_apply, ht_eq]
  let A : ℝ := (x + 1) ^ (2 * k) - 1
  let B : ℝ := ((x + 1) ^ k - 1) + (k : ℝ) * (x + 1) * ((x + 1) ^ (k - 2) - 1)
  let C : ℝ := 2 * (k : ℝ) * x * (x + 1) ^ k
  let D : ℝ := (k : ℝ) * ((x + 1) ^ (k - 1) - 1)
  let E : ℝ := ∑ i ∈ Finset.Ico 2 (k + 1), ((k.choose i : ℕ) : ℝ) * x ^ i
  have hgoal_eq :
      ((x + 1) ^ k - 1) * ((x + 1) ^ (2 * k) - 1) +
        (k : ℝ) * (x + 1) * ((x + 1) ^ (k - 2) - 1) * ((x + 1) ^ (2 * k) - 1) -
        2 * (k : ℝ) ^ 2 * (x + 1) ^ k * (x + 1 - 1) * ((x + 1) ^ (k - 1) - 1) =
      (A - C) * D + A * E := by
    have hB_eq : B = D + E := second_factor_identity hk x
    calc _ = A * B - C * D := by dsimp [A, B, C, D]; ring
      _ = (A - C) * D + A * E := by rw [hB_eq]; ring
  rw [hgoal_eq]
  have hD_pos : 0 < D := by
    dsimp [D]; have := one_lt_pow₀ (show 1 < x + 1 by linarith) (by omega : k - 1 ≠ 0)
    have : (0 : ℝ) < k := by positivity
    nlinarith
  have hE_eq : E = (x + 1) ^ k - 1 - (k : ℝ) * x := by
    have h1 := add_one_pow_sub_one k x
    have hs : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Nat.choose_one_right, pow_one] at h1
    dsimp [E]; linarith
  have hE_pos : 0 < E := by
    dsimp [E]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨2, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    have hch_r : (0 : ℝ) < ((k.choose i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by have := (Finset.mem_Ico.1 hi).2; omega)
    exact mul_pos hch_r (pow_pos hx i)
  have hA_gt : 2 * (k : ℝ) * x * (x + 1) ^ (k - 1) < A := by
    have h := pow_two_mul_sub_one_gt hk ht; rw [ht_eq] at h; simpa [A, x] using h
  have hAE_gt : (k : ℝ) * x ^ 2 * D < A * E := by
    have hstep1 := mul_lt_mul_of_pos_right hA_gt hE_pos
    have hstep2 : (k : ℝ) * x ^ 2 * D < 2 * (k : ℝ) * x * (x + 1) ^ (k - 1) * E := by
      have h := two_mul_pow_mul_excess_gt hk ht; rw [ht_eq] at h
      have h' : (k : ℝ) * x * ((x + 1) ^ (k - 1) - 1) < 2 * (x + 1) ^ (k - 1) * E := by
        rw [hE_eq]; simpa [x] using h
      calc (k : ℝ) * x ^ 2 * D
          = ((k : ℝ) * x) * ((k : ℝ) * x * ((x + 1) ^ (k - 1) - 1)) := by dsimp [D]; ring
        _ < ((k : ℝ) * x) * (2 * (x + 1) ^ (k - 1) * E) := mul_lt_mul_of_pos_left h' (by positivity)
        _ = 2 * (k : ℝ) * x * (x + 1) ^ (k - 1) * E := by ring
    exact lt_trans hstep2 hstep1
  have h1 : -(k : ℝ) * x ^ 2 * D ≤ (A - C) * D :=
    mul_le_mul_of_nonneg_right (first_factor_lower_bound hk hx) (le_of_lt hD_pos)
  linarith

/-- Explicit derivative formula for $\lambda(t)$ when $t > 0$ and $t \neq 1$:
$$\lambda'(t) = \frac{(\lambda_2 + 1)(t^k + 1)^{k-1} \vartheta(t, k)}
{t^2 (t^k - 1)(t^{k-1} - 1)^2 \bigl(\sum_{i=0}^{k-1} t^i\bigr)^k}.$$ -/
theorem q4LambdaFun_hasDerivAt {k : ℕ} (hk : 2 ≤ k) (lam2 : ℝ) {t : ℝ}
    (ht_pos : 0 < t) (ht_ne : t ≠ 1) :
    HasDerivAt (q4LambdaFun k lam2)
      ((lam2 + 1) * (t ^ k + 1) ^ (k - 1) * q4Theta k t /
        (t ^ 2 * (t ^ k - 1) * (t ^ (k - 1) - 1) ^ 2 * (q4GeomSum0 k t) ^ k)) t := by
  have hsub_ne : t - 1 ≠ 0 := sub_ne_zero.2 ht_ne
  have ht_ne0 : t ≠ 0 := ne_of_gt ht_pos
  have hpow_ne : ∀ n : ℕ, 1 ≤ n → t ^ n - 1 ≠ 0 := fun n hn h ↦ by
    have h1 : t ^ n = 1 := sub_eq_zero.1 h
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (le_of_lt ht_pos) hlt (by omega)) h1
    · exact ne_of_gt (one_lt_pow₀ hgt (by omega)) h1
  have hpowk_ne := hpow_ne k (by omega)
  have hpowkm1_ne := hpow_ne (k - 1) (by omega)
  have hpowk1_ne : t ^ k + 1 ≠ 0 := ne_of_gt (by positivity)
  have htk_eq : t ^ k = t * t ^ (k - 1) := by
    calc t ^ k = t ^ ((k - 1) + 1) := by congr 1; omega
      _ = t * t ^ (k - 1) := pow_succ' t (k - 1)
  have htkm1_eq : t ^ (k - 1) = t * t ^ (k - 2) := by
    calc t ^ (k - 1) = t ^ ((k - 2) + 1) := by congr 1; omega
      _ = t * t ^ (k - 2) := pow_succ' t (k - 2)
  let numF : ℝ → ℝ := fun u ↦ (u - 1) ^ (k + 1) * (u ^ k + 1) ^ k
  let denF : ℝ → ℝ := fun u ↦ u * (u ^ (k - 1) - 1) * (u ^ k - 1) ^ k
  have hlocally_eq : q4LambdaFun k lam2 =ᶠ[𝓝 t] fun u ↦ (lam2 + 1) * (numF u / denF u) := by
    filter_upwards [isOpen_ne.mem_nhds ht_ne] with u hu
    rw [q4LambdaFun_apply, q4GeomSum1_eq_div (by omega) hu, q4GeomSum0_eq_div hu]
    dsimp only [numF, denF]
    rw [div_pow, mul_div_mul_comm, pow_succ', ← mul_div_assoc]; field_simp [sub_ne_zero.2 hu]
  have hd_u1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hd_u1_pow : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (t - 1) ^ k * 1) t := hd_u1.fun_pow (k + 1)
  have hd_uk : HasDerivAt (fun u : ℝ ↦ u ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
    simpa using hasDerivAt_pow k t
  have hd_numF : HasDerivAt numF
      ((((k + 1 : ℕ) : ℝ) * (t - 1) ^ k * 1) * (t ^ k + 1) ^ k +
        (t - 1) ^ (k + 1) * ((k : ℝ) * (t ^ k + 1) ^ (k - 1) * ((k : ℝ) * t ^ (k - 1)))) t :=
    hd_u1_pow.mul ((hd_uk.add_const 1).fun_pow k)
  have hd_prod1 : HasDerivAt (fun u : ℝ ↦ u * (u ^ (k - 1) - 1))
      ((k : ℝ) * t ^ (k - 1) - 1) t := by
    have hfun : (fun u : ℝ ↦ u * (u ^ (k - 1) - 1)) = fun u : ℝ ↦ u ^ k - u := funext fun u ↦ by
      have hu : u ^ k = u * u ^ (k - 1) := by
        calc u ^ k = u ^ ((k - 1) + 1) := by congr 1; omega
          _ = u * u ^ (k - 1) := pow_succ' u (k - 1)
      rw [mul_sub, mul_one, hu]
    rw [hfun]; exact hd_uk.sub (hasDerivAt_id t)
  have hd_denF : HasDerivAt denF
      (((k : ℝ) * t ^ (k - 1) - 1) * (t ^ k - 1) ^ k +
        t * (t ^ (k - 1) - 1) *
          ((k : ℝ) * (t ^ k - 1) ^ (k - 1) * ((k : ℝ) * t ^ (k - 1)))) t :=
    hd_prod1.mul ((hd_uk.sub_const 1).fun_pow k)
  have hdenF_ne : denF t ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht_ne0 hpowkm1_ne) (pow_ne_zero k hpowk_ne)
  have hd_lam := ((hd_numF.div hd_denF hdenF_ne).const_mul (lam2 + 1)).congr_of_eventuallyEq
    hlocally_eq
  have hderiv_eq :
      (lam2 + 1) *
          (((((k + 1 : ℕ) : ℝ) * (t - 1) ^ k * 1 * (t ^ k + 1) ^ k +
              (t - 1) ^ (k + 1) * ((k : ℝ) * (t ^ k + 1) ^ (k - 1) * ((k : ℝ) * t ^ (k - 1)))) *
              denF t -
            numF t *
              (((k : ℝ) * t ^ (k - 1) - 1) * (t ^ k - 1) ^ k +
                t * (t ^ (k - 1) - 1) *
                  ((k : ℝ) * (t ^ k - 1) ^ (k - 1) * ((k : ℝ) * t ^ (k - 1))))) /
            denF t ^ 2) =
        (lam2 + 1) * (t ^ k + 1) ^ (k - 1) * q4Theta k t /
          (t ^ 2 * (t ^ k - 1) * (t ^ (k - 1) - 1) ^ 2 * (q4GeomSum0 k t) ^ k) := by
    rw [q4GeomSum0_eq_div ht_ne, q4Theta_apply]
    have hpow_add1 : (t ^ k + 1) ^ k = (t ^ k + 1) ^ (k - 1) * (t ^ k + 1) := by
      calc (t ^ k + 1) ^ k = (t ^ k + 1) ^ ((k - 1) + 1) := by congr 1; omega
        _ = (t ^ k + 1) ^ (k - 1) * (t ^ k + 1) := pow_succ _ (k - 1)
    have hpow_sub1 : (t ^ k - 1) ^ k = (t ^ k - 1) ^ (k - 1) * (t ^ k - 1) := by
      calc (t ^ k - 1) ^ k = (t ^ k - 1) ^ ((k - 1) + 1) := by congr 1; omega
        _ = (t ^ k - 1) ^ (k - 1) * (t ^ k - 1) := pow_succ _ (k - 1)
    dsimp only [numF, denF]
    rw [div_pow, show t ^ (2 * k) = (t ^ k) ^ 2 by rw [two_mul, pow_add, sq]]
    field_simp [hsub_ne, ht_ne0, hpowk_ne, hpowkm1_ne, hpowk1_ne]
    rw [hpow_add1, hpow_sub1]; push_cast; rw [htk_eq, htkm1_eq]; ring
  rw [← hderiv_eq]
  exact hd_lam

/-- Strict monotonicity of $\lambda(t)$ on $[1, \infty)$. -/
theorem q4LambdaFun_strictMonoOn_Ici {k : ℕ} (hk : 2 ≤ k) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    StrictMonoOn (q4LambdaFun k lam2) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((q4LambdaFun_continuousOn hk lam2).mono fun t ht ↦ lt_of_lt_of_le zero_lt_one ht) ?_
  intro t ht
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  rw [(q4LambdaFun_hasDerivAt hk lam2 ht_pos (ne_of_gt ht)).deriv]
  have hnum_pos : 0 < (lam2 + 1) * (t ^ k + 1) ^ (k - 1) * q4Theta k t :=
    mul_pos (mul_pos (by linarith) (pow_pos (by positivity) _)) (q4Theta_pos_of_one_lt hk ht)
  have hden_pos : 0 < t ^ 2 * (t ^ k - 1) * (t ^ (k - 1) - 1) ^ 2 * (q4GeomSum0 k t) ^ k :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos ht_pos) (sub_pos.2 (one_lt_pow₀ ht (by omega))))
      (sq_pos_of_pos (sub_pos.2 (one_lt_pow₀ ht (by omega)))))
      (pow_pos (q4GeomSum0_pos hk ht_pos) k)
  exact div_pos hnum_pos hden_pos

/-- Strict anti-monotonicity of $\lambda(t)$ on $(0, 1]$ via $\lambda(1/t) = \lambda(t)$. -/
theorem q4LambdaFun_strictAntiOn_Ioc {k : ℕ} (hk : 2 ≤ k) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    StrictAntiOn (q4LambdaFun k lam2) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx.1 hxy
  have hy_ge : (1 : ℝ) ≤ y⁻¹ := (one_le_inv₀ hy.1).2 hy.2
  rw [← q4LambdaFun_inv hk lam2 hx.1, ← q4LambdaFun_inv hk lam2 hy.1]
  exact q4LambdaFun_strictMonoOn_Ici hk hlam2 hy_ge (le_of_lt (lt_of_le_of_lt hy_ge hinv_lt))
    hinv_lt

/-- Linear lower bound $\lambda(t) \ge \frac{\lambda_2 + 1}{k^{k+1}} t$ for all $t \ge 1$. -/
theorem q4LambdaFun_linear_lower_bound {k : ℕ} (hk : 2 ≤ k) {lam2 : ℝ} (hlam2 : 0 < lam2)
    {t : ℝ} (ht : 1 ≤ t) :
    (lam2 + 1) / ((k : ℝ) ^ (k + 1)) * t ≤ q4LambdaFun k lam2 t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [q4LambdaFun_apply]
  have hsum0_le : q4GeomSum0 k t ≤ (k : ℝ) * t ^ (k - 1) := by
    rw [q4GeomSum0_apply]
    calc ∑ i ∈ Finset.range k, t ^ i
        ≤ ∑ _i ∈ Finset.range k, t ^ (k - 1) :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_right₀ ht (by rw [Finset.mem_range] at hi; omega)
      _ = (k : ℝ) * t ^ (k - 1) := by simp
  have hsum1_le : q4GeomSum1 k t ≤ (k : ℝ) * t ^ (k - 1) := by
    have h1 : q4GeomSum1 k t ≤ q4GeomSum0 k t := by rw [q4GeomSum0_add_one (by omega)]; linarith
    exact le_trans h1 hsum0_le
  have hden_le : q4GeomSum1 k t * (q4GeomSum0 k t) ^ k ≤
      (k : ℝ) ^ (k + 1) * t ^ (k * k - 1) := by
    have hden_pos0 : 0 ≤ q4GeomSum0 k t := le_of_lt (q4GeomSum0_pos hk ht_pos)
    have hmul_le : q4GeomSum1 k t * (q4GeomSum0 k t) ^ k ≤
        ((k : ℝ) * t ^ (k - 1)) * ((k : ℝ) * t ^ (k - 1)) ^ k :=
      mul_le_mul hsum1_le (pow_le_pow_left₀ hden_pos0 hsum0_le k) (pow_nonneg hden_pos0 k)
        (by positivity)
    have hexp : (k - 1) + (k - 1) * k = k * k - 1 := by
      have hk1 : k * k = (k - 1) + (k - 1) * k + 1 := by zify [show 1 ≤ k by omega]; ring
      omega
    have hsimp : ((k : ℝ) * t ^ (k - 1)) * ((k : ℝ) * t ^ (k - 1)) ^ k =
        (k : ℝ) ^ (k + 1) * t ^ (k * k - 1) := by
      rw [mul_pow, ← pow_mul]
      calc (k : ℝ) * t ^ (k - 1) * ((k : ℝ) ^ k * t ^ ((k - 1) * k))
          = ((k : ℝ) * (k : ℝ) ^ k) * (t ^ (k - 1) * t ^ ((k - 1) * k)) := by ring
        _ = (k : ℝ) ^ (k + 1) * t ^ ((k - 1) + (k - 1) * k) := by rw [← pow_succ', ← pow_add]
        _ = (k : ℝ) ^ (k + 1) * t ^ (k * k - 1) := by rw [hexp]
    rwa [hsimp] at hmul_le
  have hnum_ge : (lam2 + 1) * t ^ (k * k) ≤ (lam2 + 1) * (t ^ k + 1) ^ k := by
    have hpow_ge : t ^ (k * k) ≤ (t ^ k + 1) ^ k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul_of_nonneg_left hpow_ge (by linarith)
  have hden_pos : 0 < q4GeomSum1 k t * (q4GeomSum0 k t) ^ k :=
    mul_pos (q4GeomSum1_pos hk ht_pos) (pow_pos (q4GeomSum0_pos hk ht_pos) k)
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ (k + 1) := by positivity
  have ht_exp : t ^ (k * k) = t * t ^ (k * k - 1) := by
    have : 1 ≤ k * k := by nlinarith
    calc t ^ (k * k) = t ^ ((k * k - 1) + 1) := by congr 1; omega
      _ = t * t ^ (k * k - 1) := pow_succ' t _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos hden_pos]
  calc (lam2 + 1) * t * (q4GeomSum1 k t * (q4GeomSum0 k t) ^ k)
      ≤ (lam2 + 1) * t * ((k : ℝ) ^ (k + 1) * t ^ (k * k - 1)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = (lam2 + 1) * (t * t ^ (k * k - 1)) * (k : ℝ) ^ (k + 1) := by ring
    _ = (lam2 + 1) * t ^ (k * k) * (k : ℝ) ^ (k + 1) := by rw [← ht_exp]
    _ ≤ (lam2 + 1) * (t ^ k + 1) ^ k * (k : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hnum_ge (le_of_lt hk_pos)

/-- Existence and uniqueness of $t > 1$ with $\lambda(t) = \lambda$ whenever
$\lambda > \lambda_{cr}^{(1)}(k, \lambda_2)$. -/
theorem existsUnique_q4_param_gt_one {k : ℕ} (hk : 2 ≤ k) {lam lam2 : ℝ}
    (hlam2 : 0 < lam2) (hlam_gt : lambdaCr1 k lam2 < lam) :
    ∃! t : ℝ, 1 < t ∧ q4LambdaFun k lam2 t = lam := by
  let M : ℝ := max 2 (lam * (k : ℝ) ^ (k + 1) / (lam2 + 1) + 1)
  have hM_ge1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM_ge_lin : lam * (k : ℝ) ^ (k + 1) / (lam2 + 1) ≤ M := by
    have := le_max_right (2 : ℝ) (lam * (k : ℝ) ^ (k + 1) / (lam2 + 1) + 1); linarith
  have hlamM_ge : lam ≤ q4LambdaFun k lam2 M := by
    have hlb := q4LambdaFun_linear_lower_bound hk hlam2 hM_ge1
    have hmul : lam ≤ (lam2 + 1) / (k : ℝ) ^ (k + 1) * M := by
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ (k + 1) := by positivity
      have hl_pos : 0 < lam2 + 1 := by linarith
      rw [div_le_iff₀ hl_pos] at hM_ge_lin
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      linarith
    exact le_trans hmul hlb
  have hcont : ContinuousOn (q4LambdaFun k lam2) (Set.Icc 1 M) :=
    (q4LambdaFun_continuousOn hk lam2).mono fun u hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hmem : lam ∈ Set.Icc (q4LambdaFun k lam2 1) (q4LambdaFun k lam2 M) := by
    rw [q4LambdaFun_one hk lam2]; exact ⟨le_of_lt hlam_gt, hlamM_ge⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hM_ge1 hcont hmem
  have ht_gt : 1 < t := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | hlt
    · rw [q4LambdaFun_one hk lam2] at ht_eq; linarith
    · exact hlt
  refine ⟨t, ⟨ht_gt, ht_eq⟩, ?_⟩
  rintro s ⟨hs_gt, hs_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := q4LambdaFun_strictMonoOn_Ici hk hlam2 (le_of_lt hs_gt) (le_of_lt ht_gt) hlt; linarith
  · have := q4LambdaFun_strictMonoOn_Ici hk hlam2 (le_of_lt ht_gt) (le_of_lt hs_gt) hgt; linarith

/-! ### Exact Solution Structure of the Symmetric Four-Periodic System -/

/-- General positive two-variable system for $4$-periodic translation-invariant boundary laws:
$a > 0$, $c > 0$, $a = \lambda_1 \bigl(\frac{1 + \lambda_2 + a}{a + c}\bigr)^k$,
$c = \lambda_3 \bigl(\frac{1 + \lambda_2 + c}{a + c}\bigr)^k$. -/
def IsQ4GeneralSystemSol (k : ℕ) (lam1 lam2 lam3 a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧
    a = lam1 * ((1 + lam2 + a) / (a + c)) ^ k ∧
    c = lam3 * ((1 + lam2 + c) / (a + c)) ^ k

/-- Unfolding lemma for `IsQ4GeneralSystemSol`. -/
@[simp, grind =]
theorem isQ4GeneralSystemSol_iff (k : ℕ) (lam1 lam2 lam3 a c : ℝ) :
    IsQ4GeneralSystemSol k lam1 lam2 lam3 a c ↔
      0 < a ∧ 0 < c ∧
        a = lam1 * ((1 + lam2 + a) / (a + c)) ^ k ∧
        c = lam3 * ((1 + lam2 + c) / (a + c)) ^ k := by
  rfl

/-- Symmetric positive two-variable system for $4$-periodic translation-invariant boundary laws
with $\lambda_1 = \lambda_3 = \lambda$: $a > 0$, $c > 0$,
$a = \lambda \bigl(\frac{1 + \lambda_2 + a}{a + c}\bigr)^k$,
$c = \lambda \bigl(\frac{1 + \lambda_2 + c}{a + c}\bigr)^k$. -/
def IsQ4SystemSol (k : ℕ) (lam lam2 a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧
    a = lam * ((1 + lam2 + a) / (a + c)) ^ k ∧
    c = lam * ((1 + lam2 + c) / (a + c)) ^ k

/-- Equivalence between `IsQ4SystemSol` and `IsQ4GeneralSystemSol` when
$\lambda_1 = \lambda_3 = \lambda$. -/
theorem isQ4SystemSol_iff_general (k : ℕ) (lam lam2 a c : ℝ) :
    IsQ4SystemSol k lam lam2 a c ↔ IsQ4GeneralSystemSol k lam lam2 lam a c := by
  rfl

/-- Unfolding lemma for `IsQ4SystemSol`. -/
@[simp, grind =]
theorem isQ4SystemSol_iff (k : ℕ) (lam lam2 a c : ℝ) :
    IsQ4SystemSol k lam lam2 a c ↔
      0 < a ∧ 0 < c ∧
        a = lam * ((1 + lam2 + a) / (a + c)) ^ k ∧
        c = lam * ((1 + lam2 + c) / (a + c)) ^ k := by
  rfl

private lemma q4_param_to_systemSol {k : ℕ} (hk : 2 ≤ k) {lam lam2 t : ℝ}
    (hlam2 : 0 < lam2) (ht_pos : 0 < t) (ht_ne : t ≠ 1)
    (hlam_eq : q4LambdaFun k lam2 t = lam) :
    let c := (lam2 + 1) / q4GeomSum1 k t
    let a := t ^ k * c
    IsQ4SystemSol k lam lam2 a c ∧ a ≠ c ∧ (1 < t → c < a) := by
  intro c a
  have hs1_pos : 0 < q4GeomSum1 k t := q4GeomSum1_pos hk ht_pos
  have hs0_pos : 0 < q4GeomSum0 k t := q4GeomSum0_pos hk ht_pos
  have hc_pos : 0 < c := div_pos (by linarith) hs1_pos
  have ha_pos : 0 < a := mul_pos (pow_pos ht_pos k) hc_pos
  have h1_c : 1 + lam2 + c = c * q4GeomSum0 k t := by
    have hmul : c * q4GeomSum1 k t = lam2 + 1 := div_mul_cancel₀ _ (ne_of_gt hs1_pos)
    rw [q4GeomSum0_add_one (by omega), mul_add, mul_one, hmul]; ring
  have h1_a : 1 + lam2 + a = t * (c * q4GeomSum0 k t) := by
    have hmul : c * q4GeomSum1 k t = lam2 + 1 := div_mul_cancel₀ _ (ne_of_gt hs1_pos)
    have hsum_shift : t * q4GeomSum0 k t = q4GeomSum1 k t + t ^ k := by
      rw [q4GeomSum0_apply, q4GeomSum1_apply, Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range k, t * t ^ i = ∑ i ∈ Finset.Ico 1 (k + 1), t ^ i := by
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro i _; rw [pow_succ']
      rw [h1]
      have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), add_comm]
    calc 1 + lam2 + a = c * q4GeomSum1 k t + t ^ k * c := by rw [hmul]; dsimp [a]; ring
      _ = c * (q4GeomSum1 k t + t ^ k) := by ring
      _ = c * (t * q4GeomSum0 k t) := by rw [← hsum_shift]
      _ = t * (c * q4GeomSum0 k t) := by ring
  have hac : a + c = c * (t ^ k + 1) := by dsimp [a]; ring
  have hratio_c : (1 + lam2 + c) / (a + c) = q4GeomSum0 k t / (t ^ k + 1) := by
    rw [h1_c, hac]; exact mul_div_mul_left _ _ (ne_of_gt hc_pos)
  have hratio_a : (1 + lam2 + a) / (a + c) = t * (q4GeomSum0 k t / (t ^ k + 1)) := by
    rw [h1_a, hac, mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hc_pos)]
  have hlam_c : c = lam * (q4GeomSum0 k t / (t ^ k + 1)) ^ k := by
    rw [← hlam_eq, q4LambdaFun_apply, div_pow]
    dsimp [c]
    have htk1_ne : (t ^ k + 1) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (by positivity))
    have hs0_ne : (q4GeomSum0 k t) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hs0_pos)
    have hs1_ne : q4GeomSum1 k t ≠ 0 := ne_of_gt hs1_pos
    field_simp [htk1_ne, hs0_ne, hs1_ne]
  have hlam_a : a = lam * (t * (q4GeomSum0 k t / (t ^ k + 1))) ^ k := by
    rw [mul_pow]; dsimp [a]; rw [hlam_c]; ring
  refine ⟨⟨ha_pos, hc_pos, by rwa [hratio_a], by rwa [hratio_c]⟩, ?_, ?_⟩
  · intro heq
    have htk1 : t ^ k = 1 :=
      mul_right_cancel₀ (ne_of_gt hc_pos) (by simpa [a] using heq : t ^ k * c = 1 * c)
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (le_of_lt ht_pos) hlt (by omega)) htk1
    · exact ne_of_gt (one_lt_pow₀ hgt (by omega)) htk1
  · intro ht_gt
    have htk : 1 < t ^ k := one_lt_pow₀ ht_gt (by omega)
    dsimp [a]; nlinarith

private lemma q4_systemSol_to_param {k : ℕ} (hk : 2 ≤ k) {lam lam2 a c : ℝ}
    (hlam : 0 < lam) (hlam2 : 0 < lam2) (hsol : IsQ4SystemSol k lam lam2 a c) (hne : a ≠ c) :
    let t := (1 + lam2 + a) / (1 + lam2 + c)
    0 < t ∧ t ≠ 1 ∧ c = (lam2 + 1) / q4GeomSum1 k t ∧ a = t ^ k * c ∧
      q4LambdaFun k lam2 t = lam ∧ (c < a ↔ 1 < t) := by
  intro t
  rw [isQ4SystemSol_iff] at hsol
  obtain ⟨ha_pos, hc_pos, ha_eq, hc_eq⟩ := hsol
  have hda_pos : 0 < 1 + lam2 + a := by linarith
  have hdc_pos : 0 < 1 + lam2 + c := by linarith
  have ht_pos : 0 < t := div_pos hda_pos hdc_pos
  have ht_ne : t ≠ 1 := by
    intro h1
    have : 1 + lam2 + a = 1 + lam2 + c := (div_eq_one_iff_eq (ne_of_gt hdc_pos)).1 h1
    exact hne (by linarith)
  have ha_div_c : a = t ^ k * c := by
    have hratio : a / c = t ^ k := by
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      have hac_ne : a + c ≠ 0 := ne_of_gt (add_pos ha_pos hc_pos)
      calc a / c
          = (lam * ((1 + lam2 + a) / (a + c)) ^ k) /
              (lam * ((1 + lam2 + c) / (a + c)) ^ k) := by rw [← ha_eq, ← hc_eq]
        _ = ((1 + lam2 + a) / (a + c)) ^ k / ((1 + lam2 + c) / (a + c)) ^ k :=
            mul_div_mul_left _ _ hlam_ne
        _ = (((1 + lam2 + a) / (a + c)) / ((1 + lam2 + c) / (a + c))) ^ k := (div_pow _ _ k).symm
        _ = t ^ k := by congr 1; dsimp [t]; exact div_div_div_cancel_right₀ hac_ne _ _
    calc a = (a / c) * c := (div_mul_cancel₀ a (ne_of_gt hc_pos)).symm
      _ = t ^ k * c := by rw [hratio]
  have hfactor : (t - 1) * (c * q4GeomSum1 k t - (lam2 + 1)) = 0 := by
    have hdef : 1 + lam2 + a = t * (1 + lam2 + c) := (div_eq_iff (ne_of_gt hdc_pos)).1 rfl
    have hgeom : (t - 1) * q4GeomSum1 k t = t ^ k - t := by
      rw [q4GeomSum1_eq_div (by omega) ht_ne]
      have htk : t ^ k = t * t ^ (k - 1) := by
        calc t ^ k = t ^ ((k - 1) + 1) := by congr 1; omega
          _ = t * t ^ (k - 1) := pow_succ' t (k - 1)
      field_simp [sub_ne_zero.2 ht_ne]; rw [htk]; ring
    calc (t - 1) * (c * q4GeomSum1 k t - (lam2 + 1))
        = c * ((t - 1) * q4GeomSum1 k t) - (t - 1) * (lam2 + 1) := by ring
      _ = c * (t ^ k - t) - (t - 1) * (lam2 + 1) := by rw [hgeom]
      _ = (1 + lam2 + a) - t * (1 + lam2 + c) := by rw [ha_div_c]; ring
      _ = 0 := sub_eq_zero.2 hdef
  have hc_formula : c = (lam2 + 1) / q4GeomSum1 k t := by
    have hzero : c * q4GeomSum1 k t - (lam2 + 1) = 0 :=
      (mul_eq_zero.1 hfactor).resolve_left (sub_ne_zero.2 ht_ne)
    exact eq_div_of_mul_eq (ne_of_gt (q4GeomSum1_pos hk ht_pos)) (sub_eq_zero.1 hzero)
  have hlam_eq : q4LambdaFun k lam2 t = lam := by
    have h1_c : 1 + lam2 + c = c * q4GeomSum0 k t := by
      have hmul : c * q4GeomSum1 k t = lam2 + 1 := by
        rw [hc_formula, div_mul_cancel₀ _ (ne_of_gt (q4GeomSum1_pos hk ht_pos))]
      rw [q4GeomSum0_add_one (by omega), mul_add, mul_one, hmul]; ring
    have hac : a + c = c * (t ^ k + 1) := by rw [ha_div_c]; ring
    have hratio : (1 + lam2 + c) / (a + c) = q4GeomSum0 k t / (t ^ k + 1) := by
      rw [h1_c, hac]; exact mul_div_mul_left _ _ (ne_of_gt hc_pos)
    rw [hratio] at hc_eq
    rw [q4LambdaFun_apply]
    have hs0_ne : (q4GeomSum0 k t) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (q4GeomSum0_pos hk ht_pos))
    have hs1_ne : q4GeomSum1 k t ≠ 0 := ne_of_gt (q4GeomSum1_pos hk ht_pos)
    have htk1_ne : (t ^ k + 1) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (by positivity))
    rw [hc_formula, div_pow] at hc_eq
    field_simp [hs0_ne, hs1_ne, htk1_ne] at hc_eq ⊢
    linarith
  refine ⟨ht_pos, ht_ne, hc_formula, ha_div_c, hlam_eq, ?_⟩
  dsimp [t]; rw [one_lt_div hdc_pos]; constructor <;> intro h <;> linarith

private lemma IsQ4SystemSol.symm {k : ℕ} {lam lam2 a c : ℝ} (h : IsQ4SystemSol k lam lam2 a c) :
    IsQ4SystemSol k lam lam2 c a := by
  rw [isQ4SystemSol_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h1, by rw [add_comm c a]; exact h4, by rw [add_comm c a]; exact h3⟩

/-- Complete solution classification for `IsQ4SystemSol k lam lam2` across
$\lambda_{cr}^{(1)}(k, \lambda_2)$ for $k \ge 2$, $\lambda > 0$, and $\lambda_2 > 0$:
1. For $0 < \lambda \le \lambda_{cr}^{(1)}(k, \lambda_2)$, there is a unique positive solution,
   namely the diagonal solution `(a*, a*)`.
2. For $\lambda_{cr}^{(1)}(k, \lambda_2) < \lambda$, the positive solution set is
   `{(a*, a*), (a₁, c₁), (c₁, a₁)}` with `0 < c₁ < a₁`, where `a*` is the unique positive root
   of $a = \lambda ((1 + \lambda_2 + a)/(2a))^k$. -/
theorem proposition1_q4_solutions {k : ℕ} (hk : 2 ≤ k) {lam lam2 : ℝ}
    (hlam : 0 < lam) (hlam2 : 0 < lam2) :
    (lam ≤ lambdaCr1 k lam2 →
      ∃! p : ℝ × ℝ, IsQ4SystemSol k lam lam2 p.1 p.2 ∧ p.1 = p.2) ∧
    (lam ≤ lambdaCr1 k lam2 →
      ∀ a c : ℝ, IsQ4SystemSol k lam lam2 a c → a = c) ∧
    (lambdaCr1 k lam2 < lam →
      ∃ aStar a₁ c₁ : ℝ,
        0 < aStar ∧ aStar = lam * ((1 + lam2 + aStar) / (2 * aStar)) ^ k ∧
        IsQ4SystemSol k lam lam2 aStar aStar ∧
        IsQ4SystemSol k lam lam2 a₁ c₁ ∧
        IsQ4SystemSol k lam lam2 c₁ a₁ ∧
        c₁ < a₁ ∧
        ∀ a c : ℝ, IsQ4SystemSol k lam lam2 a c ↔
          (a = aStar ∧ c = aStar) ∨ (a = a₁ ∧ c = c₁) ∨ (a = c₁ ∧ c = a₁)) := by
  obtain ⟨aStar, ⟨haStar_pos, haStar_eq⟩, haStar_uniq⟩ :=
    lemma2_existsUnique_pos_root hk hlam hlam2
  have hdiag_iff : ∀ a : ℝ, IsQ4SystemSol k lam lam2 a a ↔ a = aStar := fun a ↦ by
    rw [isQ4SystemSol_iff]
    constructor
    · rintro ⟨ha_pos, _, ha_eq, _⟩
      have h2a : a + a = 2 * a := by ring
      rw [h2a] at ha_eq; exact haStar_uniq a ⟨ha_pos, ha_eq⟩
    · intro ha; rw [ha]
      have h2a : aStar + aStar = 2 * aStar := by ring
      refine ⟨haStar_pos, haStar_pos, ?_, ?_⟩ <;> rw [h2a] <;> exact haStar_eq
  have hle_diag : lam ≤ lambdaCr1 k lam2 → ∀ a c : ℝ, IsQ4SystemSol k lam lam2 a c → a = c := by
    intro hlam_le a c hsol
    by_contra hne
    let t : ℝ := (1 + lam2 + a) / (1 + lam2 + c)
    obtain ⟨ht_pos, ht_ne, _, _, hlam_eq, _⟩ := q4_systemSol_to_param hk hlam hlam2 hsol hne
    change 0 < t at ht_pos; change t ≠ 1 at ht_ne; change q4LambdaFun k lam2 t = lam at hlam_eq
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hgt1 : lambdaCr1 k lam2 < q4LambdaFun k lam2 t := by
        rw [← q4LambdaFun_one hk lam2]
        exact q4LambdaFun_strictAntiOn_Ioc hk hlam2 ⟨ht_pos, le_of_lt hlt⟩
          ⟨zero_lt_one, le_rfl⟩ hlt
      linarith
    · have hgt1 : lambdaCr1 k lam2 < q4LambdaFun k lam2 t := by
        rw [← q4LambdaFun_one hk lam2]
        exact q4LambdaFun_strictMonoOn_Ici hk hlam2 le_rfl (le_of_lt hgt) hgt
      linarith
  refine ⟨?_, hle_diag, ?_⟩
  · intro _
    refine ⟨(aStar, aStar), ⟨(hdiag_iff aStar).2 rfl, rfl⟩, ?_⟩
    rintro ⟨a, c⟩ ⟨hsol, hac⟩
    dsimp only at hsol hac; subst hac; rw [(hdiag_iff a).1 hsol]
  · intro hlam_gt
    obtain ⟨t₀, ⟨ht₀_gt, ht₀_eq⟩, ht₀_uniq⟩ := existsUnique_q4_param_gt_one hk hlam2 hlam_gt
    let c₁ : ℝ := (lam2 + 1) / q4GeomSum1 k t₀
    let a₁ : ℝ := t₀ ^ k * c₁
    have hsol1 := q4_param_to_systemSol hk hlam2 (lt_trans zero_lt_one ht₀_gt) (ne_of_gt ht₀_gt)
      ht₀_eq
    have hsol_ac : IsQ4SystemSol k lam lam2 a₁ c₁ := hsol1.1
    refine ⟨aStar, a₁, c₁, haStar_pos, haStar_eq, (hdiag_iff aStar).2 rfl,
      hsol_ac, hsol_ac.symm, hsol1.2.2 ht₀_gt, fun a c ↦ ⟨fun hsol ↦ ?_, ?_⟩⟩
    · by_cases heq : a = c
      · subst heq; exact Or.inl ⟨(hdiag_iff a).1 hsol, (hdiag_iff a).1 hsol⟩
      · obtain ⟨_, ht_ne, hc_eq, ha_eq, hlam_eq, hlt_iff⟩ :=
          q4_systemSol_to_param hk hlam hlam2 hsol heq
        rcases lt_or_gt_of_ne ht_ne with hlt | hgt
        · obtain ⟨_, _, ha_eq', hc_eq', hlam_eq', hlt_iff'⟩ :=
            q4_systemSol_to_param hk hlam hlam2 hsol.symm (Ne.symm heq)
          have ha_lt_c : a < c := by
            by_contra hnot
            exact not_lt_of_gt hlt (hlt_iff.1 (lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm heq)))
          have hs_eq := ht₀_uniq _ ⟨hlt_iff'.1 ha_lt_c, hlam_eq'⟩
          have ha_c1 : a = c₁ := by dsimp [c₁]; rw [← hs_eq]; exact ha_eq'
          have hc_a1 : c = a₁ := by dsimp [a₁]; rw [← hs_eq, ← ha_c1]; exact hc_eq'
          exact Or.inr (Or.inr ⟨ha_c1, hc_a1⟩)
        · have ht_eq := ht₀_uniq _ ⟨hgt, hlam_eq⟩
          have hc_c1 : c = c₁ := by dsimp [c₁]; rw [← ht_eq]; exact hc_eq
          have ha_a1 : a = a₁ := by dsimp [a₁]; rw [← ht_eq, ← hc_c1]; exact ha_eq
          exact Or.inr (Or.inl ⟨ha_a1, hc_c1⟩)
    · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩)
      · rw [ha, hc]; exact (hdiag_iff aStar).2 rfl
      · rw [ha, hc]; exact hsol_ac
      · rw [ha, hc]; exact hsol_ac.symm

/-! ### Four-Periodic Boundary Laws, Counterexample, and Classification -/

private lemma q4Seq_eq_iff {lam2 a₁ c₁ a₂ c₂ : ℝ} :
    q4Seq lam2 a₁ c₁ = q4Seq lam2 a₂ c₂ ↔ a₁ = a₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have h3 := congrFun h 3
    norm_num [q4Seq_apply] at h1 h3
    exact ⟨h1, h3⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Characterization of $4$-periodic normalized TI boundary laws for `q4Activity lam lam2`:
for $\lambda_2 > 0$, `IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z` holds iff
`z = q4Seq lam2 a c` for a solution `(a, c)` of `IsQ4SystemSol k lam lam2 a c`. -/
theorem q4_ti_boundaryLaw_iff (k : ℕ) {lam lam2 : ℝ} (hlam2 : 0 < lam2) (z : ℤ → ℝ) :
    IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z ↔
      ∃ a c : ℝ, IsQ4SystemSol k lam lam2 a c ∧ z = q4Seq lam2 a c := by
  constructor
  · rintro ⟨hz, hper⟩
    have hform := hz.four_periodic_form hper
    rw [isTIBoundaryLaw_def, isTISolution_def] at hz
    have hlam2_eq : q4Activity lam lam2 2 = lam2 := by norm_num [q4Activity_apply]
    have hz0 : z 0 = 1 := hz.2.1
    have hz2 : z 2 = lam2 := by
      have h := (hform 0).2.2.1; norm_num [hlam2_eq] at h; exact h
    have hz4 : z 4 = 1 := by have h := (hform 1).1; norm_num at h; exact h
    have hzm1 : z (-1) = z 3 := by have h := (hform (-1)).2.2.2; norm_num at h; exact h
    refine ⟨z 1, z 3, ?_, ?_⟩
    · rw [isQ4SystemSol_iff]
      refine ⟨hz.1.1 1, hz.1.1 3, ?_, ?_⟩
      · have hodd0 := (hz.1.2 0).1
        norm_num [q4Activity_apply] at hodd0
        rw [hz0, hz2, hzm1, add_comm (z 3) (z 1)] at hodd0
        have hnum : 1 + z 1 + lam2 = 1 + lam2 + z 1 := by ring
        rw [hnum] at hodd0; exact hodd0
      · have hodd1 := (hz.1.2 1).1
        norm_num [q4Activity_apply] at hodd1
        rw [hz2, hz4, hzm1, add_comm (z 3) (z 1)] at hodd1
        have hnum : lam2 + z 3 + 1 = 1 + lam2 + z 3 := by ring
        rw [hnum] at hodd1; exact hodd1
    · funext i
      rw [q4Seq_apply]
      have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have hi : i = 4 * (i / 4) := by omega
        simp only [h0, ↓reduceIte]; rw [hi]; exact (hform (i / 4)).1
      · have hi : i = 4 * (i / 4) + 1 := by omega
        simp only [h1, ↓reduceIte]; norm_num; rw [hi]; exact (hform (i / 4)).2.1
      · have hi : i = 4 * (i / 4) + 2 := by omega
        simp only [h2, ↓reduceIte]; norm_num; rw [hi, (hform (i / 4)).2.2.1, hlam2_eq]
      · have hi : i = 4 * (i / 4) + 3 := by omega
        simp only [h3]; norm_num; rw [hi]; exact (hform (i / 4)).2.2.2
  · rintro ⟨a, c, hsol, rfl⟩
    rw [isQ4SystemSol_iff] at hsol
    obtain ⟨ha_pos, hc_pos, ha_eq, hc_eq⟩ := hsol
    rw [isTIBoundaryLaw_def, isTISolution_def, isSpinPeriodic_iff]
    refine ⟨⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩, by decide, fun i ↦ ?_⟩
    · rw [q4Seq_apply]; split_ifs; exacts [zero_lt_one, ha_pos, hlam2, hc_pos]
    · have hzm1 : q4Seq lam2 a c (-1) = c := by norm_num [q4Seq_apply]
      have hz1 : q4Seq lam2 a c 1 = a := by norm_num [q4Seq_apply]
      rw [hzm1, hz1, add_comm c a]
      rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h0 : (2 * (j + j)) % 4 = 0 := by omega
        have h1 : (2 * (j + j) + 1) % 4 = 1 := by omega
        have h2 : (2 * (j + j) + 2) % 4 = 2 := by omega
        have hm1 : (2 * (j + j) - 1) % 4 = 3 := by omega
        simp only [q4Seq_apply, q4Activity_apply, h0, h1, h2, hm1, ↓reduceIte]
        norm_num
        refine ⟨?_, ?_⟩
        · have hnum : 1 + a + lam2 = 1 + lam2 + a := by ring
          rw [hnum]; exact ha_eq
        · rw [add_comm c a, div_self (ne_of_gt (add_pos ha_pos hc_pos)), one_pow]
      · have h0 : (2 * (2 * j + 1)) % 4 = 2 := by omega
        have h1 : (2 * (2 * j + 1) + 1) % 4 = 3 := by omega
        have h2 : (2 * (2 * j + 1) + 2) % 4 = 0 := by omega
        have hm1 : (2 * (2 * j + 1) - 1) % 4 = 1 := by omega
        simp only [q4Seq_apply, q4Activity_apply, h0, h1, h2, hm1, ↓reduceIte]
        norm_num
        refine ⟨?_, ?_⟩
        · have hnum : lam2 + c + 1 = 1 + lam2 + c := by ring
          rw [hnum]; exact hc_eq
        · rw [div_self (ne_of_gt (add_pos ha_pos hc_pos)), one_pow, mul_one]
    · norm_num [q4Seq_apply]
    · norm_num [q4Activity_apply]
    · simp [q4Seq_apply]

/-- When $\lambda_2 \neq 1$, the $2$-periodic sequence `q2Seq a` (`(..., 1, a, 1, a, ...)`, having
`z (4 * i + 2) = 1`) cannot satisfy `IsTIBoundaryLaw k (q4Activity lam lam2)` for any `k`, `lam`,
and `a`. -/
theorem eq16_general_lam2_counterexample (k : ℕ) {lam lam2 a : ℝ} (hlam2_ne : lam2 ≠ 1) :
    ¬ IsTIBoundaryLaw k (q4Activity lam lam2) (q2Seq a) := by
  intro hz
  have hper : IsSpinPeriodic 4 (q2Seq a) := by
    rw [isSpinPeriodic_iff]
    refine ⟨by decide, fun i ↦ ?_⟩
    simp only [q2Seq_apply]
    have hiff : Even (i + (4 : ℕ)) ↔ Even i := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m + 2, by omega⟩
    by_cases hi : Even i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.2 hi) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.1 h) hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  have h2 := (hz.four_periodic_form hper 0).2.2.1
  norm_num [q2Seq_apply, q4Activity_apply] at h2
  exact hlam2_ne h2.symm

/-- Classification of $4$-periodic translation-invariant non-probability Gibbs measures for
$k \ge 2$, $\lambda_2 > 0$, and $\lambda > 0$ under `q4Activity lam lam2`:
1. If $\lambda \le \lambda_{cr}^{(1)}(k, \lambda_2)$, there exists a unique $4$-periodic
   normalized TI boundary law `z` (`q4Seq lam2 a* a*`), it is non-normalisable, and on any Cayley
   tree `(T, x₀)` of order `k` there exists a unique normalized $4$-periodic TI non-probability
   Gibbs measure `μ₀` (`μ₀ Set.univ = ⊤`), with every $4$-periodic TI Gibbs measure having
   boundary law `z`.
2. If $\lambda_{cr}^{(1)}(k, \lambda_2) < \lambda$, there exist three pairwise distinct
   $4$-periodic normalized TI boundary laws `z₀, z₁, z₂`, and on any Cayley tree `(T, x₀)` of
   order `k` they induce three pairwise distinct normalized $4$-periodic TI non-probability Gibbs
   measures `μ₀, μ₁, μ₂` (`μ Set.univ = ⊤`), exhausting all $4$-periodic TI Gibbs measures up to
   normalization. -/
theorem theorem2_q4_ti_classification.{u} {k : ℕ} (hk : 2 ≤ k) {lam lam2 : ℝ}
    (hlam : 0 < lam) (hlam2 : 0 < lam2) :
    (lam ≤ lambdaCr1 k lam2 →
      (∃! z : ℤ → ℝ, IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z) ∧
        ∀ z : ℤ → ℝ, IsTIBoundaryLaw k (q4Activity lam lam2) z → IsSpinPeriodic 4 z →
          ¬ IsNormalisable z ∧
            (∃ aStar : ℝ, 0 < aStar ∧ aStar = lam * ((1 + lam2 + aStar) / (2 * aStar)) ^ k ∧
              z = q4Seq lam2 aStar aStar) ∧
            ∀ {V : Type u} {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V),
              IsCayleyTree T k →
              (∃! μ₀ : MeasureTheory.Measure (V → ℤ),
                IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z μ₀ ∧
                  μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ₀ Set.univ = ⊤) ∧
              ∀ {z' : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
                IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z' μ →
                  z' = z ∧ μ Set.univ = ⊤) ∧
    (lambdaCr1 k lam2 < lam →
      ∃ z₀ z₁ z₂ : ℤ → ℝ,
        z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ ∧
        ¬ IsNormalisable z₀ ∧ ¬ IsNormalisable z₁ ∧ ¬ IsNormalisable z₂ ∧
        (∀ z : ℤ → ℝ,
          (IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z) ↔
            z = z₀ ∨ z = z₁ ∨ z = z₂) ∧
        (∀ {V : Type u} {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V),
          IsCayleyTree T k →
          (∃ μ₀ μ₁ μ₂ : MeasureTheory.Measure (V → ℤ),
            μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
            (∀ μ, (IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z₀ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₀) ∧
            (∀ μ, (IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z₁ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₁) ∧
            (∀ μ, (IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z₂ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₂)) ∧
          ∀ {z' : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
            IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z' μ →
              (z' = z₀ ∨ z' = z₁ ∨ z' = z₂) ∧ μ Set.univ = ⊤) ∧
        ∃ aStar a₁ c₁ : ℝ,
          0 < aStar ∧ aStar = lam * ((1 + lam2 + aStar) / (2 * aStar)) ^ k ∧
          c₁ < a₁ ∧ IsQ4SystemSol k lam lam2 a₁ c₁ ∧
          z₀ = q4Seq lam2 aStar aStar ∧ z₁ = q4Seq lam2 a₁ c₁ ∧ z₂ = q4Seq lam2 c₁ a₁) := by
  obtain ⟨hprop_uniq, hprop_diag, hprop_three⟩ := proposition1_q4_solutions hk hlam hlam2
  have hlam_pos : ∀ i : ℤ, 0 < q4Activity lam lam2 i := fun i ↦ by
    rw [q4Activity_apply]; split_ifs; exacts [zero_lt_one, hlam2, hlam]
  have hex_meas : ∀ {V : Type u} {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V),
      IsCayleyTree T k → ∀ {z : ℤ → ℝ},
      IsTIBoundaryLaw k (q4Activity lam lam2) z → IsSpinPeriodic 4 z →
      ∃! μ : MeasureTheory.Measure (V → ℤ),
        IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 z μ ∧
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤ := by
    intro V T _ x₀ hT z hz hper
    have hdeg : T.degree x₀ - 1 = k := by have := ((isCayleyTree_def T k).1 hT).2 x₀; omega
    obtain ⟨μ₀, ⟨hμ₀_g, hμ₀_n, hμ₀_t⟩, hμ₀_u⟩ := hz.exists_isGibbsMeasure hT x₀ hlam_pos
    refine ⟨μ₀, ⟨by rw [isQPeriodicTIGibbsMeasure_def, hdeg]; exact ⟨hz, hper, hμ₀_g⟩,
      hμ₀_n, hμ₀_t 4 hper⟩, fun μ' ⟨hμ'_qp, hμ'_n, _⟩ ↦ ?_⟩
    have hμ'_g := ((isQPeriodicTIGibbsMeasure_def T x₀ _ 4 _ μ').1 hμ'_qp).2.2
    exact hμ₀_u μ' ⟨hμ'_g, hμ'_n, fun q hq ↦
      hμ'_g.measure_univ_eq_top_of_ti_periodic hlam_pos hz hq⟩
  constructor
  · intro hle
    obtain ⟨⟨aStar, aStar'⟩, ⟨hsol_star, heq_star⟩, hpair_uniq⟩ := hprop_uniq hle
    dsimp only at hsol_star heq_star; subst heq_star
    have haStar_eq : aStar = lam * ((1 + lam2 + aStar) / (2 * aStar)) ^ k := by
      have h := hsol_star.2.2.1; rwa [show aStar + aStar = 2 * aStar by ring] at h
    have heq_z : ∀ z : ℤ → ℝ,
        IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z →
        z = q4Seq lam2 aStar aStar := fun z hz ↦ by
      obtain ⟨a, c, hsol, rfl⟩ := (q4_ti_boundaryLaw_iff k hlam2 z).1 hz
      have hac := hprop_diag hle a c hsol; subst hac
      have ha : a = aStar := congrArg Prod.fst (hpair_uniq (a, a) ⟨hsol, rfl⟩)
      rw [ha]
    refine ⟨⟨q4Seq lam2 aStar aStar,
      (q4_ti_boundaryLaw_iff k hlam2 _).2 ⟨aStar, aStar, hsol_star, rfl⟩, heq_z⟩,
      fun z hz hper ↦ ?_⟩
    have hz_eq := heq_z z ⟨hz, hper⟩
    have hz0 : z 0 = 1 := ((isTIBoundaryLaw_def k (q4Activity lam lam2) z).1 hz).2.1
    refine ⟨not_isNormalisable_of_isSpinPeriodic hper hz0,
      ⟨aStar, hsol_star.1, haStar_eq, hz_eq⟩,
      fun {V T _} x₀ hT ↦ ⟨hex_meas x₀ hT hz hper, fun {z' μ} hμ ↦ ?_⟩⟩
    have hdeg : T.degree x₀ - 1 = k := by have := ((isCayleyTree_def T k).1 hT).2 x₀; omega
    rw [isQPeriodicTIGibbsMeasure_def, hdeg] at hμ
    exact ⟨(heq_z z' ⟨hμ.1, hμ.2.1⟩).trans hz_eq.symm,
      hμ.2.2.measure_univ_eq_top_of_ti_periodic hlam_pos hμ.1 hμ.2.1⟩
  · intro hgt
    obtain ⟨aStar, a₁, c₁, haStar_pos, haStar_eq, hsol0, hsol1, hsol2, hlt_ca, hall⟩ :=
      hprop_three hgt
    let z₀ : ℤ → ℝ := q4Seq lam2 aStar aStar
    let z₁ : ℤ → ℝ := q4Seq lam2 a₁ c₁
    let z₂ : ℤ → ℝ := q4Seq lam2 c₁ a₁
    have h01 : z₀ ≠ z₁ := fun h ↦ by obtain ⟨h1, h2⟩ := q4Seq_eq_iff.1 h; linarith
    have h02 : z₀ ≠ z₂ := fun h ↦ by obtain ⟨h1, h2⟩ := q4Seq_eq_iff.1 h; linarith
    have h12 : z₁ ≠ z₂ := fun h ↦ by obtain ⟨h1, _⟩ := q4Seq_eq_iff.1 h; linarith
    have hz0_bl := (q4_ti_boundaryLaw_iff k hlam2 z₀).2 ⟨aStar, aStar, hsol0, rfl⟩
    have hz1_bl := (q4_ti_boundaryLaw_iff k hlam2 z₁).2 ⟨a₁, c₁, hsol1, rfl⟩
    have hz2_bl := (q4_ti_boundaryLaw_iff k hlam2 z₂).2 ⟨c₁, a₁, hsol2, rfl⟩
    have hiff_z : ∀ z : ℤ → ℝ,
        (IsTIBoundaryLaw k (q4Activity lam lam2) z ∧ IsSpinPeriodic 4 z) ↔
          z = z₀ ∨ z = z₁ ∨ z = z₂ := fun z ↦ by
      rw [q4_ti_boundaryLaw_iff k hlam2 z]
      refine ⟨fun ⟨a, c, hsol, hz⟩ ↦ ?_, ?_⟩
      · rcases (hall a c).1 hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl hz, Or.inr (Or.inl hz), Or.inr (Or.inr hz)]
      · rintro (rfl | rfl | rfl)
        exacts [⟨aStar, aStar, hsol0, rfl⟩, ⟨a₁, c₁, hsol1, rfl⟩, ⟨c₁, a₁, hsol2, rfl⟩]
    refine ⟨z₀, z₁, z₂, h01, h02, h12,
      not_isNormalisable_of_isSpinPeriodic hz0_bl.2 (by simp [z₀, q4Seq_apply]),
      not_isNormalisable_of_isSpinPeriodic hz1_bl.2 (by simp [z₁, q4Seq_apply]),
      not_isNormalisable_of_isSpinPeriodic hz2_bl.2 (by simp [z₂, q4Seq_apply]),
      hiff_z, fun {V T _} x₀ hT ↦ ⟨?_, fun {z' μ} hμ ↦ ?_⟩,
      aStar, a₁, c₁, haStar_pos, haStar_eq, hlt_ca, hsol1, rfl, rfl, rfl⟩
    · obtain ⟨μ₀, hμ₀, hμ₀_u⟩ := hex_meas x₀ hT hz0_bl.1 hz0_bl.2
      obtain ⟨μ₁, hμ₁, hμ₁_u⟩ := hex_meas x₀ hT hz1_bl.1 hz1_bl.2
      obtain ⟨μ₂, hμ₂, hμ₂_u⟩ := hex_meas x₀ hT hz2_bl.1 hz2_bl.2
      have hcyl : ∀ {a c : ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
          IsTIBoundaryLaw k (q4Activity lam lam2) (q4Seq lam2 a c) →
          IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam lam2) 4 (q4Seq lam2 a c) μ →
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 →
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) =
            ENNReal.ofReal (a * ((1 + a + lam2) / (c + a))) ∧
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 3}) =
            ENNReal.ofReal (c * ((lam2 + c + 1) / (c + a))) := by
        intro a c μ hti hqp hnorm
        have hg := ((isQPeriodicTIGibbsMeasure_def T x₀ _ 4 _ μ).1 hqp).2.2
        have h1 := hg.cylinder_singleton_odd_of_ti hT hlam_pos hti hnorm 0
        have h3 := hg.cylinder_singleton_odd_of_ti hT hlam_pos hti hnorm 1
        norm_num [q4Seq_apply] at h1 h3
        exact ⟨h1, h3⟩
      obtain ⟨h0_1, h0_3⟩ := hcyl hz0_bl.1 hμ₀.1 hμ₀.2.1
      obtain ⟨h1_1, h1_3⟩ := hcyl hz1_bl.1 hμ₁.1 hμ₁.2.1
      obtain ⟨h2_1, h2_3⟩ := hcyl hz2_bl.1 hμ₂.1 hμ₂.2.1
      have hc₁_pos : 0 < c₁ := hsol1.2.1; have ha₁_pos : 0 < a₁ := hsol1.1
      have h0_eq : μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) =
          μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 3}) := by
        rw [h0_1, h0_3]; congr 1; ring
      have h1_gt : μ₁ (MeasureTheory.cylinder {x₀} {fun _ ↦ 3}) <
          μ₁ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) := by
        rw [h1_1, h1_3]; refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 ?_
        rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by linarith)]
        nlinarith
      have h2_lt : μ₂ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) <
          μ₂ (MeasureTheory.cylinder {x₀} {fun _ ↦ 3}) := by
        rw [h2_1, h2_3]; refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 ?_
        rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by linarith)]
        nlinarith
      refine ⟨μ₀, μ₁, μ₂, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
        fun μ ↦ ⟨fun h ↦ hμ₀_u μ h, fun h ↦ h ▸ hμ₀⟩,
        fun μ ↦ ⟨fun h ↦ hμ₁_u μ h, fun h ↦ h ▸ hμ₁⟩,
        fun μ ↦ ⟨fun h ↦ hμ₂_u μ h, fun h ↦ h ▸ hμ₂⟩⟩
      · rw [h] at h0_eq; exact (ne_of_lt h1_gt) h0_eq.symm
      · rw [h] at h0_eq; exact (ne_of_lt h2_lt) h0_eq
      · rw [h] at h1_gt; exact lt_asymm h1_gt h2_lt
    · have hdeg : T.degree x₀ - 1 = k := by have := ((isCayleyTree_def T k).1 hT).2 x₀; omega
      rw [isQPeriodicTIGibbsMeasure_def, hdeg] at hμ
      exact ⟨(hiff_z z').1 ⟨hμ.1, hμ.2.1⟩,
        hμ.2.2.measure_univ_eq_top_of_ti_periodic hlam_pos hμ.1 hμ.2.1⟩

end Papers.arxiv_2307_03432
