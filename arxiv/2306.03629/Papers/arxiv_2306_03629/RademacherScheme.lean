module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03629.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Rademacher Functions, Khintchine Inequalities, and the $L_{p + 1/n}$ Scheme

Formalization of Example 3.6 in Section 3 of Aksoy and Thiong (*Equality in Degrees of
Compactness: Schauder's Theorem and s-numbers*, `arXiv:2306.03629`): Rademacher functions on
$[0, 1]$, dyadic orthogonality, Khintchine's inequalities for $1 \le p < \infty$, the linear
topological isomorphism $\ell_2 \simeq_L R_p \subseteq L_p[0, 1]$, the scheme
$A_n = L_{p + 1/n}[0, 1]$, and the non-compact $Q$-compact projection $P : L_p[0, 1] \to R_p$
for $p \ge 2$.

## Source correspondence

From `main.tex` (`arXiv:2306.03629`), Section 3, Example 3.6
(`main.tex:386-417`): `unitIntervalVol`, `rademacherReal`, `rademacherLp`,
`integral_rademacherReal_comp`, `rademacherLp_two_orthonormal`, `khintchine_inequality`,
`rademacherEquivL2`, `lpTailSubmodule`, `lpExponentScheme`, `rademacherProjection`,
`rademacherProjection_isQCompactOp`, `rademacherProjection_not_isCompactOperator`.
-/

public section

namespace Papers.arxiv_2306_03629
open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Unit Interval Measure and Rademacher Functions -/

/-- Lebesgue measure restricted to `[0, 1)`. -/
noncomputable def unitIntervalVol : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
/-- Definitional unfolding of `unitIntervalVol`. -/
theorem unitIntervalVol_def : unitIntervalVol = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitIntervalVol]
/-- `[0, 1)` and `[0, 1]` carry the same restricted Lebesgue measure. -/
theorem unitIntervalVol_eq_restrict_Icc :
    unitIntervalVol = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalVol_def]; exact Measure.restrict_congr_set Ico_ae_eq_Icc
instance instIsProbabilityMeasureUnitIntervalVol : IsProbabilityMeasure unitIntervalVol where
  measure_univ := by rw [unitIntervalVol_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico]; norm_num
/-- The `n`-th Rademacher function on `ℝ`, given by `(-1) ^ ⌊2 ^ (n + 1) * t⌋`. -/
noncomputable def rademacherReal (n : ℕ) (t : ℝ) : ℝ :=
  if ⌊(2 : ℝ) ^ (n + 1) * t⌋ % 2 = 0 then 1 else -1
/-- Definitional unfolding of `rademacherReal`. -/
theorem rademacherReal_def (n : ℕ) (t : ℝ) :
    rademacherReal n t = if ⌊(2 : ℝ) ^ (n + 1) * t⌋ % 2 = 0 then 1 else -1 := by
  rw [rademacherReal]
/-- Every Rademacher function `rademacherReal n` is measurable. -/
@[fun_prop] theorem measurable_rademacherReal (n : ℕ) : Measurable (rademacherReal n) :=
  Measurable.ite (((Measurable.of_discrete (f := fun k : ℤ ↦ k % 2)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))) (measurableSet_singleton 0))
    measurable_const measurable_const
/-- Pointwise values of `rademacherReal` lie in `{1, -1}`. -/
theorem rademacherReal_eq_one_or_neg_one (n : ℕ) (t : ℝ) : rademacherReal n t = 1 ∨
    rademacherReal n t = -1 := by rw [rademacherReal_def]; split_ifs <;> simp
/-- Pointwise absolute value of `rademacherReal`. -/
@[simp] theorem abs_rademacherReal (n : ℕ) (t : ℝ) : |rademacherReal n t| = 1 := by
  rcases rademacherReal_eq_one_or_neg_one n t with h | h <;> simp [h]
/-- Pointwise norm of `rademacherReal`. -/
theorem norm_rademacherReal (n : ℕ) (t : ℝ) : ‖rademacherReal n t‖ = 1 :=
  abs_rademacherReal n t
/-- Pointwise square of `rademacherReal`. -/
@[simp] theorem rademacherReal_sq (n : ℕ) (t : ℝ) : rademacherReal n t ^ 2 = 1 := by
  rcases rademacherReal_eq_one_or_neg_one n t with h | h <;> simp [h]
/-- Each `rademacherReal n` belongs to `ℒ^p(unitIntervalVol)` for every `p : ℝ≥0∞`. -/
theorem memLp_rademacherReal (p : ℝ≥0∞) (n : ℕ) : MemLp (rademacherReal n) p unitIntervalVol :=
  MemLp.of_bound (measurable_rademacherReal n).aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ (norm_rademacherReal n t).le)
/-- For `p ≠ 0`, `eLpNorm (rademacherReal n) p unitIntervalVol = 1`. -/
theorem eLpNorm_rademacherReal {p : ℝ≥0∞} (hp : p ≠ 0) (n : ℕ) :
    eLpNorm (rademacherReal n) p unitIntervalVol = 1 := by
  have h1 : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) p unitIntervalVol = 1 := by
    rw [eLpNorm_const (1 : ℝ) hp (IsProbabilityMeasure.ne_zero unitIntervalVol),
      measure_univ, eNorm_one, one_mul, ENNReal.one_rpow]
  exact le_antisymm ((eLpNorm_mono_ae (measurable_rademacherReal n).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by simp)).trans_eq h1) (h1.symm.trans_le
    (eLpNorm_mono_ae aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)))
/-- The `n`-th Rademacher function viewed in `MeasureTheory.Lp ℝ p unitIntervalVol`. -/
noncomputable def rademacherLp (p : ℝ≥0∞) (n : ℕ) :
    MeasureTheory.Lp ℝ p unitIntervalVol := (memLp_rademacherReal p n).toLp (rademacherReal n)
/-- Definitional unfolding of `rademacherLp`. -/
theorem rademacherLp_def (p : ℝ≥0∞) (n : ℕ) :
    rademacherLp p n = (memLp_rademacherReal p n).toLp (rademacherReal n) := by rw [rademacherLp]
/-- Almost-everywhere equality between `rademacherLp p n` and `rademacherReal n`. -/
theorem rademacherLp_coeFn_ae (p : ℝ≥0∞) (n : ℕ) :
    (rademacherLp p n : ℝ → ℝ) =ᵐ[unitIntervalVol] rademacherReal n := by
  rw [rademacherLp_def]; exact MemLp.coeFn_toLp _
/-- Every `rademacherLp p n` has unit norm in `L_p`. -/
@[simp] theorem norm_rademacherLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : ‖rademacherLp p n‖ = 1 := by
  rw [rademacherLp_def, Lp.norm_toLp,
    eLpNorm_rademacherReal (zero_lt_one.trans_le Fact.out).ne' n, ENNReal.toReal_one]

/-! ### 2. Dyadic Integral Reduction and Orthonormality -/

private lemma sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide, Finset.sum_pair (by decide)]
private lemma rademacherReal_succ_sub (k : ℕ) (t b : ℝ) (hb : b = 0 ∨ b = 1) :
    rademacherReal (k + 1) t = rademacherReal k (2 * t - b) := by
  rcases hb with rfl | rfl
  · rw [sub_zero, rademacherReal_def, rademacherReal_def,
      show (2 : ℝ) ^ (k + 1 + 1) * t = (2 : ℝ) ^ (k + 1) * (2 * t) by rw [pow_succ]; ring]
  · have heven : (2 : ℤ) ^ (k + 1) % 2 = 0 := by rw [pow_succ']; exact Int.mul_emod_right 2 _
    rw [rademacherReal_def, rademacherReal_def, show (2 : ℝ) ^ (k + 1 + 1) * t = (2 : ℝ) ^
      (k + 1) * (2 * t - 1) + ((2 ^ (k + 1) : ℤ) : ℝ) by push_cast; rw [pow_succ]; ring,
      Int.floor_add_intCast, Int.add_emod, heven, add_zero, Int.emod_emod]
private lemma integrable_rademacherReal_comp_of_finite {N : ℕ} (g : (Fin N → ℝ) → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun t ↦ g (fun k ↦ rademacherReal k t)) μ := by
  let φ : ℝ → Fin N → Bool :=
    fun t k ↦ if rademacherReal k t ∈ ({1} : Set ℝ) then true else false
  let G : (Fin N → Bool) → ℝ := fun ε ↦ g (fun k ↦ if ε k then 1 else -1)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun k ↦ Measurable.ite
    (measurable_rademacherReal k (measurableSet_singleton 1)) measurable_const measurable_const
  rw [show (fun t ↦ g (fun k ↦ rademacherReal k t)) = G ∘ φ from funext fun t ↦ congrArg g <|
    funext fun k ↦ by rcases rademacherReal_eq_one_or_neg_one k t with h | h <;> simp [φ, h]]
  exact Integrable.of_bound ((Measurable.of_discrete (f := G)).comp hφ).aestronglyMeasurable
    (∑ ε : Fin N → Bool, ‖G ε‖) (ae_of_all _ fun t ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (φ t)))
/-- Any function of finitely many Rademacher variables is integrable on `unitIntervalVol`. -/
theorem integrable_rademacherReal_comp {N : ℕ} (g : (Fin N → ℝ) → ℝ) :
    Integrable (fun t ↦ g (fun k ↦ rademacherReal k t)) unitIntervalVol :=
  integrable_rademacherReal_comp_of_finite g
private lemma intervalIntegral_zero_one_eq_unitInterval (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitIntervalVol := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, unitIntervalVol_def]
private lemma integral_dyadic_half {N : ℕ} (g : (Fin (N + 1) → ℝ) → ℝ) (lo hi b s : ℝ)
    (hlo : lo ≤ hi) (hb : b = 0 ∨ b = 1) (h2lo : 2 * lo - b = 0) (h2hi : 2 * hi - b = 1)
    (h0 : ∀ t ∈ Set.Ioo lo hi, rademacherReal 0 t = s) :
    ∫ t in lo..hi, g (fun k ↦ rademacherReal k t) =
      (2 : ℝ)⁻¹ * ∫ u, g (Fin.cons s (fun k ↦ rademacherReal k u)) ∂unitIntervalVol := by
  rw [show ∫ t in lo..hi, g (fun k ↦ rademacherReal k t) =
      ∫ t in lo..hi, g (Fin.cons s (fun k ↦ rademacherReal k (2 * t - b))) by
    rw [intervalIntegral.integral_of_le hlo, intervalIntegral.integral_of_le hlo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ congrArg g <| funext fun k ↦
      Fin.cases (by simp [h0 t ht]) (fun j ↦ by simp [rademacherReal_succ_sub j t b hb]) k,
    intervalIntegral.integral_comp_mul_sub (fun u ↦ g (Fin.cons s (fun k ↦
      rademacherReal k u))) two_ne_zero b, smul_eq_mul, h2lo, h2hi,
    intervalIntegral_zero_one_eq_unitInterval]
/-- Dyadic expectation reduction on `[0, 1)`. -/
theorem integral_rademacherReal_comp (N : ℕ) (g : (Fin N → ℝ) → ℝ) :
    ∫ t, g (fun k ↦ rademacherReal k t) ∂unitIntervalVol =
      (2 : ℝ)⁻¹ ^ N * ∑ ε : Fin N → Bool, g (fun k ↦ if ε k then 1 else -1) := by
  induction N with
  | zero =>
    rw [show (fun t : ℝ ↦ g (fun k : Fin 0 ↦ rademacherReal k t)) = fun _ ↦ g Fin.elim0 by
      ext t; exact congrArg g (Subsingleton.elim _ _), integral_const]
    simp [Measure.real, measure_univ, Subsingleton.elim (fun k : Fin 0 ↦ _) Fin.elim0]
  | succ N ih =>
    have hI {a b : ℝ} (h : a ≤ b) : IntervalIntegrable
        (fun t ↦ g (fun k ↦ rademacherReal k t)) volume a b := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
        (integrable_rademacherReal_comp_of_finite g)
    have hleft := integral_dyadic_half g 0 (1 / 2) 0 1 (by norm_num) (Or.inl rfl)
      (by norm_num) (by norm_num) fun t ht ↦ by
        rw [rademacherReal_def, Int.floor_eq_zero_iff.mpr
          ⟨by have := ht.1; positivity, by norm_num; linarith [ht.2]⟩]; simp
    have hright := integral_dyadic_half g (1 / 2) 1 1 (-1) (by norm_num) (Or.inr rfl)
      (by norm_num) (by norm_num) fun t ht ↦ by
        rw [rademacherReal_def, show ⌊(2 : ℝ) ^ (0 + 1) * t⌋ = 1 by
          rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [ht.1, ht.2]]; norm_num
    rw [ih (fun v ↦ g (Fin.cons 1 v))] at hleft; rw [ih (fun v ↦ g (Fin.cons (-1) v))] at hright
    let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun ε ↦ (ε 0, fun k ↦ ε k.succ), fun _ ↦ by ext <;> simp,
        fun _ ↦ by ext k; exact Fin.cases rfl (fun _ ↦ rfl) k⟩
    have hsum : ∑ ε : Fin (N + 1) → Bool, g (fun k ↦ if ε k then 1 else -1) =
        (∑ ε : Fin N → Bool, g (Fin.cons 1 (fun k ↦ if ε k then 1 else -1))) +
          ∑ ε : Fin N → Bool, g (Fin.cons (-1) (fun k ↦ if ε k then 1 else -1)) := by
      rw [← e.sum_comp, Fintype.sum_prod_type, sum_bool]
      congr 1 <;> refine Finset.sum_congr rfl fun ε _ ↦ congrArg g <| funext fun k ↦
        Fin.cases (by simp [e]) (fun _ ↦ by simp [e]) k
    rw [← intervalIntegral_zero_one_eq_unitInterval,
      ← intervalIntegral.integral_add_adjacent_intervals (hI (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (hI (by norm_num : (1 / 2 : ℝ) ≤ 1)), hleft, hright, hsum, pow_succ']; ring
/-- Set-integral form of `integral_rademacherReal_comp` over `Set.Ico 0 1`. -/
theorem integral_rademacherReal_comp_Ico (N : ℕ) (g : (Fin N → ℝ) → ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, g (fun k ↦ rademacherReal k t) =
      (2 : ℝ)⁻¹ ^ N * ∑ ε : Fin N → Bool, g (fun k ↦ if ε k then 1 else -1) :=
  integral_rademacherReal_comp N g
/-- Orthogonality of Rademacher functions on `[0, 1)`. -/
theorem integral_rademacherReal_mul (m n : ℕ) :
    ∫ t, rademacherReal m t * rademacherReal n t ∂unitIntervalVol = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; simp_rw [← sq, rademacherReal_sq, integral_const]; simp [Measure.real, measure_univ]
  · let N := max m n + 1; let i : Fin N := ⟨m, by omega⟩; let j : Fin N := ⟨n, by omega⟩
    let F : Fin N → ℝ → ℝ := fun k x ↦ if k = i ∨ k = j then x else 1
    have hprod : ∀ v : Fin N → ℝ, v i * v j = ∏ k : Fin N, F k (v k) := fun v ↦ by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k = i ∨ k = j),
        show Finset.univ.filter (fun k : Fin N ↦ k = i ∨ k = j) = {i, j} by ext k; simp,
        Finset.prod_pair (fun h' ↦ h (congrArg Fin.val h')), Finset.prod_eq_one fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [F, hk], mul_one]
      simp [F]
    rw [integral_congr_ae (ae_of_all _ fun t ↦ hprod (fun k ↦ rademacherReal k t)),
      integral_rademacherReal_comp N (fun v ↦ ∏ k : Fin N, F k (v k)),
      ← Fintype.prod_sum (fun k (b : Bool) ↦ F k (if b then 1 else -1)),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F]), mul_zero]
/-- The family `{rademacherLp 2 n | n : ℕ}` is orthonormal in `Lp ℝ 2 unitIntervalVol`. -/
theorem rademacherLp_two_orthonormal : Orthonormal ℝ (rademacherLp 2) := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def, integral_congr_ae (by
    filter_upwards [rademacherLp_coeFn_ae 2 m, rademacherLp_coeFn_ae 2 n] with t hm hn
    rw [RCLike.inner_apply, conj_trivial, hm, hn, mul_comm]), integral_rademacherReal_mul]
/-- Exact `L_2` norm of finite Rademacher combinations. -/
theorem norm_sum_rademacherLp_two (N : ℕ) (c : Fin N → ℝ) :
    ‖∑ k : Fin N, c k • rademacherLp 2 k‖ = Real.sqrt (∑ k : Fin N, c k ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  change Real.sqrt ⟪∑ k : Fin N, c k • (rademacherLp 2 ∘ Fin.val) k,
    ∑ k : Fin N, c k • (rademacherLp 2 ∘ Fin.val) k⟫_ℝ = _
  rw [(rademacherLp_two_orthonormal.comp Fin.val Fin.val_injective).inner_sum c c Finset.univ]
  simp [sq]
/-- Distance between distinct Rademacher functions in `L_p[0, 1]` for `1 ≤ p < ∞`. -/
theorem norm_rademacherLp_sub_ne {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {m n : ℕ} (hmn : m ≠ n) :
    ‖rademacherLp p m - rademacherLp p n‖ = (2 : ℝ) ^ (1 - 1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hae : (⇑(rademacherLp p m - rademacherLp p n)) =ᵐ[unitIntervalVol]
      fun t ↦ rademacherReal m t - rademacherReal n t := by
    filter_upwards [Lp.coeFn_sub (rademacherLp p m) (rademacherLp p n), rademacherLp_coeFn_ae p m,
      rademacherLp_coeFn_ae p n] with t h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  have hpw (t : ℝ) : ‖rademacherReal m t - rademacherReal n t‖ ^ p.toReal =
      (2 : ℝ) ^ (p.toReal - 1) * (1 - rademacherReal m t * rademacherReal n t) := by
    rcases rademacherReal_eq_one_or_neg_one m t with hm | hm <;>
      rcases rademacherReal_eq_one_or_neg_one n t with hn | hn <;> rw [hm, hn] <;>
        norm_num [hpr.ne'] <;> rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  have hint_eq : ∫ t, ‖rademacherReal m t - rademacherReal n t‖ ^ p.toReal ∂unitIntervalVol =
      (2 : ℝ) ^ (p.toReal - 1) := by
    simp_rw [hpw, integral_const_mul]
    rw [integral_sub (integrable_const 1) (integrable_rademacherReal_comp (N := max m n + 1)
      (fun v ↦ v ⟨m, by omega⟩ * v ⟨n, by omega⟩)), integral_const, integral_rademacherReal_mul,
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hmn h')]; simp [Measure.real, measure_univ]
  have hmeas : AEStronglyMeasurable (fun t ↦ rademacherReal m t - rademacherReal n t)
      unitIntervalVol :=
    ((measurable_rademacherReal m).sub (measurable_rademacherReal n)).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas,
    lintegral_congr fun t ↦ by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      hpr.le], ← ofReal_integral_eq_lintegral_ofReal (integrable_rademacherReal_comp
      (N := max m n + 1) (fun v ↦ ‖v ⟨m, by omega⟩ - v ⟨n, by omega⟩‖ ^ p.toReal))
      (ae_of_all _ fun _ ↦ by positivity), hint_eq, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg zero_le_two _) (by positivity), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_mul zero_le_two]; congr 1; field_simp [hpr.ne']

/-! ### 3. Khintchine Inequalities for `1 ≤ p < ∞` and Isomorphism with `ℓ₂` -/

/-- Exact exponential moment formula for finite Rademacher sums. -/
theorem integral_exp_rademacherReal_sum (N : ℕ) (c : Fin N → ℝ) (t₀ : ℝ) :
    ∫ t, Real.exp (t₀ * ∑ k : Fin N, c k * rademacherReal k t) ∂unitIntervalVol =
      ∏ k : Fin N, Real.cosh (t₀ * c k) := by
  rw [integral_rademacherReal_comp N (fun v ↦ Real.exp (t₀ * ∑ k, c k * v k))]
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun k (b : Bool) ↦ Real.exp (t₀ * (c k * if b then 1 else -1))),
    show (2 : ℝ)⁻¹ ^ N = ∏ _ : Fin N, (2 : ℝ)⁻¹ by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [sum_bool, Real.cosh_eq]; simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]; ring
/-- Sub-Gaussian exponential moment bound for finite Rademacher sums. -/
theorem integral_exp_rademacherReal_sum_le (N : ℕ) (c : Fin N → ℝ) (t₀ : ℝ) :
    ∫ t, Real.exp (t₀ * ∑ k : Fin N, c k * rademacherReal k t) ∂unitIntervalVol ≤
      Real.exp (t₀ ^ 2 / 2 * ∑ k : Fin N, c k ^ 2) := by
  rw [integral_exp_rademacherReal_sum]
  refine (by gcongr; exact Real.cosh_le_exp_half_sq _ :
    ∏ k : Fin N, Real.cosh (t₀ * c k) ≤ ∏ k : Fin N, Real.exp ((t₀ * c k) ^ 2 / 2)).trans_eq ?_
  rw [← Real.exp_sum, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Even-moment Khintchine upper bound for finite Rademacher sums. -/
theorem integral_rademacherReal_sum_pow_two_mul (N : ℕ) (c : Fin N → ℝ) (m : ℕ) :
    ∫ t, (∑ k : Fin N, c k * rademacherReal k t) ^ (2 * m) ∂unitIntervalVol ≤
      ((2 * m).factorial : ℝ) * Real.exp (1 / 2) * (∑ k : Fin N, c k ^ 2) ^ m := by
  let v := ∑ k : Fin N, c k ^ 2
  by_cases hv : v = 0
  · have hc : ∀ k, c k = 0 := fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg (c j)).mp hv k (Finset.mem_univ k))
    simp only [hc, zero_mul, Finset.sum_const_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Measure.real, measure_univ]
    · rw [zero_pow (by omega : 2 * m ≠ 0), integral_zero]; positivity
  · have hvpos : 0 < v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
    let t₀ := (Real.sqrt v)⁻¹
    have ht₀ : t₀ ^ 2 * v = 1 := by
      dsimp [t₀]; rw [inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
    have hint (a : ℝ) : Integrable
        (fun t ↦ Real.exp (a * ∑ k : Fin N, c k * rademacherReal k t)) unitIntervalVol :=
      integrable_rademacherReal_comp (fun w ↦ Real.exp (a * ∑ k, c k * w k))
    have hbnd (a : ℝ) (ha : a ^ 2 * v = 1) := (integral_exp_rademacherReal_sum_le N c a).trans_eq
      (by rw [div_mul_eq_mul_div, show a ^ 2 * ∑ k, c k ^ 2 = 1 from ha])
    have hdiv : (∫ t, (t₀ * ∑ k : Fin N, c k * rademacherReal k t) ^ (2 * m) ∂unitIntervalVol) /
        ((2 * m).factorial : ℝ) ≤ Real.exp (1 / 2) := by
      rw [← integral_div ((2 * m).factorial : ℝ)]
      refine (integral_mono (integrable_rademacherReal_comp (fun w : Fin N → ℝ ↦
          (t₀ * ∑ k, c k * w k) ^ (2 * m) / ((2 * m).factorial : ℝ)))
        (integrable_rademacherReal_comp (fun w : Fin N → ℝ ↦ Real.cosh (t₀ * ∑ k, c k * w k)))
        fun t ↦ le_hasSum (Real.hasSum_cosh _) m fun j _ ↦ div_nonneg
          (by rw [mul_comm 2 j, pow_mul]; exact sq_nonneg _) (Nat.cast_nonneg _)).trans ?_
      simp_rw [Real.cosh_eq, ← neg_mul, integral_div]; rw [integral_add (hint t₀) (hint (-t₀))]
      linarith [hbnd t₀ ht₀, hbnd (-t₀) (by simpa using ht₀)]
    simp_rw [mul_pow, integral_const_mul] at hdiv
    have hmul := mul_le_mul_of_nonneg_left (((div_le_iff₀ (Nat.cast_pos.mpr
      (Nat.factorial_pos _))).mp hdiv).trans_eq (mul_comm _ _))
      (pow_nonneg (Real.sqrt_nonneg v) (2 * m))
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Real.sqrt_pos.mpr hvpos).ne', one_pow, one_mul,
      show Real.sqrt v ^ (2 * m) = v ^ m by rw [pow_mul, Real.sq_sqrt hvpos.le]] at hmul
    exact hmul.trans_eq (by ring)
private lemma coeFn_sum_rademacherLp (p : ℝ≥0∞) (N : ℕ) (c : Fin N → ℝ) :
    (⇑(∑ k : Fin N, c k • rademacherLp p k)) =ᵐ[unitIntervalVol]
      fun t ↦ ∑ k : Fin N, c k * rademacherReal k t := by
  have h2 : ∀ k : Fin N, (⇑(c k • rademacherLp p k)) =ᵐ[unitIntervalVol]
      fun t ↦ c k * rademacherReal k t := fun k ↦ (Lp.coeFn_smul (c k) (rademacherLp p k)).trans
    ((rademacherLp_coeFn_ae p k).mono fun t ht ↦ by simp [ht])
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin N ↦ c k • rademacherLp p k),
    ae_all_iff.mpr h2] with t ht1 ht2; rw [ht1]; exact Finset.sum_congr rfl fun k _ ↦ ht2 k
private lemma norm_sum_rademacherLp_le_even (p : ℝ≥0∞) {m : ℕ}
    (hpq : p ≤ ((2 * m : ℕ) : ℝ≥0∞)) (hm : 1 ≤ m) (N : ℕ) (c : Fin N → ℝ) :
    ‖∑ k : Fin N, c k • rademacherLp p k‖ ≤
      (((2 * m).factorial : ℝ) * Real.exp (1 / 2)) ^ (1 / (2 * m : ℝ)) *
        Real.sqrt (∑ k : Fin N, c k ^ 2) := by
  let S : ℝ → ℝ := fun t ↦ ∑ k : Fin N, c k * rademacherReal k t
  have hS_nn (t : ℝ) : 0 ≤ S t ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
  have heLp_q : eLpNorm S ((2 * m : ℕ) : ℝ≥0∞) unitIntervalVol =
      ENNReal.ofReal ((∫ t, S t ^ (2 * m) ∂unitIntervalVol) ^ (1 / (2 * m : ℝ))) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top _) (integrable_rademacherReal_comp
        (fun v ↦ ∑ k, c k * v k)).aestronglyMeasurable,
      show (((2 * m : ℕ) : ℝ≥0∞)).toReal = (2 * m : ℝ) by simp,
      lintegral_congr fun t ↦ by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by positivity), ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast, Real.norm_eq_abs,
        pow_mul, sq_abs, ← pow_mul],
      ← ofReal_integral_eq_lintegral_ofReal (integrable_rademacherReal_comp
        (fun v : Fin N → ℝ ↦ (∑ k, c k * v k) ^ (2 * m))) (ae_of_all _ hS_nn),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hS_nn) (by positivity)]
  have hnorm_le : ‖∑ k : Fin N, c k • rademacherLp p k‖ ≤
      (∫ t, S t ^ (2 * m) ∂unitIntervalVol) ^ (1 / (2 * m : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_sum_rademacherLp p N c)]
    have h1 := ENNReal.toReal_mono (by rw [heLp_q]; exact ENNReal.ofReal_ne_top)
      (eLpNorm_le_eLpNorm_of_exponent_le hpq)
    rwa [heLp_q, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg hS_nn) _)] at h1
  refine hnorm_le.trans ((Real.rpow_le_rpow (integral_nonneg hS_nn)
    (integral_rademacherReal_sum_pow_two_mul N c m) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]; congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_eq_rpow]; congr 1; field_simp
/-- Khintchine upper inequality on `[0, 1]` for all `p < ∞`. -/
theorem khintchine_upper (p : ℝ≥0∞) (hp : p ≠ ∞) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (c : Fin N → ℝ),
      ‖∑ k : Fin N, c k • rademacherLp p k‖ ≤ B * Real.sqrt (∑ k : Fin N, c k ^ 2) := by
  let m : ℕ := max 1 ⌈p.toReal⌉₊
  have hpm : p ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal
      ((Nat.le_ceil p.toReal).trans (by exact_mod_cast (by omega : ⌈p.toReal⌉₊ ≤ 2 * m)))
  exact ⟨(((2 * m).factorial : ℝ) * Real.exp (1 / 2)) ^ (1 / (2 * m : ℝ)),
    Real.rpow_pos_of_pos (by positivity) _, norm_sum_rademacherLp_le_even p hpm (le_max_left 1 _)⟩
/-- Khintchine lower bound on `[0, 1]` for `p ≥ 2` (with optimal constant `1`). -/
theorem khintchine_lower_two_le (p : ℝ≥0∞) (hp2 : 2 ≤ p) (N : ℕ) (c : Fin N → ℝ) :
    Real.sqrt (∑ k : Fin N, c k ^ 2) ≤ ‖∑ k : Fin N, c k • rademacherLp p k‖ := by
  rw [← norm_sum_rademacherLp_two N c, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_sum_rademacherLp 2 N c),
    eLpNorm_congr_ae (coeFn_sum_rademacherLp p N c)]
  exact ENNReal.toReal_mono (by
    rw [← eLpNorm_congr_ae (coeFn_sum_rademacherLp p N c)]; exact Lp.eLpNorm_ne_top _)
    (eLpNorm_le_eLpNorm_of_exponent_le hp2)
private lemma littlewood_eLpNorm_two_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 4 μ) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm f 1 μ).toReal ^ (1 / 3 : ℝ) *
      (eLpNorm f 4 μ).toReal ^ (2 / 3 : ℝ) := by
  have hm := hf.aestronglyMeasurable
  have hholder := (lintegral_congr fun a ↦ show ‖f a‖ₑ ^ (2 : ℝ) =
      ‖f a‖ₑ ^ (2 / 3 : ℝ) * (‖f a‖ₑ ^ (4 : ℝ)) ^ (1 / 3 : ℝ) by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num).trans_le <| ENNReal.lintegral_mul_norm_pow_le hm.eNorm (hm.eNorm.pow_const 4)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hle : eLpNorm f 2 μ ≤ eLpNorm f 1 μ ^ (1 / 3 : ℝ) * eLpNorm f 4 μ ^ (2 / 3 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      eLpNorm_one_eq_lintegral_eNorm hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm]
    simp only [ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow hholder (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]; norm_num
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top)) hle).trans_eq
    (by rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow])
/-- Khintchine lower inequality on `[0, 1]` for all `1 ≤ p < ∞`. -/
theorem khintchine_lower (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (c : Fin N → ℝ),
      A * Real.sqrt (∑ k : Fin N, c k ^ 2) ≤ ‖∑ k : Fin N, c k • rademacherLp p k‖ := by
  obtain ⟨B4, hB4_pos, hB4⟩ := khintchine_upper 4 (by norm_num)
  refine ⟨B4⁻¹ ^ 2, by positivity, fun N c ↦ ?_⟩
  let S : ℝ → ℝ := fun t ↦ ∑ k : Fin N, c k * rademacherReal k t
  let v2 : ℝ := Real.sqrt (∑ k : Fin N, c k ^ 2)
  by_cases hv : v2 = 0
  · dsimp [v2] at hv; rw [hv]; simp
  · have hv_pos : 0 < v2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    have h2 : (eLpNorm S 2 unitIntervalVol).toReal = v2 := by
      rw [← eLpNorm_congr_ae (coeFn_sum_rademacherLp 2 N c), ← Lp.norm_def,
        norm_sum_rademacherLp_two]
    have h4 : (eLpNorm S 4 unitIntervalVol).toReal ≤ B4 * v2 := by
      rw [← eLpNorm_congr_ae (coeFn_sum_rademacherLp 4 N c), ← Lp.norm_def]; exact hB4 N c
    have h1_le_p : (eLpNorm S 1 unitIntervalVol).toReal ≤
        ‖∑ k : Fin N, c k • rademacherLp p k‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_sum_rademacherLp p N c)]
      exact ENNReal.toReal_mono (by
        rw [← eLpNorm_congr_ae (coeFn_sum_rademacherLp p N c)]; exact Lp.eLpNorm_ne_top _)
        (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)
    have hlit := (littlewood_eLpNorm_two_le unitIntervalVol ((Lp.memLp (∑ k : Fin N, c k •
      rademacherLp 4 k)).ae_eq (coeFn_sum_rademacherLp 4 N c))).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg h4 (by norm_num)) (by positivity))
    have hcub := Real.rpow_le_rpow hv_pos.le (h2 ▸ hlit) (by norm_num : (0 : ℝ) ≤ 3)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg,
      ← Real.rpow_mul (by positivity)] at hcub; norm_num at hcub
    have hsq : v2 ≤ B4 ^ 2 * (eLpNorm S 1 unitIntervalVol).toReal := le_of_mul_le_mul_right
      ((by ring : v2 * v2 ^ 2 = v2 ^ 3).symm ▸ hcub.trans_eq (by ring)) (pow_pos hv_pos 2)
    exact ((inv_pow B4 2).symm ▸ (inv_mul_le_iff₀ (pow_pos hB4_pos 2)).mpr hsq).trans h1_le_p
/-- Full two-sided Khintchine inequality on `[0, 1]` for all `1 ≤ p < ∞`. -/
theorem khintchine_inequality (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (N : ℕ) (c : Fin N → ℝ),
      A * Real.sqrt (∑ k : Fin N, c k ^ 2) ≤ ‖∑ k : Fin N, c k • rademacherLp p k‖ ∧
        ‖∑ k : Fin N, c k • rademacherLp p k‖ ≤ B * Real.sqrt (∑ k : Fin N, c k ^ 2) := by
  obtain ⟨A, hA, hlo⟩ := khintchine_lower p; obtain ⟨B, hB, hhi⟩ := khintchine_upper p hp
  exact ⟨A, B, hA, hB, fun N c ↦ ⟨hlo N c, hhi N c⟩⟩
private lemma khintchine_finset_bounds (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      A * Real.sqrt (∑ n ∈ s, c n ^ 2) ≤ ‖∑ n ∈ s, c n • rademacherLp p n‖ ∧
        ‖∑ n ∈ s, c n • rademacherLp p n‖ ≤ B * Real.sqrt (∑ n ∈ s, c n ^ 2) := by
  classical
  obtain ⟨A, B, hA, hB, h⟩ := khintchine_inequality p hp; refine ⟨A, B, hA, hB, fun s c ↦ ?_⟩
  let c' : Fin (s.sup id + 1) → ℝ := fun k ↦ if (k : ℕ) ∈ s then c k else 0
  have hs {M : Type} [AddCommMonoid M] (f : ℕ → M) :
      ∑ n ∈ s, f n = ∑ k : Fin (s.sup id + 1), if (k : ℕ) ∈ s then f k else 0 := by
    rw [← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun k _ ↦ (k : ℕ)) (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id)
        hn)⟩, by simp [hn], rfl⟩) (fun _ _ ↦ rfl)
  have h1 : ∑ n ∈ s, c n • rademacherLp p n = ∑ k, c' k • rademacherLp p k :=
    (hs _).trans <| Finset.sum_congr rfl fun k _ ↦ by dsimp [c']; split_ifs <;> simp
  have h2 : ∑ n ∈ s, c n ^ 2 = ∑ k, c' k ^ 2 :=
    (hs _).trans <| Finset.sum_congr rfl fun k _ ↦ by dsimp [c']; split_ifs <;> simp
  rw [h1, h2]; exact h _ c'
/-- Closed linear span of the Rademacher functions in `L_p[0, 1]`. -/
noncomputable def rademacherSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (MeasureTheory.Lp ℝ p unitIntervalVol) :=
  (Submodule.span ℝ (Set.range (rademacherLp p))).topologicalClosure
/-- Definitional unfolding of `rademacherSubspace`. -/
theorem rademacherSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : rademacherSubspace p =
    (Submodule.span ℝ (Set.range (rademacherLp p))).topologicalClosure := by
  rw [rademacherSubspace]
/-- Every Rademacher function `rademacherLp p n` belongs to `rademacherSubspace p`. -/
theorem rademacherLp_mem_rademacherSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    rademacherLp p n ∈ rademacherSubspace p :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
/-- Unconditional convergence of `ℓ₂`-weighted Rademacher series in `L_p[0, 1]`. -/
theorem summable_smul_rademacherLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : lp (fun _ : ℕ ↦ ℝ) 2) : Summable (fun n ↦ a n • rademacherLp p n) := by
  obtain ⟨_, B, _, hB, hk⟩ := khintchine_finset_bounds p hp
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (by
    simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp a).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) : Summable (fun n ↦ a n ^ 2))
    ((ε / (2 * B)) ^ 2) (by positivity)
  refine ⟨s, fun t hts ↦ ((hk t a).2.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt ((le_abs_self _).trans_lt (hs t hts)).le).trans_eq
      (Real.sqrt_sq (by positivity))) hB.le)).trans_lt ?_⟩
  rw [show B * (ε / (2 * B)) = ε / 2 by field_simp]; exact half_lt_self hε
private lemma tsum_smul_rademacherLp_bounds (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a : lp (fun _ : ℕ ↦ ℝ) 2,
      A * ‖a‖ ≤ ‖∑' n, a n • rademacherLp p n‖ ∧ ‖∑' n, a n • rademacherLp p n‖ ≤ B * ‖a‖ := by
  obtain ⟨A, B, hA, hB, h⟩ := khintchine_finset_bounds p hp; refine ⟨A, B, hA, hB, fun a ↦ ?_⟩
  have hsq : HasSum (fun n ↦ a n ^ 2) (‖a‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  exact ⟨le_of_tendsto_of_tendsto (by simpa [Real.sqrt_sq (norm_nonneg a)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).const_mul A)
    (summable_smul_rademacherLp p hp a).hasSum.norm (Eventually.of_forall fun s ↦ (h s a).1),
    le_of_tendsto (summable_smul_rademacherLp p hp a).hasSum.norm (Eventually.of_forall fun s ↦
      (h s a).2.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (sum_le_hasSum s
        (fun _ _ ↦ sq_nonneg _) hsq)).trans_eq (Real.sqrt_sq (norm_nonneg a))) hB.le))⟩
private noncomputable def rademacherSynthesis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] MeasureTheory.Lp ℝ p unitIntervalVol :=
  LinearMap.mkContinuous
    { toFun a := ∑' n, a n • rademacherLp p n
      map_add' a b := by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_smul_rademacherLp p hp a).tsum_add (summable_smul_rademacherLp p hp b)
      map_smul' c a := by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (summable_smul_rademacherLp p hp a).tsum_const_smul c }
    (tsum_smul_rademacherLp_bounds p hp).choose_spec.choose
    (fun a ↦ ((tsum_smul_rademacherLp_bounds p hp).choose_spec.choose_spec.2.2 a).2)
private lemma rademacherSynthesis_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : lp (fun _ : ℕ ↦ ℝ) 2) : rademacherSynthesis p hp a ∈ rademacherSubspace p :=
  mem_closure_of_tendsto (summable_smul_rademacherLp p hp a).hasSum (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
private lemma rademacherSynthesis_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (n : ℕ) (c : ℝ) : rademacherSynthesis p hp (lp.single 2 n c) = c • rademacherLp p n := by
  change ∑' k : ℕ, ((lp.single 2 n c : lp (fun _ : ℕ ↦ ℝ) 2) k) • rademacherLp p k =
    c • rademacherLp p n
  rw [tsum_eq_single n (fun k hk ↦ by simp [lp.single_apply, hk])]; simp [lp.single_apply]
/-- Linear topological isomorphism `ℓ₂ ≃L[ℝ] rademacherSubspace p` for all `1 ≤ p < ∞`. -/
noncomputable def rademacherEquivL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] rademacherSubspace p :=
  let toCLM := (rademacherSynthesis p hp).codRestrict (rademacherSubspace p)
    (rademacherSynthesis_mem p hp)
  let A := (tsum_smul_rademacherLp_bounds p hp).choose
  have hA : 0 < A := (tsum_smul_rademacherLp_bounds p hp).choose_spec.choose_spec.1
  have hbd (a : lp (fun _ : ℕ ↦ ℝ) 2) : A * ‖a‖ ≤ ‖(toCLM a : rademacherSubspace p)‖ :=
    ((tsum_smul_rademacherLp_bounds p hp).choose_spec.choose_spec.2.2 a).1
  have hinj : Function.Injective toCLM := (injective_iff_map_eq_zero _).mpr fun a ha ↦
    norm_eq_zero.mp <| le_antisymm (le_of_mul_le_mul_left (by simpa [ha] using hbd a) hA)
      (norm_nonneg a)
  have hsurj : Function.Surjective toCLM := fun x ↦ by
    obtain ⟨u, hu, hlim_u⟩ := mem_closure_iff_seq_limit.mp
      (x.2 : x.1 ∈ closure (Submodule.span ℝ (Set.range (rademacherLp p)) : Set _))
    have hex (k : ℕ) : ∃ a : lp (fun _ : ℕ ↦ ℝ) 2,
        toCLM a = ⟨u k, Submodule.le_topologicalClosure _ (hu k)⟩ := by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hu k)
      refine ⟨∑ n ∈ c.support, lp.single 2 n (c n), Subtype.ext ?_⟩
      change rademacherSynthesis p hp _ = _; rw [map_sum]; simp_rw [rademacherSynthesis_single]
      exact hc
    choose a ha using hex
    have hcauchy_a : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hlim_u.cauchySeq (A * ε) (mul_pos hA hε)
      refine ⟨K, fun m hm n hn ↦ lt_of_mul_lt_mul_left (lt_of_le_of_lt (by
        rw [dist_eq_norm, dist_eq_norm]; have h' := hbd (a m - a n)
        change A * ‖a m - a n‖ ≤ ‖toCLM (a m - a n)‖ at h'; rwa [map_sub, ha m, ha n] at h')
        (hK m hm n hn)) hA.le⟩
    obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy_a
    have hlim_to : Tendsto (fun k ↦ (toCLM (a k)).1) atTop (𝓝 (toCLM a₀).1) :=
      (continuous_subtype_val.comp toCLM.continuous).tendsto a₀ |>.comp ha₀
    exact ⟨a₀, Subtype.ext (tendsto_nhds_unique hlim_to (by simpa [ha] using hlim_u))⟩
  let e := LinearEquiv.ofBijective toCLM.toLinearMap ⟨hinj, hsurj⟩
  { toLinearEquiv := e, continuous_toFun := toCLM.continuous, continuous_invFun :=
      AddMonoidHomClass.continuous_of_bound e.symm.toLinearMap A⁻¹ fun y ↦ by
        have h1 : A * ‖e.symm y‖ ≤ ‖(toCLM (e.symm y)).1‖ := hbd (e.symm y)
        rw [show toCLM (e.symm y) = y from e.apply_symm_apply y] at h1
        exact (le_inv_mul_iff₀ hA).mpr (mul_comm A _ ▸ h1) }
/-- Action of `rademacherEquivL2` on elements of `ℓ₂`. -/
theorem rademacherEquivL2_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    ((rademacherEquivL2 p hp a : rademacherSubspace p) : MeasureTheory.Lp ℝ p unitIntervalVol) =
      ∑' n, a n • rademacherLp p n := by rw [rademacherEquivL2]; rfl
/-- Action of `rademacherEquivL2` on standard basis vectors `lp.single 2 n 1`. -/
@[simp] theorem rademacherEquivL2_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    ((rademacherEquivL2 p hp (lp.single 2 n 1) : rademacherSubspace p) :
        MeasureTheory.Lp ℝ p unitIntervalVol) = rademacherLp p n := by
  change rademacherSynthesis p hp (lp.single 2 n 1) = _; rw [rademacherSynthesis_single, one_smul]

/-! ### 4. The `L_{p + 1/n}` Scheme and Non-Compact `Q`-Compact Projection -/

/-- The submodule of `L_p[0, 1]` consisting of functions belonging to `L_q[0, 1]`. -/
noncomputable def lpTailSubmodule (p : ℝ≥0∞) (q : ℝ≥0∞) :
    Submodule ℝ (MeasureTheory.Lp ℝ p unitIntervalVol) where
  carrier := {f : MeasureTheory.Lp ℝ p unitIntervalVol | MemLp (f : ℝ → ℝ) q unitIntervalVol}
  zero_mem' := (MemLp.zero : MemLp _ q _).ae_eq (Lp.coeFn_zero ℝ p unitIntervalVol).symm
  add_mem' hf hg := (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' c _ hf := (hf.const_smul c).ae_eq (Lp.coeFn_smul c _).symm
/-- Membership characterization for `lpTailSubmodule`. -/
@[simp] theorem mem_lpTailSubmodule_iff {p : ℝ≥0∞} (q : ℝ≥0∞)
    (f : MeasureTheory.Lp ℝ p unitIntervalVol) :
    f ∈ lpTailSubmodule p q ↔ MemLp (f : ℝ → ℝ) q unitIntervalVol := Iff.rfl
/-- Antitonicity of `lpTailSubmodule p q` in the exponent `q` on `[0, 1)`. -/
theorem lpTailSubmodule_antitone (p : ℝ≥0∞) :
    Antitone (lpTailSubmodule p) := fun _ _ h _ hf ↦ hf.mono_exponent h
/-- The generalized approximation scheme `Aₙ = L_{p + 1/n}[0, 1]` on `L_p[0, 1]` (`A₀ = {0}`). -/
noncomputable def lpExponentScheme (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hp : p ≠ ∞) :
    GeneralizedApproximationScheme ℝ (MeasureTheory.Lp ℝ p unitIntervalVol) :=
  let S : ℕ → Submodule ℝ (MeasureTheory.Lp ℝ p unitIntervalVol) := fun
    | 0 => ⊥ | k + 1 => lpTailSubmodule p (p + ENNReal.ofReal (1 / ((k : ℝ) + 1)))
  GeneralizedApproximationScheme.ofSubmoduleSeq S rfl <| monotone_nat_of_le_succ fun
    | 0 => bot_le | k + 1 => lpTailSubmodule_antitone p (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
        (by push_cast; linarith))))
/-- Membership characterization for positive levels of `lpExponentScheme`. -/
@[simp] theorem mem_lpExponentScheme_succ_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (A : Set (MeasureTheory.Lp ℝ p unitIntervalVol)) :
    A ∈ (lpExponentScheme p hp).families (n + 1) ↔
      ∃ V : Submodule ℝ (MeasureTheory.Lp ℝ p unitIntervalVol),
        V ≤ lpTailSubmodule p (p + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧ A = (V : Set _) := by
  rw [lpExponentScheme, GeneralizedApproximationScheme.mem_ofSubmoduleSeq_iff]
/-- Canonical continuous inclusion `L_q[0, 1] →L[ℝ] L_p[0, 1]` for `p ≤ q`. -/
noncomputable def lpInclusion {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    MeasureTheory.Lp ℝ q unitIntervalVol →L[ℝ] MeasureTheory.Lp ℝ p unitIntervalVol :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).mono_exponent hpq).toLp (f : ℝ → ℝ)
      map_add' f g := by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    1 fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent hpq).toLp (f : ℝ → ℝ)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hpq)
/-- Almost-everywhere equality for `lpInclusion`. -/
theorem lpInclusion_coeFn_ae {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : MeasureTheory.Lp ℝ q unitIntervalVol) :
    ((lpInclusion hpq f : MeasureTheory.Lp ℝ p unitIntervalVol) : ℝ → ℝ) =ᵐ[unitIntervalVol]
      (f : ℝ → ℝ) := MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)
/-- Compatibility of `lpInclusion` with Rademacher functions. -/
@[simp] theorem lpInclusion_rademacherLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (n : ℕ) : lpInclusion hpq (rademacherLp q n) = rademacherLp p n :=
  MemLp.toLp_congr ((Lp.memLp (rademacherLp q n)).mono_exponent hpq)
    (memLp_rademacherReal p n) (rademacherLp_coeFn_ae q n)
private noncomputable def rademacherCoeffL :
    MeasureTheory.Lp ℝ 2 unitIntervalVol →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun n ↦ ⟪rademacherLp 2 n, f⟫_ℝ, memℓp_gen (by
        simpa [Real.norm_eq_abs, sq_abs] using
          rademacherLp_two_orthonormal.inner_products_summable f)⟩
      map_add' _ _ := lp.ext <| by rw [lp.coeFn_add]; ext n; exact inner_add_right _ _ _
      map_smul' _ _ := lp.ext <| by rw [lp.coeFn_smul]; ext n; exact inner_smul_right _ _ _ }
    1 fun f ↦ by
      rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg f) ?_
      simpa [Real.norm_eq_abs, sq_abs] using rademacherLp_two_orthonormal.tsum_inner_products_le f
/-- Orthogonal projection `P : L_p[0, 1] → R_p` for `2 ≤ p < ∞`, given by
`P(f) = ∑' n, (∫₀¹ f rₙ) • rₙ`. -/
noncomputable def rademacherProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    MeasureTheory.Lp ℝ p unitIntervalVol →L[ℝ] MeasureTheory.Lp ℝ p unitIntervalVol :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  (rademacherSynthesis p hp).comp (rademacherCoeffL.comp (lpInclusion hp2))
/-- Series formula for `rademacherProjection`: `P(f) = ∑' n, (∫ f rₙ) • rₙ`. -/
theorem rademacherProjection_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    (f : MeasureTheory.Lp ℝ p unitIntervalVol) : rademacherProjection p hp2 hp f =
      ∑' n : ℕ, (∫ t, f t * rademacherReal n t ∂unitIntervalVol) • rademacherLp p n := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  refine tsum_congr fun n ↦ congrArg (· • rademacherLp p n) (by
    change ⟪rademacherLp 2 n, lpInclusion hp2 f⟫_ℝ = _; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rademacherLp_coeFn_ae 2 n, lpInclusion_coeFn_ae hp2 f] with t ht1 ht2
    rw [RCLike.inner_apply, conj_trivial, ht1, ht2, mul_comm])
/-- `rademacherProjection` fixes every Rademacher function `rademacherLp p n`. -/
@[simp] theorem rademacherProjection_rademacherLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp : p ≠ ∞) (n : ℕ) : rademacherProjection p hp2 hp (rademacherLp p n) = rademacherLp p n := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  have hcoeff : rademacherCoeffL (rademacherLp 2 n) = lp.single 2 n 1 := by
    ext k; change ⟪rademacherLp 2 k, rademacherLp 2 n⟫_ℝ =
      (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) k
    rw [lp.single_apply, Pi.single_apply]
    simpa [eq_comm] using orthonormal_iff_ite.mp rademacherLp_two_orthonormal k n
  change rademacherSynthesis p hp (rademacherCoeffL (lpInclusion hp2 (rademacherLp p n))) = _
  rw [lpInclusion_rademacherLp hp2 n, hcoeff, rademacherSynthesis_single, one_smul]
/-- Every value of `rademacherProjection` lies in `rademacherSubspace p`. -/
theorem rademacherProjection_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    (f : MeasureTheory.Lp ℝ p unitIntervalVol) :
    rademacherProjection p hp2 hp f ∈ rademacherSubspace p := rademacherSynthesis_mem p hp _
/-- `rademacherProjection` acts as the identity on `rademacherSubspace p`. -/
theorem rademacherProjection_eq_self_of_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    {x : MeasureTheory.Lp ℝ p unitIntervalVol} (hx : x ∈ rademacherSubspace p) :
    rademacherProjection p hp2 hp x = x := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_ :
      _ ≤ LinearMap.eqLocus (rademacherProjection p hp2 hp).toLinearMap LinearMap.id)
    (isClosed_eq (rademacherProjection p hp2 hp).continuous continuous_id) hx
  rintro _ ⟨n, rfl⟩; exact rademacherProjection_rademacherLp p hp2 hp n
/-- `rademacherProjection` is an idempotent bounded projection: `P ∘L P = P`. -/
@[simp] theorem rademacherProjection_comp_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp : p ≠ ∞) : rademacherProjection p hp2 hp ∘L rademacherProjection p hp2 hp =
      rademacherProjection p hp2 hp := ContinuousLinearMap.ext fun f ↦
  rademacherProjection_eq_self_of_mem p hp2 hp (rademacherProjection_mem p hp2 hp f)
/-- The range of `rademacherProjection` equals `rademacherSubspace p`. -/
theorem range_rademacherProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    Set.range (rademacherProjection p hp2 hp) = (rademacherSubspace p : Set _) :=
  Set.ext fun x ↦ ⟨fun ⟨f, hf⟩ ↦ hf ▸ rademacherProjection_mem p hp2 hp f,
    fun hx ↦ ⟨x, rademacherProjection_eq_self_of_mem p hp2 hp hx⟩⟩
/-- Every value of `rademacherProjection` lies in `L_q[0, 1]` for all `p ≤ q < ∞`. -/
theorem rademacherProjection_mem_lpTail (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    {q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≠ ∞) (f : MeasureTheory.Lp ℝ p unitIntervalVol) :
    rademacherProjection p hp2 hp f ∈ lpTailSubmodule p q := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  have hq1 : Fact (1 ≤ q) := ⟨Fact.out (p := 1 ≤ p).trans hpq⟩
  let a := rademacherCoeffL (lpInclusion hp2 f)
  have hhas := (summable_smul_rademacherLp q hq a).hasSum.mapL (lpInclusion hpq)
  simp only [map_smul, lpInclusion_rademacherLp hpq] at hhas
  have heq : rademacherProjection p hp2 hp f =
      lpInclusion hpq (∑' n, a n • rademacherLp q n) :=
    tendsto_nhds_unique (summable_smul_rademacherLp p hp a).hasSum hhas
  rw [mem_lpTailSubmodule_iff, heq]
  exact (Lp.memLp (∑' n, a n • rademacherLp q n)).ae_eq (lpInclusion_coeFn_ae hpq _).symm
/-- For every `n ≥ 1`, the generalized Kolmogorov number `δₙ(P; Q)` vanishes. -/
@[simp] theorem genKolmogorovOp_lpExponentScheme_rademacherProjection (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp : p ≠ ∞) (n : ℕ) :
    genKolmogorovOp (lpExponentScheme p hp) (n + 1) (rademacherProjection p hp2 hp) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (genKolmogorovOp_nonneg _ _ _)
  rw [zero_add, genKolmogorovOp_def]
  refine genKolmogorovSet_le _ hε ((mem_lpExponentScheme_succ_iff p hp n _).mpr ⟨_, le_rfl, rfl⟩) ?_
  rintro _ ⟨f, _, rfl⟩
  exact ⟨0, Metric.mem_closedBall.mpr (by simp [hε.le]), rademacherProjection p hp2 hp f,
    rademacherProjection_mem_lpTail p hp2 hp le_self_add
      (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩) f, zero_add _⟩
/-- For `2 ≤ p < ∞`, `rademacherProjection p` is `Q`-compact with respect to `L_{p + 1/n}`. -/
theorem rademacherProjection_isQCompactOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    IsQCompactOp (lpExponentScheme p hp) (rademacherProjection p hp2 hp) := by
  rw [isQCompactOp_iff_isQCompactSet, isQCompactSet_iff]
  refine ⟨(Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖rademacherProjection p hp2 hp‖, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  · simp_rw [← genKolmogorovOp_def, Metric.tendsto_atTop]
    refine fun ε hε ↦ ⟨1, fun n hn ↦ ?_⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [hε]
/-- For `2 ≤ p < ∞`, `rademacherProjection p` is NOT a compact operator on `L_p[0, 1]`. -/
theorem rademacherProjection_not_isCompactOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp : p ≠ ∞) : ¬ IsCompactOperator (rademacherProjection p hp2 hp) := by
  intro hc
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    ((hc.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure) (1 / 2)
    (by norm_num)
  have hcov (n : ℕ) : ∃ y ∈ t, rademacherLp p n ∈ Metric.ball y (1 / 2) := by
    simpa only [Set.mem_iUnion, exists_prop] using ht_cov ⟨rademacherLp p n,
      Metric.mem_closedBall.mpr (by simp), rademacherProjection_rademacherLp p hp2 hp n⟩
  choose y hy_mem hy_ball using hcov; have : Finite t := ht_fin
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (⟨y k, hy_mem k⟩ : t)
  have hlt : dist (rademacherLp p m) (rademacherLp p n) < 1 :=
    (dist_triangle (rademacherLp p m) (y n) (rademacherLp p n)).trans_lt <| by
      have hm := Metric.mem_ball.mp (hy_ball m); have hn := Metric.mem_ball'.mp (hy_ball n)
      rw [show y m = y n from congrArg Subtype.val heq] at hm; linarith
  have hge1 : (1 : ℝ) ≤ dist (rademacherLp p m) (rademacherLp p n) := by
    rw [dist_eq_norm, norm_rademacherLp_sub_ne hp hmn]
    have hp_real : 2 ≤ p.toReal := by rw [← ENNReal.ofReal_le_iff_le_toReal hp]; simpa using hp2
    exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr <|
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp_real).trans (by norm_num))
  linarith

end Papers.arxiv_2306_03629
