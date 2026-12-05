module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
import Papers.arxiv_2303_01088.IidLimits
import PaperLib.Probability.Gaussian.OrderStatComparison
import PaperLib.Probability.Gaussian.PolyaKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Maxima Limit Theorem for Weakly Dependent Gaussian Order Statistics

Formalizes Theorem 1.1 of Ning and Tan, *"The asymptotic relation between the first crossing point
and the last exit time of Gaussian order statistics sequences"* (`arXiv:2303.01088v1`), including
the repaired normalization `maxNormBRepaired`, a concrete counterexample to the literal
normalization `maxNormBLiteral`, and a genuinely correlated non-vacuity witness. All results use
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.01088».maxOrderStat`: running maximum `max_{i = 1}^n O_{i, d}^{(r)}(X)`.
* `Papers.«arxiv-2303.01088».theorem_1_1`: Gumbel limit theorem for weakly dependent Gaussian
  order statistics maxima under the repaired normalization `maxNormBRepaired`.
* `Papers.«arxiv-2303.01088».theorem_1_1_literal_counterexample`: concrete `d = 2, r = 2, x = 0`
  counterexample to the literal normalization `maxNormBLiteral`.
* `Papers.«arxiv-2303.01088».nonvacuity_theorem_1_1`: genuinely correlated weakly dependent witness
  constructed from the triangular tent covariance kernel `triangularTent 2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Running Maximum of Order Statistics -/

/-- The running maximum `max_{i = 1}^n O_{i, d}^{(r)}(X)` of the `r`-th largest order statistic
over `i ∈ {1, ..., n}` (and `0` when `n = 0`). -/
noncomputable def maxOrderStat {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : (Finset.Icc (1 : ℤ) (n : ℤ)).Nonempty then
    (Finset.Icc (1 : ℤ) (n : ℤ)).sup' h (fun i ↦ orderStatSeq hr₁ hrd X i ω)
  else 0

/-- Definitional unfolding of `maxOrderStat`. -/
theorem maxOrderStat_def {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxOrderStat hr₁ hrd X n ω =
      if h : (Finset.Icc (1 : ℤ) (n : ℤ)).Nonempty then
        (Finset.Icc (1 : ℤ) (n : ℤ)).sup' h (fun i ↦ orderStatSeq hr₁ hrd X i ω)
      else 0 := by
  rfl

/-- For `1 ≤ n`, `maxOrderStat hr₁ hrd X n ω ≤ t` holds iff `orderStatSeq hr₁ hrd X i ω ≤ t` for
all `i ∈ Finset.Icc (1 : ℤ) (n : ℤ)`. -/
@[simp]
theorem maxOrderStat_le_iff {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : ℝ) :
    maxOrderStat hr₁ hrd X n ω ≤ t ↔
      ∀ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), orderStatSeq hr₁ hrd X i ω ≤ t := by
  have hne : (Finset.Icc (1 : ℤ) (n : ℤ)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hn⟩⟩
  simp only [maxOrderStat_def, hne, ↓reduceDIte, Finset.sup'_le_iff]

private theorem maxOrderStat_le_eq_fin {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    {ω | maxOrderStat hr₁ hrd X n ω ≤ t} =
      {ω | ∀ i : Fin n,
        TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ X ((i : ℤ) + 1) l ω) ≤ t} := by
  ext ω; simp only [Set.mem_ofPred_eq, maxOrderStat_le_iff hr₁ hrd X hn]
  refine ⟨fun h i ↦ ?_, fun h m hm ↦ ?_⟩
  · simpa [orderStatSeq_def] using h ((i : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    have hlt : (m - 1).toNat < n := by omega
    have heq : ((((⟨(m - 1).toNat, hlt⟩ : Fin n) : ℕ) : ℤ) + 1) = m := by dsimp; omega
    have hfin := h ⟨(m - 1).toNat, hlt⟩
    rw [heq] at hfin; simpa [orderStatSeq_def] using hfin

/-! ### 2. Normalization Asymptotics -/

private noncomputable def maxLevel (d r : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  maxNormBRepaired d r n + x / maxNormA r n

private theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_maxNormA_atTop {r : ℕ} (hr₁ : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ maxNormA r n) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * (r : ℝ)) tendsto_log_nat_atTop)).congr
    fun n ↦ (maxNormA_apply r n).symm

private theorem maxNormA_pos {r n : ℕ} (hr₁ : 1 ≤ r) (hn : 2 ≤ n) : 0 < maxNormA r n := by
  rw [maxNormA_apply]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.sqrt_pos.mpr (by positivity)

private theorem maxNormA_sq {r n : ℕ} (hr₁ : 1 ≤ r) (hn : 2 ≤ n) :
    (maxNormA r n) ^ 2 = 2 * (r : ℝ) * Real.log (n : ℝ) := by
  rw [maxNormA_apply]
  have hlog : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  exact Real.sq_sqrt (by positivity)

private theorem tendsto_log_div_self_zero :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_maxLevel_sub_zero {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ maxLevel d r x n - maxNormA r n / (r : ℝ)) atTop (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  set C0 : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  have hC0_pos : 0 < C0 := by positivity
  have hA := tendsto_maxNormA_atTop hr₁
  have hsum : Tendsto (fun n : ℕ ↦
      -(Real.log (maxNormA r n / (r : ℝ)) / (maxNormA r n / (r : ℝ))) +
        (Real.log C0 + x) / maxNormA r n) atTop (𝓝 0) := by
    simpa using ((tendsto_log_div_self_zero.comp (hA.atTop_div_const hr_pos)).neg).add
      (tendsto_const_nhds.div_atTop hA)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha : 0 < maxNormA r n := maxNormA_pos hr₁ hn
  have har : 0 < maxNormA r n / (r : ℝ) := div_pos ha hr_pos
  have hlog : Real.log ((maxNormA r n / (r : ℝ)) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
        (2 * Real.pi) ^ (-(r : ℝ) / 2)) =
      -(r : ℝ) * Real.log (maxNormA r n / (r : ℝ)) + Real.log C0 := by
    rw [mul_assoc, Real.log_mul (Real.rpow_pos_of_pos har _).ne' hC0_pos.ne', Real.log_rpow har]
  dsimp only [maxLevel]; rw [maxNormBRepaired_def, hlog]; field_simp [ha.ne', hr_pos.ne']; ring

private theorem tendsto_maxLevel_atTop {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ maxLevel d r x n) atTop atTop := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_maxNormA_atTop hr₁).atTop_div_const hr_pos).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [(tendsto_maxLevel_sub_zero hr₁ hrd x).eventually
    (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with n hn
  linarith [Set.mem_Ioi.mp hn]

private theorem tendsto_maxLevel_ratio {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ maxLevel d r x n / (maxNormA r n / (r : ℝ))) atTop (𝓝 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlim : Tendsto (fun n : ℕ ↦
      1 + (maxLevel d r x n - maxNormA r n / (r : ℝ)) / (maxNormA r n / (r : ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_maxLevel_sub_zero hr₁ hrd x).div_atTop
        ((tendsto_maxNormA_atTop hr₁).atTop_div_const hr_pos))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [sub_div, div_self (div_pos (maxNormA_pos hr₁ hn) hr_pos).ne']; ring

private theorem tendsto_maxLevel_sq_div_log {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (maxLevel d r x n) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 (2 / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlim : Tendsto (fun n : ℕ ↦
      (maxLevel d r x n / (maxNormA r n / (r : ℝ))) ^ 2 * (2 / (r : ℝ)))
      atTop (𝓝 (2 / (r : ℝ))) := by
    simpa using ((tendsto_maxLevel_ratio hr₁ hrd x).pow 2).mul tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_pow, div_pow, maxNormA_sq hr₁ hn]; field_simp [hr_pos.ne', hlog.ne']

private theorem tendsto_maxLevel_prefactor {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ((Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)) *
          (maxLevel d r x n) ^ (-(r : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * (maxLevel d r x n) ^ 2))
      atTop (𝓝 (Real.exp (-x))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  set C0 : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  have hC0_pos : 0 < C0 := by positivity
  have hinv_rat : Tendsto (fun n : ℕ ↦ (maxNormA r n / (r : ℝ)) / maxLevel d r x n)
      atTop (𝓝 1) := by
    simpa only [inv_one] using
      ((tendsto_maxLevel_ratio hr₁ hrd x).inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hpow_lim : Tendsto (fun n : ℕ ↦
      ((maxNormA r n / (r : ℝ)) / maxLevel d r x n) ^ (r : ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hinv_rat.rpow_const (p := (r : ℝ)) (Or.inl one_ne_zero)
  have hexp_rem : Tendsto (fun n : ℕ ↦
      Real.exp (-((r : ℝ) / 2) * (maxLevel d r x n - maxNormA r n / (r : ℝ)) ^ 2))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦
        -((r : ℝ) / 2) * (maxLevel d r x n - maxNormA r n / (r : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := -((r : ℝ) / 2))).mul ((tendsto_maxLevel_sub_zero hr₁ hrd x).pow 2)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hlim : Tendsto (fun n : ℕ ↦
      ((maxNormA r n / (r : ℝ)) / maxLevel d r x n) ^ (r : ℝ) * Real.exp (-x) *
        Real.exp (-((r : ℝ) / 2) * (maxLevel d r x n - maxNormA r n / (r : ℝ)) ^ 2))
      atTop (𝓝 (Real.exp (-x))) := by
    simpa only [one_mul, mul_one] using (hpow_lim.mul tendsto_const_nhds).mul hexp_rem
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_maxLevel_atTop hr₁ hrd x).eventually_gt_atTop 0] with n hn hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < maxNormA r n := maxNormA_pos hr₁ hn
  have har : 0 < maxNormA r n / (r : ℝ) := div_pos ha hr_pos
  set A : ℝ := maxNormA r n; set u : ℝ := maxLevel d r x n
  set L : ℝ := Real.log ((A / (r : ℝ)) ^ (-(r : ℝ)) * C0)
  have hu_eq : u = A / (r : ℝ) + (L + x) / A := by
    dsimp only [u, maxLevel, L, C0, A]; rw [maxNormBRepaired_def, mul_assoc]; ring
  have hexp_arg : -((r : ℝ) / 2) * u ^ 2 =
      -Real.log (n : ℝ) + (-L) + (-x) + (-((r : ℝ) / 2) * (u - A / (r : ℝ)) ^ 2) := by
    rw [show u - A / (r : ℝ) = (L + x) / A by rw [hu_eq]; ring, hu_eq]
    have hA2 : -((r : ℝ) / 2) * (A / (r : ℝ)) ^ 2 = -Real.log (n : ℝ) := by
      rw [div_pow, maxNormA_sq hr₁ hn]; field_simp [hr_pos.ne']
    have hcross : -((r : ℝ) / 2) * (2 * (A / (r : ℝ)) * ((L + x) / A)) = -(L + x) := by
      field_simp [hr_pos.ne', ha.ne']
    linarith [show -((r : ℝ) / 2) * (A / (r : ℝ) + (L + x) / A) ^ 2 =
      -((r : ℝ) / 2) * (A / (r : ℝ)) ^ 2 +
        -((r : ℝ) / 2) * (2 * (A / (r : ℝ)) * ((L + x) / A)) +
        -((r : ℝ) / 2) * ((L + x) / A) ^ 2 by ring]
  have harg_pos : 0 < (A / (r : ℝ)) ^ (-(r : ℝ)) * C0 := by positivity
  have hexp_eval : Real.exp (-((r : ℝ) / 2) * u ^ 2) =
      (n : ℝ)⁻¹ * ((A / (r : ℝ)) ^ (-(r : ℝ)) * C0)⁻¹ * Real.exp (-x) *
        Real.exp (-((r : ℝ) / 2) * (u - A / (r : ℝ)) ^ 2) := by
    rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log hn_pos, Real.exp_log harg_pos]
  have hpow_eq : ((A / (r : ℝ)) / u) ^ (r : ℝ) =
      u ^ (-(r : ℝ)) * ((A / (r : ℝ)) ^ (-(r : ℝ)))⁻¹ := by
    rw [Real.div_rpow har.le hu.le, Real.rpow_neg hu.le, Real.rpow_neg har.le, inv_inv,
      div_eq_inv_mul]
  rw [hexp_eval, hpow_eq, mul_inv]
  field_simp [hn_pos.ne', hC0_pos.ne', (Real.rpow_pos_of_pos har _).ne']

/-! ### 3. I.I.D. Maxima Limit -/

private theorem iid_maxOrderStat_prob_eq {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    P.real {ω | maxOrderStat hr₁ hrd ξ n ω ≤ t} =
      ∏ _i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (1 - P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω}) := by
  have : IsProbabilityMeasure P := hξ.isProb
  let I : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)
  have hind := hξ.iIndepFun_of_iid (fun k hk ↦ by simp [Nat.ne_of_gt (by omega : 0 < k)]) I
  have heq : {ω | maxOrderStat hr₁ hrd ξ n ω ≤ t} =
      ⋂ idx : I, {ω | orderStatSeq hr₁ hrd ξ idx.1 ω ≤ t} := by
    ext ω; simp only [Set.mem_ofPred_eq, maxOrderStat_le_iff hr₁ hrd ξ hn, Set.mem_iInter,
      Subtype.forall, I]
  have hP := hind.meas_iInter (s := fun idx : I ↦ {ω | orderStatSeq hr₁ hrd ξ idx.1 ω ≤ t})
    fun idx ↦ ⟨{v : Fin d → ℝ | TauCeti.orderStatistic ⟨d - r, by omega⟩ v ≤ t},
      measurableSet_le (TauCeti.measurable_orderStatistic _) measurable_const,
      by ext ω; simp [orderStatSeq_def]⟩
  rw [heq, measureReal_def, hP, ENNReal.toReal_prod, Finset.prod_coe_sort (s := I)
    (f := fun i ↦ (P {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t}).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change P.real {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t} = _
  rw [show {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t} = {ω | t < orderStatSeq hr₁ hrd ξ i ω}ᶜ by
      ext ω; simp,
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const
      (measurable_orderStatSeq hr₁ hrd (hξ.measurable i))),
    measureReal_orderStatSeq_gt_eq hξ hr₁ hrd i, measureReal_orderStatSeq_gt_eq hξ hr₁ hrd 0]

private theorem tendsto_iid_maxOrderStat {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | maxOrderStat hr₁ hrd ξ n ω ≤ maxLevel d r x n})
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  set C0 : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  have hsingle : Tendsto (fun t : ℝ ↦
      P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω} /
        (C0 * t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2))) atTop (𝓝 1) := by
    have hprod := (tendsto_measureReal_orderStatSeq_gt_div hξ hr₁ hrd 0).mul
      (tendsto_gaussianQ_div_mills_asymp.pow r)
    simp only [one_pow, mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    have hmills : ((Real.sqrt (2 * Real.pi) * t)⁻¹) ^ r =
        (2 * Real.pi) ^ (-(r : ℝ) / 2) * t ^ (-(r : ℝ)) := by
      rw [mul_inv, mul_pow, Real.sqrt_eq_rpow, inv_pow, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_neg ht.le]
      congr 1; congr 1; ring
    rw [hmills, show (r : ℝ) * (-(t ^ 2) / 2) = -((r : ℝ) / 2) * t ^ 2 by ring]
    dsimp only [C0]; field_simp [hch_pos.ne', pow_ne_zero r (gaussianQ_ne_zero t)]
  have hnp : Tendsto (fun n : ℕ ↦
      (n : ℝ) * P.real {ω | maxLevel d r x n < orderStatSeq hr₁ hrd ξ 0 ω})
      atTop (𝓝 (Real.exp (-x))) := by
    have hmul := (hsingle.comp (tendsto_maxLevel_atTop hr₁ hrd x)).mul
      (tendsto_maxLevel_prefactor hr₁ hrd x)
    simp only [one_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [(tendsto_maxLevel_atTop hr₁ hrd x).eventually_gt_atTop 0] with n hu
    have hden : C0 * (maxLevel d r x n) ^ (-(r : ℝ)) *
        Real.exp (-((r : ℝ) / 2) * (maxLevel d r x n) ^ 2) ≠ 0 := by positivity
    dsimp only [Function.comp_def, C0] at hden ⊢; field_simp [hden]
  have hp0 : Tendsto (fun n : ℕ ↦
      P.real {ω | maxLevel d r x n < orderStatSeq hr₁ hrd ξ 0 ω}) atTop (𝓝 0) := by
    refine (hnp.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
  have hprod := tendsto_finset_prod_one_sub (S := fun n : ℕ ↦ Finset.Icc (1 : ℤ) (n : ℤ))
    (p := fun n _ ↦ P.real {ω | maxLevel d r x n < orderStatSeq hr₁ hrd ξ 0 ω})
    (ε := fun n ↦ P.real {ω | maxLevel d r x n < orderStatSeq hr₁ hrd ξ 0 ω})
    hp0 (Eventually.of_forall fun _ _ _ ↦ ⟨measureReal_nonneg, le_rfl⟩)
    (hnp.congr fun n ↦ by simp [Int.card_Icc])
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (iid_maxOrderStat_prob_eq hξ hr₁ hrd hn (maxLevel d r x n)).symm

/-! ### 4. Gaussian Comparison and Proof of Theorem 1.1 -/

private noncomputable def lagWeight (d r : ℕ) (x : ℝ) (r_cov : ℕ → ℝ) (n k : ℕ) : ℝ :=
  |r_cov k| / ((maxLevel d r x n) ^ 2) ^ (r - 1) *
    Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + |r_cov k|))

private theorem hasGaussianLaw_fin_array {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (n : ℕ) :
    HasGaussianLaw (fun ω (i : Fin n) (l : Fin d) ↦ X ((i : ℤ) + 1) l ω) P := by
  let S : Finset (ℤ × Fin d) := (Finset.Icc (1 : ℤ) (n : ℤ)) ×ˢ Finset.univ
  have hGS := hX.isGaussianProcess.hasGaussianLaw S
  let L : (S → ℝ) →L[ℝ] (Fin n → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦ ContinuousLinearMap.pi fun l : Fin d ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
        ⟨(((i : ℕ) : ℤ) + 1, l), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ l⟩⟩
  exact HasGaussianLaw.map_of_measurable L hGS L.continuous.measurable

private theorem sum_pairs_le_mul_sum_lags (n : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f (j.1 - i.1) ≤
      (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, f k := by
  have hrow : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f (j.1 - i.1) ≤
        ∑ k ∈ Finset.Ico 1 n, f k := fun i ↦ by
    have hinj : Set.InjOn (fun j : Fin n ↦ j.1 - i.1)
        ↑(Finset.univ.filter (fun j : Fin n ↦ i < j)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
      have heq' : j₁.1 - i.1 = j₂.1 - i.1 := heq
      exact Fin.ext (by omega)
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hf k)
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp)

private theorem tendsto_small_lag_sum_zero {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ)
    {r_cov : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ : ∀ k : ℕ, 1 ≤ k → |r_cov k| ≤ δ) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∑ k ∈ Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ((1 - δ) / (2 * (1 + δ))))),
          lagWeight d r x r_cov n k) atTop (𝓝 0) := by
  set ε : ℝ := (1 - δ) / (2 * (1 + δ))
  have hε_pos : 0 < ε := by positivity
  have h1δ_pos : 0 < 1 + δ := by linarith
  have htarget : 1 + 3 / 2 * ε < 2 / (1 + δ) := by
    have heq : 2 / (1 + δ) = 1 + 2 * ε := by dsimp only [ε]; field_simp [h1δ_pos.ne']; ring
    linarith
  have hratio_lim : Tendsto (fun n : ℕ ↦
      (r : ℝ) * (maxLevel d r x n) ^ 2 / ((1 + δ) * Real.log (n : ℝ)))
      atTop (𝓝 (2 / (1 + δ))) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := (tendsto_const_nhds (x := (r : ℝ) / (1 + δ))).mul
      (tendsto_maxLevel_sq_div_log hr₁ hrd x)
    rw [show (r : ℝ) / (1 + δ) * (2 / (r : ℝ)) = 2 / (1 + δ) by
      field_simp [hr_pos.ne', h1δ_pos.ne']] at hmul
    exact hmul.congr fun n ↦ by rw [div_mul_div_comm]
  have hhi : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (half_pos hε_pos)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun k _ ↦ by dsimp only [lagWeight]; positivity)) ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_maxLevel_atTop hr₁ hrd x).eventually_ge_atTop 1,
    hratio_lim.eventually (Ioi_mem_nhds htarget)] with n hn hu1 hrat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1le_npow : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε_pos.le
  have hcard : ((Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε))).card : ℝ) ≤ 2 * (n : ℝ) ^ ε := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans
      (by linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ ε by positivity)])
  have hexp_le : Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + δ)) ≤
      (n : ℝ) ^ (-(1 + 3 / 2 * ε)) := by
    have hbound : (1 + 3 / 2 * ε) * Real.log (n : ℝ) ≤
        (r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + δ) :=
      (le_div_iff₀ h1δ_pos).mpr (by
        have h1 := (lt_div_iff₀ (mul_pos h1δ_pos hlog_pos)).mp (Set.mem_Ioi.mp hrat); linarith)
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by rw [neg_mul, neg_div, mul_neg]; linarith)
  have hterm : ∀ k ∈ Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)),
      lagWeight d r x r_cov n k ≤ (n : ℝ) ^ (-(1 + 3 / 2 * ε)) := fun k hk ↦ by
    have hrk_le : |r_cov k| ≤ δ := hδ k (Finset.mem_Ico.mp hk).1
    have hdiv_le : |r_cov k| / ((maxLevel d r x n) ^ 2) ^ (r - 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr ((hrk_le.trans hδ1.le).trans (one_le_pow₀ (by nlinarith)))
    have hexp_k : Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + |r_cov k|)) ≤
        Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + δ)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : (r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + δ) ≤
          (r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + |r_cov k|) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      rw [neg_mul, neg_div, neg_div]; linarith
    exact (mul_le_mul hdiv_le hexp_k (Real.exp_nonneg _) zero_le_one).trans
      (by simpa using hexp_le)
  calc (n : ℝ) * ∑ k ∈ Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)), lagWeight d r x r_cov n k
      ≤ (n : ℝ) * (((Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε))).card : ℝ) *
          (n : ℝ) ^ (-(1 + 3 / 2 * ε))) := by
        simpa using mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hn_pos.le
    _ ≤ (n : ℝ) * ((2 * (n : ℝ) ^ ε) * (n : ℝ) ^ (-(1 + 3 / 2 * ε))) := by gcongr
    _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 + 3 / 2 * ε))) := by
        rw [Real.rpow_one]; ring
    _ = 2 * (n : ℝ) ^ (-(ε / 2)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring

private theorem tendsto_large_lag_sum_zero {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ)
    {r_cov : ℕ → ℝ} (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∑ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n, lagWeight d r x r_cov n k)
      atTop (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  set C0 : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  have hC0_pos : 0 < C0 := by positivity
  set L0 : ℝ := C0⁻¹ ^ 2 * Real.exp (-2 * x) * (2 / (r : ℝ))
  have hL0_nn : 0 ≤ L0 := by positivity
  have hweight_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 / (((maxLevel d r x n) ^ 2) ^ (r - 1) * Real.log (n : ℝ)) *
        Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2)) atTop (𝓝 L0) := by
    have hmul := (((tendsto_maxLevel_prefactor hr₁ hrd x).div_const C0).pow 2).mul
      (tendsto_maxLevel_sq_div_log hr₁ hrd x)
    rw [show (Real.exp (-x) / C0) ^ 2 * (2 / (r : ℝ)) = L0 by
      dsimp only [L0]; rw [div_pow, div_eq_mul_inv, inv_pow, ← Real.exp_nat_mul]; ring_nf] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_maxLevel_atTop hr₁ hrd x).eventually_gt_atTop 0] with n hn hu
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_u : ((maxLevel d r x n) ^ (-(r : ℝ))) ^ 2 * (maxLevel d r x n) ^ 2 =
        (((maxLevel d r x n) ^ 2) ^ (r - 1))⁻¹ := by
      rw [← pow_mul, ← Real.rpow_natCast (maxLevel d r x n) (2 * (r - 1)), ← Real.rpow_neg hu.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le, ← Real.rpow_natCast (maxLevel d r x n) 2,
        ← Real.rpow_add hu]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub hr₁, Nat.cast_one]; ring
    have hexp_sq : (Real.exp (-((r : ℝ) / 2) * (maxLevel d r x n) ^ 2)) ^ 2 =
        Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [div_pow, mul_pow, mul_pow, mul_pow, hexp_sq]
    have hC0_sq : ((Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)) ^ 2 = C0 ^ 2 := rfl
    rw [hC0_sq]
    have hrew : (n : ℝ) ^ 2 * C0 ^ 2 * ((maxLevel d r x n) ^ (-(r : ℝ))) ^ 2 *
          Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) / C0 ^ 2 *
          ((maxLevel d r x n) ^ 2 / Real.log (n : ℝ)) =
        (n : ℝ) ^ 2 * (((maxLevel d r x n) ^ (-(r : ℝ))) ^ 2 * (maxLevel d r x n) ^ 2) *
          Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) / Real.log (n : ℝ) := by
      field_simp [hC0_pos.ne', hlog.ne']
    rw [hrew, hpow_u]; field_simp [hlog.ne', hu.ne']
  have hru2 : Tendsto (fun n : ℕ ↦ (r : ℝ) * (maxLevel d r x n) ^ 2 / Real.log (n : ℝ))
      atTop (𝓝 2) := by
    have hmul := (tendsto_const_nhds (x := (r : ℝ))).mul (tendsto_maxLevel_sq_div_log hr₁ hrd x)
    rw [mul_div_cancel₀ 2 hr_pos.ne'] at hmul; exact hmul.congr fun n ↦ by ring
  rw [Metric.tendsto_atTop]; intro η hη
  set B : ℝ := Real.exp 3 * (L0 + 1); have hB_pos : 0 < B := by positivity
  set γ : ℝ := min 1 (η / (2 * B)); have hγ_pos : 0 < γ := by positivity
  have habs_weak : Tendsto (fun k : ℕ ↦ |r_cov k| * Real.log (k : ℝ)) atTop (𝓝 0) := by
    refine (by simpa using hweak.abs : Tendsto (fun k : ℕ ↦ |r_cov k * Real.log (k : ℝ)|)
      atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [abs_mul, abs_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))]
  have hceil_atTop : Tendsto (fun n : ℕ ↦ Nat.ceil ((n : ℝ) ^ ε)) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (habs_weak.eventually (Iio_mem_nhds (mul_pos hε hγ_pos)))
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ K ≤ Nat.ceil ((n : ℝ) ^ ε) ∧
      (r : ℝ) * (maxLevel d r x n) ^ 2 / Real.log (n : ℝ) ≤ 3 ∧
      (n : ℝ) ^ 2 / (((maxLevel d r x n) ^ 2) ^ (r - 1) * Real.log (n : ℝ)) *
        Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) ≤ L0 + 1 := by
    filter_upwards [eventually_ge_atTop 2, hceil_atTop.eventually_ge_atTop K,
      hru2.eventually (Iio_mem_nhds (show (2 : ℝ) < 3 by norm_num)),
      hweight_lim.eventually (Iio_mem_nhds (show L0 < L0 + 1 by linarith))]
      with n hn hKn h3 hW
    exact ⟨hn, hKn, (Set.mem_Iio.mp h3).le, (Set.mem_Iio.mp hW).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn2, hKn, h3, hW⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hn_pos.le
    (Finset.sum_nonneg fun k _ ↦ by dsimp only [lagWeight]; positivity))]
  have hterm : ∀ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n,
      lagWeight d r x r_cov n k ≤ (γ / Real.log (n : ℝ)) * Real.exp 3 *
        (((maxLevel d r x n) ^ 2) ^ (r - 1))⁻¹ * Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) := by
    intro k hk
    have hk_ge : Nat.ceil ((n : ℝ) ^ ε) ≤ k := (Finset.mem_Ico.mp hk).1
    have hlogk_ge : ε * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
      rw [← Real.log_rpow hn_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos ε)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk_ge))
    have hrk_log : |r_cov k| * Real.log (n : ℝ) ≤ γ := by
      have h1 : |r_cov k| * Real.log (k : ℝ) < ε * γ := Set.mem_Iio.mp (hK k (hKn.trans hk_ge))
      have h2 := mul_le_mul_of_nonneg_left hlogk_ge (abs_nonneg (r_cov k))
      nlinarith
    have hrk_le : |r_cov k| ≤ γ / Real.log (n : ℝ) := (le_div_iff₀ hlog_pos).mpr hrk_log
    have hexp_k : Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + |r_cov k|)) ≤
        Real.exp 3 * Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hdiff_eq : -(r : ℝ) * (maxLevel d r x n) ^ 2 / (1 + |r_cov k|) -
          (-(r : ℝ) * (maxLevel d r x n) ^ 2) =
          (r : ℝ) * (maxLevel d r x n) ^ 2 * |r_cov k| / (1 + |r_cov k|) := by
        field_simp [show (1 + |r_cov k|) ≠ 0 by positivity]; ring
      have hle1 : (r : ℝ) * (maxLevel d r x n) ^ 2 * |r_cov k| / (1 + |r_cov k|) ≤
          (r : ℝ) * (maxLevel d r x n) ^ 2 * |r_cov k| :=
        div_le_self (by positivity) (by linarith [abs_nonneg (r_cov k)])
      have hle2 : (r : ℝ) * (maxLevel d r x n) ^ 2 * |r_cov k| ≤ 3 :=
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog_pos).mp h3) (abs_nonneg _)).trans
          (by nlinarith [hrk_log.trans (min_le_left _ _)])
      linarith
    dsimp only [lagWeight]; rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hrk_le (by positivity)) hexp_k
      (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  have hcard : ((Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Ico]; exact Nat.cast_le.mpr (Nat.sub_le n _)
  have hbound : (n : ℝ) * ∑ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n,
      lagWeight d r x r_cov n k ≤ γ * B :=
    calc (n : ℝ) * ∑ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n, lagWeight d r x r_cov n k
        ≤ (n : ℝ) * (((Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n).card : ℝ) *
            ((γ / Real.log (n : ℝ)) * Real.exp 3 *
              (((maxLevel d r x n) ^ 2) ^ (r - 1))⁻¹ *
              Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2))) := by
          simpa using mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hn_pos.le
      _ ≤ (n : ℝ) * ((n : ℝ) * ((γ / Real.log (n : ℝ)) * Real.exp 3 *
            (((maxLevel d r x n) ^ 2) ^ (r - 1))⁻¹ *
            Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2))) := by gcongr
      _ = γ * Real.exp 3 *
            ((n : ℝ) ^ 2 / (((maxLevel d r x n) ^ 2) ^ (r - 1) * Real.log (n : ℝ)) *
              Real.exp (-(r : ℝ) * (maxLevel d r x n) ^ 2)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ γ * B := by dsimp only [B]; rw [mul_assoc]; gcongr
  have hγB : γ * B ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  linarith

/-- **Theorem 1.1** (repaired normalization `maxNormBRepaired`): for a weakly dependent stationary
`d`-column independent-copy Gaussian array satisfying Berman's condition `r_cov n * log n → 0`,
the normalized running maximum `maxNormA r n * (maxOrderStat hr₁ hrd X n - maxNormBRepaired d r n)`
converges in distribution to the standard Gumbel law `x ↦ exp (-exp (-x))`. -/
theorem theorem_1_1 {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | maxNormA r n * (maxOrderStat hr₁ hrd X n ω - maxNormBRepaired d r n) ≤ x})
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have hr_cov0 : Tendsto r_cov atTop (𝓝 0) := by
    refine (hweak.div_atTop tendsto_log_nat_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact mul_div_cancel_right₀ _ hlog.ne'
  obtain ⟨δ, hδ0, hδ1, hδ⟩ :=
    exists_sup_abs_corr_lt_one (hX.isCovarianceKernel (by omega)) hX.corr_zero hr_cov0
  obtain ⟨Ω₀, _, P₀, ξ, hξ⟩ := exists_iid_isIndepCopyGaussianArray d
  have hiid := tendsto_iid_maxOrderStat hξ hr₁ hrd x
  set ε : ℝ := (1 - δ) / (2 * (1 + δ)); have hε_pos : 0 < ε := by positivity
  set Ccomp : ℝ := orderStatComparisonConst d r δ * (d : ℝ)
  have hCcomp_nn : 0 ≤ Ccomp :=
    mul_nonneg (orderStatComparisonConst_pos hr₁ hrd hδ0 hδ1).le (Nat.cast_nonneg d)
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      P.real {ω | maxOrderStat hr₁ hrd X n ω ≤ maxLevel d r x n} -
        P₀.real {ω | maxOrderStat hr₁ hrd ξ n ω ≤ maxLevel d r x n}) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun n : ℕ ↦ Ccomp * (
        (n : ℝ) * ∑ k ∈ Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)), lagWeight d r x r_cov n k +
        (n : ℝ) * ∑ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n, lagWeight d r x r_cov n k))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Ccomp)).mul
        ((tendsto_small_lag_sum_zero hr₁ hrd x hδ0 hδ1 hδ).add
          (tendsto_large_lag_sum_zero hr₁ hrd x hweak hε_pos))
    refine squeeze_zero_norm' ?_ hsum_zero
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_maxLevel_atTop hr₁ hrd x).eventually_gt_atTop 0] with n hn hu
    rw [Real.norm_eq_abs, maxOrderStat_le_eq_fin hr₁ hrd X hn, maxOrderStat_le_eq_fin hr₁ hrd ξ hn]
    have hcomp := orderStat_gaussian_comparison_le_of_hasGaussianLaw hr₁ hrd
      (hasGaussianLaw_fin_array hX n) (hasGaussianLaw_fin_array hξ n)
      (fun i l ↦ hX.mean_zero ((i : ℤ) + 1) l) (fun i l ↦ hξ.mean_zero ((i : ℤ) + 1) l)
      (fun i l ↦ by
        rw [← covariance_self (hX.measurable _ _).aemeasurable, hX.cov_eq]; simp [hX.corr_zero])
      (fun i l ↦ by
        rw [← covariance_self (hξ.measurable _ _).aemeasurable, hξ.cov_eq]; simp)
      (fun i j l k hlk ↦ by rw [hX.cov_eq]; simp [hlk])
      (fun i j l k hlk ↦ by rw [hξ.cov_eq]; simp [hlk])
      (σ := fun i j : Fin n ↦ |r_cov (j.1 - i.1)|) hδ0 hδ1
      (fun i j hij l ↦ by
        have habs : (((i : ℕ) : ℤ) + 1 - (((j : ℕ) : ℤ) + 1)).natAbs = j.1 - i.1 := by omega
        rw [hX.cov_eq, hξ.cov_eq, habs]; simp [show j.1 - i.1 ≠ 0 by omega])
      (fun i j hij ↦ hδ (j.1 - i.1) (by omega)) (u := fun _ ↦ maxLevel d r x n) (fun _ ↦ hu)
    refine hcomp.trans ?_
    have hinner : ∀ k : Fin d,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          |cov[fun ω ↦ X ((i : ℤ) + 1) k ω, fun ω ↦ X ((j : ℤ) + 1) k ω; P] -
            cov[fun ω ↦ ξ ((i : ℤ) + 1) k ω, fun ω ↦ ξ ((j : ℤ) + 1) k ω; P₀]| /
            (maxLevel d r x n * maxLevel d r x n) ^ (r - 1) *
            Real.exp (-(r : ℝ) * ((maxLevel d r x n) ^ 2 + (maxLevel d r x n) ^ 2) /
              (2 * (1 + |r_cov (j.1 - i.1)|))) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          lagWeight d r x r_cov n (j.1 - i.1) := fun k ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
        have habs : (((i : ℕ) : ℤ) + 1 - (((j : ℕ) : ℤ) + 1)).natAbs = j.1 - i.1 := by omega
        rw [hX.cov_eq, hξ.cov_eq, habs]
        simp only [↓reduceIte, show j.1 - i.1 ≠ 0 by omega, sub_zero, lagWeight, sq]
        congr 2; field_simp [show (1 + |r_cov (j.1 - i.1)|) ≠ 0 by positivity]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    have hsplit : ∑ k ∈ Finset.Ico 1 n, lagWeight d r x r_cov n k ≤
        ∑ k ∈ Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)), lagWeight d r x r_cov n k +
          ∑ k ∈ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n, lagWeight d r x r_cov n k := by
      have hsub : Finset.Ico 1 n ⊆
          Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)) ∪ Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n := by
        intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
        by_cases hm : k < Nat.ceil ((n : ℝ) ^ ε)
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hk1, hm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨not_lt.mp hm, hkn⟩)
      have hdisj : Disjoint (Finset.Ico 1 (Nat.ceil ((n : ℝ) ^ ε)))
          (Finset.Ico (Nat.ceil ((n : ℝ) ^ ε)) n) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ by dsimp only [lagWeight]; positivity).trans_eq (Finset.sum_union hdisj)
    have hpair := sum_pairs_le_mul_sum_lags n (f := lagWeight d r x r_cov n)
      fun _ ↦ by dsimp only [lagWeight]; positivity
    dsimp only [Ccomp]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (hpair.trans (mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg n))) hCcomp_nn
  have hlim : Tendsto (fun n : ℕ ↦ P.real {ω | maxOrderStat hr₁ hrd X n ω ≤ maxLevel d r x n})
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
    simpa using (hdiff_lim.add hiid).congr fun n ↦ sub_add_cancel _ _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha : 0 < maxNormA r n := maxNormA_pos hr₁ hn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, maxLevel]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (le_div_iff₀' ha).mp
      (show maxOrderStat hr₁ hrd X n ω - maxNormBRepaired d r n ≤ x / maxNormA r n by linarith)
    linarith
  · have h1 := (le_div_iff₀' ha).mpr h; linarith

/-! ### 5. Literal Counterexample and Non-Vacuity Witness -/

private theorem maxNormBLiteral_eq_repaired_sub {d r n : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hn : 2 ≤ n) :
    maxNormBLiteral d r n =
      maxNormBRepaired d r n - (maxNormA r n)⁻¹ * ((r : ℝ) * Real.log (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have ha : 0 < maxNormA r n := maxNormA_pos hr₁ hn
  set C0 : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  have hC0_pos : 0 < C0 := by positivity
  have hpow : (maxNormA r n / (r : ℝ)) ^ (-(r : ℝ)) =
      (maxNormA r n) ^ (-(r : ℝ)) * (r : ℝ) ^ (r : ℝ) := by
    rw [Real.div_rpow ha.le hr_pos.le, Real.rpow_neg hr_pos.le, div_inv_eq_mul]
  have hlog : Real.log ((maxNormA r n / (r : ℝ)) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
        (2 * Real.pi) ^ (-(r : ℝ) / 2)) =
      Real.log ((maxNormA r n) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
        (2 * Real.pi) ^ (-(r : ℝ) / 2)) + (r : ℝ) * Real.log (r : ℝ) := by
    rw [mul_assoc, hpow, show (maxNormA r n) ^ (-(r : ℝ)) * (r : ℝ) ^ (r : ℝ) * C0 =
        ((maxNormA r n) ^ (-(r : ℝ)) * C0) * (r : ℝ) ^ (r : ℝ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hr_pos, mul_assoc]
  rw [maxNormBLiteral_def, maxNormBRepaired_def, hlog]; ring

/-- Concrete counterexample (`d = 2`, `r = 2`, `x = 0`) showing that the literal normalization
`maxNormBLiteral` shifts the limiting distribution from `exp (-exp (-0)) = exp (-1)` to
`exp (-4)` on an i.i.d. `2`-column standard Gaussian array. -/
theorem theorem_1_1_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℤ → Fin 2 → Ω → ℝ) (r_cov : ℕ → ℝ),
      IsIndepCopyGaussianArray X P r_cov ∧
      Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
          P.real {ω | maxNormA 2 n *
            (maxOrderStat (r := 2) (by omega) (by omega) X n ω - maxNormBLiteral 2 2 n) ≤ 0})
        atTop (𝓝 (Real.exp (-4))) ∧
      Real.exp (-4) ≠ Real.exp (-Real.exp (-0)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          P.real {ω | maxNormA 2 n *
            (maxOrderStat (r := 2) (by omega) (by omega) X n ω - maxNormBLiteral 2 2 n) ≤ 0})
        atTop (𝓝 (Real.exp (-Real.exp (-0)))) := by
  obtain ⟨Ω, _, P, X, hX⟩ := exists_iid_isIndepCopyGaussianArray 2
  have hweak : Tendsto (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) * Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [Nat.ne_of_gt (by omega : 0 < n)])
  have hthm := theorem_1_1 hX (r := 2) (by omega) (by omega) hweak (-(2 * Real.log 2))
  have hval : Real.exp (-Real.exp (-(-(2 * Real.log 2)))) = Real.exp (-4) := by
    rw [neg_neg, show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hval] at hthm
  have hlit : Tendsto (fun n : ℕ ↦
      P.real {ω | maxNormA 2 n *
        (maxOrderStat (r := 2) (by omega) (by omega) X n ω - maxNormBLiteral 2 2 n) ≤ 0})
      atTop (𝓝 (Real.exp (-4))) := by
    refine hthm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ha : maxNormA 2 n ≠ 0 := (maxNormA_pos (r := 2) (by omega) hn).ne'
    have hshift := maxNormBLiteral_eq_repaired_sub (d := 2) (r := 2) (by omega) (by omega) hn
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, hshift]
    have heq : maxNormA 2 n *
        (maxOrderStat (r := 2) (by omega) (by omega) X n ω -
          (maxNormBRepaired 2 2 n - (maxNormA 2 n)⁻¹ * ((2 : ℕ) * Real.log (2 : ℕ)))) =
        maxNormA 2 n * (maxOrderStat (r := 2) (by omega) (by omega) X n ω -
          maxNormBRepaired 2 2 n) + 2 * Real.log 2 := by
      push_cast; field_simp [ha]; ring
    rw [heq]; constructor <;> intro h <;> linarith
  have hne : Real.exp (-4) ≠ Real.exp (-Real.exp (-0)) := fun heq ↦ by
    have h1 := Real.exp_injective heq; simp only [neg_zero, Real.exp_zero] at h1; norm_num at h1
  exact ⟨Ω, inferInstance, P, X, fun n ↦ if n = 0 then 1 else 0, hX, hweak, hlit, hne,
    fun hbad ↦ hne (tendsto_nhds_unique hlit hbad)⟩

/-- Non-vacuity of `theorem_1_1`: for every `1 ≤ r ≤ d`, the triangular tent kernel
`triangularTent 2` generates a genuinely correlated (`r_cov 1 = 1 / 2 ≠ 0`) weakly dependent
stationary `d`-column Gaussian array satisfying all hypotheses and conclusions of `theorem_1_1`. -/
theorem nonvacuity_theorem_1_1 {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℤ → Fin d → Ω → ℝ) (r_cov : ℕ → ℝ),
      IsIndepCopyGaussianArray X P r_cov ∧
      r_cov 0 = 1 ∧
      r_cov 1 = 1 / 2 ∧
      Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦
          P.real {ω | maxNormA r n * (maxOrderStat hr₁ hrd X n ω - maxNormBRepaired d r n) ≤ x})
        atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have hr0 : triangularTent 2 0 = 1 := by simp [triangularTent_apply]
  have hr1 : triangularTent 2 1 = 1 / 2 := by rw [triangularTent_apply]; norm_num
  obtain ⟨Ω, _, P, X, hX⟩ :=
    exists_isIndepCopyGaussianArray (d := d) (isCovarianceKernel_triangularTent (N :=
      2) (by omega)) hr0
  have hweak : Tendsto (fun n : ℕ ↦ triangularTent 2 n * Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h0 : triangularTent 2 n = 0 := by
        rw [triangularTent_apply, max_eq_right]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simp only [h0, zero_mul])
  exact ⟨Ω, inferInstance, P, X, triangularTent 2, hX, hr0, hr1, hweak,
    fun x ↦ theorem_1_1 hX hr₁ hrd hweak x⟩

end

end Papers.arxiv_2303_01088
