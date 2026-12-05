module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.OscillatoryIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Oscillatory Integral and Elementary Series Bounds for Riemann–Siegel Comparison

Elementary real-power identities (`rpow_one_sub`, `rpow_two_sub`, `rpow_neg_sub_one`),
finite-sum reindexing, $p = 2$ tail bounds, the oscillatory phase `oscPhase`, and first/second-
derivative integration-by-parts estimates on finite and half-infinite intervals, built on
`PaperLib.NumberTheory.RiemannSiegel.OscillatoryIntegral` using standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Complex Filter MeasureTheory Real Set Topology

/-! ### Elementary `rpow`, Finite-Sum, and Tail Series Bounds -/

/-- Oscillatory phase factor $\exp(i (c u - t \log u))$. -/
@[expose] def oscPhase (t c u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ))

/-- Definitional expansion of `oscPhase`. -/
theorem oscPhase_def (t c : ℝ) :
    oscPhase t c = fun u ↦ Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ)) :=
  rfl

/-- Pointwise evaluation of `oscPhase`. -/
theorem oscPhase_apply (t c u : ℝ) :
    oscPhase t c u = Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ)) :=
  rfl

/-- Real power identity $x^{1 - \sigma} = x \cdot x^{-\sigma}$ for $x > 0$. -/
theorem rpow_one_sub {x σ : ℝ} (hx : 0 < x) : x ^ (1 - σ) = x * x ^ (-σ) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

/-- Real power identity $x^{2 - \sigma} = x^2 \cdot x^{-\sigma}$ for $x > 0$. -/
theorem rpow_two_sub {x σ : ℝ} (hx : 0 < x) : x ^ (2 - σ) = x ^ 2 * x ^ (-σ) := by
  rw [show 2 - σ = 2 + -σ by ring, Real.rpow_add hx, Real.rpow_two]

/-- Real power quotient identity $x^{-\sigma} / x = x^{-\sigma - 1}$ for $x > 0$. -/
theorem rpow_neg_sub_one {x σ : ℝ} (hx : 0 < x) : x ^ (-σ) / x = x ^ (-σ - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx, sub_eq_add_neg]

/-- Reindexes a sum over `Finset.range n` shifted by `a ≥ 1` into a sum over `Finset.Icc`. -/
theorem sum_range_shift_eq_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a : ℕ}
    (ha : 1 ≤ a) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, f (k + a) = ∑ m ∈ Finset.Icc a (a + n - 1), f m
  | 0 => by rw [Finset.sum_range_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | n + 1 => Finset.sum_nbij (fun k ↦ k + a)
      (fun _ hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

/-- Reindexes a finite interval sum under reflection $m \mapsto N - m$. -/
theorem sum_Icc_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) {N a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    ∑ m ∈ Finset.Icc a b, f (N - m) = ∑ j ∈ Finset.Icc (N - b) (N - a), f j :=
  Finset.sum_nbij (fun m ↦ N - m) (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; dsimp at h; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨N - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Splits a sum over `Finset.Icc a c` at an intermediate index `b`. -/
theorem sum_Icc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Icc a c, f m = (∑ m ∈ Finset.Icc a b, f m) + ∑ m ∈ Finset.Icc (b + 1) c, f m := by
  rw [← show Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at *; omega)]

/-- Telescoping bound $\sum_{k=0}^{K-1} (k + M + 1)^{-2} \le M^{-1}$ for $M \ge 1$. -/
theorem sum_range_inv_add_sq_le {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  refine (Finset.sum_le_sum fun k _ ↦ show (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + M : ℕ) : ℝ) by
    push_cast; rw [show (k : ℝ) + 1 + M = (k : ℝ) + M + 1 by ring,
      div_sub_div _ _ (by positivity) (by positivity),
      show (1 : ℝ) * ((k : ℝ) + M + 1) - ((k : ℝ) + M) * 1 = 1 by ring]; gcongr; nlinarith).trans ?_
  rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ)) K, zero_add]
  linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((K + M : ℕ) : ℝ) by positivity]

/-- Summability of the shifted inverse-square series $\sum_k (k + M + 1)^{-2}$ for $M \ge 1$. -/
theorem summable_inv_add_sq (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_add_sq_le hM)

/-- Infinite tail bound $\sum_{k=0}^\infty (k + M + 1)^{-2} \le M^{-1}$ for $M \ge 1$. -/
theorem tsum_inv_add_sq_le_inv {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) :=
  (summable_inv_add_sq M hM).tsum_le_of_sum_range_le (sum_range_inv_add_sq_le hM)

/-- Partial-sum bound $\sum_{k=0}^{K-1} (k + 1)^{-2} \le 2$. -/
theorem sum_range_inv_add_one_sq_le_two :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ']
    have h1 := sum_range_inv_add_sq_le (M := 1) le_rfl K
    simp only [Nat.cast_add, Nat.cast_one, div_one] at h1 ⊢; linarith

/-- Summability of $\sum_k (k + 1)^{-2}$. -/
theorem summable_inv_add_one_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_inv_add_one_sq_le_two

/-- Infinite series bound $\sum_{k=0}^\infty (k + 1)^{-2} \le 2$. -/
theorem tsum_inv_add_one_sq_le_two : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
  summable_inv_add_one_sq.tsum_le_of_sum_range_le sum_range_inv_add_one_sq_le_two

/-- Finite interval bound $\sum_{j \in [a, b]} j^{-2} \le 2$ for $1 \le a$. -/
theorem sum_Icc_inv_sq_le_two {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega : Finset.Icc a b ⊆ Finset.Icc 1 b)
    fun _ _ _ ↦ by positivity).trans ?_
  have h := (sum_range_shift_eq_Icc (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) le_rfl b).symm
  rw [show 1 + b - 1 = b by omega] at h
  rw [h]; simpa [Nat.cast_add, Nat.cast_one] using sum_range_inv_add_one_sq_le_two b

/-! ### Oscillatory Integral Curvature and Integration-by-Parts Bounds -/

/-- Second-derivative van der Corput bound on $[a, b]$ for $u^{-\alpha}$ against `oscPhase`. -/
theorem norm_integral_rpow_exp_Icc_le (a b α_pow t c m_curv : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α_pow) (ht : 0 < t) (hm : 0 < m_curv)
    (hcurv : m_curv ≤ t / b ^ 2) :
    ‖∫ u in a..b, ((u ^ (-α_pow) : ℝ) : ℂ) * oscPhase t c u‖ ≤
      24 * a ^ (-α_pow) / Real.sqrt m_curv := by
  let g : ℝ → ℂ := fun u ↦ ((u ^ (-α_pow) : ℝ) : ℂ)
  let φ : ℝ → ℝ := fun u ↦ c * u - t * Real.log u
  have hg_cd : ContDiffOn ℝ 1 g (Icc a b) := fun u hu ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp
    u (Real.contDiffAt_rpow_const_of_ne (ha.trans_le hu.1).ne')).contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc a b) := fun u hu ↦ ((contDiffAt_const.mul contDiffAt_id).sub
    (contDiffAt_const.mul (Real.contDiffAt_log.mpr (ha.trans_le hu.1).ne'))).contDiffWithinAt
  have hM : ∀ u ∈ Icc a b, ‖g u‖ ≤ a ^ (-α_pow) := fun u hu ↦ by
    dsimp [g]; rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hu.1).le _)]
    exact Real.rpow_le_rpow_of_nonpos ha hu.1 (by linarith)
  have hdg : ∀ u ∈ Icc a b, HasDerivAt g (((-α_pow * u ^ (-α_pow - 1) : ℝ) : ℂ)) u :=
    fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := -α_pow)
      (Or.inl (ha.trans_le hu.1).ne')).ofReal_comp).congr_deriv (by push_cast; ring)
  have hV : (∫ u in a..b, ‖deriv g u‖) ≤ a ^ (-α_pow) := by
    rw [intervalIntegral.integral_congr fun u hu ↦ by
        have hc : u ∈ Icc a b := uIcc_of_le hab ▸ hu
        rw [(hdg u hc).deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hc.1).le _)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -u ^ (-α_pow))
        (fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := -α_pow)
          (Or.inl (ha.trans_le (uIcc_of_le hab ▸ hu).1).ne')).fun_neg).congr_deriv (by ring))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hab]; exact continuousOn_const.mul fun u hu ↦
            (Real.continuousAt_rpow_const u (-α_pow - 1)
              (Or.inl (ha.trans_le hu.1).ne')).continuousWithinAt))]
    linarith [Real.rpow_nonneg (ha.trans_le hab).le (-α_pow)]
  have hφ_lb : ∀ u ∈ Icc a b, m_curv ≤ |iteratedDeriv 2 φ u| := fun u hu ↦ by
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hev : deriv φ =ᶠ[𝓝 u] fun x : ℝ ↦ c - t / x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu_pos) fun x hx ↦
        (((by simpa using (hasDerivAt_id x).const_mul c : HasDerivAt (fun y : ℝ ↦ c * y) c x).sub
          ((Real.hasDerivAt_log hx.ne').const_mul t)).congr_deriv (by rw [div_eq_mul_inv])).deriv
    have hd2 : HasDerivAt (fun x : ℝ ↦ c - t / x) (t / u ^ 2) u := ((hasDerivAt_const u c).sub
      ((hasDerivAt_const u t).div (hasDerivAt_id u) hu_pos.ne')).congr_deriv (by simp; ring)
    rw [congrFun (iteratedDeriv_succ (n := 1)) u, iteratedDeriv_one, hev.deriv_eq, hd2.deriv,
      abs_of_pos (by positivity)]
    exact hcurv.trans (div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_left₀ hu_pos.le hu.2 2))
  have h := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_second_deriv
    hab hm hg_cd hM hV hφ_cd hφ_lb
  exact h.trans_eq (by ring)

/-- Derivative of $x \mapsto x^p / (a x + b)^k$ on $(0, \infty)$ away from zeros of $a x + b$. -/
theorem hasDerivAt_rpow_div_linear_pow {u p a b : ℝ} (hu : 0 < u) (hd : a * u + b ≠ 0)
    (k : ℕ) :
    HasDerivAt (fun x : ℝ ↦ x ^ p / (a * x + b) ^ k)
      (p * u ^ (p - 1) / (a * u + b) ^ k - (k : ℝ) * a * u ^ p / (a * u + b) ^ (k + 1)) u := by
  refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).fun_div
    ((by simpa using ((hasDerivAt_id u).const_mul a).add_const b :
      HasDerivAt (fun x : ℝ ↦ a * x + b) a u).fun_pow k) (pow_ne_zero k hd)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp [pow_ne_zero (k + 1) hd, pow_ne_zero (k + 2) hd, hd]; ring

/-- Real derivative of `oscPhase t c` at $u > 0$. -/
theorem hasDerivAt_oscPhase {u t c : ℝ} (hu : 0 < u) :
    HasDerivAt (oscPhase t c) (Complex.I * ((c - t / u : ℝ) : ℂ) * oscPhase t c u) u := by
  have hφ : HasDerivAt (fun x : ℝ ↦ c * x - t * Real.log x) (c - t / u) u :=
    ((by simpa using (hasDerivAt_id u).const_mul c : HasDerivAt (fun x : ℝ ↦ c * x) c u).fun_sub
      ((Real.hasDerivAt_log hu.ne').const_mul t)).congr_deriv (by rw [div_eq_mul_inv])
  exact (hφ.ofReal_comp.const_mul Complex.I).cexp.congr_deriv (by dsimp [oscPhase]; ring)

/-- Unit modulus of `oscPhase t c u`. -/
theorem norm_oscPhase (t c u : ℝ) : ‖oscPhase t c u‖ = 1 := by
  dsimp [oscPhase]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Integrability of $(f(u) : \mathbb{C}) \cdot \mathrm{oscPhase}\,t\,c\,u$ on positive sets. -/
theorem integrableOn_ofReal_mul_oscPhase {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ)) {f : ℝ → ℝ} (hf : IntegrableOn f s) (t c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (f u : ℂ) * oscPhase t c u) s := by
  have hexp : ContinuousOn (oscPhase t c) s := Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul fun u hu ↦
        (Real.continuousAt_log (hs_pos hu).ne').continuousWithinAt))))
  refine hf.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    hf.aestronglyMeasurable).mul (hexp.aestronglyMeasurable hs)) ?_
  filter_upwards with u; rw [norm_mul, Complex.norm_real, norm_oscPhase, mul_one]

/-- Norm bound for integrals of $(f(u) : \mathbb{C}) \cdot \mathrm{oscPhase}\,t\,c\,u$. -/
theorem norm_integral_ofReal_mul_oscPhase_le {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (t c : ℝ) : ‖∫ u in s, (f u : ℂ) * oscPhase t c u‖ ≤ ∫ u in s, |f u| :=
  (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun hs fun _ _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_oscPhase, mul_one])

/-- Norm identity `‖I * (x : ℂ) * oscPhase t c u‖ = |x|`. -/
theorem norm_I_mul_ofReal_mul_oscPhase (x t c u : ℝ) :
    ‖Complex.I * (x : ℂ) * oscPhase t c u‖ = |x| := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_oscPhase, mul_one]

/-- General integration by parts against `oscPhase` on `(0, B]`. -/
theorem ibp_oscPhase_Ioc {B : ℝ} (t c : ℝ) {f f' g : ℝ → ℝ} (hB : 0 < B)
    (hf : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt f (f' u) u)
    (hg_eq : ∀ u ∈ Ioo (0 : ℝ) B, f u * (t / u - c) = g u)
    (hf' : IntegrableOn f' (Ioc (0 : ℝ) B)) (hg : IntegrableOn g (Ioc (0 : ℝ) B))
    (hf0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) (hfB : Tendsto f (𝓝[<] B) (𝓝 (f B))) :
    ∫ u in Ioc (0 : ℝ) B, (g u : ℂ) * oscPhase t c u =
      Complex.I * (f B : ℂ) * oscPhase t c B -
        Complex.I * ∫ u in Ioc (0 : ℝ) B, (f' u : ℂ) * oscPhase t c u := by
  let W : ℝ → ℂ := fun u ↦ Complex.I * (f u : ℂ) * oscPhase t c u
  let W' : ℝ → ℂ := fun u ↦ Complex.I * ((f' u : ℂ) * oscPhase t c u) + (g u : ℂ) * oscPhase t c u
  have h1 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1) hf' t c
  have h2 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1) hg t c
  have hW_deriv : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt W (W' u) u := fun u hu ↦ by
    refine (((hf u hu).ofReal_comp.const_mul Complex.I).mul
      (hasDerivAt_oscPhase hu.1)).congr_deriv ?_
    have hcancel : (f u : ℂ) * (-(c - t / u : ℝ) : ℂ) = (g u : ℂ) := by
      exact_mod_cast (by rw [neg_sub]; exact hg_eq u hu : f u * -(c - t / u) = g u)
    dsimp [W']; rw [← hcancel]
    linear_combination Complex.I_sq * ((f u : ℂ) * ((c - t / u : ℝ) : ℂ) * oscPhase t c u)
  have ht0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (by simpa using hf0.abs : Tendsto (fun u : ℝ ↦ |f u|) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr
      fun u ↦ (norm_I_mul_ofReal_mul_oscPhase (f u) t c u).symm
  have htB : Tendsto W (𝓝[<] B) (𝓝 (W B)) :=
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hfB)).mul
      ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.mul (Real.continuousAt_log hB.ne')))))).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hB hW_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr ((h1.const_mul Complex.I).add h2))
    ht0 htB
  rw [intervalIntegral.integral_of_le hB.le, sub_zero] at hftc; dsimp only [W'] at hftc
  rw [integral_add (h1.const_mul Complex.I) h2, integral_const_mul] at hftc
  exact eq_sub_of_add_eq' hftc

/-- General integration by parts against `oscPhase` on `(B, ∞)`. -/
theorem ibp_oscPhase_Ioi {B : ℝ} (t c : ℝ) {f f' g : ℝ → ℝ} (hB : 0 < B)
    (hf : ∀ u ∈ Ici B, HasDerivAt f (f' u) u) (hg_eq : ∀ u ∈ Ici B, f u * (c - t / u) = g u)
    (hf' : IntegrableOn f' (Ioi B)) (hg : IntegrableOn g (Ioi B)) (hf_top : Tendsto f atTop (𝓝 0)) :
    ∫ u in Ioi B, (g u : ℂ) * oscPhase t c u =
      Complex.I * (f B : ℂ) * oscPhase t c B +
        Complex.I * ∫ u in Ioi B, (f' u : ℂ) * oscPhase t c u := by
  let W : ℝ → ℂ := fun u ↦ -Complex.I * (f u : ℂ) * oscPhase t c u
  let W' : ℝ → ℂ := fun u ↦ -Complex.I * ((f' u : ℂ) * oscPhase t c u) + (g u : ℂ) * oscPhase t c u
  have h1 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hf' t c
  have h2 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hg t c
  have hW_deriv : ∀ u ∈ Ici B, HasDerivAt W (W' u) u := fun u hu ↦ by
    refine (((hf u hu).ofReal_comp.const_mul (-Complex.I)).mul
      (hasDerivAt_oscPhase (hB.trans_le hu))).congr_deriv ?_
    have hcancel : (f u : ℂ) * ((c - t / u : ℝ) : ℂ) = (g u : ℂ) := by exact_mod_cast hg_eq u hu
    dsimp [W']; rw [← hcancel]
    linear_combination -Complex.I_sq * ((f u : ℂ) * ((c - t / u : ℝ) : ℂ) * oscPhase t c u)
  have hW_top : Tendsto W atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (by simpa using hf_top.abs : Tendsto (fun u : ℝ ↦ |f u|) atTop (𝓝 0)).congr fun u ↦ by
      dsimp [W]; rw [neg_mul, neg_mul, norm_neg, norm_I_mul_ofReal_mul_oscPhase]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hW_deriv ((h1.const_mul (-Complex.I)).add h2)
    hW_top
  dsimp only [W, W'] at hftc
  rw [integral_add (h1.const_mul (-Complex.I)) h2, integral_const_mul] at hftc
  linear_combination hftc

/-- Closed form $\int_0^B u^p\,du = B^{p+1} / (p + 1)$ for $B > 0$ and $p > -1$. -/
theorem integral_Ioc_rpow_eq {B p : ℝ} (hB : 0 < B) (hp : -1 < p) :
    ∫ u in Ioc (0 : ℝ) B, u ^ p = B ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hB.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

/-- Pointwise bound on the first-IBP remainder integrand over `(0, B]`. -/
theorem abs_ibp_h'_le {σ t c d u : ℝ} (hσ1 : σ < 1) (hd : 0 < d) (hu : 0 ≤ u)
    (hdu : d ≤ t - c * u) :
    |(1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2| ≤
      ((1 - σ) / d) * u ^ (-σ) + (|c| / d ^ 2) * u ^ (1 - σ) := by
  have hdu_pos : 0 < t - c * u := hd.trans_le hdu
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - σ),
      abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_pos hdu_pos]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_left (by positivity) hd hdu
  · rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_pos (pow_pos hdu_pos 2)]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_left (by positivity)
      (pow_pos hd 2) (pow_le_pow_left₀ hd.le hdu 2)

/-- First-derivative integration by parts on `(0, B]` for `u ^ (-σ) * oscPhase t c u`. -/
theorem ibp_rpow_exp_Ioc (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hden : ∀ u ∈ Icc (0 : ℝ) B, 0 < t - c * u) :
    let h : ℝ → ℝ := fun u ↦ u ^ (1 - σ) / (t - c * u)
    let h' : ℝ → ℝ := fun u ↦ (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2
    IntegrableOn h' (Ioc (0 : ℝ) B) ∧
      ∫ u in Ioc (0 : ℝ) B, ((u ^ (-σ) : ℝ) : ℂ) * oscPhase t c u =
        Complex.I * (h B : ℂ) * oscPhase t c B -
          Complex.I * ∫ u in Ioc (0 : ℝ) B, (h' u : ℂ) * oscPhase t c u := by
  intro h h'
  let d : ℝ := min t (t - c * B); have hd_pos : 0 < d := lt_min ht (hden B ⟨hB.le, le_rfl⟩)
  have hden_ge : ∀ u ∈ Icc (0 : ℝ) B, d ≤ t - c * u := fun u hu ↦
    (le_or_gt c 0).elim (fun _ ↦ (min_le_left _ _).trans (by nlinarith [hu.1]))
      (fun _ ↦ (min_le_right _ _).trans (by nlinarith [hu.2]))
  have hint_h' : IntegrableOn h' (Ioc (0 : ℝ) B) := by
    have hden_c : ContinuousOn (fun u : ℝ ↦ t - c * u) (Ioc (0 : ℝ) B) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    have hh'_c : ContinuousOn h' (Ioc (0 : ℝ) B) :=
      ((continuousOn_const.mul (fun u (hu : u ∈ Ioc (0 : ℝ) B) ↦
        (Real.continuousAt_rpow_const u (-σ) (Or.inl hu.1.ne')).continuousWithinAt)).div hden_c
        fun u hu ↦ (hden u ⟨hu.1.le, hu.2⟩).ne').add
      ((continuousOn_const.mul (fun u (hu : u ∈ Ioc (0 : ℝ) B) ↦
        (Real.continuousAt_rpow_const u (1 - σ) (Or.inl hu.1.ne')).continuousWithinAt)).div
        (hden_c.pow 2) fun u hu ↦ pow_ne_zero 2 (hden u ⟨hu.1.le, hu.2⟩).ne')
    refine ((((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
      (by linarith : -1 < -σ)).1).const_mul ((1 - σ) / d)).add
      (((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
        (by linarith : -1 < 1 - σ)).1).const_mul (|c| / d ^ 2))).mono'
      (hh'_c.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]; exact abs_ibp_h'_le hσ1 hd_pos hu.1.le (hden_ge u ⟨hu.1.le, hu.2⟩)
  refine ⟨hint_h', ibp_oscPhase_Ioc t c hB ?_ ?_ hint_h'
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
      (by linarith : -1 < -σ)).1 ?_ ?_⟩
  · intro u hu
    have hd := hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu.1
      (by linarith [hden u ⟨hu.1.le, hu.2.le⟩] : (-c) * u + t ≠ 0) 1
    rw [show (fun x : ℝ ↦ x ^ (1 - σ) / ((-c) * x + t) ^ 1) = h by
      ext x; dsimp [h]; rw [pow_one]; ring_nf] at hd
    refine hd.congr_deriv ?_; dsimp [h']
    rw [show 1 - σ - 1 = -σ by ring, pow_one, show (-c) * u + t = t - c * u by ring]
    push_cast; ring
  · intro u hu
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; dsimp [h]
    rw [rpow_one_sub hu.1, show t / u - c = (t - c * u) / u by field_simp [hu.1.ne']]
    field_simp [hdu.ne', (by linarith : t - u * c ≠ 0), hu.1.ne']
  · have hr1 : Tendsto (fun u : ℝ ↦ u ^ (1 - σ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - σ)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by linarith : 1 - σ ≠ 0)] at hc
    have hden0 : Tendsto (fun u : ℝ ↦ t - c * u) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : ContinuousAt (fun u : ℝ ↦ t - c * u) 0 :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hdiv := hr1.div hden0 ht.ne'; rwa [zero_div] at hdiv
  · exact ((Real.continuousAt_rpow_const B (1 - σ) (Or.inl hB.ne')).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (hden B ⟨hB.le, le_rfl⟩).ne').tendsto.mono_left nhdsWithin_le_nhds

/-- Direct norm bound on the first-IBP remainder integral over `(0, B]`. -/
theorem norm_ibp_rem_Ioc_le {B σ t c d : ℝ} (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hd : 0 < d) (hden : ∀ u ∈ Icc (0 : ℝ) B, d ≤ t - c * u)
    (hint : IntegrableOn (fun u : ℝ ↦
      (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2) (Ioc (0 : ℝ) B)) :
    ‖∫ u in Ioc (0 : ℝ) B, (((1 - σ) * u ^ (-σ) / (t - c * u) +
        c * u ^ (1 - σ) / (t - c * u) ^ 2 : ℝ) : ℂ) * oscPhase t c u‖ ≤
      B ^ (1 - σ) / d + |c| * B ^ (2 - σ) / ((2 - σ) * d ^ 2) := by
  refine (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioc t c).trans ?_
  have hd1 := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
    (by linarith : -1 < -σ)).1).const_mul ((1 - σ) / d)
  have hd2 := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
    (by linarith : -1 < 1 - σ)).1).const_mul (|c| / d ^ 2)
  refine (setIntegral_mono_on hint.abs (hd1.add hd2) measurableSet_Ioc fun u hu ↦
    abs_ibp_h'_le hσ1 hd hu.1.le (hden u ⟨hu.1.le, hu.2⟩)).trans_eq ?_
  dsimp only [Pi.add_apply]; rw [integral_add hd1 hd2, integral_const_mul, integral_const_mul,
    integral_Ioc_rpow_eq hB (by linarith : -1 < -σ),
    integral_Ioc_rpow_eq hB (by linarith : -1 < 1 - σ),
    show -σ + 1 = 1 - σ by ring, show 1 - σ + 1 = 2 - σ by ring]
  field_simp [(by linarith : (1 - σ : ℝ) ≠ 0), (by linarith : (2 - σ : ℝ) ≠ 0), hd.ne']

/-- Second-IBP bound on the `(0, B]` remainder integral when `c > 0` and `t - c * B > 0`. -/
theorem norm_ibp_second_Ioc_pos (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hc : 0 < c) (hdenB : 0 < t - c * B) :
    let h' : ℝ → ℝ := fun u ↦ (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2
    ‖∫ u in Ioc (0 : ℝ) B, (h' u : ℂ) * oscPhase t c u‖ ≤
      2 * ((1 - σ) * B ^ (1 - σ) / (t - c * B) ^ 2 + c * B ^ (2 - σ) / (t - c * B) ^ 3) := by
  intro h'; have ⟨h1σ, h2σ⟩ : 0 < 1 - σ ∧ 0 < 2 - σ := ⟨by linarith, by linarith⟩
  have hden : ∀ u ∈ Icc (0 : ℝ) B, 0 < t - c * u := fun u hu ↦ by nlinarith [hu.2]
  let q : ℝ → ℝ := fun u ↦
    (1 - σ) * u ^ (1 - σ) / (t - c * u) ^ 2 + c * u ^ (2 - σ) / (t - c * u) ^ 3
  let q' : ℝ → ℝ := fun u ↦
    ((1 - σ) ^ 2 * u ^ (-σ) / (t - c * u) ^ 2 + 2 * c * (1 - σ) * u ^ (1 - σ) / (t - c * u) ^ 3) +
    (c * (2 - σ) * u ^ (1 - σ) / (t - c * u) ^ 3 + 3 * c ^ 2 * u ^ (2 - σ) / (t - c * u) ^ 4)
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) B) := by
    have hd : ContinuousOn (fun u : ℝ ↦ t - c * u) (Icc (0 : ℝ) B) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    exact ((continuousOn_const.mul (Real.continuous_rpow_const h1σ.le).continuousOn).div
      (hd.pow 2) fun u hu ↦ pow_ne_zero 2 (hden u hu).ne').add
      ((continuousOn_const.mul (Real.continuous_rpow_const h2σ.le).continuousOn).div
        (hd.pow 3) fun u hu ↦ pow_ne_zero 3 (hden u hu).ne')
  have hq_deriv : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt q (q' u) u := fun u hu ↦ by
    have hdu : (-c) * u + t ≠ 0 := by linarith [hden u ⟨hu.1.le, hu.2.le⟩]
    rw [← show (fun x : ℝ ↦ (1 - σ) * (x ^ (1 - σ) / ((-c) * x + t) ^ 2) +
        c * (x ^ (2 - σ) / ((-c) * x + t) ^ 3)) = q by ext x; dsimp [q]; ring]
    refine (((hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu.1 hdu 2).const_mul (1 - σ)).add
      ((hasDerivAt_rpow_div_linear_pow (p := 2 - σ) hu.1 hdu 3).const_mul c)).congr_deriv ?_
    dsimp [q']; rw [show 1 - σ - 1 = -σ by ring, show 2 - σ - 1 = 1 - σ by ring,
      show (-c) * u + t = t - c * u by ring]; ring
  have hq'_nn : ∀ u ∈ Ioo (0 : ℝ) B, 0 ≤ q' u := fun u hu ↦ by
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; have := hu.1.le; dsimp [q']; positivity
  have hint_q' := intervalIntegral.integrableOn_deriv_of_nonneg hq_cont hq_deriv hq'_nn
  have hq_t0 : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq0 : q 0 = 0 := by dsimp [q]; rw [Real.zero_rpow h1σ.ne', Real.zero_rpow h2σ.ne']; simp
    simpa [hq0] using (hq_cont 0 ⟨le_rfl, hB.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hB) Ioo_subset_Icc_self))
  have hq_tB : Tendsto q (𝓝[<] B) (𝓝 (q B)) := (hq_cont B ⟨hB.le, le_rfl⟩).mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hB) Ioo_subset_Icc_self))
  have hibp := ibp_oscPhase_Ioc t c hB hq_deriv (fun u hu ↦ by
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; dsimp [q, h']
    rw [rpow_two_sub hu.1, rpow_one_sub hu.1, show t / u - c = (t - c * u) / u by
      field_simp [hu.1.ne']]; field_simp [hdu.ne', hu.1.ne'])
    hint_q' (ibp_rpow_exp_Ioc B σ t c hB hσ0 hσ1 ht hden).1 hq_t0 hq_tB
  have hq'_int : ∫ u in Ioc (0 : ℝ) B, q' u = q B := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hB hq_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr hint_q') hq_t0 hq_tB
    rwa [intervalIntegral.integral_of_le hB.le, sub_zero] at hftc
  have hint_norm : ‖∫ u in Ioc (0 : ℝ) B, (q' u : ℂ) * oscPhase t c u‖ ≤ q B := by
    refine (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioc t c).trans ?_
    rw [← hq'_int, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ abs_of_nonneg (hq'_nn u hu)).le
  rw [hibp]; refine (norm_sub_le _ _).trans ?_
  rw [norm_I_mul_ofReal_mul_oscPhase, abs_of_nonneg (by dsimp [q]; positivity),
    norm_mul, Complex.norm_I, one_mul]; dsimp only [q] at hint_norm ⊢; linarith

/-- First-derivative integration by parts and tail bound on `(B, ∞)` for $u^{-\sigma - 1}$. -/
theorem ibp_rpow_exp_Ioi (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (ht : 0 < t)
    (hc_case : (0 < c ∧ t < c * B) ∨ c < 0) :
    let p : ℝ → ℝ := fun u ↦ u ^ (-σ) / (c * u - t)
    let p' : ℝ → ℝ := fun u ↦ -σ * u ^ (-σ - 1) / (c * u - t) - c * u ^ (-σ) / (c * u - t) ^ 2
    IntegrableOn p' (Ioi B) ∧
      ∫ u in Ioi B, ((u ^ (-σ - 1) : ℝ) : ℂ) * oscPhase t c u =
        Complex.I * (p B : ℂ) * oscPhase t c B +
          Complex.I * ∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u ∧
      ‖∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u‖ ≤ |p B| := by
  intro p p'
  obtain ⟨κ, hκ_pos, hκ_lb⟩ : ∃ κ > 0, ∀ u ∈ Ici B, κ * u ≤ |c * u - t| := by
    rcases hc_case with ⟨hc, hcb⟩ | hc
    · exact ⟨(c * B - t) / B, by positivity, fun u (hu : B ≤ u) ↦ by
        rw [abs_of_pos (by nlinarith), div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith⟩
    · exact ⟨-c, by linarith, fun u (hu : B ≤ u) ↦ by
        rw [abs_of_neg (by nlinarith [hB.trans_le hu])]; linarith⟩
  have hden_ne : ∀ u ∈ Ici B, c * u - t ≠ 0 := fun u hu h0 ↦ by
    have h1 := hκ_lb u hu; rw [h0, abs_zero] at h1; linarith [mul_pos hκ_pos (hB.trans_le hu)]
  have hp_deriv : ∀ u ∈ Ici B, HasDerivAt p (p' u) u := fun u (hu : B ≤ u) ↦ by
    have h := hasDerivAt_rpow_div_linear_pow (p := -σ) (hB.trans_le hu)
      (by simpa [sub_eq_add_neg] using hden_ne u hu) 1
    rw [show (fun x : ℝ ↦ x ^ (-σ) / (c * x + (-t)) ^ 1) = p by
      ext x; dsimp [p]; rw [pow_one, ← sub_eq_add_neg]] at h
    refine h.congr_deriv ?_; dsimp [p']; rw [pow_one, ← sub_eq_add_neg]; push_cast; ring
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun u : ℝ ↦ (1 / κ) / u) (Filter.Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (max B 1)] with u hu
    have hu1 : (1 : ℝ) ≤ u := (le_max_right _ _).trans hu; have hu_pos := zero_lt_one.trans_le hu1
    rw [Real.norm_eq_abs]; dsimp [p]; rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact (div_le_div₀ zero_le_one
      ((Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -σ ≤ 0)).trans_eq (Real.rpow_zero u))
      (mul_pos hκ_pos hu_pos) (hκ_lb u ((le_max_left _ _).trans hu))).trans_eq (by ring)
  have hsign : IntegrableOn p' (Ioi B) ∧ ∫ u in Ioi B, |p' u| = |p B| := by
    rcases hc_case with ⟨hc, hcb⟩ | hc
    · have hnp : ∀ u ∈ Ioi B, p' u ≤ 0 := fun u (hu : B < u) ↦ by
        have hu_pos := hB.trans hu; have hdu : 0 < c * u - t := by nlinarith
        dsimp [p']; rw [neg_mul, neg_div]
        linarith [show 0 ≤ σ * u ^ (-σ - 1) / (c * u - t) by positivity,
          show 0 ≤ c * u ^ (-σ) / (c * u - t) ^ 2 by positivity]
      refine ⟨integrableOn_Ioi_deriv_of_nonpos' hp_deriv hnp hp_tend, ?_⟩
      have heq : ∫ u in Ioi B, |p' u| = -(∫ u in Ioi B, p' u) := by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          abs_of_nonpos (hnp u hu)
      have hB_pos : 0 < c * B - t := by linarith
      rw [heq, integral_Ioi_of_hasDerivAt_of_nonpos' hp_deriv hnp hp_tend, zero_sub, neg_neg,
        abs_of_nonneg (by dsimp [p]; positivity)]
    · have hnn : ∀ u ∈ Ioi B, 0 ≤ p' u := fun u (hu : B < u) ↦ by
        have hu_pos := hB.trans hu; have hdu : c * u - t < 0 := by nlinarith
        dsimp [p']
        linarith [div_nonneg_of_nonpos (by linarith [show 0 ≤ σ * u ^ (-σ - 1) by positivity] :
            -σ * u ^ (-σ - 1) ≤ 0) hdu.le, div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hu_pos.le (-σ)))
          (sq_nonneg (c * u - t))]
      refine ⟨integrableOn_Ioi_deriv_of_nonneg' hp_deriv hnn hp_tend, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ abs_of_nonneg (hnn u hu),
        integral_Ioi_of_hasDerivAt_of_nonneg' hp_deriv hnn hp_tend, zero_sub, abs_of_nonpos]
      dsimp [p]; exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hB.le _) (by nlinarith)
  have hibp := ibp_oscPhase_Ioi t c hB hp_deriv (fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; dsimp [p]
    rw [← rpow_neg_sub_one hu_pos, show c - t / u = (c * u - t) / u by field_simp [hu_pos.ne']]
    field_simp [hden_ne u hu, hu_pos.ne'])
    hsign.1 (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) hB) hp_tend
  exact ⟨hsign.1, hibp,
    (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioi t c).trans hsign.2.le⟩

/-- Second-IBP bound on the `(B, ∞)` remainder integral when `c > 0` and `t < c * B`. -/
theorem norm_ibp_second_Ioi_pos (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hc : 0 < c) (hcb : t < c * B) :
    let p' : ℝ → ℝ := fun u ↦ -σ * u ^ (-σ - 1) / (c * u - t) - c * u ^ (-σ) / (c * u - t) ^ 2
    ‖∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u‖ ≤
      2 * (σ * B ^ (-σ) / (c * B - t) ^ 2 + c * B ^ (1 - σ) / (c * B - t) ^ 3) := by
  intro p'; have h1σ : 0 < 1 - σ := by linarith
  let κ : ℝ := (c * B - t) / B; have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_lb : ∀ u ∈ Ici B, κ * u ≤ c * u - t := fun u (hu : B ≤ u) ↦ by
    dsimp [κ]; rw [div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith
  have hden_pos : ∀ u ∈ Ici B, 0 < c * u - t := fun u hu ↦
    (mul_pos hκ_pos (hB.trans_le hu)).trans_le (hκ_lb u hu)
  let q : ℝ → ℝ := fun u ↦ -(σ * u ^ (-σ) / (c * u - t) ^ 2 + c * u ^ (1 - σ) / (c * u - t) ^ 3)
  let q' : ℝ → ℝ := fun u ↦
    (σ ^ 2 * u ^ (-σ - 1) / (c * u - t) ^ 2 + 2 * c * σ * u ^ (-σ) / (c * u - t) ^ 3) +
      c * u ^ (-σ) * ((2 + σ) * c * u + (1 - σ) * t) / (c * u - t) ^ 4
  have hq_deriv : ∀ u ∈ Ici B, HasDerivAt q (q' u) u := fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; have hdu := hden_pos u hu
    have hd : c * u + (-t) ≠ 0 := by linarith
    rw [← show (fun x : ℝ ↦ -(σ * (x ^ (-σ) / (c * x + (-t)) ^ 2) +
        c * (x ^ (1 - σ) / (c * x + (-t)) ^ 3))) = q by ext x; dsimp [q]; ring]
    refine (((hasDerivAt_rpow_div_linear_pow (p := -σ) hu_pos hd 2).const_mul σ).add
      ((hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu_pos hd 3).const_mul c)).neg.congr_deriv ?_
    dsimp [q']; rw [show 1 - σ - 1 = -σ by ring, ← sub_eq_add_neg, rpow_one_sub hu_pos]
    field_simp [hdu.ne']; ring
  have hq'_nn : ∀ u ∈ Ioi B, 0 ≤ q' u := fun u (hu : B < u) ↦ by
    have hu_pos := hB.trans hu; have hdu := hden_pos u hu.le; dsimp [q']; positivity
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun u : ℝ ↦ (σ / κ ^ 2 + c / κ ^ 3) / u ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    filter_upwards [eventually_ge_atTop (max B 1)] with u hu
    have huB : B ≤ u := (le_max_left _ _).trans hu
    have hu1 : (1 : ℝ) ≤ u := (le_max_right _ _).trans hu; have hu_pos := zero_lt_one.trans_le hu1
    have hku := hκ_lb u huB; have hku_pos := mul_pos hκ_pos hu_pos; have hdu := hden_pos u huB
    rw [Real.norm_eq_abs]; dsimp [q]; rw [abs_neg, abs_of_nonneg (by positivity), add_div]
    have h1 : σ * u ^ (-σ) / (c * u - t) ^ 2 ≤ (σ / κ ^ 2) / u ^ 2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hu1 (by linarith : -σ ≤ 0)).trans_eq (rpow_zero u)) hσ0.le)
        (pow_pos hku_pos 2) (pow_le_pow_left₀ hku_pos.le hku 2)).trans_eq
        (by field_simp [hκ_pos.ne', hu_pos.ne'])
    have h2 : c * u ^ (1 - σ) / (c * u - t) ^ 3 ≤ (c / κ ^ 3) / u ^ 2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hu1 (by linarith : 1 - σ ≤ 1)).trans_eq (rpow_one u)) hc.le)
        (pow_pos hku_pos 3) (pow_le_pow_left₀ hku_pos.le hku 3)).trans_eq
        (by field_simp [hκ_pos.ne', hu_pos.ne'])
    linarith
  have hibp := ibp_oscPhase_Ioi t c hB hq_deriv (fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; have hdu := hden_pos u hu; dsimp [q, p']
    rw [rpow_one_sub hu_pos, ← rpow_neg_sub_one hu_pos,
      show c - t / u = (c * u - t) / u by field_simp [hu_pos.ne']]
    field_simp [hdu.ne', hu_pos.ne']; ring)
    (integrableOn_Ioi_deriv_of_nonneg' hq_deriv hq'_nn hq_tend)
    (ibp_rpow_exp_Ioi B σ t c hB hσ0 ht (Or.inl ⟨hc, hcb⟩)).1 hq_tend
  have hqB_np : q B ≤ 0 := by
    have hB_pos : 0 < c * B - t := by linarith
    dsimp [q]; exact neg_nonpos.mpr (by positivity)
  have hint_norm : ‖∫ u in Ioi B, (q' u : ℂ) * oscPhase t c u‖ ≤ -q B :=
    (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioi t c).trans (by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ abs_of_nonneg (hq'_nn u hu),
        integral_Ioi_of_hasDerivAt_of_nonneg' hq_deriv hq'_nn hq_tend, zero_sub])
  rw [hibp]; refine (norm_add_le _ _).trans ?_
  rw [norm_I_mul_ofReal_mul_oscPhase, abs_of_nonpos hqB_np, norm_mul, Complex.norm_I, one_mul]
  dsimp only [q] at hint_norm ⊢; linarith

end Papers.arxiv_2308_11648
