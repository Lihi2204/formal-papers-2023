module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01865.HigherOrderBohrMollerup
public import Papers.arxiv_2302_01865.BohrMollerupApplications

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Bounds, Non-Vacuity Witnesses, and Source Formalization Notes

Formalizes analytic bounds and derivatives of $\zeta(s, x)$ on $(0, \infty)$, eventual
$0$-concavity, $1$-convexity, and vanishing forward differences of $Q(x)\zeta(s, x)$,
non-vacuity witnesses for Propositions 2–4 and Lemma 2 across both parities and $p \in \{0, 1\}$,
and formalization counterexamples and Paris-sum conversions (`arXiv:2302.01865`).
-/

public section

open Complex Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section HurwitzZetaCalculus

private lemma hurwitzZetaR_mvt_step {s u : ℝ} (hs : 1 < s) (hu : 0 < u) :
    (u + 1) ^ (-s) ≤ (u ^ (1 - s) - (u + 1) ^ (1 - s)) / (s - 1) ∧
      (u ^ (1 - s) - (u + 1) ^ (1 - s)) / (s - 1) ≤ u ^ (-s) := by
  let φ : ℝ → ℝ := fun v ↦ -(v ^ (1 - s)) / (s - 1)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hderiv : ∀ v : ℝ, 0 < v → HasDerivAt φ (v ^ (-s)) v := fun v hv0 ↦ by
    convert (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hv0.ne')).neg.div_const (s - 1)
      using 1
    rw [show (1 - s) - 1 = -s by ring]; field_simp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun v ↦ v ^ (-s))
    (by linarith : u < u + 1)
    (fun v hv ↦ (hderiv v (lt_of_lt_of_le hu hv.1)).continuousAt.continuousWithinAt)
    (fun v hv ↦ hderiv v (lt_trans hu hv.1))
  have hdiff : (φ (u + 1) - φ u) / (u + 1 - u) =
      (u ^ (1 - s) - (u + 1) ^ (1 - s)) / (s - 1) := by dsimp only [φ]; field_simp; ring
  rw [← hdiff, ← hslope]
  exact ⟨Real.rpow_le_rpow_of_nonpos (lt_trans hu hc.1) hc.2.le (by linarith),
    Real.rpow_le_rpow_of_nonpos hu hc.1.le (by linarith)⟩

private lemma telescope_rpow_sub (s x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (((n : ℝ) + x) ^ (1 - s) - (((n + 1 : ℕ) : ℝ) + x) ^ (1 - s)) / (s - 1)) =
      (x ^ (1 - s) - ((N : ℝ) + x) ^ (1 - s)) / (s - 1) := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Integral-comparison bounds for $\zeta(s, x)$ when $s > 1$ and $x > 0$. -/
theorem hurwitzZetaR_bounds {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - s) / (s - 1) ≤ hurwitzZetaR s x ∧
      hurwitzZetaR s x ≤ x ^ (-s) + x ^ (1 - s) / (s - 1) := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + x) ^ (-s))
      atTop (𝓝 (hurwitzZetaR s x)) :=
    (hasSum_hurwitzZetaR hs hx).tendsto_sum_nat.congr fun N ↦
      Finset.sum_congr rfl fun n _ ↦ by rw [one_div, Real.rpow_neg (by positivity)]
  have htend_tail : Tendsto (fun N : ℕ ↦ ((N : ℝ) + x) ^ (1 - s)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hs1).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := x)))).congr fun N ↦ by
      simp only [Function.comp_apply, neg_sub]
  refine ⟨le_of_tendsto_of_tendsto'
    (by simpa using ((tendsto_const_nhds (x := x ^ (1 - s))).sub htend_tail).div_const (s - 1))
    htend fun N ↦ ?_, le_of_tendsto' (htend.comp (tendsto_add_atTop_nat 1)) fun N ↦ ?_⟩
  · rw [← telescope_rpow_sub s x N]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [show ((n + 1 : ℕ) : ℝ) + x = (n : ℝ) + x + 1 by push_cast; ring]
    exact (hurwitzZetaR_mvt_step hs (by positivity : 0 < (n : ℝ) + x)).2
  · rw [Function.comp_apply, Finset.sum_range_succ', Nat.cast_zero, zero_add, add_comm]
    have hstep : (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) + x) ^ (-s)) ≤
        (x ^ (1 - s) - ((N : ℝ) + x) ^ (1 - s)) / (s - 1) := by
      rw [← telescope_rpow_sub s x N]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [show ((n + 1 : ℕ) : ℝ) + x = (n : ℝ) + x + 1 by push_cast; ring]
      exact (hurwitzZetaR_mvt_step hs (by positivity : 0 < (n : ℝ) + x)).1
    have hdiv : (x ^ (1 - s) - ((N : ℝ) + x) ^ (1 - s)) / (s - 1) ≤ x ^ (1 - s) / (s - 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hs1.le
    linarith

/-- Spatial derivative $\frac{\mathrm{d}}{\mathrm{d}x}\zeta(s, x) = -s\,\zeta(s + 1, x)$. -/
theorem hasDerivAt_hurwitzZetaR {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hurwitzZetaR s) (-s * hurwitzZetaR (s + 1) x) x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ ((n : ℝ) + y) ^ (-s)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ -s * ((n : ℝ) + y) ^ (-s - 1)
  let u : ℕ → ℝ := fun n ↦ s * ((n : ℝ) + x / 2) ^ (-s - 1)
  have hu : Summable u := ((hasSum_hurwitzZetaR (by linarith : 1 < s + 1)
    (by linarith : 0 < x / 2)).summable.mul_left s).congr fun n ↦ by
      simp only [u]; rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by positivity), one_div]
  have hg : ∀ n y, y ∈ Ioi (x / 2) → HasDerivAt (g n) (g' n y) y := fun n y hy ↦ by
    have hy0 : 0 < (n : ℝ) + y := by linarith [Set.mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) n]
    have hid : HasDerivAt (fun z : ℝ ↦ (n : ℝ) + z) 1 y := by
      simpa using (hasDerivAt_id y).const_add (n : ℝ)
    convert hid.rpow_const (p := -s) (Or.inl hy0.ne') using 1; dsimp only [g']; ring
  have hg' : ∀ n y, y ∈ Ioi (x / 2) → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hxy : x / 2 < y := Set.mem_Ioi.mp hy
    have hy0 : 0 < (n : ℝ) + y := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < s),
      abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by linarith)
  have hy₀ : x ∈ Ioi (x / 2) := by simp [hx]
  have hg0 : Summable (fun n ↦ g n x) := (hasSum_hurwitzZetaR hs hx).summable.congr fun n ↦ by
    simp only [g]; rw [one_div, ← Real.rpow_neg (by positivity)]
  have htsum :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hy₀ hg0 hy₀
  have hev : (fun y ↦ ∑' n : ℕ, g n y) =ᶠ[𝓝 x] hurwitzZetaR s := by
    filter_upwards [isOpen_Ioi.mem_nhds hy₀] with y hy
    have hy0 : 0 < y := lt_trans (by positivity) (Set.mem_Ioi.mp hy)
    rw [hurwitzZetaR_eq_tsum hs hy0]
    exact tsum_congr fun n ↦ by simp only [g]; rw [one_div, ← Real.rpow_neg (by positivity)]
  have hderiv_val : (∑' n : ℕ, g' n x) = -s * hurwitzZetaR (s + 1) x := by
    rw [hurwitzZetaR_eq_tsum (by linarith : 1 < s + 1) hx, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      simp only [g']; rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by positivity), one_div]
  rw [hderiv_val] at htsum; exact htsum.congr_of_eventuallyEq hev.symm

private lemma differentiableOn_hurwitzZetaR_Ioi {s : ℝ} (hs : 1 < s) :
    DifferentiableOn ℝ (hurwitzZetaR s) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_hurwitzZetaR hs hx).differentiableAt.differentiableWithinAt

/-- Antitonicity ($0$-concavity) of $x \mapsto \zeta(s, x)$ on $(0, \infty)$ for $s > 1$. -/
theorem antitoneOn_hurwitzZetaR {s : ℝ} (hs : 1 < s) : AntitoneOn (hurwitzZetaR s) (Ioi 0) := by
  have hdiff := differentiableOn_hurwitzZetaR_Ioi hs
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_hurwitzZetaR hs hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hurwitzZetaR_pos (by linarith) hx).le

/-- Convexity ($1$-convexity) of $x \mapsto \zeta(s, x)$ on $(0, \infty)$ for $s > 1$. -/
theorem convexOn_hurwitzZetaR {s : ℝ} (hs : 1 < s) : ConvexOn ℝ (Ioi 0) (hurwitzZetaR s) := by
  have hdiff := differentiableOn_hurwitzZetaR_Ioi hs
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff) fun x hx y hy hxy ↦ ?_
  rw [interior_Ioi] at hx hy
  rw [(hasDerivAt_hurwitzZetaR hs hx).deriv, (hasDerivAt_hurwitzZetaR hs hy).deriv]
  exact mul_le_mul_of_nonpos_left (antitoneOn_hurwitzZetaR (by linarith : 1 < s + 1) hx hy hxy)
    (by linarith)

end HurwitzZetaCalculus

section PolyHurwitzAsymptotics

private lemma tendsto_finset_sum_nhds {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) (f : ι → α → M) (a : ι → M)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rpow_add_eq_of_eq {y a b c : ℝ} (hy : 0 < y) (h : a + b = c) :
    y ^ a * y ^ b = y ^ c := by rw [← Real.rpow_add hy, h]

private lemma tendsto_rpow_mul_hurwitzZetaR {s : ℝ} (hs : 1 < s) :
    Tendsto (fun y : ℝ ↦ y ^ (s - 1) * hurwitzZetaR s y) atTop (𝓝 (1 / (s - 1))) := by
  have hlow : ∀ᶠ y : ℝ in atTop, 1 / (s - 1) ≤ y ^ (s - 1) * hurwitzZetaR s y := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [← show y ^ (s - 1) * (y ^ (1 - s) / (s - 1)) = 1 / (s - 1) by
      rw [mul_div_assoc', rpow_add_eq_of_eq hy (c := 0) (by ring), Real.rpow_zero]]
    exact mul_le_mul_of_nonneg_left (hurwitzZetaR_bounds hs hy).1 (by positivity)
  have hhigh : ∀ᶠ y : ℝ in atTop,
      y ^ (s - 1) * hurwitzZetaR s y ≤ y ^ (-1 : ℝ) + 1 / (s - 1) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [← show y ^ (s - 1) * (y ^ (-s) + y ^ (1 - s) / (s - 1)) =
        y ^ (-1 : ℝ) + 1 / (s - 1) by
      rw [mul_add, rpow_add_eq_of_eq hy (c := -1) (by ring), mul_div_assoc',
        rpow_add_eq_of_eq hy (c := 0) (by ring), Real.rpow_zero]]
    exact mul_le_mul_of_nonneg_left (hurwitzZetaR_bounds hs hy).2 (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop zero_lt_one).add_const (1 / (s - 1))) hlow hhigh

private lemma tendsto_rpow_neg_mul_eval_of_natDegree_le {P : Polynomial ℝ} {k : ℕ}
    (hk : P.natDegree ≤ k) :
    Tendsto (fun y : ℝ ↦ y ^ (-(k : ℝ)) * P.eval y) atTop (𝓝 (P.coeff k)) := by
  have hsum : Tendsto (fun y : ℝ ↦ ∑ i ∈ Finset.range k, P.coeff i * y ^ ((i : ℝ) - (k : ℝ)))
      atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range k)]
    exact tendsto_finset_sum_nhds (Finset.range k) _ _ fun i hi ↦ by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop
        (sub_pos.mpr (Nat.cast_lt.mpr (Finset.mem_range.mp hi)))).const_mul (P.coeff i)
  refine (by simpa using hsum.add_const (P.coeff k) :
    Tendsto (fun y : ℝ ↦ (∑ i ∈ Finset.range k, P.coeff i * y ^ ((i : ℝ) - (k : ℝ))) + P.coeff k)
      atTop (𝓝 (P.coeff k))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hk), Finset.mul_sum, Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast y i, mul_left_comm, ← Real.rpow_add hy, sub_eq_add_neg, add_comm]
  · rw [← Real.rpow_natCast y k, mul_left_comm, ← Real.rpow_add hy, neg_add_cancel,
      Real.rpow_zero, mul_one]

private lemma tendsto_poly_eval_asymptotic (Q : Polynomial ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ (-(Q.natDegree : ℝ)) * Q.eval y) atTop (𝓝 Q.leadingCoeff) :=
  tendsto_rpow_neg_mul_eval_of_natDegree_le le_rfl

private lemma tendsto_poly_deriv_asymptotic (Q : Polynomial ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ (1 - (Q.natDegree : ℝ)) * Q.derivative.eval y)
      atTop (𝓝 ((Q.natDegree : ℝ) * Q.leadingCoeff)) := by
  rcases hℓ : Q.natDegree with _ | m
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hℓ; simp
  · have hdeg : Q.derivative.natDegree ≤ m := by
      have := Polynomial.natDegree_derivative_le (p := Q); omega
    have hcoeff : Q.derivative.coeff m = ((m + 1 : ℕ) : ℝ) * Q.leadingCoeff := by
      rw [Polynomial.coeff_derivative, Polynomial.leadingCoeff, hℓ, mul_comm]; push_cast; rfl
    rw [show (1 - ((m + 1 : ℕ) : ℝ)) = -((m : ℕ) : ℝ) by push_cast; ring, ← hcoeff]
    exact tendsto_rpow_neg_mul_eval_of_natDegree_le hdeg

private lemma tendsto_poly_deriv2_asymptotic (Q : Polynomial ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ (2 - (Q.natDegree : ℝ)) * Q.derivative.derivative.eval y)
      atTop (𝓝 ((Q.natDegree : ℝ) * ((Q.natDegree : ℝ) - 1) * Q.leadingCoeff)) := by
  rcases hℓ : Q.natDegree with _ | _ | m
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hℓ; simp
  · have hdeg : Q.derivative.natDegree = 0 := by
      have := Polynomial.natDegree_derivative_le (p := Q); omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    rw [← hc]; simp
  · have hdeg2 : Q.derivative.derivative.natDegree ≤ m := by
      have := Polynomial.natDegree_derivative_le (p := Q)
      have := Polynomial.natDegree_derivative_le (p := Q.derivative); omega
    have hcoeff : Q.derivative.derivative.coeff m =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * Q.leadingCoeff := by
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.leadingCoeff, hℓ]
      push_cast; ring
    rw [show (2 - ((m + 2 : ℕ) : ℝ)) = -((m : ℕ) : ℝ) by push_cast; ring, ← hcoeff]
    exact tendsto_rpow_neg_mul_eval_of_natDegree_le hdeg2

private lemma hasDerivAt_poly_mul_hurwitzZetaR (Q : Polynomial ℝ) {s : ℝ} (hs : 1 < s)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ Q.eval x * hurwitzZetaR s x)
      (Q.derivative.eval y * hurwitzZetaR s y - s * Q.eval y * hurwitzZetaR (s + 1) y) y := by
  convert (Q.hasDerivAt y).mul (hasDerivAt_hurwitzZetaR hs hy) using 1; ring

private lemma hasDerivAt_poly_mul_hurwitzZetaR_deriv (Q : Polynomial ℝ) {s : ℝ} (hs : 1 < s)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun x : ℝ ↦ Q.derivative.eval x * hurwitzZetaR s x -
        s * Q.eval x * hurwitzZetaR (s + 1) x)
      (Q.derivative.derivative.eval y * hurwitzZetaR s y -
        2 * s * Q.derivative.eval y * hurwitzZetaR (s + 1) y +
        s * (s + 1) * Q.eval y * hurwitzZetaR (s + 2) y) y := by
  convert ((Q.derivative.hasDerivAt y).mul (hasDerivAt_hurwitzZetaR hs hy)).sub
    (((Q.hasDerivAt y).const_mul s).mul (hasDerivAt_hurwitzZetaR (by linarith : 1 < s + 1) hy))
    using 1
  rw [show s + 1 + 1 = s + 2 by ring]; ring

private lemma eventually_nonpos_of_rpow_mul_tendsto_neg {f : ℝ → ℝ} {α L : ℝ} (hL : L < 0)
    (hlim : Tendsto (fun y : ℝ ↦ y ^ α * f y) atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Ioi M, f y ≤ 0 := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 0 hL)
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun y hy ↦ ?_⟩
  have hyM : max M₀ 0 < y := Set.mem_Ioi.mp hy
  exact (mul_neg_iff.mp (hM₀ y ((le_max_left M₀ 0).trans hyM.le))).resolve_right
    (fun ⟨h1, _⟩ ↦ not_lt_of_ge h1.le (Real.rpow_pos_of_pos
      (lt_of_le_of_lt (le_max_right M₀ 0) hyM) _)) |>.2.le

private lemma convexOn_Ioi_of_deriv2_nonneg {M : ℝ} {g g' g'' : ℝ → ℝ}
    (hg : ∀ y ∈ Ioi M, HasDerivAt g (g' y) y) (hg' : ∀ y ∈ Ioi M, HasDerivAt g' (g'' y) y)
    (hg'' : ∀ y ∈ Ioi M, 0 ≤ g'' y) : ConvexOn ℝ (Ioi M) g := by
  have hdg : DifferentiableOn ℝ g (Ioi M) :=
    fun y hy ↦ (hg y hy).differentiableAt.differentiableWithinAt
  have hdg' : DifferentiableOn ℝ g' (Ioi M) :=
    fun y hy ↦ (hg' y hy).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn g' (Ioi M) := monotoneOn_of_deriv_nonneg (convex_Ioi M) hdg'.continuousOn
    (by simpa [interior_Ioi] using hdg') fun y hy ↦ by
      rw [interior_Ioi] at hy; rw [(hg' y hy).deriv]; exact hg'' y hy
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi M) hdg.continuousOn
    (by simpa [interior_Ioi] using hdg) fun x hx y hy hxy ↦ ?_
  rw [interior_Ioi] at hx hy; rw [(hg x hx).deriv, (hg y hy).deriv]; exact hm hx hy hxy

/-- Eventual $0$-concavity of $x \mapsto Q(x)\zeta(s, x)$ for $Q$ with positive leading
coefficient and $s > \deg Q + 1$. -/
theorem eventuallyPConcave_zero_poly_mul_hurwitzZetaR {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 1 < s) :
    EventuallyPConcave 0 (fun x : ℝ ↦ Q.eval x * hurwitzZetaR s x) := by
  let ℓ : ℕ := Q.natDegree; have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  let g : ℝ → ℝ := fun x ↦ Q.eval x * hurwitzZetaR s x
  let g' : ℝ → ℝ := fun x ↦
    Q.derivative.eval x * hurwitzZetaR s x - s * Q.eval x * hurwitzZetaR (s + 1) x
  let L : ℝ := Q.leadingCoeff * ((ℓ : ℝ) + 1 - s) / (s - 1)
  have hL_eq : ((ℓ : ℝ) * Q.leadingCoeff) * (1 / (s - 1)) -
      (s * Q.leadingCoeff) * (1 / ((s + 1) - 1)) = L := by
    have : s ≠ 0 := by linarith
    have : s - 1 ≠ 0 := by linarith
    simp only [add_sub_cancel_right]; dsimp only [L]; field_simp; ring
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (s - (ℓ : ℝ)) * g' y) atTop (𝓝 L) := by
    rw [← hL_eq]
    refine (((tendsto_poly_deriv_asymptotic Q).mul (tendsto_rpow_mul_hurwitzZetaR hs1)).sub
      (((tendsto_poly_eval_asymptotic Q).const_mul s).mul
        (tendsto_rpow_mul_hurwitzZetaR (by linarith : 1 < s + 1)))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy; dsimp only [g']
    linear_combination Q.derivative.eval y * hurwitzZetaR s y *
        (rpow_add_eq_of_eq hy (show (1 - (ℓ : ℝ)) + (s - 1) = s - (ℓ : ℝ) by ring)) -
      s * Q.eval y * hurwitzZetaR (s + 1) y *
        (rpow_add_eq_of_eq hy (show -(ℓ : ℝ) + ((s + 1) - 1) = s - (ℓ : ℝ) by ring))
  obtain ⟨M, hM, hg'_nonpos⟩ := eventually_nonpos_of_rpow_mul_tendsto_neg
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQ (by linarith)) (by linarith)) hlim
  rw [eventuallyPConcave_def]; refine ⟨M, hM, (isPConcaveOn_zero_iff (Ioi M) g).mpr ?_⟩
  have hdiff : DifferentiableOn ℝ g (Ioi M) := fun y hy ↦ (hasDerivAt_poly_mul_hurwitzZetaR Q hs1
    (lt_of_le_of_lt hM (Set.mem_Ioi.mp hy))).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi M) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_poly_mul_hurwitzZetaR Q hs1 (lt_of_le_of_lt hM (Set.mem_Ioi.mp hy))).deriv]
  exact hg'_nonpos y hy

/-- Eventual $1$-convexity of $x \mapsto Q(x)\zeta(s, x)$ for $Q$ with positive leading
coefficient and $s > \deg Q + 1$. -/
theorem eventuallyPConvex_one_poly_mul_hurwitzZetaR {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 1 < s) :
    EventuallyPConvex 1 (fun x : ℝ ↦ Q.eval x * hurwitzZetaR s x) := by
  let ℓ : ℕ := Q.natDegree; have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  let g : ℝ → ℝ := fun x ↦ Q.eval x * hurwitzZetaR s x
  let g'' : ℝ → ℝ := fun x ↦ Q.derivative.derivative.eval x * hurwitzZetaR s x -
    2 * s * Q.derivative.eval x * hurwitzZetaR (s + 1) x +
    s * (s + 1) * Q.eval x * hurwitzZetaR (s + 2) x
  let L : ℝ := Q.leadingCoeff * (s - (ℓ : ℝ)) * (s - (ℓ : ℝ) - 1) / (s - 1)
  have hL_pos : 0 < L := by
    have : 0 < s - (ℓ : ℝ) := by linarith
    have : 0 < s - (ℓ : ℝ) - 1 := by linarith
    have : 0 < s - 1 := by linarith
    positivity
  have hL_eq : ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Q.leadingCoeff) * (1 / (s - 1)) -
      (2 * s * ((ℓ : ℝ) * Q.leadingCoeff)) * (1 / ((s + 1) - 1)) +
      (s * (s + 1) * Q.leadingCoeff) * (1 / ((s + 2) - 1)) = L := by
    have : s ≠ 0 := by linarith
    have : s - 1 ≠ 0 := by linarith
    have : s + 1 ≠ 0 := by linarith
    rw [show s + 1 - 1 = s by ring, show s + 2 - 1 = s + 1 by ring]
    dsimp only [L]; field_simp; ring
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (s + 1 - (ℓ : ℝ)) * (-g'' y)) atTop (𝓝 (-L)) := by
    rw [← hL_eq]
    refine ((((tendsto_poly_deriv2_asymptotic Q).mul (tendsto_rpow_mul_hurwitzZetaR hs1)).sub
      (((tendsto_poly_deriv_asymptotic Q).const_mul (2 * s)).mul
        (tendsto_rpow_mul_hurwitzZetaR (by linarith : 1 < s + 1)))).add
      (((tendsto_poly_eval_asymptotic Q).const_mul (s * (s + 1))).mul
        (tendsto_rpow_mul_hurwitzZetaR (by linarith : 1 < s + 2)))).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy; dsimp only [g'']
    linear_combination -(Q.derivative.derivative.eval y * hurwitzZetaR s y *
      (rpow_add_eq_of_eq hy (show (2 - (ℓ : ℝ)) + (s - 1) = s + 1 - (ℓ : ℝ) by ring)) -
      2 * s * Q.derivative.eval y * hurwitzZetaR (s + 1) y *
      (rpow_add_eq_of_eq hy (show (1 - (ℓ : ℝ)) + ((s + 1) - 1) = s + 1 - (ℓ : ℝ) by ring)) +
      s * (s + 1) * Q.eval y * hurwitzZetaR (s + 2) y *
      (rpow_add_eq_of_eq hy (show -(ℓ : ℝ) + ((s + 2) - 1) = s + 1 - (ℓ : ℝ) by ring)))
  obtain ⟨M, hM, hg''_nonpos⟩ :=
    eventually_nonpos_of_rpow_mul_tendsto_neg (neg_neg_of_pos hL_pos) hlim
  rw [eventuallyPConvex_def]
  refine ⟨M, hM, (isPConvexOn_one_iff (convex_Ioi M) g).mpr (convexOn_Ioi_of_deriv2_nonneg
    (fun y hy ↦ hasDerivAt_poly_mul_hurwitzZetaR Q hs1 (lt_of_le_of_lt hM (Set.mem_Ioi.mp hy)))
    (fun y hy ↦
      hasDerivAt_poly_mul_hurwitzZetaR_deriv Q hs1 (lt_of_le_of_lt hM (Set.mem_Ioi.mp hy)))
    (fun y hy ↦ by linarith [hg''_nonpos y hy]))⟩

/-- Vanishing of $\Delta^p(Q(x)\zeta(s, x))(n) \to 0$ as $n \to \infty$ for $p \in \mathbb{N}$
when $s > \deg Q + 1$. -/
theorem tendsto_iterForwardDiff_poly_mul_hurwitzZetaR {Q : Polynomial ℝ} {s : ℝ}
    (hs : (Q.natDegree : ℝ) + 1 < s) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ iterForwardDiff p (fun x : ℝ ↦ Q.eval x * hurwitzZetaR s x) (n : ℝ))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ Q.eval x * hurwitzZetaR s x
  have hg_cont : Tendsto g atTop (𝓝 0) := by
    let ℓ : ℕ := Q.natDegree; have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hpow_lim : Tendsto (fun y : ℝ ↦ y ^ ((ℓ : ℝ) + 1 - s)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < s - ((ℓ : ℝ) + 1))
    refine (by simpa using ((tendsto_poly_eval_asymptotic Q).mul
      (tendsto_rpow_mul_hurwitzZetaR hs1)).mul hpow_lim :
      Tendsto (fun y : ℝ ↦ (y ^ (-(ℓ : ℝ)) * Q.eval y) * (y ^ (s - 1) * hurwitzZetaR s y) *
        y ^ ((ℓ : ℝ) + 1 - s)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hp : y ^ (-(ℓ : ℝ)) * y ^ (s - 1) * y ^ ((ℓ : ℝ) + 1 - s) = 1 := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy,
        show -(ℓ : ℝ) + (s - 1) + ((ℓ : ℝ) + 1 - s) = 0 by ring, Real.rpow_zero]
    dsimp only [g]; linear_combination Q.eval y * hurwitzZetaR s y * hp
  induction p with
  | zero => exact hg_cont.comp tendsto_natCast_atTop_atTop
  | succ p ih =>
    refine (by simpa using (ih.comp (tendsto_add_atTop_nat 1)).sub ih :
      Tendsto (fun n : ℕ ↦ iterForwardDiff p g ((n + 1 : ℕ) : ℝ) -
        iterForwardDiff p g (n : ℝ)) atTop (𝓝 0)).congr fun n ↦ ?_
    rw [iterForwardDiff_succ, forwardDiff_def, Nat.cast_add, Nat.cast_one]

end PolyHurwitzAsymptotics

section NonVacuityWitnesses

private lemma summable_rpow_add_mul_hurwitzZetaR {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + x) ^ a * hurwitzZetaR s ((k : ℝ) + x)) := by
  have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hs1' : 0 < s - 1 := sub_pos.mpr hs1
  let C : ℝ := 1 + 1 / (s - 1)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hbase : Summable (fun k : ℕ ↦ C * ((k : ℝ) ^ (-(s - (a : ℝ) - 1)))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s - (a : ℝ) - 1)).mul_left C |>.congr
      fun k ↦ by rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (by positivity) a)
    (hurwitzZetaR_pos hs1 (by positivity)).le) (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr hbase)
  set u : ℝ := ((k + 1 : ℕ) : ℝ) + x
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hk_one : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hu0 : 0 < u := by linarith
  have hhz : hurwitzZetaR s u ≤ C * u ^ (1 - s) := by
    have hb := (hurwitzZetaR_bounds hs1 hu0).2
    have hp1 : u ^ (-s) ≤ u ^ (1 - s) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hp2 : u ^ (1 - s) / (s - 1) = (1 / (s - 1)) * u ^ (1 - s) := by ring
    dsimp only [C]; linarith
  calc u ^ a * hurwitzZetaR s u ≤ u ^ a * (C * u ^ (1 - s)) :=
        mul_le_mul_of_nonneg_left hhz (pow_nonneg hu0.le a)
    _ = C * u ^ (-(s - (a : ℝ) - 1)) := by
        rw [← Real.rpow_natCast u a, mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring
    _ ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(s - (a : ℝ) - 1)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hk_pos (by dsimp only [u]; linarith) (by linarith)) hC0

private lemma summable_weightedHurwitzPlus_term {s : ℂ} {j : ℕ} (hs : (j : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
  have hs1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum_real : Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) + x) ^ j * hurwitzZetaR s.re (((k + 1 : ℕ) : ℝ) + x)) :=
    (summable_rpow_add_mul_hurwitzZetaR hs (by linarith : 0 < x + 1)).congr fun k ↦ by
      rw [show (k : ℝ) + (x + 1) = ((k + 1 : ℕ) : ℝ) + x by push_cast; ring]
  refine Summable.of_norm_bounded hsum_real fun k ↦ ?_
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
  have hnum : (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j =
      (((((k + 1 : ℕ) : ℝ) + x) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hnum, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hkpos.le j),
    hurwitzZetaReal_eq_tsum hs1 hkpos, hurwitzZetaR_eq_tsum hs1 hkpos]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hkpos.le j)
  have hsum := (hasSum_hurwitzZetaReal hs1 hkpos).summable
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum (fun m ↦ ?_) (hasSum_hurwitzZetaR hs1 hkpos).summable)
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

private lemma weightedHurwitzPlus_re_eq_tsum_add {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 ≤ x) :
    (weightedHurwitzPlus (s : ℂ) a x).re =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x) ^ a * hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + x) := by
  have hsumC := summable_weightedHurwitzPlus_term (s := (s : ℂ)) (by simpa using hs) hx
  rw [weightedHurwitzPlus_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
  exact tsum_congr fun k ↦ by
    have hreal : (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a =
        (((((k + 1 : ℕ) : ℝ) + x) ^ a : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.reCLM_apply, hreal, Complex.re_ofReal_mul, hurwitzZetaR_def]

private lemma lt_of_mem_range_succ {Q : Polynomial ℝ} {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    {a : ℕ} (ha : a ∈ Finset.range (Q.natDegree + 1)) : (a : ℝ) + 2 < s := by
  have : (a : ℝ) ≤ (Q.natDegree : ℝ) :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  linarith

private lemma poly_add_mul_eq_sum {s : ℝ} (Q : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    Q.eval ((k : ℝ) + x) * hurwitzZetaR s ((k : ℝ) + x) =
      ∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * (((k : ℝ) + x) ^ a * hurwitzZetaR s ((k : ℝ) + x)) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma summable_poly_add_mul_hurwitzZetaR {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦ Q.eval ((k : ℝ) + x) * hurwitzZetaR s ((k : ℝ) + x)) := by
  simp_rw [poly_add_mul_eq_sum (s := s) Q]
  exact summable_sum fun a ha ↦
    (summable_rpow_add_mul_hurwitzZetaR (lt_of_mem_range_succ hs ha) hx).mul_left (Q.coeff a)

/-- Series representation of `polyZetaParticular` for $s > \deg Q + 2$ and $x > 0$. -/
theorem polyZetaParticular_eq_sub_tsum {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {x : ℝ} (hx : 0 < x) :
    polyZetaParticular s Q x =
      (∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * (weightedHurwitzPlus (s : ℂ) a 0).re) -
      ∑' k : ℕ, Q.eval ((k : ℝ) + x) * hurwitzZetaR s ((k : ℝ) + x) := by
  have hsum_poly :
      (∑' k : ℕ, Q.eval ((k : ℝ) + x) * hurwitzZetaR s ((k : ℝ) + x)) =
        ∑ a ∈ Finset.range (Q.natDegree + 1),
          Q.coeff a * ∑' k : ℕ, ((k : ℝ) + x) ^ a * hurwitzZetaR s ((k : ℝ) + x) := by
    simp_rw [poly_add_mul_eq_sum (s := s) Q]
    rw [Summable.tsum_finsetSum fun a ha ↦
      (summable_rpow_add_mul_hurwitzZetaR (lt_of_mem_range_succ hs ha) hx).mul_left (Q.coeff a)]
    exact Finset.sum_congr rfl fun a _ ↦ tsum_mul_left
  have hsum_tail :
      (∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * (weightedHurwitzPlus (s : ℂ) a x).re) =
        (∑' k : ℕ, Q.eval ((k : ℝ) + x) * hurwitzZetaR s ((k : ℝ) + x)) -
          Q.eval x * hurwitzZetaR s x := by
    rw [hsum_poly, Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hsa := lt_of_mem_range_succ hs ha
    have hsplit := (summable_rpow_add_mul_hurwitzZetaR hsa hx).tsum_eq_zero_add
    rw [Nat.cast_zero, zero_add, ← weightedHurwitzPlus_re_eq_tsum_add hsa hx.le] at hsplit
    rw [hsplit, mul_add]; ring
  rw [polyZetaParticular_def, hsum_tail]; ring

private lemma isPConvexOn_zero_polyZetaParticular_of_antitone {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {M : ℝ} (hM : 0 ≤ M)
    (hant : AntitoneOn (fun y : ℝ ↦ Q.eval y * hurwitzZetaR s y) (Ioi M)) :
    IsPConvexOn 0 (Ioi M) (polyZetaParticular s Q) := by
  refine (isPConvexOn_zero_iff (Ioi M) (polyZetaParticular s Q)).mpr fun x hx y hy hxy ↦ ?_
  have hx0 : 0 < x := lt_of_le_of_lt hM (Set.mem_Ioi.mp hx)
  have hy0 : 0 < y := lt_of_le_of_lt hM (Set.mem_Ioi.mp hy)
  rw [polyZetaParticular_eq_sub_tsum Q hs hx0, polyZetaParticular_eq_sub_tsum Q hs hy0]
  refine sub_le_sub_left ((summable_poly_add_mul_hurwitzZetaR Q hs hy0).tsum_le_tsum
    (fun k ↦ ?_) (summable_poly_add_mul_hurwitzZetaR Q hs hx0)) _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact hant (by linarith [Set.mem_Ioi.mp hx] : M < (k : ℝ) + x)
    (by linarith [Set.mem_Ioi.mp hy] : M < (k : ℝ) + y) (by linarith)

private lemma isPConcaveOn_one_polyZetaParticular_of_convex {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {M : ℝ} (hM : 0 ≤ M)
    (hconv : ConvexOn ℝ (Ioi M) (fun y : ℝ ↦ Q.eval y * hurwitzZetaR s y)) :
    IsPConcaveOn 1 (Ioi M) (polyZetaParticular s Q) := by
  refine (isPConcaveOn_one_iff (convex_Ioi M) (polyZetaParticular s Q)).mpr
    ⟨convex_Ioi M, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 < x := lt_of_le_of_lt hM (Set.mem_Ioi.mp hx)
  have hy0 : 0 < y := lt_of_le_of_lt hM (Set.mem_Ioi.mp hy)
  have hxy0 : 0 < a * x + b * y := by
    simpa [smul_eq_mul] using lt_of_le_of_lt hM (Set.mem_Ioi.mp ((convex_Ioi M) hx hy ha hb hab))
  let g : ℝ → ℝ := fun z ↦ Q.eval z * hurwitzZetaR s z
  have hsx := (summable_poly_add_mul_hurwitzZetaR Q hs hx0).mul_left a
  have hsy := (summable_poly_add_mul_hurwitzZetaR Q hs hy0).mul_left b
  have htsum_le : (∑' k : ℕ, g ((k : ℝ) + (a * x + b * y))) ≤
      a * (∑' k : ℕ, g ((k : ℝ) + x)) + b * (∑' k : ℕ, g ((k : ℝ) + y)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add hsx hsy]
    refine (summable_poly_add_mul_hurwitzZetaR Q hs hxy0).tsum_le_tsum (fun k ↦ ?_) (hsx.add hsy)
    have harg : (k : ℝ) + (a * x + b * y) = a * ((k : ℝ) + x) + b * ((k : ℝ) + y) := by
      calc (k : ℝ) + (a * x + b * y) = (a + b) * (k : ℝ) + (a * x + b * y) := by rw [hab, one_mul]
        _ = a * ((k : ℝ) + x) + b * ((k : ℝ) + y) := by ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simpa only [g, harg, smul_eq_mul] using hconv.2
      (by linarith [Set.mem_Ioi.mp hx] : M < (k : ℝ) + x)
      (by linarith [Set.mem_Ioi.mp hy] : M < (k : ℝ) + y) ha hb hab
  simp only [smul_eq_mul]
  rw [polyZetaParticular_eq_sub_tsum Q hs hx0, polyZetaParticular_eq_sub_tsum Q hs hy0,
    polyZetaParticular_eq_sub_tsum Q hs hxy0]
  set C₀ : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1),
    Q.coeff j * (weightedHurwitzPlus (s : ℂ) j 0).re
  change a * (C₀ - ∑' k : ℕ, g ((k : ℝ) + x)) + b * (C₀ - ∑' k : ℕ, g ((k : ℝ) + y)) ≤
    C₀ - ∑' k : ℕ, g ((k : ℝ) + (a * x + b * y))
  rw [show a * (C₀ - ∑' k : ℕ, g ((k : ℝ) + x)) + b * (C₀ - ∑' k : ℕ, g ((k : ℝ) + y)) =
    (a + b) * C₀ - (a * (∑' k : ℕ, g ((k : ℝ) + x)) + b * (∑' k : ℕ, g ((k : ℝ) + y))) by ring,
    hab, one_mul]
  linarith

/-- Eventual $0$-convexity of `polyZetaParticular s Q` for $Q$ with positive leading
coefficient and $s > \deg Q + 2$. -/
theorem eventuallyPConvex_zero_polyZetaParticular {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    EventuallyPConvex 0 (polyZetaParticular s Q) := by
  obtain ⟨M, hM, hconc⟩ := (eventuallyPConcave_def 0 _).mp
    (eventuallyPConcave_zero_poly_mul_hurwitzZetaR hQ (by linarith : (Q.natDegree : ℝ) + 1 < s))
  exact (eventuallyPConvex_def 0 _).mpr ⟨M, hM,
    isPConvexOn_zero_polyZetaParticular_of_antitone Q hs hM
    ((isPConcaveOn_zero_iff (Ioi M) _).mp hconc)⟩

/-- Eventual $1$-concavity of `polyZetaParticular s Q` for $Q$ with positive leading
coefficient and $s > \deg Q + 2$. -/
theorem eventuallyPConcave_one_polyZetaParticular {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    EventuallyPConcave 1 (polyZetaParticular s Q) := by
  obtain ⟨M, hM, hconv⟩ := (eventuallyPConvex_def 1 _).mp
    (eventuallyPConvex_one_poly_mul_hurwitzZetaR hQ (by linarith : (Q.natDegree : ℝ) + 1 < s))
  exact (eventuallyPConcave_def 1 _).mpr ⟨M, hM,
    isPConcaveOn_one_polyZetaParticular_of_convex Q hs hM
    ((isPConvexOn_one_iff (convex_Ioi M) _).mp hconv)⟩

/-- Non-vacuity witness for Proposition 4 (`prop:phibohrpolynomial`, $\omega_\ell > 0, p = 1$). -/
theorem exists_eventuallyPConcave_one_poly_hurwitzZeta_solution {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConcave 1 f ∧ ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x :=
  ⟨polyZetaParticular s Q, eventuallyPConcave_one_polyZetaParticular hQ hs,
    fun _ hx ↦ forwardDiff_polyZetaParticular Q hs hx⟩

/-- Non-vacuity witness for Proposition 4 ($p = 0$ parity counterpart, $\omega_\ell > 0$). -/
theorem exists_eventuallyPConvex_zero_poly_hurwitzZeta_solution {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConvex 0 f ∧ ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x :=
  ⟨polyZetaParticular s Q, eventuallyPConvex_zero_polyZetaParticular hQ hs,
    fun _ hx ↦ forwardDiff_polyZetaParticular Q hs hx⟩

private lemma exists_poly_neg_witness {P Q_dual : (ℝ → ℝ) → Prop} (s : ℝ)
    (hneg : ∀ g, Q_dual g → P (-g))
    (hpos : ∀ Q' : Polynomial ℝ, 0 < Q'.leadingCoeff → (Q'.natDegree : ℝ) + 2 < s →
      Q_dual (polyZetaParticular s Q'))
    {Q : Polynomial ℝ} (hQ : Q.leadingCoeff < 0) (hs : (Q.natDegree : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, P f ∧ ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x := by
  have hs' : ((-Q).natDegree : ℝ) + 2 < s := by rwa [Polynomial.natDegree_neg]
  refine ⟨-polyZetaParticular s (-Q),
    hneg _ (hpos (-Q) (by rw [Polynomial.leadingCoeff_neg]; exact neg_pos.mpr hQ) hs'),
    fun x hx ↦ ?_⟩
  change forwardDiff (fun y ↦ -polyZetaParticular s (-Q) y) x = _
  rw [forwardDiff_neg, forwardDiff_polyZetaParticular (-Q) hs' hx, Polynomial.eval_neg]; ring

/-- Non-vacuity witness for Proposition 4 (`prop:phibohrpolynomial`, $\omega_\ell < 0, p = 1$). -/
theorem exists_eventuallyPConvex_one_poly_hurwitzZeta_solution {Q : Polynomial ℝ}
    (hQ : Q.leadingCoeff < 0) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConvex 1 f ∧ ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x :=
  exists_poly_neg_witness s (fun g hg ↦ (eventuallyPConvex_neg_iff 1 g).mpr hg)
    (fun _ hQ' hs' ↦ eventuallyPConcave_one_polyZetaParticular hQ' hs') hQ hs

/-- Non-vacuity witness for Proposition 4 ($p = 0$ parity counterpart, $\omega_\ell < 0$). -/
theorem exists_eventuallyPConcave_zero_poly_hurwitzZeta_solution {Q : Polynomial ℝ}
    (hQ : Q.leadingCoeff < 0) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConcave 0 f ∧ ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x :=
  exists_poly_neg_witness s (fun g hg ↦ (eventuallyPConcave_neg_iff 0 g).mpr hg)
    (fun _ hQ' hs' ↦ eventuallyPConvex_zero_polyZetaParticular hQ' hs') hQ hs

private lemma exists_monomial_witness_of_poly {P : (ℝ → ℝ) → Prop} (ω : ℝ) (a : ℕ) (s : ℝ)
    (h : ∃ f : ℝ → ℝ, P f ∧ ∀ x > 0,
      forwardDiff f x = (Polynomial.monomial a ω).eval x * hurwitzZetaR s x) :
    ∃ f : ℝ → ℝ, P f ∧ ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x := by
  obtain ⟨f, hf, hd⟩ := h; exact ⟨f, hf, fun x hx ↦ by simpa using hd x hx⟩

/-- Non-vacuity witness for Lemma 2 (`lem:phibohr`, $\omega > 0, p = 1$). -/
theorem exists_eventuallyPConcave_one_monomial_hurwitzZeta_solution {ω : ℝ} (hω : 0 < ω)
    {a : ℕ} {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConcave 1 f ∧ ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x :=
  exists_monomial_witness_of_poly ω a s <| exists_eventuallyPConcave_one_poly_hurwitzZeta_solution
    (Q := Polynomial.monomial a ω) (by simpa using hω)
    (by simpa [Polynomial.natDegree_monomial_eq a hω.ne'] using hs)

/-- Non-vacuity witness for Lemma 2 ($p = 0$ parity counterpart, $\omega > 0$). -/
theorem exists_eventuallyPConvex_zero_monomial_hurwitzZeta_solution {ω : ℝ} (hω : 0 < ω)
    {a : ℕ} {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConvex 0 f ∧ ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x :=
  exists_monomial_witness_of_poly ω a s <| exists_eventuallyPConvex_zero_poly_hurwitzZeta_solution
    (Q := Polynomial.monomial a ω) (by simpa using hω)
    (by simpa [Polynomial.natDegree_monomial_eq a hω.ne'] using hs)

/-- Non-vacuity witness for Lemma 2 (`lem:phibohr`, $\omega < 0, p = 1$). -/
theorem exists_eventuallyPConvex_one_monomial_hurwitzZeta_solution {ω : ℝ} (hω : ω < 0)
    {a : ℕ} {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConvex 1 f ∧ ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x :=
  exists_monomial_witness_of_poly ω a s <| exists_eventuallyPConvex_one_poly_hurwitzZeta_solution
    (Q := Polynomial.monomial a ω) (by simpa using hω)
    (by simpa [Polynomial.natDegree_monomial_eq a hω.ne] using hs)

/-- Non-vacuity witness for Lemma 2 ($p = 0$ parity counterpart, $\omega < 0$). -/
theorem exists_eventuallyPConcave_zero_monomial_hurwitzZeta_solution {ω : ℝ} (hω : ω < 0)
    {a : ℕ} {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConcave 0 f ∧ ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x :=
  exists_monomial_witness_of_poly ω a s <| exists_eventuallyPConcave_zero_poly_hurwitzZeta_solution
    (Q := Polynomial.monomial a ω) (by simpa using hω)
    (by simpa [Polynomial.natDegree_monomial_eq a hω.ne] using hs)

/-- Global $1$-concavity of `polyZetaParticular s 1` on $(0, \infty)$ for $s > 2$. -/
theorem isPConcaveOn_one_Ioi_polyZetaParticular_one {s : ℝ} (hs : 2 < s) :
    IsPConcaveOn 1 (Ioi 0) (polyZetaParticular s 1) :=
  isPConcaveOn_one_polyZetaParticular_of_convex 1 (by simp [hs]) le_rfl
    (by simpa using convexOn_hurwitzZetaR (by linarith : 1 < s))

/-- Global $0$-convexity of `polyZetaParticular s 1` on $(0, \infty)$ for $s > 2$. -/
theorem isPConvexOn_zero_Ioi_polyZetaParticular_one {s : ℝ} (hs : 2 < s) :
    IsPConvexOn 0 (Ioi 0) (polyZetaParticular s 1) :=
  isPConvexOn_zero_polyZetaParticular_of_antitone 1 (by simp [hs]) le_rfl
    (by simpa using antitoneOn_hurwitzZetaR (by linarith : 1 < s))

/-- Global $1$-concavity non-vacuity witness for Proposition 3 (`prop:marichalzenaidizetaprop2`). -/
theorem exists_isPConcaveOn_hurwitzZeta_solution {s : ℝ} (hs : 2 < s) :
    ∃ f : ℝ → ℝ, IsPConcaveOn 1 (Ioi 0) f ∧ EventuallyPConcave 1 f ∧
      ∀ x > 0, forwardDiff f x = hurwitzZetaR s x :=
  ⟨polyZetaParticular s 1, isPConcaveOn_one_Ioi_polyZetaParticular_one hs,
    (eventuallyPConcave_def 1 _).mpr ⟨0, le_rfl, isPConcaveOn_one_Ioi_polyZetaParticular_one hs⟩,
    fun x hx ↦ by simpa using forwardDiff_polyZetaParticular (1 : Polynomial ℝ) (by simp [hs]) hx⟩

/-- Non-vacuity witness for Proposition 3 (`prop:marichalzenaidizetaprop2`, $p = 1$). -/
theorem exists_eventuallyPConcave_one_hurwitzZeta_solution {s : ℝ} (hs : 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConcave 1 f ∧ ∀ x > 0, forwardDiff f x = hurwitzZetaR s x :=
  let ⟨f, _, hev, hd⟩ := exists_isPConcaveOn_hurwitzZeta_solution hs; ⟨f, hev, hd⟩

/-- Non-vacuity witness for Proposition 3 ($p = 0$ convex counterpart). -/
theorem exists_eventuallyPConvex_zero_hurwitzZeta_solution {s : ℝ} (hs : 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyPConvex 0 f ∧ ∀ x > 0, forwardDiff f x = hurwitzZetaR s x :=
  ⟨polyZetaParticular s 1,
    (eventuallyPConvex_def 0 _).mpr ⟨0, le_rfl, isPConvexOn_zero_Ioi_polyZetaParticular_one hs⟩,
    fun x hx ↦ by simpa using forwardDiff_polyZetaParticular (1 : Polynomial ℝ) (by simp [hs]) hx⟩

/-- Non-vacuity witness for Proposition 2 (`prop:marichalzenaidizetaprop`). -/
theorem exists_eventuallyMonotone_hurwitzZeta_solution {s : ℝ} (hs : 2 < s) :
    ∃ f : ℝ → ℝ, EventuallyMonotone f ∧ ∀ x > 0, forwardDiff f x = hurwitzZetaR s x :=
  let ⟨f, hc, hd⟩ := exists_eventuallyPConvex_zero_hurwitzZeta_solution hs
  ⟨f, (eventuallyMonotone_def f).mpr (Or.inl hc), hd⟩

end NonVacuityWitnesses

section SourceCounterexamplesAndParisSums

private lemma exists_nat_poly_pos_at {Q : Polynomial ℝ} (hQ : 0 < Q.leadingCoeff) (M : ℝ) :
    ∃ N : ℕ, M < (N : ℝ) ∧ 0 < Q.eval (N : ℝ) := by
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp ((tendsto_order.1 (tendsto_poly_eval_asymptotic Q)).1 0 hQ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max M M₀) 0)
  have hN0 : (0 : ℝ) < (N : ℝ) := (le_max_right _ 0).trans_lt hN
  have hprod := hM₀ (N : ℝ) ((le_max_of_le_left (le_max_right M M₀)).trans_lt hN).le
  exact ⟨N, (le_max_of_le_left (le_max_left M M₀)).trans_lt hN,
    (mul_pos_iff.mp hprod).resolve_right
      (fun ⟨h1, _⟩ ↦ not_lt_of_ge h1.le (Real.rpow_pos_of_pos hN0 _)) |>.2⟩

/-- Non-existence of eventually $0$-concave solutions to $\Delta f(x) = Q(x)\zeta(s, x)$ for
$\omega_\ell > 0$ and $s > 1$. -/
theorem not_exists_eventuallyPConcave_zero_poly_hurwitzZeta {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : 1 < s) :
    ¬ ∃ f : ℝ → ℝ, EventuallyPConcave 0 f ∧
      ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x := by
  rintro ⟨f, hconc, hdiff⟩
  obtain ⟨M, hM, hconc⟩ := (eventuallyPConcave_def 0 f).mp hconc
  obtain ⟨N, hNM, hQN⟩ := exists_nat_poly_pos_at hQ M
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt hM hNM
  have hle := (isPConcaveOn_zero_iff (Ioi M) f).mp hconc (show (N : ℝ) ∈ Set.Ioi M from hNM)
    (show (N : ℝ) + 1 ∈ Set.Ioi M by rw [Set.mem_Ioi]; linarith) (by linarith)
  have hdf := hdiff (N : ℝ) hN0; rw [forwardDiff_def] at hdf
  linarith [mul_pos hQN (hurwitzZetaR_pos hs hN0)]

/-- Non-existence of eventually $0$-convex solutions to $\Delta f(x) = Q(x)\zeta(s, x)$ for
$\omega_\ell < 0$ and $s > 1$. -/
theorem not_exists_eventuallyPConvex_zero_poly_hurwitzZeta_neg {Q : Polynomial ℝ}
    (hQ : Q.leadingCoeff < 0) {s : ℝ} (hs : 1 < s) :
    ¬ ∃ f : ℝ → ℝ, EventuallyPConvex 0 f ∧
      ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x := by
  rintro ⟨f, hconv, hdiff⟩
  have hQ' : 0 < (-Q).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; exact neg_pos.mpr hQ
  refine not_exists_eventuallyPConcave_zero_poly_hurwitzZeta hQ' hs
    ⟨-f, (eventuallyPConcave_neg_iff 0 f).mpr hconv, fun x hx ↦ ?_⟩
  change forwardDiff (fun y ↦ -f y) x = _
  rw [forwardDiff_neg, hdiff x hx, Polynomial.eval_neg, neg_mul]

/-- Non-existence of eventually $0$-concave solutions to $\Delta f(x) = \zeta(s, x)$ for $s > 1$. -/
theorem not_exists_eventuallyPConcave_zero_hurwitzZeta {s : ℝ} (hs : 1 < s) :
    ¬ ∃ f : ℝ → ℝ, EventuallyPConcave 0 f ∧ ∀ x > 0, forwardDiff f x = hurwitzZetaR s x := by
  rintro ⟨f, hconc, hdiff⟩
  exact not_exists_eventuallyPConcave_zero_poly_hurwitzZeta (Q := 1) (by simp) hs
    ⟨f, hconc, fun x hx ↦ by simpa using hdiff x hx⟩

/-- Eventual $0$-concavity of $x \mapsto \omega x^a \zeta(s, x)$ for $\omega > 0$, $s > a + 2$. -/
theorem eventuallyPConcave_zero_monomial_mul_hurwitzZetaR {ω : ℝ} (hω : 0 < ω) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    EventuallyPConcave 0 (fun x : ℝ ↦ ω * x ^ a * hurwitzZetaR s x) := by
  have hsQ : ((Polynomial.monomial a ω).natDegree : ℝ) + 1 < s := by
    rw [Polynomial.natDegree_monomial_eq a hω.ne']; linarith
  simpa using eventuallyPConcave_zero_poly_mul_hurwitzZetaR
    (Q := Polynomial.monomial a ω) (by simpa using hω) hsQ

private lemma not_eventuallyPConvex_zero_of_eventuallyPConcave_zero {g : ℝ → ℝ}
    (hconc : EventuallyPConcave 0 g) (hpos : ∀ y > 0, 0 < g y)
    (hlim : Tendsto (fun n : ℕ ↦ g (n : ℝ)) atTop (𝓝 0)) :
    ¬ EventuallyPConvex 0 g := by
  intro hconv
  obtain ⟨M₁, hM₁, hconv1⟩ := (eventuallyPConvex_def 0 g).mp hconv
  obtain ⟨M₂, _, hconc2⟩ := (eventuallyPConcave_def 0 g).mp hconc
  obtain ⟨N, hN⟩ := exists_nat_gt (max M₁ M₂)
  have hN1 : M₁ < (N : ℝ) := (le_max_left M₁ M₂).trans_lt hN
  have hN2 : M₂ < (N : ℝ) := (le_max_right M₁ M₂).trans_lt hN
  have hconst : ∀ n : ℕ, N ≤ n → g (n : ℝ) = g (N : ℝ) := fun n hn ↦ by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact le_antisymm ((isPConcaveOn_zero_iff (Ioi M₂) g).mp hconc2 hN2
      (lt_of_lt_of_le hN2 hNn) hNn) ((isPConvexOn_zero_iff (Ioi M₁) g).mp hconv1 hN1
      (lt_of_lt_of_le hN1 hNn) hNn)
  have hg0 : g (N : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (by filter_upwards [eventually_ge_atTop N] with n hn; exact hconst n hn))
  linarith [hpos (N : ℝ) (lt_of_le_of_lt hM₁ hN1)]

/-- Refutation of Section 2 (`Hurwitz.tex`, line 245): $\omega x^a \zeta(s, x)$ is not eventually
$0$-convex for $\omega > 0$ and $s > a + 2$. -/
theorem not_eventuallyPConvex_zero_monomial_mul_hurwitzZetaR {ω : ℝ} (hω : 0 < ω) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) :
    ¬ EventuallyPConvex 0 (fun x : ℝ ↦ ω * x ^ a * hurwitzZetaR s x) := by
  have hs1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hsQ : ((Polynomial.monomial a ω).natDegree : ℝ) + 1 < s := by
    rw [Polynomial.natDegree_monomial_eq a hω.ne']; linarith
  exact not_eventuallyPConvex_zero_of_eventuallyPConcave_zero
    (eventuallyPConcave_zero_monomial_mul_hurwitzZetaR hω hs)
    (fun y hy ↦ mul_pos (mul_pos hω (pow_pos hy a)) (hurwitzZetaR_pos hs1 hy))
    (by simpa [iterForwardDiff_zero] using tendsto_iterForwardDiff_poly_mul_hurwitzZetaR hsQ 0)

/-- Refutation of Section 2 (`Hurwitz.tex`, line 248): $x \zeta(3/2, x)$ is not eventually
$1$-convex. -/
theorem not_eventuallyPConvex_one_X_mul_hurwitzZetaR_three_halves :
    ¬ EventuallyPConvex 1 (fun x : ℝ ↦ x * hurwitzZetaR (3 / 2) x) := by
  let f : ℝ → ℝ := fun x ↦ x * hurwitzZetaR (3 / 2) x
  have hbounds : ∀ m : ℝ, 0 < m → 2 * m ≤ f (m ^ 2) ∧ f (m ^ 2) ≤ 2 * m + 1 / m := fun m hm ↦ by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    have hb := hurwitzZetaR_bounds (by norm_num : (1 : ℝ) < 3 / 2) hm2
    have hp1 : (m ^ 2) ^ (1 - (3 / 2 : ℝ)) = 1 / m := by
      rw [show (1 - (3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
        show m ^ 2 = m ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hm.le]; norm_num
      rw [Real.rpow_neg_one]
    have hp2 : (m ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / m ^ 3 := by
      rw [show m ^ 2 = m ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hm.le]; norm_num
    rw [hp1, hp2] at hb; dsimp only [f]
    refine ⟨?_, ?_⟩
    · rw [show 2 * m = m ^ 2 * ((1 / m) / (3 / 2 - 1)) by field_simp; ring]
      exact mul_le_mul_of_nonneg_left hb.1 hm2.le
    · rw [show 2 * m + 1 / m = m ^ 2 * (1 / m ^ 3 + (1 / m) / (3 / 2 - 1)) by field_simp; ring]
      exact mul_le_mul_of_nonneg_left hb.2 hm2.le
  intro hconv; obtain ⟨M, _, hconv⟩ := (eventuallyPConvex_def 1 f).mp hconv
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 2)
  have hkM : M < (k : ℝ) := (le_max_left M 2).trans_lt hk
  have hk2 : (2 : ℝ) < (k : ℝ) := (le_max_right M 2).trans_lt hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  let x : Fin 3 → ℝ := ![(k : ℝ) ^ 2, 4 * (k : ℝ) ^ 2, 9 * (k : ℝ) ^ 2]
  have hx_sm : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> nlinarith
  have hx_mem : ∀ i : Fin 3, x i ∈ Set.Ioi M := fun i ↦ by
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    fin_cases i <;> rw [Set.mem_Ioi] <;> dsimp [x] <;> nlinarith
  have hdd := (isPConvexOn_def 1 (Ioi M) f).mp hconv |>.2 x hx_sm hx_mem
  rw [dividedDiff_two hx_sm] at hdd
  change 0 ≤ ((f (9 * (k : ℝ) ^ 2) - f (4 * (k : ℝ) ^ 2)) / (9 * (k : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2) -
      (f (4 * (k : ℝ) ^ 2) - f ((k : ℝ) ^ 2)) / (4 * (k : ℝ) ^ 2 - (k : ℝ) ^ 2)) /
    (9 * (k : ℝ) ^ 2 - (k : ℝ) ^ 2) at hdd
  have hnum := (div_nonneg_iff.mp hdd).resolve_right
    (not_and.mpr fun _ hle ↦ not_lt_of_ge hle (by nlinarith : 0 < 9 * (k : ℝ) ^ 2 -
      (k : ℝ) ^ 2)) |>.1
  have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hnum) (by positivity : 0 ≤
    15 * (k : ℝ) ^ 2)
  have hne : (k : ℝ) ≠ 0 := hk0.ne'
  rw [show 4 * (k : ℝ) ^ 2 - (k : ℝ) ^ 2 = 3 * (k : ℝ) ^ 2 by ring,
    show 9 * (k : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2 = 5 * (k : ℝ) ^ 2 by ring] at hmul
  field_simp at hmul
  rw [mul_comm ((k : ℝ) ^ 2) 9] at hmul
  have hb1 := (hbounds (k : ℝ) hk0).2
  have hb2 : 4 * (k : ℝ) ≤ f (4 * (k : ℝ) ^ 2) := by
    simpa only [show (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 by ring,
      show 2 * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring] using (hbounds (2 * (k : ℝ)) (by linarith)).1
  have hb3 : f (9 * (k : ℝ) ^ 2) ≤ 6 * (k : ℝ) + 1 / (3 * (k : ℝ)) := by
    simpa only [show (3 * (k : ℝ)) ^ 2 = 9 * (k : ℝ) ^ 2 by ring,
      show 2 * (3 * (k : ℝ)) = 6 * (k : ℝ) by ring] using (hbounds (3 * (k : ℝ)) (by linarith)).2
  have h6 : 6 / (k : ℝ) < 4 * (k : ℝ) := by rw [div_lt_iff₀ hk0]; nlinarith
  have h28 : 5 * f ((k : ℝ) ^ 2) + 3 * f (9 * (k : ℝ) ^ 2) ≤ 28 * (k : ℝ) + 6 / (k : ℝ) := by
    calc 5 * f ((k : ℝ) ^ 2) + 3 * f (9 * (k : ℝ) ^ 2)
        ≤ 5 * (2 * (k : ℝ) + 1 / (k : ℝ)) + 3 * (6 * (k : ℝ) + 1 / (3 * (k : ℝ))) := by linarith
      _ = 28 * (k : ℝ) + 6 / (k : ℝ) := by field_simp; ring
  linarith

/-- Refutation of $0$-convexity for $Q(x) = 1$ and $s = 2$. -/
theorem not_eventuallyPConvex_zero_one_mul_hurwitzZetaR :
    ¬ EventuallyPConvex 0 (fun x : ℝ ↦ (1 : Polynomial ℝ).eval x * hurwitzZetaR 2 x) := by
  have hs2 : (1 : ℝ) < 2 := by norm_num
  have hconc : EventuallyPConcave 0 (fun x : ℝ ↦ (1 : Polynomial ℝ).eval x * hurwitzZetaR 2 x) :=
    (eventuallyPConcave_def 0 _).mpr ⟨0, le_rfl, (isPConcaveOn_zero_iff (Ioi 0) _).mpr
      fun x hx y hy hxy ↦ by simpa using antitoneOn_hurwitzZetaR hs2 hx hy hxy⟩
  exact not_eventuallyPConvex_zero_of_eventuallyPConcave_zero hconc
    (fun y hy ↦ by simpa using hurwitzZetaR_pos hs2 hy)
    (tendsto_iterForwardDiff_poly_mul_hurwitzZetaR (Q := 1) (by simp) 0)

/-- Refutation of the strict supremum inequality in `eq:Mtest` (`Hurwitz.tex`, line 153). -/
theorem not_iSup_norm_sum_hurwitzZetaReal_lt {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (⨆ s : {s : ℂ // 2 + ε < s.re},
        ‖∑ k ∈ Finset.range n, hurwitzZetaReal s.1 ((k + 1 : ℕ) : ℝ)‖ <
      ∑ k ∈ Finset.range n, hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ)) := by
  intro hlt
  let F : ℂ → ℝ := fun w ↦ ‖∑ k ∈ Finset.range n, hurwitzZetaReal w ((k + 1 : ℕ) : ℝ)‖
  let w₀ : ℂ := ((2 + ε : ℝ) : ℂ)
  have hbdd : BddAbove (Set.range fun s : {s : ℂ // 2 + ε < s.re} ↦ F s.1) :=
    ⟨∑ k ∈ Finset.range n, hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ), by
      rintro _ ⟨s, rfl⟩; exact (norm_sum_hurwitzZetaReal_lt hε hn s.2).le⟩
  have hcont_F : ContinuousAt F w₀ := continuous_norm.continuousAt.comp <|
    tendsto_finset_sum_nhds (Finset.range n) _ _ fun k _ ↦ by
      have hw₀ : w₀ ∈ {w : ℂ | 0 < w.re ∧ w ≠ 1} := ⟨by simp [w₀]; linarith, fun h1 ↦ by
        have hre := congr_arg Complex.re h1; simp [w₀] at hre; linarith⟩
      have heq : (fun w : ℂ ↦ hurwitzZetaReal w ((k + 1 : ℕ) : ℝ)) =
          lerchZeta 0 ((k + 1 : ℕ) : ℝ) := funext fun w ↦ hurwitzZetaReal_def w _
      rw [heq, hurwitzZetaReal_def w₀]
      exact (continuousOn_lerchZeta 0 (Nat.cast_pos.mpr (Nat.succ_pos k))).continuousAt
        (((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds hw₀)
  let seq : ℕ → {s : ℂ // 2 + ε < s.re} := fun m ↦
    ⟨((2 + ε + 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ), by
      rw [Complex.ofReal_re]; linarith [one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m) :
        (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]⟩
  have hseq_lim : Tendsto (fun m : ℕ ↦ (seq m).1) atTop (𝓝 w₀) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hF_le : F w₀ ≤ ⨆ s : {s : ℂ // 2 + ε < s.re}, F s.1 :=
    le_of_tendsto' (hcont_F.tendsto.comp hseq_lim) fun m ↦ le_ciSup hbdd (seq m)
  have hR_le : ∑ k ∈ Finset.range n, hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ) ≤ F w₀ := by
    rw [← show (∑ k ∈ Finset.range n, hurwitzZetaReal w₀ ((k + 1 : ℕ) : ℝ)).re =
        ∑ k ∈ Finset.range n, hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ) from by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hurwitzZetaR_def]]
    exact Complex.re_le_norm _
  linarith

private lemma nat_succ_pow_eq_binomial (k a : ℕ) (x : ℝ) :
    ((k + 1 : ℕ) : ℂ) ^ a =
      ∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) * (-(x : ℂ)) ^ (a - j) *
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j := by
  rw [show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) + x : ℂ) + (-(x : ℂ)) by push_cast; ring,
    add_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma parisSum_general_eq (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} {a : ℕ}
    (hs : (a : ℝ) + 2 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, c k * ((k + 1 : ℕ) : ℂ) ^ a * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) =
      ∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) * (-(x : ℂ)) ^ (a - j) *
        ∑' k : ℕ, c k * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j *
          hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) := by
  have hsum : ∀ j ∈ Finset.range (a + 1), Summable (fun k : ℕ ↦ c k *
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) :=
    fun j hj ↦ by
      have : (j : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      refine Summable.of_norm_bounded (summable_weightedHurwitzPlus_term (by linarith) hx).norm
        fun k ↦ ?_
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hc k))
        (norm_nonneg _)
  have hterm : ∀ k : ℕ, c k * ((k + 1 : ℕ) : ℂ) ^ a *
      hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) =
      ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℂ) * (-(x : ℂ)) ^ (a - j)) *
        (c k * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j *
          hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := fun k ↦ by
    rw [nat_succ_pow_eq_binomial k a x, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j hj ↦ (hsum j hj).mul_left _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left]

/-- Converse binomial expansion (`eq:parissum`, non-alternating) into $\mathcal{Z}_+(s, j, x)$. -/
theorem parisSumPlus_eq_sum_weightedHurwitzPlus {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ a * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℂ) * (-(x : ℂ)) ^ (a - j) * weightedHurwitzPlus s j x := by
  have h := parisSum_general_eq (fun _ ↦ 1) (fun _ ↦ by norm_num) hs hx
  simpa only [one_mul, weightedHurwitzPlus_def] using h

/-- Converse binomial expansion (`eq:parissum`, alternating) into $\mathcal{Z}_-(s, j, x)$. -/
theorem parisSumMinus_eq_sum_weightedHurwitzMinus {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ a *
        hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℂ) * (-(x : ℂ)) ^ (a - j) * weightedHurwitzMinus s j x := by
  have h := parisSum_general_eq (fun k ↦ (-1 : ℂ) ^ (k + 1))
    (fun k ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]) hs hx
  simpa only [weightedHurwitzMinus_def] using h

end SourceCounterexamplesAndParisSums

end Papers.arxiv_2302_01865
