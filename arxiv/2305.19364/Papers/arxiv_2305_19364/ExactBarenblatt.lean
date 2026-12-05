module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19364.AlphaZeroSolutions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact Solutions for $\alpha = n\beta \ne 0$, $k$-Barenblatt Profiles, and Type II Blow-Up

Explicit radial and self-similar evolution solutions from Sections 3 and 4 of `arXiv:2305.19364`
when $\alpha = n\beta \ne 0$ ($2 \le k \le n$):

1. **Separable ODE reduction**: for $\alpha = n\beta$,
   integrating $r^{n-1}(\alpha v + \beta r v') = \beta(r^n v)'$ yields
   $c_{n,k} r^{n-k} (v'(r))^k = -\beta r^n v(r)$.
2. **Exact radial branches**: the global increasing branch
   $v_+(r) = (a^{\frac{k-1}{k}} + \gamma r^2)^{\frac{k}{k-1}}$ for $\alpha < 0$, and the compactly
   supported Barenblatt branch $v_-(r) = (C - \gamma r^2)_+^{\frac{k}{k-1}}$ on $[0, r^*)$.
3. **$k$-Barenblatt Type I self-similar solution**:
   $U_C(t, x) = t^{-\alpha}(C - \gamma (\|x\|/t^\beta)^2)_+^{\frac{k}{k-1}}$, expanding support
   $\overline{B(0, R_C t^\beta)}$, classical PDE satisfaction on the open positivity cone for odd
   $k \ge 3$, positive conserved mass $M = \int_{\mathbb{R}^n} V_C(\xi)\,d\xi$, and Dirac delta
   initial limit $\lim_{t \downarrow 0} \int_{\mathbb{R}^n} U_C(t, x)\varphi(x)\,dx = M \varphi(0)$.
4. **Type II finite-time blow-up solutions**: compactly supported shrinking-cone
   blow-up solutions for even $k \ge 2$ and global everywhere-blowing-up solutions for odd
   $k \ge 3$, together with the source erratum witness at lines 485–486.

## Main declarations

* `Papers.arxiv_2305_19364.radial_ode_separable_of_alpha_eq_n_mul_beta`
* `Papers.arxiv_2305_19364.exactRadialCoeff`,
  `Papers.arxiv_2305_19364.exactRadialCutoffRadius`,
  `Papers.arxiv_2305_19364.exactRadialPlus`,
  `Papers.arxiv_2305_19364.exactRadialMinus`,
  `Papers.arxiv_2305_19364.barenblattRadialProfile`
* `Papers.arxiv_2305_19364.barenblattAlpha`,
  `Papers.arxiv_2305_19364.barenblattBeta`,
  `Papers.arxiv_2305_19364.barenblattGamma`,
  `Papers.arxiv_2305_19364.kBarenblattProfile`,
  `Papers.arxiv_2305_19364.kBarenblattSolution`
* `Papers.arxiv_2305_19364.kBarenblattSolution_support`,
  `Papers.arxiv_2305_19364.kBarenblattSolution_on_expanding_cone`,
  `Papers.arxiv_2305_19364.kBarenblattSolution_mass_conserved`,
  `Papers.arxiv_2305_19364.kBarenblattSolution_tendsto_dirac`
* `Papers.arxiv_2305_19364.typeIIEvenBlowupSolution`,
  `Papers.arxiv_2305_19364.typeIIOddBlowupSolution`,
  `Papers.arxiv_2305_19364.typeIIEvenBlowupSolution_on_shrinking_cone_and_blowsUp`,
  `Papers.arxiv_2305_19364.typeIIOddBlowupSolution_isSolution_and_blowsUp`,
  `Papers.arxiv_2305_19364.typeII_printed_exponent_discrepancy`

## Source correspondence

* Section 3 (`k-Hessian_similarity_solutions.tex`, lines 395–466): ,
  , , and Dirac delta initial limit.
* Section 4 (`k-Hessian_similarity_solutions.tex`, lines 468–489):  and explicit
  Type II blow-up solutions for even and odd $k$.

## Formalization Notes

* Section 4, lines 485–486 of `arXiv:2305.19364v1`: the inner constant in both Type II blow-up
  formulas is printed as $a^{\frac{k}{k-1}}$ instead of $a^{\frac{k-1}{k}}$ (cf. Section 3,
  line 448 $C = a^{\frac{k-1}{k}}$), which gives $u(0, 0) = T^\alpha a^{(\frac{k}{k-1})^2}$
  rather than $T^\alpha a$ whenever $a > 0$, $a \ne 1$, and $k \ge 2$. Verified in
  `typeII_printed_exponent_discrepancy`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_19364

private lemma cast_k_pos {k : ℕ} (hk2 : 2 ≤ k) :
    (1 : ℝ) < (k : ℝ) ∧ 0 < (k : ℝ) - 1 ∧ 0 < (k : ℝ) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  exact ⟨hk_gt1, by linarith, by linarith⟩

/-! ### 1. Separable ODE Reduction for $\alpha = n\beta$ -/

/-- Separable first-order reduction: for
$1 \le k \le n$ and $\alpha = n\beta$, any classical radial profile solution $v$ on $[0, R_0)$
with $v(0) = a$ and $v'(0) = 0$ satisfies $c_{n,k} r^{n-k} (v'(r))^k = -\beta r^n v(r)$ for all
$r \in (0, R_0)$. -/
theorem radial_ode_separable_of_alpha_eq_n_mul_beta {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (hα : α = (n : ℝ) * β) {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R₀ v) :
    ∀ r ∈ Set.Ioo 0 R₀,
      hessianRadialConst n k * r ^ (n - k) * (deriv v r) ^ k = -β * r ^ n * v r := by
  obtain ⟨hR₀, hv_cont, hv_cd, hv0, hv_d0, _, hv_ode⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  let G : ℝ → ℝ := fun s ↦
    hessianRadialConst n k * (s ^ (n - k) * (deriv v s) ^ k) + β * s ^ n * v s
  have hG_diff : ∀ s ∈ Set.Ioo 0 R₀, HasDerivAt G 0 s := fun s hs ↦ by
    have hv_at : ContDiffAt ℝ 2 v s := hv_cd.contDiffAt (Ioo_mem_nhds hs.1 hs.2)
    have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
      (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd_flux : HasDerivAt (fun u ↦ u ^ (n - k) * (deriv v u) ^ k)
        (deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s) s :=
      ((differentiableAt_pow (n - k)).mul
        ((hdv_cd.differentiableAt one_ne_zero).pow k)).hasDerivAt
    have hd_sn : HasDerivAt (fun u : ℝ ↦ β * u ^ n) (β * ((n : ℝ) * s ^ (n - 1))) s := by
      simpa using (hasDerivAt_pow n s).const_mul β
    refine ((hd_flux.const_mul (hessianRadialConst n k)).add
      (hd_sn.mul (hv_at.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv ?_
    have hs_pow_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs.1.ne'
    have hsn_eq : s ^ n = s ^ (n - 1) * s := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hmul := congrArg (fun x : ℝ ↦ s ^ (n - 1) * x) (hv_ode s hs)
    rw [mul_zero] at hmul
    have h1 : s ^ (n - 1) * (hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
        deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s) =
        hessianRadialConst n k * deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s := by
      field_simp [hs_pow_ne]
    calc hessianRadialConst n k * deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s +
          (β * ((n : ℝ) * s ^ (n - 1)) * v s + β * s ^ n * deriv v s)
        = hessianRadialConst n k * deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s +
            s ^ (n - 1) * (α * v s + β * s * deriv v s) := by rw [hα, hsn_eq]; ring
      _ = s ^ (n - 1) * (hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
            deriv (fun u ↦ u ^ (n - k) * (deriv v u) ^ k) s +
          α * v s + β * s * deriv v s) := by rw [← h1]; ring
      _ = 0 := hmul
  have hG_const : ∀ s ∈ Set.Ioo 0 R₀, ∀ t ∈ Set.Ioo 0 R₀, G s = G t := fun s hs t ht ↦ by
    have hdiff_on : DifferentiableOn ℝ G (Set.Ioo 0 R₀) :=
      fun u hu ↦ (hG_diff u hu).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn G (Set.Ioo 0 R₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 R₀) hdiff_on.continuousOn
        (by simpa [interior_Ioo] using hdiff_on)
        (fun u hu ↦ by rw [(hG_diff u (by simpa [interior_Ioo] using hu)).deriv])
    have hanti : AntitoneOn G (Set.Ioo 0 R₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo 0 R₀) hdiff_on.continuousOn
        (by simpa [interior_Ioo] using hdiff_on)
        (fun u hu ↦ by rw [(hG_diff u (by simpa [interior_Ioo] using hu)).deriv])
    rcases le_total s t with hst | hts
    · exact le_antisymm (hmono hs ht hst) (hanti hs ht hst)
    · exact le_antisymm (hanti ht hs hts) (hmono ht hs hts)
  intro r hr
  have hGr0 : G r = 0 := by
    by_contra hG_ne
    set c0 : ℝ := G r
    have hc0_pos : 0 < |c0| := abs_pos.mpr hG_ne
    have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 a) := by
      refine (hv0 ▸ (hv_cont 0 ⟨le_rfl, hR₀⟩).tendsto).mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with s hs1 hs2 using ⟨hs1.le, hs2⟩
    have hsn_lim : Tendsto (fun s : ℝ ↦ β * s ^ n * v s) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ β * s ^ n * v s) (𝓝[>] 0) (𝓝 (β * 0 ^ n * a)) :=
        (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow n)).mul hv_lim
      rwa [zero_pow (Nat.ne_of_gt hn1), mul_zero, zero_mul] at h1
    rcases Metric.nhdsWithin_basis_ball.eventually_iff.mp
        (((continuous_abs.tendsto 0).comp hsn_lim).eventually
          (gt_mem_nhds (by rw [abs_zero]; exact half_pos hc0_pos))) with ⟨δ, hδ_pos, hδ⟩
    have hsl_lim : Tendsto (fun s ↦ |(v s - v 0) / s| ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp hv_d0
      have heq_set : (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 := by
        ext u; simp [lt_iff_le_and_ne, eq_comm]
      rw [heq_set] at hd0
      have h1 := ((continuous_abs.tendsto (0 : ℝ)).comp hd0).pow k
      rw [abs_zero, zero_pow (Nat.ne_of_gt hk1)] at h1
      exact h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun s _ ↦ by
        simp [slope_def_field])
    set B : ℝ := min δ (min 1 R₀)
    have hB_pos : 0 < B := lt_min hδ_pos (lt_min zero_lt_one hR₀)
    rcases ((hsl_lim.eventually (gt_mem_nhds (by positivity :
        0 < |c0| / (2 * hessianRadialConst n k)))).and
      (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB_pos)))).exists with ⟨s, hsl_s, hs_Ioo⟩
    have hs_R₀ : s < R₀ := hs_Ioo.2.trans_le ((min_le_right δ _).trans (min_le_right 1 R₀))
    obtain ⟨u, hu, hslope⟩ := exists_deriv_eq_slope v hs_Ioo.1
      (hv_cont.mono fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hs_R₀⟩)
      ((hv_cd.differentiableOn (by norm_num)).mono fun z hz ↦ ⟨hz.1, hz.2.trans hs_R₀⟩)
    rw [sub_zero] at hslope
    have hu_B : u < B := hu.2.trans hs_Ioo.2
    have hsn_u : |β * u ^ n * v u| < |c0| / 2 :=
      hδ ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hu.1] using
        hu_B.trans_le (min_le_left δ _), hu.1⟩
    have habs : |c0| ≤ hessianRadialConst n k * u ^ (n - k) * |deriv v u| ^ k +
        |β * u ^ n * v u| := by
      calc |c0| = |G u| := by rw [hG_const u ⟨hu.1, hu.2.trans hs_R₀⟩ r hr]
        _ ≤ |hessianRadialConst n k * (u ^ (n - k) * (deriv v u) ^ k)| +
              |β * u ^ n * v u| := abs_add_le _ _
        _ = hessianRadialConst n k * u ^ (n - k) * |deriv v u| ^ k +
              |β * u ^ n * v u| := by
            simp only [abs_mul, abs_pow, abs_of_pos hc_pos, abs_of_pos hu.1, mul_assoc]
    have hu_pow : u ^ (n - k) ≤ 1 :=
      pow_le_one₀ hu.1.le (hu_B.trans_le ((min_le_right δ _).trans (min_le_left 1 R₀))).le
    have h1 : hessianRadialConst n k * u ^ (n - k) * |deriv v u| ^ k ≤
        hessianRadialConst n k * |deriv v u| ^ k := by
      calc hessianRadialConst n k * u ^ (n - k) * |deriv v u| ^ k
          = hessianRadialConst n k * (u ^ (n - k) * |deriv v u| ^ k) := by ring
        _ ≤ hessianRadialConst n k * (1 * |deriv v u| ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hu_pow (pow_nonneg (abs_nonneg _) k)) hc_pos.le
        _ = hessianRadialConst n k * |deriv v u| ^ k := by ring
    have hlow : |c0| / (2 * hessianRadialConst n k) < |deriv v u| ^ k := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    rw [hslope] at hlow; linarith
  dsimp only [G] at hGr0; linarith

/-! ### 2. Exact Radial Profiles for $\alpha = n\beta \ne 0$ -/

/-- Exact profile coefficient
$\gamma_{n,k}(b) = \frac{k - 1}{2k} \bigl(\frac{b}{c_{n,k}}\bigr)^{1/k}$
for $k \ge 2$ and $b > 0$. -/
def exactRadialCoeff (n k : ℕ) (b : ℝ) : ℝ :=
  (((k : ℝ) - 1) / (2 * (k : ℝ))) * (b / hessianRadialConst n k) ^ (1 / (k : ℝ))

/-- Definitional unfolding of `exactRadialCoeff`. -/
theorem exactRadialCoeff_def (n k : ℕ) (b : ℝ) :
    exactRadialCoeff n k b =
      (((k : ℝ) - 1) / (2 * (k : ℝ))) * (b / hessianRadialConst n k) ^ (1 / (k : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `exactRadialCoeff`. -/
@[simp, grind =]
theorem exactRadialCoeff_apply (n k : ℕ) (b : ℝ) :
    exactRadialCoeff n k b =
      (((k : ℝ) - 1) / (2 * (k : ℝ))) * (b / hessianRadialConst n k) ^ (1 / (k : ℝ)) :=
  (rfl)

/-- Positivity of `exactRadialCoeff n k b` for $2 \le k \le n$ and $b > 0$. -/
theorem exactRadialCoeff_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {b : ℝ} (hb : 0 < b) :
    0 < exactRadialCoeff n k b := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  exact mul_pos (div_pos hk1_pos (by positivity))
    (Real.rpow_pos_of_pos (div_pos hb (hessianRadialConst_pos (by omega) hkn)) _)

/-- Cutoff radius $r^* = \sqrt{a^{(k-1)/k} / \gamma_{n,k}(b)}$ for the compactly supported
exact radial profile (`lines 434, 446`). -/
def exactRadialCutoffRadius (n k : ℕ) (b a : ℝ) : ℝ :=
  Real.sqrt (a ^ (((k : ℝ) - 1) / (k : ℝ)) / exactRadialCoeff n k b)

/-- Definitional unfolding of `exactRadialCutoffRadius`. -/
theorem exactRadialCutoffRadius_def (n k : ℕ) (b a : ℝ) :
    exactRadialCutoffRadius n k b a =
      Real.sqrt (a ^ (((k : ℝ) - 1) / (k : ℝ)) / exactRadialCoeff n k b) :=
  (rfl)

/-- Pointwise evaluation of `exactRadialCutoffRadius`. -/
@[simp, grind =]
theorem exactRadialCutoffRadius_apply (n k : ℕ) (b a : ℝ) :
    exactRadialCutoffRadius n k b a =
      Real.sqrt (a ^ (((k : ℝ) - 1) / (k : ℝ)) / exactRadialCoeff n k b) :=
  (rfl)

/-- Positivity of `exactRadialCutoffRadius n k b a` for $2 \le k \le n$, $b > 0$, $a > 0$. -/
theorem exactRadialCutoffRadius_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) :
    0 < exactRadialCutoffRadius n k b a :=
  Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos ha _) (exactRadialCoeff_pos hk2 hkn hb))

/-- Quadratic cutoff identity: $(r^*)^2 = a^{(k-1)/k} / \gamma_{n,k}(b)$ and
$a^{(k-1)/k} - \gamma_{n,k}(b) r^2 > 0 \iff |r| < r^*$. -/
theorem exactRadialCutoffRadius_sq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) :
    exactRadialCutoffRadius n k b a ^ 2 =
        a ^ (((k : ℝ) - 1) / (k : ℝ)) / exactRadialCoeff n k b ∧
      ∀ r : ℝ,
        0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2 ↔
          |r| < exactRadialCutoffRadius n k b a := by
  have hγ_pos : 0 < exactRadialCoeff n k b := exactRadialCoeff_pos hk2 hkn hb
  have hr_pos : 0 < exactRadialCutoffRadius n k b a := exactRadialCutoffRadius_pos hk2 hkn hb ha
  have hsq : exactRadialCutoffRadius n k b a ^ 2 =
      a ^ (((k : ℝ) - 1) / (k : ℝ)) / exactRadialCoeff n k b :=
    Real.sq_sqrt (div_nonneg (Real.rpow_nonneg ha.le _) hγ_pos.le)
  refine ⟨hsq, fun r ↦ ?_⟩
  rw [sub_pos, mul_comm, ← lt_div_iff₀ hγ_pos, ← hsq, ← sq_abs]
  exact ⟨fun hlt ↦ by by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hr_pos.le hge 2],
    fun hlt ↦ pow_lt_pow_left₀ hlt (abs_nonneg r) two_ne_zero⟩

/-- Global increasing exact radial profile
$v_+(r) = (a^{\frac{k-1}{k}} + \gamma_{n,k}(b) r^2)^{\frac{k}{k-1}}$ (`lines 417, 424`). -/
def exactRadialPlus (n k : ℕ) (b a r : ℝ) : ℝ :=
  (a ^ (((k : ℝ) - 1) / (k : ℝ)) + exactRadialCoeff n k b * r ^ 2) ^
    ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `exactRadialPlus`. -/
theorem exactRadialPlus_def (n k : ℕ) (b a r : ℝ) :
    exactRadialPlus n k b a r =
      (a ^ (((k : ℝ) - 1) / (k : ℝ)) + exactRadialCoeff n k b * r ^ 2) ^
        ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `exactRadialPlus`. -/
@[simp, grind =]
theorem exactRadialPlus_apply (n k : ℕ) (b a r : ℝ) :
    exactRadialPlus n k b a r =
      (a ^ (((k : ℝ) - 1) / (k : ℝ)) + exactRadialCoeff n k b * r ^ 2) ^
        ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Compactly supported Barenblatt exact radial profile
$v_-(r) = (a^{\frac{k-1}{k}} - \gamma_{n,k}(b) r^2)_+^{\frac{k}{k-1}}$ (`lines 432–446`). -/
def exactRadialMinus (n k : ℕ) (b a r : ℝ) : ℝ :=
  (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2) 0) ^
    ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `exactRadialMinus`. -/
theorem exactRadialMinus_def (n k : ℕ) (b a r : ℝ) :
    exactRadialMinus n k b a r =
      (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2) 0) ^
        ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `exactRadialMinus`. -/
@[simp, grind =]
theorem exactRadialMinus_apply (n k : ℕ) (b a r : ℝ) :
    exactRadialMinus n k b a r =
      (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2) 0) ^
        ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Euclidean radial profile $\xi \mapsto v_+(\|\xi\|)$. -/
def exactProfilePlus (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  exactRadialPlus n k b a ‖ξ‖

/-- Definitional unfolding of `exactProfilePlus`. -/
theorem exactProfilePlus_def (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    exactProfilePlus n k b a ξ = exactRadialPlus n k b a ‖ξ‖ :=
  (rfl)

/-- Pointwise evaluation of `exactProfilePlus`. -/
@[simp, grind =]
theorem exactProfilePlus_apply (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    exactProfilePlus n k b a ξ = exactRadialPlus n k b a ‖ξ‖ :=
  (rfl)

/-- Euclidean radial profile $\xi \mapsto v_-(\|\xi\|)$. -/
def exactProfileMinus (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  exactRadialMinus n k b a ‖ξ‖

/-- Definitional unfolding of `exactProfileMinus`. -/
theorem exactProfileMinus_def (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    exactProfileMinus n k b a ξ = exactRadialMinus n k b a ‖ξ‖ :=
  (rfl)

/-- Pointwise evaluation of `exactProfileMinus`. -/
@[simp, grind =]
theorem exactProfileMinus_apply (n k : ℕ) (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    exactProfileMinus n k b a ξ = exactRadialMinus n k b a ‖ξ‖ :=
  (rfl)

private lemma rpow_sub_one_div_rpow_self {k : ℕ} (hk2 : 2 ≤ k) {a : ℝ} (ha : 0 < a) :
    (a ^ (((k : ℝ) - 1) / (k : ℝ))) ^ ((k : ℝ) / ((k : ℝ) - 1)) = a := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  rw [← Real.rpow_mul ha.le, div_mul_div_cancel₀ hk_pos.ne', div_self hk1_pos.ne', Real.rpow_one]

private lemma rpow_self_div_sub_one_rpow {k : ℕ} (hk2 : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    (C ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) = C := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  rw [← Real.rpow_mul hC.le, div_mul_div_cancel₀ hk1_pos.ne', div_self hk_pos.ne', Real.rpow_one]

/-- Unified smooth radial power calculus for $f(r) = (C + \sigma \gamma r^2)^{k/(k-1)}$ on an open
interval $I \ni 0$ where $C + \sigma \gamma r^2 > 0$. -/
private lemma exactRadialPower_ode_and_limits {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {b a σ : ℝ} (hb : 0 < b) (ha : 0 < a)
    {I : Set ℝ} (hIo : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hg_pos : ∀ r ∈ I, 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) + σ * exactRadialCoeff n k b * r ^ 2) :
    let C : ℝ := a ^ (((k : ℝ) - 1) / (k : ℝ))
    let γ : ℝ := exactRadialCoeff n k b
    let p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let L : ℝ := 2 * σ * γ * p * C ^ (1 / ((k : ℝ) - 1))
    let f : ℝ → ℝ := fun r ↦ (C + σ * γ * r ^ 2) ^ p
    ContDiffOn ℝ 2 f I ∧
      f 0 = a ∧
      HasDerivWithinAt f 0 (Set.Ici 0) 0 ∧
      Tendsto (fun r ↦ deriv f r / r) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (deriv (deriv f)) (𝓝[>] 0) (𝓝 L) ∧
      ∀ r ∈ I, 0 < r →
        hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
            deriv (fun s ↦ s ^ (n - k) * (deriv f s) ^ k) r +
          (-σ ^ k * (n : ℝ) * b) * f r + (-σ ^ k * b) * r * deriv f r = 0 := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hn1 : 1 ≤ n := (by omega : 1 ≤ k).trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos (by omega) hkn
  set C : ℝ := a ^ (((k : ℝ) - 1) / (k : ℝ))
  set γ : ℝ := exactRadialCoeff n k b
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set L : ℝ := 2 * σ * γ * p * C ^ (1 / ((k : ℝ) - 1))
  let g : ℝ → ℝ := fun r ↦ C + σ * γ * r ^ 2
  let f : ℝ → ℝ := fun r ↦ g r ^ p
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hrpow_cd : ∀ q : ℝ, ContDiffOn ℝ 2 (fun r ↦ g r ^ q) I := fun q ↦ by
    have hexp_cd : ContDiffOn ℝ 2 (fun r ↦ Real.exp (Real.log (g r) * q)) I := fun r hr ↦
      (((hg_cd.contDiffAt.log (hg_pos r hr).ne').mul contDiffAt_const).exp).contDiffWithinAt
    exact hexp_cd.congr fun r hr ↦ Real.rpow_def_of_pos (hg_pos r hr) q
  have hf_cd : ContDiffOn ℝ 2 f I := hrpow_cd p
  have hf0 : f 0 = a := by
    dsimp only [f, g, C, p]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact rpow_sub_one_div_rpow_self hk2 ha
  have hp_sub : p - 1 = 1 / ((k : ℝ) - 1) := by dsimp only [p]; field_simp [hk1_pos.ne']; ring
  have hderiv_f : ∀ r ∈ I, deriv f r = 2 * σ * γ * p * r * g r ^ (1 / ((k : ℝ) - 1)) :=
    fun r hr ↦ by
      have hgd : HasDerivAt g (2 * σ * γ * r) r := by
        refine (((hasDerivAt_pow 2 r).const_mul (σ * γ)).const_add C).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hfd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hg_pos r hr).ne')).comp r hgd
      dsimp only [f]; exact hfd.deriv.trans (by rw [hp_sub]; ring)
  have hf_d0 : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
    have hgd0 : HasDerivAt g 0 0 := by
      refine (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (σ * γ)).const_add C).congr_deriv ?_; simp
    have hfd0 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hg_pos 0 h0I).ne')).comp 0 hgd0
    rw [mul_zero] at hfd0; exact hfd0.hasDerivWithinAt
  let h : ℝ → ℝ := fun r ↦ 2 * σ * γ * p * g r ^ (1 / ((k : ℝ) - 1))
  have hh_cont : ContinuousAt h 0 :=
    continuousAt_const.mul (hg_cd.continuous.continuousAt.rpow_const (Or.inl (hg_pos 0 h0I).ne'))
  have hh0 : h 0 = L := by dsimp only [h, g, L]; simp
  have hlim1 : Tendsto (fun r ↦ deriv f r / r) (𝓝[>] 0) (𝓝 L) := by
    refine (hh0 ▸ hh_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hIo.mem_nhds h0I)] with r (hr0 : 0 < r) hrI
    rw [hderiv_f r hrI]; dsimp only [h]; field_simp [hr0.ne']
  have hlim2 : Tendsto (deriv (deriv f)) (𝓝[>] 0) (𝓝 L) := by
    have hev : deriv f =ᶠ[𝓝 0] fun r ↦ r * h r := by
      filter_upwards [hIo.mem_nhds h0I] with r hrI
      rw [hderiv_f r hrI]; dsimp only [h]; ring
    have hh_cd : ContDiffAt ℝ 1 h 0 :=
      ((contDiffOn_const.mul (hrpow_cd (1 / ((k : ℝ) - 1)))).contDiffAt
        (hIo.mem_nhds h0I)).of_le one_le_two
    have hprod_d : HasDerivAt (fun r ↦ r * h r) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul (hh_cd.differentiableAt one_ne_zero).hasDerivAt
    rw [one_mul, zero_mul, add_zero, hh0] at hprod_d
    have hdd_cont : ContinuousAt (deriv (deriv f)) 0 := by
      have hdv_cd1 : ContDiffAt ℝ 1 (deriv f) 0 :=
        ((hf_cd.contDiffAt (hIo.mem_nhds h0I)).fderiv_right
          (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact ((hdv_cd1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    rw [← (hprod_d.congr_of_eventuallyEq hev).deriv]
    exact hdd_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hode : ∀ r ∈ I, 0 < r →
      hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv f s) ^ k) r +
        (-σ ^ k * (n : ℝ) * b) * f r + (-σ ^ k * b) * r * deriv f r = 0 := by
    intro r hrI hr0
    have h2γp : 2 * γ * p = (b / hessianRadialConst n k) ^ (1 / (k : ℝ)) := by
      dsimp only [γ, exactRadialCoeff, p]; field_simp [hk1_pos.ne', hk_pos.ne']
    have hflux_eq : ∀ s ∈ I, hessianRadialConst n k * (s ^ (n - k) * (deriv f s) ^ k) =
        σ ^ k * b * s ^ n * f s := fun s hsI ↦ by
      rw [hderiv_f s hsI]
      have h1 : 2 * σ * γ * p * s * g s ^ (1 / ((k : ℝ) - 1)) =
          σ * ((b / hessianRadialConst n k) ^ (1 / (k : ℝ)) * s * g s ^ (1 / ((k : ℝ) - 1))) := by
        calc 2 * σ * γ * p * s * g s ^ (1 / ((k : ℝ) - 1))
            = σ * ((2 * γ * p) * s * g s ^ (1 / ((k : ℝ) - 1))) := by ring
          _ = _ := by rw [h2γp]
      rw [h1, mul_pow, mul_pow, mul_pow]
      have hb_pow : ((b / hessianRadialConst n k) ^ (1 / (k : ℝ))) ^ k =
          b / hessianRadialConst n k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb hc_pos).le,
          one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      have hg_pow : (g s ^ (1 / ((k : ℝ) - 1))) ^ k = f s := by
        dsimp only [f]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_pos s hsI).le]
        congr 1; dsimp only [p]; ring
      have hsn_eq : s ^ (n - k) * s ^ k = s ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hb_pow, hg_pow]
      calc hessianRadialConst n k *
            (s ^ (n - k) * (σ ^ k * ((b / hessianRadialConst n k) * s ^ k * f s)))
          = σ ^ k * (hessianRadialConst n k * (b / hessianRadialConst n k)) *
              (s ^ (n - k) * s ^ k) * f s := by ring
        _ = σ ^ k * b * s ^ n * f s := by rw [mul_div_cancel₀ _ hc_pos.ne', hsn_eq]
    have hf_at : ContDiffAt ℝ 2 f r := hf_cd.contDiffAt (hIo.mem_nhds hrI)
    have hdv_cd : ContDiffAt ℝ 1 (deriv f) r :=
      (hf_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd_lhs : HasDerivAt (fun s ↦ hessianRadialConst n k * (s ^ (n - k) * (deriv f s) ^ k))
        (hessianRadialConst n k * deriv (fun s ↦ s ^ (n - k) * (deriv f s) ^ k) r) r :=
      (((differentiableAt_pow (n - k)).mul
        ((hdv_cd.differentiableAt one_ne_zero).pow k)).hasDerivAt).const_mul _
    have hd_rhs : HasDerivAt (fun s ↦ σ ^ k * b * s ^ n * f s)
        (σ ^ k * b * ((n : ℝ) * r ^ (n - 1)) * f r + σ ^ k * b * r ^ n * deriv f r) r :=
      (((hasDerivAt_pow n r).const_mul (σ ^ k * b)).mul
        (hf_at.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by ring)
    have hd_eq := (hd_lhs.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hIo.mem_nhds hrI) hflux_eq).symm).unique hd_rhs
    have hrn_eq : r ^ n = r ^ (n - 1) * r := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hmul := congrArg (fun x : ℝ ↦ (r ^ (n - 1))⁻¹ * x) hd_eq
    have h1 : (r ^ (n - 1))⁻¹ * (σ ^ k * b * ((n : ℝ) * r ^ (n - 1)) * f r +
        σ ^ k * b * r ^ n * deriv f r) =
        σ ^ k * (n : ℝ) * b * f r + σ ^ k * b * r * deriv f r := by
      rw [hrn_eq]; field_simp [pow_ne_zero (n - 1) hr0.ne']
    rw [h1, ← mul_assoc] at hmul; linarith
  exact ⟨hf_cd, hf0, hf_d0, hlim1, hlim2, hode⟩

/-- Case 1 global increasing solution (`lines 409–424`): for $2 \le k \le n$, $\alpha < 0$,
$\beta = \alpha / n$, and $a > 0$, `exactRadialPlus n k (|α| / n) a` solves the global radial
profile ODE on $[0, \infty)$ and lifts to a classical `IsProfilePDESolution` on $\mathbb{R}^n$. -/
theorem exactRadialPlus_isGlobalRadialProfileSolution {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {α β a : ℝ} (hα : α < 0) (hβ : β = α / (n : ℝ)) (ha : 0 < a) :
    IsGlobalRadialProfileSolution n k α β a (exactRadialPlus n k (|α| / (n : ℝ)) a) ∧
      IsProfilePDESolution n k α β a (exactProfilePlus n k (|α| / (n : ℝ)) a) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  set b : ℝ := |α| / (n : ℝ)
  have hb_pos : 0 < b := div_pos (abs_pos.mpr hα.ne) hn_pos
  have hγ_pos : 0 < exactRadialCoeff n k b := exactRadialCoeff_pos hk2 hkn hb_pos
  have hC_pos : 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) := Real.rpow_pos_of_pos ha _
  have hg_pos : ∀ r ∈ (Set.univ : Set ℝ),
      0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) + 1 * exactRadialCoeff n k b * r ^ 2 := fun r _ ↦ by
    linarith [mul_nonneg hγ_pos.le (sq_nonneg r)]
  have hcalc := exactRadialPower_ode_and_limits hk2 hkn hb_pos ha
    isOpen_univ (Set.mem_univ 0) hg_pos
  have hfun_eq : exactRadialPlus n k b a =
      fun r ↦ (a ^ (((k : ℝ) - 1) / (k : ℝ)) + 1 * exactRadialCoeff n k b * r ^ 2) ^
        ((k : ℝ) / ((k : ℝ) - 1)) := by funext r; simp [exactRadialPlus]
  have hneg_b : -(1 : ℝ) ^ k * b = β := by
    rw [one_pow, hβ]; dsimp only [b]; rw [abs_of_neg hα]; ring
  have hneg_nb : -(1 : ℝ) ^ k * (n : ℝ) * b = α := by
    rw [one_pow]; dsimp only [b]; rw [abs_of_neg hα]; field_simp [hn_pos.ne']
  have hglob : IsGlobalRadialProfileSolution n k α β a (exactRadialPlus n k b a) := by
    rw [isGlobalRadialProfileSolution_iff, hfun_eq]
    refine ⟨hcalc.1.continuousOn.mono (Set.subset_univ _), hcalc.1.mono (Set.subset_univ _),
      hcalc.2.1, hcalc.2.2.1,
      fun r _ ↦ Real.rpow_pos_of_pos (hg_pos r (Set.mem_univ r)) _,
      fun r (hr : 0 < r) ↦ ?_⟩
    have h1 := hcalc.2.2.2.2.2 r (Set.mem_univ r) hr
    dsimp only at h1 ⊢; rw [hneg_nb, hneg_b] at h1; exact h1
  refine ⟨hglob, hglob.toIsProfilePDESolution
    (L := 2 * 1 * exactRadialCoeff n k b * ((k : ℝ) / ((k : ℝ) - 1)) *
      (a ^ (((k : ℝ) - 1) / (k : ℝ))) ^ (1 / ((k : ℝ) - 1))) (by omega) hkn ?_ ?_⟩
  · rw [hfun_eq]; exact hcalc.2.2.2.1
  · rw [hfun_eq]; exact hcalc.2.2.2.2.1

/-- Shared helper for compactly supported radial profiles `exactRadialMinus n k b a` on
$[0, r^*)$. -/
private lemma exactRadialMinus_isRadialProfileODESolution_aux {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {α β b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hsign_b : -(-1 : ℝ) ^ k * b = β)
    (hsign_nb : -(-1 : ℝ) ^ k * (n : ℝ) * b = α) :
    let r_star : ℝ := exactRadialCutoffRadius n k b a
    0 < r_star ∧
      IsRadialProfileODESolution n k α β a r_star (exactRadialMinus n k b a) ∧
      (∀ r ≥ r_star, exactRadialMinus n k b a r = 0) ∧
      ContDiffOn ℝ 2 (exactProfileMinus n k b a) (Metric.ball 0 r_star) ∧
      ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_star,
        0 < exactProfileMinus n k b a ξ ∧
          TauCeti.PDE.kHessianOp k (exactProfileMinus n k b a) ξ + α * exactProfileMinus n k b a ξ +
            β * inner ℝ ξ (gradient (exactProfileMinus n k b a) ξ) = 0 := by
  dsimp only
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  set r_star : ℝ := exactRadialCutoffRadius n k b a
  have hr_pos : 0 < r_star := exactRadialCutoffRadius_pos hk2 hkn hb ha
  have hsq := (exactRadialCutoffRadius_sq hk2 hkn hb ha).2
  have hg_pos : ∀ r ∈ Set.Ioo (-r_star) r_star,
      0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) + (-1) * exactRadialCoeff n k b * r ^ 2 := fun r hr ↦ by
    linarith [(hsq r).mpr (abs_lt.mpr hr)]
  have hcalc := exactRadialPower_ode_and_limits hk2 hkn hb ha
    isOpen_Ioo ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩ hg_pos
  have heq_on : ∀ r ∈ Set.Ioo (-r_star) r_star,
      exactRadialMinus n k b a r =
        (a ^ (((k : ℝ) - 1) / (k : ℝ)) + (-1) * exactRadialCoeff n k b * r ^ 2) ^
          ((k : ℝ) / ((k : ℝ) - 1)) := fun r hr ↦ by
    have hp : 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2 :=
      (hsq r).mpr (abs_lt.mpr hr)
    simp only [exactRadialMinus, max_eq_left hp.le]; ring_nf
  have hev_zero : exactRadialMinus n k b a =ᶠ[𝓝 0]
      fun r ↦ (a ^ (((k : ℝ) - 1) / (k : ℝ)) + (-1) * exactRadialCoeff n k b * r ^ 2) ^
        ((k : ℝ) / ((k : ℝ) - 1)) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos) heq_on
  have hrad : IsRadialProfileODESolution n k α β a r_star (exactRadialMinus n k b a) := by
    rw [isRadialProfileODESolution_iff]
    refine ⟨hr_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).max
        continuous_const).rpow_const (fun _ ↦ Or.inr (by positivity))).continuousOn
    · exact (hcalc.1.mono (fun r (hr : r ∈ Set.Ioo 0 r_star) ↦
          ⟨(neg_lt_zero.mpr hr_pos).trans hr.1, hr.2⟩)).congr
        fun r (hr : r ∈ Set.Ioo 0 r_star) ↦ heq_on r ⟨(neg_lt_zero.mpr hr_pos).trans hr.1, hr.2⟩
    · rw [heq_on 0 ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩]; exact hcalc.2.1
    · refine hcalc.2.2.1.congr_of_eventuallyEq (hev_zero.filter_mono nhdsWithin_le_nhds) ?_
      rw [heq_on 0 ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩]
    · intro r hr
      have hr_mem : r ∈ Set.Ioo (-r_star) r_star := ⟨(neg_lt_zero.mpr hr_pos).trans_le hr.1, hr.2⟩
      rw [heq_on r hr_mem]; exact Real.rpow_pos_of_pos (hg_pos r hr_mem) _
    · intro r hr
      have hr_mem : r ∈ Set.Ioo (-r_star) r_star := ⟨(neg_lt_zero.mpr hr_pos).trans hr.1, hr.2⟩
      have hev_r := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr_mem.1 hr_mem.2) heq_on
      have hflux_r : deriv (fun s ↦ s ^ (n - k) * (deriv (exactRadialMinus n k b a) s) ^ k) r =
          deriv (fun s ↦ s ^ (n - k) *
            (deriv (fun u ↦ (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
              (-1) * exactRadialCoeff n k b * u ^ 2) ^ ((k : ℝ) / ((k : ℝ) - 1))) s) ^ k) r := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioo_mem_nhds hr_mem.1 hr_mem.2] with s hs
        rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) heq_on).deriv_eq]
      rw [heq_on r hr_mem, hev_r.deriv_eq, hflux_r]
      have h1 := hcalc.2.2.2.2.2 r hr_mem hr.1
      dsimp only at h1 ⊢; rw [hsign_nb, hsign_b] at h1; exact h1
  have hzero_out : ∀ r ≥ r_star, exactRadialMinus n k b a r = 0 := fun r hr ↦ by
    have hnot : ¬ 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) - exactRadialCoeff n k b * r ^ 2 := by
      rw [hsq r, not_lt, abs_of_nonneg (hr_pos.le.trans hr)]; exact hr
    simp only [exactRadialMinus, max_eq_right (not_lt.mp hnot)]
    exact Real.zero_rpow (by positivity)
  have hlim1 : Tendsto (fun r ↦ deriv (exactRadialMinus n k b a) r / r) (𝓝[>] 0)
      (𝓝 (2 * (-1) * exactRadialCoeff n k b * ((k : ℝ) / ((k : ℝ) - 1)) *
        (a ^ (((k : ℝ) - 1) / (k : ℝ))) ^ (1 / ((k : ℝ) - 1)))) := by
    refine hcalc.2.2.2.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos)] with r _ hr_mem
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr_mem.1 hr_mem.2) heq_on).deriv_eq]
  have hlim2 : Tendsto (deriv (deriv (exactRadialMinus n k b a))) (𝓝[>] 0)
      (𝓝 (2 * (-1) * exactRadialCoeff n k b * ((k : ℝ) / ((k : ℝ) - 1)) *
        (a ^ (((k : ℝ) - 1) / (k : ℝ))) ^ (1 / ((k : ℝ) - 1)))) := by
    refine hcalc.2.2.2.2.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos)] with r _ hr_mem
    have hev_dd : deriv (exactRadialMinus n k b a) =ᶠ[𝓝 r]
        deriv (fun u ↦ (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
          (-1) * exactRadialCoeff n k b * u ^ 2) ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
      filter_upwards [Ioo_mem_nhds hr_mem.1 hr_mem.2] with s hs
      exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) heq_on).deriv_eq
    exact hev_dd.symm.deriv_eq
  have hlift := hrad.lift_to_ball (by omega) hkn hlim1 hlim2
  refine ⟨hr_pos, hrad, hzero_out, hlift.1, fun ξ hξ ↦ ⟨hlift.2.2.1 ξ hξ, hlift.2.2.2 ξ hξ⟩⟩

/-- Case 1 compactly supported branch (`lines 426–435`): for even $k \ge 2$ ($k \le n$),
$\alpha < 0$, $\beta = \alpha / n$, and $a > 0$, `exactRadialMinus n k (|α| / n) a` solves the
radial profile ODE on $[0, r^*)$, vanishes for $r \ge r^*$, and lifts to a classical positive
profile PDE solution on $B(0, r^*)$. -/
theorem exactRadialMinus_isRadialProfileODESolution_of_even_neg {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk_even : Even k)
    {α β a : ℝ} (hα : α < 0) (hβ : β = α / (n : ℝ)) (ha : 0 < a) :
    let b : ℝ := |α| / (n : ℝ)
    let r_star : ℝ := exactRadialCutoffRadius n k b a
    0 < r_star ∧
      IsRadialProfileODESolution n k α β a r_star (exactRadialMinus n k b a) ∧
      (∀ r ≥ r_star, exactRadialMinus n k b a r = 0) ∧
      ContDiffOn ℝ 2 (exactProfileMinus n k b a) (Metric.ball 0 r_star) ∧
      ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_star,
        0 < exactProfileMinus n k b a ξ ∧
          TauCeti.PDE.kHessianOp k (exactProfileMinus n k b a) ξ + α * exactProfileMinus n k b a ξ +
            β * inner ℝ ξ (gradient (exactProfileMinus n k b a) ξ) = 0 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  set b : ℝ := |α| / (n : ℝ)
  exact exactRadialMinus_isRadialProfileODESolution_aux hk2 hkn
    (div_pos (abs_pos.mpr hα.ne) hn_pos) ha
    (by rw [hk_even.neg_one_pow, hβ]; dsimp only [b]; rw [abs_of_neg hα]; ring)
    (by rw [hk_even.neg_one_pow]; dsimp only [b]; rw [abs_of_neg hα]; field_simp [hn_pos.ne'])

/-- Case 2 compactly supported branch (`lines 438–443`): for odd $k \ge 3$ ($k \le n$),
$\alpha > 0$, $\beta = \alpha / n$, and $a > 0$, `exactRadialMinus n k β a` solves the radial
profile ODE on $[0, r^*)$, vanishes for $r \ge r^*$, and lifts to a classical positive profile
PDE solution on $B(0, r^*)$. -/
theorem exactRadialMinus_isRadialProfileODESolution_of_odd_pos {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk_odd : Odd k)
    {α β a : ℝ} (hα : 0 < α) (hβ : β = α / (n : ℝ)) (ha : 0 < a) :
    let r_star : ℝ := exactRadialCutoffRadius n k β a
    0 < r_star ∧
      IsRadialProfileODESolution n k α β a r_star (exactRadialMinus n k β a) ∧
      (∀ r ≥ r_star, exactRadialMinus n k β a r = 0) ∧
      ContDiffOn ℝ 2 (exactProfileMinus n k β a) (Metric.ball 0 r_star) ∧
      ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_star,
        0 < exactProfileMinus n k β a ξ ∧
          TauCeti.PDE.kHessianOp k (exactProfileMinus n k β a) ξ + α * exactProfileMinus n k β a ξ +
            β * inner ℝ ξ (gradient (exactProfileMinus n k β a) ξ) = 0 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  exact exactRadialMinus_isRadialProfileODESolution_aux hk2 hkn
    (by rw [hβ]; exact div_pos hα hn_pos) ha
    (by rw [hk_odd.neg_one_pow]; ring)
    (by rw [hk_odd.neg_one_pow, hβ]; field_simp [hn_pos.ne'])

/-- Unified Barenblatt radial profile (, lines 444–449):
$v_B(r) = \bigl(C - \frac{k - 1}{2k}\bigl(\frac{\beta}{c_{n,k}}\bigr)^{1/k}
r^2\bigr)_+^{\frac{k}{k-1}}$ for $\beta > 0$ and $C > 0$. -/
def barenblattRadialProfile (n k : ℕ) (β C r : ℝ) : ℝ :=
  (max (C - exactRadialCoeff n k β * r ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `barenblattRadialProfile`. -/
theorem barenblattRadialProfile_def (n k : ℕ) (β C r : ℝ) :
    barenblattRadialProfile n k β C r =
      (max (C - exactRadialCoeff n k β * r ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `barenblattRadialProfile`. -/
@[simp, grind =]
theorem barenblattRadialProfile_apply (n k : ℕ) (β C r : ℝ) :
    barenblattRadialProfile n k β C r =
      (max (C - exactRadialCoeff n k β * r ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Unified Barenblatt profile ODE theorem (, lines 444–449): for
$2 \le k \le n$, $\beta > 0$, and $C > 0$, setting $a = C^{\frac{k}{k-1}}$ and
$r^* = \sqrt{C / \gamma_{n,k}(\beta)}$, `barenblattRadialProfile n k β C` coincides with
`exactRadialMinus n k β a` and solves the radial profile ODE on $[0, r^*)$ with
$(\alpha, \beta) = (n\beta, \beta)$ when $k$ is odd and $(-n\beta, -\beta)$ when $k$ is even. -/
theorem barenblattRadialProfile_isRadialProfileODESolution {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    let a : ℝ := C ^ ((k : ℝ) / ((k : ℝ) - 1))
    let r_star : ℝ := Real.sqrt (C / exactRadialCoeff n k β)
    barenblattRadialProfile n k β C = exactRadialMinus n k β a ∧
      0 < r_star ∧
      (Odd k → IsRadialProfileODESolution n k ((n : ℝ) * β) β a r_star
        (barenblattRadialProfile n k β C)) ∧
      (Even k → IsRadialProfileODESolution n k (-((n : ℝ) * β)) (-β) a r_star
        (barenblattRadialProfile n k β C)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  set a : ℝ := C ^ ((k : ℝ) / ((k : ℝ) - 1))
  have ha : 0 < a := Real.rpow_pos_of_pos hC _
  have haC : a ^ (((k : ℝ) - 1) / (k : ℝ)) = C := rpow_self_div_sub_one_rpow hk2 hC
  have heq : barenblattRadialProfile n k β C = exactRadialMinus n k β a := by
    funext r; simp only [barenblattRadialProfile, exactRadialMinus, haC]
  have hr_eq : Real.sqrt (C / exactRadialCoeff n k β) = exactRadialCutoffRadius n k β a := by
    simp only [exactRadialCutoffRadius, haC]
  refine ⟨heq, hr_eq ▸ exactRadialCutoffRadius_pos hk2 hkn hβ ha, fun hk_odd ↦ ?_, fun hk_even ↦ ?_⟩
  · rw [heq, hr_eq]
    exact (exactRadialMinus_isRadialProfileODESolution_of_odd_pos hk2 hkn hk_odd
      (mul_pos hn_pos hβ) (by field_simp [hn_pos.ne']) ha).2.1
  · rw [heq, hr_eq]
    have hα_neg : -((n : ℝ) * β) < 0 := neg_lt_zero.mpr (mul_pos hn_pos hβ)
    have hb_eq : |-((n : ℝ) * β)| / (n : ℝ) = β := by
      rw [abs_of_neg hα_neg]; field_simp [hn_pos.ne']
    have h1 := (exactRadialMinus_isRadialProfileODESolution_of_even_neg (β := -β) hk2 hkn hk_even
      hα_neg (by field_simp [hn_pos.ne']) ha).2.1
    rwa [hb_eq] at h1

/-! ### 3. $k$-Barenblatt Type I Self-Similar Solution & Dirac Limit -/

/-- Type I Barenblatt time-decay exponent $\alpha = \frac{n}{n(k - 1) + 2k}$ (`line 458`). -/
def barenblattAlpha (n k : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ))

/-- Definitional unfolding of `barenblattAlpha`. -/
theorem barenblattAlpha_def (n k : ℕ) :
    barenblattAlpha n k = (n : ℝ) / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `barenblattAlpha`. -/
@[simp, grind =]
theorem barenblattAlpha_apply (n k : ℕ) :
    barenblattAlpha n k = (n : ℝ) / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) :=
  (rfl)

/-- Type I Barenblatt spatial-scaling exponent $\beta = \frac{1}{n(k - 1) + 2k}$ (`line 458`). -/
def barenblattBeta (n k : ℕ) : ℝ :=
  1 / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ))

/-- Definitional unfolding of `barenblattBeta`. -/
theorem barenblattBeta_def (n k : ℕ) :
    barenblattBeta n k = 1 / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `barenblattBeta`. -/
@[simp, grind =]
theorem barenblattBeta_apply (n k : ℕ) :
    barenblattBeta n k = 1 / ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) :=
  (rfl)

/-- Type I Barenblatt radial profile coefficient
$\gamma = \frac{k - 1}{2k} \bigl(\frac{\beta}{c_{n,k}}\bigr)^{1/k}$ (`line 458`). -/
def barenblattGamma (n k : ℕ) : ℝ :=
  exactRadialCoeff n k (barenblattBeta n k)

/-- Definitional unfolding of `barenblattGamma`. -/
theorem barenblattGamma_def (n k : ℕ) :
    barenblattGamma n k = exactRadialCoeff n k (barenblattBeta n k) :=
  (rfl)

/-- Pointwise evaluation of `barenblattGamma`. -/
@[simp, grind =]
theorem barenblattGamma_apply (n k : ℕ) :
    barenblattGamma n k = exactRadialCoeff n k (barenblattBeta n k) :=
  (rfl)

/-- Positivity of `barenblattAlpha`, `barenblattBeta`, and `barenblattGamma` for $2 \le k \le n$. -/
theorem barenblatt_exponents_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    0 < barenblattAlpha n k ∧ 0 < barenblattBeta n k ∧ 0 < barenblattGamma n k := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  have hden_pos : 0 < (n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) := by positivity
  have hβ_pos : 0 < barenblattBeta n k := div_pos zero_lt_one hden_pos
  exact ⟨div_pos hn_pos hden_pos, hβ_pos, exactRadialCoeff_pos hk2 hkn hβ_pos⟩

/-- Mass-conservation exponent relation $\alpha = n \beta$ for the $k$-Barenblatt exponents. -/
theorem barenblattAlpha_eq_n_mul_beta (n k : ℕ) :
    barenblattAlpha n k = (n : ℝ) * barenblattBeta n k := by
  simp only [barenblattAlpha, barenblattBeta]; ring

/-- Type I self-similar exponent relation $\alpha (k - 1) + 2 k \beta = 1$ for
`barenblattAlpha` and `barenblattBeta` ($2 \le k \le n$). -/
theorem barenblatt_isSelfSimilarExponent {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    IsSelfSimilarExponent k (barenblattAlpha n k) (barenblattBeta n k) 1 := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  have hden_ne : (n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) ≠ 0 := by positivity
  rw [isSelfSimilarExponent_iff]; simp only [barenblattAlpha, barenblattBeta]; field_simp [hden_ne]

/-- $k$-Barenblatt similarity profile $V_C(\xi) = (C - \gamma \|\xi\|^2)_+^{\frac{k}{k-1}}$
(`lines 446, 454`). -/
def kBarenblattProfile (n k : ℕ) (C : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (max (C - barenblattGamma n k * ‖ξ‖ ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `kBarenblattProfile`. -/
theorem kBarenblattProfile_def (n k : ℕ) (C : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    kBarenblattProfile n k C ξ =
      (max (C - barenblattGamma n k * ‖ξ‖ ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `kBarenblattProfile`. -/
@[simp, grind =]
theorem kBarenblattProfile_apply (n k : ℕ) (C : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    kBarenblattProfile n k C ξ =
      (max (C - barenblattGamma n k * ‖ξ‖ ^ 2) 0) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- $k$-Barenblatt Type I self-similar solution (, line 454):
$U_C(t, x) = t^{-\alpha} \bigl(C - \gamma (\|x\| / t^\beta)^2\bigr)_+^{\frac{k}{k-1}}$. -/
def kBarenblattSolution (n k : ℕ) (C t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  t ^ (-barenblattAlpha n k) *
    (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
      ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `kBarenblattSolution`. -/
theorem kBarenblattSolution_def (n k : ℕ) (C t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kBarenblattSolution n k C t x =
      t ^ (-barenblattAlpha n k) *
        (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `kBarenblattSolution`. -/
@[simp, grind =]
theorem kBarenblattSolution_apply (n k : ℕ) (C t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kBarenblattSolution n k C t x =
      t ^ (-barenblattAlpha n k) *
        (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- For $t > 0$, `kBarenblattSolution n k C` agrees with the Type I self-similar ansatz
`typeISolution (barenblattAlpha n k) (barenblattBeta n k) (kBarenblattProfile n k C)`. -/
theorem kBarenblattSolution_eq_typeISolution (n k : ℕ) (C : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    kBarenblattSolution n k C t x =
      typeISolution (barenblattAlpha n k) (barenblattBeta n k) (kBarenblattProfile n k C) t x := by
  have htβ : 0 < t ^ barenblattBeta n k := Real.rpow_pos_of_pos ht _
  have hnorm : ‖(t ^ (-barenblattBeta n k)) • x‖ = ‖x‖ / t ^ barenblattBeta n k := by
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_neg ht.le,
      abs_of_pos (inv_pos.mpr htβ), inv_mul_eq_div]
  simp only [kBarenblattSolution, typeISolution_apply, kBarenblattProfile, hnorm]

/-- Expanding support of the $k$-Barenblatt solution (`line 460`): for $2 \le k \le n$, $C > 0$,
and $t > 0$, with $R_C = \sqrt{C / \gamma}$, $U_C(t, x) > 0 \iff \|x\| < R_C t^\beta$ and
$\mathrm{supp}\,U_C(t, \cdot) = \overline{B(0, R_C t^\beta)}$. -/
theorem kBarenblattSolution_support {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {C : ℝ} (hC : 0 < C) {t : ℝ} (ht : 0 < t) :
    let R_C : ℝ := Real.sqrt (C / barenblattGamma n k)
    (∀ x : EuclideanSpace ℝ (Fin n),
      0 < kBarenblattSolution n k C t x ↔ ‖x‖ < R_C * t ^ barenblattBeta n k) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        kBarenblattSolution n k C t x = 0 ↔ R_C * t ^ barenblattBeta n k ≤ ‖x‖) ∧
      tsupport (kBarenblattSolution n k C t) =
        Metric.closedBall 0 (R_C * t ^ barenblattBeta n k) := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hγ_pos : 0 < barenblattGamma n k := (barenblatt_exponents_pos hk2 hkn).2.2
  have htα_pos : 0 < t ^ (-barenblattAlpha n k) := Real.rpow_pos_of_pos ht _
  have htβ_pos : 0 < t ^ barenblattBeta n k := Real.rpow_pos_of_pos ht _
  set R_C : ℝ := Real.sqrt (C / barenblattGamma n k)
  have hR_pos : 0 < R_C := Real.sqrt_pos.mpr (div_pos hC hγ_pos)
  have hR_sq : R_C ^ 2 = C / barenblattGamma n k := Real.sq_sqrt (div_nonneg hC.le hγ_pos.le)
  have hpos_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      0 < kBarenblattSolution n k C t x ↔ ‖x‖ < R_C * t ^ barenblattBeta n k := fun x ↦ by
    simp only [kBarenblattSolution, mul_pos_iff_of_pos_left htα_pos]
    refine ⟨fun hp ↦ ?_, fun hlt ↦ ?_⟩
    · have h1 : 0 < C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2 := by
        by_contra hle; push Not at hle
        rw [max_eq_right hle, Real.zero_rpow (by positivity)] at hp; exact lt_irrefl 0 hp
      have h2 : (‖x‖ / t ^ barenblattBeta n k) ^ 2 < R_C ^ 2 := by
        rw [hR_sq, lt_div_iff₀' hγ_pos]; linarith
      have h3 : ‖x‖ / t ^ barenblattBeta n k < R_C := by
        by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hR_pos.le hge 2]
      rwa [div_lt_iff₀ htβ_pos] at h3
    · have h2 : (‖x‖ / t ^ barenblattBeta n k) ^ 2 < R_C ^ 2 :=
        pow_lt_pow_left₀ ((div_lt_iff₀ htβ_pos).mpr hlt)
          (div_nonneg (norm_nonneg x) htβ_pos.le) two_ne_zero
      rw [hR_sq, lt_div_iff₀' hγ_pos] at h2
      have h3 : 0 < C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2 := by linarith
      rw [max_eq_left h3.le]; exact Real.rpow_pos_of_pos h3 _
  have hzero_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      kBarenblattSolution n k C t x = 0 ↔ R_C * t ^ barenblattBeta n k ≤ ‖x‖ := fun x ↦ by
    have hnonneg : 0 ≤ kBarenblattSolution n k C t x :=
      mul_nonneg htα_pos.le (Real.rpow_nonneg (le_max_right _ _) _)
    rw [← not_lt, ← hpos_iff x]
    exact ⟨fun h0 hlt ↦ by linarith, fun hnot ↦ le_antisymm (not_lt.mp hnot) hnonneg⟩
  refine ⟨hpos_iff, hzero_iff, ?_⟩
  have hsupp_eq : Function.support (kBarenblattSolution n k C t) =
      Metric.ball 0 (R_C * t ^ barenblattBeta n k) := by
    ext x; simp only [Function.mem_support, ne_eq, Metric.mem_ball, dist_zero_right]
    rw [← not_iff_not, not_not, hzero_iff x, not_lt]
  rw [tsupport, hsupp_eq, closure_ball 0 (mul_pos hR_pos htβ_pos).ne']

/-- Classical evolution PDE satisfaction: for odd $k \ge 3$ ($k \le n$) and
$C > 0$, `kBarenblattSolution n k C` solves `IsKHessianEvolutionSolutionOn` on the open expanding
positivity cone $\Omega_C = \{(t, x) \mid t > 0 \land \|x\| < \sqrt{C/\gamma}\, t^\beta\}$. -/
theorem kBarenblattSolution_on_expanding_cone {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_odd : Odd k) {C : ℝ} (hC : 0 < C) :
    let R_C : ℝ := Real.sqrt (C / barenblattGamma n k)
    let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | 0 < p.1 ∧ ‖p.2‖ < R_C * p.1 ^ barenblattBeta n k}
    IsKHessianEvolutionSolutionOn n k Ω (kBarenblattSolution n k C) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  obtain ⟨hα_pos, _, _⟩ := barenblatt_exponents_pos hk2 hkn
  set R_C : ℝ := Real.sqrt (C / barenblattGamma n k)
  set a : ℝ := C ^ ((k : ℝ) / ((k : ℝ) - 1))
  have ha : 0 < a := Real.rpow_pos_of_pos hC _
  have haC : a ^ (((k : ℝ) - 1) / (k : ℝ)) = C := rpow_self_div_sub_one_rpow hk2 hC
  have hr_eq : exactRadialCutoffRadius n k (barenblattBeta n k) a = R_C := by
    simp only [exactRadialCutoffRadius, haC, R_C, barenblattGamma]
  have hβ_rel : barenblattBeta n k = barenblattAlpha n k / (n : ℝ) := by
    rw [barenblattAlpha_eq_n_mul_beta]; field_simp [hn_pos.ne']
  have hprof := exactRadialMinus_isRadialProfileODESolution_of_odd_pos hk2 hkn hk_odd
    hα_pos hβ_rel ha
  have hprof_eq : exactProfileMinus n k (barenblattBeta n k) a = kBarenblattProfile n k C := by
    funext ξ
    simp only [exactProfileMinus, exactRadialMinus, haC, kBarenblattProfile, barenblattGamma]
  have hV_cd : ContDiffOn ℝ 2 (kBarenblattProfile n k C) (Metric.ball 0 R_C) := by
    rw [← hprof_eq, ← hr_eq]; exact hprof.2.2.2.1
  have hV_eq : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_C,
      TauCeti.PDE.kHessianOp k (kBarenblattProfile n k C) ξ +
        barenblattAlpha n k * kBarenblattProfile n k C ξ +
        barenblattBeta n k * inner ℝ ξ (gradient (kBarenblattProfile n k C) ξ) = 0 := by
    intro ξ hξ; rw [← hprof_eq]; exact (hprof.2.2.2.2 ξ (hr_eq.symm ▸ hξ)).2
  have hcone_raw := typeISolution_isKHessianEvolutionSolutionOn
    (barenblatt_isSelfSimilarExponent hk2 hkn) Metric.isOpen_ball hV_cd hV_eq
  have hΩ_eq : {p : ℝ × EuclideanSpace ℝ (Fin n) |
        0 < p.1 ∧ (p.1 ^ (-barenblattBeta n k)) • p.2 ∈ Metric.ball 0 R_C} =
      {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1 ∧ ‖p.2‖ < R_C * p.1 ^ barenblattBeta n k} := by
    ext p; refine and_congr_right fun hp ↦ ?_
    have ht_pos : 0 < p.1 ^ barenblattBeta n k := Real.rpow_pos_of_pos hp _
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      Real.rpow_neg hp.le, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_lt_iff₀ ht_pos, mul_comm R_C]
  rw [hΩ_eq] at hcone_raw
  have hcone := (isKHessianEvolutionSolutionOn_iff _ _ _ _).mp hcone_raw
  dsimp only; rw [isKHessianEvolutionSolutionOn_iff]
  refine ⟨hcone.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [show kBarenblattSolution n k C p.1 =
        typeISolution (barenblattAlpha n k) (barenblattBeta n k) (kBarenblattProfile n k C) p.1 from
      funext fun y ↦ kBarenblattSolution_eq_typeISolution n k C hp.1 y]
    exact hcone.2.1 p hp
  · have hev_t : (fun s ↦ kBarenblattSolution n k C s p.2) =ᶠ[𝓝 p.1]
        fun s ↦ typeISolution (barenblattAlpha n k) (barenblattBeta n k)
          (kBarenblattProfile n k C) s p.2 := by
      filter_upwards [Ioi_mem_nhds hp.1] with s hs
      exact kBarenblattSolution_eq_typeISolution n k C hs p.2
    rw [show kBarenblattSolution n k C p.1 =
        typeISolution (barenblattAlpha n k) (barenblattBeta n k) (kBarenblattProfile n k C) p.1 from
      funext fun y ↦ kBarenblattSolution_eq_typeISolution n k C hp.1 y]
    exact (hcone.2.2 p hp).congr_of_eventuallyEq hev_t

/-- Continuity, compact support, integrability, and positivity of the total mass
$M = \int_{\mathbb{R}^n} V_C(\xi)\,d\xi > 0$ of the $k$-Barenblatt profile ($2 \le k \le n$,
$C > 0$). -/
theorem kBarenblattProfile_integrable_and_integral_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {C : ℝ} (hC : 0 < C) :
    Continuous (kBarenblattProfile n k C) ∧
      HasCompactSupport (kBarenblattProfile n k C) ∧
      Integrable (kBarenblattProfile n k C) ∧
      0 < ∫ ξ : EuclideanSpace ℝ (Fin n), kBarenblattProfile n k C ξ := by
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hγ_pos : 0 < barenblattGamma n k := (barenblatt_exponents_pos hk2 hkn).2.2
  set R_C : ℝ := Real.sqrt (C / barenblattGamma n k)
  have hR_pos : 0 < R_C := Real.sqrt_pos.mpr (div_pos hC hγ_pos)
  have hR_sq : R_C ^ 2 = C / barenblattGamma n k := Real.sq_sqrt (div_nonneg hC.le hγ_pos.le)
  have hcont : Continuous (kBarenblattProfile n k C) :=
    ((continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).max
      continuous_const).rpow_const (fun _ ↦ Or.inr (by positivity))
  have hsupp : HasCompactSupport (kBarenblattProfile n k C) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_C) ?_
    intro ξ hξ; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    have h1 : R_C ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hξ.le 2
    rw [hR_sq, div_le_iff₀' hγ_pos] at h1
    have h2 : C - barenblattGamma n k * ‖ξ‖ ^ 2 ≤ 0 := by linarith
    simp only [kBarenblattProfile, max_eq_right h2]; exact Real.zero_rpow (by positivity)
  have hint : Integrable (kBarenblattProfile n k C) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hv0 : 0 < kBarenblattProfile n k C 0 := by
    simp only [kBarenblattProfile, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, max_eq_left hC.le]
    exact Real.rpow_pos_of_pos hC _
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hcont) 0
    (show kBarenblattProfile n k C 0 / 2 < kBarenblattProfile n k C 0 by linarith)
  have hball_pos : 0 < ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ,
      kBarenblattProfile n k C ξ := by
    have hmono := setIntegral_mono_on
      (integrableOn_const (hs := measure_ball_lt_top.ne)) hint.integrableOn measurableSet_ball
      fun ξ hξ ↦ (hδ_sub hξ).le
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) :=
      ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
        (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.nonempty_ball.mpr hδ_pos)).ne'
        measure_ball_lt_top.ne
    linarith [mul_pos hvol (by positivity : 0 < kBarenblattProfile n k C 0 / 2)]
  exact ⟨hcont, hsupp, hint, hball_pos.trans_le
    (setIntegral_le_integral hint (Filter.Eventually.of_forall
      fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _))⟩

/-- Mass conservation for the $k$-Barenblatt solution (`line 450`): for all $t > 0$,
$M(t) = \int_{\mathbb{R}^n} U_C(t, x)\,dx = \int_{\mathbb{R}^n} V_C(\xi)\,d\xi$. -/
theorem kBarenblattSolution_mass_conserved (n k : ℕ) (C : ℝ) {t : ℝ} (ht : 0 < t) :
    solutionMass (kBarenblattSolution n k C) t =
      ∫ ξ : EuclideanSpace ℝ (Fin n), kBarenblattProfile n k C ξ := by
  have heq : kBarenblattSolution n k C t =
      typeISolution (barenblattAlpha n k) (barenblattBeta n k) (kBarenblattProfile n k C) t :=
    funext fun x ↦ kBarenblattSolution_eq_typeISolution n k C ht x
  rw [solutionMass_apply, heq, ← solutionMass_apply,
    solutionMass_typeISolution_const_of_eq (barenblattAlpha_eq_n_mul_beta n k) _ ht]

/-- Dirac delta initial limit (`lines 462–466`): for $2 \le k \le n$, $C > 0$, and every
continuous compactly supported test function $\varphi : \mathbb{R}^n \to \mathbb{R}$,
$\lim_{t \downarrow 0} \int_{\mathbb{R}^n} U_C(t, x)\varphi(x)\,dx = M \varphi(0)$ where
$M = \int_{\mathbb{R}^n} V_C(\xi)\,d\xi$. -/
theorem kBarenblattSolution_tendsto_dirac {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {C : ℝ} (hC : 0 < C) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), kBarenblattSolution n k C t x * φ x)
      (𝓝[>] 0)
      (𝓝 ((∫ ξ : EuclideanSpace ℝ (Fin n), kBarenblattProfile n k C ξ) * φ 0)) := by
  obtain ⟨_, hV_supp, _, hM_pos⟩ :=
    kBarenblattProfile_integrable_and_integral_pos hk2 hkn hC
  obtain ⟨_, hβ_pos, _⟩ := barenblatt_exponents_pos hk2 hkn
  set M : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin n), kBarenblattProfile n k C ξ
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ M⁻¹ * kBarenblattProfile n k C ξ
  have hΦ_cobounded : Tendsto
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖ξ‖ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) * Φ ξ)
      (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      |>.mp hV_supp.isBounded
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq,
      (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff]
    refine ⟨R, trivial, fun ξ hξ ↦ ?_⟩
    have hV0 : kBarenblattProfile n k C ξ = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hξ (hR hmem)
    dsimp only [Φ]; rw [hV0, mul_zero, mul_zero]
  have hΦ_nonneg : ∀ ξ, 0 ≤ Φ ξ := fun ξ ↦
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.rpow_nonneg (le_max_right _ _) _)
  have hΦ_int : ∫ ξ : EuclideanSpace ℝ (Fin n), Φ ξ = 1 := by
    dsimp only [Φ]; rw [integral_const_mul, inv_mul_cancel₀ hM_pos.ne']
  have hpeak := tendsto_integral_comp_smul_smul_of_integrable
    hΦ_nonneg hΦ_int hΦ_cobounded (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
    hφ_cont.continuousAt
  have hc_lim : Tendsto (fun t : ℝ ↦ t ^ (-barenblattBeta n k)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop hβ_pos).comp tendsto_inv_nhdsGT_zero).congr'
      (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    change t⁻¹ ^ barenblattBeta n k = t ^ (-barenblattBeta n k)
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  refine (tendsto_const_nhds (x := M).mul (hpeak.comp hc_lim)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_def]; rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow_n : (t ^ (-barenblattBeta n k)) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      t ^ (-barenblattAlpha n k) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      barenblattAlpha_eq_n_mul_beta]
    congr 1; ring
  have hnorm : ‖(t ^ (-barenblattBeta n k)) • x‖ = ‖x‖ / t ^ barenblattBeta n k := by
    have htβ : 0 < t ^ barenblattBeta n k := Real.rpow_pos_of_pos ht _
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_neg ht.le,
      abs_of_pos (inv_pos.mpr htβ), inv_mul_eq_div]
  simp only [smul_eq_mul, hpow_n, Φ, kBarenblattProfile, kBarenblattSolution, hnorm]
  calc M * (t ^ (-barenblattAlpha n k) *
        (M⁻¹ * (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
          ((k : ℝ) / ((k : ℝ) - 1))) * φ x)
      = (M * M⁻¹) * (t ^ (-barenblattAlpha n k) *
          (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
            ((k : ℝ) / ((k : ℝ) - 1)) * φ x) := by ring
    _ = t ^ (-barenblattAlpha n k) *
          (max (C - barenblattGamma n k * (‖x‖ / t ^ barenblattBeta n k) ^ 2) 0) ^
            ((k : ℝ) / ((k : ℝ) - 1)) * φ x := by
        rw [mul_inv_cancel₀ hM_pos.ne', one_mul]

/-! ### 4. Section 4 Type II Blow-Up Solutions (, lines 483–489) & Errata -/

/-- Type II compactly supported finite-time blow-up solution for even $k \ge 2$ (`line 485`,
with corrected inner exponent $a^{\frac{k-1}{k}}$):
$u(t, x) = (T - t)^\alpha \bigl(a^{\frac{k-1}{k}} -
\gamma \frac{\|x\|^2}{(T - t)^{2|\beta|}}\bigr)_+^{\frac{k}{k-1}}$,
where $\alpha = -\frac{n}{n(k-1)+2k}$ and $\beta = -\frac{1}{n(k-1)+2k}$. -/
def typeIIEvenBlowupSolution (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (T - t) ^ (-barenblattAlpha n k) *
    (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) -
      barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) 0) ^
      ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `typeIIEvenBlowupSolution`. -/
theorem typeIIEvenBlowupSolution_def (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIEvenBlowupSolution n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) -
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) 0) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `typeIIEvenBlowupSolution`. -/
@[simp, grind =]
theorem typeIIEvenBlowupSolution_apply (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIEvenBlowupSolution n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (max (a ^ (((k : ℝ) - 1) / (k : ℝ)) -
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) 0) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Type II global finite-time blow-up solution for odd $k \ge 3$ (`line 486`, with corrected
inner exponent $a^{\frac{k-1}{k}}$):
$u(t, x) = (T - t)^\alpha \bigl(a^{\frac{k-1}{k}} +
\gamma \frac{\|x\|^2}{(T - t)^{2|\beta|}}\bigr)^{\frac{k}{k-1}}$. -/
def typeIIOddBlowupSolution (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (T - t) ^ (-barenblattAlpha n k) *
    (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
      barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
      ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `typeIIOddBlowupSolution`. -/
theorem typeIIOddBlowupSolution_def (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIOddBlowupSolution n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `typeIIOddBlowupSolution`. -/
@[simp, grind =]
theorem typeIIOddBlowupSolution_apply (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIOddBlowupSolution n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- For $t < T$, `typeIIEvenBlowupSolution` and `typeIIOddBlowupSolution` agree with the Type II
self-similar ansätze built from `exactProfileMinus` and `exactProfilePlus`. -/
theorem typeIIBlowupSolutions_eq_ansatz (n k : ℕ) (T a : ℝ) {t : ℝ} (ht : t < T)
    (x : EuclideanSpace ℝ (Fin n)) :
    typeIIEvenBlowupSolution n k T a t x =
        typeIISolution T (-barenblattAlpha n k) (-barenblattBeta n k)
          (exactProfileMinus n k (barenblattBeta n k) a) t x ∧
      typeIIOddBlowupSolution n k T a t x =
        typeIISolution T (-barenblattAlpha n k) (-barenblattBeta n k)
          (exactProfilePlus n k (barenblattBeta n k) a) t x := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hτβ : 0 < (T - t) ^ (-barenblattBeta n k) := Real.rpow_pos_of_pos hτ _
  have hnorm_sq : ‖((T - t) ^ (-barenblattBeta n k)) • x‖ ^ 2 =
      ‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτβ, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hτ.le]
    have hexp : (-barenblattBeta n k) * ((2 : ℕ) : ℝ) = -(2 * barenblattBeta n k) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hτ.le, inv_mul_eq_div]
  simp only [typeIIEvenBlowupSolution, typeIIOddBlowupSolution, typeIISolution_apply,
    exactProfileMinus, exactRadialMinus, exactProfilePlus, exactRadialPlus,
    barenblattGamma, hnorm_sq, and_self]

private lemma tendsto_sub_rpow_neg_nhdsLT (T : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ (T - t) ^ (-q)) (𝓝[<] T) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
        continuousAt_const.sub continuousAt_id
      rw [sub_self] at h1
      exact h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T); exact sub_pos.mpr ht
  refine ((tendsto_rpow_atTop hq).comp tendsto_inv_nhdsGT_zero |>.comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
  have hτ : 0 < T - t := sub_pos.mpr ht
  dsimp only [Function.comp_def]; rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]

/-- Compactly supported Type II blow-up solution for even $k \ge 2$ (`lines 483–485`):
`typeIIEvenBlowupSolution n k T a` has shrinking support $\overline{B(0, r^* (T - t)^{|\beta|})}$,
solves `IsKHessianEvolutionSolutionOn` on the open shrinking spacetime cone
$\Omega_{\mathrm{II}} = \{(t, x) \mid 0 < t < T \land \|x\| < r^* (T - t)^{|\beta|}\}$,
satisfies $u(0, 0) = T^\alpha a$ for $T > 0$, and blows up at time $T$. -/
theorem typeIIEvenBlowupSolution_on_shrinking_cone_and_blowsUp {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk_even : Even k) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    let α : ℝ := -barenblattAlpha n k
    let β_abs : ℝ := barenblattBeta n k
    let r_star : ℝ := exactRadialCutoffRadius n k β_abs a
    let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | p.1 ∈ Set.Ioo 0 T ∧ ‖p.2‖ < r_star * (T - p.1) ^ β_abs}
    IsKHessianEvolutionSolutionOn n k Ω (typeIIEvenBlowupSolution n k T a) ∧
      (∀ t ∈ Set.Ioo 0 T,
        tsupport (typeIIEvenBlowupSolution n k T a t) =
          Metric.closedBall 0 (r_star * (T - t) ^ β_abs)) ∧
      (0 < T → typeIIEvenBlowupSolution n k T a 0 0 = T ^ α * a) ∧
      Tendsto (fun t ↦ typeIIEvenBlowupSolution n k T a t 0) (𝓝[<] T) atTop ∧
      BlowsUpAtTime T (typeIIEvenBlowupSolution n k T a) := by
  dsimp only
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  obtain ⟨hα_pos, hβ_pos, _⟩ := barenblatt_exponents_pos hk2 hkn
  set α : ℝ := -barenblattAlpha n k
  set β : ℝ := -barenblattBeta n k
  set β_abs : ℝ := barenblattBeta n k
  set r_star : ℝ := exactRadialCutoffRadius n k β_abs a
  have hα_neg : α < 0 := neg_lt_zero.mpr hα_pos
  have hb_eq : |α| / (n : ℝ) = β_abs := by
    dsimp only [α, β_abs]; rw [abs_neg, abs_of_pos hα_pos, barenblattAlpha_eq_n_mul_beta]
    field_simp [hn_pos.ne']
  have hβ_rel : β = α / (n : ℝ) := by
    dsimp only [α, β]; rw [barenblattAlpha_eq_n_mul_beta]; field_simp [hn_pos.ne']
  have hprof := exactRadialMinus_isRadialProfileODESolution_of_even_neg hk2 hkn hk_even
    hα_neg hβ_rel ha
  rw [hb_eq] at hprof
  have hsse : IsSelfSimilarExponent k α β (-1) := by
    have h1 := (isSelfSimilarExponent_iff _ _ _ _).mp (barenblatt_isSelfSimilarExponent hk2 hkn)
    rw [isSelfSimilarExponent_iff]; dsimp only [α, β]; linarith
  have hcone_raw := typeIISolution_isKHessianEvolutionSolutionOn (T := T)
    hsse Metric.isOpen_ball hprof.2.2.2.1 (fun ξ hξ ↦ (hprof.2.2.2.2 ξ hξ).2)
  have hmem_iff : ∀ p : ℝ × EuclideanSpace ℝ (Fin n), p.1 ∈ Set.Ioo 0 T →
      (((T - p.1) ^ β) • p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_star ↔
        ‖p.2‖ < r_star * (T - p.1) ^ β_abs) := fun p hp ↦ by
    have hτ : 0 < T - p.1 := sub_pos.mpr hp.2
    have hτ_pos : 0 < (T - p.1) ^ β_abs := Real.rpow_pos_of_pos hτ β_abs
    have hτ_inv : (T - p.1) ^ β = ((T - p.1) ^ β_abs)⁻¹ := Real.rpow_neg hτ.le β_abs
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hτ_inv,
      abs_of_pos (inv_pos.mpr hτ_pos), inv_mul_lt_iff₀ hτ_pos, mul_comm r_star]
  have hΩ_eq : {p : ℝ × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Set.Ioo 0 T ∧ ((T - p.1) ^ β) • p.2 ∈ Metric.ball 0 r_star} =
      {p : ℝ × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Set.Ioo 0 T ∧ ‖p.2‖ < r_star * (T - p.1) ^ β_abs} := by
    ext p; exact and_congr_right fun hp ↦ hmem_iff p hp
  rw [hΩ_eq] at hcone_raw
  have hcone := (isKHessianEvolutionSolutionOn_iff _ _ _ _).mp hcone_raw
  have hsupp : ∀ t ∈ Set.Ioo 0 T,
      tsupport (typeIIEvenBlowupSolution n k T a t) =
        Metric.closedBall 0 (r_star * (T - t) ^ β_abs) := fun t ht ↦ by
    have hτ : 0 < T - t := sub_pos.mpr ht.2
    have heq_bar : typeIIEvenBlowupSolution n k T a t =
        kBarenblattSolution n k (a ^ (((k : ℝ) - 1) / (k : ℝ))) (T - t) := by
      funext x
      have hdiv : ‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k) =
          (‖x‖ / (T - t) ^ barenblattBeta n k) ^ 2 := by
        rw [div_pow, ← Real.rpow_natCast ((T - t) ^ barenblattBeta n k), ← Real.rpow_mul hτ.le]
        congr 2; push_cast; ring
      simp only [typeIIEvenBlowupSolution, kBarenblattSolution, hdiv]
    rw [heq_bar]
    exact (kBarenblattSolution_support hk2 hkn (Real.rpow_pos_of_pos ha _) hτ).2.2
  have hpow_a := rpow_sub_one_div_rpow_self hk2 ha
  have haC_pos : 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) := Real.rpow_pos_of_pos ha _
  have hval0 : 0 < T → typeIIEvenBlowupSolution n k T a 0 0 = T ^ α * a := fun _ ↦ by
    simp only [typeIIEvenBlowupSolution, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, max_eq_left haC_pos.le, hpow_a, α]
  have hblow0 : Tendsto (fun t ↦ typeIIEvenBlowupSolution n k T a t 0) (𝓝[<] T) atTop := by
    refine ((tendsto_sub_rpow_neg_nhdsLT T hα_pos).atTop_mul_const ha).congr fun t ↦ ?_
    simp only [typeIIEvenBlowupSolution, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, sub_zero, max_eq_left haC_pos.le, hpow_a]
  rw [isKHessianEvolutionSolutionOn_iff]
  refine ⟨⟨hcone.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, hsupp, hval0, hblow0,
    blowsUpAtTime_of_tendsto_atTop 0 (tendsto_abs_atTop_atTop.comp hblow0)⟩
  · rw [show typeIIEvenBlowupSolution n k T a p.1 =
        typeIISolution T α β (exactProfileMinus n k β_abs a) p.1 from
      funext fun y ↦ (typeIIBlowupSolutions_eq_ansatz n k T a hp.1.2 y).1]
    exact hcone.2.1 p hp
  · have hev_t : (fun s ↦ typeIIEvenBlowupSolution n k T a s p.2) =ᶠ[𝓝 p.1]
        fun s ↦ typeIISolution T α β (exactProfileMinus n k β_abs a) s p.2 := by
      filter_upwards [Iio_mem_nhds hp.1.2] with s hs
      exact (typeIIBlowupSolutions_eq_ansatz n k T a hs p.2).1
    rw [show typeIIEvenBlowupSolution n k T a p.1 =
        typeIISolution T α β (exactProfileMinus n k β_abs a) p.1 from
      funext fun y ↦ (typeIIBlowupSolutions_eq_ansatz n k T a hp.1.2 y).1]
    exact (hcone.2.2 p hp).congr_of_eventuallyEq hev_t

/-- Global Type II blow-up solution for odd $k \ge 3$ (`lines 483–486`):
`typeIIOddBlowupSolution n k T a` is strictly positive on $(-\infty, T) \times \mathbb{R}^n$,
solves `IsKHessianEvolutionSolution n k (Set.Ioo 0 T)`, satisfies $u(0, 0) = T^\alpha a$ for
$T > 0$, and blows up pointwise at every $x \in \mathbb{R}^n$ (hence in $L^\infty$) as
$t \uparrow T$. -/
theorem typeIIOddBlowupSolution_isSolution_and_blowsUp {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    let α : ℝ := -barenblattAlpha n k
    (∀ t < T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < typeIIOddBlowupSolution n k T a t x) ∧
      IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (typeIIOddBlowupSolution n k T a) ∧
      (0 < T → typeIIOddBlowupSolution n k T a 0 0 = T ^ α * a) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun t ↦ typeIIOddBlowupSolution n k T a t x) (𝓝[<] T) atTop) ∧
      BlowsUpAtTime T (typeIIOddBlowupSolution n k T a) := by
  dsimp only
  obtain ⟨_, hk1_pos, hk_pos⟩ := cast_k_pos hk2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by omega : 1 ≤ k).trans hkn)
  obtain ⟨hα_pos, _, hγ_pos⟩ := barenblatt_exponents_pos hk2 hkn
  set α : ℝ := -barenblattAlpha n k
  set β : ℝ := -barenblattBeta n k
  set β_abs : ℝ := barenblattBeta n k
  have hα_neg : α < 0 := neg_lt_zero.mpr hα_pos
  have hb_eq : |α| / (n : ℝ) = β_abs := by
    dsimp only [α, β_abs]; rw [abs_neg, abs_of_pos hα_pos, barenblattAlpha_eq_n_mul_beta]
    field_simp [hn_pos.ne']
  have hβ_rel : β = α / (n : ℝ) := by
    dsimp only [α, β]; rw [barenblattAlpha_eq_n_mul_beta]; field_simp [hn_pos.ne']
  have hprof := (exactRadialPlus_isGlobalRadialProfileSolution hk2 hkn hα_neg hβ_rel ha).2
  rw [hb_eq] at hprof
  have hprof' := (isProfilePDESolution_iff _ _ _ _ _ _).mp hprof
  have hsse : IsSelfSimilarExponent k α β (-1) := by
    have h1 := (isSelfSimilarExponent_iff _ _ _ _).mp (barenblatt_isSelfSimilarExponent hk2 hkn)
    rw [isSelfSimilarExponent_iff]; dsimp only [α, β]; linarith
  have hevol_base := (isKHessianEvolutionSolution_iff _ _ _ _).mp
    (hprof.typeIISolution_isKHessianEvolutionSolution (T := T) hsse)
  have hpos_all : ∀ t < T, ∀ x : EuclideanSpace ℝ (Fin n),
      0 < typeIIOddBlowupSolution n k T a t x := fun t ht x ↦ by
    rw [(typeIIBlowupSolutions_eq_ansatz n k T a ht x).2]; simp only [typeIISolution_apply]
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (hprof'.2.2.1 _)
  have hevol : IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (typeIIOddBlowupSolution n k T a) := by
    rw [isKHessianEvolutionSolution_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · rw [show typeIIOddBlowupSolution n k T a t =
          typeIISolution T α β (exactProfilePlus n k β_abs a) t from
        funext fun y ↦ (typeIIBlowupSolutions_eq_ansatz n k T a ht.2 y).2]
      exact hevol_base.1 t ht
    · have hev_t : (fun s ↦ typeIIOddBlowupSolution n k T a s x) =ᶠ[𝓝 t]
          fun s ↦ typeIISolution T α β (exactProfilePlus n k β_abs a) s x := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        exact (typeIIBlowupSolutions_eq_ansatz n k T a hs x).2
      rw [show typeIIOddBlowupSolution n k T a t =
          typeIISolution T α β (exactProfilePlus n k β_abs a) t from
        funext fun y ↦ (typeIIBlowupSolutions_eq_ansatz n k T a ht.2 y).2]
      exact (hevol_base.2 t ht x).congr_of_eventuallyEq hev_t
  have hpow_a := rpow_sub_one_div_rpow_self hk2 ha
  have haC_pos : 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) := Real.rpow_pos_of_pos ha _
  have hval0 : 0 < T → typeIIOddBlowupSolution n k T a 0 0 = T ^ α * a := fun _ ↦ by
    simp only [typeIIOddBlowupSolution, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero, hpow_a, α]
  have hblow_all : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun t ↦ typeIIOddBlowupSolution n k T a t x) (𝓝[<] T) atTop := fun x ↦ by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_sub_rpow_neg_nhdsLT T hα_pos).atTop_mul_const ha)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
    have hτ : 0 < T - t := sub_pos.mpr ht
    have hnonneg : 0 ≤ barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k)) :=
      mul_nonneg hγ_pos.le (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hτ.le _))
    have hpow_le : a ≤
        (a ^ (((k : ℝ) - 1) / (k : ℝ)) +
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
      hpow_a.symm.trans_le (Real.rpow_le_rpow haC_pos.le (by linarith) (by positivity))
    dsimp only [Function.comp_def, typeIIOddBlowupSolution]
    exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hτ _).le
  refine ⟨hpos_all, hevol, hval0, hblow_all,
    blowsUpAtTime_of_tendsto_atTop 0 (tendsto_abs_atTop_atTop.comp (hblow_all 0))⟩

/-- Literal printed Type II blow-up formula at lines 485–486 of `arXiv:2305.19364v1` (with
inner exponent $a^{\frac{k}{k-1}}$ instead of $a^{\frac{k-1}{k}}$). -/
def typeIIPrintedFormula (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (T - t) ^ (-barenblattAlpha n k) *
    (a ^ ((k : ℝ) / ((k : ℝ) - 1)) +
      barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
      ((k : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `typeIIPrintedFormula`. -/
theorem typeIIPrintedFormula_def (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIPrintedFormula n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (a ^ ((k : ℝ) / ((k : ℝ) - 1)) +
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Pointwise evaluation of `typeIIPrintedFormula`. -/
@[simp, grind =]
theorem typeIIPrintedFormula_apply (n k : ℕ) (T a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIPrintedFormula n k T a t x =
      (T - t) ^ (-barenblattAlpha n k) *
        (a ^ ((k : ℝ) / ((k : ℝ) - 1)) +
          barenblattGamma n k * (‖x‖ ^ 2 / (T - t) ^ (2 * barenblattBeta n k))) ^
          ((k : ℝ) / ((k : ℝ) - 1)) :=
  (rfl)

/-- Source discrepancy witness (Section 4, lines 485–486 of `arXiv:2305.19364v1`): for $2 \le k
\le n$,
$T > 0$, $a > 0$, and $a \ne 1$, the printed inner exponent $a^{\frac{k}{k-1}}$ yields
$u(0, 0) = T^\alpha a^{(\frac{k}{k-1})^2} \ne T^\alpha a$, whereas replacing $a^{\frac{k}{k-1}}$
by $C = a^{\frac{k-1}{k}}$ (cf. Section 3, line 448) restores $u(0, 0) = T^\alpha a$. -/
theorem typeII_printed_exponent_discrepancy (n k : ℕ) (hk2 : 2 ≤ k)
    {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (ha1 : a ≠ 1) :
    typeIIPrintedFormula n k T a 0 0 =
        T ^ (-barenblattAlpha n k) * a ^ (((k : ℝ) / ((k : ℝ) - 1)) ^ 2) ∧
      typeIIPrintedFormula n k T a 0 0 ≠ T ^ (-barenblattAlpha n k) * a ∧
      typeIIEvenBlowupSolution n k T a 0 0 = T ^ (-barenblattAlpha n k) * a ∧
      typeIIOddBlowupSolution n k T a 0 0 = T ^ (-barenblattAlpha n k) * a := by
  obtain ⟨_, hk1_pos, _⟩ := cast_k_pos hk2
  have hT_pow_ne : T ^ (-barenblattAlpha n k) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hpow_printed :
      (a ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ ((k : ℝ) / ((k : ℝ) - 1)) =
        a ^ (((k : ℝ) / ((k : ℝ) - 1)) ^ 2) := by
    rw [← Real.rpow_mul ha.le, sq]
  have hprinted0 : typeIIPrintedFormula n k T a 0 0 =
      T ^ (-barenblattAlpha n k) * a ^ (((k : ℝ) / ((k : ℝ) - 1)) ^ 2) := by
    simp only [typeIIPrintedFormula, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero, hpow_printed]
  have hpow_corr := rpow_sub_one_div_rpow_self hk2 ha
  have haC_pos : 0 < a ^ (((k : ℝ) - 1) / (k : ℝ)) := Real.rpow_pos_of_pos ha _
  have heven0 : typeIIEvenBlowupSolution n k T a 0 0 = T ^ (-barenblattAlpha n k) * a := by
    simp only [typeIIEvenBlowupSolution, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, max_eq_left haC_pos.le, hpow_corr]
  have hodd0 : typeIIOddBlowupSolution n k T a 0 0 = T ^ (-barenblattAlpha n k) * a := by
    simp only [typeIIOddBlowupSolution, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero, hpow_corr]
  have hexp_ne : (((k : ℝ) / ((k : ℝ) - 1)) ^ 2) ≠ 1 := by
    have hgt1 : 1 < (k : ℝ) / ((k : ℝ) - 1) := by rw [one_lt_div hk1_pos]; linarith
    have h1 : (1 : ℝ) ^ 2 < ((k : ℝ) / ((k : ℝ) - 1)) ^ 2 :=
      pow_lt_pow_left₀ hgt1 zero_le_one two_ne_zero
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  have hne : typeIIPrintedFormula n k T a 0 0 ≠ T ^ (-barenblattAlpha n k) * a := by
    rw [hprinted0]; intro heq
    have ha_eq : a ^ (((k : ℝ) / ((k : ℝ) - 1)) ^ 2) = a ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact mul_left_cancel₀ hT_pow_ne heq
    exact hexp_ne ((Real.rpow_right_inj ha ha1).mp ha_eq)
  exact ⟨hprinted0, hne, heven0, hodd0⟩

end Papers.arxiv_2305_19364
end
