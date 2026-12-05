module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.StationaryAndMGF

/-!
# Real Poles, Moments, and Homogeneous Limit of the First Passage Time Distribution

Formalization of Section 3 and Appendix C of `arXiv:2305.14245v2`:
- Inverse quenched MGF $\phi_+^{-1}(s \mid 0)$, asymptotics as $s \to (-\alpha_-^2)^+$ and
  $s \to +\infty$, derivative positivity on the nonnegative locus, and the unique simple
  negative real pole $s_+^* \in (-\alpha_-^2, 0)$ for $0 < \alpha_- \le \alpha_+$.
- Real-analytic continuation across $s = -\alpha_+^2$ and explicit Appendix C counterexamples
  at $(\alpha_+, \alpha_-) = (1, 5)$ ($\alpha_-^2 - \alpha_+^2 > \pi^2$) and $(10, 10), s = -96$.
- First and second moments $\tau^{(1)}_+, \tau^{(2)}_+$ from derivatives of $\phi_+(s \mid 0)$
  at $s = 0$, MFPT positivity, ensemble variance nonnegativity, and the homogeneous limit.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 3
  (`eq:tau-def`–`eq:STD-def`), Appendix C (`ap:uni-pole`), and Appendix D (`ap:opt-poles`).
-/

public section
noncomputable section
namespace Papers.arxiv_2305_14245

open Filter Topology

/-! ### Inverse Quenched Moment Generating Function and Unique Real Pole -/

/-- Inverse quenched moment generating function $\phi_+^{-1}(s \mid 0)$. -/
def invMgfPlusOrigin (αPlus αMinus s : ℝ) : ℝ := (mgfPlusOrigin αPlus αMinus s)⁻¹

theorem invMgfPlusOrigin_def (αPlus αMinus s : ℝ) :
    invMgfPlusOrigin αPlus αMinus s = (mgfPlusOrigin αPlus αMinus s)⁻¹ := by rfl

theorem invMgfPlusOrigin_eq (αPlus αMinus s : ℝ) :
    invMgfPlusOrigin αPlus αMinus s =
      (αPlus ^ 2 + s * Real.cosh (Real.sqrt (s + αPlus ^ 2))) / (s + αPlus ^ 2) +
        (s * Real.sinh (Real.sqrt (s + αPlus ^ 2))) /
          (Real.sqrt (s + αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2)) := by
  rw [invMgfPlusOrigin_def, mgfPlusOrigin_def, inv_inv]

theorem invMgfPlusOrigin_eq_one_add {αPlus αMinus s : ℝ} (hs : -αPlus ^ 2 < s) :
    invMgfPlusOrigin αPlus αMinus s =
      1 + s * ((Real.cosh (Real.sqrt (s + αPlus ^ 2)) - 1) / (Real.sqrt (s + αPlus ^ 2)) ^ 2) +
        (s / Real.sqrt (s + αMinus ^ 2)) *
          (Real.sinh (Real.sqrt (s + αPlus ^ 2)) / Real.sqrt (s + αPlus ^ 2)) := by
  have hpos : 0 < s + αPlus ^ 2 := by linarith
  rw [invMgfPlusOrigin_eq, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring

@[simp]
theorem invMgfPlusOrigin_zero {αPlus αMinus : ℝ} (hαPlus : αPlus ≠ 0) :
    invMgfPlusOrigin αPlus αMinus 0 = 1 := by
  rw [invMgfPlusOrigin_eq]; simp [pow_ne_zero 2 hαPlus]

/-- Derivative formula $\partial_s \phi_+^{-1}(s \mid 0)$
for $s > \max(-\alpha_+^2, -\alpha_-^2)$. -/
def invMgfPlusOriginDeriv (αPlus αMinus s : ℝ) : ℝ :=
  let u := Real.sqrt (s + αPlus ^ 2); let v := Real.sqrt (s + αMinus ^ 2)
  ((Real.cosh u - 1) / u ^ 2 + s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4)) +
    ((s + 2 * αMinus ^ 2) / (2 * v ^ 3) * (Real.sinh u / u) +
      (s / v) * ((u * Real.cosh u - Real.sinh u) / (2 * u ^ 3)))

theorem invMgfPlusOriginDeriv_def (αPlus αMinus s : ℝ) :
    invMgfPlusOriginDeriv αPlus αMinus s =
      let u := Real.sqrt (s + αPlus ^ 2); let v := Real.sqrt (s + αMinus ^ 2)
      ((Real.cosh u - 1) / u ^ 2 + s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4)) +
        ((s + 2 * αMinus ^ 2) / (2 * v ^ 3) * (Real.sinh u / u) +
          (s / v) * ((u * Real.cosh u - Real.sinh u) / (2 * u ^ 3))) := by rfl

private theorem hasDerivAt_sqrt_shift {a s : ℝ} (hs : -a ^ 2 < s) :
    HasDerivAt (fun t ↦ Real.sqrt (t + a ^ 2)) (1 / (2 * Real.sqrt (s + a ^ 2))) s :=
  ((Real.hasDerivAt_sqrt (by linarith : s + a ^ 2 ≠ 0)).comp s
    ((hasDerivAt_id s).add_const (a ^ 2))).congr_deriv (by ring)

theorem hasDerivAt_invMgfPlusOrigin {αPlus αMinus s : ℝ}
    (hPlus : -αPlus ^ 2 < s) (hMinus : -αMinus ^ 2 < s) :
    HasDerivAt (invMgfPlusOrigin αPlus αMinus) (invMgfPlusOriginDeriv αPlus αMinus s) s := by
  set u := Real.sqrt (s + αPlus ^ 2); set v := Real.sqrt (s + αMinus ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu' := hasDerivAt_sqrt_shift hPlus; have hv' := hasDerivAt_sqrt_shift hMinus
  have hg1' := (((Real.hasDerivAt_cosh _).comp s hu').sub_const 1).div
    (hu'.pow 2) (pow_ne_zero 2 hu_pos.ne')
  have hsum := (((hasDerivAt_id s).mul hg1').const_add (1 : ℝ)).add
    (((hasDerivAt_id s).div hv' hv_pos.ne').mul
      (((Real.hasDerivAt_sinh _).comp s hu').div hu' hu_pos.ne'))
  have hev : (fun t ↦ 1 + t * ((Real.cosh (Real.sqrt (t + αPlus ^ 2)) - 1) /
      (Real.sqrt (t + αPlus ^ 2)) ^ 2) + (t / Real.sqrt (t + αMinus ^ 2)) *
      (Real.sinh (Real.sqrt (t + αPlus ^ 2)) / Real.sqrt (t + αPlus ^ 2))) =ᶠ[𝓝 s]
      invMgfPlusOrigin αPlus αMinus :=
    (eventually_gt_nhds hPlus).mono fun t ht ↦ (invMgfPlusOrigin_eq_one_add ht).symm
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hv_sq : v ^ 2 = s + αMinus ^ 2 := Real.sq_sqrt (by linarith)
  rw [invMgfPlusOriginDeriv_def]; dsimp only [id_eq, Function.comp_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  have hden : 1 * ((Real.cosh u - 1) / u ^ 2) + s * ((Real.sinh u * (1 / (2 * u)) * u ^ 2 -
      (Real.cosh u - 1) * ((2 : ℕ) * u ^ 1 * (1 / (2 * u)))) / (u ^ 2) ^ 2) +
    ((1 * v - s * (1 / (2 * v))) / v ^ 2 * (Real.sinh u / u) +
      s / v * ((Real.cosh u * (1 / (2 * u)) * u - Real.sinh u * (1 / (2 * u))) / u ^ 2)) =
    ((Real.cosh u - 1) / u ^ 2 + s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4)) +
      ((s + 2 * αMinus ^ 2) / (2 * v ^ 3) * (Real.sinh u / u) +
        (s / v) * ((u * Real.cosh u - Real.sinh u) / (2 * u ^ 3))) := by
    field_simp [hu_pos.ne', hv_pos.ne', pow_ne_zero 2 hu_pos.ne', pow_ne_zero 4 hu_pos.ne',
      pow_ne_zero 3 hv_pos.ne']
    linear_combination (2 * u ^ 3 * Real.sinh u) * hv_sq
  exact hden

private theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 < x → 0 < f' x) {u : ℝ} (hu : 0 < u) :
    0 < f u := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hpos x hx)
  simpa [hf0] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

private theorem mul_cosh_sub_sinh_pos {u : ℝ} (hu : 0 < u) : 0 < u * Real.cosh u - Real.sinh u :=
  pos_of_hasDerivAt_pos (by simp) (fun x ↦ (((hasDerivAt_id x).mul
    (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp))
    (fun x hx ↦ mul_pos hx (Real.sinh_pos_iff.mpr hx)) hu

private theorem mul_sinh_sub_two_cosh_pos {u : ℝ} (hu : 0 < u) :
    0 < u * Real.sinh u - 2 * (Real.cosh u - 1) :=
  pos_of_hasDerivAt_pos (by simp) (fun x ↦ (((hasDerivAt_id x).mul
    (Real.hasDerivAt_sinh x)).sub (((Real.hasDerivAt_cosh x).sub_const 1).const_mul
    (2 : ℝ))).congr_deriv (by simp; ring)) (fun _ hx ↦ mul_cosh_sub_sinh_pos hx) hu

private theorem two_mul_sinh (u : ℝ) : 2 * Real.sinh u = Real.exp u - Real.exp (-u) := by
  rw [Real.sinh_eq]; ring

private theorem two_mul_cosh (u : ℝ) : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by
  rw [Real.cosh_eq]; ring

private theorem exp_mul_exp_neg (u : ℝ) : Real.exp u * Real.exp (-u) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem three_halves_lt_of_two_sinh_lt {u : ℝ} (hu : 0 < u)
    (h : 2 * Real.sinh u < u * Real.cosh u) : 3 / 2 < u := by
  by_contra! hu32
  have hsum2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * u) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum2
  have hid_e : 2 * (Real.exp u * (2 * Real.sinh u - u * Real.cosh u)) =
      (2 - u) * Real.exp (2 * u) - (2 + u) := by
    linear_combination (2 * Real.exp u) * two_mul_sinh u - (u * Real.exp u) * two_mul_cosh u -
      (2 + u) * exp_mul_exp_neg u - (2 - u) * (by rw [two_mul, Real.exp_add] :
        Real.exp (2 * u) = Real.exp u * Real.exp u)
  have : 0 < u * (2 + 2 * u - 2 * u ^ 2) := by nlinarith [sq u]
  have := mul_le_mul_of_nonneg_left hsum2 (by linarith : 0 ≤ 2 - u)
  linarith [(mul_pos_iff_of_pos_left (Real.exp_pos u)).mp (by linarith :
    0 < Real.exp u * (2 * Real.sinh u - u * Real.cosh u))]

private theorem exp_sub_one_sinh_bound {u : ℝ} (hu : 3 / 2 < u) :
    0 ≤ ((Real.exp u - 1) ^ 2 - u * Real.sinh u) * Real.sinh u -
      2 * (Real.exp u - 1) * (u * Real.cosh u - 2 * Real.sinh u) := by
  have hu_pos : 0 < u := by linarith
  have hsum4 := Real.sum_le_exp_of_nonneg hu_pos.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum4
  set E := Real.exp u; set e := Real.exp (-u)
  have he_pos : 0 < e := Real.exp_pos (-u)
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
  have hE_gt4 : 4 < E := by nlinarith [sq u]
  have hE_lin : 5 * u / 2 - 1 < E := by nlinarith [sq u]
  have hid : 2 * (((E - 1) ^ 2 - u * Real.sinh u) * Real.sinh u -
      2 * (E - 1) * (u * Real.cosh u - 2 * Real.sinh u)) =
      E ^ 2 * (E - (5 * u / 2 - 2)) + ((2 * u - 4) * E - (u + 2)) +
        e * (2 * u + 3 - u * e / 2) := by
    linear_combination (((E - 1) ^ 2 - u * Real.sinh u) - u * (E - e) / 2 + 4 * (E - 1)) *
        two_mul_sinh u - (2 * u * (E - 1)) * two_mul_cosh u + (-E - 2 - u) * exp_mul_exp_neg u
  have : 4 * E ≤ E ^ 2 * (E - (5 * u / 2 - 2)) := by nlinarith [sq E]
  have : 0 ≤ e * (2 * u + 3 - u * e / 2) := mul_nonneg he_pos.le (by nlinarith)
  nlinarith

private theorem t1_bound_id {u s : ℝ} (hu : 0 < u) :
    ((Real.cosh u - 1) / u ^ 2 + s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4)) *
      (2 * u ^ 2 * (Real.exp u - 1)) - ((Real.exp u - 1) ^ 2 - u * Real.sinh u) =
      ((u ^ 2 + s * (Real.exp u - 1)) * (u * Real.sinh u - 2 * (Real.cosh u - 1))) / u ^ 2 := by
  field_simp [hu.ne']
  linear_combination (u ^ 2 * Real.exp u) * two_mul_cosh u + u ^ 2 * exp_mul_exp_neg u

/-- Positivity of $\partial_s \phi_+^{-1}(s \mid 0)$ whenever $0 < \alpha_- \le \alpha_+$,
$s > -\alpha_-^2$, and $\phi_+^{-1}(s \mid 0) \ge 0$ (in particular at any pole $s_+^*$). -/
theorem deriv_invMgfPlusOrigin_pos_of_nonneg {αPlus αMinus s : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) (hs : -αMinus ^ 2 < s)
    (hval : 0 ≤ invMgfPlusOrigin αPlus αMinus s) :
    0 < deriv (invMgfPlusOrigin αPlus αMinus) s := by
  have hPlus : -αPlus ^ 2 < s := by nlinarith
  rw [(hasDerivAt_invMgfPlusOrigin hPlus hs).deriv, invMgfPlusOriginDeriv_def]; dsimp only
  set u := Real.sqrt (s + αPlus ^ 2); set v := Real.sqrt (s + αMinus ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hcosh1 := Real.one_lt_cosh.mpr hu_pos.ne'; have hsinh0 := Real.sinh_pos_iff.mpr hu_pos
  have hpsi1 := mul_sinh_sub_two_cosh_pos hu_pos; have hpsi2 := mul_cosh_sub_sinh_pos hu_pos
  by_cases hs0 : 0 ≤ s
  · have : 0 < Real.cosh u - 1 := sub_pos.mpr hcosh1; have : 0 < s + 2 * αMinus ^ 2 := by positivity
    exact add_pos (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
      (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  · push Not at hs0
    have hval1 : 0 ≤ 1 + s * ((Real.cosh u - 1) / u ^ 2) + (s / v) * (Real.sinh u / u) := by
      have hv0 := hval; rwa [invMgfPlusOrigin_eq_one_add hPlus] at hv0
    have hval_u : 0 ≤ u ^ 2 + s * (Real.exp u - 1) := by
      have hcmp : (s / v) * (Real.sinh u / u) ≤ (s / u) * (Real.sinh u / u) := by
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonpos_left (inv_anti₀ hv_pos (Real.sqrt_le_sqrt (by nlinarith))) hs0.le)
          (by positivity)
      have hid : (1 + s * ((Real.cosh u - 1) / u ^ 2) + (s / u) * (Real.sinh u / u)) * u ^ 2 =
          u ^ 2 + s * (Real.exp u - 1) := by
        rw [← Real.sinh_add_cosh u]; field_simp [hu_pos.ne']; ring
      nlinarith [sq_pos_of_pos hu_pos]
    have hexp1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
    have hT1_lb : ((Real.exp u - 1) ^ 2 - u * Real.sinh u) / (2 * u ^ 2 * (Real.exp u - 1)) ≤
        (Real.cosh u - 1) / u ^ 2 +
          s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4) := by
      rw [div_le_iff₀ (by positivity)]; have := t1_bound_id (s := s) hu_pos
      have : 0 ≤ (u ^ 2 + s * (Real.exp u - 1)) * (u * Real.sinh u - 2 * (Real.cosh u - 1)) /
          u ^ 2 := by positivity
      linarith
    have hT1_pos : 0 < (Real.cosh u - 1) / u ^ 2 +
        s * (u * Real.sinh u - 2 * (Real.cosh u - 1)) / (2 * u ^ 4) := by
      have : Real.sinh u < Real.exp u - 1 := by rw [← Real.sinh_add_cosh u]; linarith
      have : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu_pos.ne']
      exact lt_of_lt_of_le (div_pos (sub_pos.mpr (by nlinarith [sq (Real.exp u - 1)]))
        (by positivity)) hT1_lb
    set w := u * Real.cosh u - 2 * Real.sinh u
    have hT2_lb : s * w / (2 * u ^ 3 * v) <
        (s + 2 * αMinus ^ 2) / (2 * v ^ 3) * (Real.sinh u / u) +
          (s / v) * ((u * Real.cosh u - Real.sinh u) / (2 * u ^ 3)) := by
      rw [← sub_pos]; have hv_sq : v ^ 2 = s + αMinus ^ 2 := Real.sq_sqrt (by linarith)
      have hvu2 : v ^ 2 ≤ u ^ 2 := by rw [hv_sq, Real.sq_sqrt (by linarith)]; nlinarith
      have hid2 : (s + 2 * αMinus ^ 2) / (2 * v ^ 3) * (Real.sinh u / u) +
            (s / v) * ((u * Real.cosh u - Real.sinh u) / (2 * u ^ 3)) -
            s * w / (2 * u ^ 3 * v) =
          ((2 * u ^ 2 * v ^ 2 + s * (v ^ 2 - u ^ 2)) * Real.sinh u) / (2 * u ^ 3 * v ^ 3) := by
        dsimp only [w]; field_simp [hu_pos.ne', hv_pos.ne']
        linear_combination -(2 * u ^ 2 * Real.sinh u) * hv_sq
      have : 0 < 2 * u ^ 2 * v ^ 2 + s * (v ^ 2 - u ^ 2) := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hs0.le (sub_nonpos.mpr hvu2)]
      rw [hid2]; positivity
    by_cases hsign : w ≤ 0
    · have : 0 ≤ s * w / (2 * u ^ 3 * v) :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos hs0.le hsign) (by positivity)
      linarith
    · push Not at hsign
      have hsv_bound : -s / v < 2 * u / Real.sinh u := by
        have : s * ((Real.cosh u - 1) / u ^ 2) < 0 := mul_neg_of_neg_of_pos hs0 (by positivity)
        have hlt1 : -(s / v) * (Real.sinh u / u) < 1 := by linarith
        have h := mul_lt_mul_of_pos_right hlt1 hu_pos
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ hu_pos.ne'] at h; rw [lt_div_iff₀ hsinh0]
        linarith [mul_pos hu_pos hsinh0,
          show (-s / v) * Real.sinh u = -(s / v) * Real.sinh u by ring]
      have hT2_lb2 : -(w / (u ^ 2 * Real.sinh u)) < s * w / (2 * u ^ 3 * v) := by
        have hm := mul_lt_mul_of_pos_right hsv_bound (by positivity : 0 < w / (2 * u ^ 3))
        have hr : (2 * u / Real.sinh u) * (w / (2 * u ^ 3)) = w / (u ^ 2 * Real.sinh u) := by
          field_simp [hu_pos.ne', hsinh0.ne']
        linarith [show (-s / v) * (w / (2 * u ^ 3)) = -(s * w / (2 * u ^ 3 * v)) by ring]
      have hnum_final :=
        exp_sub_one_sinh_bound (three_halves_lt_of_two_sinh_lt hu_pos (sub_pos.mp hsign))
      have hnn : 0 ≤ (((Real.exp u - 1) ^ 2 - u * Real.sinh u) * Real.sinh u -
          2 * (Real.exp u - 1) * w) / (2 * u ^ 2 * (Real.exp u - 1) * Real.sinh u) := by positivity
      have hfinal : 0 ≤ ((Real.exp u - 1) ^ 2 - u * Real.sinh u) / (2 * u ^ 2 * (Real.exp u - 1)) -
          w / (u ^ 2 * Real.sinh u) := by
        convert hnn using 1
        field_simp [hu_pos.ne', hsinh0.ne', (show Real.exp u - 1 ≠ 0 by linarith)]
      linarith

private theorem tendsto_sqrt_shift_nhdsGT (a : ℝ) :
    Tendsto (fun s ↦ Real.sqrt (s + a ^ 2)) (𝓝[>] (-a ^ 2)) (𝓝[>] 0) := by
  have h0 : Tendsto (fun s : ℝ ↦ s + a ^ 2) (𝓝 (-a ^ 2)) (𝓝 (-a ^ 2 + a ^ 2)) :=
    tendsto_id.add tendsto_const_nhds
  rw [neg_add_cancel] at h0
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (h0.mono_left nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hs])

theorem tendsto_invMgfPlusOrigin_atBot {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    Tendsto (invMgfPlusOrigin αPlus αMinus) (𝓝[>] (-αMinus ^ 2)) atBot := by
  have h3 := tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_shift_nhdsGT αMinus)
  have h4 : Tendsto (fun s ↦ (1 : ℝ) - (αMinus ^ 2 / 2) * (Real.sqrt (s + αMinus ^ 2))⁻¹)
      (𝓝[>] (-αMinus ^ 2)) atBot := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (h3.const_mul_atTop (by positivity)))
  refine tendsto_atBot_mono' (𝓝[>] (-αMinus ^ 2)) ?_ h4
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (by nlinarith : -αMinus ^ 2 < -αMinus ^ 2 / 2))] with
    s hs1 hs2
  have hs1' : -αMinus ^ 2 < s := Set.mem_Ioi.mp hs1
  rw [invMgfPlusOrigin_eq_one_add (by nlinarith)]
  set u := Real.sqrt (s + αPlus ^ 2); set v := Real.sqrt (s + αMinus ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have := Real.one_le_cosh u
  have hsu_ge : 1 ≤ Real.sinh u / u := (one_le_div hu_pos).mpr (Real.self_lt_sinh_iff.mpr hu_pos).le
  have hs_lt0 : s < 0 := by nlinarith
  have ht1 : s * ((Real.cosh u - 1) / u ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs_lt0.le (by positivity)
  have ht2 : (s / v) * (Real.sinh u / u) ≤ -(αMinus ^ 2 / 2) * v⁻¹ := by
    rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonpos_left hsu_ge (mul_nonpos_of_nonpos_of_nonneg hs_lt0.le
      (by positivity : 0 ≤ v⁻¹))
    have := mul_le_mul_of_nonneg_right (by linarith : s ≤ -(αMinus ^ 2 / 2))
      (by positivity : 0 ≤ v⁻¹)
    linarith
  linarith

theorem tendsto_invMgfPlusOrigin_atTop {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (_hα : αMinus ≤ αPlus) :
    Tendsto (invMgfPlusOrigin αPlus αMinus) atTop atTop := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (Real.tendsto_sqrt_atTop.atTop_div_const h2))
  filter_upwards [eventually_ge_atTop (αMinus ^ 2)] with s hs
  have hs_pos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos hαMinus) hs
  rw [invMgfPlusOrigin_eq_one_add (by nlinarith [sq_nonneg αMinus])]
  set u := Real.sqrt (s + αPlus ^ 2); set v := Real.sqrt (s + αMinus ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have := Real.one_le_cosh u
  have hsu_ge : 1 ≤ Real.sinh u / u := (one_le_div hu_pos).mpr (Real.self_lt_sinh_iff.mpr hu_pos).le
  have ht1 : 0 ≤ s * ((Real.cosh u - 1) / u ^ 2) := by positivity
  have hv_le : v ≤ Real.sqrt 2 * Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsv_ge : Real.sqrt s / Real.sqrt 2 ≤ s / v := by
    rw [div_le_div_iff₀ h2 hv_pos]
    calc Real.sqrt s * v ≤ Real.sqrt s * (Real.sqrt 2 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hv_le (Real.sqrt_nonneg s)
      _ = s * Real.sqrt 2 := by rw [mul_left_comm, Real.mul_self_sqrt hs_pos.le]; ring
  nlinarith [div_pos hs_pos hv_pos]

theorem deriv_invMgfPlusOrigin_pos_at_root {αPlus αMinus s : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) (hs : -αMinus ^ 2 < s)
    (hroot : invMgfPlusOrigin αPlus αMinus s = 0) :
    0 < deriv (invMgfPlusOrigin αPlus αMinus) s :=
  deriv_invMgfPlusOrigin_pos_of_nonneg hαMinus hα hs hroot.ge

private theorem no_two_roots_Ioi {αPlus αMinus s₁ s₂ : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) (hs₁ : -αMinus ^ 2 < s₁) (hlt : s₁ < s₂)
    (hf₁ : invMgfPlusOrigin αPlus αMinus s₁ = 0)
    (hf₂ : invMgfPlusOrigin αPlus αMinus s₂ = 0) : False := by
  let f := invMgfPlusOrigin αPlus αMinus
  have hcont : ContinuousOn f (Set.Icc s₁ s₂) := fun x hx ↦
    (hasDerivAt_invMgfPlusOrigin (by nlinarith [hx.1]) (lt_of_lt_of_le hs₁ hx.1)).continuousAt
      |>.continuousWithinAt
  have hd1 := hasDerivAt_invMgfPlusOrigin (αPlus := αPlus) (αMinus := αMinus) (by nlinarith) hs₁
  have hpos1 : 0 < invMgfPlusOriginDeriv αPlus αMinus s₁ := by
    have h1 := deriv_invMgfPlusOrigin_pos_at_root hαMinus hα hs₁ hf₁; rwa [hd1.deriv] at h1
  have hsub1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (s₁ + t) := by
    have hev := (hd1.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).eventually (eventually_gt_nhds hpos1)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht_slope ht_gt
    rw [smul_eq_mul, hf₁, sub_zero] at ht_slope
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp ht_gt))).mp ht_slope
  obtain ⟨t, ht_pos, ht_gt, ht_lt⟩ := (hsub1.and (Filter.Eventually.and self_mem_nhdsWithin
    (nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr hlt))))).exists
  obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlt.le) hcont
  have hy_le : f (s₁ + t) ≤ f m := hm_max ⟨by linarith [Set.mem_Ioi.mp ht_gt], by linarith⟩
  have hm_pos : 0 < deriv f m := deriv_invMgfPlusOrigin_pos_of_nonneg hαMinus hα
    (lt_of_lt_of_le hs₁ hm_mem.1) (by linarith)
  have hm_ne1 : m ≠ s₁ := fun h ↦ by subst h; change f m = 0 at hf₁; linarith
  have hm_ne2 : m ≠ s₂ := fun h ↦ by subst h; change f m = 0 at hf₂; linarith
  have hzero : deriv f m = 0 := (hm_max.isLocalMax (Icc_mem_nhds
    (lt_of_le_of_ne hm_mem.1 hm_ne1.symm) (lt_of_le_of_ne hm_mem.2 hm_ne2))).deriv_eq_zero
  linarith

theorem existsUnique_realPolePlus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    ∃! s ∈ Set.Ioo (-αMinus ^ 2) 0, invMgfPlusOrigin αPlus αMinus s = 0 := by
  have hαPlus : 0 < αPlus := lt_of_lt_of_le hαMinus hα
  have hcont : ContinuousOn (invMgfPlusOrigin αPlus αMinus) (Set.Ioi (-αMinus ^ 2)) := fun s hs ↦
    (hasDerivAt_invMgfPlusOrigin (by nlinarith [Set.mem_Ioi.mp hs]) hs).continuousAt
      |>.continuousWithinAt
  obtain ⟨a, ha_neg, ha_gt, ha_lt0⟩ := ((tendsto_invMgfPlusOrigin_atBot hαMinus hα).eventually
    (eventually_lt_atBot (0 : ℝ))).and (Filter.Eventually.and self_mem_nhdsWithin
    (nhdsWithin_le_nhds (eventually_lt_nhds (by nlinarith : -αMinus ^ 2 < 0)))) |>.exists
  have ha_gt' : -αMinus ^ 2 < a := Set.mem_Ioi.mp ha_gt
  have h0 : invMgfPlusOrigin αPlus αMinus 0 = 1 := invMgfPlusOrigin_zero hαPlus.ne'
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Ioo ha_lt0.le
    (hcont.mono (fun x hx ↦ lt_of_lt_of_le ha_gt' hx.1)) ⟨ha_neg, by linarith⟩
  refine ⟨s₀, ⟨⟨lt_trans ha_gt' hs₀_mem.1, hs₀_mem.2⟩, hs₀_eq⟩, fun s₁ ⟨hs₁_mem, hs₁_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s₁ s₀ with hlt | rfl | hgt
  · exact absurd (no_two_roots_Ioi hαMinus hα hs₁_mem.1 hlt hs₁_eq hs₀_eq) id
  · rfl
  · exact absurd (no_two_roots_Ioi hαMinus hα (lt_trans ha_gt' hs₀_mem.1) hgt hs₀_eq hs₁_eq) id

/-! ### Real-Analytic Continuation and Appendix C Counterexamples -/

/-- Real-analytic continuation of $\phi_+^{-1}(s \mid 0)$ across $s = -\alpha_+^2$
onto $(-\alpha_-^2, \infty)$. -/
def invMgfPlusAnalytic (αPlus αMinus s : ℝ) : ℝ :=
  if 0 ≤ s + αPlus ^ 2 then invMgfPlusOrigin αPlus αMinus s
  else (αPlus ^ 2 + s * Real.cos (Real.sqrt (-s - αPlus ^ 2))) / (s + αPlus ^ 2) +
    s * Real.sin (Real.sqrt (-s - αPlus ^ 2)) /
      (Real.sqrt (-s - αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2))

theorem invMgfPlusAnalytic_def (αPlus αMinus s : ℝ) :
    invMgfPlusAnalytic αPlus αMinus s =
      if 0 ≤ s + αPlus ^ 2 then invMgfPlusOrigin αPlus αMinus s
      else (αPlus ^ 2 + s * Real.cos (Real.sqrt (-s - αPlus ^ 2))) / (s + αPlus ^ 2) +
        s * Real.sin (Real.sqrt (-s - αPlus ^ 2)) /
          (Real.sqrt (-s - αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2)) := by rfl

@[simp]
theorem invMgfPlusAnalytic_of_nonneg {αPlus αMinus s : ℝ} (hs : 0 ≤ s + αPlus ^ 2) :
    invMgfPlusAnalytic αPlus αMinus s = invMgfPlusOrigin αPlus αMinus s := by
  simp [invMgfPlusAnalytic, hs]

@[simp]
theorem invMgfPlusAnalytic_of_neg {αPlus αMinus s : ℝ} (hs : s + αPlus ^ 2 < 0) :
    invMgfPlusAnalytic αPlus αMinus s =
      (αPlus ^ 2 + s * Real.cos (Real.sqrt (-s - αPlus ^ 2))) / (s + αPlus ^ 2) +
        s * Real.sin (Real.sqrt (-s - αPlus ^ 2)) /
          (Real.sqrt (-s - αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2)) := by
  simp [invMgfPlusAnalytic, not_le.mpr hs]

theorem tendsto_invMgfPlusAnalytic_counterexample_atTop :
    Tendsto (invMgfPlusAnalytic 1 5) (𝓝[>] (-25 : ℝ)) atTop := by
  have hsqrt24_gt : Real.pi < Real.sqrt 24 :=
    lt_trans Real.pi_lt_d2 (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hsqrt24_lt : Real.sqrt 24 < 2 * Real.pi := by
    have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (24 : ℝ) < 5 ^ 2)
    linarith [Real.pi_gt_d2]
  have hsin24_neg : Real.sin (Real.sqrt 24) < 0 := by
    have h3 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.sqrt 24 - Real.pi)
      (by linarith : Real.sqrt 24 - Real.pi < Real.pi)
    rw [Real.sin_sub_pi] at h3; linarith
  let numFn : ℝ → ℝ := fun s ↦ s * Real.sin (Real.sqrt (-s - 1)) / Real.sqrt (-s - 1)
  have hnum_cont : ContinuousAt numFn (-25) := by
    have h1 : (-(-25 : ℝ) - 1) ≠ 0 := by norm_num
    have h2 : Real.sqrt (-(-25 : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fun_prop (disch := assumption)
  have hnum_pos : 0 < numFn (-25) := by
    have hval : numFn (-25) = -25 * Real.sin (Real.sqrt 24) / Real.sqrt 24 := by
      simp [numFn]; norm_num
    rw [hval]; exact div_pos (by nlinarith) (Real.sqrt_pos.mpr (by norm_num))
  have h3 : Tendsto (fun s : ℝ ↦ (Real.sqrt (s + 25))⁻¹) (𝓝[>] (-25 : ℝ)) atTop := by
    convert tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_shift_nhdsGT 5) using 2 <;> norm_num
  refine tendsto_atTop_mono' (𝓝[>] (-25 : ℝ)) ?_
    ((tendsto_const_nhds (x := (-2 : ℝ))).add_atTop (h3.const_mul_atTop (half_pos hnum_pos)))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (-25 : ℝ) < -3)),
    hnum_cont.continuousWithinAt.eventually (eventually_ge_nhds (half_lt_self hnum_pos))] with
    s hs_gt hs_lt hnum_ge
  have hs_gt' : -25 < s := Set.mem_Ioi.mp hs_gt
  rw [invMgfPlusAnalytic_of_neg (by linarith)]; norm_num only [one_pow]
  have hterm1 : -2 ≤ (1 + s * Real.cos (Real.sqrt (-s - 1))) / (s + 1) := by
    rw [le_div_iff_of_neg (by linarith)]; have := Real.neg_one_le_cos (Real.sqrt (-s - 1))
    nlinarith
  have hterm2 : (numFn (-25) / 2) * (Real.sqrt (s + 25))⁻¹ ≤
      s * Real.sin (Real.sqrt (-s - 1)) / (Real.sqrt (-s - 1) * Real.sqrt (s + 25)) := by
    rw [show s * Real.sin (Real.sqrt (-s - 1)) / (Real.sqrt (-s - 1) * Real.sqrt (s + 25)) =
      numFn s * (Real.sqrt (s + 25))⁻¹ by dsimp only [numFn]; ring]
    exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  linarith

private theorem trig_bounds_counterexample :
    Real.cos 3 ≤ -98 / 100 ∧ 139 / 1000 ≤ Real.sin 3 ∧
      -43 / 100 < Real.cos 2 ∧ Real.cos 2 < 0 ∧ Real.sin 2 < 912 / 1000 := by
  have hpi_gt := Real.pi_gt_d2; have hpi_lt := Real.pi_lt_d2
  set t := 2 - Real.pi / 2
  have ht_gt : 425 / 1000 < t := by dsimp [t]; linarith
  have ht_lt : t < 43 / 100 := by dsimp [t]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi - 3); rw [Real.cos_pi_sub] at h1
    have := pow_le_pow_left₀ (by linarith) (by linarith : Real.pi - 3 ≤ 15 / 100) 2; linarith
  · have h1 := Real.sin_gt_sub_cube (x := Real.pi - 3) (by linarith); rw [Real.sin_pi_sub] at h1
    have := pow_le_pow_left₀ (by linarith) (by linarith : Real.pi - 3 ≤ 15 / 100) 3; linarith
  · have := Real.sin_sub_pi_div_two 2; have := Real.sin_lt (x := t) (by linarith); linarith
  · have := Real.sin_sub_pi_div_two 2
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t) (by linarith : t < Real.pi); linarith
  · have h1 : Real.sin 2 = Real.cos t := by have := Real.cos_sub_pi_div_two 2; linarith
    have h2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have hmul := Real.cos_two_mul (t / 2); have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hmul; linarith
    have := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
    have := pow_le_pow_left₀ (by linarith) (by linarith : t / 2 ≤ 215 / 1000) 3
    have h5s : 210 / 1000 < Real.sin (t / 2) := by linarith
    have := pow_le_pow_left₀ (by norm_num) h5s.le 2; linarith

theorem erratum_appendixB_counterexample :
    Tendsto (invMgfPlusAnalytic 1 5) (𝓝[>] (-25 : ℝ)) atTop ∧
      invMgfPlusAnalytic 1 5 (-10) < invMgfPlusAnalytic 1 5 (-5) ∧
      invMgfPlusAnalytic 1 5 (-5) < 0 ∧
      0 < invMgfPlusAnalytic 1 5 (-20) := by
  obtain ⟨hcos3, hsin3, hcos2, hcos2_neg, hsin2⟩ := trig_bounds_counterexample
  have hpi_gt := Real.pi_gt_d2; have hpi_lt := Real.pi_lt_d2
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval5 : invMgfPlusAnalytic 1 5 (-5) =
      (1 + -5 * Real.cos 2) / -4 + -5 * Real.sin 2 / (2 * Real.sqrt 20) := by
    rw [invMgfPlusAnalytic_of_neg (by norm_num)]
    norm_num only [one_pow, sub_neg_eq_add, show (-5 : ℝ) + 1 = -4 by norm_num,
      show (5 : ℝ) - 1 = 4 by norm_num, show (-5 : ℝ) + 5 ^ 2 = 20 by norm_num, h4]
  have hsin2_pos : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have h5_neg : invMgfPlusAnalytic 1 5 (-5) < 0 := by
    rw [hval5]
    have := div_neg_of_pos_of_neg (by linarith : 0 < 1 + -5 * Real.cos 2)
      (by norm_num : (-4 : ℝ) < 0)
    have := div_neg_of_neg_of_pos (by linarith : -5 * Real.sin 2 < 0)
      (by positivity : 0 < 2 * Real.sqrt 20)
    linarith
  refine ⟨tendsto_invMgfPlusAnalytic_counterexample_atTop, ?_, h5_neg, ?_⟩
  · have h10 : invMgfPlusAnalytic 1 5 (-10) < -13 / 10 := by
      rw [invMgfPlusAnalytic_of_neg (by norm_num)]
      norm_num only [one_pow, sub_neg_eq_add, show (-10 : ℝ) + 1 = -9 by norm_num,
        show (10 : ℝ) - 1 = 9 by norm_num, show (-10 : ℝ) + 5 ^ 2 = 15 by norm_num, h9]
      have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (15 : ℝ) < 4 ^ 2)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15)
      have ha : (1 + -10 * Real.cos 3) / -9 ≤ -108 / 90 := by
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      have hb : -10 * Real.sin 3 / (3 * Real.sqrt 15) ≤ -139 / 1200 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have h5 : -13 / 10 < invMgfPlusAnalytic 1 5 (-5) := by
      rw [hval5]; have := Real.lt_sqrt_of_sq_lt (by norm_num : (447 / 100 : ℝ) ^ 2 < 20)
      have ha : -315 / 400 < (1 + -5 * Real.cos 2) / -4 := by
        rw [lt_div_iff_of_neg (by norm_num)]; linarith
      have hb : -511 / 1000 < -5 * Real.sin 2 / (2 * Real.sqrt 20) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
  · rw [invMgfPlusAnalytic_of_neg (by norm_num)]
    set u := Real.sqrt (-(-20 : ℝ) - 1 ^ 2); set v := Real.sqrt (-20 + 5 ^ 2)
    have hu_gt : 435 / 100 < u := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hu_lt : u < 436 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hv_lt : v < 224 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by norm_num)
    have hsinu : Real.sin u < -89 / 100 := by
      have h3 := Real.sin_gt_sub_cube (x := u - Real.pi) (by linarith); rw [Real.sin_sub_pi] at h3
      have := pow_le_pow_left₀ (by linarith) (by linarith : u - Real.pi ≤ 122 / 100) 3; linarith
    have ha : -21 / 19 ≤ (1 ^ 2 + (-20 : ℝ) * Real.cos u) / (-20 + 1 ^ 2) := by
      rw [le_div_iff_of_neg (by norm_num)]; have := Real.neg_one_le_cos u; linarith
    have hb : 178 / 100 ≤ (-20 : ℝ) * Real.sin u / (u * v) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith

theorem erratum_appendixB_deriv_neg :
    deriv (invMgfPlusOrigin 10 10) (-96) < 0 := by
  rw [(hasDerivAt_invMgfPlusOrigin (by norm_num) (by norm_num)).deriv, invMgfPlusOriginDeriv_def]
  dsimp only
  have h4 : Real.sqrt (-96 + (10 : ℝ) ^ 2) = 2 := by
    rw [show (-96 + (10 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hid : ((Real.cosh 2 - 1) / 2 ^ 2 + (-96) * (2 * Real.sinh 2 - 2 * (Real.cosh 2 - 1)) /
      (2 * 2 ^ 4)) + ((-96 + 2 * 10 ^ 2) / (2 * 2 ^ 3) * (Real.sinh 2 / 2) +
      (-96 / 2) * ((2 * Real.cosh 2 - Real.sinh 2) / (2 * 2 ^ 3))) = (Real.exp 2 - 25) / 4 := by
    rw [← Real.sinh_add_cosh 2]; ring
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hle : (1 : ℝ) / 2 ≤ (Real.exp (1 / 2))⁻¹ := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (1 / 2)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this; linarith
  have hexp2 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by
    calc Real.exp 2 = Real.exp ((4 : ℕ) * (1 / 2 : ℝ)) := by norm_num
      _ = Real.exp (1 / 2) ^ 4 := Real.exp_nat_mul (1 / 2) 4
  have := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4; linarith

/-! ### First and Second Moments from Derivatives of $\phi_+(s \mid 0)$ and Homogeneous Limit -/

theorem hasDerivAt_mgfPlusOrigin_zero {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    HasDerivAt (mgfPlusOrigin αPlus αMinus) (-mfptPlus αPlus αMinus) 0 := by
  have hg := hasDerivAt_invMgfPlusOrigin (αPlus := αPlus) (αMinus := αMinus) (s := 0)
    (by nlinarith) (by nlinarith)
  have hg0 : invMgfPlusOrigin αPlus αMinus 0 = 1 := invMgfPlusOrigin_zero hαPlus.ne'
  have hinv := hg.inv (by rw [hg0]; exact one_ne_zero)
  change HasDerivAt (fun s ↦ (invMgfPlusOrigin αPlus αMinus s)⁻¹) _ 0 at hinv
  have heq : (fun s ↦ (invMgfPlusOrigin αPlus αMinus s)⁻¹) = mgfPlusOrigin αPlus αMinus := by
    ext s; rw [invMgfPlusOrigin_def, inv_inv]
  rw [heq] at hinv; refine hinv.congr_deriv ?_
  rw [hg0, invMgfPlusOriginDeriv_def, mfptPlus_def]; dsimp only
  simp only [zero_add, Real.sqrt_sq hαPlus.le, Real.sqrt_sq hαMinus.le]
  field_simp [hαPlus.ne', hαMinus.ne']
  ring

theorem hasDerivAt_deriv_mgfPlusOrigin_zero {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    HasDerivAt (deriv (mgfPlusOrigin αPlus αMinus)) (secondMomentPlus αPlus αMinus) 0 := by
  have hPlus : -αPlus ^ 2 < (0 : ℝ) := by nlinarith
  have hMinus : -αMinus ^ 2 < (0 : ℝ) := by nlinarith
  have hg0 : invMgfPlusOrigin αPlus αMinus 0 = 1 := invMgfPlusOrigin_zero hαPlus.ne'
  let uF : ℝ → ℝ := fun t ↦ Real.sqrt (t + αPlus ^ 2)
  let vF : ℝ → ℝ := fun t ↦ Real.sqrt (t + αMinus ^ 2)
  have hu' : HasDerivAt uF _ 0 := hasDerivAt_sqrt_shift hPlus
  have hv' : HasDerivAt vF _ 0 := hasDerivAt_sqrt_shift hMinus
  have hcosh' : HasDerivAt (fun t ↦ Real.cosh (uF t)) _ 0 := (Real.hasDerivAt_cosh _).comp 0 hu'
  have hsinh' : HasDerivAt (fun t ↦ Real.sinh (uF t)) _ 0 := (Real.hasDerivAt_sinh _).comp 0 hu'
  have hu0_ne : uF 0 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hv0_ne : vF 0 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hA1' := (hcosh'.sub_const 1).div (hu'.pow 2) (pow_ne_zero 2 hu0_ne)
  have hA2' := (hasDerivAt_id (0 : ℝ)).mul
    (((hu'.mul hsinh').sub ((hcosh'.sub_const 1).const_mul (2 : ℝ))).div
      ((hu'.pow 4).const_mul (2 : ℝ)) (mul_ne_zero two_ne_zero (pow_ne_zero 4 hu0_ne)))
  have hA3' := (((hasDerivAt_id (0 : ℝ)).add_const (2 * αMinus ^ 2)).div
    ((hv'.pow 3).const_mul (2 : ℝ)) (mul_ne_zero two_ne_zero (pow_ne_zero 3 hv0_ne))).mul
      (hsinh'.div hu' hu0_ne)
  have hA4' := ((hasDerivAt_id (0 : ℝ)).div hv' hv0_ne).mul
    (((hu'.mul hcosh').sub hsinh').div ((hu'.pow 3).const_mul (2 : ℝ))
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hu0_ne)))
  have hF' := (((hA1'.add hA2').add (hA3'.add hA4')).neg).div
    ((hasDerivAt_invMgfPlusOrigin hPlus hMinus).pow 2)
    (by change (invMgfPlusOrigin αPlus αMinus 0) ^ 2 ≠ 0; rw [hg0]; norm_num)
  refine (hF'.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hPlus, eventually_gt_nhds hMinus,
      (hasDerivAt_invMgfPlusOrigin hPlus hMinus).continuousAt.eventually
        (eventually_ne_nhds (by rw [hg0]; exact one_ne_zero))] with s hsP hsM hgs
    have hinv := (hasDerivAt_invMgfPlusOrigin hsP hsM).inv hgs
    change HasDerivAt (fun t ↦ (invMgfPlusOrigin αPlus αMinus t)⁻¹) _ s at hinv
    have heq : (fun t ↦ (invMgfPlusOrigin αPlus αMinus t)⁻¹) = mgfPlusOrigin αPlus αMinus := by
      ext t; rw [invMgfPlusOrigin_def, inv_inv]
    rw [heq] at hinv; rw [hinv.deriv, invMgfPlusOriginDeriv_def]
    dsimp only [uF, vF, id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
      Pi.pow_apply, Pi.neg_apply]; ring
  · dsimp only [uF, vF, id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
      Pi.pow_apply, Pi.neg_apply]
    rw [hg0, invMgfPlusOriginDeriv_def, secondMomentPlus_def, Real.cosh_two_mul]; dsimp only
    simp only [zero_add, Real.sqrt_sq hαPlus.le, Real.sqrt_sq hαMinus.le]
    have hsc := Real.cosh_sq_sub_sinh_sq αPlus
    field_simp [hαPlus.ne', hαMinus.ne']
    linear_combination (4 * αPlus ^ 5 * αMinus ^ 5 - 4 * αPlus ^ 7 * αMinus ^ 3) * hsc

theorem mfptPlus_pos {αPlus αMinus : ℝ} (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    0 < mfptPlus αPlus αMinus := by
  rw [mfptPlus_def]
  have := Real.one_lt_cosh.mpr hαPlus.ne'; have := Real.sinh_pos_iff.mpr hαPlus
  have : 0 < αPlus / αMinus * Real.sinh αPlus := by positivity
  have : 0 < Real.cosh αPlus + αPlus / αMinus * Real.sinh αPlus - 1 := by linarith
  positivity

theorem secondMomentPlus_ge_sq_mfptPlus {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    mfptPlus αPlus αMinus ^ 2 ≤ secondMomentPlus αPlus αMinus := by
  rw [mfptPlus_def, secondMomentPlus_def, Real.cosh_two_mul, ← sub_nonneg]
  have hcosh1 := Real.one_lt_cosh.mpr hαPlus.ne'
  have hsinh_gt := Real.self_lt_sinh_iff.mpr hαPlus
  have hsinh0 : 0 < Real.sinh αPlus := lt_trans hαPlus hsinh_gt
  have hsc := Real.cosh_sq_sub_sinh_sq αPlus
  have ht1 : 0 < Real.sinh αPlus * (Real.sinh αPlus - αPlus) := by nlinarith
  have ht2 : 0 < Real.sinh αPlus * (2 * Real.cosh αPlus - 1) - αPlus * Real.cosh αPlus := by
    nlinarith
  calc 0 ≤ (αMinus ^ 3 * (Real.sinh αPlus * (Real.sinh αPlus - αPlus)) +
          αMinus ^ 2 * αPlus *
            (Real.sinh αPlus * (2 * Real.cosh αPlus - 1) - αPlus * Real.cosh αPlus) +
          αMinus * αPlus ^ 2 * Real.sinh αPlus ^ 2 +
          αPlus ^ 3 * Real.sinh αPlus) / (αMinus ^ 3 * αPlus ^ 4) := by positivity
    _ = _ := by field_simp [hαPlus.ne', hαMinus.ne']; linear_combination -(αMinus * αPlus ^ 2) * hsc

theorem varianceEnsemble_nonneg {p αPlus αMinus : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    0 ≤ varianceEnsemble p αPlus αMinus := by
  rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply]
  have h1 := secondMomentPlus_ge_sq_mfptPlus hαPlus hαMinus
  have h2 := secondMomentPlus_ge_sq_mfptPlus hαMinus hαPlus
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have : 0 ≤ p * (1 - p) * (mfptPlus αPlus αMinus - mfptPlus αMinus αPlus) ^ 2 := by positivity
  nlinarith

theorem mfptEnsemble_diag {α : ℝ} (hα : 0 < α) (p : ℝ) :
    mfptEnsemble p α α = mfptHomogeneous α := by
  rw [mfptEnsemble_apply, mfptPlus_def, mfptHomogeneous_def, ← Real.sinh_add_cosh α]
  field_simp [hα.ne']
  ring

theorem stdEnsemble_diag {α : ℝ} (hα : 0 < α) (p : ℝ) :
    stdEnsemble p α α = stdHomogeneous α := by
  rw [stdEnsemble_def, stdHomogeneous_def]
  have hvar : varianceEnsemble p α α = ((2 * Real.sinh α - α) * Real.exp α) / (α ^ 2) ^ 2 := by
    rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply,
      secondMomentPlus_def, mfptPlus_def, Real.cosh_two_mul, ← Real.sinh_add_cosh α]
    have hsc := Real.cosh_sq_sub_sinh_sq α; field_simp [hα.ne']; linear_combination hsc
  rw [hvar]
  have hnum_nonneg : 0 ≤ (2 * Real.sinh α - α) * Real.exp α := by
    have := Real.self_lt_sinh_iff.mpr hα; have := Real.exp_pos α; nlinarith
  rw [Real.sqrt_div hnum_nonneg, Real.sqrt_sq (sq_nonneg α)]

/-! ### Pole Function, Simple-Pole Residue (`eq:asymp+1`, `eq:Gen-Asymp`), Two-Root Counterexample,
Appendix D Limit, and Spatial/Ensemble Moment Derivatives -/

/-- Unique simple real pole $s_+^* \in (-\alpha_-^2, 0)$ of $\phi_+(s \mid 0)$ when
$0 < \alpha_- \le \alpha_+$ (and $0$ outside that regime). -/
def realPolePlus (αPlus αMinus : ℝ) : ℝ :=
  if h : 0 < αMinus ∧ αMinus ≤ αPlus then
    (existsUnique_realPolePlus h.1 h.2).choose
  else 0

theorem realPolePlus_mem_Ioo {αPlus αMinus : ℝ} (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    realPolePlus αPlus αMinus ∈ Set.Ioo (-αMinus ^ 2) 0 := by
  rw [realPolePlus]
  split_ifs with h
  · exact (existsUnique_realPolePlus h.1 h.2).choose_spec.1.1
  · exfalso; exact h ⟨hαMinus, hα⟩

theorem invMgfPlusOrigin_realPolePlus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    invMgfPlusOrigin αPlus αMinus (realPolePlus αPlus αMinus) = 0 := by
  rw [realPolePlus]
  split_ifs with h
  · exact (existsUnique_realPolePlus h.1 h.2).choose_spec.1.2
  · exfalso; exact h ⟨hαMinus, hα⟩

/-- Constructive uniqueness characterization of $s_+^*$ on the entire half-line
$(-\alpha_-^2, \infty)$ when $0 < \alpha_- \le \alpha_+$. -/
theorem eq_realPolePlus_iff {αPlus αMinus s : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) (hs : -αMinus ^ 2 < s) :
    invMgfPlusOrigin αPlus αMinus s = 0 ↔ s = realPolePlus αPlus αMinus := by
  have hαPlus : 0 < αPlus := lt_of_lt_of_le hαMinus hα
  constructor
  · intro hroot
    have hs_lt0 : s < 0 := by
      by_contra hs0
      push Not at hs0
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rw [invMgfPlusOrigin_zero hαPlus.ne'] at hroot; norm_num at hroot
      · rw [invMgfPlusOrigin_eq_one_add (by nlinarith)] at hroot
        set u := Real.sqrt (s + αPlus ^ 2)
        set v := Real.sqrt (s + αMinus ^ 2)
        have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
        have hc := Real.one_le_cosh u
        have hsh := Real.sinh_pos_iff.mpr hu
        have ht1 : 0 ≤ s * ((Real.cosh u - 1) / u ^ 2) := by positivity
        have ht2 : 0 < (s / v) * (Real.sinh u / u) := by positivity
        linarith
    exact (existsUnique_realPolePlus hαMinus hα).unique ⟨⟨hs, hs_lt0⟩, hroot⟩
      ⟨realPolePlus_mem_Ioo hαMinus hα, invMgfPlusOrigin_realPolePlus hαMinus hα⟩
  · rintro rfl
    exact invMgfPlusOrigin_realPolePlus hαMinus hα

/-- Vanishing of the denominator $\zeta(s_+^*, \alpha_+, \alpha_-) = 0$ at $s_+^*$. -/
theorem zetaDenom_realPolePlus {αPlus αMinus : ℝ} (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    zetaDenom αPlus αMinus (realPolePlus αPlus αMinus) = 0 := by
  rw [zetaDenom_def, div_eq_mul_inv, ← invMgfPlusOrigin_def,
    invMgfPlusOrigin_realPolePlus hαMinus hα, mul_zero]

/-- Derivative of $\zeta(s, \alpha_+, \alpha_-)$ at any pole $s > \max(-\alpha_+^2, -\alpha_-^2)$
of $\phi_+(s \mid 0)$. -/
theorem hasDerivAt_zetaDenom_of_root {αPlus αMinus s : ℝ}
    (hPlus : -αPlus ^ 2 < s) (hMinus : -αMinus ^ 2 < s)
    (hroot : invMgfPlusOrigin αPlus αMinus s = 0) :
    HasDerivAt (zetaDenom αPlus αMinus)
      ((s + αPlus ^ 2) * (s + αMinus ^ 2) * deriv (invMgfPlusOrigin αPlus αMinus) s) s := by
  have heq : zetaDenom αPlus αMinus =
      fun t ↦ ((t + αPlus ^ 2) * (t + αMinus ^ 2)) * invMgfPlusOrigin αPlus αMinus t := by
    ext t; rw [zetaDenom_def, div_eq_mul_inv, invMgfPlusOrigin_def]
  rw [heq]
  have hpoly : HasDerivAt (fun t ↦ (t + αPlus ^ 2) * (t + αMinus ^ 2))
      (1 * (s + αMinus ^ 2) + (s + αPlus ^ 2) * 1) s :=
    ((hasDerivAt_id s).add_const (αPlus ^ 2)).mul ((hasDerivAt_id s).add_const (αMinus ^ 2))
  have hd := hasDerivAt_invMgfPlusOrigin (αPlus := αPlus) (αMinus := αMinus) hPlus hMinus
  refine (hpoly.mul hd).congr_deriv ?_
  rw [hroot, hd.deriv]; ring

/-- Strict positivity $\partial_s \zeta(s_+^*, \alpha_+, \alpha_-) > 0$ at the simple real pole
$s_+^*$ when $0 < \alpha_- \le \alpha_+$. -/
theorem deriv_zetaDenom_realPolePlus_pos {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    0 < deriv (zetaDenom αPlus αMinus) (realPolePlus αPlus αMinus) := by
  set sStar := realPolePlus αPlus αMinus
  have hmem := realPolePlus_mem_Ioo hαMinus hα
  have hMinus : -αMinus ^ 2 < sStar := hmem.1
  have hPlus : -αPlus ^ 2 < sStar := by nlinarith
  have hd := hasDerivAt_zetaDenom_of_root hPlus hMinus (invMgfPlusOrigin_realPolePlus hαMinus hα)
  rw [hd.deriv]
  have hpos := deriv_invMgfPlusOrigin_pos_at_root hαMinus hα hMinus
    (invMgfPlusOrigin_realPolePlus hαMinus hα)
  have hp1 : 0 < sStar + αPlus ^ 2 := by linarith
  have hp2 : 0 < sStar + αMinus ^ 2 := by linarith
  positivity

/-- Cauchy simple-pole residue identity (`eq:Gen-Asymp`, `eq:asymp+1`) for $\phi_+(s \mid 0) e^{st}$
at $s = s_+^*$:
$\lim_{s \to s_+^*} (s - s_+^*)\,\phi_+(s \mid 0)\,e^{st} =
\frac{(s_+^* + \alpha_+^2)(s_+^* + \alpha_-^2)}{\partial_s \zeta(s_+^*, \alpha_+, \alpha_-)}
e^{s_+^* t}$. -/
theorem tendsto_sub_mul_mgfPlusOrigin_realPolePlus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) (t : ℝ) :
    let sStar := realPolePlus αPlus αMinus
    Tendsto (fun s ↦ (s - sStar) * mgfPlusOrigin αPlus αMinus s * Real.exp (s * t))
      (𝓝[≠] sStar)
      (𝓝 (((sStar + αPlus ^ 2) * (sStar + αMinus ^ 2)) /
        deriv (zetaDenom αPlus αMinus) sStar * Real.exp (sStar * t))) := by
  intro sStar
  have hmem := realPolePlus_mem_Ioo hαMinus hα
  have hMinus : -αMinus ^ 2 < sStar := hmem.1
  have hPlus : -αPlus ^ 2 < sStar := by nlinarith
  have hroot := invMgfPlusOrigin_realPolePlus hαMinus hα
  have hd := hasDerivAt_invMgfPlusOrigin (αPlus := αPlus) (αMinus := αMinus) hPlus hMinus
  have hd_pos := deriv_invMgfPlusOrigin_pos_at_root hαMinus hα hMinus hroot
  have hslope : Tendsto (fun s ↦ (invMgfPlusOrigin αPlus αMinus s - 0) / (s - sStar))
      (𝓝[≠] sStar) (𝓝 (deriv (invMgfPlusOrigin αPlus αMinus) sStar)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    rw [← hd.deriv] at h1
    refine h1.congr fun s ↦ ?_
    rw [slope_def_field, hroot]
  have hinv : Tendsto (fun s ↦ (s - sStar) * mgfPlusOrigin αPlus αMinus s)
      (𝓝[≠] sStar) (𝓝 ((deriv (invMgfPlusOrigin αPlus αMinus) sStar)⁻¹)) := by
    refine (hslope.inv₀ hd_pos.ne').congr fun s ↦ ?_
    rw [sub_zero, inv_div, div_eq_mul_inv, invMgfPlusOrigin_def, inv_inv]
  have hexp : Tendsto (fun s ↦ Real.exp (s * t)) (𝓝[≠] sStar) (𝓝 (Real.exp (sStar * t))) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * t)).tendsto sStar).mono_left
      nhdsWithin_le_nhds
  have hz := (hasDerivAt_zetaDenom_of_root hPlus hMinus hroot).deriv
  have hp1 : sStar + αPlus ^ 2 ≠ 0 := by linarith
  have hp2 : sStar + αMinus ^ 2 ≠ 0 := by linarith
  have hamp : (deriv (invMgfPlusOrigin αPlus αMinus) sStar)⁻¹ =
      ((sStar + αPlus ^ 2) * (sStar + αMinus ^ 2)) /
        deriv (zetaDenom αPlus αMinus) sStar := by
    rw [hz]; field_simp [hp1, hp2, hd_pos.ne']
  rw [← hamp]
  exact hinv.mul hexp

/-- Explicit refutation of pole uniqueness in Appendix C (`ap:uni-pole`, lines 570–576;
Appendix B in `v1`) when $\alpha_-^2 - \alpha_+^2 > \pi^2$: for $(\alpha_+, \alpha_-) = (1, 5)$,
`invMgfPlusAnalytic 1 5` has at least two distinct zeros $s_1 < s_2$ in $(-25, -1)$. -/
theorem erratum_appendixB_two_roots :
    ∃ s₁ ∈ Set.Ioo (-25 : ℝ) (-1), ∃ s₂ ∈ Set.Ioo (-25 : ℝ) (-1),
      s₁ < s₂ ∧ invMgfPlusAnalytic 1 5 s₁ = 0 ∧ invMgfPlusAnalytic 1 5 s₂ = 0 := by
  obtain ⟨_, h10_lt_5, h5_neg, h20_pos⟩ := erratum_appendixB_counterexample
  have h10_neg : invMgfPlusAnalytic 1 5 (-10) < 0 := lt_trans h10_lt_5 h5_neg
  have h54_pos : 0 < invMgfPlusAnalytic 1 5 (-5 / 4) := by
    rw [invMgfPlusAnalytic_of_neg (by norm_num)]
    have hsq1 : Real.sqrt (-(-5 / 4 : ℝ) - 1 ^ 2) = 1 / 2 := by
      rw [show (-(-5 / 4 : ℝ) - 1 ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq1]
    have hcos : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))
      linarith
    have hsin_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_d2])
    have hv_gt : (9 / 2 : ℝ) < Real.sqrt (-5 / 4 + 5 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have ha : (3 / 8 : ℝ) ≤ (1 ^ 2 + (-5 / 4 : ℝ) * Real.cos (1 / 2)) / (-5 / 4 + 1 ^ 2) := by
      rw [le_div_iff_of_neg (by norm_num)]; linarith
    have hb : (-5 / 18 : ℝ) < (-5 / 4 : ℝ) * Real.sin (1 / 2) /
        ((1 / 2) * Real.sqrt (-5 / 4 + 5 ^ 2)) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hcont : ContinuousOn (invMgfPlusAnalytic 1 5) (Set.Icc (-20) (-5 / 4)) := by
    let g : ℝ → ℝ := fun s ↦
      (1 ^ 2 + s * Real.cos (Real.sqrt (-s - 1 ^ 2))) / (s + 1 ^ 2) +
        s * Real.sin (Real.sqrt (-s - 1 ^ 2)) /
          (Real.sqrt (-s - 1 ^ 2) * Real.sqrt (s + 5 ^ 2))
    have hg : ContinuousOn g (Set.Icc (-20) (-5 / 4)) := by
      intro s hs
      have h1 : s + 1 ^ 2 ≠ 0 := by linarith [hs.2]
      have h2 : Real.sqrt (-s - 1 ^ 2) * Real.sqrt (s + 5 ^ 2) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
          (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
      exact (by fun_prop (disch := assumption) : ContinuousAt g s).continuousWithinAt
    exact hg.congr fun s hs ↦ invMgfPlusAnalytic_of_neg (by linarith [hs.2])
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-20 : ℝ) ≤ -10)
    (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))) ⟨h10_neg, h20_pos⟩
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Ioo (by norm_num : (-5 : ℝ) ≤ -5 / 4)
    (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))) ⟨h5_neg, h54_pos⟩
  exact ⟨s₁, ⟨by linarith [hs₁_mem.1], by linarith [hs₁_mem.2]⟩,
    s₂, ⟨by linarith [hs₂_mem.1], by linarith [hs₂_mem.2]⟩,
    by linarith [hs₁_mem.2, hs₂_mem.1], hs₁_eq, hs₂_eq⟩

/-- Deterministic no-disorder limit (Appendix D, `ap:opt-poles`, line 593): for every $s > 0$,
$\lim_{\alpha_+ \to +\infty, \alpha_- \to 0^+} \phi_-(s \mid 0) = (\cosh\sqrt{s})^{-1} =
\mathrm{sech}(\sqrt{s})$. -/
theorem tendsto_mgfMinusOrigin_zero_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q : ℝ × ℝ ↦ mgfMinusOrigin q.1 q.2 s)
      ((atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.cosh (Real.sqrt s))⁻¹) := by
  set l : Filter (ℝ × ℝ) := (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ)
  have hsnd0 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) l (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd
  have hden_lim : Tendsto (fun q : ℝ × ℝ ↦ s + q.2 ^ 2) l (𝓝 (s + (0 : ℝ) ^ 2)) :=
    tendsto_const_nhds.add (hsnd0.pow 2)
  have hsq_lim : Tendsto (fun q : ℝ × ℝ ↦ Real.sqrt (s + q.2 ^ 2)) l
      (𝓝 (Real.sqrt (s + (0 : ℝ) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp hden_lim
  have h1 : Tendsto
      (fun q : ℝ × ℝ ↦ (q.2 ^ 2 + s * Real.cosh (Real.sqrt (s + q.2 ^ 2))) / (s + q.2 ^ 2))
      l (𝓝 (Real.cosh (Real.sqrt s))) := by
    have hnum : Tendsto (fun q : ℝ × ℝ ↦ q.2 ^ 2 + s * Real.cosh (Real.sqrt (s + q.2 ^ 2)))
        l (𝓝 ((0 : ℝ) ^ 2 + s * Real.cosh (Real.sqrt (s + (0 : ℝ) ^ 2)))) :=
      (hsnd0.pow 2).add (((Real.continuous_cosh.tendsto _).comp hsq_lim).const_mul s)
    have hraw := hnum.div hden_lim (by positivity)
    have hval : ((0 : ℝ) ^ 2 + s * Real.cosh (Real.sqrt (s + (0 : ℝ) ^ 2))) / (s + (0 : ℝ) ^ 2) =
        Real.cosh (Real.sqrt s) := by
      rw [zero_pow two_ne_zero, zero_add, add_zero, mul_div_cancel_left₀ _ hs.ne']
    rwa [hval] at hraw
  have h2 : Tendsto
      (fun q : ℝ × ℝ ↦ (s * Real.sinh (Real.sqrt (s + q.2 ^ 2))) /
        (Real.sqrt (s + q.2 ^ 2) * Real.sqrt (s + q.1 ^ 2)))
      l (𝓝 0) := by
    have hfac1 : Tendsto
        (fun q : ℝ × ℝ ↦ s * Real.sinh (Real.sqrt (s + q.2 ^ 2)) / Real.sqrt (s + q.2 ^ 2))
        l (𝓝 (s * Real.sinh (Real.sqrt (s + (0 : ℝ) ^ 2)) / Real.sqrt (s + (0 : ℝ) ^ 2))) :=
      (((Real.continuous_sinh.tendsto _).comp hsq_lim).const_mul s).div hsq_lim
        (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac2 : Tendsto (fun q : ℝ × ℝ ↦ (Real.sqrt (s + q.1 ^ 2))⁻¹) l (𝓝 0) := by
      have htop : Tendsto (fun x : ℝ ↦ Real.sqrt (s + x ^ 2)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero))
      exact (tendsto_inv_atTop_zero.comp htop).comp tendsto_fst
    have hm := hfac1.mul hfac2
    rw [mul_zero] at hm
    exact hm.congr fun q ↦ by ring
  have hsum : Tendsto (fun q : ℝ × ℝ ↦ invMgfPlusOrigin q.2 q.1 s)
      l (𝓝 (Real.cosh (Real.sqrt s))) := by
    have ha := h1.add h2
    rw [add_zero] at ha
    exact ha.congr fun q ↦ (invMgfPlusOrigin_eq q.2 q.1 s).symm
  refine (hsum.inv₀ (Real.cosh_pos _).ne').congr fun q ↦ ?_
  rw [mgfMinusOrigin_apply, invMgfPlusOrigin_def, inv_inv]

/-- Largest negative pole of $\mathrm{sech}(\sqrt{s}) = (\cos\sqrt{-s})^{-1}$
(Appendix D, `ap:opt-poles`, line 593): on $(-9\pi^2/4, 0)$,
$\cos(\sqrt{-s}) = 0 \iff s = -\pi^2/4$, and $-2.47 < -\pi^2/4 < -2.46$. -/
theorem sech_sqrt_largest_neg_pole :
    (∀ s ∈ Set.Ioo (-9 * Real.pi ^ 2 / 4) 0,
      Real.cos (Real.sqrt (-s)) = 0 ↔ s = -Real.pi ^ 2 / 4) ∧
      (-247 / 100 : ℝ) < -Real.pi ^ 2 / 4 ∧ -Real.pi ^ 2 / 4 < -246 / 100 := by
  refine ⟨fun s ⟨hs_gt, hs_lt⟩ ↦ ?_, ?_, ?_⟩
  · set u := Real.sqrt (-s)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hu_lt : u < 3 * Real.pi / 2 := by
      have hpi : 0 < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
      rw [show u = Real.sqrt (-s) from rfl, Real.sqrt_lt' hpi]
      linarith
    constructor
    · intro hcos
      have hu_eq : u = Real.pi / 2 := by
        rcases lt_trichotomy u (Real.pi / 2) with hlt | heq | hgt
        · have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
          linarith
        · exact heq
        · have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u - Real.pi / 2)
            (by linarith : u - Real.pi / 2 < Real.pi)
          rw [Real.sin_sub_pi_div_two] at hsin
          linarith
      have hsq : u ^ 2 = -s := Real.sq_sqrt (by linarith)
      rw [hu_eq] at hsq
      linarith
    · rintro rfl
      dsimp only [u]
      have hsq : Real.sqrt (-(-Real.pi ^ 2 / 4)) = Real.pi / 2 := by
        rw [show -(-Real.pi ^ 2 / 4) = (Real.pi / 2) ^ 2 by ring,
          Real.sqrt_sq (by linarith [Real.pi_pos])]
      rw [hsq, Real.cos_pi_div_two]
  · have hlt := Real.pi_lt_d4
    have hpos := Real.pi_pos
    nlinarith
  · have hgt := Real.pi_gt_d4
    nlinarith

private theorem hasDerivAt_mul_zero_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s : ℝ ↦ s * g s) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp [smul_eq_mul, inv_mul_cancel_left₀ ht0]

/-- Spatial moment generating function derivative $\partial_s \phi_+(s \mid x_0)|_{s = 0} =
-\tau_+^{(1)}(x_0)$ for every $x_0 \in \mathbb{R}$ (`eq:tau-def`, `eq:taus`). -/
theorem hasDerivAt_mgfPlusSpatial_s_zero {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) (x₀ : ℝ) :
    HasDerivAt (fun s ↦ mgfPlusSpatial αPlus αMinus s x₀)
      (-mfptPlusSpatial αPlus αMinus x₀) 0 := by
  have horig := hasDerivAt_mgfPlusOrigin_zero hαPlus hαMinus
  by_cases hx₀ : 0 ≤ x₀
  · let gR : ℝ → ℝ := fun s ↦
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)) /
        (lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp)
    have hgR_cont : ContinuousAt gR 0 := by
      have hlp : ContinuousAt (fun s : ℝ ↦ Real.sqrt (s + αPlus ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt
      have hlm : ContinuousAt (fun s : ℝ ↦ Real.sqrt (s + αMinus ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt
      have hnum : ContinuousAt (fun s : ℝ ↦
          Real.sqrt (s + αMinus ^ 2) *
            (Real.cosh (Real.sqrt (s + αPlus ^ 2) * x₀) - 1) +
          Real.sqrt (s + αPlus ^ 2) *
            Real.sinh (Real.sqrt (s + αPlus ^ 2) * x₀)) 0 :=
        (hlm.mul (((Real.continuous_cosh.continuousAt.comp (hlp.mul continuousAt_const)).sub
          continuousAt_const))).add
          (hlp.mul (Real.continuous_sinh.continuousAt.comp (hlp.mul continuousAt_const)))
      have hden : ContinuousAt (fun s : ℝ ↦
          Real.sqrt (s + αMinus ^ 2) *
            (αPlus ^ 2 + s * Real.cosh (Real.sqrt (s + αPlus ^ 2))) +
          s * Real.sqrt (s + αPlus ^ 2) *
            Real.sinh (Real.sqrt (s + αPlus ^ 2))) 0 :=
        (hlm.mul (continuousAt_const.add (continuousAt_id.mul
          (Real.continuous_cosh.continuousAt.comp hlp)))).add
          ((continuousAt_id.mul hlp).mul (Real.continuous_sinh.continuousAt.comp hlp))
      have hden0 : Real.sqrt ((0 : ℝ) + αMinus ^ 2) *
          (αPlus ^ 2 + (0 : ℝ) * Real.cosh (Real.sqrt ((0 : ℝ) + αPlus ^ 2))) +
          (0 : ℝ) * Real.sqrt ((0 : ℝ) + αPlus ^ 2) *
            Real.sinh (Real.sqrt ((0 : ℝ) + αPlus ^ 2)) ≠ 0 := by
        simp [Real.sqrt_sq hαMinus.le, hαMinus.ne', hαPlus.ne']
      exact hnum.div hden hden0
    have hgR0 : gR 0 = (Real.cosh (αPlus * x₀) - 1) / αPlus ^ 2 +
        Real.sinh (αPlus * x₀) / (αPlus * αMinus) := by
      dsimp only [gR]
      simp only [zero_add, zero_mul, add_zero, Real.sqrt_sq hαPlus.le, Real.sqrt_sq hαMinus.le]
      rw [add_div, mul_div_mul_left _ _ hαMinus.ne',
        show αMinus * αPlus ^ 2 = αPlus * (αPlus * αMinus) by ring,
        mul_div_mul_left _ _ hαPlus.ne']
    have hsum := horig.add (hasDerivAt_mul_zero_of_continuousAt hgR_cont)
    have heq : (fun s ↦ mgfPlusSpatial αPlus αMinus s x₀) =
        fun s ↦ mgfPlusOrigin αPlus αMinus s + s * gR s := by
      ext s
      rw [mgfPlusSpatial_of_nonneg hx₀, mgfPlusRight_def]
      dsimp only [gR]
      ring
    rw [heq, mfptPlusSpatial_of_nonneg hx₀]
    refine hsum.congr_deriv ?_
    rw [hgR0]; ring
  · have hx_lt : x₀ < 0 := not_le.mp hx₀
    let gL : ℝ → ℝ := fun s ↦
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      (lp ^ 2 * (Real.exp (lm * x₀) - 1)) /
        (lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp)
    have hgL_cont : ContinuousAt gL 0 := by
      have hlp : ContinuousAt (fun s : ℝ ↦ Real.sqrt (s + αPlus ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt
      have hlm : ContinuousAt (fun s : ℝ ↦ Real.sqrt (s + αMinus ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt
      have hnum : ContinuousAt (fun s : ℝ ↦
          Real.sqrt (s + αPlus ^ 2) ^ 2 *
            (Real.exp (Real.sqrt (s + αMinus ^ 2) * x₀) - 1)) 0 :=
        (hlp.pow 2).mul ((Real.continuous_exp.continuousAt.comp
          (hlm.mul continuousAt_const)).sub continuousAt_const)
      have hden : ContinuousAt (fun s : ℝ ↦
          Real.sqrt (s + αMinus ^ 2) ^ 2 *
            (αPlus ^ 2 + s * Real.cosh (Real.sqrt (s + αPlus ^ 2))) +
          s * Real.sqrt (s + αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2) *
            Real.sinh (Real.sqrt (s + αPlus ^ 2))) 0 :=
        ((hlm.pow 2).mul (continuousAt_const.add (continuousAt_id.mul
          (Real.continuous_cosh.continuousAt.comp hlp)))).add
          (((continuousAt_id.mul hlp).mul hlm).mul
            (Real.continuous_sinh.continuousAt.comp hlp))
      have hden0 : Real.sqrt ((0 : ℝ) + αMinus ^ 2) ^ 2 *
          (αPlus ^ 2 + (0 : ℝ) * Real.cosh (Real.sqrt ((0 : ℝ) + αPlus ^ 2))) +
          (0 : ℝ) * Real.sqrt ((0 : ℝ) + αPlus ^ 2) * Real.sqrt ((0 : ℝ) + αMinus ^ 2) *
            Real.sinh (Real.sqrt ((0 : ℝ) + αPlus ^ 2)) ≠ 0 := by
        simp [Real.sqrt_sq hαMinus.le, hαMinus.ne', hαPlus.ne']
      exact hnum.div hden hden0
    have hgL0 : gL 0 = (Real.exp (αMinus * x₀) - 1) / αMinus ^ 2 := by
      dsimp only [gL]
      simp only [zero_add, zero_mul, add_zero, Real.sqrt_sq hαPlus.le,
        Real.sqrt_sq hαMinus.le]
      rw [mul_comm (αMinus ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hαPlus.ne')]
    have hsum := horig.add (hasDerivAt_mul_zero_of_continuousAt hgL_cont)
    have heq : (fun s ↦ mgfPlusSpatial αPlus αMinus s x₀) =
        fun s ↦ mgfPlusOrigin αPlus αMinus s + s * gL s := by
      ext s
      rw [mgfPlusSpatial_of_neg hx_lt, mgfPlusLeft_def]
      dsimp only [gL]
      ring
    rw [heq, mfptPlusSpatial_of_neg hx_lt]
    refine hsum.congr_deriv ?_
    rw [hgL0]; ring

/-- First moment of the disorder-averaged moment generating function at $s = 0$:
$\partial_s \phi(s \mid 0)|_{s = 0} = -\tau^{(1)}$. -/
theorem hasDerivAt_mgfEnsembleOrigin_zero (p : ℝ) {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    HasDerivAt (mgfEnsembleOrigin p αPlus αMinus) (-mfptEnsemble p αPlus αMinus) 0 := by
  have h1 := (hasDerivAt_mgfPlusOrigin_zero hαPlus hαMinus).const_mul p
  have h2 := (hasDerivAt_mgfPlusOrigin_zero hαMinus hαPlus).const_mul (1 - p)
  have heq : mgfEnsembleOrigin p αPlus αMinus =
      fun s ↦ p * mgfPlusOrigin αPlus αMinus s + (1 - p) * mgfPlusOrigin αMinus αPlus s := by
    ext s; exact mgfEnsembleOrigin_apply p αPlus αMinus s
  rw [heq, mfptEnsemble_apply]
  exact (h1.add h2).congr_deriv (by ring)

/-- Second moment of the disorder-averaged moment generating function at $s = 0$:
$\partial_s^2 \phi(s \mid 0)|_{s = 0} = \tau^{(2)}$. -/
theorem hasDerivAt_deriv_mgfEnsembleOrigin_zero (p : ℝ) {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    HasDerivAt (deriv (mgfEnsembleOrigin p αPlus αMinus))
      (secondMomentEnsemble p αPlus αMinus) 0 := by
  have hPlus : -αPlus ^ 2 < (0 : ℝ) := by nlinarith
  have hMinus : -αMinus ^ 2 < (0 : ℝ) := by nlinarith
  have hgP0 : invMgfPlusOrigin αPlus αMinus 0 = 1 := invMgfPlusOrigin_zero hαPlus.ne'
  have hgM0 : invMgfPlusOrigin αMinus αPlus 0 = 1 := invMgfPlusOrigin_zero hαMinus.ne'
  have hd1 := (hasDerivAt_deriv_mgfPlusOrigin_zero hαPlus hαMinus).const_mul p
  have hd2 := (hasDerivAt_deriv_mgfPlusOrigin_zero hαMinus hαPlus).const_mul (1 - p)
  have hev : deriv (mgfEnsembleOrigin p αPlus αMinus) =ᶠ[𝓝 0]
      fun s ↦ p * deriv (mgfPlusOrigin αPlus αMinus) s +
        (1 - p) * deriv (mgfPlusOrigin αMinus αPlus) s := by
    filter_upwards [eventually_gt_nhds hPlus, eventually_gt_nhds hMinus,
      (hasDerivAt_invMgfPlusOrigin hPlus hMinus).continuousAt.eventually
        (eventually_ne_nhds (by rw [hgP0]; exact one_ne_zero)),
      (hasDerivAt_invMgfPlusOrigin hMinus hPlus).continuousAt.eventually
        (eventually_ne_nhds (by rw [hgM0]; exact one_ne_zero))] with s hsP hsM hgP hgM
    have hdP : DifferentiableAt ℝ (mgfPlusOrigin αPlus αMinus) s := by
      have hi := (hasDerivAt_invMgfPlusOrigin hsP hsM).inv hgP
      change HasDerivAt (fun t ↦ (invMgfPlusOrigin αPlus αMinus t)⁻¹) _ s at hi
      have he : (fun t ↦ (invMgfPlusOrigin αPlus αMinus t)⁻¹) = mgfPlusOrigin αPlus αMinus := by
        ext t; rw [invMgfPlusOrigin_def, inv_inv]
      rw [he] at hi
      exact hi.differentiableAt
    have hdM : DifferentiableAt ℝ (mgfPlusOrigin αMinus αPlus) s := by
      have hi := (hasDerivAt_invMgfPlusOrigin hsM hsP).inv hgM
      change HasDerivAt (fun t ↦ (invMgfPlusOrigin αMinus αPlus t)⁻¹) _ s at hi
      have he : (fun t ↦ (invMgfPlusOrigin αMinus αPlus t)⁻¹) = mgfPlusOrigin αMinus αPlus := by
        ext t; rw [invMgfPlusOrigin_def, inv_inv]
      rw [he] at hi
      exact hi.differentiableAt
    have heq : mgfEnsembleOrigin p αPlus αMinus =
        fun t ↦ p * mgfPlusOrigin αPlus αMinus t + (1 - p) * mgfPlusOrigin αMinus αPlus t := by
      ext t; exact mgfEnsembleOrigin_apply p αPlus αMinus t
    have hcomb : HasDerivAt (mgfEnsembleOrigin p αPlus αMinus)
        (p * deriv (mgfPlusOrigin αPlus αMinus) s +
          (1 - p) * deriv (mgfPlusOrigin αMinus αPlus) s) s := by
      rw [heq]
      exact (hdP.hasDerivAt.const_mul p).add (hdM.hasDerivAt.const_mul (1 - p))
    exact hcomb.deriv
  rw [secondMomentEnsemble_apply]
  exact (hd1.add hd2).congr_of_eventuallyEq hev

end Papers.arxiv_2305_14245
