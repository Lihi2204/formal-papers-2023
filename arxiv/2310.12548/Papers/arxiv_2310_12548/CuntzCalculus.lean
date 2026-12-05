module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Cut-Down Calculus, Adjoint/Conjugation Bounds, and Functional Commutation

Formalizes the functional-calculus and Cuntz-comparison inequalities from Section 2 of George A.
Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially approximated
$C^*$-algebras* (`arXiv:2310.12548`):

- `cstarMatrix_norm_le_sum`: entrywise $\ell^1$-norm upper bound on `CStarMatrix`.
- `cutDown_cuntzSubequiv_of_inr_le_add_smul`: core Loewner-shift cut-down bound
  $(y : A^{+1}) \le (z : A^{+1}) + \delta \cdot 1 \implies (y - \varepsilon)_+ \precsim z$
  for $0 \le \delta < \varepsilon$.
- `cuntzSubequiv_of_mem_hereditaryGen`: every positive element of $\overline{b A b}$ is Cuntz
  subequivalent to $b$.
- `cuntzSubequiv_add_of_mul_eq_zero`: additivity of Cuntz subequivalence on orthogonal pairs.
- `cutDown_cuntzSubequiv_of_le` (`\label{thm:2.1}` (4)): Loewner monotonicity
  $0 \le a \le b \implies (a - \varepsilon)_+ \precsim (b - \varepsilon)_+$.
- `cuntzSubequiv_cutDown_add_of_norm_sub_lt` and `padToMatrix_add_cuntzSubequiv_blockDiagMatrix`:
  norm-perturbation subadditivity for cut-downs and stabilized direct-sum domination.
- `cutDown_mul_star_cuntzEquiv` (`\label{thm:2.1}` (5)): adjoint cut-down equivalence
  $(c c^* - \varepsilon)_+ \sim (c^* c - \varepsilon)_+$.
- `cutDown_conj_cuntzSubequiv` & `cutDown_conj_cuntzSubequiv_of_norm_le_one`:
  conjugation cut-down bounds $(x b x^* - \varepsilon)_+ \precsim
  x (b - \varepsilon / \|x\|^2)_+ x^* \precsim (b - \varepsilon / \|x\|^2)_+$.
- `exists_delta_norm_cfc_comm_lt` & `exists_delta_norm_cfcₙ_comm_lt` (Lin `[L2]` Lemma 2.5.11(1)):
  uniform approximate commutation $\|f(g) x - x f(g)\| < \varepsilon$ from $\|g x - x g\| < \delta$.

## Main declarations

- `Papers.arxiv_2310_12548.cstarMatrix_norm_le_sum`
- `Papers.arxiv_2310_12548.cutDown_cuntzSubequiv_of_inr_le_add_smul`
- `Papers.arxiv_2310_12548.cuntzSubequiv_of_mem_hereditaryGen`
- `Papers.arxiv_2310_12548.cuntzSubequiv_add_of_mul_eq_zero`
- `Papers.arxiv_2310_12548.cutDown_cuntzSubequiv_of_le`
- `Papers.arxiv_2310_12548.cutDown_mul_star_cuntzEquiv`
- `Papers.arxiv_2310_12548.cutDown_conj_cuntzSubequiv`
- `Papers.arxiv_2310_12548.cutDown_conj_cuntzSubequiv_of_norm_le_one`
- `Papers.arxiv_2310_12548.exists_delta_norm_cfc_comm_lt`
- `Papers.arxiv_2310_12548.exists_delta_norm_cfcₙ_comm_lt`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.1}` (4)–(5): `cutDown_cuntzSubequiv_of_le`, `cutDown_mul_star_cuntzEquiv`
  - `\label{thm:2.2}`: `cutDown_conj_cuntzSubequiv`, `cutDown_conj_cuntzSubequiv_of_norm_le_one`
  - Lemma 2.5.11(1) of `[L2]`: `exists_delta_norm_cfc_comm_lt`, `exists_delta_norm_cfcₙ_comm_lt`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Topology WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

/-! ### Matrix Operator-Norm Entry Bound -/

/-- Entrywise $\ell^1$-norm upper bound on `CStarMatrix`: $\|M\| \le \sum_{j, i} \|M_{i,j}\|$. -/
theorem cstarMatrix_norm_le_sum {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (M : CStarMatrix m n A) :
    ‖M‖ ≤ ∑ j : n, ∑ i : m, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [CStarMatrix.toCLM_apply_eq_sum, Finset.sum_mul]
  refine (pi_norm_le_sum_norm _).trans ?_
  gcongr with i _
  refine (norm_sum_le _ _).trans ?_
  gcongr with j _
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

/-! ### Unital Loewner Helper Lemmas (Opaque Carrier) -/

section UnitalLoewnerHelpers

variable {U : Type*} [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U]

private lemma cstar_le_add_smul_of_norm_sub_le {x y : U} (hx : IsSelfAdjoint x)
    (hy : IsSelfAdjoint y) {δ : ℝ} (hnorm : ‖x - y‖ ≤ δ) :
    x ≤ y + δ • (1 : U) := by
  have hdiff := (hx.sub hy).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hdiff
  have h1 : x - y ≤ δ • (1 : U) :=
    hdiff.trans (smul_le_smul_of_nonneg_right hnorm zero_le_one)
  exact sub_le_iff_le_add'.mp h1

private lemma cstar_le_smul_one_of_selfAdjoint {r : U} (hr : IsSelfAdjoint r) :
    r ≤ ‖r‖ • (1 : U) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using hr.le_algebraMap_norm_self

private lemma cstar_add_le_add_smul {x y z y' z' : U} {δ₁ δ₂ δ : ℝ}
    (hxy : x ≤ y + z + δ • (1 : U))
    (hy : y ≤ y' + δ₁ • (1 : U)) (hz : z ≤ z' + δ₂ • (1 : U)) :
    x ≤ (y' + z') + (δ₁ + δ₂ + δ) • (1 : U) := by
  rw [add_smul, add_smul]
  calc x ≤ y + z + δ • (1 : U) := hxy
    _ ≤ (y' + δ₁ • (1 : U)) + (z' + δ₂ • (1 : U)) + δ • (1 : U) :=
        add_le_add (add_le_add hy hz) le_rfl
    _ = (y' + z') + (δ₁ • (1 : U) + δ₂ • (1 : U) + δ • (1 : U)) := by
        simp only [add_assoc, add_left_comm]

private lemma cstar_conj_le_add_smul {x b b' : U} {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hb : b ≤ b' + δ • (1 : U)) (hxx : x * star x ≤ ‖x‖ ^ 2 • (1 : U))
    (hδε : δ * ‖x‖ ^ 2 = ε) :
    x * b * star x ≤ x * b' * star x + ε • (1 : U) := by
  have hstar_conj := star_right_conjugate_nonneg (sub_nonneg.mpr hb) x
  have halg : x * (b' + δ • (1 : U) - b) * star x =
      (x * b' * star x + δ • (x * star x)) - x * b * star x := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [halg, sub_nonneg] at hstar_conj
  calc x * b * star x
      ≤ x * b' * star x + δ • (x * star x) := hstar_conj
    _ ≤ x * b' * star x + δ • (‖x‖ ^ 2 • (1 : U)) :=
        add_le_add_right (smul_le_smul_of_nonneg_left hxx hδ) _
    _ = x * b' * star x + ε • (1 : U) := by rw [smul_smul, hδε]

end UnitalLoewnerHelpers

/-! ### Core Loewner-Shift Cut-Down Calculus -/

section CoreCutDown

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def shiftSqrtFun (δ ε t : ℝ) : ℝ :=
  Real.sqrt (CStarAlgebra.cutFun ε t / max (t - δ) (ε - δ))

private lemma continuous_shiftSqrtFun {δ ε : ℝ} (hδε : δ < ε) :
    Continuous (shiftSqrtFun δ ε) := by
  refine Real.continuous_sqrt.comp ?_
  refine Continuous.div (CStarAlgebra.continuous_cutFun ε)
    ((continuous_id.sub continuous_const).max continuous_const) fun t ↦ ?_
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _))

private lemma shiftSqrtFun_zero {δ ε : ℝ} (hε : 0 < ε) : shiftSqrtFun δ ε 0 = 0 := by
  dsimp [shiftSqrtFun]; rw [CStarAlgebra.cutFun_zero_of_nonneg hε.le, zero_div, Real.sqrt_zero]

private lemma shiftSqrtFun_le_one {δ ε : ℝ} (hδε : δ < ε) (t : ℝ) :
    shiftSqrtFun δ ε t ≤ 1 := by
  dsimp [shiftSqrtFun]
  refine Real.sqrt_le_one.mpr ?_
  rw [div_le_one (lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _))]
  by_cases htε : t ≤ ε
  · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr htε)]
    exact le_trans (sub_pos.mpr hδε).le (le_max_right _ _)
  · push Not at htε
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr htε.le)]
    exact le_trans (by linarith) (le_max_left _ _)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma cfcₙ_conj_eq {a : A} {f g : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hg : Continuous g) (hg0 : g 0 = 0) :
    cfcₙ f a * cfcₙ g a * cfcₙ f a = cfcₙ (fun t ↦ f t * g t * f t) a := by
  rw [← cfcₙ_mul f g a hf.continuousOn hf0 hg.continuousOn hg0,
    ← cfcₙ_mul (fun t ↦ f t * g t) f a (hf.mul hg).continuousOn (by simp [hf0]) hf.continuousOn hf0]

private def npowSucc {R : Type*} [Mul R] (r : R) : ℕ → R
  | 0 => r
  | m + 1 => npowSucc r m * r

omit [PartialOrder A] [StarOrderedRing A] in
private lemma cfcₙ_pow_succ (r : A) (hr : IsSelfAdjoint r) (m : ℕ) :
    cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) r = npowSucc r m := by
  induction m with
  | zero =>
    simpa [npowSucc, pow_one] using cfcₙ_id' ℝ r hr
  | succ m ih =>
    have hmul : cfcₙ (fun t : ℝ ↦ t ^ (m + 1) * t) r =
        cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) r * cfcₙ (fun t : ℝ ↦ t) r :=
      cfcₙ_mul (fun t : ℝ ↦ t ^ (m + 1)) (fun t : ℝ ↦ t) r
        (continuous_pow (m + 1)).continuousOn (by simp) continuousOn_id rfl
    have hpow : (fun t : ℝ ↦ t ^ (m + 1 + 1)) = (fun t : ℝ ↦ t ^ (m + 1) * t) := by
      ext t; rw [pow_succ]
    rw [hpow, hmul, ih, cfcₙ_id' ℝ r hr, npowSucc]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_npowSucc_eq_zero {b r : A} (hbr : b * r = 0) (m : ℕ) :
    b * npowSucc r m = 0 := by
  induction m with
  | zero => exact hbr
  | succ m ih => rw [npowSucc, ← mul_assoc, ih, zero_mul]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_cfcₙ_poly_sub_zero_eq_zero {b r : A} (hr : IsSelfAdjoint r) (hbr : b * r = 0)
    (p : Polynomial ℝ) :
    b * cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) r = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [hfun,
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) r
        (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      mul_add, ih₁, ih₂, add_zero]
  | monomial k a =>
    cases k with
    | zero =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 a).eval t -
          (Polynomial.monomial 0 a).eval 0) = (0 : ℝ → ℝ) := by
        ext t; simp
      rw [hfun, cfcₙ_zero, mul_zero]
    | succ m =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) a).eval t -
          (Polynomial.monomial (m + 1) a).eval 0) = fun t : ℝ ↦ a * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      rw [hfun,
        cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) r
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_pow_succ r hr m, mul_smul_comm, mul_npowSucc_eq_zero hbr m, smul_zero]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_cfcₙ_eq_zero_of_mul_eq_zero {b r : A} (hr : IsSelfAdjoint r)
    (hbr : b * r = 0) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    b * cfcₙ f r = 0 := by
  by_cases hb0 : b = 0
  · simp [hb0]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  refine norm_eq_zero.mp
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg (b * cfcₙ f r)))
  rw [zero_add]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(‖r‖ + 1)) (‖r‖ + 1) f
    hf.continuousOn (ε / (4 * ‖b‖)) (div_pos hε (by positivity))
  let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hg_c : Continuous g := p.continuous.sub continuous_const
  have hg0 : g 0 = 0 := sub_self _
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(‖r‖ + 1)) (‖r‖ + 1) :=
    ⟨by linarith [norm_nonneg r], by linarith [norm_nonneg r]⟩
  have hg_approx : ∀ t ∈ quasispectrum ℝ r, ‖f t - g t‖ < ε / (2 * ‖b‖) := by
    intro t ht
    have ht_norm := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le r ht hr
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have ht_mem : t ∈ Set.Icc (-(‖r‖ + 1)) (‖r‖ + 1) :=
      ⟨by linarith, by linarith⟩
    have hpt := hp t ht_mem
    have hp0 := hp 0 h0_mem
    rw [abs_sub_comm] at hpt
    have hdiff : f t - g t = (f t - p.eval t) + (p.eval 0 - f 0) := by
      dsimp [g]; rw [hf0]; ring
    rw [Real.norm_eq_abs, hdiff]
    exact ((abs_add_le _ _).trans_lt (add_lt_add hpt hp0)).trans_eq (by ring)
  have hsub : b * cfcₙ f r = b * cfcₙ (fun t : ℝ ↦ f t - g t) r := by
    rw [cfcₙ_sub f g r hf.continuousOn hf0 hg_c.continuousOn hg0,
      mul_sub, mul_cfcₙ_poly_sub_zero_eq_zero hr hbr p, sub_zero]
  rw [hsub]
  calc ‖b * cfcₙ (fun t : ℝ ↦ f t - g t) r‖
      ≤ ‖b‖ * ‖cfcₙ (fun t : ℝ ↦ f t - g t) r‖ := norm_mul_le _ _
    _ ≤ ‖b‖ * (ε / (2 * ‖b‖)) :=
        mul_le_mul_of_nonneg_left (norm_cfcₙ_le fun t ht ↦ (hg_approx t ht).le) hb_pos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Key sandwich factorization: if $0 \le y$ and $(y : A^{+1}) \le (z : A^{+1}) + \delta \cdot 1$
with $0 \le \delta < \varepsilon$, then $(y - \varepsilon)_+ \le g_\delta(y) z g_\delta(y)$ for a
positive contraction $g_\delta(y) \in A_+$. -/
theorem cutDown_le_conj_of_inr_le_add_smul {y z : A} (hy : 0 ≤ y)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδε : δ < ε)
    (hle : (y : Unitization ℂ A) ≤ (z : Unitization ℂ A) + δ • (1 : Unitization ℂ A)) :
    ∃ g : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ CStarAlgebra.cutDown ε y ≤ g * z * g := by
  have hε : 0 < ε := lt_of_le_of_lt hδ0 hδε
  have hy_sa : IsSelfAdjoint y := hy.isSelfAdjoint
  let g : A := cfcₙ (shiftSqrtFun δ ε) y
  have hg_nonneg : 0 ≤ g := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hg_sa : IsSelfAdjoint g := hg_nonneg.isSelfAdjoint
  have hg_norm : ‖g‖ ≤ 1 := by
    refine norm_cfcₙ_le fun t _ ↦ ?_
    rw [Real.norm_of_nonneg (show 0 ≤ shiftSqrtFun δ ε t from Real.sqrt_nonneg _)]
    exact shiftSqrtFun_le_one hδε t
  refine ⟨g, hg_nonneg, hg_norm, ?_⟩
  rw [← Unitization.inr_le_inr_iff, Unitization.inr_mul, Unitization.inr_mul]
  have hcut_eq : ((CStarAlgebra.cutDown ε y : A) : Unitization ℂ A) =
      (g : Unitization ℂ A) * ((y : Unitization ℂ A) - δ • (1 : Unitization ℂ A)) *
        (g : Unitization ℂ A) := by
    have h1 : CStarAlgebra.cutDown ε y =
        cfcₙ (fun t ↦ shiftSqrtFun δ ε t * (t - δ) * shiftSqrtFun δ ε t) y := by
      rw [CStarAlgebra.cutDown_def]
      refine cfcₙ_congr fun t _ ↦ ?_
      dsimp [shiftSqrtFun]
      rw [show Real.sqrt (CStarAlgebra.cutFun ε t / max (t - δ) (ε - δ)) * (t - δ) *
          Real.sqrt (CStarAlgebra.cutFun ε t / max (t - δ) (ε - δ)) =
          (Real.sqrt (CStarAlgebra.cutFun ε t / max (t - δ) (ε - δ)) *
            Real.sqrt (CStarAlgebra.cutFun ε t / max (t - δ) (ε - δ))) * (t - δ) by ring,
        Real.mul_self_sqrt (div_nonneg (CStarAlgebra.cutFun_nonneg ε t)
          (le_trans (sub_pos.mpr hδε).le (le_max_right _ _)))]
      by_cases htε : t ≤ ε
      · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr htε), zero_div, zero_mul]
      · push Not at htε
        rw [max_eq_left (show ε - δ ≤ t - δ by linarith), CStarAlgebra.cutFun_apply,
          max_eq_left (sub_nonneg.mpr htε.le),
          div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hδε)
            (show ε - δ ≤ t - δ by linarith)))]
    rw [h1, Unitization.real_cfcₙ_eq_cfc_inr y _ (by simp [shiftSqrtFun_zero hε]),
      show (g : Unitization ℂ A) = cfc (shiftSqrtFun δ ε) (y : Unitization ℂ A) from
        Unitization.real_cfcₙ_eq_cfc_inr y (shiftSqrtFun δ ε) (shiftSqrtFun_zero hε)]
    have hcont_g : ContinuousOn (shiftSqrtFun δ ε) (spectrum ℝ (y : Unitization ℂ A)) :=
      (continuous_shiftSqrtFun hδε).continuousOn
    have hcont_sub : ContinuousOn (fun t : ℝ ↦ t - δ) (spectrum ℝ (y : Unitization ℂ A)) :=
      (continuous_id.sub continuous_const).continuousOn
    rw [cfc_mul (fun t ↦ shiftSqrtFun δ ε t * (t - δ)) (shiftSqrtFun δ ε)
        (y : Unitization ℂ A) (hcont_g.mul hcont_sub) hcont_g,
      cfc_mul (shiftSqrtFun δ ε) (fun t : ℝ ↦ t - δ) (y : Unitization ℂ A) hcont_g hcont_sub,
      cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ δ) (y : Unitization ℂ A)
        continuousOn_id continuousOn_const,
      cfc_id' ℝ (y : Unitization ℂ A) (hy_sa.inr ℂ),
      cfc_const δ (y : Unitization ℂ A) (hy_sa.inr ℂ), Algebra.algebraMap_eq_smul_one]
  rw [hcut_eq]
  exact (hg_sa.inr ℂ).conjugate_le_conjugate (sub_le_iff_le_add.mpr hle)

/-- **Core Loewner-shift cut-down lemma**: If $0 \le y$, $0 \le \delta < \varepsilon$, and
$(y : A^{+1}) \le (z : A^{+1}) + \delta \cdot 1$, then $(y - \varepsilon)_+ \precsim z$. -/
theorem cutDown_cuntzSubequiv_of_inr_le_add_smul {y z : A} (hy : 0 ≤ y)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδε : δ < ε)
    (hle : (y : Unitization ℂ A) ≤ (z : Unitization ℂ A) + δ • (1 : Unitization ℂ A)) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε y) z := by
  obtain ⟨g, hg_nonneg, _, hle_conj⟩ := cutDown_le_conj_of_inr_le_add_smul hy hδ0 hδε hle
  refine (CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg ε y) hle_conj).trans ?_
  simpa only [hg_nonneg.isSelfAdjoint.star_eq] using CStarAlgebra.cuntzSubequiv_star_mul_mul z g

omit [PartialOrder A] [StarOrderedRing A] in
private lemma realPart_sub_norm_lt {y w : A} (hy : IsSelfAdjoint y) {η : ℝ} (h : ‖y - w‖ < η) :
    ‖y - (1 / 2 : ℂ) • (w + star w)‖ < η := by
  have havg : y - (1 / 2 : ℂ) • (w + star w) =
      (1 / 2 : ℂ) • (y - w) + (1 / 2 : ℂ) • star (y - w) := by
    rw [star_sub, hy.star_eq, ← smul_add, sub_add_sub_comm]
    have h2 : (1 / 2 : ℂ) • (y + y) = y := by
      rw [← two_smul ℂ y, smul_smul]; norm_num
    rw [smul_sub, h2]
  rw [havg]
  calc ‖(1 / 2 : ℂ) • (y - w) + (1 / 2 : ℂ) • star (y - w)‖
      ≤ ‖(1 / 2 : ℂ) • (y - w)‖ + ‖(1 / 2 : ℂ) • star (y - w)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖y - w‖ + (1 / 2 : ℝ) * ‖y - w‖ := by
          simp only [norm_smul, norm_star, norm_div, norm_one, RCLike.norm_ofNat]
    _ < η := by linarith

omit [PartialOrder A] [StarOrderedRing A] in
private lemma selfAdjoint_realPart_bxb {b x : A} (hb : IsSelfAdjoint b) :
    IsSelfAdjoint ((1 / 2 : ℂ) • (x + star x)) ∧
      (1 / 2 : ℂ) • (b * x * b + star (b * x * b)) =
        b * ((1 / 2 : ℂ) • (x + star x)) * b := by
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
  · simp only [star_mul, hb.star_eq, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- Every positive element in the singly generated hereditary subalgebra $\overline{b A b}$
is Cuntz subequivalent to $b$. -/
theorem cuntzSubequiv_of_mem_hereditaryGen {b y : A} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hy_mem : y ∈ CStarAlgebra.hereditaryGen hb) :
    CStarAlgebra.CuntzSubequiv y b := by
  refine CStarAlgebra.cuntzSubequiv_of_forall_cutDown hy fun ε hε ↦ ?_
  rw [CStarAlgebra.mem_hereditaryGen_iff, Metric.mem_closure_iff] at hy_mem
  obtain ⟨_, ⟨x, rfl⟩, hzy⟩ := hy_mem (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hzy
  obtain ⟨hr_sa, hbrb_eq⟩ := selfAdjoint_realPart_bxb hb.isSelfAdjoint
  have hbrb_close : ‖y - b * ((1 / 2 : ℂ) • (x + star x)) * b‖ < ε / 2 := by
    rw [← hbrb_eq]; exact realPart_sub_norm_lt hy.isSelfAdjoint hzy
  obtain ⟨r, hr_eq⟩ : ∃ r : A, r = (1 / 2 : ℂ) • (x + star x) := ⟨_, rfl⟩
  rw [← hr_eq] at hr_sa hbrb_close
  have hbrb_sa : IsSelfAdjoint (b * r * b) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hb.isSelfAdjoint.star_eq, hr_sa.star_eq, mul_assoc]
  have hbrb_le : b * r * b ≤ ‖r‖ • (b * b) := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_mul, Unitization.inr_mul,
      Unitization.inr_smul, Unitization.inr_mul]
    have hr_le : (r : Unitization ℂ A) ≤ ‖r‖ • (1 : Unitization ℂ A) := by
      simpa only [Unitization.norm_inr] using cstar_le_smul_one_of_selfAdjoint (hr_sa.inr ℂ)
    simpa only [mul_smul_comm, smul_mul_assoc, mul_one] using
      (hb.isSelfAdjoint.inr ℂ).conjugate_le_conjugate hr_le
  have hy_le : (y : Unitization ℂ A) ≤
      ((‖r‖ • (b * b) : A) : Unitization ℂ A) + (ε / 2) • (1 : Unitization ℂ A) := by
    have hnorm1 : ‖(y : Unitization ℂ A) - ((b * r * b : A) : Unitization ℂ A)‖ ≤ ε / 2 := by
      rw [← Unitization.inr_sub, Unitization.norm_inr]; exact hbrb_close.le
    have h1 := cstar_le_add_smul_of_norm_sub_le (hy.isSelfAdjoint.inr ℂ) (hbrb_sa.inr ℂ) hnorm1
    exact h1.trans (add_le_add_left (Unitization.inr_mono hbrb_le) _)
  have hcut_sub := cutDown_cuntzSubequiv_of_inr_le_add_smul hy
    (half_pos hε).le (half_lt_self hε) hy_le
  refine hcut_sub.trans ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    refine fun η hη ↦ ?_
    obtain ⟨d, hd⟩ := (CStarAlgebra.cuntzEquiv_mul_self hb).2 (η / ‖r‖) (div_pos hη hpos)
    refine ⟨(Real.sqrt ‖r‖ : ℂ) • d, ?_⟩
    have hsq : star ((Real.sqrt ‖r‖ : ℂ)) * (Real.sqrt ‖r‖ : ℂ) = (‖r‖ : ℂ) := by
      change starRingEnd ℂ ((Real.sqrt ‖r‖ : ℝ) : ℂ) * _ = _
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have hsmul : star ((Real.sqrt ‖r‖ : ℂ) • d) * b * ((Real.sqrt ‖r‖ : ℂ) • d) =
        ‖r‖ • (star d * b * d) := by
      rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hsq,
        Complex.coe_smul]
    rw [hsmul, ← smul_sub, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm]
    exact (lt_div_iff₀ hpos).mp hd

/-- Additivity of Cuntz subequivalence on mutually orthogonal pairs:
if $b_1 b_2 = 0$, $a_1 \precsim b_1$, and $a_2 \precsim b_2$, then
$a_1 + a_2 \precsim b_1 + b_2$. -/
theorem cuntzSubequiv_add_of_mul_eq_zero {a₁ a₂ b₁ b₂ : A}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb_orth : b₁ * b₂ = 0)
    (h₁ : CStarAlgebra.CuntzSubequiv a₁ b₁) (h₂ : CStarAlgebra.CuntzSubequiv a₂ b₂) :
    CStarAlgebra.CuntzSubequiv (a₁ + a₂) (b₁ + b₂) := by
  intro ε hε
  obtain ⟨x₁, hx₁⟩ := h₁ (ε / 4) (by positivity)
  obtain ⟨x₂, hx₂⟩ := h₂ (ε / 4) (by positivity)
  have h_approx (b x a : A) (hb : 0 ≤ b) (hx : ‖star x * b * x - a‖ < ε / 4) :
      ∃ δ : ℝ, 0 < δ ∧
        ‖star (cfcₙ (CStarAlgebra.ratSatFun δ) b * x) * b *
            (cfcₙ (CStarAlgebra.ratSatFun δ) b * x) - a‖ < ε / 2 := by
    let M : ℝ := ‖x‖ ^ 2 * (‖b‖ + 1) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 (ε / (8 * M)), by positivity, ?_⟩
    set δ := min 1 (ε / (8 * M))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ ε / (8 * M) := min_le_right _ _
    let f := CStarAlgebra.ratSatFun δ
    have hf_c : Continuous f := CStarAlgebra.continuous_ratSatFun hδ_pos
    have hconj_b : cfcₙ f b * b * cfcₙ f b - b =
        cfcₙ (fun t : ℝ ↦ f t * t * f t - t) b := by
      have hc := cfcₙ_conj_eq (a := b) hf_c (CStarAlgebra.ratSatFun_zero δ) continuous_id rfl
      have hid_b : cfcₙ (id : ℝ → ℝ) b = b := cfcₙ_id' ℝ b hb.isSelfAdjoint
      calc cfcₙ f b * b * cfcₙ f b - b
          = cfcₙ f b * cfcₙ id b * cfcₙ f b - cfcₙ id b := by rw [hid_b]
        _ = cfcₙ (fun t ↦ f t * id t * f t) b - cfcₙ id b := by rw [hc]
        _ = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) b :=
            (cfcₙ_sub (fun t ↦ f t * id t * f t) id b
              ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp)
              continuousOn_id rfl).symm
    have hnorm_b : ‖cfcₙ f b * b * cfcₙ f b - b‖ ≤ 2 * δ := by
      rw [hconj_b]
      refine norm_cfcₙ_le fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
      have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ_pos
      have hval : f t * t * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) := by
        dsimp [f]; rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
      rw [hval, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ_pos.le ht0]
    have hsplit : star (cfcₙ f b * x) * b * (cfcₙ f b * x) - a =
        star x * (cfcₙ f b * b * cfcₙ f b - b) * x + (star x * b * x - a) := by
      simp only [star_mul, (IsSelfAdjoint.cfcₙ (f := f) (a := b)).star_eq, mul_sub, sub_mul,
        mul_assoc]
      abel
    have hterm1 : ‖star x * (cfcₙ f b * b * cfcₙ f b - b) * x‖ ≤ ε / 4 :=
      calc ‖star x * (cfcₙ f b * b * cfcₙ f b - b) * x‖
          ≤ ‖star x‖ * ‖cfcₙ f b * b * cfcₙ f b - b‖ * ‖x‖ := norm_mul₃_le
        _ = ‖x‖ ^ 2 * ‖cfcₙ f b * b * cfcₙ f b - b‖ := by rw [norm_star]; ring
        _ ≤ M * (2 * δ) :=
            mul_le_mul (by dsimp [M]; nlinarith [norm_nonneg b, sq_nonneg ‖x‖])
              hnorm_b (norm_nonneg _) hM_pos.le
        _ ≤ M * (2 * (ε / (8 * M))) := by gcongr
        _ = ε / 4 := by field_simp; norm_num
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_approx b₁ x₁ a₁ hb₁ hx₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_approx b₂ x₂ a₂ hb₂ hx₂
  let d₁ := cfcₙ (CStarAlgebra.ratSatFun δ₁) b₁ * x₁
  let d₂ := cfcₙ (CStarAlgebra.ratSatFun δ₂) b₂ * x₂
  have hb₂₁ : b₂ * b₁ = 0 := by
    simpa [star_mul, hb₁.isSelfAdjoint.star_eq, hb₂.isSelfAdjoint.star_eq] using
      congrArg star hb_orth
  have hb₂_d₁ : b₂ * d₁ = 0 := by
    dsimp [d₁]
    rw [← mul_assoc, mul_cfcₙ_eq_zero_of_mul_eq_zero hb₁.isSelfAdjoint hb₂₁
      (CStarAlgebra.continuous_ratSatFun hδ₁_pos) (CStarAlgebra.ratSatFun_zero δ₁), zero_mul]
  have hb₁_d₂ : b₁ * d₂ = 0 := by
    dsimp [d₂]
    rw [← mul_assoc, mul_cfcₙ_eq_zero_of_mul_eq_zero hb₂.isSelfAdjoint hb_orth
      (CStarAlgebra.continuous_ratSatFun hδ₂_pos) (CStarAlgebra.ratSatFun_zero δ₂), zero_mul]
  have hd₁_b₂ : star d₁ * b₂ = 0 := by
    simpa [star_mul, hb₂.isSelfAdjoint.star_eq] using congrArg star hb₂_d₁
  have hd₂_b₁ : star d₂ * b₁ = 0 := by
    simpa [star_mul, hb₁.isSelfAdjoint.star_eq] using congrArg star hb₁_d₂
  refine ⟨d₁ + d₂, ?_⟩
  have hcross : star (d₁ + d₂) * (b₁ + b₂) * (d₁ + d₂) =
      star d₁ * b₁ * d₁ + star d₂ * b₂ * d₂ := by
    have h1 : star d₁ * (b₁ * d₂) = 0 := by rw [hb₁_d₂, mul_zero]
    have h2 : star d₁ * (b₂ * d₁) = 0 := by rw [hb₂_d₁, mul_zero]
    have h3 : star d₁ * (b₂ * d₂) = 0 := by rw [← mul_assoc, hd₁_b₂, zero_mul]
    have h4 : star d₂ * (b₁ * d₁) = 0 := by rw [← mul_assoc, hd₂_b₁, zero_mul]
    have h5 : star d₂ * (b₁ * d₂) = 0 := by rw [hb₁_d₂, mul_zero]
    have h6 : star d₂ * (b₂ * d₁) = 0 := by rw [hb₂_d₁, mul_zero]
    calc star (d₁ + d₂) * (b₁ + b₂) * (d₁ + d₂)
        = (star d₁ * b₁ * d₁ + star d₁ * b₁ * d₂ + star d₁ * b₂ * d₁ + star d₁ * b₂ * d₂) +
          (star d₂ * b₁ * d₁ + star d₂ * b₁ * d₂ + star d₂ * b₂ * d₁ + star d₂ * b₂ * d₂) := by
            simp only [star_add, add_mul, mul_add]
            abel
      _ = star d₁ * b₁ * d₁ + star d₂ * b₂ * d₂ := by
            simp only [mul_assoc, h1, h2, h3, h4, h5, h6, add_zero, zero_add]
  rw [hcross, show star d₁ * b₁ * d₁ + star d₂ * b₂ * d₂ - (a₁ + a₂) =
      (star d₁ * b₁ * d₁ - a₁) + (star d₂ * b₂ * d₂ - a₂) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma inr_le_cutDown_add_smul {w : A} (hw : 0 ≤ w) {ε : ℝ} (hε : 0 ≤ ε) :
    (w : Unitization ℂ A) ≤
      ((CStarAlgebra.cutDown ε w : A) : Unitization ℂ A) + ε • (1 : Unitization ℂ A) := by
  rw [CStarAlgebra.cutDown_def,
    Unitization.real_cfcₙ_eq_cfc_inr w (CStarAlgebra.cutFun ε)
      (CStarAlgebra.cutFun_zero_of_nonneg hε)]
  have hid : (w : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (w : Unitization ℂ A) :=
    (cfc_id' ℝ (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ)).symm
  conv_lhs => rw [hid]
  rw [← Algebra.algebraMap_eq_smul_one,
    ← cfc_const ε (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ),
    ← cfc_add (f := CStarAlgebra.cutFun ε) (g := fun _ : ℝ ↦ ε) (w : Unitization ℂ A)
      (CStarAlgebra.continuous_cutFun ε).continuousOn continuousOn_const]
  refine cfc_mono (fun t _ ↦ ?_) continuousOn_id
    ((CStarAlgebra.continuous_cutFun ε).continuousOn.add continuousOn_const)
  rw [CStarAlgebra.cutFun_apply]
  linarith [le_max_left (t - ε) 0]

/-- Loewner monotonicity of cut-downs (**Theorem 2.1 (4)**):
$0 \le a \le b$ and $\varepsilon \ge 0$ imply $(a - \varepsilon)_+ \precsim (b - \varepsilon)_+$. -/
theorem cutDown_cuntzSubequiv_of_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε a) (CStarAlgebra.cutDown ε b) := by
  have hb : 0 ≤ b := ha.trans hab
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [CStarAlgebra.cutDown_zero_eps ha, CStarAlgebra.cutDown_zero_eps hb]
    exact CStarAlgebra.CuntzSubequiv.of_le ha hab
  · refine CStarAlgebra.cuntzSubequiv_of_forall_cutDown (CStarAlgebra.cutDown_nonneg ε a)
      fun η hη ↦ ?_
    rw [CStarAlgebra.cutDown_cutDown a hε hη.le]
    exact cutDown_cuntzSubequiv_of_inr_le_add_smul ha hε (by linarith)
      ((Unitization.inr_mono hab).trans (inr_le_cutDown_add_smul hb hε))

/-- Subadditivity of cut-downs under norm approximation: if $0 \le x, y, z$, $0 \le \varepsilon_1,
\varepsilon_2$, $0 < \delta$, $\|x - (y + z)\| < \delta$, and
$\varepsilon_1 + \varepsilon_2 + \delta < \varepsilon$, then
$(x - \varepsilon)_+ \precsim (y - \varepsilon_1)_+ + (z - \varepsilon_2)_+$. -/
theorem cuntzSubequiv_cutDown_add_of_norm_sub_lt {x y z : A}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {ε₁ ε₂ δ ε : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hδ : 0 < δ)
    (hnorm : ‖x - (y + z)‖ < δ) (hε : ε₁ + ε₂ + δ < ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε x)
      (CStarAlgebra.cutDown ε₁ y + CStarAlgebra.cutDown ε₂ z) := by
  have hnorm_inr :
      ‖(x : Unitization ℂ A) - ((y + z : A) : Unitization ℂ A)‖ ≤ δ := by
    rw [← Unitization.inr_sub, Unitization.norm_inr]
    exact hnorm.le
  have hle_sum := cstar_le_add_smul_of_norm_sub_le (hx.isSelfAdjoint.inr ℂ)
    (((add_nonneg hy hz).isSelfAdjoint).inr ℂ) hnorm_inr
  rw [Unitization.inr_add] at hle_sum
  have htot := cstar_add_le_add_smul hle_sum (inr_le_cutDown_add_smul hy hε₁)
    (inr_le_cutDown_add_smul hz hε₂)
  rw [← Unitization.inr_add] at htot
  exact cutDown_cuntzSubequiv_of_inr_le_add_smul hx (by positivity) hε htot

/-- In $\mathrm{M}_2(A)$, the padded sum $u + v$ ($u, v \in A_+$) is Cuntz subequivalent to the
diagonal direct sum $u \oplus v$. -/
theorem padToMatrix_add_cuntzSubequiv_blockDiagMatrix {u v : A} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix 2 (StabilizedPos.ofOne (add_nonneg hu hv)).mat)
      (blockDiagMatrix (StabilizedPos.ofOne hu).mat (StabilizedPos.ofOne hv).mat) := by
  intro ε hε
  have h_approx (w : A) (hw : 0 ≤ w) :
      ∃ δ : ℝ, 0 < δ ∧
        ‖cfcₙ (CStarAlgebra.ratSatFun δ) w * w * cfcₙ (CStarAlgebra.ratSatFun δ) w - w‖ <
          ε / 2 := by
    refine ⟨min 1 (ε / 8), by positivity, ?_⟩
    set δ := min 1 (ε / 8)
    have hδ_pos : 0 < δ := by positivity
    let f := CStarAlgebra.ratSatFun δ
    have hf_c : Continuous f := CStarAlgebra.continuous_ratSatFun hδ_pos
    have hconj : cfcₙ f w * w * cfcₙ f w - w = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) w := by
      have hc := cfcₙ_conj_eq (a := w) hf_c (CStarAlgebra.ratSatFun_zero δ) continuous_id rfl
      have hid_w : cfcₙ (id : ℝ → ℝ) w = w := cfcₙ_id' ℝ w hw.isSelfAdjoint
      calc cfcₙ f w * w * cfcₙ f w - w
          = cfcₙ f w * cfcₙ id w * cfcₙ f w - cfcₙ id w := by rw [hid_w]
        _ = cfcₙ (fun t ↦ f t * id t * f t) w - cfcₙ id w := by rw [hc]
        _ = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) w :=
            (cfcₙ_sub (fun t ↦ f t * id t * f t) id w
              ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp)
              continuousOn_id rfl).symm
    rw [hconj]
    refine (norm_cfcₙ_le (c := 2 * δ) fun t ht ↦ ?_).trans_lt ?_
    · have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg w hw t ht
      have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ_pos
      have hval : f t * t * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) := by
        dsimp [f]; rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
      rw [hval, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ_pos.le ht0]
    · calc 2 * δ ≤ 2 * (ε / 8) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
        _ < ε / 2 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_approx u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_approx v hv
  let eu : A := cfcₙ (CStarAlgebra.ratSatFun δ₁) u
  let ev : A := cfcₙ (CStarAlgebra.ratSatFun δ₂) v
  let W : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then eu else ev) else 0
  let z : A := (eu * u * eu - u) + (ev * v * ev - v)
  let Z : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then z else 0
  let mu : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix <| Matrix.of fun _ _ ↦ u
  let mv : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix <| Matrix.of fun _ _ ↦ v
  let muv : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix <| Matrix.of fun _ _ ↦ u + v
  refine ⟨W, ?_⟩
  have hW_mul : star W * blockDiagMatrix mu mv * W - padToMatrix 2 muv = Z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, z, W, blockDiagMatrix_apply, padToMatrix_apply, mu, mv, muv, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, Fin.sum_univ_two, eu, ev,
        (IsSelfAdjoint.cfcₙ (f := CStarAlgebra.ratSatFun δ₁) (a := u)).star_eq,
        (IsSelfAdjoint.cfcₙ (f := CStarAlgebra.ratSatFun δ₂) (a := v)).star_eq]; abel
  have hZ_norm : ‖Z‖ ≤ ‖z‖ := by
    refine (cstarMatrix_norm_le_sum Z).trans_eq ?_
    simp [Z, Fin.sum_univ_two]
  change ‖star W * blockDiagMatrix mu mv * W - padToMatrix 2 muv‖ < ε
  rw [hW_mul]
  calc ‖Z‖ ≤ ‖z‖ := hZ_norm
    _ ≤ ‖eu * u * eu - u‖ + ‖ev * v * ev - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hδ₁ hδ₂
    _ = ε := add_halves ε

/-! ### Adjoint and Conjugation Cut-Down Theorems (Theorems 2.1(5) and 2.2) -/

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_npowSucc_star_mul_self (c : A) (m : ℕ) :
    c * npowSucc (star c * c) m = npowSucc (c * star c) m * c := by
  induction m with
  | zero => simp [npowSucc, mul_assoc]
  | succ m ihm =>
    calc c * npowSucc (star c * c) (m + 1)
        = (c * npowSucc (star c * c) m) * (star c * c) := by simp [npowSucc, mul_assoc]
      _ = npowSucc (c * star c) m * (c * star c) * c := by rw [ihm]; simp [mul_assoc]
      _ = npowSucc (c * star c) (m + 1) * c := by simp [npowSucc]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_cfcₙ_poly_sub_zero_star_mul_self (c : A) (p : Polynomial ℝ) :
    c * cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) (star c * c) =
      cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) (c * star c) * c := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [hfun,
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0)
        (star c * c) (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0)
        (c * star c) (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      mul_add, add_mul, ih₁, ih₂]
  | monomial k a =>
    cases k with
    | zero =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 a).eval t -
          (Polynomial.monomial 0 a).eval 0) = (0 : ℝ → ℝ) := by
        ext t; simp
      rw [hfun, cfcₙ_zero, cfcₙ_zero, mul_zero, zero_mul]
    | succ m =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) a).eval t -
          (Polynomial.monomial (m + 1) a).eval 0) = fun t : ℝ ↦ a * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      rw [hfun,
        cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) (star c * c)
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) (c * star c)
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_pow_succ (star c * c) (IsSelfAdjoint.star_mul_self c) m,
        cfcₙ_pow_succ (c * star c) (IsSelfAdjoint.mul_star_self c) m,
        mul_smul_comm, smul_mul_assoc, mul_npowSucc_star_mul_self c m]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_cfcₙ_star_mul_self (c : A) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    c * cfcₙ f (star c * c) = cfcₙ f (c * star c) * c := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let B : ℝ := max ‖star c * c‖ ‖c * star c‖ + 1
  refine sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (norm_nonneg (c * cfcₙ f (star c * c) - cfcₙ f (c * star c) * c))))
  rw [zero_add]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f
    hf.continuousOn (ε / (8 * ‖c‖)) (div_pos hε (by positivity))
  let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hg_c : Continuous g := p.continuous.sub continuous_const
  have hg0 : g 0 = 0 := sub_self _
  have hB_pos : 0 ≤ B :=
    add_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) zero_le_one
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, by linarith⟩
  have hg_approx (x : A) (hx : IsSelfAdjoint x) (hxB : ‖x‖ ≤ B) :
      ‖cfcₙ f x - cfcₙ g x‖ ≤ ε / (4 * ‖c‖) := by
    rw [← cfcₙ_sub f g x hf.continuousOn hf0 hg_c.continuousOn hg0]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_norm := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le x ht hx
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have ht_mem : t ∈ Set.Icc (-B) B := ⟨by linarith, by linarith⟩
    have hpt := hp t ht_mem
    have hp0 := hp 0 h0_mem
    rw [abs_sub_comm] at hpt
    have hdiff : f t - g t = (f t - p.eval t) + (p.eval 0 - f 0) := by
      dsimp [g]; rw [hf0]; ring
    rw [Real.norm_eq_abs, hdiff]
    exact ((abs_add_le _ _).trans (add_le_add hpt.le hp0.le)).trans_eq (by ring)
  have hcomm_g := mul_cfcₙ_poly_sub_zero_star_mul_self c p
  have hsplit : c * cfcₙ f (star c * c) - cfcₙ f (c * star c) * c =
      c * (cfcₙ f (star c * c) - cfcₙ g (star c * c)) +
      (cfcₙ g (c * star c) - cfcₙ f (c * star c)) * c := by
    rw [mul_sub, sub_mul, hcomm_g]; abel
  rw [hsplit]
  have h1 := hg_approx (star c * c) (IsSelfAdjoint.star_mul_self c)
    (by dsimp [B]; linarith [le_max_left ‖star c * c‖ ‖c * star c‖])
  have h2 := hg_approx (c * star c) (IsSelfAdjoint.mul_star_self c)
    (by dsimp [B]; linarith [le_max_right ‖star c * c‖ ‖c * star c‖])
  rw [norm_sub_rev] at h2
  calc ‖c * (cfcₙ f (star c * c) - cfcₙ g (star c * c)) +
          (cfcₙ g (c * star c) - cfcₙ f (c * star c)) * c‖
      ≤ ‖c‖ * ‖cfcₙ f (star c * c) - cfcₙ g (star c * c)‖ +
          ‖cfcₙ g (c * star c) - cfcₙ f (c * star c)‖ * ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖c‖ * (ε / (4 * ‖c‖)) + (ε / (4 * ‖c‖)) * ‖c‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hc_pos.le)
          (mul_le_mul_of_nonneg_right h2 hc_pos.le)
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

private lemma cutDown_mul_star_cuntzSubequiv (c : A) {ε : ℝ} (hε : 0 ≤ ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (c * star c))
      (CStarAlgebra.cutDown ε (star c * c)) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [CStarAlgebra.cutDown_zero_eps (mul_star_self_nonneg c),
      CStarAlgebra.cutDown_zero_eps (star_mul_self_nonneg c)]
    exact (CStarAlgebra.cuntzEquiv_star_mul_self_comm c).2
  · refine CStarAlgebra.cuntzSubequiv_of_forall_cutDown
      (CStarAlgebra.cutDown_nonneg ε (c * star c)) fun η hη ↦ ?_
    rw [CStarAlgebra.cutDown_cutDown (c * star c) hε hη.le]
    let f : ℝ → ℝ := fun t ↦
      Real.sqrt (CStarAlgebra.cutFun (ε + η) t / (max (t - ε) η * max t (ε + η)))
    have hden (t : ℝ) : 0 < max (t - ε) η * max t (ε + η) :=
      mul_pos (lt_of_lt_of_le hη (le_max_right _ _))
        (lt_of_lt_of_le (add_pos hε_pos hη) (le_max_right _ _))
    have hf_c : Continuous f :=
      Real.continuous_sqrt.comp <| Continuous.div (CStarAlgebra.continuous_cutFun (ε + η))
        (((continuous_id.sub continuous_const).max continuous_const).mul
          (continuous_id.max continuous_const)) fun t ↦ ne_of_gt (hden t)
    have hf0 : f 0 = 0 := by
      dsimp [f]
      rw [CStarAlgebra.cutFun_zero_of_nonneg (by positivity), zero_div, Real.sqrt_zero]
    let d : A := star c * cfcₙ f (c * star c)
    have hd_eq : star d * CStarAlgebra.cutDown ε (star c * c) * d =
        CStarAlgebra.cutDown (ε + η) (c * star c) := by
      have hcomm : c * CStarAlgebra.cutDown ε (star c * c) =
          CStarAlgebra.cutDown ε (c * star c) * c :=
        mul_cfcₙ_star_mul_self c (CStarAlgebra.continuous_cutFun ε)
          (CStarAlgebra.cutFun_zero_of_nonneg hε)
      have hmid : CStarAlgebra.cutDown ε (c * star c) * (c * star c) =
          cfcₙ (fun t : ℝ ↦ CStarAlgebra.cutFun ε t * t) (c * star c) := by
        rw [CStarAlgebra.cutDown_def]
        conv_lhs => enter [2]; rw [← cfcₙ_id' ℝ (c * star c) (IsSelfAdjoint.mul_star_self c)]
        exact (cfcₙ_mul (CStarAlgebra.cutFun ε) (fun t : ℝ ↦ t) (c * star c)
          (CStarAlgebra.continuous_cutFun ε).continuousOn
          (CStarAlgebra.cutFun_zero_of_nonneg hε) continuousOn_id rfl).symm
      have hconj := cfcₙ_conj_eq (a := c * star c) hf_c hf0
        ((CStarAlgebra.continuous_cutFun ε).mul (continuous_id : Continuous fun t : ℝ ↦ t))
        (by simp [CStarAlgebra.cutFun_zero_of_nonneg hε])
      calc star d * CStarAlgebra.cutDown ε (star c * c) * d
          = cfcₙ f (c * star c) * (c * CStarAlgebra.cutDown ε (star c * c)) *
              (star c * cfcₙ f (c * star c)) := by
            simp only [d, star_mul, star_star,
              (IsSelfAdjoint.cfcₙ (f := f) (a := c * star c)).star_eq, mul_assoc]
        _ = cfcₙ f (c * star c) * (CStarAlgebra.cutDown ε (c * star c) * (c * star c)) *
              cfcₙ f (c * star c) := by
            rw [hcomm]; simp only [mul_assoc]
        _ = cfcₙ f (c * star c) *
              cfcₙ (fun t : ℝ ↦ CStarAlgebra.cutFun ε t * t) (c * star c) *
              cfcₙ f (c * star c) := by
            rw [hmid]
        _ = cfcₙ (fun t : ℝ ↦ f t * (CStarAlgebra.cutFun ε t * t) * f t) (c * star c) := hconj
        _ = CStarAlgebra.cutDown (ε + η) (c * star c) := by
            rw [CStarAlgebra.cutDown_def]
            refine cfcₙ_congr fun t _ ↦ ?_
            dsimp [f]
            rw [show Real.sqrt (CStarAlgebra.cutFun (ε + η) t / (max (t - ε) η * max t (ε + η))) *
                  (CStarAlgebra.cutFun ε t * t) *
                  Real.sqrt (CStarAlgebra.cutFun (ε + η) t / (max (t - ε) η * max t (ε + η))) =
                (Real.sqrt (CStarAlgebra.cutFun (ε + η) t / (max (t - ε) η * max t (ε + η))) *
                  Real.sqrt (CStarAlgebra.cutFun (ε + η) t / (max (t - ε) η * max t (ε + η)))) *
                  (CStarAlgebra.cutFun ε t * t) by ring,
              Real.mul_self_sqrt (div_nonneg (CStarAlgebra.cutFun_nonneg (ε + η) t) (hden t).le)]
            by_cases ht : t ≤ ε + η
            · rw [CStarAlgebra.cutFun_apply (ε + η) t, max_eq_right (sub_nonpos.mpr ht),
                zero_div, zero_mul]
            · push Not at ht
              rw [max_eq_left (show η ≤ t - ε by linarith),
                max_eq_left (show ε + η ≤ t by linarith),
                CStarAlgebra.cutFun_apply (ε + η) t, max_eq_left (sub_nonneg.mpr ht.le),
                CStarAlgebra.cutFun_apply ε t, max_eq_left (by linarith),
                div_mul_cancel₀ _ (mul_ne_zero (by linarith) (by linarith))]
    exact fun δ hδ ↦ ⟨d, by rw [hd_eq, sub_self, norm_zero]; exact hδ⟩

/-- Adjoint cut-down equivalence (**Theorem 2.1 (5)**):
$(c c^* - \varepsilon)_+ \sim (c^* c - \varepsilon)_+$ for every $c \in A$ and $\varepsilon \ge 0$.
-/
theorem cutDown_mul_star_cuntzEquiv (c : A) {ε : ℝ} (hε : 0 ≤ ε) :
    CStarAlgebra.CuntzEquiv (CStarAlgebra.cutDown ε (c * star c))
      (CStarAlgebra.cutDown ε (star c * c)) :=
  ⟨cutDown_mul_star_cuntzSubequiv c hε,
    by simpa only [star_star] using cutDown_mul_star_cuntzSubequiv (star c) hε⟩

/-- Conjugation cut-down bound (**Theorem 2.2**, general nonzero $x$):
for $x \ne 0$, $b \in A_+$, and $\varepsilon > 0$,
$(x b x^* - \varepsilon)_+ \precsim x (b - \varepsilon / \|x\|^2)_+ x^* \precsim
(b - \varepsilon / \|x\|^2)_+$. -/
theorem cutDown_conj_cuntzSubequiv {x b : A} (hx : x ≠ 0) (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (x * b * star x))
        (x * CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b * star x) ∧
      CStarAlgebra.CuntzSubequiv (x * CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b * star x)
        (CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b) := by
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_norm_pos
  have hεx_pos : 0 < ε / ‖x‖ ^ 2 := div_pos hε hx_sq_pos
  refine ⟨?_, ?_⟩
  · refine CStarAlgebra.cuntzSubequiv_of_forall_cutDown
      (CStarAlgebra.cutDown_nonneg ε (x * b * star x)) fun η hη ↦ ?_
    rw [CStarAlgebra.cutDown_cutDown (x * b * star x) hε.le hη.le]
    have hnorm_x : ‖(x : Unitization ℂ A)‖ = ‖x‖ := Unitization.norm_inr x
    have hxx_le : (x : Unitization ℂ A) * star (x : Unitization ℂ A) ≤
        ‖(x : Unitization ℂ A)‖ ^ 2 • (1 : Unitization ℂ A) := by
      have h1 := cstar_le_smul_one_of_selfAdjoint ((IsSelfAdjoint.mul_star_self x).inr ℂ)
      rw [Unitization.inr_mul, Unitization.inr_star, CStarRing.norm_self_mul_star, ← sq] at h1
      exact h1
    have hconj_le := cstar_conj_le_add_smul (x := (x : Unitization ℂ A)) hεx_pos.le
      (inr_le_cutDown_add_smul hb hεx_pos.le) hxx_le
      (by rw [hnorm_x, div_mul_cancel₀ ε hx_sq_pos.ne'])
    rw [← Unitization.inr_star, ← Unitization.inr_mul, ← Unitization.inr_mul,
      ← Unitization.inr_mul, ← Unitization.inr_mul] at hconj_le
    have hxbx_nonneg : 0 ≤ x * b * star x := by
      have h1 : x * b * star x = (x * CFC.sqrt b) * star (x * CFC.sqrt b) := by
        rw [star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq]
        calc x * b * star x = x * (CFC.sqrt b * CFC.sqrt b) * star x := by
              rw [CFC.sqrt_mul_sqrt_self b hb]
          _ = (x * CFC.sqrt b) * (CFC.sqrt b * star x) := by simp only [mul_assoc]
      exact h1 ▸ mul_star_self_nonneg _
    exact cutDown_cuntzSubequiv_of_inr_le_add_smul hxbx_nonneg hε.le (by linarith) hconj_le
  · simpa only [star_star] using
      CStarAlgebra.cuntzSubequiv_star_mul_mul (CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b) (star x)

/-- Conjugation cut-down bound for contractions (**Theorem 2.2**, $\|x\| \le 1$):
for $x \ne 0$ with $\|x\| \le 1$, $b \in A_+$, and $\varepsilon > 0$,
$(x b x^* - \varepsilon)_+ \precsim x (b - \varepsilon)_+ x^* \precsim (b - \varepsilon)_+$. -/
theorem cutDown_conj_cuntzSubequiv_of_norm_le_one {x b : A} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1)
    (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (x * b * star x))
        (x * CStarAlgebra.cutDown ε b * star x) ∧
      CStarAlgebra.CuntzSubequiv (x * CStarAlgebra.cutDown ε b * star x)
        (CStarAlgebra.cutDown ε b) := by
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_sq_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  have hε_le : ε ≤ ε / ‖x‖ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hx_norm_pos)).mpr (by nlinarith)
  have hcut_le : CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b ≤ CStarAlgebra.cutDown ε b := by
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    refine cfcₙ_mono (fun t _ ↦ ?_)
      (CStarAlgebra.continuous_cutFun (ε / ‖x‖ ^ 2)).continuousOn
      (CStarAlgebra.continuous_cutFun ε).continuousOn
      (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
      (CStarAlgebra.cutFun_zero_of_nonneg hε.le)
    rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
    exact max_le_max_right 0 (by linarith)
  have hconj_le : x * CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b * star x ≤
      x * CStarAlgebra.cutDown ε b * star x := by
    set d := CStarAlgebra.cutDown ε b - CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b
    have hd : 0 ≤ d := sub_nonneg.mpr hcut_le
    have h1 : 0 ≤ x * d * star x := by
      have h2 : x * d * star x = (x * CFC.sqrt d) * star (x * CFC.sqrt d) := by
        rw [star_mul, (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq]
        calc x * d * star x = x * (CFC.sqrt d * CFC.sqrt d) * star x := by
              rw [CFC.sqrt_mul_sqrt_self d hd]
          _ = (x * CFC.sqrt d) * (CFC.sqrt d * star x) := by simp only [mul_assoc]
      exact h2 ▸ mul_star_self_nonneg _
    have hsub : x * CStarAlgebra.cutDown ε b * star x -
        x * CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b * star x = x * d * star x := by
      dsimp [d]; rw [mul_sub, sub_mul]
    exact sub_nonneg.mp (hsub ▸ h1)
  have hnonneg_small : 0 ≤ x * CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b * star x := by
    set c := CStarAlgebra.cutDown (ε / ‖x‖ ^ 2) b
    have h2 : x * c * star x = (x * CFC.sqrt c) * star (x * CFC.sqrt c) := by
      rw [star_mul, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq]
      calc x * c * star x = x * (CFC.sqrt c * CFC.sqrt c) * star x := by
            rw [CFC.sqrt_mul_sqrt_self c (CStarAlgebra.cutDown_nonneg _ b)]
        _ = (x * CFC.sqrt c) * (CFC.sqrt c * star x) := by simp only [mul_assoc]
    exact h2 ▸ mul_star_self_nonneg _
  obtain ⟨h1, _⟩ := cutDown_conj_cuntzSubequiv hx hb hε
  refine ⟨h1.trans (CStarAlgebra.CuntzSubequiv.of_le hnonneg_small hconj_le), ?_⟩
  simpa only [star_star] using
    CStarAlgebra.cuntzSubequiv_star_mul_mul (CStarAlgebra.cutDown ε b) (star x)

end CoreCutDown

/-! ### Uniform Approximate Functional-Calculus Commutation (Lin Lemma 2.5.11(1)) -/

section FunctionalCommutation

private lemma norm_pow_comm_le {A : Type*} [CStarAlgebra A] [Nontrivial A] {g x : A} {M : ℝ}
    (hM : 0 ≤ M) (hg : ‖g‖ ≤ M) (k : ℕ) :
    ‖g ^ k * x - x * g ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖g * x - x * g‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hdecomp : g ^ (k + 2) * x - x * g ^ (k + 2) =
          g ^ (k + 1) * (g * x - x * g) + (g ^ (k + 1) * x - x * g ^ (k + 1)) * g := by
        rw [pow_succ, pow_succ']; simp only [mul_sub, sub_mul, mul_assoc]; abel
      have hg_pow : ‖g ^ (k + 1)‖ ≤ M ^ (k + 1) :=
        (norm_pow_le g (k + 1)).trans (pow_le_pow_left₀ (norm_nonneg g) hg (k + 1))
      have hstep : ‖g ^ (k + 1) * x - x * g ^ (k + 1)‖ * ‖g‖ ≤
          ((k + 1 : ℕ) : ℝ) * M ^ k * ‖g * x - x * g‖ * M := by
        simpa [Nat.add_sub_cancel] using mul_le_mul ih hg (norm_nonneg g) (by positivity)
      rw [hdecomp]
      calc ‖g ^ (k + 1) * (g * x - x * g) + (g ^ (k + 1) * x - x * g ^ (k + 1)) * g‖
          ≤ ‖g ^ (k + 1)‖ * ‖g * x - x * g‖ + ‖g ^ (k + 1) * x - x * g ^ (k + 1)‖ * ‖g‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ M ^ (k + 1) * ‖g * x - x * g‖ +
              (((k + 1 : ℕ) : ℝ) * M ^ k * ‖g * x - x * g‖) * M :=
            add_le_add (mul_le_mul_of_nonneg_right hg_pow (norm_nonneg _)) hstep
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖g * x - x * g‖ := by
            push_cast; rw [pow_succ]; ring

private lemma poly_comm_bound {M : ℝ} (hM : 0 ≤ M) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type*} [CStarAlgebra A] [Nontrivial A]
      {g x : A}, IsSelfAdjoint g → ‖g‖ ≤ M →
      ‖cfc (fun t : ℝ ↦ p.eval t) g * x - x * cfc (fun t : ℝ ↦ p.eval t) g‖ ≤
        C * ‖g * x - x * g‖ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, h1⟩ := ih₁
    obtain ⟨C₂, hC₂, h2⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {A} _ _ {g x} hg_sa hgM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t) =
        fun t : ℝ ↦ p₁.eval t + p₂.eval t := by
      ext t; exact Polynomial.eval_add
    rw [hfun,
      cfc_add (f := fun t : ℝ ↦ p₁.eval t) (g := fun t : ℝ ↦ p₂.eval t) g
        p₁.continuous.continuousOn p₂.continuous.continuousOn,
      add_mul, mul_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 hg_sa hgM) (h2 hg_sa hgM))
  | monomial k a =>
    refine ⟨|a| * (k : ℝ) * M ^ (k - 1), by positivity, fun {A} _ _ {g x} hg_sa hgM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (Polynomial.monomial k a).eval t) = fun t : ℝ ↦ a * t ^ k := by
      ext t; simp
    rw [hfun,
      cfc_const_mul a (fun t : ℝ ↦ t ^ k) g (continuous_pow k).continuousOn,
      cfc_pow (fun t : ℝ ↦ t) k g continuousOn_id,
      cfc_id' ℝ g hg_sa, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      norm_smul, Real.norm_eq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_pow_comm_le (g := g) (x := x) hM hgM k) (abs_nonneg a)

/-- **Lin `[L2]` Lemma 2.5.11 (1)** (unital form): for any $M > 0$, any continuous function
$f : \mathbb{R} \to \mathbb{R}$ on $[-M, M]$, and any $\varepsilon > 0$, there exists $\delta > 0$
uniformly across all unital $C^*$-algebras $A$ such that $\|g\| \le M$, $\|x\| \le M$, and
$\|g x - x g\| < \delta$ imply $\|f(g) x - x f(g)\| < \varepsilon$. -/
theorem exists_delta_norm_cfc_comm_lt {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      {g x : A}, IsSelfAdjoint g → ‖g‖ ≤ M → ‖x‖ ≤ M → ‖g * x - x * g‖ < δ →
      ‖cfc f g * x - x * cfc f g‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf
    (ε / (4 * M)) (div_pos hε (by positivity))
  obtain ⟨C₀, hC₀, hp_bound⟩ := poly_comm_bound hM.le p
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / (2 * C)), by positivity, ?_⟩
  intro A' _ _ _ g x hg_sa hgM hxM hcomm
  rcases subsingleton_or_nontrivial A' with hsub | hnontriv
  · rw [Subsingleton.elim (cfc f g * x - x * cfc f g) 0, norm_zero]
    exact hε
  have : Nontrivial A' := hnontriv
  have hf_cont : ContinuousOn f (spectrum ℝ g) := hf.mono fun t ht ↦ by
    have ht_norm := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    exact ⟨by linarith, by linarith⟩
  have happrox : ‖cfc f g - cfc (fun t : ℝ ↦ p.eval t) g‖ ≤ ε / (4 * M) := by
    rw [← cfc_sub f (fun t : ℝ ↦ p.eval t) g hf_cont p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_norm := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have hpt := hp t ⟨by linarith, by linarith⟩
    rw [abs_sub_comm] at hpt
    exact hpt.le
  have happrox' : ‖cfc (fun t : ℝ ↦ p.eval t) g - cfc f g‖ ≤ ε / (4 * M) := by
    rwa [norm_sub_rev]
  have hsplit : cfc f g * x - x * cfc f g =
      (cfc f g - cfc (fun t : ℝ ↦ p.eval t) g) * x +
      (cfc (fun t : ℝ ↦ p.eval t) g * x - x * cfc (fun t : ℝ ↦ p.eval t) g) +
      x * (cfc (fun t : ℝ ↦ p.eval t) g - cfc f g) := by
    simp only [sub_mul, mul_sub]; abel
  rw [hsplit]
  have hp_comm : ‖cfc (fun t : ℝ ↦ p.eval t) g * x - x * cfc (fun t : ℝ ↦ p.eval t) g‖ ≤
      C * ‖g * x - x * g‖ :=
    (hp_bound hg_sa hgM).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  calc ‖(cfc f g - cfc (fun t : ℝ ↦ p.eval t) g) * x +
          (cfc (fun t : ℝ ↦ p.eval t) g * x - x * cfc (fun t : ℝ ↦ p.eval t) g) +
          x * (cfc (fun t : ℝ ↦ p.eval t) g - cfc f g)‖
      ≤ ‖cfc f g - cfc (fun t : ℝ ↦ p.eval t) g‖ * ‖x‖ +
          ‖cfc (fun t : ℝ ↦ p.eval t) g * x - x * cfc (fun t : ℝ ↦ p.eval t) g‖ +
          ‖x‖ * ‖cfc (fun t : ℝ ↦ p.eval t) g - cfc f g‖ :=
        (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl))
            (norm_mul_le _ _))
    _ ≤ (ε / (4 * M)) * M + C * ‖g * x - x * g‖ + M * (ε / (4 * M)) :=
        add_le_add (add_le_add (mul_le_mul happrox hxM (norm_nonneg x) (by positivity)) hp_comm)
          (mul_le_mul hxM happrox' (norm_nonneg _) hM.le)
    _ < (ε / (4 * M)) * M + C * (ε / (2 * C)) + M * (ε / (4 * M)) := by
        have hlt : ‖g * x - x * g‖ < ε / (2 * C) := lt_of_lt_of_le hcomm (min_le_right _ _)
        gcongr
    _ = ε := by field_simp; ring

/-- **Lin `[L2]` Lemma 2.5.11 (1)** (non-unital `cfcₙ` form): deduced directly by passing to the
unitization $A^{+1}$. -/
theorem exists_delta_norm_cfcₙ_comm_lt {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) (hf0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      {g x : A}, IsSelfAdjoint g → ‖g‖ ≤ M → ‖x‖ ≤ M → ‖g * x - x * g‖ < δ →
      ‖cfcₙ f g * x - x * cfcₙ f g‖ < ε := by
  obtain ⟨δ, hδ, hmain⟩ := exists_delta_norm_cfc_comm_lt hM hf hε
  refine ⟨δ, hδ, fun {A'} _ _ _ {g x} hg_sa hgM hxM hcomm ↦ ?_⟩
  rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_mul,
    Unitization.inr_mul, Unitization.real_cfcₙ_eq_cfc_inr g f hf0]
  have hg_inr : ‖(g : Unitization ℂ A')‖ ≤ M := by rwa [Unitization.norm_inr]
  have hx_inr : ‖(x : Unitization ℂ A')‖ ≤ M := by rwa [Unitization.norm_inr]
  refine hmain (hg_sa.inr ℂ) hg_inr hx_inr ?_
  rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
  exact hcomm

end FunctionalCommutation

end Papers.arxiv_2310_12548
