module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.RangeInvariance

import Mathlib.Analysis.PSeries

/-!
# Weighted Harmonic Space `ℓ²_w`, Closeness-to-Identity, and Penalty Projection

Formalization of Section 3, Part 1 (Eqns. (18)–(19), lines 380–414 of
`BB16.tex`) of Kaltenbacher & Rundell (`arXiv:2303.09796`):

- **Quadratic remainder & closeness-to-identity (Eq. (18))**: `rangeInvarianceMap_fst_sub`,
  `WeightedHarmonicTerm`, `WeightedHarmonicSeq`, `norm_rangeInvarianceSeq_fst_sub_le`, and
  `rangeInvarianceSeq_close_to_id`.
- **Weighted penalty projection `P` & coupled system (Eq. (19))**: `summable_harmonicWeight`,
  `tsum_harmonicWeight_pos`, `WeightedHarmonicSeq.const`, `finiteHarmonicPenalty_idem`,
  `finiteHarmonicPenalty_eq_zero_iff`, `infHarmonicPenalty_idem`, `infHarmonicPenalty_eq_zero_iff`,
  and `allAtOnceForward_eq_iff_rangeInvarianceSystem`.

## Source correspondence

- `BB16.tex`, lines 380–414 (`rid`, `FP`).
-/

open scoped ENNReal

namespace Papers.arxiv_2303_09796

public section

private lemma add_sq_le_two_mul (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma lp_summable_norm_sq {V : Type*} [NormedAddCommGroup V] (p : lp (fun _ : ℕ ↦ V) 2) :
    Summable (fun r : ℕ ↦ ‖p r‖ ^ 2) := by
  have h := (lp.memℓp p).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

private lemma lp_tsum_norm_sq_eq {V : Type*} [NormedAddCommGroup V] (p : lp (fun _ : ℕ ↦ V) 2) :
    ∑' r : ℕ, ‖p r‖ ^ 2 = ‖p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) p
  simpa using h.symm

private lemma lp_sqrt_tsum_norm_sq_eq {V : Type*} [NormedAddCommGroup V]
    (p : lp (fun _ : ℕ ↦ V) 2) :
    Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) = ‖p‖ := by
  rw [lp_tsum_norm_sq_eq, Real.sqrt_sq (norm_nonneg p)]

/-! ### 1. Weighted Space `ℓ²_w(ℕ; Q)` and Quadratic Remainder Estimate (Eq. (18)) -/

/-- `m`-th harmonic component of `Q` weighted by `(m + 1)⁻¹` so
`‖x‖² = harmonicWeight m * ‖x.val‖²`. -/
@[ext]
structure WeightedHarmonicTerm (Q : Type*) (m : ℕ) where
  /-- Underlying parameter value in `Q`. -/
  val : Q

section WeightedHarmonicSpace

variable {Q : Type*} [NormedAddCommGroup Q]

noncomputable instance (m : ℕ) : AddCommGroup (WeightedHarmonicTerm Q m) :=
  Equiv.addCommGroup
    { toFun := WeightedHarmonicTerm.val
      invFun := WeightedHarmonicTerm.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
private lemma WeightedHarmonicTerm.sub_val (m : ℕ) (x y : WeightedHarmonicTerm Q m) :
    (x - y).val = x.val - y.val := rfl

noncomputable instance (m : ℕ) : NormedAddCommGroup (WeightedHarmonicTerm Q m) where
  norm x := (m + 1 : ℝ)⁻¹ * ‖x.val‖
  dist x y := (m + 1 : ℝ)⁻¹ * ‖x.val - y.val‖
  dist_self x := by simp
  dist_comm x y := by rw [norm_sub_rev]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)
  edist_dist x y := by
    have hnn : 0 ≤ (m + 1 : ℝ)⁻¹ * ‖x.val - y.val‖ := by positivity
    exact (ENNReal.ofReal_eq_coe_nnreal hnn).symm
  eq_of_dist_eq_zero {x y} h := by
    change (m + 1 : ℝ)⁻¹ * ‖x.val - y.val‖ = 0 at h
    have hm : ((m + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    rw [mul_eq_zero, or_iff_right hm, norm_eq_zero, sub_eq_zero] at h
    exact WeightedHarmonicTerm.ext h
  dist_eq x y := by
    change (m + 1 : ℝ)⁻¹ * ‖x.val - y.val‖ = (m + 1 : ℝ)⁻¹ * ‖-x.val + y.val‖
    rw [← sub_eq_neg_add, norm_sub_rev]

instance (m : ℕ) [NormedSpace ℂ Q] : Module ℂ (WeightedHarmonicTerm Q m) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := WeightedHarmonicTerm.ext (one_smul _ _)
  mul_smul _ _ _ := WeightedHarmonicTerm.ext (mul_smul _ _ _)
  smul_zero _ := WeightedHarmonicTerm.ext (smul_zero _)
  smul_add _ _ _ := WeightedHarmonicTerm.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedHarmonicTerm.ext (add_smul _ _ _)
  zero_smul _ := WeightedHarmonicTerm.ext (zero_smul _ _)

instance (m : ℕ) [NormedSpace ℂ Q] : NormedSpace ℂ (WeightedHarmonicTerm Q m) where
  toModule := inferInstance
  norm_smul_le c x := by
    change (m + 1 : ℝ)⁻¹ * ‖c • x.val‖ ≤ ‖c‖ * ((m + 1 : ℝ)⁻¹ * ‖x.val‖)
    rw [norm_smul]; ring_nf; exact le_rfl

instance (m : ℕ) [CompleteSpace Q] : CompleteSpace (WeightedHarmonicTerm Q m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ((m + 1 : ℝ)⁻¹ * ε) (mul_pos (by positivity) hε)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hdist := hN i hi j hj
    change (m + 1 : ℝ)⁻¹ * ‖(u i).val - (u j).val‖ < (m + 1 : ℝ)⁻¹ * ε at hdist
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹)).mp hdist
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨q⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hq ((m + 1 : ℝ) * ε) (mul_pos (by positivity) hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [dist_eq_norm] at hdist
  change (m + 1 : ℝ)⁻¹ * ‖(u n).val - q‖ < ε
  have hm : (0 : ℝ) < m + 1 := by positivity
  calc
    (m + 1 : ℝ)⁻¹ * ‖(u n).val - q‖ < (m + 1 : ℝ)⁻¹ * ((m + 1 : ℝ) * ε) :=
      mul_lt_mul_of_pos_left hdist (inv_pos.mpr hm)
    _ = ε := inv_mul_cancel_left₀ hm.ne' ε

end WeightedHarmonicSpace

/-- Weighted sequence space `ℓ²_w(ℕ; Q)` with weights `w_m = (m + 1)⁻²` (line 400). -/
noncomputable abbrev WeightedHarmonicSeq (Q : Type*) [NormedAddCommGroup Q] :=
  lp (fun m : ℕ ↦ WeightedHarmonicTerm Q m) 2

section WeightedHarmonicSeqProps

variable {Q : Type*} [NormedAddCommGroup Q]

theorem weightedHarmonicTerm_norm_sq (m : ℕ) (x : WeightedHarmonicTerm Q m) :
    ‖x‖ ^ 2 = harmonicWeight m * ‖x.val‖ ^ 2 := by
  change ((m + 1 : ℝ)⁻¹ * ‖x.val‖) ^ 2 = harmonicWeight m * ‖x.val‖ ^ 2
  rw [harmonicWeight_def, mul_pow, inv_pow]

/-- Squared norm identity `‖η‖² = ∑' m, w_m ‖η_m‖²` on `ℓ²_w(ℕ; Q)`. -/
theorem weightedHarmonicSeq_norm_sq (η : WeightedHarmonicSeq Q) :
    ‖η‖ ^ 2 = ∑' m : ℕ, harmonicWeight m * ‖(η m).val‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) η
  have h' : ‖η‖ ^ 2 = ∑' m : ℕ, ‖η m‖ ^ 2 := by simpa using h
  rw [h']
  congr 1; ext m
  exact weightedHarmonicTerm_norm_sq m (η m)

/-- Summability of weighted squared norms for elements of `ℓ²_w(ℕ; Q)`. -/
theorem weightedHarmonicSeq_summable (η : WeightedHarmonicSeq Q) :
    Summable (fun m : ℕ ↦ harmonicWeight m * ‖(η m).val‖ ^ 2) := by
  have h := (lp.memℓp η).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h' : Summable (fun m : ℕ ↦ ‖η m‖ ^ 2) := by simpa using h
  convert h' using 1; ext m
  exact (weightedHarmonicTerm_norm_sq m (η m)).symm

/-- Construct an element of `ℓ²_w(ℕ; Q)` from a sequence `ξ : ℕ → Q` with
`Summable (fun m ↦ w_m ‖ξ_m‖²)`. -/
noncomputable def WeightedHarmonicSeq.ofSeq (ξ : ℕ → Q)
    (hξ : Summable (fun m : ℕ ↦ harmonicWeight m * ‖ξ m‖ ^ 2)) :
    WeightedHarmonicSeq Q :=
  ⟨fun m ↦ ⟨ξ m⟩, by
    change Memℓp (fun m : ℕ ↦ (⟨ξ m⟩ : WeightedHarmonicTerm Q m)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    convert hξ using 1; ext m
    simpa using weightedHarmonicTerm_norm_sq m ⟨ξ m⟩⟩

@[simp]
theorem WeightedHarmonicSeq.ofSeq_apply (ξ : ℕ → Q)
    (hξ : Summable (fun m : ℕ ↦ harmonicWeight m * ‖ξ m‖ ^ 2)) (m : ℕ) :
    (WeightedHarmonicSeq.ofSeq ξ hξ m).val = ξ m := by
  simp [WeightedHarmonicSeq.ofSeq]

end WeightedHarmonicSeqProps

section QuadraticRemainder

variable {Q V W : Type*}
variable [NormedAddCommGroup Q] [NormedSpace ℂ Q]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Exact decomposition of `r^{η⃗}_m(η⃗, p̂) - (η_m - η_{0,m})` (Eq. lines 380–382). -/
theorem rangeInvarianceMap_fst_sub
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p p₀ : ℕ → V}
    (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2))
    (B0Inv : ℕ → (W →L[ℂ] Q)) (η₀ η : ℕ → Q) (m : ℕ) :
    (rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p).1 m - (η m - η₀ m) =
      B0Inv m
        ((helmholtzNonlinearCoupling params setup mode p m -
            helmholtzNonlinearCoupling params setup mode p₀ m) (η m - η₀ m) +
          helmholtzNonlinearCoupling params setup mode (fun k ↦ p k - p₀ k) m (η₀ m)) := by
  rw [rangeInvarianceMap_def]
  simp only [add_sub_cancel_left]
  congr 1
  have hη : η m = (η m - η₀ m) + η₀ m := (sub_add_cancel _ _).symm
  have hBsub := helmholtzNonlinearCoupling_sub params setup mode hp hp₀ m
  calc
    (helmholtzNonlinearCoupling params setup mode p m -
        helmholtzNonlinearCoupling params setup mode p₀ m) (η m) -
      helmholtzNonlinearCouplingDeriv params setup mode p₀ (fun k ↦ p k - p₀ k) m (η₀ m) =
    (helmholtzNonlinearCoupling params setup mode p m -
        helmholtzNonlinearCoupling params setup mode p₀ m) ((η m - η₀ m) + η₀ m) -
      helmholtzNonlinearCouplingDeriv params setup mode p₀ (fun k ↦ p k - p₀ k) m (η₀ m) := by
        nth_rw 1 [hη]
    _ = (helmholtzNonlinearCoupling params setup mode p m -
          helmholtzNonlinearCoupling params setup mode p₀ m) (η m - η₀ m) +
        (helmholtzNonlinearCoupling params setup mode p m -
          helmholtzNonlinearCoupling params setup mode p₀ m -
          helmholtzNonlinearCouplingDeriv params setup mode p₀
            (fun k ↦ p k - p₀ k) m) (η₀ m) := by
        rw [map_add, add_sub_assoc]
        congr 1
    _ = (helmholtzNonlinearCoupling params setup mode p m -
          helmholtzNonlinearCoupling params setup mode p₀ m) (η m - η₀ m) +
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p k - p₀ k) m (η₀ m) := by
        rw [hBsub]

private lemma norm_helmholtzNonlinearCoupling_sub_le
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    ‖helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m -
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m‖ ≤
      (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
        ‖setup.multOp‖ * ‖setup.mulV‖ * ‖p - p₀‖ * (2 * ‖p₀‖ + ‖p - p₀‖) := by
  have hsub := helmholtzNonlinearCoupling_sub params setup mode
    (lp_summable_norm_sq p) (lp_summable_norm_sq p₀) m
  have heq :
      helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m -
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m =
      helmholtzNonlinearCouplingDeriv params setup mode (fun k ↦ p₀ k) (fun k ↦ (p - p₀) k) m +
        helmholtzNonlinearCoupling params setup mode (fun k ↦ (p - p₀) k) m := by
    have h1 := sub_eq_iff_eq_add.mp hsub
    have h2 : (fun k ↦ p k - p₀ k) = fun k ↦ (p - p₀) k := rfl
    rw [h2] at h1
    rw [h1, add_comm]
  rw [heq]
  have hb1 := norm_helmholtzNonlinearCouplingDeriv_le params setup mode
    (lp_summable_norm_sq p₀) (lp_summable_norm_sq (p - p₀)) m
  rw [lp_sqrt_tsum_norm_sq_eq p₀, lp_sqrt_tsum_norm_sq_eq (p - p₀)] at hb1
  have hb2 := norm_helmholtzNonlinearCoupling_le params setup mode
    (lp_summable_norm_sq (p - p₀)) m
  rw [lp_tsum_norm_sq_eq (p - p₀)] at hb2
  exact (norm_add_le _ _).trans (by linarith)

private lemma nonneg_of_inv_bound {B0Inv : ℕ → (W →L[ℂ] Q)} {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv) : 0 ≤ M_inv := by
  have h0 := hB0Inv_bound 0
  norm_num at h0
  exact (norm_nonneg (B0Inv 0)).trans h0

private lemma norm_rangeInvarianceMap_fst_sub_le
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
        (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m -
          ((η m).val - (η₀ m).val)‖ ≤
      ((3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖) * ‖p - p₀‖ *
        ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
          ‖p - p₀‖ * ‖(η₀ m).val‖) := by
  have hpt := rangeInvarianceMap_fst_sub params setup mode
    (lp_summable_norm_sq p) (lp_summable_norm_sq p₀) B0Inv
    (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) m
  have hB1 := norm_helmholtzNonlinearCoupling_sub_le params setup mode p p₀ m
  have hB2 := norm_helmholtzNonlinearCoupling_le params setup mode
    (lp_summable_norm_sq (p - p₀)) m
  rw [lp_tsum_norm_sq_eq (p - p₀)] at hB2
  rw [hpt]
  have ha :
      ‖(helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m -
          helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m)
            ((η m).val - (η₀ m).val)‖ ≤
        (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
          ‖p - p₀‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖) := by
    calc
      _ ≤ ‖helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m -
            helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m‖ *
          ‖(η m).val - (η₀ m).val‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
            ‖p - p₀‖ * (2 * ‖p₀‖ + ‖p - p₀‖)) * ‖(η m).val - (η₀ m).val‖ :=
        mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)
      _ = _ := by ring
  have hb :
      ‖helmholtzNonlinearCoupling params setup mode (fun k ↦ p k - p₀ k) m (η₀ m).val‖ ≤
        (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
          ‖p - p₀‖ * (‖p - p₀‖ * ‖(η₀ m).val‖) := by
    have h2 : (fun k ↦ p k - p₀ k) = fun k ↦ (p - p₀) k := rfl
    rw [h2]
    calc
      _ ≤ ‖helmholtzNonlinearCoupling params setup mode (fun k ↦ (p - p₀) k) m‖ *
            ‖(η₀ m).val‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
            ‖p - p₀‖ ^ 2) * ‖(η₀ m).val‖ := mul_le_mul_of_nonneg_right hB2 (norm_nonneg _)
      _ = _ := by ring
  have h1 :
      ‖(helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m -
          helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m)
            ((η m).val - (η₀ m).val) +
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p k - p₀ k) m (η₀ m).val‖ ≤
        (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
          ‖p - p₀‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
            ‖p - p₀‖ * ‖(η₀ m).val‖) :=
    (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  calc
    ‖B0Inv m _‖ ≤ ‖B0Inv m‖ * _ := (B0Inv m).le_opNorm _
    _ ≤ ‖B0Inv m‖ *
          ((3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
            ‖p - p₀‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
              ‖p - p₀‖ * ‖(η₀ m).val‖)) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ((m + 1 : ℝ) ^ 2 * ‖B0Inv m‖) *
          ((3 / 4 : ℝ) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
            ‖p - p₀‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
              ‖p - p₀‖ * ‖(η₀ m).val‖)) := by ring
    _ ≤ M_inv *
          ((3 / 4 : ℝ) * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ *
            ‖p - p₀‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
              ‖p - p₀‖ * ‖(η₀ m).val‖)) :=
      mul_le_mul_of_nonneg_right (hB0Inv_bound m) (by positivity)
    _ = ((3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖) * ‖p - p₀‖ *
          ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖(η m).val - (η₀ m).val‖ +
            ‖p - p₀‖ * ‖(η₀ m).val‖) := by ring

private lemma weighted_sq_rem_le
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    harmonicWeight m *
        ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
          (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m -
            ((η m).val - (η₀ m).val)‖ ^ 2 ≤
      2 * ((3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖ * ‖p - p₀‖) ^ 2 *
        ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
          ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2)) := by
  have hM_nn := nonneg_of_inv_bound hB0Inv_bound
  have hrem := norm_rangeInvarianceMap_fst_sub_le params setup mode p₀ B0Inv hB0Inv_bound η₀ η p m
  set K₀ : ℝ := (3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖
  have hK₀ : 0 ≤ K₀ := by positivity
  set a : ℝ := ‖(η m).val - (η₀ m).val‖
  set b : ℝ := ‖(η₀ m).val‖
  set u : ℝ := 2 * ‖p₀‖ + ‖p - p₀‖
  set v : ℝ := ‖p - p₀‖
  set w : ℝ := harmonicWeight m
  have hw : 0 ≤ w := (harmonicWeight_pos m).le
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hrem 2
  have hsq2 := add_sq_le_two_mul (u * a) (v * b)
  calc
    w * ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
        (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m -
          ((η m).val - (η₀ m).val)‖ ^ 2 ≤
        w * (K₀ * v * (u * a + v * b)) ^ 2 := mul_le_mul_of_nonneg_left hsq1 hw
    _ = (w * (K₀ * v) ^ 2) * (u * a + v * b) ^ 2 := by ring
    _ ≤ (w * (K₀ * v) ^ 2) * (2 * (u * a) ^ 2 + 2 * (v * b) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = 2 * (K₀ * v) ^ 2 * (u ^ 2 * (w * a ^ 2) + v ^ 2 * (w * b ^ 2)) := by ring

private lemma summable_weighted_rangeInvarianceMap_fst
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) :
    Summable (fun m : ℕ ↦
      harmonicWeight m *
        ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
          (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m‖ ^ 2) := by
  have ha : Summable (fun m : ℕ ↦ harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) := by
    simpa [lp.coeFn_sub, WeightedHarmonicTerm.sub_val] using weightedHarmonicSeq_summable (η - η₀)
  have hb : Summable (fun m : ℕ ↦ harmonicWeight m * ‖(η₀ m).val‖ ^ 2) :=
    weightedHarmonicSeq_summable η₀
  set K₀ : ℝ := (3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖
  have hdom : Summable (fun m : ℕ ↦
      2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
        4 * (K₀ * ‖p - p₀‖) ^ 2 *
          ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
            ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2))) :=
    (ha.mul_left 2).add
      (((ha.mul_left ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2)).add
        (hb.mul_left (‖p - p₀‖ ^ 2))).mul_left (4 * (K₀ * ‖p - p₀‖) ^ 2))
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (harmonicWeight_pos m).le (sq_nonneg _)) (fun m ↦ ?_) hdom
  have hrem := weighted_sq_rem_le params setup mode p₀ B0Inv hB0Inv_bound η₀ η p m
  have hw : 0 ≤ harmonicWeight m := (harmonicWeight_pos m).le
  set diff := (rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
    (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m - ((η m).val - (η₀ m).val)
  have htri :
      ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
          (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m‖ ≤
        ‖(η m).val - (η₀ m).val‖ + ‖diff‖ := by
    have hsplit : (rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
        (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m =
        ((η m).val - (η₀ m).val) + diff := by dsimp [diff]; abel
    rw [hsplit]; exact norm_add_le _ _
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 := add_sq_le_two_mul ‖(η m).val - (η₀ m).val‖ ‖diff‖
  calc
    harmonicWeight m *
        ‖(rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
          (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m‖ ^ 2 ≤
      harmonicWeight m * (2 * ‖(η m).val - (η₀ m).val‖ ^ 2 + 2 * ‖diff‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hw
    _ = 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
          2 * (harmonicWeight m * ‖diff‖ ^ 2) := by ring
    _ ≤ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
          2 * (2 * (K₀ * ‖p - p₀‖) ^ 2 *
            ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
              ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem (by norm_num))
    _ = 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
          4 * (K₀ * ‖p - p₀‖) ^ 2 *
            ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
              ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2)) := by ring

/-- Bundled range invariance map on `ℓ²_w(ℕ; Q) × ℓ²(ℕ; V)` under uniform growth bounds
`(m + 1)² ‖B0Inv m‖ ≤ M_inv`. -/
noncomputable def rangeInvarianceSeq
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) :
    WeightedHarmonicSeq Q × lp (fun _ : ℕ ↦ V) 2 :=
  (WeightedHarmonicSeq.ofSeq
      (fun m ↦ (rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
        (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m)
      (summable_weighted_rangeInvarianceMap_fst params setup mode p₀ B0Inv hB0Inv_bound η₀ η p),
    p - p₀)

@[simp]
theorem rangeInvarianceSeq_fst_apply
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    ((rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).1 m).val =
      (rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
        (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m := by
  simp only [rangeInvarianceSeq, WeightedHarmonicSeq.ofSeq_apply]

/-- Quadratic remainder bound (Eq. line 383):
`‖r^{η⃗}(η⃗, p̂) - (η⃗ - η⃗₀)‖_{ℓ²_w} ≤ C ‖p̂ - p̂₀‖ (‖η⃗ - η⃗₀‖_{ℓ²_w} + ‖p̂ - p̂₀‖)`. -/
theorem norm_rangeInvarianceSeq_fst_sub_le
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv R : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2) (hpR : ‖p - p₀‖ ≤ R) :
    ‖(rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).1 - (η - η₀)‖ ≤
      (Real.sqrt 2 * ((3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖) *
        max (2 * ‖p₀‖ + R) ‖η₀‖) *
        ‖p - p₀‖ * (‖η - η₀‖ + ‖p - p₀‖) := by
  have ha : Summable (fun m : ℕ ↦ harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) := by
    simpa [lp.coeFn_sub, WeightedHarmonicTerm.sub_val] using weightedHarmonicSeq_summable (η - η₀)
  have hb : Summable (fun m : ℕ ↦ harmonicWeight m * ‖(η₀ m).val‖ ^ 2) :=
    weightedHarmonicSeq_summable η₀
  set K₀ : ℝ := (3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖
  have hM_nn := nonneg_of_inv_bound hB0Inv_bound
  have hK₀ : 0 ≤ K₀ := by positivity
  set r₁ := (rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).1 - (η - η₀)
  have hdom : Summable (fun m : ℕ ↦
      2 * (K₀ * ‖p - p₀‖) ^ 2 *
        ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
          ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2))) :=
    (((ha.mul_left ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2)).add
      (hb.mul_left (‖p - p₀‖ ^ 2))).mul_left (2 * (K₀ * ‖p - p₀‖) ^ 2))
  have hsum_bound :
      ‖r₁‖ ^ 2 ≤
        2 * (K₀ * ‖p - p₀‖) ^ 2 *
          ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * ‖η - η₀‖ ^ 2 + ‖p - p₀‖ ^ 2 * ‖η₀‖ ^ 2) := by
    rw [weightedHarmonicSeq_norm_sq r₁]
    have hpt : ∀ m : ℕ, harmonicWeight m * ‖(r₁ m).val‖ ^ 2 ≤
        2 * (K₀ * ‖p - p₀‖) ^ 2 *
          ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * (harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2) +
            ‖p - p₀‖ ^ 2 * (harmonicWeight m * ‖(η₀ m).val‖ ^ 2)) := fun m ↦ by
      have h := weighted_sq_rem_le params setup mode p₀ B0Inv hB0Inv_bound η₀ η p m
      have hr₁m : (r₁ m).val =
          (rangeInvarianceMap params setup mode (fun k ↦ p₀ k) B0Inv
            (fun k ↦ (η₀ k).val) (fun k ↦ (η k).val) (fun k ↦ p k)).1 m -
              ((η m).val - (η₀ m).val) := by
        simp only [r₁, lp.coeFn_sub, Pi.sub_apply, WeightedHarmonicTerm.sub_val,
          rangeInvarianceSeq_fst_apply]
      rw [hr₁m]; exact h
    have hts := (weightedHarmonicSeq_summable r₁).tsum_le_tsum hpt hdom
    have htsum_a : ∑' m : ℕ, harmonicWeight m * ‖(η m).val - (η₀ m).val‖ ^ 2 = ‖η - η₀‖ ^ 2 := by
      simpa [lp.coeFn_sub, WeightedHarmonicTerm.sub_val] using
        (weightedHarmonicSeq_norm_sq (η - η₀)).symm
    rw [tsum_mul_left,
      (((ha.mul_left ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2)).tsum_add (hb.mul_left (‖p - p₀‖ ^ 2)))),
      tsum_mul_left, tsum_mul_left, htsum_a, ← weightedHarmonicSeq_norm_sq η₀] at hts
    exact hts
  have hlin :
      ‖r₁‖ ≤
        Real.sqrt 2 * K₀ * ‖p - p₀‖ *
          ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖ + ‖η₀‖ * ‖p - p₀‖) := by
    have hrhs_nn : 0 ≤ Real.sqrt 2 * K₀ * ‖p - p₀‖ *
        ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖ + ‖η₀‖ * ‖p - p₀‖) := by positivity
    have hsq_rhs :
        2 * (K₀ * ‖p - p₀‖) ^ 2 *
          ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * ‖η - η₀‖ ^ 2 + ‖p - p₀‖ ^ 2 * ‖η₀‖ ^ 2) ≤
        (Real.sqrt 2 * K₀ * ‖p - p₀‖ *
          ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖ + ‖η₀‖ * ‖p - p₀‖)) ^ 2 := by
      set s : ℝ := K₀ * ‖p - p₀‖
      set x : ℝ := (2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖
      set y : ℝ := ‖η₀‖ * ‖p - p₀‖
      have hx2 : ((2 * ‖p₀‖ + ‖p - p₀‖) ^ 2 * ‖η - η₀‖ ^ 2) = x ^ 2 := (mul_pow _ _ 2).symm
      have hy2 : (‖p - p₀‖ ^ 2 * ‖η₀‖ ^ 2) = y ^ 2 := by dsimp [y]; ring
      rw [hx2, hy2]
      have hxy : 0 ≤ x * y := by positivity
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        2 * s ^ 2 * (x ^ 2 + y ^ 2) ≤ 2 * s ^ 2 * (x + y) ^ 2 := by gcongr; nlinarith [hxy]
        _ = Real.sqrt 2 ^ 2 * (s * (x + y)) ^ 2 := by rw [h2]; ring
        _ = (Real.sqrt 2 * K₀ * ‖p - p₀‖ * (x + y)) ^ 2 := by dsimp [s]; ring
    calc
      ‖r₁‖ = Real.sqrt (‖r₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg r₁)).symm
      _ ≤ Real.sqrt ((Real.sqrt 2 * K₀ * ‖p - p₀‖ *
            ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖ + ‖η₀‖ * ‖p - p₀‖)) ^ 2) :=
        Real.sqrt_le_sqrt (hsum_bound.trans hsq_rhs)
      _ = Real.sqrt 2 * K₀ * ‖p - p₀‖ *
            ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖η - η₀‖ + ‖η₀‖ * ‖p - p₀‖) :=
        Real.sqrt_sq hrhs_nn
  set M := max (2 * ‖p₀‖ + R) ‖η₀‖
  have hM1 : 2 * ‖p₀‖ + ‖p - p₀‖ ≤ M := (by linarith : 2 * ‖p₀‖ + ‖p - p₀‖ ≤ 2 * ‖p₀‖ + R).trans
    (le_max_left _ _)
  have hM2 : ‖η₀‖ ≤ M := le_max_right _ _
  calc
    ‖r₁‖ ≤ Real.sqrt 2 * K₀ * ‖p - p₀‖ * (M * ‖η - η₀‖ + M * ‖p - p₀‖) := by
      refine hlin.trans ?_; gcongr
    _ = (Real.sqrt 2 * K₀ * M) * ‖p - p₀‖ * (‖η - η₀‖ + ‖p - p₀‖) := by ring

/-- Closeness-to-identity condition (Eq. (18) `rid`): for every `c ∈ (0, 1)`, there exists
`ρ > 0` such that `‖r(η⃗, p̂) - ((η⃗, p̂) - (η⃗₀, p̂₀))‖ ≤ c ‖(η⃗, p̂) - (η⃗₀, p̂₀)‖` whenever
`‖(η⃗, p̂) - (η⃗₀, p̂₀)‖ < ρ`. -/
theorem rangeInvarianceSeq_close_to_id
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (B0Inv : ℕ → (W →L[ℂ] Q)) {M_inv : ℝ}
    (hB0Inv_bound : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 * ‖B0Inv m‖ ≤ M_inv)
    (η₀ : WeightedHarmonicSeq Q) {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1) :
    ∃ ρ > 0, ∀ (η : WeightedHarmonicSeq Q) (p : lp (fun _ : ℕ ↦ V) 2),
      ‖(η, p) - (η₀, p₀)‖ < ρ →
        ‖rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p -
            ((η, p) - (η₀, p₀))‖ ≤
          c * ‖(η, p) - (η₀, p₀)‖ := by
  set C : ℝ :=
    Real.sqrt 2 * ((3 / 4 : ℝ) * M_inv * params.ω ^ 2 * ‖setup.multOp‖ * ‖setup.mulV‖) *
      max (2 * ‖p₀‖ + 1) ‖η₀‖
  have hM_nn := nonneg_of_inv_bound hB0Inv_bound
  have hC : 0 ≤ C := by positivity
  refine ⟨min 1 (c / (2 * C + 1)), lt_min one_pos (div_pos hc0 (by positivity)), fun η p hρ ↦ ?_⟩
  have hp_le : ‖p - p₀‖ ≤ ‖(η, p) - (η₀, p₀)‖ := le_max_right _ _
  have hη_le : ‖η - η₀‖ ≤ ‖(η, p) - (η₀, p₀)‖ := le_max_left _ _
  have hρ1 : ‖(η, p) - (η₀, p₀)‖ < 1 := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ2 : ‖(η, p) - (η₀, p₀)‖ < c / (2 * C + 1) := lt_of_lt_of_le hρ (min_le_right _ _)
  have hb := norm_rangeInvarianceSeq_fst_sub_le params setup mode p₀ B0Inv hB0Inv_bound
    η₀ η p (hp_le.trans hρ1.le)
  have h1 :
      ‖(rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).1 - (η - η₀)‖ ≤
        c * ‖(η, p) - (η₀, p₀)‖ := by
    calc
      ‖(rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).1 - (η - η₀)‖ ≤
          C * ‖p - p₀‖ * (‖η - η₀‖ + ‖p - p₀‖) := hb
      _ ≤ C * ‖(η, p) - (η₀, p₀)‖ * (‖(η, p) - (η₀, p₀)‖ + ‖(η, p) - (η₀, p₀)‖) := by gcongr
      _ = (2 * C * ‖(η, p) - (η₀, p₀)‖) * ‖(η, p) - (η₀, p₀)‖ := by ring
      _ ≤ (2 * C * (c / (2 * C + 1))) * ‖(η, p) - (η₀, p₀)‖ := by gcongr
      _ = ((2 * C * c) / (2 * C + 1)) * ‖(η, p) - (η₀, p₀)‖ := by ring
      _ ≤ c * ‖(η, p) - (η₀, p₀)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  have h2 :
      ‖(rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).2 - (p - p₀)‖ ≤
        c * ‖(η, p) - (η₀, p₀)‖ := by
    have hzero :
        (rangeInvarianceSeq params setup mode p₀ B0Inv hB0Inv_bound η₀ η p).2 - (p - p₀) = 0 := by
      simp only [rangeInvarianceSeq, sub_self]
    rw [hzero, norm_zero]
    exact mul_nonneg hc0.le (norm_nonneg _)
  exact max_le h1 h2

end QuadraticRemainder

/-! ### 2. Weighted Penalty Projection `P` and Equivalence with System (19) -/

/-- Summability of the harmonic weights `w_n = (n + 1)⁻²` (line 400). -/
theorem summable_harmonicWeight : Summable harmonicWeight := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr hp
  convert hs using 1; ext n
  rw [harmonicWeight_def]; norm_cast

/-- Strict positivity of the total weight `∑' n, w_n > 0`. -/
theorem tsum_harmonicWeight_pos : 0 < ∑' n : ℕ, harmonicWeight n :=
  summable_harmonicWeight.tsum_pos (fun n ↦ (harmonicWeight_pos n).le) 0 (harmonicWeight_pos 0)

/-- Constant sequence `(q, q, …)` as an element of `ℓ²_w(ℕ; Q)` (line 400). -/
noncomputable def WeightedHarmonicSeq.const {Q : Type*} [NormedAddCommGroup Q] (q : Q) :
    WeightedHarmonicSeq Q :=
  WeightedHarmonicSeq.ofSeq (fun _ ↦ q) (summable_harmonicWeight.mul_right (‖q‖ ^ 2))

@[simp]
theorem WeightedHarmonicSeq.const_apply {Q : Type*} [NormedAddCommGroup Q] (q : Q) (m : ℕ) :
    (WeightedHarmonicSeq.const q m).val = q := by
  simp [WeightedHarmonicSeq.const]

section PenaltyAndSystem

variable {Q V W Y : Type*}
variable [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma finite_weight_sum_pos {M : ℕ} (hM : 1 ≤ M) :
    0 < ∑ n ∈ Finset.range M, harmonicWeight n :=
  Finset.sum_pos' (fun n _ ↦ (harmonicWeight_pos n).le)
    ⟨0, Finset.mem_range.mpr hM, harmonicWeight_pos 0⟩

/-- Idempotence `P (P η⃗) = P η⃗` of the finite-horizon penalty operator for `1 ≤ M`. -/
theorem finiteHarmonicPenalty_idem {M : ℕ} (hM : 1 ≤ M) (η : ℕ → Q) :
    finiteHarmonicPenalty M (finiteHarmonicPenalty M η) = finiteHarmonicPenalty M η := by
  have hW : (∑ n ∈ Finset.range M, harmonicWeight n) ≠ 0 := (finite_weight_sum_pos hM).ne'
  set q : Q := ((∑ n ∈ Finset.range M, harmonicWeight n)⁻¹) •
    ∑ n ∈ Finset.range M, harmonicWeight n • η n
  have hq_sum : (∑ n ∈ Finset.range M, harmonicWeight n • (η n - q)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hcancel : (∑ n ∈ Finset.range M, harmonicWeight n) • q =
        ∑ n ∈ Finset.range M, harmonicWeight n • η n := by
      dsimp [q]; rw [← mul_smul, mul_inv_cancel₀ hW, one_smul]
    rw [hcancel, sub_self]
  ext m; rw [finiteHarmonicPenalty_def]
  have hinner : (fun n ↦ harmonicWeight n • finiteHarmonicPenalty M η n) =
      fun n ↦ harmonicWeight n • (η n - q) := by ext n; rw [finiteHarmonicPenalty_def]
  rw [hinner, hq_sum, smul_zero, sub_zero, finiteHarmonicPenalty_def]

/-- Kernel characterization `P η⃗ = 0 ↔ ∃ q : Q, ∀ m, η_m = q` for finite-horizon `P` (`1 ≤ M`). -/
theorem finiteHarmonicPenalty_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) (η : ℕ → Q) :
    finiteHarmonicPenalty M η = 0 ↔ ∃ q : Q, ∀ m : ℕ, η m = q := by
  have hW : (∑ n ∈ Finset.range M, harmonicWeight n) ≠ 0 := (finite_weight_sum_pos hM).ne'
  constructor
  · intro hP
    refine ⟨((∑ n ∈ Finset.range M, harmonicWeight n)⁻¹) •
      ∑ n ∈ Finset.range M, harmonicWeight n • η n, fun m ↦ ?_⟩
    have hm := congr_fun hP m
    rwa [finiteHarmonicPenalty_def, Pi.zero_apply, sub_eq_zero] at hm
  · rintro ⟨q, hq⟩; ext m; rw [finiteHarmonicPenalty_def, Pi.zero_apply]
    have hsum : (∑ n ∈ Finset.range M, harmonicWeight n • η n) =
        (∑ n ∈ Finset.range M, harmonicWeight n) • q := by simp only [hq, ← Finset.sum_smul]
    rw [hsum, ← mul_smul, inv_mul_cancel₀ hW, one_smul, hq m, sub_self]

/-- Summability of `n ↦ w_n • η_n` in a complete space `Q` when `∑' n, w_n ‖η_n‖²` converges. -/
theorem summable_harmonicWeight_smul [CompleteSpace Q] {η : ℕ → Q}
    (hη : Summable (fun n : ℕ ↦ harmonicWeight n * ‖η n‖ ^ 2)) :
    Summable (fun n : ℕ ↦ harmonicWeight n • η n) := by
  refine Summable.of_norm_bounded ((summable_harmonicWeight.add hη).mul_left (1 / 2 : ℝ)) fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (harmonicWeight_pos n).le]
  have hw : harmonicWeight n = ((n + 1 : ℝ)⁻¹) ^ 2 := by rw [harmonicWeight_def, inv_pow]
  have h1 : ((n + 1 : ℝ)⁻¹) * (((n + 1 : ℝ)⁻¹) * ‖η n‖) ≤
      (((n + 1 : ℝ)⁻¹) ^ 2 + (((n + 1 : ℝ)⁻¹) * ‖η n‖) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((n + 1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ * ‖η n‖)]
  calc
    harmonicWeight n * ‖η n‖ = ((n + 1 : ℝ)⁻¹) * (((n + 1 : ℝ)⁻¹) * ‖η n‖) := by rw [hw]; ring
    _ ≤ (((n + 1 : ℝ)⁻¹) ^ 2 + (((n + 1 : ℝ)⁻¹) * ‖η n‖) ^ 2) / 2 := h1
    _ = (1 / 2 : ℝ) * (harmonicWeight n + harmonicWeight n * ‖η n‖ ^ 2) := by rw [hw]; ring

/-- Idempotence `P (P η⃗) = P η⃗` of the infinite-horizon penalty operator on `ℓ²_w(ℕ; Q)`. -/
theorem infHarmonicPenalty_idem [CompleteSpace Q] {η : ℕ → Q}
    (hη : Summable (fun n : ℕ ↦ harmonicWeight n * ‖η n‖ ^ 2)) :
    infHarmonicPenalty (infHarmonicPenalty η) = infHarmonicPenalty η := by
  have hW : (∑' n : ℕ, harmonicWeight n) ≠ 0 := tsum_harmonicWeight_pos.ne'
  set q : Q := ((∑' n : ℕ, harmonicWeight n)⁻¹) • ∑' n : ℕ, harmonicWeight n • η n
  have hs1 := summable_harmonicWeight_smul hη
  have hs2 : Summable (fun n : ℕ ↦ harmonicWeight n • q) := summable_harmonicWeight.smul_const q
  have hq_sum : (∑' n : ℕ, harmonicWeight n • (η n - q)) = 0 := by
    have hfun : (fun n : ℕ ↦ harmonicWeight n • (η n - q)) =
        fun n : ℕ ↦ harmonicWeight n • η n - harmonicWeight n • q := by ext n; exact smul_sub _ _ _
    rw [hfun, hs1.tsum_sub hs2, summable_harmonicWeight.tsum_smul_const q]
    have hcancel : (∑' n : ℕ, harmonicWeight n) • q = ∑' n : ℕ, harmonicWeight n • η n := by
      dsimp [q]; rw [← mul_smul, mul_inv_cancel₀ hW, one_smul]
    rw [hcancel, sub_self]
  ext m; rw [infHarmonicPenalty_def]
  have hinner : (fun n : ℕ ↦ harmonicWeight n • infHarmonicPenalty η n) =
      fun n : ℕ ↦ harmonicWeight n • (η n - q) := by ext n; rw [infHarmonicPenalty_def]
  rw [hinner, hq_sum, smul_zero, sub_zero, infHarmonicPenalty_def]

/-- Kernel characterization `P η⃗ = 0 ↔ ∃ q : Q, ∀ m, η_m = q` for infinite-horizon `P`. -/
theorem infHarmonicPenalty_eq_zero_iff (η : ℕ → Q) :
    infHarmonicPenalty η = 0 ↔ ∃ q : Q, ∀ m : ℕ, η m = q := by
  have hW : (∑' n : ℕ, harmonicWeight n) ≠ 0 := tsum_harmonicWeight_pos.ne'
  constructor
  · intro hP
    refine ⟨((∑' n : ℕ, harmonicWeight n)⁻¹) • ∑' n : ℕ, harmonicWeight n • η n, fun m ↦ ?_⟩
    have hm := congr_fun hP m
    rwa [infHarmonicPenalty_def, Pi.zero_apply, sub_eq_zero] at hm
  · rintro ⟨q, hq⟩; ext m; rw [infHarmonicPenalty_def, Pi.zero_apply]
    have hsum : (∑' n : ℕ, harmonicWeight n • η n) = (∑' n : ℕ, harmonicWeight n) • q := by
      have hfun : (fun n : ℕ ↦ harmonicWeight n • η n) = fun n : ℕ ↦ harmonicWeight n • q := by
        ext n; rw [hq n]
      rw [hfun, summable_harmonicWeight.tsum_smul_const q]
    rw [hsum, ← mul_smul, inv_mul_cancel₀ hW, one_smul, hq m, sub_self]

/-- Equivalence of `(F(η⃗, p̂) = h ∧ P η⃗ = 0)` with the coupled system (19) `FP`
(lines 404–412). -/
theorem allAtOnceForward_eq_iff_rangeInvarianceSystem
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (p₀ : ℕ → V) (B0Inv : ℕ → (W →L[ℂ] Q))
    (hB0Inv : ∀ m, (helmholtzNonlinearCoupling params setup mode p₀ m).comp (B0Inv m) =
      ContinuousLinearMap.id ℂ W)
    (P : (ℕ → Q) → (ℕ → Q)) (η₀ η : ℕ → Q) (p : ℕ → V) (h : (ℕ → W) × (ℕ → Y)) :
    (allAtOnceForward ops params setup mode η p = h ∧ P η = 0) ↔
      ∃ r_hat : (ℕ → Q) × (ℕ → V),
        allAtOnceForwardDeriv ops params setup mode η₀ p₀ r_hat.1 r_hat.2 =
          h - allAtOnceForward ops params setup mode η₀ p₀ ∧
        rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p = r_hat ∧
        P η = 0 := by
  have hri := allAtOnceForward_sub_eq_deriv ops params setup mode p₀ B0Inv hB0Inv η₀ η p
  constructor
  · rintro ⟨hF, hP⟩
    refine ⟨rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p, ?_, rfl, hP⟩
    rw [← hri, hF]
  · rintro ⟨r_hat, hlin, hr, hP⟩
    subst hr
    rw [← hri, sub_left_inj] at hlin
    exact ⟨hlin, hP⟩

end PenaltyAndSystem

end

end Papers.arxiv_2303_09796
