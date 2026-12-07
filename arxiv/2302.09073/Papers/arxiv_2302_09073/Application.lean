module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.VariationalCalculus

import Papers.arxiv_2302_09073.ReactionConvergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Section 7 (Part 2): Coercivity, Palais--Smale, and Existence of Weak Solutions

Formalizes the variational compactness and existence theorems of Section 7
(`main.tex:385-398`, `1252-1315`) of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`):

* Minimal variational weight positivity predicate `AssumesWeightBVar` and local ball positivity
  supplement `AssumesWeightBPos` (`main.tex:392-398`, `1307-1314`).
* Coercivity and lower boundedness `lemv1_coercive` (`Lemma 7.4`, `main.tex:1252-1266`).
* Palais--Smale compactness `lemps_palais_smale` (`Lemma 7.5`, `main.tex:1267-1304`).
* Existence of a nontrivial global-minimum weak solution `thm_weak_solution_exists`
  (`Theorem 1.6`, `main.tex:396-398`, `1305-1315`), negative-energy variant
  `thm_weak_solution_exists_of_neg_energy`, ball-positivity corollary
  `thm_weak_solution_exists_of_weightBPos`, and concrete joint non-vacuity witness
  `thmv_nonvacuous`.

## Formalization Notes

* `main.tex:392-398, 1307-1314` omits any positivity hypothesis on `b \in L^{\delta'(\cdot)}(ℝ^d)`;
  when `b \le 0` a.e., `u = 0` is the unique weak solution
  (`thmv_nonpos_weight_no_nontrivial_solution`). The minimal variational test-function
  condition `AssumesWeightBVar` (existence of `v \in \mathbb{E}` with `b \ge 0` a.e. on
  `{v \ne 0}` and `∫ (b(x)/p(x)) |v(x)|^{p(x)} dx > 0`, automatic when `b \ge 0` a.e. and
  implied by local ball positivity `AssumesWeightBPos`) ensures `I(t v) < 0` for small `t > 0`
  and yields `u \ne 0`.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-- Minimal variational test-function positivity condition for `Theorem 1.6`
(`main.tex:392-398, 1307-1314`): there exists `v ∈ \mathbb{E}` such that `b(x) ≥ 0` a.e. on
`{v ≠ 0}` and `∫_{\mathbb{R}^d} (b(x) / p(x)) |v(x)|^{p(x)} dx > 0`. When `b ≥ 0` a.e., the
first condition holds automatically (`assumesWeightBVar_of_nonneg`). -/
@[expose]
def AssumesWeightBVar {d : ℕ} (s : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V p : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (b : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
    (∀ᵐ x ∂volume, v x ≠ 0 → 0 ≤ b x) ∧
    0 < ∫ x, (p x)⁻¹ * b x * |v x| ^ p x ∂volume

theorem assumesWeightBVar_of_nonneg {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V p b : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (hb_nn : ∀ᵐ x ∂volume, 0 ≤ b x)
    (hv : ∃ v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      0 < ∫ x, (p x)⁻¹ * b x * |v x| ^ p x ∂volume) :
    AssumesWeightBVar s a V p b :=
  let ⟨v, hv_pos⟩ := hv
  ⟨v, hb_nn.mono fun _ hx _ ↦ hx, hv_pos⟩

/-- Local strict positivity supplement for `Theorem 1.6` (`main.tex:392-398, 1307-1314`):
in addition to `b ∈ L^{\delta'(\cdot)}(\mathbb{R}^d)`, there exists a closed ball `B_{r_0}(x_0)`
(`r_0 > 0`) on which `V` is integrable and `b(x) ≥ b_0 > 0` a.e. -/
@[expose]
def AssumesWeightBPos {d : ℕ} (V δ : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ b₀ : ℝ),
    0 < r₀ ∧ 0 < b₀ ∧
    IntegrableOn V (Metric.closedBall x₀ r₀) volume ∧
    ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ r₀), b₀ ≤ b x

/-! ### 1. Coercivity (`Lemma 7.4`) and Palais--Smale (`Lemma 7.5`) -/

/-- `Lemma 7.4` (`main.tex:1252-1266`): under `(g_1)-(g_5)`, `(\mathcal{B}_f)`, `(A_1)`,
`s * g^+ < d`, `(V_1)`, and `(B)`, `energyFunctional` is coercive on `\mathbb{E}` and
bounded from below on `\mathbb{E}`. -/
theorem lemv1_coercive {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    (∀ M : ℝ, ∃ R > 0,
      ∀ u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
        R ≤ ‖u‖ → M ≤ energyFunctional a V p b u) ∧
    (∀ u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      Tendsto (fun n ↦ ‖u n‖) atTop atTop →
      Tendsto (fun n ↦ energyFunctional a V p b (u n)) atTop atTop) ∧
    BddBelow (Set.range (energyFunctional (d := d) (s := s) a V p b)) := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  let hdV := isGenNFunctionDensity_weightedDiagDensity h hV₁
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨hdV.isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
  let T_pos := (weightPosCLM hexp b).comp T_q
  let T_neg := (weightNegCLM hexp b).comp T_q
  have hsc_p := hexp.density_p.2.hasUniformScalingBoundsOn hexp.density_p.1 hexp.hp_pos hexp.hp_le
  let K_op : ℝ := max 1 (max ‖T_pos‖ ‖T_neg‖)
  have hK_op_ge1 : 1 ≤ K_op := le_max_left _ _
  have hK_op_pos : 0 < K_op := zero_lt_one.trans_le hK_op_ge1
  let C_b : ℝ := K_op ^ pPlus
  have hC_b_nn : 0 ≤ C_b := by positivity
  -- Nonlinear potential bound: ∫ (p x)⁻¹ b x |u x|^p x dx ≤ C_b * (‖u‖^pMinus + ‖u‖^pPlus)
  have hFb_le : ∀ u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume ≤ C_b * (‖u‖ ^ pMinus + ‖u‖ ^ pPlus) := fun u ↦ by
    rw [(integral_weight_varPower_eq_sub h hs_hi hbf ha1 hV₁ hexp b u).2]
    have hneg_nn : 0 ≤ musielakIntegral (varPowerNFunction p) (T_neg u)
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x)) :=
      musielakIntegral_nonneg hexp.density_p.1.isGenNFunction _ _
    have ht_le : ‖T_pos u‖ ≤ K_op * ‖u‖ :=
      (T_pos.le_opNorm u).trans (mul_le_mul_of_nonneg_right
        ((le_max_left ‖T_pos‖ ‖T_neg‖).trans (le_max_right 1 _)) (norm_nonneg u))
    have hpos_up : musielakIntegral (varPowerNFunction p) (T_pos u)
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) ≤
        C_b * (‖u‖ ^ pMinus + ‖u‖ ^ pPlus) := by
      refine (MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hexp.hp_pos hexp.hp_le
        hsc_p (T_pos u)).trans ?_
      dsimp only [C_b]
      rcases le_or_gt ‖T_pos u‖ 1 with h1 | h1
      · rw [simonenkoUpper_of_le_one hexp.hp_pos hexp.hp_le (norm_nonneg _) h1]
        have hr1 : ‖T_pos u‖ ^ pMinus ≤ (K_op * ‖u‖) ^ pMinus :=
          Real.rpow_le_rpow (norm_nonneg _) ht_le hexp.hp_pos.le
        rw [Real.mul_rpow hK_op_pos.le (norm_nonneg u)] at hr1
        have hk : K_op ^ pMinus ≤ K_op ^ pPlus :=
          Real.rpow_le_rpow_of_exponent_le hK_op_ge1 hexp.hp_le
        refine hr1.trans ?_
        calc K_op ^ pMinus * ‖u‖ ^ pMinus ≤ K_op ^ pPlus * ‖u‖ ^ pMinus :=
              mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (norm_nonneg u) _)
          _ ≤ K_op ^ pPlus * (‖u‖ ^ pMinus + ‖u‖ ^ pPlus) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
                (Real.rpow_nonneg (norm_nonneg u) _)) (by positivity)
      · rw [simonenkoUpper_of_one_le hexp.hp_le h1.le]
        have hr1 : ‖T_pos u‖ ^ pPlus ≤ (K_op * ‖u‖) ^ pPlus :=
          Real.rpow_le_rpow (norm_nonneg _) ht_le hexp.hpPlus_pos.le
        rw [Real.mul_rpow hK_op_pos.le (norm_nonneg u)] at hr1
        exact hr1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (Real.rpow_nonneg (norm_nonneg u) _)) (by positivity))
    dsimp only [T_pos, T_neg, T_q, ContinuousLinearMap.comp_apply] at hneg_nn hpos_up
    linarith
  -- Lower bound on J_G(u) + J_V(u) for ‖u‖ ≥ 2
  let c_g : ℝ := (2 : ℝ) ^ (-gMinus)
  have hc_g_pos : 0 < c_g := Real.rpow_pos_of_pos zero_lt_two _
  have hJV_lo : ∀ u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      2 ≤ ‖u‖ → c_g * ‖u‖ ^ gMinus ≤
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u +
          ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume := fun u hu2 ↦ by
    have hsum := u.norm_def
    have hgagl_nn : 0 ≤ fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u :=
      fracGagliardoIntegral_nonneg s h.isGenNFunction_univ _ _
    have hV_nn : 0 ≤ ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (hV₁.pos x).le
        (h.isGenNFunction_univ.diagTrace.isNFunction x |>.nonneg _)
    have hhalf_ge1 : 1 ≤ ‖u‖ / 2 := by linarith
    have hc_eq : (‖u‖ / 2) ^ gMinus = c_g * ‖u‖ ^ gMinus := by
      dsimp [c_g]
      rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) (norm_nonneg u),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    rcases le_or_gt (‖u‖ / 2) ‖u.diffQuotOrlicz‖ with hdq | hdq
    · have hdq1 : 1 ≤ ‖u.diffQuotOrlicz‖ := hhalf_ge1.trans hdq
      have hlo := MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral h.hg_pos h.hg_le
        h.hasUniformScalingBounds_univ u.diffQuotOrlicz
      rw [simonenkoLower_of_one_le h.hg_le hdq1] at hlo
      have heq_dq : musielakIntegral (uncurryTwoPoint (twoPointNFunctionOfDensity a))
          u.diffQuotOrlicz (fracGagliardoMeasure d Set.univ) =
          fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u := by
        rw [fracGagliardoIntegral_def]
        exact musielakIntegral_congr_ae (WeightedFractionalMusielakSobolev.coeFn_diffQuotOrlicz u)
      rw [heq_dq] at hlo
      have hrp := Real.rpow_le_rpow (by positivity) hdq h.hg_pos.le
      rw [hc_eq] at hrp
      linarith
    · have hto : ‖u‖ / 2 ≤ ‖u.toWeightedOrlicz‖ := by linarith
      have hto1 : 1 ≤ u.weightedSubspaceNorm := hhalf_ge1.trans hto
      have hlo := (lem33 h hV₁ u).1
      rw [simonenkoLower_of_one_le h.hg_le hto1] at hlo
      have hrp := Real.rpow_le_rpow (by positivity) hto h.hg_pos.le
      rw [hc_eq, ← WeightedFractionalMusielakSobolev.weightedSubspaceNorm_def] at hrp
      linarith
  have hcoercive : ∀ M : ℝ, ∃ R > 0,
      ∀ u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
        R ≤ ‖u‖ → M ≤ energyFunctional a V p b u := fun M ↦ by
    have hgap : 0 < gMinus - pPlus := sub_pos.2 hexp.hp_lt_g
    let A_target : ℝ := (max 1 M + 2 * C_b) / c_g
    have hA_pos : 0 < A_target := div_pos (by positivity) hc_g_pos
    let R : ℝ := max 2 (A_target ^ (1 / (gMinus - pPlus)))
    refine ⟨R, lt_of_lt_of_le zero_lt_two (le_max_left _ _), fun u huR ↦ ?_⟩
    have hu2 : 2 ≤ ‖u‖ := (le_max_left _ _).trans huR
    have hu1 : 1 ≤ ‖u‖ := by linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    have h_diff_ge : A_target ≤ ‖u‖ ^ (gMinus - pPlus) := by
      have hr' := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) ((le_max_right _ _).trans huR)
        hgap.le
      rwa [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hgap.ne', Real.rpow_one] at hr'
    have h_p_le : ‖u‖ ^ pMinus ≤ ‖u‖ ^ pPlus := Real.rpow_le_rpow_of_exponent_le hu1 hexp.hp_le
    have hFb_u : ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume ≤ 2 * C_b * ‖u‖ ^ pPlus :=
      (hFb_le u).trans (by nlinarith [hC_b_nn])
    have hup_ge1 : 1 ≤ ‖u‖ ^ pPlus := Real.one_le_rpow hu1 hexp.hpPlus_pos.le
    have hsplit_pow : ‖u‖ ^ gMinus = ‖u‖ ^ pPlus * ‖u‖ ^ (gMinus - pPlus) := by
      rw [← Real.rpow_add hu_pos]; ring_nf
    have hmain : max 1 M ≤ c_g * ‖u‖ ^ gMinus - 2 * C_b * ‖u‖ ^ pPlus := by
      have h1 : max 1 M + 2 * C_b ≤ c_g * ‖u‖ ^ (gMinus - pPlus) := by
        have := mul_le_mul_of_nonneg_left h_diff_ge hc_g_pos.le
        rwa [show c_g * A_target = max 1 M + 2 * C_b by
          dsimp [A_target]; rw [mul_div_cancel₀ _ hc_g_pos.ne']] at this
      rw [hsplit_pow]
      calc max 1 M ≤ ‖u‖ ^ pPlus * max 1 M :=
            le_mul_of_one_le_left (by positivity) hup_ge1
        _ ≤ ‖u‖ ^ pPlus * (c_g * ‖u‖ ^ (gMinus - pPlus) - 2 * C_b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = c_g * (‖u‖ ^ pPlus * ‖u‖ ^ (gMinus - pPlus)) - 2 * C_b * ‖u‖ ^ pPlus := by ring
    rw [energyFunctional_def]
    linarith [hJV_lo u hu2, le_max_right 1 M]
  refine ⟨hcoercive, fun u hun ↦ tendsto_atTop.2 fun M ↦ ?_, ?_⟩
  · obtain ⟨R, _, hR⟩ := hcoercive M
    exact (hun.eventually (eventually_ge_atTop R)).mono fun n hn ↦ hR (u n) hn
  · obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcoercive 0
    let B₀ : ℝ := C_b * (R₀ ^ pMinus + R₀ ^ pPlus)
    refine ⟨-B₀, ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_or_gt R₀ ‖u‖ with hge | hlt
    · have h0 := hR₀ u hge
      have hB_nn : 0 ≤ B₀ := by positivity
      linarith
    · have hgagl_nn : 0 ≤ fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u :=
        fracGagliardoIntegral_nonneg s h.isGenNFunction_univ _ _
      have hV_nn : 0 ≤ ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume :=
        integral_nonneg fun x ↦ mul_nonneg (hV₁.pos x).le
          (h.isGenNFunction_univ.diagTrace.isNFunction x |>.nonneg _)
      have hFb_R₀ : ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume ≤ B₀ := by
        refine (hFb_le u).trans (mul_le_mul_of_nonneg_left ?_ hC_b_nn)
        exact add_le_add (Real.rpow_le_rpow (norm_nonneg u) hlt.le hexp.hp_pos.le)
          (Real.rpow_le_rpow (norm_nonneg u) hlt.le hexp.hpPlus_pos.le)
      rw [energyFunctional_def]
      linarith

/-- `Lemma 7.5` (`main.tex:1267-1304`): under `(g_1)-(g_5)`, `(\mathcal{B}_f)`, `(A_1)`,
`s * g^+ < d`, `(V_1)-(V_2)`, and `(B)`, `energyFunctional` satisfies the Palais--Smale
condition on `\mathbb{E}` at every level `c ∈ ℝ`. -/
theorem lemps_palais_smale {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    {c : ℝ} {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hI_lim : Tendsto (fun n ↦ energyFunctional a V p b (u n)) atTop (𝓝 c))
    (hdI_lim : Tendsto (fun n ↦ ‖fderiv ℝ (energyFunctional a V p b) (u n)‖) atTop (𝓝 0)) :
    ∃ u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u₀) := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  let hdV := isGenNFunctionDensity_weightedDiagDensity h hV.1
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨hdV.isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  -- Step 1: Coercivity implies `u` is norm-bounded in `E`
  have hcoercive := (lemv1_coercive h hs_hi hbf ha1 hV.1 hexp b).1
  obtain ⟨R_c, hR_c_pos, hR_c⟩ := hcoercive (c + 1)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hI_lim 1 zero_lt_one
  have hu_le_after : ∀ n ≥ N₀, ‖u n‖ ≤ R_c := fun n hn ↦ by
    by_contra hgt; push Not at hgt
    have hge := hR_c (u n) hgt.le
    have hlt := hN₀ n hn
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  let M_bound : ℝ := R_c + ∑ k ∈ Finset.range N₀, ‖u k‖
  have hu_bdd : ∀ n, ‖u n‖ ≤ M_bound := fun n ↦ by
    dsimp [M_bound]
    by_cases hn : N₀ ≤ n
    · exact (hu_le_after n hn).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · push Not at hn
      have hle_sum : ‖u n‖ ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 hn)
      linarith [hR_c_pos]
  -- Step 2: Extract weakly convergent subsequence u (φ k) ⇀ u₀ in E
  obtain ⟨u₀, φ, hφ, hw⟩ := WeightedFractionalMusielakSobolev.exists_subseq_weak_tendsto
    h.hg_lo h.hg_le h.hasUniformScalingBounds_univ
    (hasUniformScalingBounds_weightedDiag h hV.1) ⟨M_bound, hu_bdd⟩
  refine ⟨u₀, φ, hφ, ?_⟩
  let v : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V :=
    fun k ↦ u (φ k)
  have hv_bdd : ∀ k, ‖v k‖ ≤ M_bound := fun k ↦ hu_bdd (φ k)
  -- Step 3: ⟨I'(v_k) - I'(u₀), v_k - u₀⟩ → 0
  have hdI_sub : Tendsto (fun k ↦ energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k) (v k - u₀))
      atTop (𝓝 0) := by
    have hd_norm : Tendsto (fun k ↦ ‖energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k)‖)
        atTop (𝓝 0) := by
      refine (hdI_lim.comp hφ.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_def, v]
      rw [(hasFDerivAt_energyFunctional h hs_hi hbf ha1 hV.1 hexp b (u (φ k))).fderiv]
    refine squeeze_zero_norm (fun k ↦ ?_) (by
      simpa [zero_mul] using hd_norm.mul_const (M_bound + ‖u₀‖))
    calc ‖energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k) (v k - u₀)‖
        ≤ ‖energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k)‖ * ‖v k - u₀‖ :=
          (energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k)).le_opNorm _
      _ ≤ ‖energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k)‖ * (M_bound + ‖u₀‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hv_bdd k) le_rfl))
            (norm_nonneg _)
  have hdI_u0 : Tendsto (fun k ↦ energyFDeriv h hs_hi hbf ha1 hV.1 hexp b u₀ (v k - u₀))
      atTop (𝓝 0) := by
    let Λ := energyFDeriv h hs_hi hbf ha1 hV.1 hexp b u₀
    have hcont : Continuous (fun w : WeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) ↦
        (topDualPairing ℝ
          (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V)).flip w Λ) :=
      WeakBilin.eval_continuous _ Λ
    have h1 : Tendsto (fun k ↦ Λ (v k)) atTop (𝓝 (Λ u₀)) :=
      (hcont.tendsto (toWeakSpace ℝ _ u₀)).comp hw
    simpa [map_sub, sub_self] using h1.sub_const (Λ u₀)
  have hdI_diff : Tendsto (fun k ↦ (energyFDeriv h hs_hi hbf ha1 hV.1 hexp b (v k) -
      energyFDeriv h hs_hi hbf ha1 hV.1 hexp b u₀) (v k - u₀)) atTop (𝓝 0) := by
    simpa [sub_apply, sub_zero] using hdI_sub.sub hdI_u0
  -- Step 4: Truncation + Theorem 1.2 gives convergence of the reaction pairing to 0
  have hFb_pair_lim := tendsto_reaction_pairing_zero h hs_hi hbf ha1 hV hexp b
    ⟨M_bound, hv_bdd⟩ hw
  -- Step 5: Symmetric `(S_+)` convergence for both Gagliardo and weighted diagonal components
  let D_G : ℕ → ℝ := fun k ↦
    (musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
      h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V (v k)) -
      musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u₀))
      (weightedDiffQuotDensityCLM a V (v k) - weightedDiffQuotDensityCLM a V u₀)
  let D_V : ℕ → ℝ := fun k ↦
    (musielakModularFDeriv hdV h.hg_lo h.hg_le
      (hasUniformSimonenkoBounds_weightedDiag h hV.1) (weightedDiagDensityCLM a V (v k)) -
      musielakModularFDeriv hdV h.hg_lo h.hg_le
        (hasUniformSimonenkoBounds_weightedDiag h hV.1) (weightedDiagDensityCLM a V u₀))
      (weightedDiagDensityCLM a V (v k) - weightedDiagDensityCLM a V u₀)
  have hDG_nn : ∀ k, 0 ≤ D_G k := fun k ↦
    musielakModularFDeriv_sub_apply_sub_nonneg h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
      h.hasUniformSimonenkoBounds_univ _ _
  have hDV_nn : ∀ k, 0 ≤ D_V k := fun k ↦
    musielakModularFDeriv_sub_apply_sub_nonneg hdV h.hg_lo h.hg_le
      (hasUniformSimonenkoBounds_weightedDiag h hV.1) _ _
  have hDGV_lim : Tendsto (fun k ↦ D_G k + D_V k) atTop (𝓝 0) := by
    have hsum := hdI_diff.add hFb_pair_lim
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦
      energyFDeriv_sub_apply_sub h hs_hi hbf ha1 hV.1 hexp b (v k) u₀
  have hDG_conv := tendsto_of_limsup_musielakModularFDeriv_sub_le_zero
    h.isGenNFunctionDensity_univ h.hg_lo h.hg_le h.hasUniformSimonenkoBounds_univ
    (u := fun k ↦ weightedDiffQuotDensityCLM a V (v k))
    (u₀ := weightedDiffQuotDensityCLM a V u₀) fun ε hε ↦
      (hDGV_lim.eventually (Iio_mem_nhds hε)).mono fun k hk ↦ by
        linarith [hDV_nn k, show D_G k + D_V k < ε from hk]
  have hDV_conv := tendsto_of_limsup_musielakModularFDeriv_sub_le_zero
    hdV h.hg_lo h.hg_le (hasUniformSimonenkoBounds_weightedDiag h hV.1)
    (u := fun k ↦ weightedDiagDensityCLM a V (v k))
    (u₀ := weightedDiagDensityCLM a V u₀) fun ε hε ↦
      (hDGV_lim.eventually (Iio_mem_nhds hε)).mono fun k hk ↦ by
        linarith [hDG_nn k, show D_G k + D_V k < ε from hk]
  have hdq_norm0 : Tendsto (fun k ↦ ‖(v k - u₀).diffQuotOrlicz‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hDG_conv).congr fun k ↦ by
      rw [← map_sub, norm_weightedDiffQuotDensityCLM]
  have hto_norm0 : Tendsto (fun k ↦ ‖(v k - u₀).toWeightedOrlicz‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hDV_conv).congr fun k ↦ by
      rw [← map_sub, norm_weightedDiagDensityCLM]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [WeightedFractionalMusielakSobolev.norm_def, add_zero] using
    hdq_norm0.add hto_norm0

/-! ### 2. `Theorem 1.6` and joint non-vacuity witness -/

private lemma musielakModularFDeriv_le_sub_musielakIntegral {X : Type*} [MeasurableSpace X]
    {a : X → ℝ → ℝ} (ha : IsGenNFunctionDensity a) {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsim : HasUniformSimonenkoBoundsOn Set.univ a (genNFunctionOfDensity a) ℓ m)
    {μ : Measure X} [Fact (IsGenNFunction (genNFunctionOfDensity a))]
    (u₀ w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    musielakModularFDeriv ha hℓ hℓm hsim u₀ (w - u₀) ≤
      musielakIntegral (genNFunctionOfDensity a) w μ -
        musielakIntegral (genNFunctionOfDensity a) u₀ μ := by
  have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
  have hw_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz w)
  have hu_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz u₀)
  have hf_int : Integrable (fun x ↦ genFlux a x (u₀ x) * (w - u₀) x) μ :=
    (MusielakOrliczSpace.integrable_mul (w - u₀) (musielakFluxMap ha hℓ hℓm hsim u₀)).congr
      ((coeFn_musielakFluxMap ha hℓ hℓm hsim u₀).mono fun _ hx ↦ by simp only [hx, mul_comm])
  rw [musielakModularFDeriv_apply, musielakIntegral_def, musielakIntegral_def,
    ← integral_sub hw_int hu_int]
  refine integral_mono_ae hf_int (hw_int.sub hu_int) ?_
  filter_upwards [MusielakOrliczSpace.coeFn_sub w u₀] with x hsub
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs,
    Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs]
  have hfc := (ha.isGenNFunction.isNFunction x).convexOn
  have hf' := ha.hasDerivAt x (u₀ x)
  rcases lt_trichotomy (u₀ x) (w x) with hlt | heq | hgt
  · have hsl := hfc.le_slope_of_hasDerivAt (mem_univ (u₀ x)) (mem_univ (w x)) hlt hf'
    rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hsl
  · rw [heq]; simp
  · have hsl := hfc.slope_le_of_hasDerivAt (mem_univ (w x)) (mem_univ (u₀ x)) hgt hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hsl
    linarith

private lemma energyFunctional_b_integrable {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    Integrable (fun x ↦ (p x)⁻¹ * b x * |v x| ^ p x) volume := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  let hdV := isGenNFunctionDensity_weightedDiagDensity h hV₁
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨hdV.isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  exact (energyFunctional_eq_modular_diff h hs_hi hbf ha1 hV₁ hexp b v).1

/-- Local ball positivity `AssumesWeightBPos` implies the minimal variational test-function
condition `AssumesWeightBVar` via a radial Lipschitz tent function supported in `B_{r_0}(x_0)`. -/
theorem assumesWeightBVar_of_weightBPos {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    {b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume}
    (hb_pos : AssumesWeightBPos V δ b) :
    AssumesWeightBVar s a V p b := by
  obtain ⟨x₀, r₀, b₀, hr₀_pos, hb₀_pos, hV_int, hb_lb⟩ := hb_pos
  let B_cl : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ r₀
  let φ_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max 0 (1 - r₀⁻¹ * ‖x - x₀‖)
  have hφ_lip : LipschitzWith ⟨r₀⁻¹, inv_nonneg.2 hr₀_pos.le⟩ φ_fn := by
    let L_nn : ℝ≥0 := ⟨r₀⁻¹, inv_nonneg.2 hr₀_pos.le⟩
    have hL_coe : (L_nn : ℝ) = r₀⁻¹ := rfl
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, hL_coe, dist_eq_norm]
    dsimp only [φ_fn]
    have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦ by
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
        exact (show u ≤ u - v by linarith).trans (le_abs_self (u - v))
      · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
        exact (show v ≤ -(u - v) by linarith).trans (neg_le_abs (u - v))
      · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
        exact abs_nonneg _
    refine (hmax _ _).trans ?_
    rw [show (1 - r₀⁻¹ * ‖x - x₀‖) - (1 - r₀⁻¹ * ‖y - x₀‖) =
      -(r₀⁻¹ * (‖x - x₀‖ - ‖y - x₀‖)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.2 hr₀_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr₀_pos.le)
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - x₀) (y - x₀)
  have hφ_zero_out : ∀ x ∉ B_cl, φ_fn x = 0 := fun x hx ↦ by
    have hlt : r₀ < ‖x - x₀‖ := by
      simpa [B_cl, Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    have hle : 1 - r₀⁻¹ * ‖x - x₀‖ ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.2 hr₀_pos.le)
      rw [inv_mul_cancel₀ hr₀_pos.ne'] at this
      linarith
    exact max_eq_left hle
  have hφ_supp : HasCompactSupport φ_fn :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₀) fun x hx ↦ by
      by_contra hnc
      exact hx (hφ_zero_out x hnc)
  have hφ_nn_le1 : ∀ x, 0 ≤ φ_fn x ∧ φ_fn x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (by positivity))⟩
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hb_univ : UniformUnitBoundsOn Set.univ
      (uncurryTwoPoint (twoPointNFunctionOfDensity a)) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun z _ ↦ hbf_bd z.1 (mem_univ _) z.2 (mem_univ _)⟩
  have hφ_mem : MemFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ φ_fn :=
    memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport h.hd_pos h.hs0 h.hs1
      h.hg_pos h.hg_le h.isGenNFunction_univ h.hasUniformScalingBounds_univ hb_univ
      Set.univ hφ_lip hφ_supp
  let w_sob := hφ_mem.toFractionalMusielakSobolev φ_fn
  have hw_coe : (⇑w_sob : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] φ_fn := by
    simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
      hφ_mem
  have hw_V_int : Integrable
      (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖w_sob x‖) volume := by
    have hmaj : Integrable (B_cl.indicator fun x ↦ C₂ * V x) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (hV_int.const_mul C₂)
    have hmeas_fn : AEStronglyMeasurable
        (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖φ_fn x‖) volume :=
      (hV₁.1.mul (h.isGenNFunction_univ.diagTrace.measurable_comp
        hφ_lip.continuous.norm.measurable)).aestronglyMeasurable
    have hint_φ : Integrable
        (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖φ_fn x‖) volume := by
      refine hmaj.mono' hmeas_fn (Eventually.of_forall fun x ↦ ?_)
      have hNx := h.isGenNFunction_univ.diagTrace.isNFunction x
      rw [Real.norm_of_nonneg (mul_nonneg (hV₁.pos x).le (hNx.nonneg _))]
      by_cases hxB : x ∈ B_cl
      · rw [Set.indicator_of_mem hxB, mul_comm C₂ (V x)]
        refine mul_le_mul_of_nonneg_left ?_ (hV₁.pos x).le
        have hle1 : ‖φ_fn x‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (hφ_nn_le1 x).1]; exact (hφ_nn_le1 x).2
        exact (hNx.strictMonoOn_Ici.monotoneOn (norm_nonneg _) zero_le_one hle1).trans
          (hbf_bd x (mem_univ x) x (mem_univ x)).2
      · rw [Set.indicator_of_notMem hxB, hφ_zero_out x hxB, norm_zero, hNx.map_zero, mul_zero]
    exact hint_φ.congr (hw_coe.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  obtain ⟨v_test, hv_test_eq⟩ :=
    (mem_range_toFractionalMusielakSobolevCLM_iff h hV₁ w_sob).2 hw_V_int
  have hv_coe : (⇑v_test : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] φ_fn := by
    have h1 : ⇑(toFractionalMusielakSobolevCLM hV₁ v_test) =ᵐ[volume] ⇑v_test := by
      simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV₁ v_test
    rw [hv_test_eq] at h1
    exact h1.symm.trans hw_coe
  have hv_b_nn : ∀ᵐ x ∂volume, v_test x ≠ 0 → 0 ≤ b x := by
    filter_upwards [hv_coe, ae_imp_of_ae_restrict hb_lb] with x hxv hxb hne
    rw [hxv] at hne
    by_cases hxB : x ∈ B_cl
    · exact hb₀_pos.le.trans (hxb hxB)
    · exact absurd (hφ_zero_out x hxB) hne
  have hFb_v_int := energyFunctional_b_integrable h hs_hi hbf ha1 hV₁ hexp b v_test
  have hae_nonneg_v : ∀ᵐ x ∂volume, 0 ≤ (p x)⁻¹ * b x * |v_test x| ^ p x := by
    filter_upwards [hv_coe, ae_imp_of_ae_restrict hb_lb] with x hxv hxb
    rw [hxv]
    by_cases hxB : x ∈ B_cl
    · have hbx : 0 ≤ b x := hb₀_pos.le.trans (hxb hxB)
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 (zero_lt_one.trans (hexp.hp_gt_one x)).le) hbx)
        (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [hφ_zero_out x hxB, abs_zero,
        Real.zero_rpow (zero_lt_one.trans (hexp.hp_gt_one x)).ne', mul_zero]
  have hK_pos_gt0 : 0 < ∫ x, (p x)⁻¹ * b x * |v_test x| ^ p x ∂volume := by
    let B_half : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (r₀ / 2)
    have hB_half_sub : B_half ⊆ B_cl :=
      (Metric.ball_subset_ball (half_le_self hr₀_pos.le)).trans Metric.ball_subset_closedBall
    let c_min : ℝ := pPlus⁻¹ * b₀ * (1 / 2 : ℝ) ^ pPlus
    have hc_min_pos : 0 < c_min :=
      mul_pos (mul_pos (inv_pos.2 hexp.hpPlus_pos) hb₀_pos) (Real.rpow_pos_of_pos (by norm_num) _)
    have hvol_pos : 0 < volume.real B_half :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (half_pos hr₀_pos)).ne'
        measure_ball_lt_top.ne
    have hmin_int : Integrable (B_half.indicator fun _ ↦ c_min) volume :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    have hle_ind : ∀ᵐ x ∂volume, B_half.indicator (fun _ ↦ c_min) x ≤
        (p x)⁻¹ * b x * |v_test x| ^ p x := by
      filter_upwards [hv_coe, ae_imp_of_ae_restrict hb_lb, hae_nonneg_v]
        with x hxv hxb hnn
      by_cases hxH : x ∈ B_half
      · rw [Set.indicator_of_mem hxH, hxv]
        have hbx : b₀ ≤ b x := hxb (hB_half_sub hxH)
        have hdist : ‖x - x₀‖ < r₀ / 2 := by simpa [B_half, Metric.mem_ball, dist_eq_norm] using hxH
        have hφ_ge : (1 / 2 : ℝ) ≤ |φ_fn x| := by
          rw [abs_of_nonneg (hφ_nn_le1 x).1]
          have h1 : r₀⁻¹ * ‖x - x₀‖ ≤ 1 / 2 := by
            have := mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.2 hr₀_pos.le)
            rwa [show r₀⁻¹ * (r₀ / 2) = 1 / 2 by field_simp [hr₀_pos.ne']] at this
          exact le_max_of_le_right (by linarith)
        have hp_pos : 0 < p x := zero_lt_one.trans (hexp.hp_gt_one x)
        have hrp1 : (1 / 2 : ℝ) ^ pPlus ≤ (1 / 2 : ℝ) ^ p x :=
          Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) hp_pos.le (hexp.hp_bd x).2
        have hrp2 : (1 / 2 : ℝ) ^ p x ≤ |φ_fn x| ^ p x :=
          Real.rpow_le_rpow (by norm_num) hφ_ge hp_pos.le
        have hpinv : pPlus⁻¹ ≤ (p x)⁻¹ :=
          (inv_le_inv₀ hexp.hpPlus_pos hp_pos).2 (hexp.hp_bd x).2
        dsimp [c_min]
        exact mul_le_mul (mul_le_mul hpinv hbx hb₀_pos.le (inv_nonneg.2 hp_pos.le))
          (hrp1.trans hrp2) (by positivity) (mul_nonneg (inv_nonneg.2 hp_pos.le)
            (hb₀_pos.le.trans hbx))
      · rw [Set.indicator_of_notMem hxH]; exact hnn
    calc 0 < volume.real B_half * c_min := mul_pos hvol_pos hc_min_pos
      _ = ∫ x, B_half.indicator (fun _ ↦ c_min) x ∂volume := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x, (p x)⁻¹ * b x * |v_test x| ^ p x ∂volume :=
          integral_mono_ae hmin_int hFb_v_int hle_ind
  exact ⟨v_test, hv_b_nn, hK_pos_gt0⟩

/-- Negative-energy formulation of `Theorem 1.6` (`main.tex:396-398`, `1305-1315`): if
there exists `v ∈ \mathbb{E}` with `energyFunctional a V p b v < 0`, then `energyFunctional`
attains its negative global minimum at a nontrivial weak solution `u₀ ∈ \mathbb{E} \setminus \{0\}`.
-/
theorem thm_weak_solution_exists_of_neg_energy {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (hv_neg : ∃ v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      energyFunctional a V p b v < 0) :
    ∃ u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      u₀ ≠ 0 ∧
      energyFunctional a V p b u₀ < 0 ∧
      IsMinOn (energyFunctional a V p b) Set.univ u₀ ∧
      IsWeakSolution a V p b u₀ := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  let hdV := isGenNFunctionDensity_weightedDiagDensity h hV.1
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨hdV.isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let I := energyFunctional (d := d) (s := s) a V p b
  -- Step 1: Global infimum `c_inf = ⨅ v, I v` is achieved at some `u₀ ∈ E`
  obtain ⟨hcoercive, _, hbdd_below⟩ := lemv1_coercive h hs_hi hbf ha1 hV.1 hexp b
  let c_inf : ℝ := ⨅ v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V, I v
  have hex_min_seq : ∀ n : ℕ,
      ∃ w : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
        I w < c_inf + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right c_inf (by positivity))
  choose u_seq hu_seq using hex_min_seq
  obtain ⟨R_m, hR_m_pos, hR_m⟩ := hcoercive (c_inf + 2)
  have hu_bdd : ∀ n, ‖u_seq n‖ ≤ R_m := fun n ↦ by
    by_contra hgt; push Not at hgt
    have hge := hR_m (u_seq n) hgt.le
    have hlt := hu_seq n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    linarith
  obtain ⟨u₀, φ, hφ, hw⟩ := WeightedFractionalMusielakSobolev.exists_subseq_weak_tendsto
    h.hg_lo h.hg_le h.hasUniformScalingBounds_univ
    (hasUniformScalingBounds_weightedDiag h hV.1) ⟨R_m, hu_bdd⟩
  let v_seq : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V :=
    fun k ↦ u_seq (φ k)
  let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp
  have hFb_lim := tendsto_reaction_modular_diff h hs_hi hbf ha1 hV hexp b
    ⟨R_m, fun k ↦ hu_bdd (φ k)⟩ hw
  let Λ_JV : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ] ℝ :=
    ((musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u₀)).comp
          (weightedDiffQuotDensityCLM a V)) +
      ((musielakModularFDeriv hdV h.hg_lo h.hg_le
        (hasUniformSimonenkoBounds_weightedDiag h hV.1) (weightedDiagDensityCLM a V u₀)).comp
          (weightedDiagDensityCLM a V))
  have hΛ_lim : Tendsto (fun k ↦ Λ_JV (v_seq k - u₀)) atTop (𝓝 0) := by
    have hcont : Continuous (fun w : WeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) ↦
        (topDualPairing ℝ
          (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V)).flip w Λ_JV) :=
      WeakBilin.eval_continuous _ Λ_JV
    have h1 : Tendsto (fun k ↦ Λ_JV (v_seq k)) atTop (𝓝 (Λ_JV u₀)) :=
      (hcont.tendsto (toWeakSpace ℝ _ u₀)).comp hw
    simpa [map_sub, sub_self] using h1.sub_const (Λ_JV u₀)
  have hIu0_le : I u₀ ≤ c_inf := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hinv0 : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ.tendsto_atTop
    obtain ⟨K, ⟨hK_Λ, hK_Fb⟩, hK_inv⟩ := (((Metric.tendsto_nhds.1 hΛ_lim (ε / 3)
      (by positivity)).and
      (Metric.tendsto_nhds.1 hFb_lim (ε / 3) (by positivity))).and
      (hinv0.eventually (Iio_mem_nhds (show 0 < ε / 3 by positivity)))).exists
    rw [Real.dist_eq, sub_zero, abs_lt] at hK_Λ
    rw [Real.dist_eq, abs_lt] at hK_Fb
    have hsubg1 := musielakModularFDeriv_le_sub_musielakIntegral h.isGenNFunctionDensity_univ
      h.hg_lo h.hg_le h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u₀)
      (weightedDiffQuotDensityCLM a V (v_seq K))
    have hsubg2 := musielakModularFDeriv_le_sub_musielakIntegral hdV h.hg_lo h.hg_le
      (hasUniformSimonenkoBounds_weightedDiag h hV.1) (weightedDiagDensityCLM a V u₀)
      (weightedDiagDensityCLM a V (v_seq K))
    rw [← map_sub] at hsubg1 hsubg2
    have hIk := (energyFunctional_eq_modular_diff h hs_hi hbf ha1 hV.1 hexp b (v_seq K)).2
    have hIu0 := (energyFunctional_eq_modular_diff h hs_hi hbf ha1 hV.1 hexp b u₀).2
    have hΛ_val : Λ_JV (v_seq K - u₀) =
        musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
          h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u₀)
          (weightedDiffQuotDensityCLM a V (v_seq K - u₀)) +
        musielakModularFDeriv hdV h.hg_lo h.hg_le
          (hasUniformSimonenkoBounds_weightedDiag h hV.1) (weightedDiagDensityCLM a V u₀)
          (weightedDiagDensityCLM a V (v_seq K - u₀)) := rfl
    have hvk_lt : I (v_seq K) < c_inf + 1 / ((φ K : ℝ) + 1) := hu_seq (φ K)
    change I u₀ ≤ c_inf + ε
    dsimp only [I] at hvk_lt ⊢
    rw [hIu0]
    rw [hIk] at hvk_lt
    linarith [hK_Λ.1, hK_Fb.2, hK_inv]
  have his_min : IsMinOn I Set.univ u₀ := fun w _ ↦ hIu0_le.trans (ciInf_le hbdd_below w)
  have hsol_u0 : IsWeakSolution a V p b u₀ :=
    (fderiv_energyFunctional_eq_zero_iff h hs_hi hbf ha1 hV.1 hexp b u₀).1
      (his_min.isLocalMin Filter.univ_mem).fderiv_eq_zero
  obtain ⟨w_t, hw_t_lt⟩ := hv_neg
  have hIu0_lt0 : I u₀ < 0 := (his_min (mem_univ w_t)).trans_lt hw_t_lt
  have hI0_eq0 : I 0 = 0 := by
    have hae0 : (⇑(0 : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V))
        =ᵐ[volume] 0 := by
      simpa [Measure.restrict_univ] using WeightedFractionalMusielakSobolev.coeFn_zero
        (d := d) (s := s) (G := twoPointNFunctionOfDensity a) (V := V)
    dsimp only [I]
    rw [energyFunctional_def]
    have h1 : fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ
        ⇑(0 : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) = 0 := by
      rw [fracGagliardoIntegral_congr_ae s _ WeightedFractionalMusielakSobolev.coeFn_zero,
        fracGagliardoIntegral_def, fracDiffQuot_zero, musielakIntegral_def]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [Pi.zero_apply, norm_zero, (h.isGenNFunction_univ.isNFunction z).map_zero])
    have h2 : ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x
        ‖(0 : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) x‖ ∂volume =
        0 := integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, norm_zero,
            (h.isGenNFunction_univ.diagTrace.isNFunction x).map_zero, mul_zero])
    have h3 : ∫ x, (p x)⁻¹ * b x *
        |(0 : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) x| ^ p x
        ∂volume = 0 := integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, abs_zero,
            Real.zero_rpow (zero_lt_one.trans (hexp.hp_gt_one x)).ne', mul_zero])
    rw [h1, h2, h3, add_zero, sub_zero]
  have hu0_ne0 : u₀ ≠ 0 := fun h0 ↦ by rw [h0, hI0_eq0] at hIu0_lt0; exact lt_irrefl 0 hIu0_lt0
  exact ⟨u₀, hu0_ne0, hIu0_lt0, his_min, hsol_u0⟩

/-- `Theorem 1.6` (`main.tex:396-398`, proved at `main.tex:1305-1315`): under `(g_1)-(g_5)`,
`(\mathcal{B}_f)`, `(A_1)`, `s * g^+ < d`, `(V_1)-(V_2)`, `AssumesProblemExponents`, and the
minimal variational test-function condition `AssumesWeightBVar` (`(B)` plus a test function
`v ∈ \mathbb{E}` with `b ≥ 0` a.e. on `{v ≠ 0}` and `∫ (b(x)/p(x)) |v(x)|^{p(x)} dx > 0`),
Problem `(\mathcal{P})` admits a nontrivial weak solution `u₀ ∈ \mathbb{E} \setminus \{0\}`
attaining the negative global minimum of `energyFunctional`. -/
theorem thm_weak_solution_exists {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (hb_var : AssumesWeightBVar s a V p b) :
    ∃ u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      u₀ ≠ 0 ∧
      energyFunctional a V p b u₀ < 0 ∧
      IsMinOn (energyFunctional a V p b) Set.univ u₀ ∧
      IsWeakSolution a V p b u₀ := by
  obtain ⟨v_test, hv_nonneg, hK_pos_gt0⟩ := hb_var
  let K_pos : ℝ := ∫ x, (p x)⁻¹ * b x * |v_test x| ^ p x ∂volume
  have hFb_v_int := energyFunctional_b_integrable h hs_hi hbf ha1 hV.1 hexp b v_test
  have hae_nonneg_v : ∀ᵐ x ∂volume, 0 ≤ (p x)⁻¹ * b x * |v_test x| ^ p x := by
    filter_upwards [hv_nonneg] with x hxb
    by_cases hvx : v_test x = 0
    · rw [hvx, abs_zero, Real.zero_rpow (zero_lt_one.trans (hexp.hp_gt_one x)).ne', mul_zero]
    · exact mul_nonneg (mul_nonneg (inv_nonneg.2 (zero_lt_one.trans (hexp.hp_gt_one x)).le)
        (hxb hvx)) (Real.rpow_nonneg (abs_nonneg _) _)
  let A_mod : ℝ := fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ v_test +
    ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖ ∂volume
  have hA_mod_nn : 0 ≤ A_mod := add_nonneg
    (fracGagliardoIntegral_nonneg s h.isGenNFunction_univ _ _)
    (integral_nonneg fun x ↦ mul_nonneg (hV.1.pos x).le
      (h.isGenNFunction_univ.diagTrace.isNFunction x |>.nonneg _))
  have hgap : 0 < gMinus - pPlus := sub_pos.2 hexp.hp_lt_g
  let t₀ : ℝ := min (1 / 2) ((K_pos / (2 * (A_mod + 1))) ^ (1 / (gMinus - pPlus)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ht₀_le1 : t₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let w_t : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V := t₀ • v_test
  have hJG_scale : fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ ⇑w_t ≤
      t₀ ^ gMinus *
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ ⇑v_test := by
    have hsm : ⇑w_t =ᵐ[volume.restrict Set.univ] t₀ • ⇑v_test :=
      WeightedFractionalMusielakSobolev.coeFn_smul t₀ v_test
    rw [fracGagliardoIntegral_congr_ae s _ hsm, fracGagliardoIntegral_def,
      fracDiffQuot_const_smul, musielakIntegral_def, fracGagliardoIntegral_def,
      musielakIntegral_def, ← integral_const_mul]
    have hi_dq := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ
      h.hasUniformScalingBounds_univ v_test.memGenMusielakOrlicz_fracDiffQuot
    have hi_t := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ
      h.hasUniformScalingBounds_univ w_t.memGenMusielakOrlicz_fracDiffQuot
    have hae_dq := fracDiffQuot_congr_ae s hsm
    have hi_t' : Integrable (fun z ↦ uncurryTwoPoint (twoPointNFunctionOfDensity a) z
        ‖(t₀ • fracDiffQuot s v_test) z‖) (fracGagliardoMeasure d Set.univ) :=
      hi_t.congr (hae_dq.mono fun z hz ↦ by dsimp only; rw [hz, fracDiffQuot_const_smul])
    refine integral_mono hi_t' (hi_dq.const_mul _) fun z ↦ ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, Real.norm_of_nonneg ht₀_pos.le, mul_comm t₀]
    have hsc := (hasScalingBounds_iff.1 (h.hasUniformScalingBounds_univ z (mem_univ z))
      ‖fracDiffQuot s v_test z‖ (norm_nonneg _) t₀ ht₀_pos.le).2
    rwa [simonenkoUpper_of_le_one h.hg_pos h.hg_le ht₀_pos.le ht₀_le1] at hsc
  have hJV_scale : ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖w_t x‖ ∂volume ≤
      t₀ ^ gMinus * ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖ ∂volume := by
    have hsm : ⇑w_t =ᵐ[volume] t₀ • ⇑v_test :=
      (ae_imp_of_ae_restrict
        (WeightedFractionalMusielakSobolev.coeFn_smul t₀ v_test)).mono fun x hx ↦ hx (mem_univ x)
    have hi_V : Integrable (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖)
        volume := by
      have hi := integrable_of_memGenMusielakOrlicz
        (isGenNFunction_weightedDiagNFunction h.isGenNFunction_univ hV.1)
        (hasUniformScalingBounds_weightedDiag h hV.1)
        (MusielakOrliczSpace.memGenMusielakOrlicz v_test.toWeightedOrlicz)
      simpa [Measure.restrict_univ, weightedDiagNFunction_apply,
        WeightedFractionalMusielakSobolev.coeFn_def] using hi
    have hi_Vt : Integrable
        (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖w_t x‖) volume := by
      have hi := integrable_of_memGenMusielakOrlicz
        (isGenNFunction_weightedDiagNFunction h.isGenNFunction_univ hV.1)
        (hasUniformScalingBounds_weightedDiag h hV.1)
        (MusielakOrliczSpace.memGenMusielakOrlicz w_t.toWeightedOrlicz)
      simpa [Measure.restrict_univ, weightedDiagNFunction_apply,
        WeightedFractionalMusielakSobolev.coeFn_def] using hi
    rw [← integral_const_mul]
    refine integral_mono_ae hi_Vt (hi_V.const_mul _) (hsm.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg ht₀_pos.le,
      mul_comm t₀]
    have hsc := (hasScalingBounds_iff.1
      (h.hasUniformScalingBounds_univ.diagTrace_univ x (mem_univ x))
      ‖v_test x‖ (norm_nonneg _) t₀ ht₀_pos.le).2
    rw [simonenkoUpper_of_le_one h.hg_pos h.hg_le ht₀_pos.le ht₀_le1] at hsc
    calc V x * diagTrace (twoPointNFunctionOfDensity a) x (‖v_test x‖ * t₀)
        ≤ V x * (t₀ ^ gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖) :=
          mul_le_mul_of_nonneg_left hsc (hV.1.pos x).le
      _ = t₀ ^ gMinus * (V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖) := by ring
  have hFb_scale : t₀ ^ pPlus * K_pos ≤
      ∫ x, (p x)⁻¹ * b x * |w_t x| ^ p x ∂volume := by
    have hsm : ⇑w_t =ᵐ[volume] t₀ • ⇑v_test :=
      (ae_imp_of_ae_restrict
        (WeightedFractionalMusielakSobolev.coeFn_smul t₀ v_test)).mono fun x hx ↦ hx (mem_univ x)
    have hi_t := energyFunctional_b_integrable h hs_hi hbf ha1 hV.1 hexp b w_t
    rw [show K_pos = ∫ x, (p x)⁻¹ * b x * |v_test x| ^ p x ∂volume from rfl, ← integral_const_mul]
    refine integral_mono_ae (hFb_v_int.const_mul _) hi_t ?_
    filter_upwards [hsm, hae_nonneg_v] with x hx hnn
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht₀_pos,
      Real.mul_rpow ht₀_pos.le (abs_nonneg _)]
    have hrp : t₀ ^ pPlus ≤ t₀ ^ p x :=
      Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_le1 (hexp.hp_bd x).2
    calc t₀ ^ pPlus * ((p x)⁻¹ * b x * |v_test x| ^ p x)
        ≤ t₀ ^ p x * ((p x)⁻¹ * b x * |v_test x| ^ p x) :=
          mul_le_mul_of_nonneg_right hrp hnn
      _ = (p x)⁻¹ * b x * (t₀ ^ p x * |v_test x| ^ p x) := by ring
  have hIt₀_lt : energyFunctional a V p b w_t < 0 := by
    have ht_pow : t₀ ^ (gMinus - pPlus) ≤ K_pos / (2 * (A_mod + 1)) := by
      have hr := Real.rpow_le_rpow ht₀_pos.le (min_le_right _ _) hgap.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one] at hr
    have hmul_le : A_mod * t₀ ^ (gMinus - pPlus) ≤ K_pos / 2 := by
      calc A_mod * t₀ ^ (gMinus - pPlus)
          ≤ (A_mod + 1) * (K_pos / (2 * (A_mod + 1))) :=
            mul_le_mul (by linarith) ht_pow (Real.rpow_nonneg ht₀_pos.le _) (by positivity)
        _ = K_pos / 2 := by
            have hden : A_mod + 1 ≠ 0 := (by positivity : 0 < A_mod + 1).ne'
            field_simp [hden]
    have hsplit_t : t₀ ^ gMinus = t₀ ^ pPlus * t₀ ^ (gMinus - pPlus) := by
      rw [← Real.rpow_add ht₀_pos]; ring_nf
    have ht_p_pos : 0 < t₀ ^ pPlus := Real.rpow_pos_of_pos ht₀_pos _
    have hstrict : A_mod * t₀ ^ gMinus - t₀ ^ pPlus * K_pos < 0 := by
      rw [hsplit_t]
      calc A_mod * (t₀ ^ pPlus * t₀ ^ (gMinus - pPlus)) - t₀ ^ pPlus * K_pos
          = t₀ ^ pPlus * (A_mod * t₀ ^ (gMinus - pPlus) - K_pos) := by ring
        _ < t₀ ^ pPlus * 0 := mul_lt_mul_of_pos_left (by linarith) ht_p_pos
        _ = 0 := mul_zero _
    dsimp only [A_mod] at hJG_scale hJV_scale hFb_scale hstrict ⊢
    rw [energyFunctional_def]
    linarith [add_mul (fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ ⇑v_test)
      (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖ ∂volume) (t₀ ^ gMinus),
      mul_comm (t₀ ^ gMinus)
        (fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ ⇑v_test),
      mul_comm (t₀ ^ gMinus)
        (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖v_test x‖ ∂volume)]
  exact thm_weak_solution_exists_of_neg_energy h hs_hi hbf ha1 hV hexp b ⟨w_t, hIt₀_lt⟩

/-- Local ball-positivity specialization of `thm_weak_solution_exists` (`AssumesWeightBPos`). -/
theorem thm_weak_solution_exists_of_weightBPos {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (hb_pos : AssumesWeightBPos V δ b) :
    ∃ u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      u₀ ≠ 0 ∧
      energyFunctional a V p b u₀ < 0 ∧
      IsMinOn (energyFunctional a V p b) Set.univ u₀ ∧
      IsWeakSolution a V p b u₀ :=
  thm_weak_solution_exists h hs_hi hbf ha1 hV hexp b
    (assumesWeightBVar_of_weightBPos h hs_hi hbf ha1 hV.1 hexp hb_pos)

/-- Intended-domain joint non-vacuity check for `thm_weak_solution_exists` (`Theorem 1.6`):
concrete choice `d = 2`, `s = 1 / 2`, `g ≡ 3` (`g_* = 6`), `p ≡ 2`, `δ ≡ 3 / 2` (`δ p = 3 < 6`,
`δ' = 3`), coercive potential `V(x) = 1 + ‖x‖^2`, and indicator weight `b = 1_{B_1(0)}` satisfying
all hypotheses simultaneously and admitting a nontrivial weak solution. -/
theorem thmv_nonvacuous :
    let a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun _ _ t ↦ t ^ ((3 : ℝ) - 2)
    let G := twoPointNFunctionOfDensity a
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3 / 2
    AssumesG14 2 (1 / 2) Set.univ a 3 3 ∧
      ((1 / 2 : ℝ) * 3 < (2 : ℝ)) ∧
      AssumesBf Set.univ G (1 / 3) (1 / 3) ∧
      TwoPointA1 2 Set.univ G 1 ∧
      AssumesV12 V 1 ∧
      AssumesProblemExponents (d := 2) (1 / 2) 3 3 p δ 2 2 (3 / 2) (3 / 2) ∧
      ∃ (_ : Fact (IsGenNFunction (uncurryTwoPoint G)))
        (_ : Fact (IsGenNFunction (weightedDiagNFunction V G)))
        (_ : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x)))
        (_ : Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ))))
        (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume),
        AssumesWeightBPos V δ b ∧
        ∃ u₀ : WeightedFractionalMusielakSobolev 2 (1 / 2) G V,
          u₀ ≠ 0 ∧ IsWeakSolution a V p b u₀ := by
  intro a G V p δ
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, G x y t = |t| ^ (3 : ℝ) / 3 :=
    fun _ _ t ↦ nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3) t
  have h14 : AssumesG14 2 (1 / 2) Set.univ a 3 3 := {
    hd2 := le_rfl
    hs0 := by norm_num
    hs1 := by norm_num
    hg_lo := by norm_num
    hg_le := le_rfl
    hs_lo := by norm_num
    hg_crit := by norm_num [fracSobolevConjugateExp_def]
    ha_meas := fun _ _ ↦ measurable_const
    ha_on := fun x _ y _ ↦ by
      refine ⟨isNFunctionDensity_rpow_sub_two (by norm_num), fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_,
        hasSimonenkoBounds_rpow_sub_two (by norm_num)⟩
      dsimp only [a]
      rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      exact mul_lt_mul' hlt.le hlt hs₁.out.le hs₂.out }
  have hbf : AssumesBf Set.univ G (1 / 3) (1 / 3) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq]; norm_num
  have ha1 : TwoPointA1 2 Set.univ G 1 := by
    have hfun : G = fun _ _ t ↦ |t| ^ (3 : ℝ) / 3 := by ext x y t; exact hG_eq x y t
    rw [hfun]; exact twoPointA1_const 2 Set.univ _
  have hV₁ : AssumesV1 V 1 :=
    ⟨(continuous_const.add (continuous_norm.pow 2)).measurable, zero_lt_one,
      fun x ↦ by dsimp [V]; linarith [sq_nonneg ‖x‖]⟩
  have hV₂ : AssumesV2 V := fun L hL ↦ by
    have hsub : {x : EuclideanSpace ℝ (Fin 2) | V x < L} ⊆ Metric.ball 0 (L + 1) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : 1 + ‖x‖ ^ 2 < L := hx
      nlinarith [norm_nonneg x]
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hV12 : AssumesV12 V 1 := ⟨hV₁, hV₂⟩
  have hexp : AssumesProblemExponents (d := 2) (1 / 2) 3 3 p δ 2 2 (3 / 2) (3 / 2) := {
    hp_meas := measurable_const
    hδ_meas := measurable_const
    hp_lo := by norm_num
    hp_le := le_rfl
    hp_lt_g := by norm_num
    hδ_lo := by norm_num
    hδ_le := le_rfl
    hg_le_δp := by norm_num
    hδp_le_crit := by norm_num [fracSobolevConjugateExp_def]
    hp_bd := fun _ ↦ ⟨le_rfl, le_rfl⟩
    hδ_bd := fun _ ↦ ⟨le_rfl, le_rfl⟩ }
  have hG_f : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨h14.isGenNFunction_univ⟩
  have hVG_f : Fact (IsGenNFunction (weightedDiagNFunction V G)) :=
    ⟨isGenNFunction_weightedDiagNFunction h14.isGenNFunction_univ hV₁⟩
  have hq_f : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x)) :=
    ⟨hexp.density_q.1.isGenNFunction⟩
  have hc_f : Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ))) :=
    ⟨hexp.density_conj.1.isGenNFunction⟩
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB₁_fin : volume B₁ ≠ ∞ := measure_closedBall_lt_top.ne
  let b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume :=
    MusielakOrliczSpace.indicatorConstOfBdd isClosed_closedBall.measurableSet hB₁_fin (1 : ℝ)
      ⟨1, fun x _ ↦ by
        rw [varPowerNFunction_apply (conjExpVar δ) (hexp.conjExpVar_gt_one x), conjExpVar_apply,
          norm_one]
        dsimp [δ]; norm_num⟩
  have hb_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd
    (Φ := varPowerNFunction (conjExpVar δ)) isClosed_closedBall.measurableSet hB₁_fin (1 : ℝ)
    ⟨1, fun x _ ↦ by
      rw [varPowerNFunction_apply (conjExpVar δ) (hexp.conjExpVar_gt_one x), conjExpVar_apply,
        norm_one]
      dsimp [δ]; norm_num⟩
  have hb_pos : AssumesWeightBPos V δ b :=
    ⟨0, 1, 1, zero_lt_one, zero_lt_one,
      (continuous_const.add (continuous_norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1), by
      filter_upwards [ae_restrict_of_ae hb_coe, ae_restrict_mem isClosed_closedBall.measurableSet]
        with x hx hxB
      rw [hx, Set.indicator_of_mem hxB]⟩
  obtain ⟨u₀, hu₀_ne, _, _, hsol⟩ :=
    thm_weak_solution_exists_of_weightBPos h14 (by norm_num) hbf ha1 hV12 hexp b hb_pos
  exact ⟨h14, by norm_num, hbf, ha1, hV12, hexp, hG_f, hVG_f, hq_f, hc_f, b, hb_pos,
    u₀, hu₀_ne, hsol⟩

end
end
end Papers.arxiv_2302_09073
