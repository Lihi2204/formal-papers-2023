module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.TreContinuity

import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Injectivity of the Twist Defect and Physical-Constraint Signature (Theorem 3)

This module formalizes Proposition 4 and Theorem 3 of
G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, and D. Sugny, *Signatures of physical
constraints in rotating rigid bodies* (`arXiv:2302.01758v1`):

* The domain `treDomain a b` on which the TRE curve $\mathcal{C}_{a,b}$ is defined as the graph
  $c \mapsto \varepsilon(c)$ (`treDefect a b`), and continuity of `treDefect a b` on $(-b, 0]$.
* **Proposition 4**: non-injectivity of $c \mapsto \varepsilon(c)$ if and
  only if there exists $c^* \in (-b, 0)$ with $(c^*, \pi/2) \in \mathcal{C}_{a,b}$
  (`not_injOn_treDefect_iff`).
* **Theorem 3**: injectivity of $c \mapsto \varepsilon(c)$ if and only if
  $\mathcal{I}(a,b) \ge 1$, i.e., if and only if the rigid body is physical
  (`injOn_treDefect_iff_one_le_geometricConstI`,
  `RigidBodyMoments.injOn_treDefect_iff_isPhysical`).

## Main declarations

* `Papers.arxiv_2302_01758.treDomain`: energy domain
  $\{c \mid \exists \varepsilon, (c, \varepsilon) \in \mathcal{C}_{a,b}\}$.
* `Papers.arxiv_2302_01758.not_injOn_treDefect_iff`: Proposition 4.
* `Papers.arxiv_2302_01758.injOn_treDefect_iff_one_le_geometricConstI`,
  `Papers.arxiv_2302_01758.RigidBodyMoments.injOn_treDefect_iff_isPhysical`: Theorem 3.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 5
  (`\label{sec:TRE}`, lines 331–334) and Section 6 (`\label{sub.phy}`, lines 526–573).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology


private lemma intervalIntegrable_algIntegrand_Icc {a b d v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv0 : 0 < v) (hv1 : v < 1) (hdv : 0 < d + b * v) :
    IntervalIntegrable (algIntegrand a b d) volume v 1 := by
  have hker0 : IntervalIntegrable (fun x ↦ 1 / √((x - 0) * (1 - x))) volume 0 1 :=
    TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub
  have hker : IntervalIntegrable (fun x ↦ 1 / √((x - 0) * (1 - x))) volume v 1 :=
    hker0.mono_set (by
      rw [uIcc_of_le hv1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hv0.le)
  have hcont : ContinuousOn (fun x ↦ (1 - b * x) / √((a + b * x) * (d + b * x)))
      (Icc v 1) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
    have hx0 : 0 < x := hv0.trans_le hx.1
    have hdx : 0 < d + b * x := by nlinarith [hx.1]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hmul := hker.continuousOn_mul (by rwa [uIcc_of_le hv1.le])
  refine hmul.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_)
  rw [uIoc_of_le hv1.le] at hx
  dsimp only
  rw [algIntegrand_def]
  have hx0 : 0 ≤ x := (hv0.trans hx.1).le
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hax : 0 ≤ a + b * x := by positivity
  have hdx : 0 ≤ d + b * x := by nlinarith [hx.1]
  have h1 : √(x * (1 - x) * (a + b * x) * (d + b * x)) =
      √((a + b * x) * (d + b * x)) * √((x - 0) * (1 - x)) := by
    have hfac : x * (1 - x) * (a + b * x) * (d + b * x) =
        ((a + b * x) * (d + b * x)) * ((x - 0) * (1 - x)) := by ring
    rw [hfac, Real.sqrt_mul (mul_nonneg hax hdx)]
  rw [h1, mul_one_div, div_div]

private lemma geometricConstI_lt_one_of_half_pi {a b cstar : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hcstar : cstar ∈ Ioo (-b) 0) (htre : inTreCurve a b cstar (π / 2)) :
    geometricConstI a b < 1 := by
  obtain ⟨_, _, n, _, htime⟩ := (inTreCurve_of_neg hcstar.2).1 htre
  rw [treTrajectoryTime_def, halfTreIntegral_def, sub_self,
    intervalIntegral.integral_same, mul_zero, mul_zero, add_zero] at htime
  have hF_pos := incompleteEllipticF_osc_pos ha hb0 hb1 hcstar.1 hcstar.2
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    simp at htime
  set ustar := -cstar / b
  have hustar0 : 0 < ustar := div_pos (neg_pos.2 hcstar.2) hb0
  have hustar1 : ustar < 1 := by
    rw [div_lt_one hb0]
    linarith [hcstar.1]
  have hcstar_eq : cstar = -b * ustar := by
    unfold ustar
    have hb_ne : b ≠ 0 := hb0.ne'
    field_simp
  have hF_ustar : incompleteEllipticF a b (-b * ustar) ustar = π / (n : ℝ) := by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
    rw [← hcstar_eq, eq_div_iff hn_pos.ne']
    linarith
  have hanti := strictAntiOn_diagEllipticF ha hb0 hb1
  have hlt1 := hanti ⟨hustar0, hustar1.le⟩ ⟨zero_lt_one, le_rfl⟩ hustar1
  rw [diagEllipticF_def, ite_eq_left rfl, diagEllipticF_def,
    ite_eq_right hustar1.ne, hF_ustar] at hlt1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn1
  have hpi_le : π / (n : ℝ) ≤ π := div_le_self Real.pi_pos.le hn_ge1
  have hpi : 0 < π := Real.pi_pos
  nlinarith

private lemma strictAnti_of_incompleteEllipticF_lt {a b d₁ d₂ v₁ v₂ : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (_ : -b < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ ≤ 0)
    (hv₁_lo : -d₁ / b < v₁) (hv₁_hi : v₁ < 1) (hv₂_lo : -d₂ / b ≤ v₂) (hv₂_hi : v₂ < 1)
    (hF_lt : incompleteEllipticF a b d₁ v₁ < incompleteEllipticF a b d₂ v₂) :
    v₂ < v₁ := by
  by_contra hv_le
  push Not at hv_le
  have hv₁_pos : 0 < v₁ := (div_pos (neg_pos.2 (hd₁₂.trans_le hd₂)) hb0).trans hv₁_lo
  have hv₂_pos : 0 < v₂ := hv₁_pos.trans_le hv_le
  have hint₁ : IntervalIntegrable (algIntegrand a b d₁) volume v₁ 1 :=
    intervalIntegrable_algIntegrand_Icc ha hb0 hv₁_pos hv₁_hi
      (by rw [div_lt_iff₀ hb0] at hv₁_lo; linarith only [hv₁_lo])
  have hint₂ : IntervalIntegrable (algIntegrand a b d₂) volume v₂ 1 := by
    have hnn2 : 0 ≤ d₂ + b * v₂ := by rw [div_le_iff₀ hb0] at hv₂_lo; linarith only [hv₂_lo]
    rcases eq_or_lt_of_le hnn2 with hzero | hpos
    · have hd₂_eq : d₂ = -b * v₂ := by linarith only [hzero]
      rw [hd₂_eq]
      exact intervalIntegrable_algIntegrand_diag ha hb0 hv₂_pos hv₂_hi
    · exact intervalIntegrable_algIntegrand_Icc ha hb0 hv₂_pos hv₂_hi hpos
  have hint₁_sub : IntervalIntegrable (algIntegrand a b d₁) volume v₂ 1 :=
    hint₁.mono_set (by
      rw [uIcc_of_le hv₂_hi.le, uIcc_of_le hv₁_hi.le]
      exact Icc_subset_Icc_left hv_le)
  have hint₁_low : IntervalIntegrable (algIntegrand a b d₁) volume v₁ v₂ :=
    hint₁.mono_set (by
      rw [uIcc_of_le hv_le, uIcc_of_le hv₁_hi.le]
      exact Icc_subset_Icc_right hv₂_hi.le)
  have hsp := intervalIntegral.integral_add_adjacent_intervals hint₁_low hint₁_sub
  have hnn_low : 0 ≤ ∫ x in v₁..v₂, algIntegrand a b d₁ x := by
    refine intervalIntegral.integral_nonneg hv_le fun x hx ↦ ?_
    rw [algIntegrand_def]
    have hx0 : 0 < x := hv₁_pos.trans_le hx.1
    have h1x : 0 ≤ 1 - x := by linarith only [hx.2, hv₂_hi]
    have hnum : 0 ≤ 1 - b * x := by nlinarith only [hb0, hb1, hx.2, hv₂_hi]
    have hcb_x : 0 ≤ d₁ + b * x := by
      rw [div_lt_iff₀ hb0] at hv₁_lo
      nlinarith only [hb0, hv₁_lo, hx.1]
    positivity
  have hmono_sub : ∫ x in v₂..1, algIntegrand a b d₂ x ≤
      ∫ x in v₂..1, algIntegrand a b d₁ x := by
    refine intervalIntegral.integral_mono_on hv₂_hi.le hint₂ hint₁_sub fun x hx ↦ ?_
    rw [algIntegrand_def, algIntegrand_def]
    have hx0 : 0 < x := hv₂_pos.trans_le hx.1
    have hnum : 0 ≤ 1 - b * x := by nlinarith only [hb0, hb1, hx.2]
    have hcb1 : 0 < d₁ + b * x := by
      rw [div_lt_iff₀ hb0] at hv₁_lo
      have : v₁ ≤ x := hv_le.trans hx.1
      nlinarith only [hb0, hv₁_lo, this]
    by_cases hEq : x = 1
    · rw [hEq]; norm_num
    · have h1x : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hEq)
      refine div_le_div_of_nonneg_left hnum (by positivity) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left (by linarith only [hd₁₂]) (by positivity)
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0,
    incompleteEllipticF_eq_integral_algIntegrand ha hb0] at hF_lt
  linarith only [hF_lt, hsp, hnn_low, hmono_sub]

private lemma strictAntiOn_treDefect_of_no_half_pi {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1)
    (hno : ¬ ∃ cstar ∈ Ioo (-b) 0, inTreCurve a b cstar (π / 2)) :
    StrictAntiOn (treDefect a b) (treDomain a b) := by
  have hI1 : 1 ≤ geometricConstI a b := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c₁, ε₁, cstar, _, hS₁, hcstar_mem, htre_star⟩ :=
      (exists_half_pi_crossing_iff ha hb0 hb1).2 hlt
    refine hno ⟨cstar, ⟨?_, ?_⟩, htre_star⟩
    · split_ifs at hcstar_mem with hI23
      · have hspec2 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 2) (by norm_num)
          (by norm_num; exact hI23)
        exact hspec2.1.1.trans hcstar_mem.1
      · exact hcstar_mem.1
    · rw [inBoundaryS_def] at hS₁
      exact hcstar_mem.2.trans_le (by nlinarith only [hb0, sq_nonneg (sin ε₁), hS₁])
  · intro c₁ hc₁ c₂ hc₂ hlt
    have htre₁ := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1 hc₁
    have htre₂ := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1 hc₂
    set ε₁ := treDefect a b c₁
    set ε₂ := treDefect a b c₂
    by_cases hI2 : 2 ≤ geometricConstI a b
    · have hbranch0 : ∀ c ε, inTreCurve a b c ε →
          ε ∈ Ico 0 (π / 2) ∧ -b * sin ε ^ 2 ≤ c ∧ 2 * halfTreIntegral a b c ε = 2 * π := by
        intro c ε htre
        by_cases hc0 : 0 ≤ c
        · obtain ⟨_, hε_mem, heq⟩ := (inTreCurve_of_nonneg hc0).1 htre
          exact ⟨hε_mem, by nlinarith [sq_nonneg (sin ε)], heq⟩
        · push Not at hc0
          obtain ⟨hc_mem, hε_mem, n, hbr, htime⟩ := (inTreCurve_of_neg hc0).1 htre
          set u := -c / b
          have hu0 : 0 < u := div_pos (neg_pos.2 hc0) hb0
          have hu1 : u < 1 := by rw [div_lt_one hb0]; linarith [hc_mem.1]
          have hc_eq : c = -b * u := by
            unfold u; have hb_ne : b ≠ 0 := hb0.ne'; field_simp
          have hF_gt : 2 * π < incompleteEllipticF a b c (-c / b) := by
            have hd := strictAntiOn_diagEllipticF ha hb0 hb1
              ⟨hu0, hu1.le⟩ ⟨zero_lt_one, le_rfl⟩ hu1
            rw [diagEllipticF_def, ite_eq_left rfl, diagEllipticF_def,
              ite_eq_right hu1.ne, ← hc_eq] at hd
            have hpi : 0 < π := Real.pi_pos
            nlinarith
          have hn0 : n = 0 := by
            by_contra hne
            obtain ⟨hlo, _⟩ := (treBranchCondition_of_ne_zero hne).1 hbr
            have hpos : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hne)
            nlinarith
          subst hn0
          rw [treTrajectoryTime_zero] at htime
          have hlt_pi2 : ε < π / 2 := by
            by_contra hge
            push Not at hge
            have hle_zero : halfTreIntegral a b c ε ≤ 0 := by
              rw [halfTreIntegral_def, intervalIntegral.integral_symm]
              refine neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun ψ hψ ↦ ?_)
              rw [trigIntegrand_def]
              have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
              have hab : 0 < a + b * cos ψ ^ 2 := by positivity
              have hcb : 0 ≤ c + b * cos ψ ^ 2 := by
                have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc_mem.2
                have hcos_ge : cos (π / 2 - oscTurningAngle b c) ^ 2 ≤ cos ψ ^ 2 := by
                  rw [← Real.cos_neg ψ]
                  have hc1 : cos (π / 2 - oscTurningAngle b c) ≤ cos (-ψ) :=
                    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.2])
                      (by linarith [hturn.1, Real.pi_pos]) (by linarith [hψ.1, hε_mem.2])
                  have hc0 : 0 ≤ cos (π / 2 - oscTurningAngle b c) :=
                    cos_nonneg_of_mem_Icc
                    ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                  nlinarith
                rw [cos_sq_oscTurningAngle_sub hb0 hc_mem.1 hc_mem.2] at hcos_ge
                have hb_ne : b ≠ 0 := hb0.ne'
                have hmul : b * (-c / b) = -c := by field_simp
                nlinarith
              positivity
            linarith [Real.pi_pos]
          have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc_mem.2
          have hsin_le : sin (oscTurningAngle b c) ^ 2 ≤ sin ε ^ 2 :=
            sin_sq_strictMonoOn_Icc.monotoneOn ⟨hturn.1.le, hturn.2.le⟩
              ⟨hturn.1.le.trans hε_mem.1, hlt_pi2.le⟩ hε_mem.1
          rw [sin_sq_oscTurningAngle hb0 hc_mem.1 hc_mem.2] at hsin_le
          have hcb_lo : -b * sin ε ^ 2 ≤ c := by rw [div_le_iff₀ hb0] at hsin_le; linarith
          exact ⟨⟨hturn.1.le.trans hε_mem.1, hlt_pi2⟩, hcb_lo, htime⟩
      obtain ⟨hε₁, hcb₁, heq₁⟩ := hbranch0 c₁ ε₁ htre₁
      obtain ⟨hε₂, hcb₂, heq₂⟩ := hbranch0 c₂ ε₂ htre₂
      exact firstImplicit_strictAnti ha hb0 hb1 hε₁ hε₂ hcb₁ hcb₂ heq₁ heq₂ hlt
    · push Not at hI2
      have hI_k1 : geometricConstI a b < 2 / (2 * ((1 : ℕ) : ℝ) - 1) := by norm_num; exact hI2
      have hspec1 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 1) le_rfl hI_k1
      set cb := (boundaryIntersectionPoint a b 1).1
      set εb := (boundaryIntersectionPoint a b 1).2
      obtain ⟨u₀, hu₀, _⟩ := exists_unique_boundaryIntersection_param ha hb0 hb1 le_rfl hI_k1
      set u₁ := Classical.epsilon fun u ↦
        u ∈ Ioo (0 : ℝ) 1 ∧
          incompleteEllipticF a b (-b * u) u = 2 * π / (2 * ((1 : ℕ) : ℝ) - 1)
      have hu₁ := Classical.epsilon_spec (p := fun u ↦
        u ∈ Ioo (0 : ℝ) 1 ∧
          incompleteEllipticF a b (-b * u) u = 2 * π / (2 * ((1 : ℕ) : ℝ) - 1)) ⟨u₀, hu₀⟩
      have hFb : incompleteEllipticF a b cb (-cb / b) = 2 * π := by
        have hcb_val : cb = -b * u₁ := by unfold cb; rw [boundaryIntersectionPoint_def]
        have hb_ne : b ≠ 0 := hb0.ne'
        have hdiv : -(-b * u₁) / b = u₁ := by field_simp
        rw [hcb_val, hdiv, hu₁.2]
        norm_num
      have hεb_lt_pi2 : εb < π / 2 := by
        have hεb_val : εb = arcsin √u₁ := by
          unfold εb
          rw [boundaryIntersectionPoint_def]
          dsimp only
          split_ifs with hodd
          · rfl
          · exact absurd odd_one hodd
        rw [hεb_val]
        have hsqrt_lt : √u₁ < 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt hu₁.1.1.le hu₁.1.2
        exact arcsin_lt_pi_div_two.2 hsqrt_lt
      have hεb_eq : εb = oscTurningAngle b cb := by
        have hS := hspec1.2.2
        rw [inBoundaryS_def] at hS
        have hturn := oscTurningAngle_mem_Ioo hb0 hspec1.1.1 hspec1.1.2
        have hεb_mem := inTreCurve_mem_Icc hb0 hspec1.2.1
        refine sin_sq_strictMonoOn_Icc.injOn ⟨hεb_mem.1, hεb_lt_pi2.le⟩
          ⟨hturn.1.le, hturn.2.le⟩ ?_
        rw [sin_sq_oscTurningAngle hb0 hspec1.1.1 hspec1.1.2, eq_div_iff hb0.ne']
        linarith
      have hge_cb : ∀ c ε, cb ≤ c → inTreCurve a b c ε →
          ε ∈ Ico 0 (π / 2) ∧ -b * sin ε ^ 2 ≤ c ∧ 2 * halfTreIntegral a b c ε = 2 * π := by
        intro c ε hc_ge htre
        by_cases hc0 : 0 ≤ c
        · obtain ⟨_, hε_mem, heq⟩ := (inTreCurve_of_nonneg hc0).1 htre
          exact ⟨hε_mem, by nlinarith [sq_nonneg (sin ε)], heq⟩
        · push Not at hc0
          obtain ⟨hc_mem, hε_mem, n, hbr, htime⟩ := (inTreCurve_of_neg hc0).1 htre
          have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc0
          rcases eq_or_lt_of_le hc_ge with rfl | hgt
          · have heq := treCurve_unique_of_mem_Icc ha hb0 hb1 htre hspec1.2.1
            subst heq
            change εb ∈ Ico 0 (π / 2) ∧ -b * sin εb ^ 2 ≤ cb ∧ 2 * halfTreIntegral a b cb εb = 2 * π
            rw [hεb_eq]
            refine ⟨⟨hturn.1.le, hturn.2⟩, ?_, ?_⟩
            · rw [sin_sq_oscTurningAngle hb0 hspec1.1.1 hspec1.1.2]
              have hb_ne : b ≠ 0 := hb0.ne'
              have hmul : -b * (-cb / b) = cb := by field_simp
              linarith
            · rw [halfTreIntegral_oscTurningAngle ha hb0 hspec1.1.1 hspec1.1.2, hFb]
          · have hF_gt : 2 * π < incompleteEllipticF a b c (-c / b) := by
              have hmono := strictMonoOn_oscOrbitPeriod ha hb0 hb1
                ⟨hspec1.1.1, hspec1.1.2⟩ ⟨hc_mem.1, hc0⟩ hgt
              rw [oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hspec1.1.1 hspec1.1.2,
                oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_mem.1 hc0] at hmono
              linarith
            have hn0 : n = 0 := by
              by_contra hne
              obtain ⟨hlo, _⟩ := (treBranchCondition_of_ne_zero hne).1 hbr
              have hpos : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hne)
              nlinarith
            subst hn0
            rw [treTrajectoryTime_zero] at htime
            have hlt_pi2 : ε < π / 2 := by
              by_contra hge
              push Not at hge
              have hle_zero : halfTreIntegral a b c ε ≤ 0 := by
                rw [halfTreIntegral_def, intervalIntegral.integral_symm]
                refine neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun ψ hψ ↦ ?_)
                rw [trigIntegrand_def]
                have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
                have hab : 0 < a + b * cos ψ ^ 2 := by positivity
                have hcb_nn : 0 ≤ c + b * cos ψ ^ 2 := by
                  have hcos_ge : cos (π / 2 - oscTurningAngle b c) ^ 2 ≤ cos ψ ^ 2 := by
                    rw [← Real.cos_neg ψ]
                    have hc1 : cos (π / 2 - oscTurningAngle b c) ≤ cos (-ψ) :=
                      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.2])
                        (by linarith [hturn.1, Real.pi_pos]) (by linarith [hψ.1, hε_mem.2])
                    have hc0 : 0 ≤ cos (π / 2 - oscTurningAngle b c) :=
                      cos_nonneg_of_mem_Icc
                      ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                    nlinarith
                  rw [cos_sq_oscTurningAngle_sub hb0 hc_mem.1 hc0] at hcos_ge
                  have hb_ne : b ≠ 0 := hb0.ne'
                  have hmul : b * (-c / b) = -c := by field_simp
                  nlinarith
                positivity
              linarith [Real.pi_pos]
            have hsin_le : sin (oscTurningAngle b c) ^ 2 ≤ sin ε ^ 2 :=
              sin_sq_strictMonoOn_Icc.monotoneOn ⟨hturn.1.le, hturn.2.le⟩
                ⟨hturn.1.le.trans hε_mem.1, hlt_pi2.le⟩ hε_mem.1
            rw [sin_sq_oscTurningAngle hb0 hc_mem.1 hc0] at hsin_le
            have hcb_lo : -b * sin ε ^ 2 ≤ c := by rw [div_le_iff₀ hb0] at hsin_le; linarith
            exact ⟨⟨hturn.1.le.trans hε_mem.1, hlt_pi2⟩, hcb_lo, htime⟩
      have hlt_cb : ∀ c ε, c < cb → inTreCurve a b c ε →
          ε ∈ Ioo (oscTurningAngle b c) (π / 2) ∧
            incompleteEllipticF a b c (sin ε ^ 2) =
              2 * incompleteEllipticF a b c (-c / b) - 2 * π := by
        intro c ε hc_lt htre
        have hc0 : c < 0 := hc_lt.trans hspec1.1.2
        obtain ⟨hc_mem, hε_mem, n, hbr, htime⟩ := (inTreCurve_of_neg hc0).1 htre
        set u := -c / b
        have hu0 : 0 < u := div_pos (neg_pos.2 hc0) hb0
        have hu1 : u < 1 := by rw [div_lt_one hb0]; linarith [hc_mem.1]
        have hc_eq : c = -b * u := by
          unfold u; have hb_ne : b ≠ 0 := hb0.ne'; field_simp
        have hF_gt_pi : π < incompleteEllipticF a b c (-c / b) := by
          have hd := strictAntiOn_diagEllipticF ha hb0 hb1
            ⟨hu0, hu1.le⟩ ⟨zero_lt_one, le_rfl⟩ hu1
          rw [diagEllipticF_def, ite_eq_left rfl, diagEllipticF_def,
            ite_eq_right hu1.ne, ← hc_eq] at hd
          have hpi : 0 < π := Real.pi_pos
          nlinarith
        have hF_lt_2pi : incompleteEllipticF a b c (-c / b) < 2 * π := by
          have hmono := strictMonoOn_oscOrbitPeriod ha hb0 hb1
            ⟨hc_mem.1, hc0⟩ ⟨hspec1.1.1, hspec1.1.2⟩ hc_lt
          rw [oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_mem.1 hc0,
            oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hspec1.1.1 hspec1.1.2,
            hFb] at hmono
          linarith
        have hn1 : n = 1 := by
          by_contra hne
          rcases eq_or_ne n 0 with rfl | hn0
          · have hlo := (treBranchCondition_zero a b c).1 hbr
            linarith
          · obtain ⟨hlo, _⟩ := (treBranchCondition_of_ne_zero hn0).1 hbr
            have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 (by omega)
            have hpi : 0 < π := Real.pi_pos
            nlinarith
        subst hn1
        rw [treTrajectoryTime_one] at htime
        have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc0
        have hε_gt_turn : oscTurningAngle b c < ε := by
          refine lt_of_le_of_ne hε_mem.1 ?_
          rintro rfl
          rw [halfTreIntegral_oscTurningAngle ha hb0 hc_mem.1 hc0] at htime
          linarith
        have hε_lt_pi2 : ε < π / 2 := by
          by_contra hge
          push Not at hge
          have hle_zero : halfTreIntegral a b c ε ≤ 0 := by
            rw [halfTreIntegral_def, intervalIntegral.integral_symm]
            refine neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun ψ hψ ↦ ?_)
            rw [trigIntegrand_def]
            have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
            have hab : 0 < a + b * cos ψ ^ 2 := by positivity
            have hcb_nn : 0 ≤ c + b * cos ψ ^ 2 := by
              have hcos_ge : cos (π / 2 - oscTurningAngle b c) ^ 2 ≤ cos ψ ^ 2 := by
                rw [← Real.cos_neg ψ]
                have hc1 : cos (π / 2 - oscTurningAngle b c) ≤ cos (-ψ) :=
                  Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.2])
                    (by linarith [hturn.1, Real.pi_pos]) (by linarith [hψ.1, hε_mem.2])
                have hc0 : 0 ≤ cos (π / 2 - oscTurningAngle b c) :=
                  cos_nonneg_of_mem_Icc ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                nlinarith
              rw [cos_sq_oscTurningAngle_sub hb0 hc_mem.1 hc0] at hcos_ge
              have hb_ne : b ≠ 0 := hb0.ne'
              have hmul : b * (-c / b) = -c := by field_simp
              nlinarith
            positivity
          linarith
        refine ⟨⟨hε_gt_turn, hε_lt_pi2⟩, ?_⟩
        rw [← two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c
          (hturn.1.le.trans hε_gt_turn.le) hε_lt_pi2.le]
        linarith
      by_cases h1_ge : cb ≤ c₁
      · obtain ⟨hε₁, hcb₁, heq₁⟩ := hge_cb c₁ ε₁ h1_ge htre₁
        obtain ⟨hε₂, hcb₂, heq₂⟩ := hge_cb c₂ ε₂ (h1_ge.trans hlt.le) htre₂
        exact firstImplicit_strictAnti ha hb0 hb1 hε₁ hε₂ hcb₁ hcb₂ heq₁ heq₂ hlt
      · push Not at h1_ge
        obtain ⟨hε₁_mem, hF₁_eq⟩ := hlt_cb c₁ ε₁ h1_ge htre₁
        have hc₁_gt : -b < c₁ := ((inTreCurve_of_neg (h1_ge.trans hspec1.1.2)).1 htre₁).1.1
        have hturn₁ := oscTurningAngle_mem_Ioo hb0 hc₁_gt (h1_ge.trans hspec1.1.2)
        have hv₁_lo : -c₁ / b < sin ε₁ ^ 2 := by
          rw [← sin_sq_oscTurningAngle hb0 hc₁_gt (h1_ge.trans hspec1.1.2)]
          exact sin_sq_strictMonoOn_Icc ⟨hturn₁.1.le, hturn₁.2.le⟩
            ⟨hturn₁.1.le.trans hε₁_mem.1.le, hε₁_mem.2.le⟩ hε₁_mem.1
        have hv₁_hi : sin ε₁ ^ 2 < 1 := by
          simpa using sin_sq_strictMonoOn_Icc
            ⟨hturn₁.1.le.trans hε₁_mem.1.le, hε₁_mem.2.le⟩
            ⟨Real.pi_div_two_pos.le, le_rfl⟩ hε₁_mem.2
        by_cases h2_ge : cb ≤ c₂
        · obtain ⟨hε₂, hcb₂, heq₂⟩ := hge_cb c₂ ε₂ h2_ge htre₂
          have hε₂_le_b : ε₂ ≤ εb := by
            rcases eq_or_lt_of_le h2_ge with rfl | hgt
            · exact ((inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨εb, hspec1.2.1⟩).1
                hspec1.2.1).symm.le
            · obtain ⟨hεb_m, hcbb_m, heqb_m⟩ := hge_cb cb εb le_rfl hspec1.2.1
              exact (firstImplicit_strictAnti ha hb0 hb1 hεb_m hε₂ hcbb_m hcb₂ heqb_m heq₂ hgt).le
          have hturn_b := oscTurningAngle_mem_Ioo hb0 hspec1.1.1 hspec1.1.2
          have hsin_b : sin εb ^ 2 = -cb / b := by
            rw [hεb_eq, sin_sq_oscTurningAngle hb0 hspec1.1.1 hspec1.1.2]
          have hFb_sin : incompleteEllipticF a b cb (sin εb ^ 2) = 2 * π := by
            rw [hsin_b, hFb]
          have hF₁_lt : incompleteEllipticF a b c₁ (sin ε₁ ^ 2) <
              incompleteEllipticF a b cb (sin εb ^ 2) := by
            have hmono := strictMonoOn_oscOrbitPeriod ha hb0 hb1
              ⟨hc₁_gt, h1_ge.trans hspec1.1.2⟩ ⟨hspec1.1.1, hspec1.1.2⟩ h1_ge
            rw [oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc₁_gt
                (h1_ge.trans hspec1.1.2),
              oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hspec1.1.1 hspec1.1.2,
              hFb] at hmono
            linarith
          have hsin_lt := strictAnti_of_incompleteEllipticF_lt ha hb0 hb1 hc₁_gt h1_ge
            hspec1.1.2.le hv₁_lo hv₁_hi
            (by rw [hsin_b]) (by rw [hsin_b, div_lt_one hb0]; linarith [hspec1.1.1]) hF₁_lt
          have hεb_lt_ε₁ : εb < ε₁ := by
            by_contra hle
            push Not at hle
            have hεb_icc : εb ∈ Icc 0 (π / 2) := by
              rw [hεb_eq]
              exact ⟨hturn_b.1.le, hturn_b.2.le⟩
            have := sin_sq_strictMonoOn_Icc.monotoneOn
              ⟨hturn₁.1.le.trans hε₁_mem.1.le, hε₁_mem.2.le⟩ hεb_icc hle
            linarith
          exact hε₂_le_b.trans_lt hεb_lt_ε₁
        · push Not at h2_ge
          obtain ⟨hε₂_mem, hF₂_eq⟩ := hlt_cb c₂ ε₂ h2_ge htre₂
          have hc₂_gt : -b < c₂ := hc₁_gt.trans hlt
          have hturn₂ := oscTurningAngle_mem_Ioo hb0 hc₂_gt (h2_ge.trans hspec1.1.2)
          have hv₂_lo : -c₂ / b < sin ε₂ ^ 2 := by
            rw [← sin_sq_oscTurningAngle hb0 hc₂_gt (h2_ge.trans hspec1.1.2)]
            exact sin_sq_strictMonoOn_Icc ⟨hturn₂.1.le, hturn₂.2.le⟩
              ⟨hturn₂.1.le.trans hε₂_mem.1.le, hε₂_mem.2.le⟩ hε₂_mem.1
          have hv₂_hi : sin ε₂ ^ 2 < 1 := by
            simpa using sin_sq_strictMonoOn_Icc
              ⟨hturn₂.1.le.trans hε₂_mem.1.le, hε₂_mem.2.le⟩
              ⟨Real.pi_div_two_pos.le, le_rfl⟩ hε₂_mem.2
          have hF_lt : incompleteEllipticF a b c₁ (sin ε₁ ^ 2) <
              incompleteEllipticF a b c₂ (sin ε₂ ^ 2) := by
            have hmono := strictMonoOn_oscOrbitPeriod ha hb0 hb1
              ⟨hc₁_gt, h1_ge.trans hspec1.1.2⟩ ⟨hc₂_gt, h2_ge.trans hspec1.1.2⟩ hlt
            rw [oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc₁_gt
                (h1_ge.trans hspec1.1.2),
              oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc₂_gt
                (h2_ge.trans hspec1.1.2)] at hmono
            linarith
          have hsin_lt := strictAnti_of_incompleteEllipticF_lt ha hb0 hb1 hc₁_gt hlt
            (h2_ge.trans hspec1.1.2).le hv₁_lo hv₁_hi hv₂_lo.le hv₂_hi hF_lt
          by_contra hle
          push Not at hle
          have := sin_sq_strictMonoOn_Icc.monotoneOn
            ⟨hturn₁.1.le.trans hε₁_mem.1.le, hε₁_mem.2.le⟩
            ⟨hturn₂.1.le.trans hε₂_mem.1.le, hε₂_mem.2.le⟩ hle
          linarith

/-- **Proposition 4**: For $(a, b) \in (0, \infty) \times (0, 1)$, the twist
defect function $c \mapsto \varepsilon(c)$ (`treDefect a b`) fails to be injective on its domain
if and only if there exists $c^* \in (-b, 0)$ such that $(c^*, \pi/2) \in \mathcal{C}_{a,b}$. -/
theorem not_injOn_treDefect_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ¬ InjOn (treDefect a b) (treDomain a b) ↔
      ∃ cstar ∈ Ioo (-b) 0, inTreCurve a b cstar (π / 2) := by
  constructor
  · intro hnot
    by_contra hno
    exact hnot (strictAntiOn_treDefect_of_no_half_pi ha hb0 hb1 hno).injOn
  · rintro ⟨cstar, hcstar, htre_star⟩ hinj
    have hdef_star : treDefect a b cstar = π / 2 :=
      ((inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨π / 2, htre_star⟩).1 htre_star).symm
    have hsep_mem := separatrixTreDefect_mem_Ioo ha hb0 hb1
    have hsep_tre := inTreCurve_zero_separatrixTreDefect ha hb0 hb1
    have hdef_zero : treDefect a b 0 = separatrixTreDefect a b :=
      ((inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨separatrixTreDefect a b, hsep_tre⟩).1
        hsep_tre).symm
    have hcont := continuousOn_treDefect_Ioc ha hb0 hb1
    have hsin_sep_lt : sin (separatrixTreDefect a b) ^ 2 < 1 := by
      simpa using sin_sq_strictMonoOn_Icc ⟨hsep_mem.1.le, hsep_mem.2.le⟩
        ⟨Real.pi_div_two_pos.le, le_rfl⟩ hsep_mem.2
    have hb_sep_lt : -b < -b * sin (separatrixTreDefect a b) ^ 2 := by nlinarith
    have hturn_gt_sep : ∀ c ∈ Ioo (-b) (-b * sin (separatrixTreDefect a b) ^ 2),
        separatrixTreDefect a b < oscTurningAngle b c := by
      intro c hc
      have hc_hi : c < 0 := hc.2.trans_le (by nlinarith [sq_nonneg (sin (separatrixTreDefect a b))])
      have hturn := oscTurningAngle_mem_Ioo hb0 hc.1 hc_hi
      by_contra hle
      push Not at hle
      have hsq := sin_sq_strictMonoOn_Icc.monotoneOn ⟨hturn.1.le, hturn.2.le⟩
        ⟨hsep_mem.1.le, hsep_mem.2.le⟩ hle
      rw [sin_sq_oscTurningAngle hb0 hc.1 hc_hi, div_le_iff₀ hb0] at hsq
      linarith [hc.2]
    by_cases h_all_le : ∀ c ∈ Ioo (-b) cstar, treDefect a b c ≤ π / 2
    · obtain ⟨c₁, hc₁_gt, hc₁_lt⟩ := exists_between
        (lt_min hcstar.1 hb_sep_lt : -b < min cstar (-b * sin (separatrixTreDefect a b) ^ 2))
      have hc₁_lt_star : c₁ < cstar := hc₁_lt.trans_le (min_le_left _ _)
      have hc₁_lt_sep : c₁ < -b * sin (separatrixTreDefect a b) ^ 2 :=
        hc₁_lt.trans_le (min_le_right _ _)
      have hc₁_neg : c₁ < 0 := hc₁_lt_star.trans hcstar.2
      have htre₁ := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
        (Ioc_subset_treDomain ha hb0 hb1 ⟨hc₁_gt, hc₁_neg.le⟩)
      have hε₁_bounds := ((inTreCurve_of_neg hc₁_neg).1 htre₁).2.1
      have hε₁_gt_sep : treDefect a b 0 < treDefect a b c₁ := by
        rw [hdef_zero]
        exact (hturn_gt_sep c₁ ⟨hc₁_gt, hc₁_lt_sep⟩).trans_le hε₁_bounds.1
      have hε₁_le_pi2 : treDefect a b c₁ ≤ treDefect a b cstar := by
        rw [hdef_star]
        exact h_all_le c₁ ⟨hc₁_gt, hc₁_lt_star⟩
      have hivt := intermediate_value_Icc' hcstar.2.le
        (hcont.mono (Icc_subset_Ioc hcstar.1 le_rfl)) ⟨hε₁_gt_sep.le, hε₁_le_pi2⟩
      obtain ⟨c₂, hc₂_icc, hc₂_eq⟩ := hivt
      have hc₁_ne_c₂ : c₁ ≠ c₂ := (hc₁_lt_star.trans_le hc₂_icc.1).ne
      exact hc₁_ne_c₂ (hinj (Ioc_subset_treDomain ha hb0 hb1 ⟨hc₁_gt, hc₁_neg.le⟩)
        (Ioc_subset_treDomain ha hb0 hb1 ⟨hcstar.1.trans_le hc₂_icc.1, hc₂_icc.2⟩)
        hc₂_eq.symm)
    · push Not at h_all_le
      obtain ⟨c₁, hc₁_mem, hε₁_gt⟩ := h_all_le
      set δ := (treDefect a b c₁ - π / 2) / 2
      have hδ : 0 < δ := by unfold δ; linarith
      have hδ_eq : δ = (treDefect a b c₁ - π / 2) / 2 := rfl
      set δ' := min δ (π / 4)
      have hδ' : 0 < δ' := by positivity
      have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
      have hδ'_le_pi4 : δ' ≤ π / 4 := min_le_right _ _
      clear_value δ δ'
      have hsin_lt1 : sin (π / 2 - δ') ^ 2 < 1 := by
        have h1 : sin (π / 2 - δ') ^ 2 < sin (π / 2) ^ 2 :=
          sin_sq_strictMonoOn_Icc ⟨by linarith only [hδ', hδ'_le_pi4, Real.pi_pos],
            by linarith only [hδ']⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩ (by linarith only [hδ'])
        rw [Real.sin_pi_div_two, one_pow] at h1
        exact h1
      have hb_delta_lt : -b < -b * sin (π / 2 - δ') ^ 2 := by nlinarith only [hb0, hsin_lt1]
      obtain ⟨c₂, hc₂_gt, hc₂_lt⟩ := exists_between
        (lt_min hc₁_mem.1 (lt_min hb_sep_lt hb_delta_lt))
      have hc₂_lt_c₁ : c₂ < c₁ := hc₂_lt.trans_le (min_le_left _ _)
      have hc₂_lt_sep : c₂ < -b * sin (separatrixTreDefect a b) ^ 2 :=
        hc₂_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hc₂_lt_del : c₂ < -b * sin (π / 2 - δ') ^ 2 :=
        hc₂_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hc₂_neg : c₂ < 0 := hc₂_lt_c₁.trans (hc₁_mem.2.trans hcstar.2)
      have htre₂ := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
        (Ioc_subset_treDomain ha hb0 hb1 ⟨hc₂_gt, hc₂_neg.le⟩)
      have hε₂_bounds := ((inTreCurve_of_neg hc₂_neg).1 htre₂).2.1
      have hturn₂ := oscTurningAngle_mem_Ioo hb0 hc₂_gt hc₂_neg
      have hturn₂_gt_del : π / 2 - δ' < oscTurningAngle b c₂ := by
        by_contra hle
        push Not at hle
        have hsq := sin_sq_strictMonoOn_Icc.monotoneOn ⟨hturn₂.1.le, hturn₂.2.le⟩
          ⟨by linarith only [hδ', hδ'_le_pi4, Real.pi_pos],
            by linarith only [hδ', hδ'_le_pi4, Real.pi_pos]⟩ hle
        rw [sin_sq_oscTurningAngle hb0 hc₂_gt hc₂_neg, div_le_iff₀ hb0] at hsq
        linarith only [hb0, hsq, hc₂_lt_del]
      have hε₂_lt_ε₁ : treDefect a b c₂ < treDefect a b c₁ := by
        have h1 : treDefect a b c₂ ≤ π - oscTurningAngle b c₂ := hε₂_bounds.2
        linarith only [h1, hturn₂_gt_del, hδ'_le_δ, hδ_eq, hε₁_gt]
      have hε₂_gt_sep : treDefect a b 0 < treDefect a b c₂ := by
        rw [hdef_zero]
        exact (hturn_gt_sep c₂ ⟨hc₂_gt, hc₂_lt_sep⟩).trans_le hε₂_bounds.1
      by_cases hε₂_ge : π / 2 ≤ treDefect a b c₂
      · have hivt := intermediate_value_Icc' hc₁_mem.2.le
          (hcont.mono (Icc_subset_Ioc hc₁_mem.1 hcstar.2.le))
          ⟨hdef_star.symm ▸ hε₂_ge, hε₂_lt_ε₁.le⟩
        obtain ⟨c₃, hc₃_icc, hc₃_eq⟩ := hivt
        have hc₂_ne_c₃ : c₂ ≠ c₃ := (hc₂_lt_c₁.trans_le hc₃_icc.1).ne
        exact hc₂_ne_c₃ (hinj (Ioc_subset_treDomain ha hb0 hb1 ⟨hc₂_gt, hc₂_neg.le⟩)
          (Ioc_subset_treDomain ha hb0 hb1
            ⟨hc₁_mem.1.trans_le hc₃_icc.1, hc₃_icc.2.trans hcstar.2.le⟩)
          hc₃_eq.symm)
      · push Not at hε₂_ge
        have hivt := intermediate_value_Icc' hcstar.2.le
          (hcont.mono (Icc_subset_Ioc hcstar.1 le_rfl)) ⟨hε₂_gt_sep.le, hdef_star.symm ▸ hε₂_ge.le⟩
        obtain ⟨c₃, hc₃_icc, hc₃_eq⟩ := hivt
        have hc₂_ne_c₃ : c₂ ≠ c₃ :=
          ((hc₂_lt_c₁.trans hc₁_mem.2).trans_le hc₃_icc.1).ne
        exact hc₂_ne_c₃ (hinj (Ioc_subset_treDomain ha hb0 hb1 ⟨hc₂_gt, hc₂_neg.le⟩)
          (Ioc_subset_treDomain ha hb0 hb1 ⟨hcstar.1.trans_le hc₃_icc.1, hc₃_icc.2⟩)
          hc₃_eq.symm)

/-- **Theorem 3 (`\label{teo.Rinj}`, geometric constant form)**: For
$(a, b) \in (0, \infty) \times (0, 1)$, the twist defect function $c \mapsto \varepsilon(c)$
(`treDefect a b`) is injective on its domain if and only if $\mathcal{I}(a,b) \ge 1$. -/
theorem injOn_treDefect_iff_one_le_geometricConstI {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) :
    InjOn (treDefect a b) (treDomain a b) ↔ 1 ≤ geometricConstI a b := by
  rw [← not_iff_not, not_injOn_treDefect_iff ha hb0 hb1, not_le]
  refine ⟨fun ⟨cstar, hcstar, htre⟩ ↦ geometricConstI_lt_one_of_half_pi ha hb0 hb1 hcstar htre,
    fun hI ↦ ?_⟩
  obtain ⟨c₁, ε₁, cstar, _, hS₁, hcstar_mem, htre_star⟩ :=
    (exists_half_pi_crossing_iff ha hb0 hb1).2 hI
  refine ⟨cstar, ⟨?_, ?_⟩, htre_star⟩
  · split_ifs at hcstar_mem with hI23
    · have hspec2 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 2) (by norm_num)
        (by norm_num; exact hI23)
      exact hspec2.1.1.trans hcstar_mem.1
    · exact hcstar_mem.1
  · rw [inBoundaryS_def] at hS₁
    exact hcstar_mem.2.trans_le (by nlinarith only [hb0, sq_nonneg (sin ε₁), hS₁])

/-- **Theorem 3 (`\label{teo.Rinj}`, rigid-body physicality form)**: For an asymmetric rigid body
with principal moments of inertia $0 < I_z < I_y < I_x$, the twist defect function
$c \mapsto \varepsilon(c)$ is injective on its domain if and only if the rigid body is physical
($I_y + I_z \ge I_x$). -/
theorem RigidBodyMoments.injOn_treDefect_iff_isPhysical (I : RigidBodyMoments) :
    InjOn (treDefect I.paramA I.paramB) (treDomain I.paramA I.paramB) ↔ I.IsPhysical := by
  rw [injOn_treDefect_iff_one_le_geometricConstI I.paramA_pos I.paramB_pos I.paramB_lt_one,
    I.isPhysical_iff_one_le_geometricConstI]

end Papers.arxiv_2302_01758
