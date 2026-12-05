module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06291.SobolevAndKatoOps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kato Commutator Estimates, Lifespan Persistence, and Local Well-Posedness

Formalizes Lemmas 3.6–3.9 (`\label{A_Lipschitz}`, `\label{L_comm}`, `\label{lem_B_estimate}`,
`\label{A4}`), the tame Sobolev persistence inequality, `s`-independence of the maximal existence
time `T` across `s > 3 / 2`, and Theorem 1.2 (`\label{thm1.2}`) of Mutlubas–Freire
(`arXiv:2309.06291`).

## Main declarations

- `Papers.«arxiv-2309.06291».lemma3_6_A_Lipschitz`,
  `Papers.«arxiv-2309.06291».lemma3_7_comm_and_prod`,
  `Papers.«arxiv-2309.06291».novikovIsoS`, `Papers.«arxiv-2309.06291».novikovOpB`,
  `Papers.«arxiv-2309.06291».lemma3_8_B_estimate`, `Papers.«arxiv-2309.06291».lemma3_9_A4`.
- `Papers.«arxiv-2309.06291».isQuasilinearSolutionOn_novikov_inclusion`,
  `Papers.«arxiv-2309.06291».tame_novikov_persistence_bound`,
  `Papers.«arxiv-2309.06291».novikovMaxTime`,
  `Papers.«arxiv-2309.06291».novikovMaxTime_eq_of_le`,
  `Papers.«arxiv-2309.06291».thm1_2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06291`):
`\label{A_Lipschitz}`, `\label{L_comm}`, `\label{com_est_2}`, `\label{com_est_3}`,
`\label{lem_B_estimate}`, `\label{A4}`, and `\label{thm1.2}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_06291

open Filter Function MeasureTheory PeriodicBessel QuasilinearEvolution Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real
open scoped Papers.arxiv_2309_06291

/-! ### 1. Lemmas 3.6–3.9 (`\label{A_Lipschitz}`–`\label{A4}`) -/

/-- **Lemma 3.6 (`\label{A_Lipschitz}`, `main.tex:716-722`, Kato hypothesis `(A2)`).** For
`s > 3 / 2`, `H^s(𝕊) ⊆ D(A(u))`, `A(u)|_{H^s} = novikovOpAY s hs u ∈ L(H^s, H^{s-1})`, and
`‖A(u) - A(v)‖_{L(H^s, H^{s-1})} ≤ C₁ ‖u - v‖_{s-1}`. -/
theorem lemma3_6_A_Lipschitz (s : ℝ) (hs : 3 / 2 < s) :
    IsRestrictedLipschitz (inclusion (by linarith : s - 1 ≤ s))
      (novikovOpA s hs) (novikovOpAY s hs) := by
  refine ⟨fun u y ↦ ?_, fun r _ ↦ ?_⟩
  · have hy : inclusion (by linarith : s - 1 ≤ s) y ∈ (novikovOpA s hs u).domain := by
      rw [novikovOpA_def, mem_transportPMap_domain_iff]
      refine ⟨novikovOpAY s hs u y, ?_⟩
      ext k; simp [novikovOpAY_apply]
    refine ⟨hy, ((transportPMap_apply_eq_iff s (s - 1) hs _ _ (-2) u ⟨_, hy⟩ _).mpr ?_).symm⟩
    ext k; simp [novikovOpAY_apply]
  · let M := mulCLM 1 (by linarith : 1 / 2 < s - 1)
    refine ⟨2 * ‖M‖, by positivity, fun u v _ _ ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hdiff : (novikovOpAY s hs u - novikovOpAY s hs v) w =
        (-2 : ℝ) • M (inclusion (by linarith : s - 1 ≤ s) u -
          inclusion (by linarith : s - 1 ≤ s) v)
          (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) w) := by
      have hu_eq : novikovOpAY s hs u w =
          (-2 : ℝ) • M (inclusion (by linarith : s - 1 ≤ s) u)
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) w) := by
        ext k; simp [M, novikovOpAY_apply, coeff_mulCLM]
      have hv_eq : novikovOpAY s hs v w =
          (-2 : ℝ) • M (inclusion (by linarith : s - 1 ≤ s) v)
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) w) := by
        ext k; simp [M, novikovOpAY_apply, coeff_mulCLM]
      rw [sub_apply, hu_eq, hv_eq, ← smul_sub, ← sub_apply, ← map_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    calc 2 * ‖M (inclusion _ u - inclusion _ v) (derivCLM 1 _ w)‖
        ≤ 2 * (‖M‖ * ‖inclusion (by linarith : s - 1 ≤ s) u -
            inclusion (by linarith : s - 1 ≤ s) v‖ * ‖derivCLM 1 _ w‖) :=
          mul_le_mul_of_nonneg_left (M.le_opNorm₂ _ _) zero_le_two
      _ ≤ 2 * (‖M‖ * ‖inclusion (by linarith : s - 1 ≤ s) u -
            inclusion (by linarith : s - 1 ≤ s) v‖ * ‖w‖) := by
          gcongr; exact norm_derivCLM_le 1 _ w
      _ = 2 * ‖M‖ * ‖inclusion (by linarith : s - 1 ≤ s) u -
            inclusion (by linarith : s - 1 ≤ s) v‖ * ‖w‖ := by ring

/-- **Lemma 3.7 (`\label{L_comm}`, `\label{com_est_2}`, `\label{com_est_3}`, `main.tex:736-751`).**
For `r > 1 / 2`: (i) if `-1 / 2 < t ≤ r + 1`, `‖[Λ^t, g] h‖_0 ≤ C_{r,t} ‖g‖_{r+1} ‖h‖_{t-1}`;
(ii) if `-r ≤ t ≤ r`, `‖f g‖_t ≤ C'_{r,t} ‖f‖_r ‖g‖_t`. -/
theorem lemma3_7_comm_and_prod {r : ℝ} (hr : 1 / 2 < r) :
    (∀ t : ℝ, ∀ (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1),
      ∃ C > 0, ∀ (g : PeriodicSobolev (r + 1)) (h : PeriodicSobolev (t - 1)),
        ‖besselCommutatorCLM 1 hr ht₁ ht₂ g h‖ ≤ C * ‖g‖ * ‖h‖) ∧
    (∀ t : ℝ, ∀ (ht₁ : -r ≤ t) (ht₂ : t ≤ r),
      ∃ C > 0, ∀ (f : PeriodicSobolev r) (g : PeriodicSobolev t),
        ‖mulActionCLM 1 hr ht₁ ht₂ f g‖ ≤ C * ‖f‖ * ‖g‖) :=
  ⟨fun _ ht₁ ht₂ ↦ exists_pos_norm_besselCommutatorCLM_le 1 hr ht₁ ht₂,
    fun _ ht₁ ht₂ ↦ exists_pos_norm_mulActionCLM_le 1 hr ht₁ ht₂⟩

/-- Scale isomorphism `S = Λ¹ : H^s(𝕊) ≃L[ℝ] H^{s-1}(𝕊)` (`main.tex:538`). -/
@[expose] def novikovIsoS (s : ℝ) : PeriodicSobolev s ≃L[ℝ] PeriodicSobolev (s - 1) :=
  besselShiftCLE 1 1 (by ring : (s - 1) + 1 = s)

/-- Bounded commutator operator `B(u) = [Λ¹, A(u)] Λ⁻¹ ∈ L(H^{s-1}(𝕊))` (`main.tex:766-774`). -/
@[expose] def novikovOpB (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev (s - 1) →L[ℝ] PeriodicSobolev (s - 1) :=
  (-2 : ℝ) • ((besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0)).comp <|
    ((besselCommutatorCLM 1 (r := s - 1) (t := s) (by linarith) (by linarith) (by linarith)
      (inclusion (by linarith : (s - 1) + 1 ≤ s) u)).comp
        ((besselShiftCLM 1 (-1) (by linarith : (s - 1) + (-1) ≤ s - 2)).comp
          (derivCLM 1 (by linarith : (s - 2) + 1 ≤ s - 1)))) -
    ((besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith) (by linarith)
      (inclusion (by linarith : (s - 1) + 1 ≤ s) u)).comp
        (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1))))

/-- **Lemma 3.8 (`\label{lem_B_estimate}`, `main.tex:755-761`, Kato hypothesis `(A3)`).** For
`s > 3 / 2`, `novikovOpB s hs` satisfies `S A(u)_Y S⁻¹ = A(u) + B(u)` with exact domain `D(A(u))`
(`IsIntertwinedCommutator`) and global Lipschitz bound
`‖B(u) - B(v)‖_{L(H^{s-1})} ≤ C₂ ‖u - v‖_s`. -/
theorem lemma3_8_B_estimate (s : ℝ) (hs : 3 / 2 < s) :
    IsIntertwinedCommutator (inclusion (by linarith : s - 1 ≤ s)) (novikovIsoS s)
      (novikovOpA s hs) (novikovOpB s hs) ∧
    ∃ C₂ > 0, ∀ u v : PeriodicSobolev s,
      ‖novikovOpB s hs u - novikovOpB s hs v‖ ≤ C₂ * ‖u - v‖ := by
  let ι := inclusion (T := 1) (by linarith : s - 1 ≤ s)
  have hι := inclusion_injective (T := 1) (by linarith : s - 1 ≤ s)
  let C_a := besselCommutatorCLM 1 (r := s - 1) (t := s) (by linarith) (by linarith) (by linarith)
  let C_b := besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith)
    (by linarith)
  have hB_lip : ∀ u v : PeriodicSobolev s,
      ‖novikovOpB s hs u - novikovOpB s hs v‖ ≤ (2 * (‖C_a‖ + ‖C_b‖)) * ‖u - v‖ := by
    intro u v
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₀ ↦ ?_
    let dz₁ := besselShiftCLM 1 (-1) (by linarith : (s - 1) + (-1) ≤ s - 2)
      (derivCLM 1 (by linarith : (s - 2) + 1 ≤ s - 1) z₀)
    let dz₂ := derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) z₀
    let du := inclusion (by linarith : (s - 1) + 1 ≤ s) (u - v)
    have hdiff : (novikovOpB s hs u - novikovOpB s hs v) z₀ =
        (-2 : ℝ) • besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0)
          (C_a du dz₁ - C_b du dz₂) := by
      let u₁ := inclusion (by linarith : (s - 1) + 1 ≤ s) u
      let v₁ := inclusion (by linarith : (s - 1) + 1 ≤ s) v
      have hdu_eq : du = u₁ - v₁ := map_sub _ u v
      change novikovOpB s hs u z₀ - novikovOpB s hs v z₀ = _
      dsimp only [novikovOpB, C_a, C_b, dz₁, dz₂]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply]
      rw [← smul_sub, ← map_sub, hdu_eq, map_sub C_a, map_sub C_b,
        sub_apply, sub_apply, sub_sub_sub_comm]
    rw [hdiff, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    have hdu : ‖du‖ ≤ ‖u - v‖ := norm_inclusion_le _ (u - v)
    have hdz₁ : ‖dz₁‖ ≤ ‖z₀‖ :=
      (norm_besselShiftCLM_le 1 _ _ _).trans (norm_derivCLM_le 1 _ z₀)
    have hdz₂ : ‖dz₂‖ ≤ ‖z₀‖ := norm_derivCLM_le 1 _ z₀
    calc 2 * ‖besselShiftCLM 1 (-(s - 1)) _ (C_a du dz₁ - C_b du dz₂)‖
        ≤ 2 * (‖C_a du dz₁‖ + ‖C_b du dz₂‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_besselShiftCLM_le 1 _ _ _).trans (norm_sub_le _ _)) zero_le_two
      _ ≤ 2 * (‖C_a‖ * ‖du‖ * ‖dz₁‖ + ‖C_b‖ * ‖du‖ * ‖dz₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (C_a.le_opNorm₂ _ _) (C_b.le_opNorm₂ _ _))
            zero_le_two
      _ ≤ 2 * (‖C_a‖ * ‖u - v‖ * ‖z₀‖ + ‖C_b‖ * ‖u - v‖ * ‖z₀‖) := by gcongr
      _ = (2 * (‖C_a‖ + ‖C_b‖)) * ‖u - v‖ * ‖z₀‖ := by ring
  refine ⟨(isIntertwinedCommutator_iff_conjByEquiv hι).mpr ⟨fun u ↦ ?_, fun _ _ ↦
      ⟨2 * (‖C_a‖ + ‖C_b‖), by positivity, fun u v _ _ ↦ hB_lip u v⟩⟩,
    max 1 (2 * (‖C_a‖ + ‖C_b‖)), lt_max_of_lt_left zero_lt_one, fun u v ↦
      (hB_lip u v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have hrel (z₀ : PeriodicSobolev (s - 1)) :
      besselShiftCLM 1 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
          ((-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
            (by linarith : s - 1 ≤ s) u
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀))) =
        inclusion (by linarith : (s - 1) - 1 ≤ s - 1) (novikovOpB s hs u z₀) +
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (s - 1) - 1)
            (by linarith : (s - 1) - 1 ≤ s) u
            (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) z₀) := by
    let u₁ : PeriodicSobolev ((s - 1) + 1) := inclusion (by linarith : (s - 1) + 1 ≤ s) u
    let dz₁ := besselShiftCLM 1 (-1) (by linarith : (s - 1) + (-1) ≤ s - 2)
      (derivCLM 1 (by linarith : (s - 2) + 1 ≤ s - 1) z₀)
    let dz₂ := derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) z₀
    have hc1 := inclusion_besselCommutatorCLM_eq 1 (r := s - 1) (t := s) (by linarith)
      (by linarith) (by linarith) u₁ dz₁
    have hc2 := inclusion_besselCommutatorCLM_eq 1 (r := s - 1) (t := s - 1) (by linarith)
      (by linarith) (by linarith) u₁ dz₂
    ext k
    have hk1 := congrArg (fun q : PeriodicSobolev (-1) ↦ q.coeff k) hc1
    have hk2 := congrArg (fun q : PeriodicSobolev (-1) ↦ q.coeff k) hc2
    have hdiff : _ - _ = _ - _ := congrArg₂ (· - ·) hk1 hk2
    have hdz₁_m (m : ℤ) : dz₁.coeff m =
        (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀)).coeff m := by
      simp only [dz₁, novikovIsoS, besselShiftCLE_symm_apply, coeff_besselShiftCLM, coeff_derivCLM]
      ring
    have hshift_dz₁ : besselShiftCLM 1 s (by linarith : (-1 : ℝ) + s ≤ s - 1) dz₁ =
        besselShiftCLM 1 (s - 1) (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1) dz₂ := by
      ext m
      simp only [dz₁, dz₂, coeff_besselShiftCLM, coeff_derivCLM, Complex.ofReal_one, div_one,
        ← mul_assoc]
      have hw : ((besselWeight 1 s m : ℝ) : ℂ) * ((besselWeight 1 (-1) m : ℝ) : ℂ) =
          ((besselWeight 1 (s - 1) m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← besselWeight_add, show s + -1 = s - 1 by ring]
      linear_combination (2 * π * Complex.I * m : ℂ) * z₀.coeff m * hw
    rw [hshift_dz₁] at hdiff
    simp only [coeff_inclusion, coeff_sub, coeff_besselShiftCLM, coeff_mulActionCLM] at hdiff
    simp only [novikovOpB, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, coeff_add,
      coeff_smul, coeff_inclusion, coeff_besselShiftCLM, coeff_sub,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hmul_id : ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) *
        ((besselWeight 1 (s - 1) k : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← besselWeight_add, neg_add_cancel, besselWeight_zero_left,
        Complex.ofReal_one]
    have hsum1 : (∑' m : ℤ, u₁.coeff (k - m) * dz₁.coeff m) =
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
          (by linarith : s - 1 ≤ s) u
          (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀))).coeff k := by
      rw [coeff_mulActionCLM]
      exact tsum_congr fun m ↦ by simp [u₁, hdz₁_m m]
    have hsum2 : (∑' m : ℤ, u₁.coeff (k - m) * dz₂.coeff m) =
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (s - 1) - 1)
          (by linarith : (s - 1) - 1 ≤ s) u dz₂).coeff k := by
      rw [coeff_mulActionCLM]; exact tsum_congr fun m ↦ by simp [u₁]
    have hws : ((besselWeight 1 s k : ℝ) : ℂ) =
        ((besselWeight 1 (s - 1) k : ℝ) : ℂ) * ((besselWeight 1 1 k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← besselWeight_add, show (s - 1) + 1 = s by ring]
    rw [hsum1, hsum2, hws] at hdiff
    dsimp only [u₁, dz₁, dz₂] at hdiff ⊢
    linear_combination (2 : ℂ) * ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) * hdiff +
      (2 : ℂ) * (((besselWeight 1 1 k : ℝ) : ℂ) *
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
          (by linarith : s - 1 ≤ s) u
          (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀))).coeff k -
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (s - 1) - 1)
          (by linarith : (s - 1) - 1 ≤ s) u
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) z₀)).coeff k) * hmul_id
  refine LinearPMap.ext ?_ fun z₀ hz₀₁ hz₀₂ ↦ ?_
  · ext z₀
    simp only [mem_conjByEquiv_domain_iff, mem_partInSubspace_domain_iff, LinearPMap.vadd_domain,
      mem_transportPMap_domain_iff]
    constructor
    · rintro ⟨⟨_, _⟩, z, hz⟩
      have hz' : inclusion (by linarith : s - 1 ≤ s) z =
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
            (by linarith : s - 1 ≤ s) u
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀)) := by
        apply inclusion_injective (by linarith : (s - 1) - 1 ≤ s - 1)
        rw [hz, inclusion_transportPMap_apply]
        ext k; simp
      refine ⟨novikovIsoS s z - novikovOpB s hs u z₀, ?_⟩
      have hSz : besselShiftCLM 1 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
          (inclusion (by linarith : s - 1 ≤ s) z) =
          inclusion (by linarith : (s - 1) - 1 ≤ s - 1) (novikovIsoS s z) := by
        ext k; simp [novikovIsoS]
      have h1 := congrArg (besselShiftCLM 1 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)) hz'
      rw [hSz, hrel z₀] at h1
      rw [map_sub, sub_eq_iff_eq_add', h1]
    · rintro ⟨w, hw⟩
      let z : PeriodicSobolev s := (novikovIsoS s).symm (w + novikovOpB s hs u z₀)
      have hz' : inclusion (by linarith : s - 1 ≤ s) z =
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
            (by linarith : s - 1 ≤ s) u
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm z₀)) := by
        apply (besselShiftCLE 1 1 (by ring : ((s - 1) - 1) + 1 = s - 1)).injective
        rw [besselShiftCLE_apply, besselShiftCLE_apply, hrel z₀, ← hw, ← map_add,
          add_comm (novikovOpB s hs u z₀) w]
        ext k
        simp only [z, novikovIsoS, besselShiftCLE_symm_apply, coeff_besselShiftCLM,
          coeff_inclusion]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← besselWeight_add, add_neg_cancel,
          besselWeight_zero_left, Complex.ofReal_one, one_mul]
      have hmem_y : ι ((novikovIsoS s).symm z₀) ∈ (novikovOpA s hs u).domain := by
        rw [novikovOpA_def, mem_transportPMap_domain_iff]
        refine ⟨ι z, ?_⟩
        rw [hz']; ext k; simp [ι]
      refine ⟨hmem_y, z, ?_⟩
      symm
      apply (transportPMap_apply_eq_iff s (s - 1) hs _ _ (-2) u ⟨_, hmem_y⟩ (ι z)).mpr
      rw [hz']; ext k; simp [ι]
  · rw [conjByEquiv_apply, LinearPMap.vadd_apply]
    let z := partInSubspace (novikovOpA s hs u) ι hι ⟨(novikovIsoS s).symm (z₀ : _), hz₀₁⟩
    have hz_eq := map_partInSubspace_apply (novikovOpA s hs u) ι hι
      ⟨(novikovIsoS s).symm (z₀ : _), hz₀₁⟩
    have hz' : inclusion (by linarith : s - 1 ≤ s) z =
        (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
          (by linarith : s - 1 ≤ s) u
          (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) ((novikovIsoS s).symm (z₀ : _))) := by
      apply inclusion_injective (by linarith : (s - 1) - 1 ≤ s - 1)
      rw [show inclusion (by linarith : s - 1 ≤ s) z = ι z from rfl, hz_eq,
        inclusion_transportPMap_apply]
      ext k; simp [ι]
    have hw := inclusion_transportPMap_apply s (s - 1) hs (by linarith) (by linarith) (-2) u
      ⟨(z₀ : _), hz₀₂⟩
    apply inclusion_injective (by linarith : (s - 1) - 1 ≤ s - 1)
    have h1 := congrArg (besselShiftCLM 1 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)) hz'
    have hSz : besselShiftCLM 1 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
        (inclusion (by linarith : s - 1 ≤ s) z) =
        inclusion (by linarith : (s - 1) - 1 ≤ s - 1) (novikovIsoS s z) := by
      ext k; simp [novikovIsoS]
    rw [hSz, hrel (z₀ : _), ← hw, ← map_add] at h1
    simpa only [ContinuousLinearMap.coe_coe] using h1

/-- **Lemma 3.9 (`\label{A4}`, `main.tex:786-790`, Kato hypothesis `(A4)`).** For `s > 3 / 2`,
`novikovForcing s hs` is bounded on bounded subsets of `H^s(𝕊)` and satisfies both local
`H^{s-1}`-Lipschitz and local `H^s`-Lipschitz bounds (`IsBiscaleLipschitz`). -/
theorem lemma3_9_A4 (s : ℝ) (hs : 3 / 2 < s) :
    (∀ r : ℝ, 0 < r → ∃ M ≥ 0, ∀ u : PeriodicSobolev s, ‖u‖ ≤ r → ‖novikovForcing s hs u‖ ≤ M) ∧
    IsBiscaleLipschitz (inclusion (by linarith : s - 1 ≤ s)) (novikovForcing s hs) := by
  let ι := inclusion (T := 1) (by linarith : s - 1 ≤ s)
  let L_s := novikovNonlocalLinear s
  let L_sm1 := novikovNonlocalLinear (s - 1)
  let M_s := mulCLM 1 (by linarith : 1 / 2 < s)
  let M_sm1 := mulCLM 1 (by linarith : 1 / 2 < s - 1)
  have hsq_diff_s (u v : PeriodicSobolev s) :
      M_s u u - M_s v v = M_s (u + v) (u - v) := by
    apply toContinuousMap_injective 1 (by linarith : 1 / 2 < s)
    ext x; simp [M_s]; ring
  have hι_forcing (u : PeriodicSobolev s) :
      ι (novikovForcing s hs u) = L_sm1 (M_sm1 (ι u) (ι u)) := by
    ext k
    simp [ι, novikovForcing_def, L_sm1, novikovNonlocalLinear_def, M_sm1, coeff_mulCLM]
  have hsq_diff_sm1 (u v : PeriodicSobolev s) :
      M_sm1 (ι u) (ι u) - M_sm1 (ι v) (ι v) = M_sm1 (ι u + ι v) (ι u - ι v) := by
    apply toContinuousMap_injective 1 (by linarith : 1 / 2 < s - 1)
    ext x; simp [M_sm1]; ring
  refine ⟨fun r _ ↦ ⟨‖L_s‖ * (‖M_s‖ * r * r), by positivity, fun u hu ↦ ?_⟩,
    ⟨fun r _ ↦ ⟨‖L_sm1‖ * (‖M_sm1‖ * (2 * r)), by positivity, fun u v hu hv ↦ ?_⟩,
     fun r _ ↦ ⟨‖L_s‖ * (‖M_s‖ * (2 * r)), by positivity, fun u v hu hv ↦ ?_⟩⟩⟩
  · calc ‖novikovForcing s hs u‖
        ≤ ‖L_s‖ * ‖M_s u u‖ := L_s.le_opNorm _
      _ ≤ ‖L_s‖ * (‖M_s‖ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (M_s.le_opNorm₂ u u) (norm_nonneg L_s)
      _ ≤ ‖L_s‖ * (‖M_s‖ * r * r) := by gcongr
  · rw [hι_forcing u, hι_forcing v, ← map_sub, hsq_diff_sm1]
    have huv : ‖ι u + ι v‖ ≤ 2 * r :=
      (norm_add_le _ _).trans (by
        linarith [(norm_inclusion_le (by linarith : s - 1 ≤ s) u).trans hu,
          (norm_inclusion_le (by linarith : s - 1 ≤ s) v).trans hv])
    calc ‖L_sm1 (M_sm1 (ι u + ι v) (ι u - ι v))‖
        ≤ ‖L_sm1‖ * ‖M_sm1 (ι u + ι v) (ι u - ι v)‖ := L_sm1.le_opNorm _
      _ ≤ ‖L_sm1‖ * (‖M_sm1‖ * ‖ι u + ι v‖ * ‖ι u - ι v‖) :=
          mul_le_mul_of_nonneg_left (M_sm1.le_opNorm₂ _ _) (norm_nonneg L_sm1)
      _ ≤ ‖L_sm1‖ * (‖M_sm1‖ * (2 * r) * ‖ι u - ι v‖) := by gcongr
      _ = ‖L_sm1‖ * (‖M_sm1‖ * (2 * r)) * ‖ι u - ι v‖ := by ring
  · change ‖L_s (M_s u u) - L_s (M_s v v)‖ ≤ _
    rw [← map_sub, hsq_diff_s]
    have huv : ‖u + v‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
    calc ‖L_s (M_s (u + v) (u - v))‖
        ≤ ‖L_s‖ * ‖M_s (u + v) (u - v)‖ := L_s.le_opNorm _
      _ ≤ ‖L_s‖ * (‖M_s‖ * ‖u + v‖ * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (M_s.le_opNorm₂ _ _) (norm_nonneg L_s)
      _ ≤ ‖L_s‖ * (‖M_s‖ * (2 * r) * ‖u - v‖) := by gcongr
      _ = ‖L_s‖ * (‖M_s‖ * (2 * r)) * ‖u - v‖ := by ring

/-! ### 2. Tame Persistence, `s`-Independence of Lifespan, and Theorem 1.2 (`\label{thm1.2}`) -/

/-- Scale compatibility of `IsQuasilinearSolutionOn` along `H^{s₂}(𝕊) hookrightarrow H^{s₁}(𝕊)`
for `3 / 2 < s₁ ≤ s₂`. -/
theorem isQuasilinearSolutionOn_novikov_inclusion {s₁ s₂ : ℝ} (hs₁ : 3 / 2 < s₁)
    (hs₂ : 3 / 2 < s₂) (hrs : s₁ ≤ s₂) {u₀ : PeriodicSobolev s₂} {T : ℝ≥0∞}
    {u : ℝ → PeriodicSobolev s₂}
    (hu : IsQuasilinearSolutionOn (inclusion (by linarith : s₂ - 1 ≤ s₂))
      (novikovOpAY s₂ hs₂) (novikovForcing s₂ hs₂) u₀ T u) :
    IsQuasilinearSolutionOn (inclusion (by linarith : s₁ - 1 ≤ s₁))
      (novikovOpAY s₁ hs₁) (novikovForcing s₁ hs₁) (inclusion hrs u₀) T
      (fun t ↦ inclusion hrs (u t)) := by
  let ι_lo := inclusion (T := 1) (by linarith : s₁ - 1 ≤ s₂ - 1)
  refine ⟨by simp only [hu.apply_zero],
    (inclusion hrs).continuous.comp_continuousOn hu.continuousOn, fun t ht ↦ ?_⟩
  have hcomp : (inclusion (by linarith : s₁ - 1 ≤ s₁) ∘ fun τ ↦ inclusion hrs (u τ)) =
      ι_lo ∘ (inclusion (by linarith : s₂ - 1 ≤ s₂) ∘ u) := by
    ext τ k; simp [ι_lo]
  have hrhs : ι_lo (-(novikovOpAY s₂ hs₂ (u t) (u t)) +
        inclusion (by linarith : s₂ - 1 ≤ s₂) (novikovForcing s₂ hs₂ (u t))) =
      -(novikovOpAY s₁ hs₁ (inclusion hrs (u t)) (inclusion hrs (u t))) +
        inclusion (by linarith : s₁ - 1 ≤ s₁) (novikovForcing s₁ hs₁ (inclusion hrs (u t))) := by
    ext k
    simp [ι_lo, novikovOpAY_apply, novikovForcing_def, novikovNonlocalLinear_def, coeff_mulCLM]
  rw [hcomp, ← hrhs]
  exact ι_lo.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)

/-- **Tame Sobolev Persistence Bound (`3 / 2 < s₁ ≤ s₂`).** Any `H^{s₂}(𝕊)` solution whose lower
`H^{s₁}(𝕊)` norm is bounded by `B ≥ 0` on `[0, T₀]` satisfies an explicit exponential `H^{s₂}(𝕊)`
Gronwall bound on `[0, T₀]`. -/
theorem tame_novikov_persistence_bound {s₁ s₂ : ℝ} (hs₁ : 3 / 2 < s₁) (hrs : s₁ ≤ s₂) :
    ∃ K > 0, ∀ {u₀ : PeriodicSobolev s₂} {T : ℝ≥0∞} {u : ℝ → PeriodicSobolev s₂} {T₀ B : ℝ},
      0 ≤ T₀ → 0 ≤ B → ENNReal.ofReal T₀ < T →
      IsQuasilinearSolutionOn (inclusion (by linarith : s₂ - 1 ≤ s₂))
        (novikovOpAY s₂ (hs₁.trans_le hrs)) (novikovForcing s₂ (hs₁.trans_le hrs)) u₀ T u →
      (∀ t ∈ Icc 0 T₀, ‖inclusion hrs (u t)‖ ≤ B) →
      ∀ t ∈ Icc 0 T₀, ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (K * (B + 1) * t) := by
  have hs₂ : 3 / 2 < s₂ := hs₁.trans_le hrs
  obtain ⟨C_mul, hC_mul, hmul_tame⟩ :=
    exists_pos_norm_mulCLM_tame_le 1 (by linarith : 1 / 2 < s₁) hrs
  obtain ⟨C_kp, hC_kp, hkp_tame⟩ :=
    exists_pos_norm_besselCommutatorCLM_tame_le 1 (r := s₁ - 1) (t := s₂)
      (by linarith) (by linarith)
  obtain ⟨C_fr, hC_fr, hfr_bd⟩ := friedrichs_commutator_bound 1 (r := s₁ - 1) (t := 0)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨C_ibp, hC_ibp, hibp_bd⟩ := exists_pos_abs_inner_mulActionCLM_derivCLM_le 1 hs₁
  let L_s2 := novikovNonlocalLinear s₂
  let K : ℝ := 4 * (2 * C_kp + C_fr + C_ibp + ‖L_s2‖ * C_mul + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, fun {u₀ T u T₀ B} hT₀ hB hT₀_lt hu hlo ↦ ?_⟩
  let M : ℝ := K * (B + 1)
  have hM_pos : 0 < M := mul_pos hK_pos (by linarith)
  have hsub : Icc 0 T₀ ⊆ lifespanIco T := Icc_subset_lifespanIco hT₀_lt
  have hu_cont : ContinuousOn u (Icc 0 T₀) := hu.continuousOn.mono hsub
  have hv'_cont : ContinuousOn (fun τ ↦
      -(novikovOpAY s₂ hs₂ (u τ) (u τ)) +
        inclusion (by linarith : s₂ - 1 ≤ s₂) (novikovForcing s₂ hs₂ (u τ))) (Icc 0 T₀) :=
    (hu.continuousOn_deriv (lemma3_6_A_Lipschitz s₂ hs₂) (lemma3_9_A4 s₂ hs₂).2).mono hsub
  have hint_ineq : ∀ t ∈ Icc 0 T₀,
      ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + M * ∫ τ in (0 : ℝ)..t, ‖u τ‖ ^ 2 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hu.apply_zero]
    have hsub_t : Icc 0 t ⊆ Icc 0 T₀ := Icc_subset_Icc_right ht.2
    let z_of (y : PeriodicSobolev s₂) : PeriodicSobolev 0 :=
      besselShiftCLM 1 s₂ (by linarith : (0 : ℝ) + s₂ ≤ s₂) y
    let L_n (n : ℕ) : PeriodicSobolev (s₂ - 1) →L[ℝ] PeriodicSobolev 0 :=
      (mollifyGauss 1 (-1) n 0).comp
        (besselShiftCLM 1 s₂ (by linarith : (-1 : ℝ) + s₂ ≤ s₂ - 1))
    have hLn_inc (n : ℕ) (y : PeriodicSobolev s₂) :
        L_n n (inclusion (by linarith : s₂ - 1 ≤ s₂) y) = mollifyGauss 1 0 n 0 (z_of y) := by
      ext k; simp [L_n, z_of]
    have hpt_bd (n : ℕ) (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
        2 * ⟪L_n n (-(novikovOpAY s₂ hs₂ (u τ) (u τ)) +
            inclusion (by linarith : s₂ - 1 ≤ s₂) (novikovForcing s₂ hs₂ (u τ))),
          L_n n (inclusion (by linarith : s₂ - 1 ≤ s₂) (u τ))⟫_ℝ ≤ M * ‖u τ‖ ^ 2 := by
      let y := u τ
      have hy_lo : ‖inclusion hrs y‖ ≤ B := hlo τ (hsub_t hτ)
      let wn := mollifyGauss 1 0 n 0 (z_of y)
      have hz_norm : ‖z_of y‖ = ‖y‖ := norm_besselShiftCLM_eq 1 s₂ (by ring) y
      have hwn_norm : ‖wn‖ ≤ ‖y‖ := (norm_mollifyGauss_le_one 1 le_rfl n (z_of y)).trans_eq hz_norm
      rw [hLn_inc n y, map_add, hLn_inc n (novikovForcing s₂ hs₂ y), inner_add_left]
      have hforcing_norm : ‖novikovForcing s₂ hs₂ y‖ ≤ 2 * ‖L_s2‖ * C_mul * B * ‖y‖ := by
        calc ‖novikovForcing s₂ hs₂ y‖
            ≤ ‖L_s2‖ * ‖mulCLM 1 (by linarith : 1 / 2 < s₂) y y‖ := L_s2.le_opNorm _
          _ ≤ ‖L_s2‖ * (C_mul * (‖inclusion hrs y‖ * ‖y‖ + ‖y‖ * ‖inclusion hrs y‖)) :=
              mul_le_mul_of_nonneg_left (hmul_tame y y) (norm_nonneg L_s2)
          _ = 2 * ‖L_s2‖ * C_mul * ‖inclusion hrs y‖ * ‖y‖ := by ring
          _ ≤ 2 * ‖L_s2‖ * C_mul * B * ‖y‖ := by gcongr
      have hF_inner : ⟪mollifyGauss 1 0 n 0 (z_of (novikovForcing s₂ hs₂ y)), wn⟫_ℝ ≤
          2 * ‖L_s2‖ * C_mul * B * ‖y‖ ^ 2 := by
        calc ⟪mollifyGauss 1 0 n 0 (z_of (novikovForcing s₂ hs₂ y)), wn⟫_ℝ
            ≤ ‖mollifyGauss 1 0 n 0 (z_of (novikovForcing s₂ hs₂ y))‖ * ‖wn‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖novikovForcing s₂ hs₂ y‖ * ‖y‖ :=
              mul_le_mul ((norm_mollifyGauss_le_one 1 le_rfl n _).trans_eq
                (norm_besselShiftCLM_eq 1 s₂ (by ring) _)) hwn_norm (norm_nonneg _)
                (norm_nonneg _)
          _ ≤ (2 * ‖L_s2‖ * C_mul * B * ‖y‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right hforcing_norm (norm_nonneg y)
          _ = 2 * ‖L_s2‖ * C_mul * B * ‖y‖ ^ 2 := by ring
      have hA_decomp : L_n n (-(novikovOpAY s₂ hs₂ y y)) =
          (2 : ℝ) • (mollifyGauss 1 0 n 0
              (besselCommutatorCLM 1 (by linarith : 1 / 2 < s₂ - 1) (by linarith : -1 / 2 < s₂)
                (by linarith : s₂ ≤ (s₂ - 1) + 1)
                (inclusion (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
                (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)) +
            (mulActionCLM 1 (by linarith : 1 / 2 < (s₁ - 1) + 1)
                (by linarith : -((s₁ - 1) + 1) ≤ (0 : ℝ)) (by linarith : (0 : ℝ) ≤ (s₁ - 1) + 1)
                (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y)
                (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (mollifyGauss 1 0 n 1 (z_of y))) -
              friedrichsCommutatorCLM 1 (r := s₁ - 1) (t := 0) (by linarith) (by linarith)
                (by linarith) n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y))) := by
        have h1 : -(novikovOpAY s₂ hs₂ y y) =
            (2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s₂) (by linarith : -s₂ ≤ s₂ - 1)
              (by linarith : s₂ - 1 ≤ s₂) y (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y) := by
          simp [novikovOpAY_apply]
        rw [h1, map_smul]; congr 1
        have hc := inclusion_besselCommutatorCLM_eq 1 (r := s₂ - 1) (t := s₂) (by linarith)
          (by linarith) (by linarith) (inclusion (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
          (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
        have hfr := mulActionCLM_derivCLM_mollifyGauss_eq 1 (r := s₁ - 1) (t := 0) (by linarith)
          (by linarith) (by linarith) n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y)
        ext k
        have hck := congrArg
          (fun q : PeriodicSobolev (-1) ↦ (mollifyGauss 1 (-1) n 0 q).coeff k) hc
        have hfrk := congrArg (fun q : PeriodicSobolev 0 ↦ q.coeff k) hfr
        have hS :
            (∑' m : ℤ, y.coeff (k - m) *
                (((besselWeight 1 s₂ m : ℝ) : ℂ) *
                  (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y).coeff m)) =
              ∑' m : ℤ, y.coeff (k - m) *
                (derivCLM 1 (by linarith : ((0 : ℝ) - 1) + 1 ≤ 0) (z_of y)).coeff m :=
          tsum_congr fun m ↦ by
            congr 1
            simp only [z_of, coeff_besselShiftCLM, coeff_derivCLM]
            ring
        have hT :
            (∑' m : ℤ, y.coeff (k - m) *
                (derivCLM 1 (by linarith : (0 : ℝ) + 1 ≤ (0 : ℝ) + 1)
                  (mollifyGauss 1 0 n ((0 : ℝ) + 1) (z_of y))).coeff m) =
              ∑' m : ℤ, y.coeff (k - m) *
                (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
                  (mollifyGauss 1 0 n 1 (z_of y))).coeff m :=
          tsum_congr fun m ↦ by congr 1; simp only [coeff_derivCLM, coeff_mollifyGauss]
        simp only [L_n, ContinuousLinearMap.comp_apply, coeff_mollifyGauss, coeff_inclusion,
          coeff_sub, coeff_add, coeff_besselShiftCLM, coeff_mulActionCLM,
          Complex.real_smul] at hck hfrk ⊢
        rw [hS] at hck
        rw [hT] at hfrk
        linear_combination -hck - hfrk
      rw [hA_decomp, real_inner_smul_left, inner_add_left, inner_sub_left]
      have hlo1 : ‖inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y‖ ≤ B := by
        rw [show inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y =
            inclusion (by linarith : (s₁ - 1) + 1 ≤ s₁) (inclusion hrs y) by ext k; simp]
        exact (norm_inclusion_le _ _).trans hy_lo
      have hkp_inner :
          ⟪mollifyGauss 1 0 n 0
              (besselCommutatorCLM 1 (by linarith : 1 / 2 < s₂ - 1) (by linarith : -1 / 2 < s₂)
                (by linarith : s₂ ≤ (s₂ - 1) + 1)
                (inclusion (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
                (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)), wn⟫_ℝ ≤
            2 * C_kp * B * ‖y‖ ^ 2 := by
        have h1 := hkp_tame y (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
        have hlo2 : ‖inclusion (by linarith : s₁ - 1 ≤ s₂ - 1)
            (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)‖ ≤ B := by
          have heq_d : inclusion (by linarith : s₁ - 1 ≤ s₂ - 1)
              (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y) =
              derivCLM 1 (by linarith : (s₁ - 1) + 1 ≤ s₁) (inclusion hrs y) := by ext k; simp
          rw [heq_d]
          exact (norm_derivCLM_le 1 _ _).trans hy_lo
        have hdy : ‖derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y‖ ≤ ‖y‖ :=
          norm_derivCLM_le 1 _ y
        calc ⟪mollifyGauss 1 0 n 0 (besselCommutatorCLM 1 _ _ _ _ _), wn⟫_ℝ
            ≤ ‖besselCommutatorCLM 1 (by linarith : 1 / 2 < s₂ - 1) (by linarith : -1 / 2 < s₂)
                (by linarith : s₂ ≤ (s₂ - 1) + 1)
                (inclusion (by linarith : (s₂ - 1) + 1 ≤ s₂) y)
                (derivCLM 1 (by linarith : (s₂ - 1) + 1 ≤ s₂) y)‖ * ‖y‖ :=
              (real_inner_le_norm _ _).trans
                (mul_le_mul (norm_mollifyGauss_le_one 1 le_rfl n _) hwn_norm (norm_nonneg _)
                  (norm_nonneg _))
          _ ≤ (C_kp * (B * ‖y‖ + ‖y‖ * B)) * ‖y‖ :=
              mul_le_mul_of_nonneg_right
                (h1.trans (mul_le_mul_of_nonneg_left
                  (add_le_add (mul_le_mul hlo1 hdy (norm_nonneg _) hB)
                    (mul_le_mul_of_nonneg_left hlo2 (norm_nonneg y))) hC_kp.le)) (norm_nonneg y)
          _ = 2 * C_kp * B * ‖y‖ ^ 2 := by ring
      have hibp_inner :
          ⟪mulActionCLM 1 (by linarith : 1 / 2 < (s₁ - 1) + 1)
              (by linarith : -((s₁ - 1) + 1) ≤ (0 : ℝ)) (by linarith : (0 : ℝ) ≤ (s₁ - 1) + 1)
              (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y)
              (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (mollifyGauss 1 0 n 1 (z_of y))),
            wn⟫_ℝ ≤ C_ibp * B * ‖y‖ ^ 2 := by
        have hw_ibp : inclusion (by norm_num : (-1 : ℝ) ≤ 0)
            (mulActionCLM 1 (by linarith : 1 / 2 < (s₁ - 1) + 1)
              (by linarith : -((s₁ - 1) + 1) ≤ (0 : ℝ)) (by linarith : (0 : ℝ) ≤ (s₁ - 1) + 1)
              (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y)
              (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (mollifyGauss 1 0 n 1 (z_of y)))) =
            mulActionCLM 1 (by linarith : 1 / 2 < s₁) (by linarith : -s₁ ≤ -1)
              (by linarith : (-1 : ℝ) ≤ s₁) (inclusion hrs y)
              (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) wn) := by
          ext k; simp [wn]
        have h1 := (le_abs_self _).trans (hibp_bd (inclusion hrs y) wn _ hw_ibp)
        exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hy_lo hC_ibp.le)
          (pow_le_pow_left₀ (norm_nonneg wn) hwn_norm 2) (sq_nonneg _)
          (mul_nonneg hC_ibp.le hB)).trans_eq (by ring))
      have hfr_inner :
          -⟪friedrichsCommutatorCLM 1 (r := s₁ - 1) (t := 0) (by linarith) (by linarith)
              (by linarith) n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y), wn⟫_ℝ ≤
            C_fr * B * ‖y‖ ^ 2 := by
        have h1 := hfr_bd n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y)
        rw [hz_norm] at h1
        have habs := abs_real_inner_le_norm
          (friedrichsCommutatorCLM 1 (r := s₁ - 1) (t := 0) (by linarith) (by linarith)
            (by linarith) n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y)) wn
        have hprod : ‖friedrichsCommutatorCLM 1 (r := s₁ - 1) (t := 0) (by linarith) (by linarith)
            (by linarith) n (inclusion (by linarith : (s₁ - 1) + 1 ≤ s₂) y) (z_of y)‖ * ‖wn‖ ≤
            C_fr * B * ‖y‖ ^ 2 :=
          (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlo1 hC_fr.le) (norm_nonneg y)))
            hwn_norm (norm_nonneg wn) (by positivity)).trans_eq (by ring)
        linarith [(abs_le.mp habs).1]
      have hB_le : B ≤ B + 1 := by linarith
      have hcoeff_le : 4 * (2 * C_kp + C_fr + C_ibp + ‖L_s2‖ * C_mul) * B ≤ M := by
        dsimp [M, K]
        calc 4 * (2 * C_kp + C_fr + C_ibp + ‖L_s2‖ * C_mul) * B
            ≤ 4 * (2 * C_kp + C_fr + C_ibp + ‖L_s2‖ * C_mul + 1) * B :=
              mul_le_mul_of_nonneg_right (by linarith) hB
          _ ≤ 4 * (2 * C_kp + C_fr + C_ibp + ‖L_s2‖ * C_mul + 1) * (B + 1) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
      nlinarith [sq_nonneg ‖y‖]
    have hφn_le (n : ℕ) :
        ‖mollifyGauss 1 0 n 0 (z_of (u t))‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + M * ∫ τ in (0 : ℝ)..t, ‖u τ‖ ^ 2 := by
      let wn_curve (τ : ℝ) := L_n n (inclusion (by linarith : s₂ - 1 ≤ s₂) (u τ))
      let wn_deriv (τ : ℝ) := L_n n (-(novikovOpAY s₂ hs₂ (u τ) (u τ)) +
        inclusion (by linarith : s₂ - 1 ≤ s₂) (novikovForcing s₂ hs₂ (u τ)))
      let φn (τ : ℝ) := ‖wn_curve τ‖ ^ 2
      let φn' (τ : ℝ) := 2 * ⟪wn_deriv τ, wn_curve τ⟫_ℝ
      have hφn_deriv : ∀ τ ∈ Icc 0 t, HasDerivWithinAt φn (φn' τ) (Icc 0 t) τ := by
        intro τ hτ
        have hd_u := (hu.hasDerivWithinAt (hsub (hsub_t hτ))).mono (hsub_t.trans hsub)
        have hd_w : HasDerivWithinAt wn_curve (wn_deriv τ) (Icc 0 t) τ :=
          (L_n n).hasFDerivAt.comp_hasDerivWithinAt τ hd_u
        have hinner := hd_w.inner ℝ hd_w
        have hfn : (fun r ↦ ⟪wn_curve r, wn_curve r⟫_ℝ) = φn :=
          funext fun r ↦ real_inner_self_eq_norm_sq (wn_curve r)
        have hd_eq : ⟪wn_curve τ, wn_deriv τ⟫_ℝ + ⟪wn_deriv τ, wn_curve τ⟫_ℝ = φn' τ := by
          have hcomm : ⟪wn_curve τ, wn_deriv τ⟫_ℝ = ⟪wn_deriv τ, wn_curve τ⟫_ℝ :=
            real_inner_comm _ _
          rw [hcomm]; dsimp [φn']; ring
        rwa [hfn, hd_eq] at hinner
      have hwn_cont : ContinuousOn wn_curve (Icc 0 t) :=
        (L_n n).continuous.comp_continuousOn
          ((inclusion (by linarith : s₂ - 1 ≤ s₂)).continuous.comp_continuousOn
            (hu_cont.mono hsub_t))
      have hφn_cont : ContinuousOn φn (Icc 0 t) := hwn_cont.norm.pow 2
      have hφn'_cont : ContinuousOn φn' (Icc 0 t) :=
        continuousOn_const.mul
          (((L_n n).continuous.comp_continuousOn (hv'_cont.mono hsub_t)).inner hwn_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := φn) ht_pos.le
        hφn_cont
        (fun τ hτ ↦ (hφn_deriv τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        (hφn'_cont.intervalIntegrable_of_Icc ht_pos.le)
      have hint_mono : (∫ τ in (0 : ℝ)..t, φn' τ) ≤
          ∫ τ in (0 : ℝ)..t, M * ‖u τ‖ ^ 2 :=
        intervalIntegral.integral_mono_on ht_pos.le
          (hφn'_cont.intervalIntegrable_of_Icc ht_pos.le)
          ((continuousOn_const.mul
            ((continuous_norm.comp_continuousOn (hu_cont.mono hsub_t)).pow 2)
            ).intervalIntegrable_of_Icc ht_pos.le)
          fun τ hτ ↦ hpt_bd n τ hτ
      rw [hftc, intervalIntegral.integral_const_mul] at hint_mono
      have hφn0 : φn 0 ≤ ‖u₀‖ ^ 2 := by
        dsimp [φn, wn_curve]
        rw [hu.apply_zero, hLn_inc n u₀]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_mollifyGauss_le_one 1 le_rfl n _).trans_eq
            (norm_besselShiftCLM_eq 1 s₂ (by ring) u₀)) 2
      have hφnt : φn t = ‖mollifyGauss 1 0 n 0 (z_of (u t))‖ ^ 2 := by
        dsimp [φn, wn_curve]; rw [hLn_inc n (u t)]
      linarith
    have hten : Tendsto (fun n : ℕ ↦ ‖mollifyGauss 1 0 n 0 (z_of (u t))‖ ^ 2) atTop
        (𝓝 (‖u t‖ ^ 2)) := by
      have hz_ut : ‖z_of (u t)‖ = ‖u t‖ := norm_besselShiftCLM_eq 1 s₂ (by ring) (u t)
      rw [← hz_ut]
      exact (tendsto_mollifyGauss 1 0 (z_of (u t))).norm.pow 2
    exact le_of_tendsto hten (Eventually.of_forall hφn_le)
  intro t₀ ht₀
  rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · simp [hu.apply_zero]
  let f_sub : Icc 0 T₀ → PeriodicSobolev s₂ := (Icc 0 T₀).domRestrict u
  have hf_sub : Continuous f_sub := continuousOn_iff_continuous_domRestrict.mp hu_cont
  let cl : ℝ → Icc 0 T₀ := fun τ ↦
    ⟨max 0 (min T₀ τ), le_max_left _ _, max_le hT₀ (min_le_left _ _)⟩
  have hcl : Continuous cl :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let g_ext : ℝ → ℝ := fun τ ↦ ‖f_sub (cl τ)‖ ^ 2
  have hg_cont : Continuous g_ext := (hf_sub.comp hcl).norm.pow 2
  have hg_eq : ∀ {τ : ℝ}, τ ∈ Icc 0 T₀ → g_ext τ = ‖u τ‖ ^ 2 := fun {τ} hτ ↦ by
    dsimp only [g_ext, f_sub, cl, domRestrict]
    rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let Φ : ℝ → ℝ := fun t ↦ ‖u₀‖ ^ 2 + M * ∫ τ in (0 : ℝ)..t, g_ext τ
  have hΦ_eq : ∀ {t : ℝ}, t ∈ Icc 0 T₀ →
      Φ t = ‖u₀‖ ^ 2 + M * ∫ τ in (0 : ℝ)..t, ‖u τ‖ ^ 2 := fun {t} ht ↦ by
    dsimp [Φ]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    exact hg_eq ⟨hτ.1, hτ.2.trans ht.2⟩
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (M * g_ext t) t := fun t ↦ by
    simpa only [Φ, zero_add] using
      (((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul M).const_add (‖u₀‖ ^ 2)
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * Φ t
  let ψ' : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * (M * g_ext t - M * Φ t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-M * τ)) (Real.exp (-M * t) * -M) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-M)).exp
    convert hexp.mul (hΦ_deriv t) using 1
    dsimp [ψ']
    ring
  have hψ_le : ψ t₀ ≤ ‖u₀‖ ^ 2 :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt)
      (by simp [ψ, Φ])
      continuousOn_const
      (fun x _ ↦ (hasDerivAt_const x (‖u₀‖ ^ 2)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx_mem : x ∈ Icc 0 T₀ := ⟨hx.1, hx.2.le.trans ht₀.2⟩
        have hgx : g_ext x ≤ Φ x := by
          rw [hg_eq hx_mem, hΦ_eq hx_mem]
          exact hint_ineq x hx_mem
        dsimp [ψ']
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by nlinarith))
      ⟨ht₀_pos.le, le_rfl⟩
  have hΦ_t₀ : Φ t₀ ≤ ‖u₀‖ ^ 2 * Real.exp (M * t₀) := by
    have h1 := mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg (M * t₀))
    have hexp_cancel : Real.exp (M * t₀) * ψ t₀ = Φ t₀ := by
      dsimp [ψ]
      rw [← mul_assoc, ← Real.exp_add, show M * t₀ + -M * t₀ = 0 by ring, Real.exp_zero, one_mul]
    linarith
  exact (hint_ineq t₀ ht₀).trans ((hΦ_eq ht₀).symm.trans_le hΦ_t₀)

/-- Canonical maximal time of existence `T(u₀) ∈ (0, ∞]` for the nonlocal Novikov Cauchy problem
`(1.0.5)` in `H^s(𝕊)` (`s > 3 / 2`). -/
@[expose] def novikovMaxTime (s : ℝ) (hs : 3 / 2 < s) (u₀ : PeriodicSobolev s) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ u : ℝ → PeriodicSobolev s,
    IsQuasilinearSolutionOn (inclusion (by linarith : s - 1 ≤ s))
      (novikovOpAY s hs) (novikovForcing s hs) u₀ T u}

/-- **`s`-Independence of Maximal Lifespan (`\label{thm1.2}`, `main.tex:206`).** For all
`3 / 2 < s₁ ≤ s₂` and `u₀ ∈ H^{s₂}(𝕊)`, the maximal existence time in `H^{s₂}(𝕊)` equals the
maximal existence time in `H^{s₁}(𝕊)`. -/
theorem novikovMaxTime_eq_of_le {s₁ s₂ : ℝ} (hs₁ : 3 / 2 < s₁) (hs₂ : 3 / 2 < s₂)
    (hrs : s₁ ≤ s₂) (u₀ : PeriodicSobolev s₂) :
    novikovMaxTime s₂ hs₂ u₀ = novikovMaxTime s₁ hs₁ (inclusion hrs u₀) := by
  obtain ⟨maxT₁, sol₁, hsol₁, _, hmax₁, _⟩ :=
    exists_maximal_quasilinear_flow
      (inclusion_injective (by linarith : s₁ - 1 ≤ s₁))
      (dense_range_inclusion (by linarith : s₁ - 1 ≤ s₁))
      (novikovIsoS s₁) (lemma3_1_opA s₁ hs₁) (lemma3_6_A_Lipschitz s₁ hs₁)
      (lemma3_8_B_estimate s₁ hs₁).1 (lemma3_9_A4 s₁ hs₁).2
  obtain ⟨maxT₂, sol₂, hsol₂, hblow₂, hmax₂, _⟩ :=
    exists_maximal_quasilinear_flow
      (inclusion_injective (by linarith : s₂ - 1 ≤ s₂))
      (dense_range_inclusion (by linarith : s₂ - 1 ≤ s₂))
      (novikovIsoS s₂) (lemma3_1_opA s₂ hs₂) (lemma3_6_A_Lipschitz s₂ hs₂)
      (lemma3_8_B_estimate s₂ hs₂).1 (lemma3_9_A4 s₂ hs₂).2
  have heq₁ : novikovMaxTime s₁ hs₁ (inclusion hrs u₀) = maxT₁ (inclusion hrs u₀) :=
    le_antisymm
      (sSup_le fun T ⟨v, hv⟩ ↦ (hmax₁ (inclusion hrs u₀) T v hv).1)
      (le_sSup ⟨sol₁ (inclusion hrs u₀), (hsol₁ (inclusion hrs u₀)).2⟩)
  have heq₂ : novikovMaxTime s₂ hs₂ u₀ = maxT₂ u₀ :=
    le_antisymm
      (sSup_le fun T ⟨v, hv⟩ ↦ (hmax₂ u₀ T v hv).1)
      (le_sSup ⟨sol₂ u₀, (hsol₂ u₀).2⟩)
  rw [heq₁, heq₂]
  have hsol₂_lo := isQuasilinearSolutionOn_novikov_inclusion hs₁ hs₂ hrs (hsol₂ u₀).2
  have hle : maxT₂ u₀ ≤ maxT₁ (inclusion hrs u₀) :=
    (hmax₁ (inclusion hrs u₀) (maxT₂ u₀) _ hsol₂_lo).1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hfin₂ : maxT₂ u₀ < ⊤ := lt_of_lt_of_le hlt le_top
  let T₀ : ℝ := (maxT₂ u₀).toReal
  have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos (hsol₂ u₀).1.ne' hfin₂.ne
  have hofT₀ : ENNReal.ofReal T₀ = maxT₂ u₀ := ENNReal.ofReal_toReal hfin₂.ne
  have hT₀_lt₁ : ENNReal.ofReal T₀ < maxT₁ (inclusion hrs u₀) := hofT₀ ▸ hlt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hsol₁ (inclusion hrs u₀)).2.continuousOn.mono (Icc_subset_lifespanIco hT₀_lt₁))
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  obtain ⟨K, _, htame⟩ := tame_novikov_persistence_bound hs₁ hrs
  have heq_on := (hmax₁ (inclusion hrs u₀) (maxT₂ u₀) _ hsol₂_lo).2
  let M_sup : ℝ := √(‖u₀‖ ^ 2 * Real.exp (K * (B + 1) * T₀))
  obtain ⟨t_star, ht_star, hgt⟩ := hblow₂ u₀ hfin₂ M_sup
  have ht_star_le : t_star ≤ T₀ := by
    rw [mem_lifespanIco, ← hofT₀, ENNReal.ofReal_lt_ofReal_iff hT₀_pos] at ht_star
    exact ht_star.2.le
  have hlo_t : ∀ τ ∈ Icc 0 t_star, ‖inclusion hrs (sol₂ u₀ τ)‖ ≤ B := by
    intro τ hτ
    have hτ_mem : τ ∈ lifespanIco (maxT₂ u₀) :=
      ⟨hτ.1, (ENNReal.ofReal_le_ofReal hτ.2).trans_lt ht_star.2⟩
    have hτ_eq : inclusion hrs (sol₂ u₀ τ) = sol₁ (inclusion hrs u₀) τ := heq_on hτ_mem
    rw [hτ_eq]
    exact (hB₀ τ ⟨hτ.1, hτ.2.trans ht_star_le⟩).trans (le_max_left _ _)
  have hbd_sq := htame ht_star.1 hB_nn ht_star.2 (hsol₂ u₀).2 hlo_t t_star ⟨ht_star.1, le_rfl⟩
  have hexp_mono : Real.exp (K * (B + 1) * t_star) ≤ Real.exp (K * (B + 1) * T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_star_le (by positivity))
  have hbd_top : ‖sol₂ u₀ t_star‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (K * (B + 1) * T₀) :=
    hbd_sq.trans (mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _))
  have hbd_norm : ‖sol₂ u₀ t_star‖ ≤ M_sup := by
    rw [← Real.sqrt_sq (norm_nonneg (sol₂ u₀ t_star))]
    exact Real.sqrt_le_sqrt hbd_top
  linarith

/-- **Theorem 1.2 (`\label{thm1.2}`, `main.tex:202-207`, Local Well-Posedness of `(1.0.5)`).**
For every `s > 3 / 2`, there exists a solution flow `sol : H^s(𝕊) → ℝ → H^s(𝕊)` such that:
1. for each `u₀ ∈ H^s(𝕊)`, `0 < novikovMaxTime s hs u₀` and `sol u₀` is the unique solution of
   `(1.0.5)` in `C⁰([0, T), H^s(𝕊)) ∩ C¹([0, T), H^{s-1}(𝕊))` on `T = novikovMaxTime s hs u₀`,
   with blow-up of `‖sol u₀ t‖_s` if `T < ⊤`;
2. `u₀ ↦ sol u₀` is continuous from `H^s(𝕊)` into `C⁰([0, T'], H^s(𝕊)) ∩ C¹([0, T'], H^{s-1}(𝕊))`
   on every compact subinterval `[0, T'] ⊆ [0, T)`;
3. the maximal time of existence `novikovMaxTime s hs u₀` is independent of `s > 3 / 2`. -/
theorem thm1_2 (s : ℝ) (hs : 3 / 2 < s) :
    ∃ sol : PeriodicSobolev s → ℝ → PeriodicSobolev s,
      (∀ u₀ : PeriodicSobolev s,
        0 < novikovMaxTime s hs u₀ ∧
        IsQuasilinearSolutionOn (inclusion (by linarith : s - 1 ≤ s))
          (novikovOpAY s hs) (novikovForcing s hs) u₀ (novikovMaxTime s hs u₀) (sol u₀)) ∧
      (∀ u₀ : PeriodicSobolev s, novikovMaxTime s hs u₀ < ⊤ →
        ∀ M : ℝ, ∃ t ∈ lifespanIco (novikovMaxTime s hs u₀), M < ‖sol u₀ t‖) ∧
      (∀ (u₀ : PeriodicSobolev s) (T₁ : ℝ≥0∞) (v : ℝ → PeriodicSobolev s),
        IsQuasilinearSolutionOn (inclusion (by linarith : s - 1 ≤ s))
          (novikovOpAY s hs) (novikovForcing s hs) u₀ T₁ v →
          T₁ ≤ novikovMaxTime s hs u₀ ∧ EqOn v (sol u₀) (lifespanIco T₁)) ∧
      (∀ (u₀ : PeriodicSobolev s) (T' : ℝ), 0 ≤ T' →
        ENNReal.ofReal T' < novikovMaxTime s hs u₀ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : PeriodicSobolev s, ‖v₀ - u₀‖ < δ →
            ENNReal.ofReal T' < novikovMaxTime s hs v₀ ∧
            ∀ t ∈ Icc 0 T',
              ‖sol v₀ t - sol u₀ t‖ < ε ∧
              ‖(-(novikovOpAY s hs (sol v₀ t) (sol v₀ t)) +
                  inclusion (by linarith : s - 1 ≤ s) (novikovForcing s hs (sol v₀ t))) -
                (-(novikovOpAY s hs (sol u₀ t) (sol u₀ t)) +
                  inclusion (by linarith : s - 1 ≤ s) (novikovForcing s hs (sol u₀ t)))‖ < ε) ∧
      (∀ (s' : ℝ) (hs' : 3 / 2 < s') (hrs : s ≤ s') (w₀ : PeriodicSobolev s'),
        novikovMaxTime s' hs' w₀ = novikovMaxTime s hs (inclusion hrs w₀)) := by
  obtain ⟨maxT, sol, hsol, hblow, hmax, hcont⟩ :=
    exists_maximal_quasilinear_flow
      (inclusion_injective (by linarith : s - 1 ≤ s))
      (dense_range_inclusion (by linarith : s - 1 ≤ s))
      (novikovIsoS s) (lemma3_1_opA s hs) (lemma3_6_A_Lipschitz s hs)
      (lemma3_8_B_estimate s hs).1 (lemma3_9_A4 s hs).2
  have heq : ∀ u₀ : PeriodicSobolev s, novikovMaxTime s hs u₀ = maxT u₀ := fun u₀ ↦
    le_antisymm
      (sSup_le fun T ⟨v, hv⟩ ↦ (hmax u₀ T v hv).1)
      (le_sSup ⟨sol u₀, (hsol u₀).2⟩)
  simp_rw [heq]
  exact ⟨sol, hsol, hblow, hmax, hcont, fun s' hs' hrs w₀ ↦ by
    rw [← heq (inclusion hrs w₀)]
    exact novikovMaxTime_eq_of_le hs hs' hrs w₀⟩

end Papers.arxiv_2309_06291
