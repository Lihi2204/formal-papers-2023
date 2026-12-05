module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.Region4CaseBounds
public import Papers.arxiv_2311_16735.Region4Step2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Region 4 Return Estimate: Monotonicity and Unimodality of Factors (Lemma 4.3)

Formalizes **Lemma 4.3 (`le:toppen`)** of Lundström–Söderbacka (`arXiv:2311.16735v1`): the
rearrangement `step2_rhs_eq_alphaProd` into the product `α = α₁ · α₂ · α₃`, Item (A) monotonicity
and unimodality of `α₃`, monotonicity of `α` in `η`, and Items (B) and (C) monotonic and unimodal
branch properties of `α₁` and `α₂` for **both** `etaHat1` (`m₁ ∈ (4.10, 4.12)`) and `etaHat2`
(`m₁ ∈ (3.03, 3.05)`).

## Main declarations

* `Papers.«arxiv-2311.16735».Params.deltaReg4`, `Params.alpha1`, `Params.alpha2`,
  `Params.alpha3`, `Params.alphaProd`
* `Papers.«arxiv-2311.16735».Params.step2_rhs_eq_alphaProd`, `Params.alphaProd_mono_eta`
* `Papers.«arxiv-2311.16735».Params.alpha3_strictMonoOn`, `Params.alpha3_strictAntiOn`,
  `Params.alpha3_le_exp_exp_neg_one`
* `Papers.«arxiv-2311.16735».Params.alpha1_etaHat1_small_anti`,
  `Params.alpha1_etaHat1_large_anti`, `Params.alpha2_etaHat1_small_mono`,
  `Params.alpha2_etaHat1_modal`
* `Papers.«arxiv-2311.16735».Params.alpha1_etaHat2_small_anti`,
  `Params.alpha1_etaHat2_large_anti`, `Params.alpha2_etaHat2_small_mono`,
  `Params.alpha2_etaHat2_modal`, `Params.alpha2_etaHat2_peak`, `Params.alpha2_etaHat2_large_mono`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1723–1900): Lemma 4.3 (`le:toppen`).

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Factors `α₁, α₂, α₃` and Algebraic Equivalence with Lemma 4.2 -/

/-- The discrepancy factor `1 - s_γ - x_γ(m) / (m + M)` appearing in Lemma 4.2 and 4.3. -/
noncomputable def deltaReg4 (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) : ℝ :=
  1 - s_gamma - x_gamma m / (m + M)

theorem deltaReg4_def (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) :
    deltaReg4 x_gamma M s_gamma m = 1 - s_gamma - x_gamma m / (m + M) := rfl

/-- First factor `α₁(m) = (1 - s_γ - x_γ(m) / (m + M))^(m / (m + M))`. -/
noncomputable def alpha1 (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) : ℝ :=
  (deltaReg4 x_gamma M s_gamma m) ^ (m / (m + M))

theorem alpha1_def (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) :
    alpha1 x_gamma M s_gamma m = (deltaReg4 x_gamma M s_gamma m) ^ (m / (m + M)) := rfl

/-- Second factor `α₂(m) = (x_γ(m) / M)^(M / (m + M))`. -/
noncomputable def alpha2 (x_gamma : ℝ → ℝ) (M m : ℝ) : ℝ :=
  (x_gamma m / M) ^ (M / (m + M))

theorem alpha2_def (x_gamma : ℝ → ℝ) (M m : ℝ) :
    alpha2 x_gamma M m = (x_gamma m / M) ^ (M / (m + M)) := rfl

/-- Third factor `α₃(m) = ((m + M) / m)^(m / (m + M))`. -/
noncomputable def alpha3 (M m : ℝ) : ℝ :=
  ((m + M) / m) ^ (m / (m + M))

theorem alpha3_def (M m : ℝ) :
    alpha3 M m = ((m + M) / m) ^ (m / (m + M)) := rfl

/-- Product `α(m) = α₁(m) α₂(m) α₃(m)` bounding `1 - s₄` in Lemma 4.2. -/
noncomputable def alphaProd (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) : ℝ :=
  alpha1 x_gamma M s_gamma m * alpha2 x_gamma M m * alpha3 M m

theorem alphaProd_def (x_gamma : ℝ → ℝ) (M s_gamma m : ℝ) :
    alphaProd x_gamma M s_gamma m =
      alpha1 x_gamma M s_gamma m * alpha2 x_gamma M m * alpha3 M m := rfl

private lemma exp_rpow_eq {y z : ℝ} : (Real.exp y) ^ z = Real.exp (y * z) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]

theorem step2_rhs_eq_alphaProd {M s_gamma x_val m : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hx : 0 < x_val) (hdelta : 0 < 1 - s_gamma - x_val / (m + M)) :
    ((-(s_gamma + x_val / (m + M) - 1)) ^ m * x_val ^ M * (m + M) ^ m /
        (M ^ M * m ^ m)) ^ (1 / (M + m)) =
      alphaProd (fun _ ↦ x_val) M s_gamma m := by
  have hmM : 0 < m + M := add_pos hm hM
  have hMm : 0 < M + m := by linarith
  have hneg_eq : -(s_gamma + x_val / (m + M) - 1) = deltaReg4 (fun _ ↦ x_val) M s_gamma m := by
    rw [deltaReg4_def]; ring
  rw [hneg_eq]
  have h1 : (deltaReg4 (fun _ ↦ x_val) M s_gamma m) ^ m * x_val ^ M * (m + M) ^ m /
      (M ^ M * m ^ m) =
      (deltaReg4 (fun _ ↦ x_val) M s_gamma m) ^ m * (x_val / M) ^ M * ((m + M) / m) ^ m := by
    rw [Real.div_rpow hx.le hM.le, Real.div_rpow hmM.le hm.le]
    ring
  have hδ_nn : 0 ≤ deltaReg4 (fun _ ↦ x_val) M s_gamma m := hdelta.le
  rw [h1, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hδ_nn, ← Real.rpow_mul (div_pos hx hM).le,
    ← Real.rpow_mul (div_pos hmM hm).le]
  rw [alphaProd_def, alpha1_def, alpha2_def, alpha3_def, deltaReg4_def]
  have h_mm : m * (1 / (M + m)) = m / (m + M) := by rw [add_comm M m, mul_one_div]
  have h_Mm : M * (1 / (M + m)) = M / (m + M) := by rw [add_comm M m, mul_one_div]
  rw [h_mm, h_Mm]


/-! ### 2. Lemma 4.3 (`le:toppen`): Item (A) for `α₃` -/

private lemma alpha3_eq_exp {M m : ℝ} (hM : 0 < M) (hm : 0 < m) :
    alpha3 M m = Real.exp (-(m / (m + M)) * Real.log (m / (m + M))) := by
  have hmM : 0 < m + M := add_pos hm hM
  have hu : 0 < m / (m + M) := div_pos hm hmM
  rw [alpha3_def, Real.rpow_def_of_pos (div_pos hmM hm)]
  congr 1
  rw [show (m + M) / m = (m / (m + M))⁻¹ by field_simp [hm.ne', hmM.ne'], Real.log_inv]
  ring

private lemma neg_mul_log_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ -u * Real.log u) (Ioc 0 (Real.exp (-1))) := by
  let g : ℝ → ℝ := fun u ↦ -u * Real.log u
  let g' : ℝ → ℝ := fun u ↦ -Real.log u - 1
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Ioc 0 (Real.exp (-1))) ?_
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · exact continuousOn_id.neg.mul (Real.continuousOn_log.mono
      (show Ioc 0 (Real.exp (-1)) ⊆ {(0 : ℝ)}ᶜ from fun u hu ↦ hu.1.ne'))
  · rw [interior_Ioc] at hu
    have hd : HasDerivAt g (g' u) u := by
      have h1 := (hasDerivAt_id' u).neg.mul (Real.hasDerivAt_log hu.1.ne')
      refine h1.congr_deriv ?_
      dsimp [g']; field_simp [hu.1.ne']; ring
    exact hd.hasDerivWithinAt
  · rw [interior_Ioc] at hu
    dsimp [g']
    have hlog : Real.log u < Real.log (Real.exp (-1)) := Real.log_lt_log hu.1 hu.2
    rw [Real.log_exp] at hlog
    linarith

private lemma neg_mul_log_strictAntiOn :
    StrictAntiOn (fun u : ℝ ↦ -u * Real.log u) (Icc (Real.exp (-1)) 1) := by
  let g : ℝ → ℝ := fun u ↦ -u * Real.log u
  let g' : ℝ → ℝ := fun u ↦ -Real.log u - 1
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g') (convex_Icc (Real.exp (-1)) 1) ?_
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · exact continuousOn_id.neg.mul (Real.continuousOn_log.mono
      (show Icc (Real.exp (-1)) 1 ⊆ {(0 : ℝ)}ᶜ from
        fun u hu ↦ ((Real.exp_pos (-1)).trans_le hu.1).ne'))
  · rw [interior_Icc] at hu
    have hu0 : u ≠ 0 := ((Real.exp_pos (-1)).trans hu.1).ne'
    have hd : HasDerivAt g (g' u) u := by
      have h1 := (hasDerivAt_id' u).neg.mul (Real.hasDerivAt_log hu0)
      refine h1.congr_deriv ?_
      dsimp [g']; field_simp [hu0]; ring
    exact hd.hasDerivWithinAt
  · rw [interior_Icc] at hu
    dsimp [g']
    have hlog : Real.log (Real.exp (-1)) < Real.log u :=
      Real.log_lt_log (Real.exp_pos (-1)) hu.1
    rw [Real.log_exp] at hlog
    linarith

private lemma div_add_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (fun m : ℝ ↦ m / (m + M)) (Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ h12
  have hden1 : 0 < m₁ + M := add_pos hm₁ hM
  have hden2 : 0 < m₂ + M := add_pos hm₂ hM
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

private lemma div_add_le_exp_neg_one_iff {M m : ℝ} (hM : 0 < M) (hm : 0 < m) :
    m / (m + M) ≤ Real.exp (-1) ↔ m ≤ M / (Real.exp 1 - 1) := by
  have hmM : 0 < m + M := add_pos hm hM
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (by linarith [Real.exp_one_gt_d9])
  rw [div_le_iff₀ hmM, le_div_iff₀ he, Real.exp_neg, ← div_eq_inv_mul,
    le_div_iff₀' (Real.exp_pos 1)]
  constructor <;> intro h <;> linarith

/-- **Lemma 4.3 (`le:toppen`), Item (A)**: for `M > 0`, `α₃(m)` increases strictly on
`(0, M / (e - 1)]`. -/
theorem alpha3_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (alpha3 M) (Ioc 0 (M / (Real.exp 1 - 1))) := by
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha3_eq_exp hM hm₁.1, alpha3_eq_exp hM hm₂.1]
  refine Real.exp_lt_exp.mpr
    (neg_mul_log_strictMonoOn ?_ ?_ (div_add_strictMonoOn hM hm₁.1 hm₂.1 h12))
  · exact ⟨div_pos hm₁.1 (add_pos hm₁.1 hM), (div_add_le_exp_neg_one_iff hM hm₁.1).mpr hm₁.2⟩
  · exact ⟨div_pos hm₂.1 (add_pos hm₂.1 hM), (div_add_le_exp_neg_one_iff hM hm₂.1).mpr hm₂.2⟩

/-- **Lemma 4.3 (`le:toppen`), Item (A)**: for `M > 0`, `α₃(m)` decreases strictly on
`[M / (e - 1), ∞)`. -/
theorem alpha3_strictAntiOn {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (alpha3 M) (Ici (M / (Real.exp 1 - 1))) := by
  have he : 0 < Real.exp 1 - 1 :=
    sub_pos.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1)
  have hm_star : 0 < M / (Real.exp 1 - 1) := div_pos hM he
  intro m₁ hm₁ m₂ hm₂ h12
  have hm₁_pos : 0 < m₁ := hm_star.trans_le hm₁
  have hm₂_pos : 0 < m₂ := hm_star.trans_le hm₂
  rw [alpha3_eq_exp hM hm₁_pos, alpha3_eq_exp hM hm₂_pos]
  have hm_star_val : M / (Real.exp 1 - 1) / (M / (Real.exp 1 - 1) + M) = Real.exp (-1) := by
    rw [Real.exp_neg]
    field_simp [he.ne', (Real.exp_pos 1).ne']
    ring
  have hge1 : Real.exp (-1) ≤ m₁ / (m₁ + M) := by
    rw [← hm_star_val]
    exact (div_add_strictMonoOn hM).monotoneOn hm_star hm₁_pos hm₁
  have hge2 : Real.exp (-1) ≤ m₂ / (m₂ + M) :=
    hge1.trans (div_add_strictMonoOn hM hm₁_pos hm₂_pos h12).le
  refine Real.exp_lt_exp.mpr
    (neg_mul_log_strictAntiOn ?_ ?_ (div_add_strictMonoOn hM hm₁_pos hm₂_pos h12))
  · exact ⟨hge1, (div_le_one (add_pos hm₁_pos hM)).mpr (by linarith)⟩
  · exact ⟨hge2, (div_le_one (add_pos hm₂_pos hM)).mpr (by linarith)⟩

/-- **Lemma 4.3 (`le:toppen`), Item (A)**: for all `M > 0` and `m > 0`, `α₃(m) ≤ exp (exp (-1))`. -/
theorem alpha3_le_exp_exp_neg_one {M m : ℝ} (hM : 0 < M) (hm : 0 < m) :
    alpha3 M m ≤ Real.exp (Real.exp (-1)) := by
  have he : 0 < Real.exp 1 - 1 :=
    sub_pos.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1)
  let m_star := M / (Real.exp 1 - 1)
  have hm_star : 0 < m_star := div_pos hM he
  have hat : alpha3 M m_star = Real.exp (Real.exp (-1)) := by
    rw [alpha3_eq_exp hM hm_star]
    have hu : m_star / (m_star + M) = Real.exp (-1) := by
      dsimp [m_star]
      rw [Real.exp_neg]
      field_simp [he.ne', (Real.exp_pos 1).ne']
      ring
    rw [hu, Real.log_exp]
    simp
  rw [← hat]
  rcases le_or_gt m m_star with hle | hgt
  · exact (alpha3_strictMonoOn hM).monotoneOn ⟨hm, hle⟩ ⟨hm_star, le_rfl⟩ hle
  · exact (alpha3_strictAntiOn hM).antitoneOn le_rfl hgt.le hgt.le


/-! ### 3. Lemma 4.3 (`le:toppen`): Items (B) and (C) for Linear-Exponential `η` -/

/-- Shifted linear-exponential model `(b + a m) exp(-c m - d₀)` for Region 4 barriers. -/
noncomputable def linExpShifted (a b c d₀ m : ℝ) : ℝ :=
  (b + a * m) * Real.exp (-c * m - d₀)

theorem linExpShifted_def (a b c d₀ m : ℝ) :
    linExpShifted a b c d₀ m = (b + a * m) * Real.exp (-c * m - d₀) := rfl

theorem linExpShifted_pos {a b c d₀ m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m) :
    0 < linExpShifted a b c d₀ m :=
  mul_pos (by nlinarith) (Real.exp_pos _)

private lemma alpha2_linExp_small_strictMonoOn {a b c d₀ M m_hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 0) (hM : 0 < M)
    (hub : linExpShifted a b c d₀ m_hi ≤ M) :
    StrictMonoOn (alpha2 (linExpShifted a b c d₀) M) (Ioc 0 m_hi) := by
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha2_def, alpha2_def]
  have hx1_pos : 0 < linExpShifted a b c d₀ m₁ := linExpShifted_pos ha hb hm₁.1.le
  have hx1_lt_x2 : linExpShifted a b c d₀ m₁ < linExpShifted a b c d₀ m₂ := by
    dsimp [linExpShifted]
    have hlin : b + a * m₁ < b + a * m₂ := by nlinarith
    have hexp : Real.exp (-c * m₁ - d₀) ≤ Real.exp (-c * m₂ - d₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_lt_mul_of_pos_right hlin (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left hexp (by nlinarith [hm₁.1]))
  have hx2_le : linExpShifted a b c d₀ m₂ ≤ linExpShifted a b c d₀ m_hi := by
    rcases eq_or_lt_of_le hm₂.2 with rfl | hm₂_lt
    · exact le_rfl
    · dsimp [linExpShifted]
      have hlin : b + a * m₂ < b + a * m_hi := by nlinarith
      have hexp : Real.exp (-c * m₂ - d₀) ≤ Real.exp (-c * m_hi - d₀) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact ((mul_lt_mul_of_pos_right hlin (Real.exp_pos _)).trans_le
        (mul_le_mul_of_nonneg_left hexp (by nlinarith [hm₂.1]))).le
  have hr1_pos : 0 < linExpShifted a b c d₀ m₁ / M := div_pos hx1_pos hM
  have hr1_lt1 : linExpShifted a b c d₀ m₁ / M < 1 :=
    (div_lt_one hM).mpr ((hx1_lt_x2.trans_le hx2_le).trans_le hub)
  have hexp_gt : M / (m₂ + M) < M / (m₁ + M) :=
    div_lt_div_of_pos_left hM (add_pos hm₁.1 hM) (by linarith)
  have h_step1 : (linExpShifted a b c d₀ m₁ / M) ^ (M / (m₁ + M)) <
      (linExpShifted a b c d₀ m₁ / M) ^ (M / (m₂ + M)) :=
    Real.rpow_lt_rpow_of_exponent_gt hr1_pos hr1_lt1 hexp_gt
  have h_step2 : (linExpShifted a b c d₀ m₁ / M) ^ (M / (m₂ + M)) <
      (linExpShifted a b c d₀ m₂ / M) ^ (M / (m₂ + M)) :=
    Real.rpow_lt_rpow hr1_pos.le (div_lt_div_of_pos_right hx1_lt_x2 hM)
      (div_pos hM (add_pos hm₂.1 hM))
  exact h_step1.trans h_step2

private noncomputable def uLinExp (a b c d₀ M m : ℝ) : ℝ :=
  (m + M) * (a / (b + a * m) - c) - Real.log ((b + a * m) / M) + c * m + d₀

private lemma uLinExp_strictAntiOn {a b c d₀ M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    StrictAntiOn (uLinExp a b c d₀ M) (Ici 0) := by
  let u := uLinExp a b c d₀ M
  let u' : ℝ → ℝ := fun m ↦ -(m + M) * a ^ 2 / (b + a * m) ^ 2
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := u') (convex_Ici 0) ?_
    (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hlin : ContinuousOn (fun m : ℝ ↦ b + a * m) (Ici 0) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hne : ∀ m ∈ Ici (0 : ℝ), b + a * m ≠ 0 := fun m hm ↦ by nlinarith [hm.out]
    refine ((((continuousOn_id.add continuousOn_const).mul
        ((continuousOn_const.div hlin hne).sub continuousOn_const)).sub
        (Real.continuousOn_log.comp (hlin.div_const M) fun m hm ↦
          (div_pos (by nlinarith [hm.out]) hM).ne')).add
        (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  · rw [interior_Ici] at hm
    have hm0 : 0 ≤ m := hm.le
    have hba_pos : 0 < b + a * m := by nlinarith
    have hd_lin : HasDerivAt (fun r : ℝ ↦ b + a * r) a m :=
      ((hasDerivAt_const m b).add ((hasDerivAt_id' m).const_mul a)).congr_deriv (by ring)
    have hd_rec : HasDerivAt (fun r : ℝ ↦ a / (b + a * r) - c)
        (-(a ^ 2) / (b + a * m) ^ 2) m := by
      have h1 := ((hasDerivAt_const m a).div hd_lin hba_pos.ne').sub_const c
      refine h1.congr_deriv ?_
      ring
    have hd_fst : HasDerivAt (fun r : ℝ ↦ (r + M) * (a / (b + a * r) - c))
        (1 * (a / (b + a * m) - c) + (m + M) * (-(a ^ 2) / (b + a * m) ^ 2)) m :=
      ((hasDerivAt_id' m).add_const M).mul hd_rec
    have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log ((b + a * r) / M))
        (a / (b + a * m)) m := by
      have hdiv := hd_lin.div_const M
      have h1 := Real.hasDerivAt_log (div_pos hba_pos hM).ne' |>.comp m hdiv
      refine h1.congr_deriv ?_
      field_simp [hba_pos.ne', hM.ne']
    have hd : HasDerivAt u (u' m) m := by
      have h1 := ((hd_fst.sub hd_log).add ((hasDerivAt_id' m).const_mul c)).add_const d₀
      refine h1.congr_deriv ?_
      dsimp [u']; field_simp [hba_pos.ne']; ring
    exact hd.hasDerivWithinAt
  · rw [interior_Ici] at hm; change 0 < m at hm
    dsimp [u']
    have hmM : 0 < m + M := add_pos hm hM
    have hba : 0 < b + a * m := by nlinarith [hm.le]
    rw [neg_mul]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hmM (sq_pos_of_pos ha)))
      (sq_pos_of_pos hba)

private lemma alpha2_linExp_modal {a b c d₀ M m₀ m_lo m_hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hm₀ : 0 < m₀) (hm₀_le : m₀ ≤ m_lo) (h_lohi : m_lo < m_hi)
    (hu_lo : 0 < uLinExp a b c d₀ M m_lo) (hu_hi : uLinExp a b c d₀ M m_hi < 0) :
    ∃ m₁ ∈ Ioo m_lo m_hi,
      uLinExp a b c d₀ M m₁ = 0 ∧
      StrictMonoOn (alpha2 (linExpShifted a b c d₀) M) (Icc m₀ m₁) ∧
      StrictAntiOn (alpha2 (linExpShifted a b c d₀) M) (Ici m₁) ∧
      alpha2 (linExpShifted a b c d₀) M m₁ = Real.exp (M * (a / (b + a * m₁) - c)) := by
  have hu_anti := uLinExp_strictAntiOn (c := c) (d₀ := d₀) ha hb hM
  have hu_cont : ContinuousOn (uLinExp a b c d₀ M) (Icc m_lo m_hi) := by
    have hlin : ContinuousOn (fun m : ℝ ↦ b + a * m) (Icc m_lo m_hi) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hne : ∀ m ∈ Icc m_lo m_hi, b + a * m ≠ 0 :=
      fun m hm ↦ (by nlinarith [hm₀.trans_le (hm₀_le.trans hm.1)] : 0 < b + a * m).ne'
    refine ((((continuousOn_id.add continuousOn_const).mul
        ((continuousOn_const.div hlin hne).sub continuousOn_const)).sub
        (Real.continuousOn_log.comp (hlin.div_const M) fun m hm ↦
          (div_pos (by nlinarith [hm₀.trans_le (hm₀_le.trans hm.1)]) hM).ne')).add
        (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  obtain ⟨m₁, hm₁_mem, hm₁_zero⟩ := intermediate_value_Icc' h_lohi.le hu_cont ⟨hu_hi.le, hu_lo.le⟩
  have hm₁_gt_lo : m_lo < m₁ := lt_of_le_of_ne hm₁_mem.1 fun heq ↦ by
    rw [← heq] at hm₁_zero; linarith
  have hm₁_lt_hi : m₁ < m_hi := lt_of_le_of_ne hm₁_mem.2 fun heq ↦ by
    rw [heq] at hm₁_zero; linarith
  have hm₁_pos : 0 < m₁ := hm₀.trans (hm₀_le.trans_lt hm₁_gt_lo)
  let L : ℝ → ℝ := fun m ↦
    (M / (m + M)) * Real.log (linExpShifted a b c d₀ m / M)
  have hL_eq : ∀ m > 0, alpha2 (linExpShifted a b c d₀) M m = Real.exp (L m) := fun m hm ↦ by
    rw [alpha2_def, Real.rpow_def_of_pos (div_pos (linExpShifted_pos ha hb hm.le) hM)]
    dsimp [L]; rw [mul_comm]
  have hL_deriv : ∀ m > 0,
      HasDerivAt L ((M / (m + M) ^ 2) * uLinExp a b c d₀ M m) m := fun m hm ↦ by
    have hmM : 0 < m + M := add_pos hm hM
    have hba : 0 < b + a * m := by nlinarith
    have hlog_eq : ∀ r ∈ Ioi (0 : ℝ),
        Real.log (linExpShifted a b c d₀ r / M) =
          Real.log ((b + a * r) / M) - c * r - d₀ := fun r hr ↦ by
      have hrba : 0 < b + a * r := by nlinarith [hr.out]
      dsimp [linExpShifted]
      rw [mul_div_right_comm,
        Real.log_mul (div_pos hrba hM).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hd_log : HasDerivAt (fun r ↦ Real.log ((b + a * r) / M) - c * r - d₀)
        (a / (b + a * m) - c) m := by
      have hd_lin : HasDerivAt (fun r : ℝ ↦ b + a * r) a m :=
        ((hasDerivAt_const m b).add ((hasDerivAt_id' m).const_mul a)).congr_deriv (by ring)
      have h1 := ((Real.hasDerivAt_log (div_pos hba hM).ne').comp m (hd_lin.div_const M)).sub
        ((hasDerivAt_id' m).const_mul c) |>.sub_const d₀
      refine h1.congr_deriv ?_
      field_simp [hba.ne', hM.ne']
    have hd_log' : HasDerivAt (fun r ↦ Real.log (linExpShifted a b c d₀ r / M))
        (a / (b + a * m) - c) m :=
      hd_log.congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hm, fun r hr ↦ hlog_eq r hr⟩)
    have hd_exp : HasDerivAt (fun r ↦ M / (r + M)) (-M / (m + M) ^ 2) m := by
      have h1 := (hasDerivAt_const m M).div ((hasDerivAt_id' m).add_const M) hmM.ne'
      refine h1.congr_deriv ?_
      ring
    have hprod := hd_exp.mul hd_log'
    refine hprod.congr_deriv ?_
    have hlog_val := hlog_eq m hm
    dsimp [uLinExp]
    rw [hlog_val]
    field_simp [hmM.ne']
    ring
  have hL_mono : StrictMonoOn L (Icc m₀ m₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun m ↦
        (M / (m + M) ^ 2) * uLinExp a b c d₀ M m) (convex_Icc m₀ m₁) ?_
      (fun m (hm : m ∈ interior (Icc m₀ m₁)) ↦ by
        rw [interior_Icc] at hm; exact (hL_deriv m (hm₀.trans hm.1)).hasDerivWithinAt)
      (fun m hm ↦ ?_)
    · exact fun m (hm : m ∈ Icc m₀ m₁) ↦
        (hL_deriv m (hm₀.trans_le hm.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hm; change m₀ < m ∧ m < m₁ at hm
      have hm_pos : 0 < m := hm₀.trans hm.1
      have hu_pos : 0 < uLinExp a b c d₀ M m := by
        have hlt := hu_anti hm_pos.le hm₁_pos.le hm.2
        linarith
      exact mul_pos (div_pos hM (sq_pos_of_pos (add_pos hm_pos hM))) hu_pos
  have hL_anti : StrictAntiOn L (Ici m₁) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun m ↦
        (M / (m + M) ^ 2) * uLinExp a b c d₀ M m) (convex_Ici m₁) ?_
      (fun m (hm : m ∈ interior (Ici m₁)) ↦ by
        rw [interior_Ici] at hm; exact (hL_deriv m (hm₁_pos.trans hm)).hasDerivWithinAt)
      (fun m hm ↦ ?_)
    · exact fun m (hm : m ∈ Ici m₁) ↦
        (hL_deriv m (hm₁_pos.trans_le hm)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hm; change m₁ < m at hm
      have hm_pos : 0 < m := hm₁_pos.trans hm
      have hu_neg : uLinExp a b c d₀ M m < 0 := by
        have hlt := hu_anti hm₁_pos.le hm_pos.le hm
        linarith
      exact mul_neg_of_pos_of_neg (div_pos hM (sq_pos_of_pos (add_pos hm_pos hM))) hu_neg
  refine ⟨m₁, ⟨hm₁_gt_lo, hm₁_lt_hi⟩, hm₁_zero, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hL_eq x (hm₀.trans_le hx.1), hL_eq y (hm₀.trans_le hy.1)]
    exact Real.exp_lt_exp.mpr (hL_mono hx hy hxy)
  · intro x hx y hy hxy
    rw [hL_eq x (hm₁_pos.trans_le hx), hL_eq y (hm₁_pos.trans_le hy)]
    exact Real.exp_lt_exp.mpr (hL_anti hx hy hxy)
  · rw [hL_eq m₁ hm₁_pos]
    congr 1
    dsimp [L, linExpShifted]
    have hba1 : 0 < b + a * m₁ := by nlinarith
    rw [mul_div_right_comm,
      Real.log_mul (div_pos hba1 hM).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog1 : Real.log ((b + a * m₁) / M) - c * m₁ - d₀ =
        (m₁ + M) * (a / (b + a * m₁) - c) := by
      dsimp [uLinExp] at hm₁_zero; linarith
    rw [show Real.log ((b + a * m₁) / M) + (-c * m₁ - d₀) =
      Real.log ((b + a * m₁) / M) - c * m₁ - d₀ by ring, hlog1]
    field_simp [(add_pos hm₁_pos hM).ne']

private lemma alpha1_linExp_small_anti {a b c d₀ M s_gamma m_hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c < 0) (hM : 0 < M)
    (hsg1 : 1 - s_gamma < 1)
    (hQ0 : 0 ≤ M * (a - b * c) - b)
    (h_top : linExpShifted a b c d₀ m_hi < (1 - s_gamma) * M) :
    StrictAntiOn (alpha1 (linExpShifted a b c d₀) M s_gamma) (Ioc 0 m_hi) := by
  let x := linExpShifted a b c d₀
  let δ := deltaReg4 x M s_gamma
  have hx_deriv : ∀ m : ℝ, HasDerivAt x ((a - c * (b + a * m)) * Real.exp (-c * m - d₀)) m :=
    fun m ↦ by
      have hd1 : HasDerivAt (fun r ↦ b + a * r) a m :=
        ((hasDerivAt_const m b).add ((hasDerivAt_id' m).const_mul a)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun r ↦ Real.exp (-c * r - d₀)) (-c * Real.exp (-c * m - d₀)) m :=
        ((Real.hasDerivAt_exp _).comp m
          (((hasDerivAt_id' m).const_mul (-c)).sub_const d₀)).congr_deriv
          (by ring)
      exact (hd1.mul hd2).congr_deriv (by ring)
  have hδ_anti : StrictAntiOn δ (Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun m ↦
        (x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀))) / (m + M) ^ 2)
      (convex_Ici 0) ?_ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · exact continuousOn_const.sub (((continuousOn_const.add (continuousOn_const.mul
        continuousOn_id)).mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
        continuousOn_id).sub continuousOn_const))).div
        (continuousOn_id.add continuousOn_const)
        fun m hm ↦ (add_pos_of_nonneg_of_pos hm.out hM).ne')
    · rw [interior_Ici] at hm
      have hmM : 0 < m + M := add_pos hm hM
      have hd_quot := (hx_deriv m).div ((hasDerivAt_id' m).add_const M) hmM.ne'
      have hd := (hasDerivAt_const m (1 - s_gamma)).sub hd_quot
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ring
    · rw [interior_Ici] at hm; change 0 < m at hm
      have hmM : 0 < m + M := add_pos hm hM
      have hnum : x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀)) =
          -((-a * c * m ^ 2 - (b + a * M) * c * m + (M * (a - b * c) - b)) *
            Real.exp (-c * m - d₀)) := by
        dsimp [x, linExpShifted]; ring
      rw [hnum]
      have hQ_pos : 0 < -a * c * m ^ 2 - (b + a * M) * c * m + (M * (a - b * c) - b) := by
        have h1 : 0 < -a * c * m ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos hm)
        have h2 : 0 ≤ -(b + a * M) * c * m := by
          rw [show -(b + a * M) * c * m = (b + a * M) * (-c) * m by ring]
          have hc_neg : 0 ≤ -c := (neg_pos.mpr hc).le
          have hm_nn : 0 ≤ m := hm.le
          positivity
        linarith
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hQ_pos (Real.exp_pos _)))
        (sq_pos_of_pos hmM)
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha1_def, alpha1_def]
  have hδ_lt_s : ∀ m ∈ Ioc 0 m_hi, 0 < δ m ∧ δ m < 1 := fun m hm ↦ by
    have hx_le : x m ≤ x m_hi := by
      rcases eq_or_lt_of_le hm.2 with rfl | hm_lt
      · exact le_rfl
      · dsimp [x, linExpShifted]
        exact ((mul_lt_mul_of_pos_right (by nlinarith : b + a * m < b + a * m_hi)
          (Real.exp_pos _)).trans_le (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) (by nlinarith [hm.1]))).le
    have hx_pos : 0 < x m := linExpShifted_pos ha hb hm.1.le
    have hdiv_lt : x m / (m + M) < 1 - s_gamma := by
      calc x m / (m + M) < x m / M := div_lt_div_of_pos_left hx_pos hM (by linarith [hm.1])
        _ ≤ x m_hi / M := div_le_div_of_nonneg_right hx_le hM.le
        _ < 1 - s_gamma := (div_lt_iff₀ hM).mpr h_top
    refine ⟨?_, ?_⟩ <;> dsimp [δ, deltaReg4] <;> linarith [div_pos hx_pos (add_pos hm.1 hM)]
  have hδ1 := hδ_lt_s m₁ hm₁
  have hδ2 := hδ_lt_s m₂ hm₂
  have hδ2_lt_1 : δ m₂ < δ m₁ := hδ_anti hm₁.1.le hm₂.1.le h12
  have hexp_lt : m₁ / (m₁ + M) < m₂ / (m₂ + M) := div_add_strictMonoOn hM hm₁.1 hm₂.1 h12
  have h_s1 : δ m₂ ^ (m₂ / (m₂ + M)) < δ m₂ ^ (m₁ / (m₁ + M)) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ2.1 hδ2.2 hexp_lt
  have h_s2 : δ m₂ ^ (m₁ / (m₁ + M)) < δ m₁ ^ (m₁ / (m₁ + M)) :=
    Real.rpow_lt_rpow hδ2.1.le hδ2_lt_1 (div_pos hm₁.1 (add_pos hm₁.1 hM))
  exact h_s1.trans h_s2

private lemma mul_exp_neg_le_exp_neg_one {t : ℝ} : t * Real.exp (-t) ≤ Real.exp (-1) := by
  by_cases ht : t ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ht (Real.exp_pos _).le).trans (Real.exp_pos _).le
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have h1 := Real.add_one_le_exp (t - 1)
    have h2 : t * Real.exp (-t) = t / Real.exp t := by rw [Real.exp_neg, div_eq_mul_inv]
    rw [h2, div_le_iff₀ (Real.exp_pos t)]
    have hexp_mul : Real.exp 1 * Real.exp (t - 1) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-1) * Real.exp t = Real.exp (t - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith

private lemma alpha1_linExp_large_anti {a b c d₀ M s_gamma m₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hM : 0 < M)
    (hsg_lt_exp : 1 - s_gamma < Real.exp (-1))
    (hδ_anti_bound : ∀ m ≥ m₀, 1 / 4 ≤ deltaReg4 (linExpShifted a b c d₀) M s_gamma m)
    (hm₀ : 0 < m₀) (hconst : b - a * M + b * M * c ≤ 0)
    (h_deriv_neg : M * (-(1 / 2) * Real.log 2) +
      (a * c * (4 / (c ^ 2 * Real.exp 1 ^ 2)) + (b + a * M) * c / (c * Real.exp 1)) *
        Real.exp (-d₀) < 0) :
    StrictAntiOn (alpha1 (linExpShifted a b c d₀) M s_gamma) (Ici m₀) := by
  let x := linExpShifted a b c d₀
  let δ := deltaReg4 x M s_gamma
  let L : ℝ → ℝ := fun m ↦ (m / (m + M)) * Real.log (δ m)
  have hδ_in : ∀ m ≥ m₀, 1 / 4 ≤ δ m ∧ δ m < 1 - s_gamma := fun m hm ↦ by
    have hx_pos : 0 < x m := linExpShifted_pos ha hb (hm₀.le.trans hm)
    have hmM : 0 < m + M := add_pos (hm₀.trans_le hm) hM
    refine ⟨hδ_anti_bound m hm, ?_⟩
    dsimp [δ, deltaReg4]
    linarith [div_pos hx_pos hmM]
  have hL_eq : ∀ m ≥ m₀, alpha1 x M s_gamma m = Real.exp (L m) := fun m hm ↦ by
    rw [alpha1_def, Real.rpow_def_of_pos (by linarith [(hδ_in m hm).1])]
    dsimp [L]; rw [mul_comm]
  have hx_deriv : ∀ m : ℝ, HasDerivAt x ((a - c * (b + a * m)) * Real.exp (-c * m - d₀)) m :=
    fun m ↦ by
      have hd1 : HasDerivAt (fun r ↦ b + a * r) a m :=
        ((hasDerivAt_const m b).add ((hasDerivAt_id' m).const_mul a)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun r ↦ Real.exp (-c * r - d₀)) (-c * Real.exp (-c * m - d₀)) m :=
        ((Real.hasDerivAt_exp _).comp m
          (((hasDerivAt_id' m).const_mul (-c)).sub_const d₀)).congr_deriv
          (by ring)
      exact (hd1.mul hd2).congr_deriv (by ring)
  have hδ_deriv : ∀ m ≥ m₀,
      HasDerivAt δ ((x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀))) /
        (m + M) ^ 2) m := fun m hm ↦ by
    have hmM : 0 < m + M := add_pos (hm₀.trans_le hm) hM
    refine ((hasDerivAt_const m (1 - s_gamma)).sub
      ((hx_deriv m).div ((hasDerivAt_id' m).add_const M) hmM.ne')).congr_deriv ?_
    ring
  have hL_deriv : ∀ m ≥ m₀,
      HasDerivAt L ((M * δ m * Real.log (δ m) +
        m * (m + M) * ((x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀))) /
          (m + M) ^ 2)) / (δ m * (m + M) ^ 2)) m := fun m hm ↦ by
    have hmM : 0 < m + M := add_pos (hm₀.trans_le hm) hM
    have hδ_pos : 0 < δ m := by linarith [(hδ_in m hm).1]
    have hd_q : HasDerivAt (fun r ↦ r / (r + M)) (M / (m + M) ^ 2) m := by
      have h1 := (hasDerivAt_id' m).div ((hasDerivAt_id' m).add_const M) hmM.ne'
      refine h1.congr_deriv ?_
      ring
    have hd_log : HasDerivAt (fun r ↦ Real.log (δ r))
        (((x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀))) /
          (m + M) ^ 2) / δ m) m :=
      ((Real.hasDerivAt_log hδ_pos.ne').comp m (hδ_deriv m hm)).congr_deriv (by ring)
    refine (hd_q.mul hd_log).congr_deriv ?_
    field_simp [hδ_pos.ne', hmM.ne']
  have hL_anti : StrictAntiOn L (Ici m₀) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici m₀)
      (fun m (hm : m ∈ Ici m₀) ↦ (hL_deriv m hm).continuousAt.continuousWithinAt)
      (fun m (hm : m ∈ interior (Ici m₀)) ↦ by
        rw [interior_Ici] at hm; exact (hL_deriv m hm.le).hasDerivWithinAt) fun m hm ↦ ?_
    rw [interior_Ici] at hm; change m₀ < m at hm
    have hm_ge : m₀ ≤ m := hm.le
    have hm_pos : 0 < m := hm₀.trans hm
    have hmM : 0 < m + M := add_pos hm_pos hM
    obtain ⟨hδ_lo, hδ_hi⟩ := hδ_in m hm_ge
    have hδ_pos : 0 < δ m := by linarith
    have h_tlog_le : δ m * Real.log (δ m) ≤ -(1 / 2) * Real.log 2 := by
      have h_mem1 : (1 / 4 : ℝ) ∈ Ioc 0 (Real.exp (-1)) := by
        refine ⟨by norm_num, ?_⟩
        linarith [Real.exp_one_lt_d9, show Real.exp (-1) = 1 / Real.exp 1 from by
          rw [Real.exp_neg, one_div]]
      have h_mem2 : δ m ∈ Ioc 0 (Real.exp (-1)) := ⟨hδ_pos, hδ_hi.le.trans hsg_lt_exp.le⟩
      have h_neg_mono := neg_mul_log_strictMonoOn.monotoneOn h_mem1 h_mem2 hδ_lo
      have h_at_quarter : -(1 / 4 : ℝ) * Real.log (1 / 4) = (1 / 2) * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
        norm_num; ring
      linarith
    have h_m_exp1 : m * Real.exp (-c * m) ≤ 1 / (c * Real.exp 1) := by
      have h1 := mul_exp_neg_le_exp_neg_one (t := c * m)
      have h2 : c * m * Real.exp (-(c * m)) = c * (m * Real.exp (-c * m)) := by
        rw [show -(c * m) = -c * m by ring]; ring
      rw [h2, Real.exp_neg, ← one_div] at h1
      rw [mul_comm c (Real.exp 1), ← div_div]
      exact (le_div_iff₀ hc).mpr (by linarith)
    have h_m2_exp : m ^ 2 * Real.exp (-c * m) ≤ 4 / (c ^ 2 * Real.exp 1 ^ 2) := by
      have h1 := mul_exp_neg_le_exp_neg_one (t := c * m / 2)
      have hsq : (c * m / 2 * Real.exp (-(c * m / 2))) ^ 2 ≤ Real.exp (-1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.exp_pos _).le) h1 2
      have h_lhs : (c * m / 2 * Real.exp (-(c * m / 2))) ^ 2 =
          (c ^ 2 / 4) * (m ^ 2 * Real.exp (-c * m)) := by
        rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(c * m / 2) = -c * m by ring]
        ring
      rw [h_lhs, Real.exp_neg, ← one_div, one_div_pow] at hsq
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < c ^ 2 / 4)
      rw [one_div] at hsq
      calc (c ^ 2 / 4) * (m ^ 2 * Real.exp (-c * m)) ≤ (Real.exp 1 ^ 2)⁻¹ := hsq
        _ = (c ^ 2 / 4) * (4 / (c ^ 2 * Real.exp 1 ^ 2)) := by
            field_simp [hc.ne', (Real.exp_pos 1).ne']
    have h_quad_ub : m * (m + M) * ((x m - (m + M) * ((a - c * (b + a * m)) *
        Real.exp (-c * m - d₀))) / (m + M) ^ 2) ≤
        (a * c * (4 / (c ^ 2 * Real.exp 1 ^ 2)) + (b + a * M) * c / (c * Real.exp 1)) *
          Real.exp (-d₀) := by
      have h_alg : x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀)) =
          (a * c * m ^ 2 + (b + a * M) * c * m + (b - a * M + b * M * c)) *
            Real.exp (-c * m - d₀) := by
        dsimp [x, linExpShifted]; ring
      rw [h_alg]
      have h_e_split : Real.exp (-c * m - d₀) = Real.exp (-c * m) * Real.exp (-d₀) := by
        rw [sub_eq_add_neg, Real.exp_add]
      rw [h_e_split]
      have h_poly_le : a * c * m ^ 2 + (b + a * M) * c * m + (b - a * M + b * M * c) ≤
          a * c * m ^ 2 + (b + a * M) * c * m := by linarith
      have h_baM : 0 ≤ (b + a * M) * c := mul_nonneg (by nlinarith) hc.le
      have h_ac : 0 ≤ a * c := mul_nonneg ha.le hc.le
      have h_pos1 : 0 ≤ a * c * m ^ 2 + (b + a * M) * c * m :=
        add_nonneg (mul_nonneg h_ac (sq_nonneg m)) (mul_nonneg h_baM hm_pos.le)
      have h_exp_prod_pos : 0 ≤ Real.exp (-c * m) * Real.exp (-d₀) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc m * (m + M) * ((a * c * m ^ 2 + (b + a * M) * c * m + (b - a * M + b * M * c)) *
              (Real.exp (-c * m) * Real.exp (-d₀)) / (m + M) ^ 2)
          ≤ m * (m + M) * ((a * c * m ^ 2 + (b + a * M) * c * m) *
              (Real.exp (-c * m) * Real.exp (-d₀)) / (m + M) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_pos hm_pos hmM).le
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h_poly_le h_exp_prod_pos) (sq_nonneg _)
        _ = (m / (m + M)) * ((a * c * (m ^ 2 * Real.exp (-c * m)) +
              (b + a * M) * c * (m * Real.exp (-c * m))) * Real.exp (-d₀)) := by
              field_simp [hmM.ne']
        _ ≤ 1 * ((a * c * (4 / (c ^ 2 * Real.exp 1 ^ 2)) +
              (b + a * M) * c * (1 / (c * Real.exp 1))) * Real.exp (-d₀)) := by
              have h_sum_nn : 0 ≤ (a * c * (m ^ 2 * Real.exp (-c * m)) +
                  (b + a * M) * c * (m * Real.exp (-c * m))) * Real.exp (-d₀) :=
                mul_nonneg (add_nonneg (mul_nonneg h_ac (mul_nonneg (sq_nonneg m)
                  (Real.exp_pos _).le)) (mul_nonneg h_baM (mul_nonneg hm_pos.le
                  (Real.exp_pos _).le))) (Real.exp_pos _).le
              refine mul_le_mul ((div_le_one hmM).mpr (by linarith)) ?_
                h_sum_nn (by norm_num)
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact add_le_add (mul_le_mul_of_nonneg_left h_m2_exp h_ac)
                (mul_le_mul_of_nonneg_left h_m_exp1 h_baM)
        _ = (a * c * (4 / (c ^ 2 * Real.exp 1 ^ 2)) + (b + a * M) * c / (c * Real.exp 1)) *
              Real.exp (-d₀) := by ring
    have h_num_neg : M * δ m * Real.log (δ m) +
        m * (m + M) * ((x m - (m + M) * ((a - c * (b + a * m)) * Real.exp (-c * m - d₀))) /
          (m + M) ^ 2) < 0 := by
      have hM_mul : M * (δ m * Real.log (δ m)) ≤ M * (-(1 / 2) * Real.log 2) :=
        mul_le_mul_of_nonneg_left h_tlog_le hM.le
      linarith
    exact div_neg_of_neg_of_pos h_num_neg (mul_pos hδ_pos (sq_pos_of_pos hmM))
  intro m₁ hm₁ m₂ hm₂ h12
  rw [hL_eq m₁ hm₁, hL_eq m₂ hm₂]
  exact Real.exp_lt_exp.mpr (hL_anti hm₁ hm₂ h12)


/-! ### 4. Instantiations for `etaHat2` and `etaHat1` (`α < 0.2`) -/

theorem etaHat2_eq_small {m : ℝ} (hm : m ≤ 3 / 10) :
    etaHat2 m = linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000) m := by
  rw [etaHat2_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  dsimp [linExpShifted]; congr 1; congr 1; ring

theorem etaHat2_eq_large {m : ℝ} (hm : 3 / 10 < m) :
    etaHat2 m = linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) m := by
  rw [etaHat2_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hm))]
  dsimp [linExpShifted]

theorem etaHat1_le_etaHat2 {m : ℝ} (hm : 0 ≤ m) : etaHat1 m ≤ etaHat2 m := by
  rw [etaHat1_def, etaHat2_def]
  split_ifs with hm3
  · refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le ?_
    linarith
  · refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le ?_
    linarith

theorem etaHat1_pos {m : ℝ} (hm : 0 ≤ m) : 0 < etaHat1 m := by
  rw [etaHat1_def]
  split_ifs <;> positivity

theorem etaHat2_pos {m : ℝ} (hm : 0 ≤ m) : 0 < etaHat2 m := by
  rw [etaHat2_def]
  split_ifs <;> positivity

theorem alphaProd_mono_eta {M s_gamma m η₁ η₂ : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hsg1 : s_gamma < 1)
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < (1 - s_gamma) * M) :
    alphaProd (fun _ ↦ η₁) M s_gamma m ≤ alphaProd (fun _ ↦ η₂) M s_gamma m := by
  rcases eq_or_lt_of_le hη₁₂ with rfl | hη_lt
  · exact le_rfl
  rw [alphaProd_def, alphaProd_def]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_pos (add_pos hm hM) hm).le _)
  let F : ℝ → ℝ := fun η ↦
    (m / (m + M)) * Real.log (1 - s_gamma - η / (m + M)) + (M / (m + M)) * Real.log (η / M)
  have hmM : 0 < m + M := add_pos hm hM
  have hF_mono : StrictMonoOn F (Ioo 0 ((1 - s_gamma) * M)) := by
    let F' : ℝ → ℝ := fun η ↦
      ((1 - s_gamma) * M - η) / (η * ((1 - s_gamma) * (m + M) - η))
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := F') (convex_Ioo 0 ((1 - s_gamma) * M))
      ?_ (fun η hη ↦ ?_) (fun η hη ↦ ?_)
    · refine (continuousOn_const.mul (Real.continuousOn_log.comp
        (continuousOn_const.sub (continuousOn_id.div_const (m + M))) fun η hη ↦ ?_)).add
        (continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_id.div_const M)
          fun η hη ↦ (div_pos hη.1 hM).ne'))
      have h1 : η / (m + M) < 1 - s_gamma :=
        (div_lt_iff₀ hmM).mpr (by nlinarith [hη.2, hm, sub_pos.mpr hsg1])
      exact (sub_pos.mpr h1).ne'
    · rw [interior_Ioo] at hη
      have hη_pos : 0 < η := hη.1
      have hdiff : 0 < 1 - s_gamma - η / (m + M) := by
        have h1 : η / (m + M) < 1 - s_gamma :=
          (div_lt_iff₀ hmM).mpr (by nlinarith [hη.2, hm, sub_pos.mpr hsg1])
        linarith
      have hd1 : HasDerivAt (fun r ↦ 1 - s_gamma - r / (m + M)) (-(1 / (m + M))) η :=
        ((hasDerivAt_const η (1 - s_gamma)).sub ((hasDerivAt_id' η).div_const (m + M))).congr_deriv
          (by ring)
      have hlog1 := ((Real.hasDerivAt_log hdiff.ne').comp η hd1).const_mul (m / (m + M))
      have hlog2 := ((Real.hasDerivAt_log (div_pos hη_pos hM).ne').comp η
        ((hasDerivAt_id' η).div_const M)).const_mul (M / (m + M))
      refine (hlog1.add hlog2).hasDerivWithinAt.congr_deriv ?_
      have hden2 : (1 - s_gamma) * (m + M) - η ≠ 0 := by
        nlinarith [hη.2, hm, sub_pos.mpr hsg1]
      dsimp [F', Function.comp_def]
      let D := (1 - s_gamma) * (m + M) - η
      have hD0 : D ≠ 0 := hden2
      have h_inv_eq : (1 - s_gamma - η / (m + M))⁻¹ = (m + M) / D := by
        rw [inv_eq_iff_eq_inv, inv_div]; dsimp [D]; field_simp [hmM.ne']
      rw [h_inv_eq]
      have h_t1 : m / (m + M) * ((m + M) / D * -(1 / (m + M))) = (-m / D) / (m + M) := by
        have h_gen : ∀ a b c : ℝ, b ≠ 0 → c ≠ 0 →
            a / b * (b / c * -(1 / b)) = (-a / c) / b := fun a b c hb hc ↦ by
          field_simp
        exact h_gen m (m + M) D hmM.ne' hD0
      have h_t2 : M / (m + M) * ((η / M)⁻¹ * (1 / M)) = (M / η) / (m + M) := by
        have h_gen : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
            a / b * ((c / a)⁻¹ * (1 / a)) = (a / c) / b := fun a b c ha hb hc ↦ by
          field_simp
        exact h_gen M (m + M) η hM.ne' hmM.ne' hη_pos.ne'
      rw [h_t1, h_t2, ← add_div, div_add_div _ _ hD0 hη_pos.ne']
      calc ((-m * η + D * M) / (D * η)) / (m + M)
          = ((m + M) * ((1 - s_gamma) * M - η) / (η * D)) / (m + M) := by
            congr 2; · dsimp [D]; ring
            · ring
        _ = ((1 - s_gamma) * M - η) / (η * D) := by
            rw [div_right_comm, mul_div_cancel_left₀ _ hmM.ne']
    · rw [interior_Ioo] at hη
      dsimp [F']
      have h1 : 0 < (1 - s_gamma) * M - η := sub_pos.mpr hη.2
      have h2 : 0 < η * ((1 - s_gamma) * (m + M) - η) :=
        mul_pos hη.1 (by nlinarith [hη.2, hm, sub_pos.mpr hsg1])
      exact div_pos h1 h2
  have hF_lt := hF_mono ⟨hη₁, hη_lt.trans hη₂⟩ ⟨hη₁.trans hη_lt, hη₂⟩ hη_lt
  have h_eq : ∀ η ∈ Ioo 0 ((1 - s_gamma) * M),
      alpha1 (fun _ ↦ η) M s_gamma m * alpha2 (fun _ ↦ η) M m = Real.exp (F η) := fun η hη ↦ by
    have hdiff : 0 < deltaReg4 (fun _ ↦ η) M s_gamma m := by
      dsimp [deltaReg4]
      have h1 : η / (m + M) < 1 - s_gamma :=
        (div_lt_iff₀ hmM).mpr (by nlinarith [hη.2, hm, sub_pos.mpr hsg1])
      exact sub_pos.mpr h1
    rw [alpha1_def, alpha2_def, Real.rpow_def_of_pos hdiff,
      Real.rpow_def_of_pos (div_pos hη.1 hM), ← Real.exp_add]
    congr 1; dsimp [F, deltaReg4]; ring
  rw [h_eq η₁ ⟨hη₁, hη_lt.trans hη₂⟩, h_eq η₂ ⟨hη₁.trans hη_lt, hη₂⟩]
  exact (Real.exp_lt_exp.mpr hF_lt).le

theorem alpha1_etaHat2_small_anti :
    StrictAntiOn (alpha1 etaHat2 (7 / 10) (7 / 10)) (Ioc 0 (3 / 10)) := by
  have hbase : StrictAntiOn
      (alpha1 (linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000))
        (7 / 10) (7 / 10)) (Ioc 0 (3 / 10)) := by
    refine alpha1_linExp_small_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    have hexp := exp_le_taylor4 (x := -( -(1113 / 1000 : ℝ)) * (3 / 10) - 2295 / 1000)
      (by norm_num)
    norm_num [expPoly9_def] at hexp
    dsimp [linExpShifted]; nlinarith
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def,
    etaHat2_eq_small hm₁.2, etaHat2_eq_small hm₂.2]
  exact hbase hm₁ hm₂ h12

theorem alpha1_etaHat2_large_anti :
    StrictAntiOn (alpha1 etaHat2 (7 / 10) (7 / 10)) (Ioi (3 / 10)) ∧
      ∀ m > 3 / 10, alpha1 etaHat2 (7 / 10) (7 / 10) m <
        alpha1 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000))
          (7 / 10) (7 / 10) (3 / 10) := by
  let g := linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000)
  have hg_ub : ∀ m : ℝ, 3 / 10 ≤ m → g m ≤ (201 / 1000 + 832 / 1000 * (3 / 10)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1652 / 1000) := fun m hm ↦ by
    dsimp [g, linExpShifted]
    have h1 : ∀ r : ℝ, -(2048 / 1000 : ℝ) * r - 1652 / 1000 =
        -(2048 / 1000) * r + -(1652 / 1000) := fun r ↦ by ring
    have h_anti : StrictAntiOn
        (fun r : ℝ ↦ (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r))
        (Ici (3 / 10)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦
          (832 / 1000 - (2048 / 1000) * (201 / 1000 + 832 / 1000 * r)) *
            Real.exp (-(2048 / 1000) * r)) (convex_Ici (3 / 10)) ?_ (fun r hr ↦ ?_)
        (fun r hr ↦ ?_)
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
      · have hd1 : HasDerivAt (fun t : ℝ ↦ 201 / 1000 + 832 / 1000 * t) (832 / 1000) r :=
          ((hasDerivAt_const r _).add ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2048 / 1000) * t))
            (-(2048 / 1000) * Real.exp (-(2048 / 1000) * r)) r :=
          ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        exact ((hd1.mul hd2).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hr; change 3 / 10 < r at hr
        exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    have h_le := h_anti.antitoneOn (le_refl _) hm hm
    rw [h1 m, Real.exp_add, h1 (3 / 10), Real.exp_add]
    calc (201 / 1000 + 832 / 1000 * m) * (Real.exp (-(2048 / 1000) * m) * Real.exp (-(1652 / 1000)))
        = (201 / 1000 + 832 / 1000 * m) * Real.exp (-(2048 / 1000) * m) *
            Real.exp (-(1652 / 1000)) :=
          by ring
      _ ≤ (201 / 1000 + 832 / 1000 * (3 / 10)) * Real.exp (-(2048 / 1000) * (3 / 10)) *
            Real.exp (-(1652 / 1000)) :=
          mul_le_mul_of_nonneg_right h_le (Real.exp_pos _).le
      _ = (201 / 1000 + 832 / 1000 * (3 / 10)) *
            (Real.exp (-(2048 / 1000) * (3 / 10)) * Real.exp (-(1652 / 1000))) := by ring
  have hδ_lb : ∀ m ≥ 3 / 10, 1 / 4 ≤ deltaReg4 g (7 / 10) (7 / 10) m := fun m hm ↦ by
    have h_e := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000) (by norm_num)
    norm_num [expPoly9_def] at h_e
    have hg1 : g m ≤ 5 / 100 := by nlinarith [hg_ub m hm]
    have hm1 : 1 ≤ m + 7 / 10 := by linarith
    have hdiv : g m / (m + 7 / 10) ≤ 5 / 100 :=
      div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
    dsimp [deltaReg4]; linarith
  have h_deriv_neg : (7 / 10 : ℝ) * (-(1 / 2) * Real.log 2) +
      ((832 / 1000) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
        (201 / 1000 + (832 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1)) *
        Real.exp (-(1652 / 1000)) < 0 := by
    have h_e1 : (2718281828 / 10 ^ 9 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h_e2 : (738905 / 10 ^ 5 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have h_inv1 : 1 / Real.exp 1 ≤ 368 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
    have h_inv2 : 4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2) ≤
        4 / ((2048 / 1000) ^ 2 * (738905 / 10 ^ 5)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h_e_d : Real.exp (-(1652 / 1000 : ℝ)) ≤ 192 / 1000 := by
      have h := exp_le_taylor4 (x := -(1652 / 1000 : ℝ)) (by norm_num)
      norm_num [expPoly9_def] at h; linarith
    have h_c1 : (832 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) ≤
        (832 / 1000) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * (738905 / 10 ^ 5))) :=
      mul_le_mul_of_nonneg_left h_inv2 (by norm_num)
    have h_c2 : (201 / 1000 + (832 / 1000) * (7 / 10)) * (2048 / 1000) /
        ((2048 / 1000) * Real.exp 1) ≤
        (201 / 1000 + (832 / 1000) * (7 / 10)) * (368 / 1000) := by
      rw [show (201 / 1000 + (832 / 1000 : ℝ) * (7 / 10)) * (2048 / 1000) /
          ((2048 / 1000) * Real.exp 1) =
          (201 / 1000 + (832 / 1000) * (7 / 10)) * (1 / Real.exp 1) by
          field_simp]
      exact mul_le_mul_of_nonneg_left h_inv1 (by norm_num)
    have h_br : ((832 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
        (201 / 1000 + (832 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1)) *
        Real.exp (-(1652 / 1000)) ≤ 11 / 100 := by
      have h_sum : (832 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
          (201 / 1000 + (832 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1) ≤
          52 / 100 := by linarith
      nlinarith [Real.exp_pos (-(1652 / 1000 : ℝ))]
    linarith [Real.log_two_gt_d9]
  have hsg_exp : (1 - 7 / 10 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, lt_one_div (by norm_num) (Real.exp_pos 1)];
    linarith [Real.exp_one_lt_d9]
  have hg_anti : StrictAntiOn (alpha1 g (7 / 10) (7 / 10)) (Ici (3 / 10)) :=
    alpha1_linExp_large_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsg_exp hδ_lb (by norm_num) (by norm_num) h_deriv_neg
  refine ⟨?_, fun m hm ↦ ?_⟩
  · intro m₁ hm₁ m₂ hm₂ h12
    rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def, etaHat2_eq_large hm₁,
      etaHat2_eq_large hm₂]
    exact hg_anti hm₁.le hm₂.le h12
  · have hm_eq : alpha1 etaHat2 (7 / 10) (7 / 10) m = alpha1 g (7 / 10) (7 / 10) m := by
      rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def, etaHat2_eq_large hm]
    rw [hm_eq]
    exact hg_anti le_rfl hm.le hm

theorem alpha2_etaHat2_small_mono :
    StrictMonoOn (alpha2 etaHat2 (7 / 10)) (Ioc 0 (3 / 10)) := by
  have hbase : StrictMonoOn
      (alpha2 (linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000)) (7 / 10))
      (Ioc 0 (3 / 10)) := by
    refine alpha2_linExp_small_strictMonoOn (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    have hexp := exp_le_taylor4 (x := -(-(1113 / 1000 : ℝ)) * (3 / 10) - 2295 / 1000)
      (by norm_num)
    norm_num [expPoly9_def] at hexp
    dsimp [linExpShifted]; nlinarith
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha2_def, alpha2_def, etaHat2_eq_small hm₁.2, etaHat2_eq_small hm₂.2]
  exact hbase hm₁ hm₂ h12

theorem alpha2_etaHat2_peak {m : ℝ} (hm : 1 ≤ m) :
    alpha2 etaHat2 (7 / 10) m ≤ Real.exp (-1208 / 1000) := by
  let g := linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000)
  have hu_lo : 0 < uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10)
      (29 / 10) := by
    dsimp [uLinExp]
    have hexp := taylor4_le_exp (x := (1363 / 1000 : ℝ)) (by norm_num) (by norm_num [expPoly9_def])
    norm_num [expPoly9_def] at hexp
    have hlog : Real.log (((201 / 1000 : ℝ) + 832 / 1000 * (29 / 10)) / (7 / 10)) < 1363 / 1000 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith
  have hu_hi : uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10) 10 < 0 := by
    dsimp [uLinExp]
    have hexp := exp_le_taylor4 (x := (1264 / 1000 : ℝ)) (by norm_num)
    norm_num [expPoly9_def] at hexp
    have hlog : 1264 / 1000 < Real.log (((201 / 1000 : ℝ) + 832 / 1000 * 10) / (7 / 10)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨m₁, hm₁_mem, _, hmono, hanti, hval⟩ :=
    alpha2_linExp_modal (m₀ := 1) (m_lo := 29 / 10) (m_hi := 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu_lo hu_hi
  have h_le_peak : alpha2 g (7 / 10) m ≤ alpha2 g (7 / 10) m₁ := by
    rcases le_or_gt m m₁ with hle | hgt
    · exact hmono.monotoneOn ⟨hm, hle⟩ ⟨by linarith [hm₁_mem.1], le_rfl⟩ hle
    · exact hanti.antitoneOn le_rfl hgt.le hgt.le
  have h_peak_ub : alpha2 g (7 / 10) m₁ ≤ Real.exp (-1208 / 1000) := by
    rw [hval]
    refine Real.exp_le_exp.mpr ?_
    have hfrac : (832 / 1000 : ℝ) / (201 / 1000 + 832 / 1000 * m₁) ≤
        (832 / 1000) / (201 / 1000 + 832 / 1000 * (29 / 10)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [hm₁_mem.1])
    linarith
  have hm_eq : alpha2 etaHat2 (7 / 10) m = alpha2 g (7 / 10) m := by
    rw [alpha2_def, alpha2_def, etaHat2_eq_large (by linarith)]
  rw [hm_eq]
  exact h_le_peak.trans h_peak_ub

theorem alpha2_etaHat2_large_mono {lo hi : ℝ} (hlo : 3 / 10 < lo)
    (hlohi : lo ≤ hi) (hhi : hi ≤ 29 / 10) :
    StrictMonoOn (alpha2 etaHat2 (7 / 10)) (Icc lo hi) := by
  let g := linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000)
  have hu_lo : 0 < uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10)
      (29 / 10) := by
    dsimp [uLinExp]
    have hexp := taylor4_le_exp (x := (1363 / 1000 : ℝ)) (by norm_num) (by norm_num [expPoly9_def])
    norm_num [expPoly9_def] at hexp
    have hlog : Real.log (((201 / 1000 : ℝ) + 832 / 1000 * (29 / 10)) / (7 / 10)) < 1363 / 1000 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith
  have hu_hi : uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10) 10 < 0 := by
    dsimp [uLinExp]
    have hexp := exp_le_taylor4 (x := (1264 / 1000 : ℝ)) (by norm_num)
    norm_num [expPoly9_def] at hexp
    have hlog : 1264 / 1000 < Real.log (((201 / 1000 : ℝ) + 832 / 1000 * 10) / (7 / 10)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨m₁, hm₁_mem, _, hmono, _, _⟩ :=
    alpha2_linExp_modal (m₀ := lo) (m_lo := 29 / 10) (m_hi := 10) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by norm_num) hu_lo hu_hi
  intro m₁' hm₁' m₂' hm₂' h12
  rw [alpha2_def, alpha2_def, etaHat2_eq_large (hlo.trans_le hm₁'.1),
    etaHat2_eq_large (hlo.trans_le hm₂'.1)]
  exact hmono ⟨hm₁'.1, hm₁'.2.trans (hhi.trans hm₁_mem.1.le)⟩
    ⟨hm₂'.1, hm₂'.2.trans (hhi.trans hm₁_mem.1.le)⟩ h12

/-- **Lemma 4.3 (`le:toppen`), Item (B) for `etaHat2`**: there exists a unique critical point
`m₁ ∈ (3.03, 3.05)` (`m₁ ≈ 3.06` in the paper's rounded note) such that `α₂(etaHat2, 0.7)` is
strictly increasing on `(0.3, m₁]` and strictly decreasing on `[m₁, ∞)`. -/
theorem alpha2_etaHat2_modal :
    ∃ m₁ ∈ Ioo (303 / 100 : ℝ) (305 / 100),
      StrictMonoOn (alpha2 etaHat2 (7 / 10)) (Ioc (3 / 10) m₁) ∧
      StrictAntiOn (alpha2 etaHat2 (7 / 10)) (Ici m₁) := by
  let g := linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000)
  have hu_lo : 0 < uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10)
      (303 / 100) := by
    dsimp [uLinExp]
    have hexp := taylor4_le_exp (x := (849 / 625 : ℝ)) (by norm_num) (by norm_num [expPoly9_def])
    norm_num [expPoly9_def] at hexp
    have hlog : Real.log (((201 / 1000 : ℝ) + 832 / 1000 * (303 / 100)) / (7 / 10)) < 849 / 625 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith
  have hu_hi : uLinExp (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) (7 / 10)
      (305 / 100) < 0 := by
    dsimp [uLinExp]
    have hexp := exp_le_taylor4 (x := (6791 / 5000 : ℝ)) (by norm_num)
    norm_num [expPoly9_def] at hexp
    have hlog : 6791 / 5000 < Real.log (((201 / 1000 : ℝ) + 832 / 1000 * (305 / 100)) / (7 / 10)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨m₁, hm₁_mem, _, hmono, hanti, _⟩ :=
    alpha2_linExp_modal (m₀ := 3 / 10) (m_lo := 303 / 100) (m_hi := 305 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu_lo hu_hi
  refine ⟨m₁, hm₁_mem, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [alpha2_def, alpha2_def, etaHat2_eq_large hx.1, etaHat2_eq_large hy.1]
    exact hmono ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  · intro x hx y hy hxy
    have hx_gt : 3 / 10 < x := by linarith [hm₁_mem.1, hx.out]
    have hy_gt : 3 / 10 < y := hx_gt.trans hxy
    rw [alpha2_def, alpha2_def, etaHat2_eq_large hx_gt, etaHat2_eq_large hy_gt]
    exact hanti hx hy hxy

theorem etaHat1_eq_small {m : ℝ} (hm : m ≤ 3 / 10) :
    etaHat1 m = linExpShifted (404 / 1000) (324 / 1000) (-(1099 / 1000)) (2631 / 1000) m := by
  rw [etaHat1_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  dsimp [linExpShifted]; congr 1; congr 1; ring

theorem etaHat1_eq_large {m : ℝ} (hm : 3 / 10 < m) :
    etaHat1 m = linExpShifted (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000) m := by
  rw [etaHat1_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hm))]
  dsimp [linExpShifted]

/-- **Lemma 4.3 (`le:toppen`), Item (C) for `etaHat1` (`0 < m ≤ 0.3`)**: `α₁(etaHat1, 0.7, 0.7)`
is strictly decreasing on `(0, 0.3]`. -/
theorem alpha1_etaHat1_small_anti :
    StrictAntiOn (alpha1 etaHat1 (7 / 10) (7 / 10)) (Ioc 0 (3 / 10)) := by
  have hbase : StrictAntiOn
      (alpha1 (linExpShifted (404 / 1000) (324 / 1000) (-(1099 / 1000)) (2631 / 1000))
        (7 / 10) (7 / 10)) (Ioc 0 (3 / 10)) := by
    refine alpha1_linExp_small_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    have hexp := exp_le_taylor4 (x := -(-(1099 / 1000 : ℝ)) * (3 / 10) - 2631 / 1000)
      (by norm_num)
    norm_num [expPoly9_def] at hexp
    dsimp [linExpShifted]; nlinarith
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def,
    etaHat1_eq_small hm₁.2, etaHat1_eq_small hm₂.2]
  exact hbase hm₁ hm₂ h12

/-- **Lemma 4.3 (`le:toppen`), Item (C) for `etaHat1` (`m > 0.3`)**: `α₁(etaHat1, 0.7, 0.7)` is
strictly decreasing on `(0.3, ∞)`. -/
theorem alpha1_etaHat1_large_anti :
    StrictAntiOn (alpha1 etaHat1 (7 / 10) (7 / 10)) (Ioi (3 / 10)) ∧
      ∀ m > 3 / 10, alpha1 etaHat1 (7 / 10) (7 / 10) m <
        alpha1 (linExpShifted (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000))
          (7 / 10) (7 / 10) (3 / 10) := by
  let g := linExpShifted (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000)
  have hg_ub : ∀ m : ℝ, 3 / 10 ≤ m → g m ≤ (190 / 1000 + 681 / 1000 * (3 / 10)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1789 / 1000) := fun m hm ↦ by
    dsimp [g, linExpShifted]
    have h1 : ∀ r : ℝ, -(2048 / 1000 : ℝ) * r - 1789 / 1000 =
        -(2048 / 1000) * r + -(1789 / 1000) := fun r ↦ by ring
    have h_anti : StrictAntiOn
        (fun r : ℝ ↦ (190 / 1000 + 681 / 1000 * r) * Real.exp (-(2048 / 1000) * r))
        (Ici (3 / 10)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦
          (681 / 1000 - (2048 / 1000) * (190 / 1000 + 681 / 1000 * r)) *
            Real.exp (-(2048 / 1000) * r)) (convex_Ici (3 / 10)) ?_ (fun r hr ↦ ?_)
        (fun r hr ↦ ?_)
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
      · have hd1 : HasDerivAt (fun t : ℝ ↦ 190 / 1000 + 681 / 1000 * t) (681 / 1000) r :=
          ((hasDerivAt_const r _).add ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2048 / 1000) * t))
            (-(2048 / 1000) * Real.exp (-(2048 / 1000) * r)) r :=
          ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        exact ((hd1.mul hd2).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hr; change 3 / 10 < r at hr
        exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    have h_le := h_anti.antitoneOn (le_refl _) hm hm
    rw [h1 m, Real.exp_add, h1 (3 / 10), Real.exp_add]
    calc (190 / 1000 + 681 / 1000 * m) * (Real.exp (-(2048 / 1000) * m) * Real.exp (-(1789 / 1000)))
        = (190 / 1000 + 681 / 1000 * m) * Real.exp (-(2048 / 1000) * m) *
            Real.exp (-(1789 / 1000)) := by ring
      _ ≤ (190 / 1000 + 681 / 1000 * (3 / 10)) * Real.exp (-(2048 / 1000) * (3 / 10)) *
            Real.exp (-(1789 / 1000)) :=
          mul_le_mul_of_nonneg_right h_le (Real.exp_pos _).le
      _ = (190 / 1000 + 681 / 1000 * (3 / 10)) *
            (Real.exp (-(2048 / 1000) * (3 / 10)) * Real.exp (-(1789 / 1000))) := by ring
  have hδ_lb : ∀ m ≥ 3 / 10, 1 / 4 ≤ deltaReg4 g (7 / 10) (7 / 10) m := fun m hm ↦ by
    have h_e := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1789 / 1000) (by norm_num)
    norm_num [expPoly9_def] at h_e
    have hg1 : g m ≤ 5 / 100 := by nlinarith [hg_ub m hm]
    have hm1 : 1 ≤ m + 7 / 10 := by linarith
    have hdiv : g m / (m + 7 / 10) ≤ 5 / 100 :=
      div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
    dsimp [deltaReg4]; linarith
  have h_deriv_neg : (7 / 10 : ℝ) * (-(1 / 2) * Real.log 2) +
      ((681 / 1000) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
        (190 / 1000 + (681 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1)) *
        Real.exp (-(1789 / 1000)) < 0 := by
    have h_e1 : (2718281828 / 10 ^ 9 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h_e2 : (738905 / 10 ^ 5 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have h_inv1 : 1 / Real.exp 1 ≤ 368 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
    have h_inv2 : 4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2) ≤
        4 / ((2048 / 1000) ^ 2 * (738905 / 10 ^ 5)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h_e_d : Real.exp (-(1789 / 1000 : ℝ)) ≤ 168 / 1000 := by
      have h := exp_le_taylor4 (x := -(1789 / 1000 : ℝ)) (by norm_num)
      norm_num [expPoly9_def] at h; linarith
    have h_c1 : (681 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) ≤
        (681 / 1000) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * (738905 / 10 ^ 5))) :=
      mul_le_mul_of_nonneg_left h_inv2 (by norm_num)
    have h_c2 : (190 / 1000 + (681 / 1000) * (7 / 10)) * (2048 / 1000) /
        ((2048 / 1000) * Real.exp 1) ≤
        (190 / 1000 + (681 / 1000) * (7 / 10)) * (368 / 1000) := by
      rw [show (190 / 1000 + (681 / 1000 : ℝ) * (7 / 10)) * (2048 / 1000) /
          ((2048 / 1000) * Real.exp 1) =
          (190 / 1000 + (681 / 1000) * (7 / 10)) * (1 / Real.exp 1) by field_simp]
      exact mul_le_mul_of_nonneg_left h_inv1 (by norm_num)
    have h_br : ((681 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
        (190 / 1000 + (681 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1)) *
        Real.exp (-(1789 / 1000)) ≤ 9 / 100 := by
      have h_sum : (681 / 1000 : ℝ) * (2048 / 1000) * (4 / ((2048 / 1000) ^ 2 * Real.exp 1 ^ 2)) +
          (190 / 1000 + (681 / 1000) * (7 / 10)) * (2048 / 1000) / ((2048 / 1000) * Real.exp 1) ≤
          45 / 100 := by linarith
      nlinarith [Real.exp_pos (-(1789 / 1000 : ℝ))]
    linarith [Real.log_two_gt_d9]
  have hsg_exp : (1 - 7 / 10 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, lt_one_div (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hg_anti : StrictAntiOn (alpha1 g (7 / 10) (7 / 10)) (Ici (3 / 10)) :=
    alpha1_linExp_large_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsg_exp hδ_lb (by norm_num) (by norm_num) h_deriv_neg
  refine ⟨?_, fun m hm ↦ ?_⟩
  · intro m₁ hm₁ m₂ hm₂ h12
    rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def, etaHat1_eq_large hm₁,
      etaHat1_eq_large hm₂]
    exact hg_anti hm₁.le hm₂.le h12
  · have hm_eq : alpha1 etaHat1 (7 / 10) (7 / 10) m = alpha1 g (7 / 10) (7 / 10) m := by
      rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def, etaHat1_eq_large hm]
    rw [hm_eq]
    exact hg_anti le_rfl hm.le hm

/-- **Lemma 4.3 (`le:toppen`), Item (B) for `etaHat1` (`0 < m ≤ 0.3`)**: `α₂(etaHat1, 0.7)` is
strictly increasing on `(0, 0.3]`. -/
theorem alpha2_etaHat1_small_mono :
    StrictMonoOn (alpha2 etaHat1 (7 / 10)) (Ioc 0 (3 / 10)) := by
  have hbase : StrictMonoOn
      (alpha2 (linExpShifted (404 / 1000) (324 / 1000) (-(1099 / 1000)) (2631 / 1000)) (7 / 10))
      (Ioc 0 (3 / 10)) := by
    refine alpha2_linExp_small_strictMonoOn (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    have hexp := exp_le_taylor4 (x := -(-(1099 / 1000 : ℝ)) * (3 / 10) - 2631 / 1000)
      (by norm_num)
    norm_num [expPoly9_def] at hexp
    dsimp [linExpShifted]; nlinarith
  intro m₁ hm₁ m₂ hm₂ h12
  rw [alpha2_def, alpha2_def, etaHat1_eq_small hm₁.2, etaHat1_eq_small hm₂.2]
  exact hbase hm₁ hm₂ h12

/-- **Lemma 4.3 (`le:toppen`), Item (B) for `etaHat1` (`m > 0.3`)**: there exists a critical point
`m₁ ∈ (4.10, 4.12)` (`m₁ ≈ 4.11`) such that `α₂(etaHat1, 0.7)` is strictly increasing on
`(0.3, m₁]` and strictly decreasing on `[m₁, ∞)`. -/
theorem alpha2_etaHat1_modal :
    ∃ m₁ ∈ Ioo (41 / 10 : ℝ) (412 / 100),
      StrictMonoOn (alpha2 etaHat1 (7 / 10)) (Ioc (3 / 10) m₁) ∧
      StrictAntiOn (alpha2 etaHat1 (7 / 10)) (Ici m₁) := by
  let g := linExpShifted (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000)
  have hu_lo : 0 < uLinExp (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000) (7 / 10)
      (41 / 10) := by
    dsimp [uLinExp]
    have hexp := taylor4_le_exp (x := (7257 / 5000 : ℝ)) (by norm_num) (by norm_num [expPoly9_def])
    norm_num [expPoly9_def] at hexp
    have hlog : Real.log (((190 / 1000 : ℝ) + 681 / 1000 * (41 / 10)) / (7 / 10)) < 7257 / 5000 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith
  have hu_hi : uLinExp (681 / 1000) (190 / 1000) (2048 / 1000) (1789 / 1000) (7 / 10)
      (412 / 100) < 0 := by
    dsimp [uLinExp]
    have hexp := exp_le_taylor4 (x := (14513 / 10000 : ℝ)) (by norm_num)
    norm_num [expPoly9_def] at hexp
    have hlog : 14513 / 10000 <
        Real.log (((190 / 1000 : ℝ) + 681 / 1000 * (412 / 100)) / (7 / 10)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨m₁, hm₁_mem, _, hmono, hanti, _⟩ :=
    alpha2_linExp_modal (m₀ := 3 / 10) (m_lo := 41 / 10) (m_hi := 412 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu_lo hu_hi
  refine ⟨m₁, hm₁_mem, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [alpha2_def, alpha2_def, etaHat1_eq_large hx.1, etaHat1_eq_large hy.1]
    exact hmono ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  · intro x hx y hy hxy
    have hx_gt : 3 / 10 < x := by linarith [hm₁_mem.1, hx.out]
    have hy_gt : 3 / 10 < y := hx_gt.trans hxy
    rw [alpha2_def, alpha2_def, etaHat1_eq_large hx_gt, etaHat1_eq_large hy_gt]
    exact hanti hx hy hxy

end Params

end Papers.arxiv_2311_16735

