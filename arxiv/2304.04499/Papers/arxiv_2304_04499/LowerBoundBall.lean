module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04499.Defs
public import Papers.arxiv_2304_04499.LocalClustering
public import Papers.arxiv_2304_04499.EnergyAndPositivity
public import Papers.arxiv_2304_04499.LowerBound
public import Mathlib.MeasureTheory.Function.EssSup
import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
import Papers.arxiv_2304_04499.SubcubeCover

/-! # Section 3: Full-Ball Quantitative Lower Bound (`lem3_1_ball`)

Formalizes the full-ball density upgrade `lem3_1_ball` of Lemma 3.1 from
Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`): lifts positivity density on `B_ρ(x₀)` to a
quantitative lower bound on `essInf_{B_{ρ/2}(x₀)} u` via `exists_dense_openCube_of_ball`,
`lem3_1`, and an 8-step radial `lem2_3` chain (`lem3_1_ball_chain`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Topology

private lemma volume_real_ball_eq_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

private lemma volume_real_ball_unit_pos_ball (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

private lemma essInf_ball_ge_of_ae_le_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (ball x₀ r), m ≤ f x) :
    m ≤ essInf f (volume.restrict (ball x₀ r)) := by
  have hne : volume.restrict (ball x₀ r) ≠ 0 := by
    intro h0
    have := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (ball x₀ r)) h0
    rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at this
    exact (measure_ball_pos volume x₀ hr).ne' this
  exact le_essInf_of_ae_le m h (isCoboundedUnder_ge_ae_of_ne_zero hne f)

private lemma lem3_1_ball_chain {n : ℕ} {p qΦ qDG s A c : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1} {x₀ z_Φ z : EuclideanSpace ℝ (Fin n)}
    {ρ α_s η₂ m_start : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hρ : 0 < ρ) (h8R : ball x₀ (8 * ρ) ⊆ ball z_Φ R) (hzΩ : ball z_Φ R ⊆ (Ω : Set _))
    (hη₂ : η₂ ∈ Ioo (0 : ℝ) 1) (hα_s_eq : α_s = (1 / 2 : ℝ) ^ n)
    (hlem23_step : ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ → IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < r → ball xBar r ⊆ ball ρCenter ρ → ball ρCenter (8 * ρ) ⊆ (Ω : Set _) →
        ball xBar (3 * r / 2) ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
        0 < k → lam r * k ≤ r ^ (-(n : ℝ) / s) →
        α_s * volume.real (ball xBar (r / 2)) ≤
          (volume.restrict (ball xBar (r / 2))).real {x | lam r * k ≤ W1p.value u x} →
        lam r * k ≤ r / η₂ ∨
          ∀ᵐ x ∂volume.restrict (ball xBar r), η₂ * (lam r * k) ≤ W1p.value u x)
    (hz_dist : dist z x₀ < ρ) (hlam_half_pos : 0 < lam (ρ / 2))
    (hm_start_pos : 0 < m_start)
    (hm_start_ae : ∀ᵐ x ∂volume.restrict (ball z (ρ / 4)), m_start ≤ W1p.value u x)
    (hm_start_upper : m_start ≤ (ρ / 2) ^ (-(n : ℝ) / s))
    (hlow8 : ρ < η₂ ^ 8 * m_start) :
    ∀ᵐ x ∂volume.restrict (ball x₀ (ρ / 2)), η₂ ^ 8 * m_start ≤ W1p.value u x := by
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun t => z + ((t : ℝ) / 8) • (x₀ - z)
  have hchain : ∀ t ≤ 8,
      ∀ᵐ x ∂volume.restrict (ball (w t) (if t = 0 then ρ / 4 else ρ / 2)),
        η₂ ^ t * m_start ≤ W1p.value u x := by
    intro t ht
    induction t with
    | zero =>
      simpa only [w, Nat.cast_zero, zero_div, zero_smul, add_zero, ↓reduceIte, pow_zero,
        one_mul] using hm_start_ae
    | succ k ih =>
      have hk_ae := ih (Nat.le_of_succ_le ht)
      have hstep_sub : ball (w (k + 1)) (ρ / 8) ⊆
          ball (w k) (if k = 0 then ρ / 4 else ρ / 2) := fun y hy => by
        have hw_diff : w (k + 1) - w k = (1 / 8 : ℝ) • (x₀ - z) := by
          dsimp only [w]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1; push_cast; ring
        have hd : dist (w (k + 1)) (w k) < ρ / 8 := by
          rw [dist_eq_norm, hw_diff, norm_smul, Real.norm_of_nonneg (by norm_num),
            ← dist_eq_norm, dist_comm]
          linarith
        have hle : ρ / 4 ≤ if k = 0 then ρ / 4 else ρ / 2 := by split_ifs <;> linarith
        rw [mem_ball] at hy ⊢; linarith [dist_triangle y (w (k + 1)) (w k)]
      have hw1_dist : dist (w (k + 1)) x₀ < ρ := by
        have hw_sub : w (k + 1) - x₀ = (1 - ((k + 1 : ℕ) : ℝ) / 8) • (z - x₀) := by
          dsimp only [w]
          rw [add_sub_right_comm, ← neg_sub z x₀, smul_neg, ← neg_smul]
          conv_lhs => lhs; rw [← one_smul ℝ (z - x₀)]
          rw [← add_smul, ← sub_eq_add_neg]
        have hk8 : ((k + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast ht
        rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        have h1 : 1 - ((k + 1 : ℕ) : ℝ) / 8 ≤ 1 := sub_le_self 1 (by positivity)
        nlinarith [dist_nonneg (x := z) (y := x₀)]
      have h8_w : ball (w (k + 1)) (8 * (ρ / 2)) ⊆ (Ω : Set _) := fun y hy => h8Ω <| by
        rw [mem_ball] at hy ⊢; linarith [dist_triangle y (w (k + 1)) x₀]
      have h32_w : ball (w (k + 1)) (3 * (ρ / 2) / 2) ⊆ ball z_Φ R := fun y hy => h8R <| by
        rw [mem_ball] at hy ⊢; linarith [dist_triangle y (w (k + 1)) x₀]
      let m_k : ℝ := η₂ ^ k * m_start
      have hm_k_pos : 0 < m_k := mul_pos (pow_pos hη₂.1 k) hm_start_pos
      have hk_step : 0 < m_k / lam (ρ / 2) := div_pos hm_k_pos hlam_half_pos
      have hup_step : lam (ρ / 2) * (m_k / lam (ρ / 2)) ≤ (ρ / 2) ^ (-(n : ℝ) / s) := by
        rw [mul_div_cancel₀ _ hlam_half_pos.ne']
        exact (mul_le_of_le_one_left hm_start_pos.le (pow_le_one₀ hη₂.1.le hη₂.2.le)).trans
          hm_start_upper
      have hdens_step : α_s * volume.real (ball (w (k + 1)) ((ρ / 2) / 2)) ≤
          (volume.restrict (ball (w (k + 1)) ((ρ / 2) / 2))).real
            {x | lam (ρ / 2) * (m_k / lam (ρ / 2)) ≤ W1p.value u x} := by
        rw [mul_div_cancel₀ _ hlam_half_pos.ne', show (ρ / 2) / 2 = ρ / 4 by ring]
        have : IsFiniteMeasure (volume.restrict (ball (w (k + 1)) (ρ / 4))) :=
          isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
        have : IsFiniteMeasure (volume.restrict (ball (w (k + 1)) (ρ / 8))) :=
          isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
        have hfull : (volume.restrict (ball (w (k + 1)) (ρ / 8))).real
            {x | m_k ≤ W1p.value u x} = volume.real (ball (w (k + 1)) (ρ / 8)) := by
          rw [measureReal_congr (s := {x | m_k ≤ W1p.value u x}) (t := univ)
            ((ae_restrict_of_ae_restrict_of_subset hstep_sub hk_ae).mono fun x hx =>
              ⟨fun _ => mem_univ x, fun _ => hx⟩),
            measureReal_restrict_apply_univ]
        have hvol_ratio : volume.real (ball (w (k + 1)) (ρ / 8)) =
            α_s * volume.real (ball (w (k + 1)) (ρ / 4)) := by
          rw [volume_real_ball_eq_ball (w (k + 1)) (by positivity),
            volume_real_ball_eq_ball (w (k + 1)) (by positivity), hα_s_eq,
            show ρ / 8 = (1 / 2 : ℝ) * (ρ / 4) by ring, mul_pow]
          ring
        rw [← hvol_ratio, ← hfull, measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl _)
      rcases hlem23_step hΦ hDG hPhiLam hu_nn (half_pos hρ) subset_rfl h8_w h32_w hzΩ hk_step
          hup_step hdens_step with hbad | hgood
      · rw [mul_div_cancel₀ _ hlam_half_pos.ne'] at hbad
        have hηm : η₂ * m_k ≤ ρ / 2 := (le_div_iff₀' hη₂.1).1 hbad
        have hpow : η₂ ^ 8 ≤ η₂ ^ (k + 1) :=
          pow_le_pow_of_le_one hη₂.1.le hη₂.2.le ht
        have h8m : η₂ ^ 8 * m_start ≤ η₂ * m_k := by
          calc η₂ ^ 8 * m_start ≤ η₂ ^ (k + 1) * m_start :=
                mul_le_mul_of_nonneg_right hpow hm_start_pos.le
            _ = η₂ * m_k := by dsimp only [m_k]; rw [pow_succ]; ring
        linarith
      · rw [mul_div_cancel₀ _ hlam_half_pos.ne'] at hgood
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ,
          mul_assoc] using hgood.mono fun x hx => hx.trans_eq' (by dsimp only [m_k]; ring)
  have hw8 : w 8 = x₀ := by dsimp only [w]; norm_num
  simpa only [hw8, OfNat.ofNat_ne_zero, ↓reduceIte] using hchain 8 le_rfl

/-- **Lemma 3.1 (full-ball density variant)**: if `|{B_ρ(x₀) : u ≥ N}| ≥ α |B_ρ(x₀)|` in addition
to `(∫_{B_{2ρ}(x₀)} u^s)^{1/s} ≤ d`, then either `α ^ τ ≤ C₂ * ρ / (N * λ(ρ))` or
`α ^ τ ≤ (C₂ / (N * λ(ρ))) * essInf u (volume.restrict (ball x₀ (ρ / 2)))`, with `τ > 0`
depending solely on the structural data and `C₂ > 0` depending on the structural data and `d`. -/
theorem lem3_1_ball {n : ℕ} [NeZero n] {p qΦ qDG s A c b : ℝ}
    (hp : 1 < p) (hqDG : 1 < qDG) (hs : 0 < s) (hA : 0 < A) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {d : ℝ}, 0 ≤ d → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {x₀ z_Φ : EuclideanSpace ℝ (Fin n)} {ρ N α : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ →
        IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        HasLambdaDecay R lam b →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < ρ →
        ball x₀ (8 * ρ) ⊆ ball z_Φ R →
        ball z_Φ R ⊆ (Ω : Set _) →
        IntegrableOn (fun x => (W1p.value u x) ^ s) (ball x₀ (2 * ρ)) volume →
        (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) ^ (1 / s) ≤ d →
        0 < N →
        α ∈ Ioo (0 : ℝ) 1 →
        α * volume.real (ball x₀ ρ) ≤
          (volume.restrict (ball x₀ ρ)).real {x | N ≤ W1p.value u x} →
        α ^ τ ≤ C₂ * ρ / (N * lam ρ) ∨
          α ^ τ ≤ (C₂ / (N * lam ρ)) *
            essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) := by
  obtain ⟨τ, hτ_pos, hlem31⟩ := lem3_1 (n := n) (qΦ := qΦ) hp hqDG hs hA hc hb
  let α_s : ℝ := (1 / 2 : ℝ) ^ n
  have hα_s : α_s ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n)⟩
  obtain ⟨η₂, hη₂, hlem23_step⟩ := lem2_3 (n := n) (p := p) (qΦ := qΦ) (qDG := qDG)
    (s := s) (A := A) (c := c) hα_s hp hqDG hA hc
  let τ_b : ℝ := max τ (1 / s)
  have hτ_b_pos : 0 < τ_b := lt_of_lt_of_le hτ_pos (le_max_left _ _)
  let m_cov2 : ℕ := Nat.ceil (8 * Real.sqrt n) + 1
  have hm_cov2_pos : 0 < m_cov2 := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h8sqrt_lt : 8 * Real.sqrt n < m_cov2 := by
    dsimp only [m_cov2]; push_cast; linarith [Nat.le_ceil (8 * Real.sqrt n)]
  have hm_gt4 : (4 : ℝ) < m_cov2 := by
    have : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos n)
    linarith
  let c_sub : ℝ := (4 / (m_cov2 : ℝ)) ^ n
  have hc_sub_mem : c_sub ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 hm_gt4)
      (NeZero.ne n)⟩
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := volume_real_ball_unit_pos_ball n
  refine ⟨τ_b, hτ_b_pos, fun {d} hd => ?_⟩
  obtain ⟨C₂, hC₂_pos, hlem31d⟩ := hlem31 hd
  let dTilde₁ : ℝ := d * ω ^ (-(1 / s))
  have hdTilde₁_nn : 0 ≤ dTilde₁ := mul_nonneg hd (Real.rpow_nonneg hω.le _)
  let C_pre : ℝ := max ((C₂ / c_sub ^ τ) * (2 : ℝ) ^ b) (1 + dTilde₁)
  have hC_pre_ge1 : 1 ≤ C_pre := le_trans (by linarith) (le_max_right _ _)
  have hC_pre_pos : 0 < C_pre := zero_lt_one.trans_le hC_pre_ge1
  let C_b : ℝ := C_pre / η₂ ^ 8
  have hC_b_pos : 0 < C_b := div_pos hC_pre_pos (pow_pos hη₂.1 8)
  refine ⟨C_b, hC_b_pos, fun {Φ Ω R lam u x₀ z_Φ ρ N α} hΦ hDG hPhiLam hLamDec hu_nn
      hρ h8R hzΩ hint_s hd_le hN hα hmeas => ?_⟩
  have h8ρ_R : dist x₀ z_Φ + 8 * ρ ≤ R :=
    dist_add_le_of_ball_subset_ball (mul_pos (by norm_num) hρ) h8R
  have hρ_lt_R : ρ < R := by linarith [dist_nonneg (x := x₀) (y := z_Φ)]
  have hlam_ρ : 0 < lam ρ := hPhiLam.lam_pos ⟨hρ, hρ_lt_R⟩
  have hlam_ρ_le : lam ρ ≤ 1 := hPhiLam.lam_le_one ⟨hρ, hρ_lt_R⟩
  by_cases hlow : α ^ τ_b ≤ C_b * ρ / (N * lam ρ)
  · exact Or.inl hlow
  push Not at hlow
  right
  have hlow_mul : C_b * ρ < α ^ τ_b * N * lam ρ := by
    rw [div_lt_iff₀ (mul_pos hN hlam_ρ)] at hlow; linarith
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hge_m : MeasurableSet {x | N ≤ W1p.value u x} := measurableSet_le measurable_const hm_u
  obtain ⟨c_i, z, ⟨hz_Qi, hz_B⟩, hQi_ball, hQi_dense⟩ := exists_dense_openCube_of_ball
    x₀ hρ hm_cov2_pos hge_m hα.1 hmeas
  let QiS : Set (EuclideanSpace ℝ (Fin n)) := (openCube c_i (ρ / m_cov2) : Set _)
  have hQi_sub_ball : QiS ⊆ ball z (ρ / 4) := fun x hx => by
    have h1 := mem_ball.1 (hQi_ball hx)
    have h2 : 2 * Real.sqrt n * (ρ / m_cov2) < ρ / 4 := by
      calc 2 * Real.sqrt n * (ρ / m_cov2) = 2 * (Real.sqrt n * ρ / m_cov2) := by ring
        _ < 2 * (Real.sqrt n * ρ / (8 * Real.sqrt n)) := by gcongr
        _ = ρ / 4 := by field_simp [(Real.sqrt_pos.2 hn_pos).ne']; norm_num
    rw [mem_ball]; linarith
  have hdens_z : (c_sub * α) * volume.real (ball z ((ρ / 2) / 2)) ≤
      (volume.restrict (ball z ((ρ / 2) / 2))).real {x | N ≤ W1p.value u x} := by
    rw [show (ρ / 2) / 2 = ρ / 4 by ring]
    have : IsFiniteMeasure (volume.restrict QiS) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball z (ρ / 4))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hvolQi : volume.real QiS = (2 * (ρ / m_cov2)) ^ n := by
      dsimp only [QiS]
      rw [measureReal_def, volume_openCube c_i (div_pos hρ (by positivity)),
        ENNReal.toReal_ofReal (by positivity)]
    have hvolB : volume.real (ball z (ρ / 4)) = ω * (ρ / 4) ^ n := by
      rw [volume_real_ball_eq_ball z (by positivity)]; ring
    have hcoeff : (c_sub * α) * volume.real (ball z (ρ / 4)) =
        (α * ω / 2 ^ n) * volume.real QiS := by
      rw [hvolB, hvolQi]; dsimp only [c_sub]; simp only [div_pow, mul_pow]; field_simp
    have hmono1 : (volume.restrict QiS).real (ball x₀ ρ ∩ {x | N ≤ W1p.value u x}) ≤
        (volume.restrict QiS).real {x | N ≤ W1p.value u x} :=
      measureReal_mono inter_subset_right (measure_ne_top _ _)
    have hmono2 : (volume.restrict QiS).real {x | N ≤ W1p.value u x} ≤
        (volume.restrict (ball z (ρ / 4))).real {x | N ≤ W1p.value u x} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_mono hQi_sub_ball le_rfl _)
    exact hcoeff ▸ hQi_dense.trans (hmono1.trans hmono2)
  have hz_dist : dist z x₀ < ρ := mem_ball.1 hz_B
  have hz8R : ball z (8 * (ρ / 2)) ⊆ ball z_Φ R := fun y hy => h8R <| by
    rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
  have hz2ρ : ball z (2 * (ρ / 2)) ⊆ ball x₀ (2 * ρ) := fun y hy => by
    rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
  have hint_z : IntegrableOn (fun x => (W1p.value u x) ^ s) (ball z (2 * (ρ / 2))) volume :=
    hint_s.mono_set hz2ρ
  have hd_z : (∫ x in ball z (2 * (ρ / 2)), (W1p.value u x) ^ s ∂volume) ^ (1 / s) ≤ d := by
    have hb2ρ : ball x₀ (2 * ρ) ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans h8Ω
    have hnn : 0 ≤ᵐ[volume.restrict (ball x₀ (2 * ρ))] fun x => (W1p.value u x) ^ s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hb2ρ hu_nn] with x hx
      exact Real.rpow_nonneg hx s
    have hmono := setIntegral_mono_set hint_s hnn hz2ρ.eventuallySubset
    have hnn_z : 0 ≤ ∫ x in ball z (2 * (ρ / 2)), (W1p.value u x) ^ s ∂volume :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hz2ρ hnn)
    exact (Real.rpow_le_rpow hnn_z hmono (one_div_nonneg.2 hs.le)).trans hd_le
  have hα_z : c_sub * α ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hc_sub_mem.1 hα.1, by nlinarith [hc_sub_mem.1, hc_sub_mem.2, hα.1, hα.2]⟩
  have hlam_half_le : lam ρ * (2 : ℝ) ^ (-b) ≤ lam (ρ / 2) := by
    have h2 := ((hasLambdaDecay_iff _ _ _).mp hLamDec).2 (half_pos hρ) (half_lt_self hρ) hρ_lt_R
    refine (le_of_eq ?_).trans h2
    rw [show (ρ / 2) / ρ = (2 : ℝ)⁻¹ by field_simp, Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two]
  have hlam_half_pos : 0 < lam (ρ / 2) :=
    hPhiLam.lam_pos ⟨half_pos hρ, (half_lt_self hρ).trans hρ_lt_R⟩
  have hα_τb_le : α ^ τ_b ≤ α ^ τ :=
    Real.rpow_le_rpow_of_exponent_ge hα.1 hα.2.le (le_max_left _ _)
  rcases hlem31d hΦ hDG hPhiLam hLamDec hu_nn (half_pos hρ) hz8R hzΩ hint_z hd_z hN hα_z
      hdens_z with hbad | hgood
  · exfalso
    have h1 : α ^ τ_b ≤ C_b * ρ / (N * lam ρ) := by
      calc α ^ τ_b ≤ α ^ τ := hα_τb_le
        _ = (c_sub * α) ^ τ / c_sub ^ τ := by
            rw [Real.mul_rpow hc_sub_mem.1.le hα.1.le,
              mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc_sub_mem.1 τ).ne']
        _ ≤ (C₂ * (ρ / 2) / (N * lam (ρ / 2))) / c_sub ^ τ :=
            div_le_div_of_nonneg_right hbad (Real.rpow_pos_of_pos hc_sub_mem.1 τ).le
        _ ≤ (C₂ * ρ / (N * (lam ρ * (2 : ℝ) ^ (-b)))) / c_sub ^ τ := by
            gcongr; linarith
        _ = ((C₂ / c_sub ^ τ) * (2 : ℝ) ^ b) * ρ / (N * lam ρ) := by
            rw [Real.rpow_neg zero_le_two]; field_simp [hN.ne', hlam_ρ.ne']
        _ ≤ C_pre * ρ / (N * lam ρ) := by
            gcongr; exact le_max_left _ _
        _ ≤ C_b * ρ / (N * lam ρ) := by
            gcongr; dsimp only [C_b]
            exact le_div_self hC_pre_pos.le (pow_pos hη₂.1 8) (pow_le_one₀ hη₂.1.le hη₂.2.le)
    exact (not_le_of_gt hlow) h1
  · let m_start : ℝ := α ^ τ_b * N * lam ρ / C_pre
    have hm_start_pos : 0 < m_start := by positivity [hα.1]
    have hm_start_ess : m_start ≤ essInf (W1p.value u) (volume.restrict (ball z (ρ / 4))) := by
      have h1 : m_start * C₂ ≤ c_sub ^ τ * α ^ τ * N * lam (ρ / 2) := by
        calc m_start * C₂
            = α ^ τ_b * N * lam ρ * (C₂ / C_pre) := by dsimp only [m_start]; ring
          _ ≤ α ^ τ * N * (lam (ρ / 2) * (2 : ℝ) ^ b) *
                (C₂ / ((C₂ / c_sub ^ τ) * (2 : ℝ) ^ b)) := by
              have hdiv : C₂ / C_pre ≤ C₂ / ((C₂ / c_sub ^ τ) * (2 : ℝ) ^ b) :=
                div_le_div_of_nonneg_left hC₂_pos.le (by positivity [hc_sub_mem.1])
                  (le_max_left _ _)
              have hlam2 : lam ρ ≤ lam (ρ / 2) * (2 : ℝ) ^ b := by
                rw [Real.rpow_neg zero_le_two] at hlam_half_le
                exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos two_pos b)).1 hlam_half_le
              have hατ_nn : 0 ≤ α ^ τ := Real.rpow_nonneg hα.1.le τ
              have hlam2_nn : 0 ≤ lam (ρ / 2) * (2 : ℝ) ^ b :=
                mul_nonneg hlam_half_pos.le (Real.rpow_nonneg zero_le_two b)
              have hprod : α ^ τ_b * N * lam ρ ≤ α ^ τ * N * (lam (ρ / 2) * (2 : ℝ) ^ b) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hα_τb_le hN.le) hlam2 hlam_ρ.le
                  (mul_nonneg hατ_nn hN.le)
              exact mul_le_mul hprod hdiv (div_nonneg hC₂_pos.le hC_pre_pos.le)
                (mul_nonneg (mul_nonneg hατ_nn hN.le) hlam2_nn)
          _ = c_sub ^ τ * α ^ τ * N * lam (ρ / 2) := by
              field_simp [(Real.rpow_pos_of_pos hc_sub_mem.1 τ).ne',
                (Real.rpow_pos_of_pos two_pos b).ne']
      have h2 : (c_sub * α) ^ τ * (N * lam (ρ / 2)) / C₂ ≤
          essInf (W1p.value u) (volume.restrict (ball z (ρ / 4))) := by
        rw [show ρ / 2 / 2 = ρ / 4 by ring] at hgood
        rw [div_le_iff₀ hC₂_pos]
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hN hlam_half_pos)] at hgood
        linarith
      refine le_trans ?_ h2
      rw [le_div_iff₀ hC₂_pos, Real.mul_rpow hc_sub_mem.1.le hα.1.le]
      linarith
    have hm_start_ae : ∀ᵐ x ∂volume.restrict (ball z (ρ / 4)), m_start ≤ W1p.value u x := by
      have hbz_Ω : ball z (ρ / 4) ⊆ (Ω : Set _) := fun y hy => h8Ω <| by
        rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
      have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (ball z (ρ / 4)), m ≤ W1p.value u x :=
        ⟨0, ae_restrict_of_ae_restrict_of_subset hbz_Ω hu_nn⟩
      exact (ae_essInf_le_of_bddBelow hbdd).mono fun x hx => hm_start_ess.trans hx
    have hm_start_upper : m_start ≤ (ρ / 2) ^ (-(n : ℝ) / s) := by
      have hvolB : volume.real (ball x₀ ρ) = ω * ρ ^ n := by
        rw [volume_real_ball_eq_ball x₀ hρ]; ring
      have hb2ρ : ball x₀ (2 * ρ) ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans h8Ω
      have hsub_s : ball x₀ ρ ∩ {x | N ≤ W1p.value u x} ⊆ ball x₀ (2 * ρ) :=
        inter_subset_left.trans (ball_subset_ball (by linarith))
      have hint_ae : 0 ≤ᵐ[volume.restrict (ball x₀ (2 * ρ))] fun x => (W1p.value u x) ^ s := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hb2ρ hu_nn] with x hx
        exact Real.rpow_nonneg hx s
      have hN_pow : α * ω * ρ ^ n * N ^ s ≤
          ∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume := by
        have h1 : N ^ s * (volume.restrict (ball x₀ ρ)).real {x | N ≤ W1p.value u x} =
            ∫ _x in ball x₀ ρ ∩ {x | N ≤ W1p.value u x}, N ^ s ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_restrict_apply hge_m,
            inter_comm]
        have h2 : ∫ _x in ball x₀ ρ ∩ {x | N ≤ W1p.value u x}, N ^ s ∂volume ≤
            ∫ x in ball x₀ ρ ∩ {x | N ≤ W1p.value u x}, (W1p.value u x) ^ s ∂volume := by
          refine integral_mono_ae (integrableOn_const ((measure_mono inter_subset_left).trans_lt
            measure_ball_lt_top).ne) (hint_s.mono_set hsub_s) ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball.inter hge_m)] with x hx
          exact Real.rpow_le_rpow hN.le hx.2 hs.le
        have h3 : ∫ x in ball x₀ ρ ∩ {x | N ≤ W1p.value u x}, (W1p.value u x) ^ s ∂volume ≤
            ∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume :=
          setIntegral_mono_set hint_s hint_ae hsub_s.eventuallySubset
        calc α * ω * ρ ^ n * N ^ s = N ^ s * (α * volume.real (ball x₀ ρ)) := by rw [hvolB]; ring
          _ ≤ N ^ s * (volume.restrict (ball x₀ ρ)).real {x | N ≤ W1p.value u x} :=
              mul_le_mul_of_nonneg_left hmeas (Real.rpow_nonneg hN.le s)
          _ ≤ _ := h1.trans_le (h2.trans h3)
      have hdiv_s : α * N ^ s ≤
          (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) / (ω * ρ ^ n) :=
        (le_div_iff₀ (by positivity)).2 (by linarith)
      have hrp := (Real.rpow_le_rpow (by positivity [hα.1]) hdiv_s
        (one_div_nonneg.2 hs.le)).trans_eq (Real.div_rpow (integral_nonneg_of_ae hint_ae)
        (by positivity) (1 / s))
      rw [Real.mul_rpow hα.1.le (Real.rpow_nonneg hN.le s), ← Real.rpow_mul hN.le,
        mul_one_div_cancel hs.ne', Real.rpow_one] at hrp
      have hden : (ω * ρ ^ n) ^ (1 / s) = ω ^ (1 / s) * ρ ^ ((n : ℝ) / s) := by
        rw [Real.mul_rpow hω.le (pow_nonneg hρ.le n), ← Real.rpow_natCast ρ n,
          ← Real.rpow_mul hρ.le, mul_one_div]
      have hα_N : α ^ (1 / s) * N ≤ dTilde₁ * ρ ^ (-(n : ℝ) / s) := by
        refine hrp.trans ?_
        rw [hden, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hω.le, ← Real.rpow_neg hρ.le, neg_div]
        exact (mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq (by
          dsimp only [dTilde₁]; ring)
      have hα_bd : α ^ τ_b ≤ α ^ (1 / s) :=
        Real.rpow_le_rpow_of_exponent_ge hα.1 hα.2.le (le_max_right _ _)
      have hρ_rpow : ρ ^ (-(n : ℝ) / s) ≤ (ρ / 2) ^ (-(n : ℝ) / s) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hρ) (half_le_self hρ.le)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hn_pos.le) hs.le)
      calc m_start = (α ^ τ_b * N * lam ρ) / C_pre := rfl
        _ ≤ (α ^ (1 / s) * N * 1) / (1 + dTilde₁) := by
            refine div_le_div₀ ?_ ?_ (by linarith) (le_max_right _ _)
            · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hα.1.le _) hN.le) zero_le_one
            · exact mul_le_mul (mul_le_mul_of_nonneg_right hα_bd hN.le) hlam_ρ_le hlam_ρ.le
                (mul_nonneg (Real.rpow_nonneg hα.1.le _) hN.le)
        _ ≤ (dTilde₁ * (ρ / 2) ^ (-(n : ℝ) / s)) / (1 + dTilde₁) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_right
              (hα_N.trans (mul_le_mul_of_nonneg_left hρ_rpow hdTilde₁_nn)) (by linarith)
        _ = (dTilde₁ / (1 + dTilde₁)) * (ρ / 2) ^ (-(n : ℝ) / s) := by ring
        _ ≤ 1 * (ρ / 2) ^ (-(n : ℝ) / s) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith))
              (Real.rpow_nonneg (half_pos hρ).le _)
        _ = _ := one_mul _
    have hlow8 : ρ < η₂ ^ 8 * m_start := by
      rw [show η₂ ^ 8 * m_start = α ^ τ_b * N * lam ρ / C_b by
        dsimp only [m_start, C_b]; field_simp [hη₂.1.ne', hC_pre_pos.ne']]
      exact (lt_div_iff₀ hC_b_pos).2 (by linarith [hlow_mul])
    have h8_ae := lem3_1_ball_chain hΦ hDG hPhiLam hu_nn hρ h8R hzΩ hη₂ rfl hlem23_step
      hz_dist hlam_half_pos hm_start_pos hm_start_ae hm_start_upper hlow8
    have hess := essInf_ball_ge_of_ae_le_ball x₀ (half_pos hρ) h8_ae
    have h_eq : α ^ τ_b * (N * lam ρ) / C_b = η₂ ^ 8 * m_start := by
      dsimp only [m_start, C_b]; field_simp [hη₂.1.ne', hC_pre_pos.ne']
    rw [← h_eq, div_le_iff₀ hC_b_pos] at hess
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hN hlam_ρ)]
    linarith

end Papers.arxiv_2304_04499
