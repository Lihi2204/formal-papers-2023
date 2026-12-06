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
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
import Papers.arxiv_2304_04499.LowerBoundBall
import Papers.arxiv_2304_04499.LocalClustering
import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Section 3: Weak Harnack Inequality and Non-Vacuity Witness

Formalizes the main weak Harnack inequality of Savchenko–Skrypnik–Yevgenieva
(`arXiv:2304.04499`, Theorem 1.1) and provides a non-degenerate non-vacuity witness:
- `weakHarnack`: weak Harnack inequality for nonnegative `u ∈ DG^-_Φ(Ω)` under `(Φ)`, `(Φ_λ)`,
  `(λ)`, and `u ∈ L^s(B_{2ρ}(x₀))` (`s > 0`, `B_{8ρ}(x₀) ⊆ B_R(z_Φ) ⊆ Ω`).
- `weakHarnack_locallyIntegrable`: specialization under `u ∈ L^s_{loc}(Ω)` with `s ≥ q - p` and
  `B_{8ρ}(x₀) ⊆ B_R(x₀) ⊆ Ω`.
- `weakHarnack_affine_witness`: explicit non-constant affine witness `u(x) = x₀ + 10` on
  `Ω = B_4(0) ⊆ ℝ²` with spatially varying `Φ(x, v) = (1 + ‖x‖² / 16) v²`, proving joint
  consistency of all structural and local-integrability hypotheses.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Topology

private lemma essInf_ball_ge_of_ae_le_wh {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (ball x₀ r), m ≤ f x) :
    m ≤ essInf f (volume.restrict (ball x₀ r)) := by
  have hne : volume.restrict (ball x₀ r) ≠ 0 := by
    intro h0
    have := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (ball x₀ r)) h0
    rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at this
    exact (measure_ball_pos volume x₀ hr).ne' this
  exact le_essInf_of_ae_le m h (isCoboundedUnder_ge_ae_of_ne_zero hne f)

private lemma volume_real_ball_eq_wh {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-! ## Section 3: Weak Harnack Inequality (`th1.1`) -/

/-- Weak Harnack inequality for nonnegative `u ∈ DG^-_Φ(Ω)` under `(Φ)`, `(Φ_λ)`, `(λ)`, and
`L^s(B_{2ρ}(x₀))` integrability (`s > 0`): there exists `θ > 0` depending only on the structural
data and `C > 0` depending on the structural data and `d` such that `(u + ρ)^θ ∈ L¹(B_ρ(x₀))`
and `(⨍_{B_ρ(x₀)} (u + ρ)^θ)^{1/θ} ≤ (C / λ(ρ)) (essInf_{B_{ρ/2}(x₀)} u + ρ)`. -/
theorem weakHarnack {n : ℕ} [NeZero n] {p qΦ qDG s A c b : ℝ}
    (hp : 1 < p) (hqDG : 1 < qDG) (hs : 0 < s) (hA : 0 < A) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {d : ℝ}, 0 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {x₀ z_Φ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ},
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
        IntegrableOn (fun x => (W1p.value u x + ρ) ^ θ) (ball x₀ ρ) volume ∧
          (⨍ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume) ^ (1 / θ) ≤
            (C / lam ρ) * (essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) + ρ) := by
  obtain ⟨τ_b, hτ_b_pos, hlem⟩ := lem3_1_ball (n := n) (qΦ := qΦ) hp hqDG hs hA hc hb
  let θ : ℝ := min (1 / 2 : ℝ) (1 / (2 * τ_b))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_tau : θ ≤ 1 / (2 * τ_b) := min_le_right _ _
  have hθ_lt_inv_tau : θ < 1 / τ_b := by
    have h1 : 1 / (2 * τ_b) < 1 / τ_b := by
      rw [div_lt_div_iff₀ (by positivity) hτ_b_pos]; linarith
    exact hθ_le_tau.trans_lt h1
  have hθ_ratio_le_one : θ / (1 / τ_b - θ) ≤ 1 := by
    rw [div_le_one (sub_pos.2 hθ_lt_inv_tau)]
    have : 2 * θ ≤ 1 / τ_b := by
      calc 2 * θ ≤ 2 * (1 / (2 * τ_b)) := mul_le_mul_of_nonneg_left hθ_le_tau zero_le_two
        _ = 1 / τ_b := by field_simp [hτ_b_pos.ne']
    linarith
  refine ⟨θ, hθ_pos, fun {d} hd => ?_⟩
  obtain ⟨C_b, hC_b_pos, hlem_d⟩ := hlem hd
  let C : ℝ := (2 * C_b ^ θ + 1) ^ (1 / θ)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun {Φ Ω R lam u x₀ z_Φ ρ} hΦ hDG hPhiLam hLamDec hu_nn
      hρ h8R hzΩ hint_s hd_le => ?_⟩
  have h8ρ_R : dist x₀ z_Φ + 8 * ρ ≤ R :=
    dist_add_le_of_ball_subset_ball (mul_pos (by norm_num) hρ) h8R
  have hρ_lt_R : ρ < R := by linarith [dist_nonneg (x := x₀) (y := z_Φ)]
  have hlam_pos : 0 < lam ρ := hPhiLam.lam_pos ⟨hρ, hρ_lt_R⟩
  have hlam_le_one : lam ρ ≤ 1 := hPhiLam.lam_le_one ⟨hρ, hρ_lt_R⟩
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  have hbρ_Ω : ball x₀ ρ ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans h8Ω
  have hbhalf_Ω : ball x₀ (ρ / 2) ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans h8Ω
  have hu_nn_ρ : ∀ᵐ x ∂volume.restrict (ball x₀ ρ), 0 ≤ W1p.value u x :=
    ae_restrict_of_ae_restrict_of_subset hbρ_Ω hu_nn
  have hu_nn_half : ∀ᵐ x ∂volume.restrict (ball x₀ (ρ / 2)), 0 ≤ W1p.value u x :=
    ae_restrict_of_ae_restrict_of_subset hbhalf_Ω hu_nn
  let ess := essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2)))
  have hess_nn : 0 ≤ ess := essInf_ball_ge_of_ae_le_wh x₀ (half_pos hρ) hu_nn_half
  let mBar : ℝ := (1 / lam ρ) * (ess + ρ)
  have hρ_le_mBar : ρ ≤ mBar := by
    dsimp only [mBar]
    have h1 : 1 ≤ 1 / lam ρ := (one_le_div hlam_pos).2 hlam_le_one
    calc ρ = 1 * ρ := (one_mul ρ).symm
      _ ≤ (1 / lam ρ) * (ess + ρ) := mul_le_mul h1 (by linarith) hρ.le (by positivity)
  have hmBar_pos : 0 < mBar := hρ.trans_le hρ_le_mBar
  let M₀ : ℝ := C_b * mBar
  have hM₀_pos : 0 < M₀ := mul_pos hC_b_pos hmBar_pos
  let μB : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (ball x₀ ρ)
  have hμB_fin : IsFiniteMeasure μB := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hvolB_pos : 0 < volume.real (ball x₀ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hρ).ne' measure_ball_lt_top.ne
  have htail : ∀ N : ℝ, M₀ < N →
      μB {x | N < W1p.value u x} ≤
        ENNReal.ofReal ((M₀ / N) ^ (1 / τ_b) * volume.real (ball x₀ ρ)) :=
    fun N hN_gt => by
    have hN_pos : 0 < N := hM₀_pos.trans hN_gt
    have hsub : {x | N < W1p.value u x} ⊆ {x | N ≤ W1p.value u x} :=
      fun _ (hx : N < _) => hx.le
    have hμ_le : μB {x | N < W1p.value u x} ≤ ENNReal.ofReal (μB.real {x | N ≤ W1p.value u x}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μB _)]
      exact measure_mono hsub
    refine hμ_le.trans (ENNReal.ofReal_le_ofReal ?_)
    let μN : ℝ := μB.real {x | N ≤ W1p.value u x}
    let α : ℝ := μN / volume.real (ball x₀ ρ)
    have hμN_nn : 0 ≤ μN := measureReal_nonneg
    have hμN_le : μN ≤ volume.real (ball x₀ ρ) := by
      dsimp only [μN, μB]
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne
        ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    have hmax_le : ∀ {α' : ℝ}, α' ^ τ_b ≤ C_b * ρ / (N * lam ρ) ∨
        α' ^ τ_b ≤ (C_b / (N * lam ρ)) * ess → α' ^ τ_b ≤ M₀ / N := by
      intro α' hdisj
      have hM₀_eq : M₀ / N = (C_b / (N * lam ρ)) * (ess + ρ) := by
        dsimp only [M₀, mBar]; ring
      rw [hM₀_eq]
      rcases hdisj with h1 | h2
      · have hmul : C_b * ρ / (N * lam ρ) = (C_b / (N * lam ρ)) * ρ := by ring
        rw [hmul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rcases le_or_gt α 0 with hα0 | hα_pos
    · have hμN0 : μN ≤ 0 := by
        dsimp only [α] at hα0
        exact (div_nonpos_iff.1 hα0).elim (fun h => absurd h.2 hvolB_pos.not_ge) (fun h => h.1)
      have h0 : μB.real {x | N ≤ W1p.value u x} = 0 := le_antisymm hμN0 hμN_nn
      rw [h0]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg hM₀_pos.le hN_pos.le) _) hvolB_pos.le
    · rcases le_or_gt 1 α with hα1 | hα_lt1
      · exfalso
        have hMN_mem : M₀ / N ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hM₀_pos hN_pos, (div_lt_one hN_pos).2 hN_gt⟩
        let α' : ℝ := (M₀ / N) ^ (1 / (2 * τ_b))
        have hα' : α' ∈ Ioo (0 : ℝ) 1 :=
          ⟨Real.rpow_pos_of_pos hMN_mem.1 _,
            Real.rpow_lt_one hMN_mem.1.le hMN_mem.2 (by positivity)⟩
        have hα'_meas : α' * volume.real (ball x₀ ρ) ≤ μN := by
          have h1 : volume.real (ball x₀ ρ) ≤ μN := (one_le_div hvolB_pos).1 hα1
          exact (mul_le_of_le_one_left hvolB_pos.le hα'.2.le).trans h1
        have hdisj := hlem_d hΦ hDG hPhiLam hLamDec hu_nn hρ h8R hzΩ hint_s hd_le hN_pos
          hα' hα'_meas
        have hpow_le := hmax_le hdisj
        have hpow_eq : α' ^ τ_b = (M₀ / N) ^ (1 / 2 : ℝ) := by
          dsimp only [α']
          rw [← Real.rpow_mul hMN_mem.1.le, show (1 / (2 * τ_b)) * τ_b = 1 / 2 by
            field_simp [hτ_b_pos.ne']]
        have hgt : M₀ / N < (M₀ / N) ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (M₀ / N)]
          exact Real.rpow_lt_rpow_of_exponent_gt hMN_mem.1 hMN_mem.2 (by norm_num)
        linarith
      · have hα_mem : α ∈ Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt1⟩
        have hα_meas : α * volume.real (ball x₀ ρ) ≤ μN :=
          le_of_eq (div_mul_cancel₀ μN hvolB_pos.ne')
        have hdisj := hlem_d hΦ hDG hPhiLam hLamDec hu_nn hρ h8R hzΩ hint_s hd_le hN_pos
          hα_mem hα_meas
        have hpow_le := hmax_le hdisj
        have hα_le : α ≤ (M₀ / N) ^ (1 / τ_b) := by
          have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hα_mem.1.le τ_b) hpow_le
            (one_div_nonneg.2 hτ_b_pos.le)
          rwa [← Real.rpow_mul hα_mem.1.le, mul_one_div_cancel hτ_b_pos.ne',
            Real.rpow_one] at hrp
        calc μN = α * volume.real (ball x₀ ρ) := (div_mul_cancel₀ μN hvolB_pos.ne').symm
          _ ≤ (M₀ / N) ^ (1 / τ_b) * volume.real (ball x₀ ρ) :=
              mul_le_mul_of_nonneg_right hα_le hvolB_pos.le
  have hlayer : ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (W1p.value u x ^ θ) ∂volume ≤
      ENNReal.ofReal (2 * volume.real (ball x₀ ρ) * M₀ ^ θ) := by
    have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    change ∫⁻ x, ENNReal.ofReal (W1p.value u x ^ θ) ∂μB ≤ _
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μB hu_nn_ρ hm_u.aemeasurable hθ_pos]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 M₀ ∪ Ioi M₀ := by
      ext t
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t M₀ with htM | htM
        · exact Or.inl ⟨ht, htM⟩
        · exact Or.inr htM
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact hM₀_pos.trans ht
    rw [hsplit, Measure.restrict_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
      lintegral_add_measure]
    have hpart1 : ENNReal.ofReal θ *
        ∫⁻ t in Ioc (0 : ℝ) M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1)) ≤
        ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) := by
      have hm1 : ∫⁻ t in Ioc (0 : ℝ) M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1)) ≤
          ∫⁻ t in Ioc (0 : ℝ) M₀, volume (ball x₀ ρ) * ENNReal.ofReal (t ^ (θ - 1)) := by
        refine lintegral_mono fun t => mul_le_mul_of_nonneg_right ?_ zero_le
        have : μB {x | t < W1p.value u x} ≤ μB univ := measure_mono (subset_univ _)
        simpa only [μB, Measure.restrict_apply_univ] using this
      have hint1 : IntegrableOn (fun t : ℝ => t ^ (θ - 1)) (Ioc 0 M₀) volume := by
        have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M₀)
          (r := θ - 1) (by linarith)
        rw [intervalIntegrable_iff, uIoc_of_le hM₀_pos.le] at hii
        exact hii
      have hint1_val : ∫ t in Ioc (0 : ℝ) M₀, t ^ (θ - 1) = M₀ ^ θ / θ := by
        rw [← intervalIntegral.integral_of_le hM₀_pos.le,
          integral_rpow (Or.inl (by linarith))]
        rw [show θ - 1 + 1 = θ by ring, Real.zero_rpow hθ_pos.ne', sub_zero]
      have hlin1 : ∫⁻ t in Ioc (0 : ℝ) M₀, volume (ball x₀ ρ) * ENNReal.ofReal (t ^ (θ - 1)) =
          ENNReal.ofReal (volume.real (ball x₀ ρ) * (M₀ ^ θ / θ)) := by
        have hm_pow : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (θ - 1))) :=
          (measurable_id.pow_const (θ - 1)).ennreal_ofReal
        rw [lintegral_const_mul _ hm_pow,
          ← ofReal_integral_eq_lintegral_ofReal hint1
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Real.rpow_nonneg ht.1.le _),
          hint1_val, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
          ← ENNReal.ofReal_mul measureReal_nonneg]
      calc ENNReal.ofReal θ *
            ∫⁻ t in Ioc (0 : ℝ) M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))
          ≤ ENNReal.ofReal θ *
            ∫⁻ t in Ioc (0 : ℝ) M₀, volume (ball x₀ ρ) * ENNReal.ofReal (t ^ (θ - 1)) :=
              mul_le_mul_of_nonneg_left hm1 zero_le
        _ = ENNReal.ofReal (θ * (volume.real (ball x₀ ρ) * (M₀ ^ θ / θ))) := by
              rw [hlin1, ← ENNReal.ofReal_mul hθ_pos.le]
        _ = ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) := by
              congr 1; field_simp [hθ_pos.ne']
    have hpart2 : ENNReal.ofReal θ *
        ∫⁻ t in Ioi M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1)) ≤
        ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) := by
      let c₂ : ℝ := volume.real (ball x₀ ρ) * M₀ ^ (1 / τ_b)
      have hc₂_nn : 0 ≤ c₂ := by positivity
      have hm2 : ∫⁻ t in Ioi M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1)) ≤
          ∫⁻ t in Ioi M₀, ENNReal.ofReal c₂ * ENNReal.ofReal (t ^ (θ - 1 / τ_b - 1)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htM : M₀ < t := ht
        have ht_pos : 0 < t := hM₀_pos.trans htM
        have h1 := mul_le_mul_of_nonneg_right (htail t htM)
          (zero_le : 0 ≤ ENNReal.ofReal (t ^ (θ - 1)))
        refine h1.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc₂_nn]
        congr 1
        dsimp only [c₂]
        rw [Real.div_rpow hM₀_pos.le ht_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg ht_pos.le]
        calc M₀ ^ (1 / τ_b) * t ^ (-(1 / τ_b)) * volume.real (ball x₀ ρ) * t ^ (θ - 1)
            = (volume.real (ball x₀ ρ) * M₀ ^ (1 / τ_b)) * (t ^ (-(1 / τ_b)) * t ^ (θ - 1)) :=
              by ring
          _ = (volume.real (ball x₀ ρ) * M₀ ^ (1 / τ_b)) * t ^ (-(1 / τ_b) + (θ - 1)) := by
              rw [← Real.rpow_add ht_pos]
          _ = c₂ * t ^ (θ - 1 / τ_b - 1) := by congr 2; ring
      have hint2 : IntegrableOn (fun t : ℝ => t ^ (θ - 1 / τ_b - 1)) (Ioi M₀) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hM₀_pos
      have hint2_val : ∫ t in Ioi M₀, t ^ (θ - 1 / τ_b - 1) =
          M₀ ^ (θ - 1 / τ_b) / (1 / τ_b - θ) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hM₀_pos,
          show θ - 1 / τ_b - 1 + 1 = θ - 1 / τ_b by ring]
        field_simp [sub_ne_zero.2 hθ_lt_inv_tau.ne, sub_ne_zero.2 hθ_lt_inv_tau.ne']
        rw [← div_neg]
        congr 1
        ring
      have hlin2 : ∫⁻ t in Ioi M₀, ENNReal.ofReal c₂ * ENNReal.ofReal (t ^ (θ - 1 / τ_b - 1)) =
          ENNReal.ofReal (c₂ * (M₀ ^ (θ - 1 / τ_b) / (1 / τ_b - θ))) := by
        have hm_pow2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (θ - 1 / τ_b - 1))) :=
          (measurable_id.pow_const (θ - 1 / τ_b - 1)).ennreal_ofReal
        rw [lintegral_const_mul _ hm_pow2]
        rw [← ofReal_integral_eq_lintegral_ofReal hint2 ((ae_restrict_mem measurableSet_Ioi).mono
          fun _ ht => Real.rpow_nonneg (hM₀_pos.trans ht).le _),
          hint2_val, ← ENNReal.ofReal_mul hc₂_nn]
      have hprod_le : θ * (c₂ * (M₀ ^ (θ - 1 / τ_b) / (1 / τ_b - θ))) ≤
          volume.real (ball x₀ ρ) * M₀ ^ θ := by
        have hM_eq : M₀ ^ (1 / τ_b) * M₀ ^ (θ - 1 / τ_b) = M₀ ^ θ := by
          rw [← Real.rpow_add hM₀_pos]; congr 1; ring
        calc θ * (c₂ * (M₀ ^ (θ - 1 / τ_b) / (1 / τ_b - θ)))
            = (θ / (1 / τ_b - θ)) * (volume.real (ball x₀ ρ) *
                (M₀ ^ (1 / τ_b) * M₀ ^ (θ - 1 / τ_b))) := by dsimp only [c₂]; ring
          _ = (θ / (1 / τ_b - θ)) * (volume.real (ball x₀ ρ) * M₀ ^ θ) := by rw [hM_eq]
          _ ≤ 1 * (volume.real (ball x₀ ρ) * M₀ ^ θ) :=
              mul_le_mul_of_nonneg_right hθ_ratio_le_one (by positivity)
          _ = volume.real (ball x₀ ρ) * M₀ ^ θ := one_mul _
      calc ENNReal.ofReal θ *
            ∫⁻ t in Ioi M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))
          ≤ ENNReal.ofReal θ *
            ∫⁻ t in Ioi M₀, ENNReal.ofReal c₂ * ENNReal.ofReal (t ^ (θ - 1 / τ_b - 1)) :=
              mul_le_mul_of_nonneg_left hm2 zero_le
        _ = ENNReal.ofReal (θ * (c₂ * (M₀ ^ (θ - 1 / τ_b) / (1 / τ_b - θ)))) := by
              rw [hlin2, ← ENNReal.ofReal_mul hθ_pos.le]
        _ ≤ ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) :=
              ENNReal.ofReal_le_ofReal hprod_le
    calc ENNReal.ofReal θ *
          ((∫⁻ t in Ioc 0 M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))) +
           (∫⁻ t in Ioi M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))))
        = ENNReal.ofReal θ *
            (∫⁻ t in Ioc 0 M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))) +
          ENNReal.ofReal θ *
            (∫⁻ t in Ioi M₀, μB {x | t < W1p.value u x} * ENNReal.ofReal (t ^ (θ - 1))) :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) +
            ENNReal.ofReal (volume.real (ball x₀ ρ) * M₀ ^ θ) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (2 * volume.real (ball x₀ ρ) * M₀ ^ θ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hmax_ae : (fun x => max (W1p.value u x) 0 ^ θ) =ᵐ[μB] (fun x => W1p.value u x ^ θ) := by
    filter_upwards [hu_nn_ρ] with x hx
    rw [max_eq_left hx]
  have hint_uθ : IntegrableOn (fun x => max (W1p.value u x) 0 ^ θ) (ball x₀ ρ) volume := by
    refine ⟨((hm_u.max measurable_const).pow_const θ).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm_ae : (fun x => ENNReal.ofReal ‖max (W1p.value u x) 0 ^ θ‖) =ᵐ[μB]
        (fun x => ENNReal.ofReal (W1p.value u x ^ θ)) := by
      filter_upwards [hu_nn_ρ] with x hx
      rw [max_eq_left hx, Real.norm_of_nonneg (Real.rpow_nonneg hx θ)]
    change ∫⁻ x, ENNReal.ofReal ‖max (W1p.value u x) 0 ^ θ‖ ∂μB < ⊤
    rw [lintegral_congr_ae hnorm_ae]
    exact hlayer.trans_lt ENNReal.ofReal_lt_top
  have hint_sum : IntegrableOn (fun x => (W1p.value u x + ρ) ^ θ) (ball x₀ ρ) volume := by
    have hint_rhs : Integrable (fun x => max (W1p.value u x) 0 ^ θ + ρ ^ θ) μB :=
      hint_uθ.add (integrableOn_const measure_ball_lt_top.ne)
    refine hint_rhs.mono' ((hm_u.add_const ρ).pow_const θ).aestronglyMeasurable ?_
    filter_upwards [hu_nn_ρ] with x hx
    have hsum_nn : 0 ≤ W1p.value u x + ρ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsum_nn θ)]
    have hadd_le := Real.rpow_add_le_add_rpow hx hρ.le hθ_pos.le (by linarith)
    rwa [max_eq_left hx]
  have hint_max_le : ∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ ∂volume ≤
      2 * volume.real (ball x₀ ρ) * M₀ ^ θ := by
    have h1 : ENNReal.ofReal (∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ ∂volume) =
        ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (W1p.value u x ^ θ) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_uθ (.of_forall fun _ => by positivity)]
      exact lintegral_congr_ae (hmax_ae.mono fun _ hx => by dsimp only at hx ⊢; rw [hx])
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1 ▸ hlayer)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h2
  have hint_bound : ∫ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume ≤
      (2 * C_b ^ θ + 1) * volume.real (ball x₀ ρ) * mBar ^ θ := by
    have hpt : ∀ᵐ x ∂μB, (W1p.value u x + ρ) ^ θ ≤ max (W1p.value u x) 0 ^ θ + ρ ^ θ := by
      filter_upwards [hu_nn_ρ] with x hx
      simpa only [max_eq_left hx] using
        Real.rpow_add_le_add_rpow hx hρ.le hθ_pos.le (by linarith)
    have h1 : ∫ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume ≤
        ∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ + ρ ^ θ ∂volume :=
      integral_mono_ae hint_sum (hint_uθ.add (integrableOn_const measure_ball_lt_top.ne)) hpt
    have h2 : ∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ + ρ ^ θ ∂volume =
        (∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ ∂volume) +
          volume.real (ball x₀ ρ) * ρ ^ θ := by
      rw [integral_add hint_uθ (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
        smul_eq_mul]
    have hM₀_pow : M₀ ^ θ = C_b ^ θ * mBar ^ θ := by
      dsimp only [M₀]; exact Real.mul_rpow hC_b_pos.le hmBar_pos.le
    have hρ_pow : ρ ^ θ ≤ mBar ^ θ := Real.rpow_le_rpow hρ.le hρ_le_mBar hθ_pos.le
    calc ∫ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume
        ≤ (∫ x in ball x₀ ρ, max (W1p.value u x) 0 ^ θ ∂volume) +
            volume.real (ball x₀ ρ) * ρ ^ θ := h1.trans_eq h2
      _ ≤ 2 * volume.real (ball x₀ ρ) * (C_b ^ θ * mBar ^ θ) +
            volume.real (ball x₀ ρ) * mBar ^ θ := by
          gcongr
          exact hint_max_le.trans_eq (by rw [hM₀_pow])
      _ = (2 * C_b ^ θ + 1) * volume.real (ball x₀ ρ) * mBar ^ θ := by ring
  refine ⟨hint_sum, ?_⟩
  have havg_nn : 0 ≤ ⨍ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg_of_ae (by
      filter_upwards [hu_nn_ρ] with x hx
      exact Real.rpow_nonneg (by linarith) θ))
  have havg_le : ⨍ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume ≤ (C * mBar) ^ θ := by
    rw [setAverage_eq, smul_eq_mul]
    have hC_pow : C ^ θ = 2 * C_b ^ θ + 1 := by
      dsimp only [C]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
    calc (volume.real (ball x₀ ρ))⁻¹ * ∫ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume
        ≤ (volume.real (ball x₀ ρ))⁻¹ *
            ((2 * C_b ^ θ + 1) * volume.real (ball x₀ ρ) * mBar ^ θ) :=
          mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.2 measureReal_nonneg)
      _ = (2 * C_b ^ θ + 1) * mBar ^ θ := by field_simp [hvolB_pos.ne']
      _ = C ^ θ * mBar ^ θ := by rw [hC_pow]
      _ = (C * mBar) ^ θ := (Real.mul_rpow hC_pos.le hmBar_pos.le).symm
  have hrp := Real.rpow_le_rpow havg_nn havg_le (one_div_nonneg.2 hθ_pos.le)
  rw [← Real.rpow_mul (mul_nonneg hC_pos.le hmBar_pos.le), mul_one_div_cancel hθ_pos.ne',
    Real.rpow_one] at hrp
  exact hrp.trans_eq (by dsimp only [mBar]; ring)

/-- Weak Harnack inequality assuming `u ^ s` is locally integrable on `Ω` with `s ≥ q - p` and
`B_{8ρ}(x₀) ⊆ B_R(x₀) ⊆ Ω`. -/
theorem weakHarnack_locallyIntegrable {n : ℕ} [NeZero n] {p q s A c b : ℝ}
    (hp : 1 < p) (hpq : p < q) (hs_gap : q - p ≤ s) (hA : 0 < A) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {d : ℝ}, 0 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ},
        IsGenOrliczGrowth Φ Ω p q →
        IsDeGiorgiMinus Φ Ω c q u →
        HasPhiLambda Φ Ω s R lam A →
        HasLambdaDecay R lam b →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        LocallyIntegrableOn (fun x => (W1p.value u x) ^ s) (Ω : Set _) volume →
        0 < ρ →
        ball x₀ (8 * ρ) ⊆ ball x₀ R →
        ball x₀ R ⊆ (Ω : Set _) →
        (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) ^ (1 / s) ≤ d →
        IntegrableOn (fun x => (W1p.value u x + ρ) ^ θ) (ball x₀ ρ) volume ∧
          (⨍ x in ball x₀ ρ, (W1p.value u x + ρ) ^ θ ∂volume) ^ (1 / θ) ≤
            (C / lam ρ) * (essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) + ρ) := by
  have hq : 1 < q := hp.trans hpq
  have hs : 0 < s := lt_of_lt_of_le (sub_pos.2 hpq) hs_gap
  obtain ⟨θ, hθ_pos, hwh⟩ := weakHarnack (n := n) (qΦ := q) hp hq hs hA hc hb
  refine ⟨θ, hθ_pos, fun {d} hd => ?_⟩
  obtain ⟨C, hC_pos, hwhd⟩ := hwh hd
  refine ⟨C, hC_pos, fun {Φ Ω R lam u x₀ ρ} hΦ hDG hPhiLam hLamDec hu_nn hloc hρ h8R hRΩ
      hd_le => ?_⟩
  have hcl_sub : closedBall x₀ (2 * ρ) ⊆ (Ω : Set _) :=
    (closedBall_subset_ball (by linarith)).trans (h8R.trans hRΩ)
  have hint_s : IntegrableOn (fun x => (W1p.value u x) ^ s) (ball x₀ (2 * ρ)) volume :=
    ((hloc.mono_set hcl_sub).integrableOn_isCompact (isCompact_closedBall x₀ (2 * ρ))).mono_set
      ball_subset_closedBall
  exact hwhd hΦ hDG hPhiLam hLamDec hu_nn hρ h8R hRΩ hint_s hd_le

/-! ## Non-Vacuity Witness on Non-Constant `u` and Spatially Varying `Φ` -/

/-- Non-degenerate intended-domain witness for `weakHarnack` and `weakHarnack_locallyIntegrable`:
on `Ω = B_4(0) ⊆ ℝ²` with spatially inhomogeneous `Φ(x, v) = (1 + ‖x‖² / 16) v²` and
non-constant affine `u(x) = x₀ + 10`, all standing structural hypotheses `(Φ)`, `DG^-`, `(Φ_λ)`,
`(λ)`, `u ≥ 0`, and `u ∈ L^3_{loc}(Ω)` hold jointly, and the weak Harnack conclusions hold. -/
theorem weakHarnack_affine_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 4, isOpen_ball⟩
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x v => (1 + ‖x‖ ^ 2 / 16) * v ^ (2 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    ∃ u : W1p volume Ω 1, ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      IsGenOrliczGrowth Φ Ω (3 / 2) 4 ∧
      IsDeGiorgiMinus Φ Ω 128 4 u ∧
      HasPhiLambda Φ Ω 3 3 (fun _ => 1) 2 ∧
      HasLambdaDecay 3 (fun _ => 1) 0 ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) ∧
      LocallyIntegrableOn (fun x => (W1p.value u x) ^ (3 : ℝ)) (Ω : Set _) volume ∧
      Φ (EuclideanSpace.single 0 2) 1 ≠ Φ 0 1 ∧
      (¬ ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value u x = 10) ∧
      IntegrableOn (fun x => (W1p.value u x + 1 / 4) ^ θ) (ball x₀ (1 / 4)) volume ∧
      (⨍ x in ball x₀ (1 / 4), (W1p.value u x + 1 / 4) ^ θ ∂volume) ^ (1 / θ) ≤
        (C / (1 : ℝ)) *
          (essInf (W1p.value u) (volume.restrict (ball x₀ ((1 / 4) / 2))) + 1 / 4) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 4, isOpen_ball⟩
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x v => (1 + ‖x‖ ^ 2 / 16) * v ^ (2 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_ball
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨u₀, hu₀_val, hu₀_grad⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 1) hΩ_bdd (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let u : W1p volume Ω 1 := u₀ + W1p.const 10
  have hu_val : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value u x = x.ofLp 0 + 10 := by
    filter_upwards [W1p.value_add_const_ae u₀ 10, hu₀_val] with x hx1 hx2
    simpa only [EuclideanSpace.coe_proj] using hx1.trans (congrArg (· + 10) hx2)
  have hu_grad_norm : ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖W1p.gradient u x‖ ≤ 1 := by
    have hgrad_eq : W1p.gradient u = W1p.gradient u₀ := W1p.gradient_add_const u₀ 10
    have hdual_le :
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      simpa only [EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul] using
        PiLp.norm_apply_le x (0 : Fin 2)
    filter_upwards [hu₀_grad] with x hx
    rw [hgrad_eq, hx]
    exact hdual_le
  have hwt_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 1 ≤ 1 + ‖x‖ ^ 2 / 16 ∧
      1 + ‖x‖ ^ 2 / 16 ≤ 2 := by
    intro x hx
    have hx4 : ‖x‖ < 4 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    have hsq : ‖x‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg x]
    constructor <;> linarith [sq_nonneg ‖x‖]
  have hΦ : IsGenOrliczGrowth Φ Ω (3 / 2) 4 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v _
      exact ((continuous_const.add ((continuous_norm.pow 2).div_const 16)).mul
        continuous_const).aestronglyMeasurable.restrict
    · intro x hx v hv
      exact mul_nonneg (by linarith [(hwt_bd x hx).1]) (Real.rpow_nonneg hv 2)
    · intro x _
      simp [Φ]
    · intro x hx v hv
      exact mul_pos (by linarith [(hwt_bd x hx).1]) (Real.rpow_pos_of_pos hv 2)
    · intro x hx v hv w _ hvw
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvw zero_le_two)
        (by linarith [(hwt_bd x hx).1])
    · intro x hx v w hv hvw
      have hw_pos : 0 < w := hv.trans_le hvw
      have hwt_pos : 0 < 1 + ‖x‖ ^ 2 / 16 := by linarith [(hwt_bd x hx).1]
      have hratio : Φ x w / Φ x v = (w / v) ^ (2 : ℝ) := by
        dsimp only [Φ]
        rw [Real.div_rpow hw_pos.le hv.le]
        field_simp [hwt_pos.ne']
      have hwv : 1 ≤ w / v := (one_le_div hv).2 hvw
      rw [hratio]
      exact ⟨Real.rpow_le_rpow_of_exponent_le hwv (by norm_num),
        Real.rpow_le_rpow_of_exponent_le hwv (by norm_num)⟩
  have hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x := by
    filter_upwards [hu_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    have hx4 : ‖x‖ < 4 := by simpa [Ω, mem_ball, dist_zero_right] using hxΩ
    have hx0 : |x.ofLp 0| ≤ 4 := (PiLp.norm_apply_le x (0 : Fin 2)).trans hx4.le
    linarith [hx, (abs_le.1 hx0).1]
  have hint_memW1 : MemW1Phi Φ Ω u := by
    have hm_grad : AEStronglyMeasurable (fun x => Φ x ‖W1p.gradient u x‖)
        (volume.restrict (Ω : Set _)) :=
      hΦ.aestronglyMeasurable_comp
        (Lp.aestronglyMeasurable (W1p.gradient u)).norm (.of_forall fun _ => norm_nonneg _)
    refine (memW1Phi_iff _ _ _).mpr
      (Integrable.mono' (integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne) hm_grad ?_)
    filter_upwards [hu_grad_norm, ae_restrict_mem Ω.isOpen.measurableSet] with x hgn hxΩ
    have h1 : 0 ≤ Φ x ‖W1p.gradient u x‖ := hΦ.nonneg x hxΩ _ (norm_nonneg _)
    have h2 : Φ x ‖W1p.gradient u x‖ ≤ 2 := by
      dsimp only [Φ]
      have hpow : ‖W1p.gradient u x‖ ^ (2 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hgn zero_le_two
      calc (1 + ‖x‖ ^ 2 / 16) * ‖W1p.gradient u x‖ ^ (2 : ℝ) ≤ 2 * 1 :=
            mul_le_mul (hwt_bd x hxΩ).2 hpow (Real.rpow_nonneg (norm_nonneg _) 2) (by norm_num)
        _ = 2 := by ring
    rwa [Real.norm_of_nonneg h1]
  have hDG : IsDeGiorgiMinus Φ Ω 128 4 u := by
    refine (isDeGiorgiMinus_iff _ _ _ _ _).mpr
      ⟨(memW1Phi_iff _ _ _).mp hint_memW1, by norm_num, by norm_num, fun y r hr hb k σ hσ => ?_⟩
    have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have hlt_m : MeasurableSet {x | W1p.value u x < k} := measurableSet_lt hm_u measurable_const
    have hbr_sub : ball y r ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hb
    have hbrσ_sub : ball y (r * (1 - σ)) ⊆ ball y r :=
      ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith [hσ.1]))
    have hu_res_r := ae_restrict_of_ae_restrict_of_subset hbr_sub hu_val
    have hu_res_σ := ae_restrict_of_ae_restrict_of_subset (hbrσ_sub.trans hbr_sub) hu_val
    rcases le_or_gt k (y.ofLp 0 + 10 - r * (1 - σ)) with hk_le | hk_gt
    · have hmeas0 : volume (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}) = 0 := by
        rw [inter_comm, ← Measure.restrict_apply hlt_m]
        refine measure_mono_null (t := {x | ¬ k ≤ W1p.value u x})
          (fun x (hx : W1p.value u x < k) => not_le.mpr hx) ?_
        rw [← ae_iff]
        filter_upwards [hu_res_σ, ae_restrict_mem measurableSet_ball] with x hxu hxB
        have hx_dist : |x.ofLp 0 - y.ofLp 0| < r * (1 - σ) := by
          have h1 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le (x - y) (0 : Fin 2)
          exact h1.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hxB)
        linarith [(abs_lt.1 hx_dist).1]
      have hLHS0 : ∫ x in ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k},
          Φ x ‖W1p.gradient u x‖ ∂volume = 0 := setIntegral_measure_zero _ hmeas0
      have hRHS_nn : 0 ≤ (128 / σ ^ (4 : ℝ)) *
          ∫ x in ball y r ∩ {x | W1p.value u x < k},
            Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
        refine mul_nonneg (div_nonneg (by norm_num) (Real.rpow_nonneg hσ.1.le 4)) ?_
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x ⟨hxB, _⟩
        exact hΦ.nonneg x (hbr_sub hxB) _ (div_nonneg (le_max_right _ _) hr.le)
      linarith
    · have hLHS_le : ∫ x in ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k},
          Φ x ‖W1p.gradient u x‖ ∂volume ≤ 2 * volume.real (ball y r) := by
        have hint_lhs : IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖)
            (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}) volume :=
          ((memW1Phi_iff _ _ _).mp hint_memW1).mono_set
            (inter_subset_left.trans (hbrσ_sub.trans hbr_sub))
        have hint_2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ))
            (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}) volume :=
          integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
        have hpt : ∀ᵐ x ∂volume.restrict (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}),
            Φ x ‖W1p.gradient u x‖ ≤ 2 := by
          have hs1 : ∀ᵐ x ∂volume.restrict (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}),
              ‖W1p.gradient u x‖ ≤ 1 :=
            ae_restrict_of_ae_restrict_of_subset
              (inter_subset_left.trans (hbrσ_sub.trans hbr_sub)) hu_grad_norm
          filter_upwards [hs1, ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x hgn ⟨hxB, _⟩
          have hxΩ := hbr_sub (hbrσ_sub hxB)
          have hpow : ‖W1p.gradient u x‖ ^ (2 : ℝ) ≤ 1 := by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hgn zero_le_two
          dsimp only [Φ]
          calc (1 + ‖x‖ ^ 2 / 16) * ‖W1p.gradient u x‖ ^ (2 : ℝ) ≤ 2 * 1 :=
                mul_le_mul (hwt_bd x hxΩ).2 hpow (Real.rpow_nonneg (norm_nonneg _) 2) (by norm_num)
            _ = 2 := by ring
        have hvol_le : volume.real (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}) ≤
            volume.real (ball y r) :=
          measureReal_mono (inter_subset_left.trans hbrσ_sub) measure_ball_lt_top.ne
        calc ∫ x in ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k},
              Φ x ‖W1p.gradient u x‖ ∂volume
            ≤ ∫ _x in ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}, (2 : ℝ) ∂volume :=
              integral_mono_ae hint_lhs hint_2 hpt
          _ = 2 * volume.real (ball y (r * (1 - σ)) ∩ {x | W1p.value u x < k}) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ 2 * volume.real (ball y r) := by gcongr
      let c' : EuclideanSpace ℝ (Fin 2) :=
        y - (r * (1 - σ / 4)) • EuclideanSpace.single (0 : Fin 2) 1
      let B' : Set (EuclideanSpace ℝ (Fin 2)) := ball c' (r * σ / 4)
      have hB'_sub : B' ⊆ ball y r := fun x hx => by
        have hdist_c : dist c' y = r * (1 - σ / 4) := by
          dsimp only [c']
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hr.le (by linarith [hσ.2]))]
          simp
        rw [mem_ball] at hx ⊢
        linarith [dist_triangle x c' y]
      have hc'0 : c'.ofLp 0 = y.ofLp 0 - r * (1 - σ / 4) := by
        simp [c', PiLp.sub_apply, PiLp.smul_apply]
      have hx_gap_B' : ∀ x ∈ B', r * σ / 2 < k - (x.ofLp 0 + 10) := fun x hx => by
        have h1 : |x.ofLp 0 - c'.ofLp 0| < r * σ / 4 := by
          have hle : |x.ofLp 0 - c'.ofLp 0| ≤ ‖x - c'‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le (x - c') (0 : Fin 2)
          exact hle.trans_lt (by simpa only [B', mem_ball, dist_eq_norm] using hx)
        linarith [(abs_lt.1 h1).2, hc'0]
      have hB'_ae_lt : ∀ᵐ x ∂volume.restrict B', W1p.value u x < k := by
        have hu_B' := ae_restrict_of_ae_restrict_of_subset (hB'_sub.trans hbr_sub) hu_val
        filter_upwards [hu_B', ae_restrict_mem measurableSet_ball] with x hxu hxB'
        have hgap := hx_gap_B' x hxB'
        have hσ_pos : 0 < r * σ / 2 := by positivity [hσ.1]
        linarith
      have hB'_sub_inter_ae : B' =ᵐ[volume] B' ∩ {x | W1p.value u x < k} := by
        rw [ae_eq_set]
        refine ⟨?_, by rw [Set.sdiff_eq_empty.2 inter_subset_left, measure_empty]⟩
        have heq : B' \ (B' ∩ {x | W1p.value u x < k}) =
            {x | ¬ W1p.value u x < k} ∩ B' := by
          ext x; simp [and_comm]
        have hcm : MeasurableSet {x | ¬ W1p.value u x < k} := hlt_m.compl
        rw [heq, ← Measure.restrict_apply hcm, ← ae_iff]
        exact hB'_ae_lt
      have hint_rhs : IntegrableOn (fun x => Φ x (max (k - W1p.value u x) 0 / r))
          (ball y r ∩ {x | W1p.value u x < k}) volume := by
        have haes : AEStronglyMeasurable (fun x => Φ x (max (k - W1p.value u x) 0 / r))
            (volume.restrict (ball y r ∩ {x | W1p.value u x < k})) := by
          refine hΦ.aestronglyMeasurable_comp ?_ (.of_forall fun _ =>
            div_nonneg (le_max_right _ _) hr.le) |>.mono_measure
            (Measure.restrict_mono (inter_subset_left.trans hbr_sub) le_rfl)
          exact (((hm_u.const_sub k).max measurable_const).div_const r).aestronglyMeasurable
        refine Integrable.mono' (integrableOn_const (C := 2 * ((|k| + 14) / r) ^ (2 : ℝ))
          ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne) haes ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hbr_sub)
          hu_val, ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x hxu ⟨hxB, _⟩
        have hxΩ := hbr_sub hxB
        have hx4 : ‖x‖ < 4 := by simpa [Ω, mem_ball, dist_zero_right] using hxΩ
        have hxu_abs : |W1p.value u x| ≤ 14 := by
          have hx0 : |x.ofLp 0| ≤ 4 := (PiLp.norm_apply_le x (0 : Fin 2)).trans hx4.le
          rw [hxu]; exact (abs_add_le _ _).trans (by norm_num at hx0 ⊢; linarith)
        have harg_le : max (k - W1p.value u x) 0 / r ≤ (|k| + 14) / r := by
          refine div_le_div_of_nonneg_right (max_le ?_ (by positivity)) hr.le
          linarith [le_abs_self k, neg_le_abs (W1p.value u x)]
        have h1 : 0 ≤ Φ x (max (k - W1p.value u x) 0 / r) :=
          hΦ.nonneg x hxΩ _ (div_nonneg (le_max_right _ _) hr.le)
        rw [Real.norm_of_nonneg h1]
        dsimp only [Φ]
        have hpow_le : (max (k - W1p.value u x) 0 / r) ^ (2 : ℝ) ≤ ((|k| + 14) / r) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg (le_max_right _ _) hr.le) harg_le zero_le_two
        exact mul_le_mul (hwt_bd x hxΩ).2 hpow_le (Real.rpow_nonneg (div_nonneg
          (le_max_right _ _) hr.le) 2) (by norm_num)
      have hRHS_mono1 : ∫ x in B' ∩ {x | W1p.value u x < k},
            Φ x (max (k - W1p.value u x) 0 / r) ∂volume ≤
          ∫ x in ball y r ∩ {x | W1p.value u x < k},
            Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
        refine setIntegral_mono_set hint_rhs ?_ (inter_subset_inter_left _ hB'_sub).eventuallySubset
        filter_upwards [ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x ⟨hxB, _⟩
        exact hΦ.nonneg x (hbr_sub hxB) _ (div_nonneg (le_max_right _ _) hr.le)
      have hRHS_B' : (σ ^ (2 : ℝ) / 4) * volume.real B' ≤
          ∫ x in B' ∩ {x | W1p.value u x < k},
            Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
        rw [← setIntegral_congr_set hB'_sub_inter_ae]
        have hint_B' := (hint_rhs.mono_set (inter_subset_inter_left _ hB'_sub)).congr_set_ae
          hB'_sub_inter_ae
        have hpt : ∀ᵐ x ∂volume.restrict B',
            σ ^ (2 : ℝ) / 4 ≤ Φ x (max (k - W1p.value u x) 0 / r) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (hB'_sub.trans hbr_sub) hu_val,
            ae_restrict_mem measurableSet_ball] with x hxu hxB'
          have hgap := hx_gap_B' x hxB'
          have harg_ge : σ / 2 ≤ max (k - W1p.value u x) 0 / r := by
            rw [hxu, le_div_iff₀ hr]
            exact (show σ / 2 * r = r * σ / 2 by ring).le.trans (le_max_of_le_left hgap.le)
          have hpow : (σ / 2) ^ (2 : ℝ) ≤ (max (k - W1p.value u x) 0 / r) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (by positivity [hσ.1]) harg_ge zero_le_two
          have hsq : σ ^ (2 : ℝ) / 4 = (σ / 2) ^ (2 : ℝ) := by
            rw [Real.div_rpow hσ.1.le zero_le_two]; norm_num
          have hwt1 : 1 ≤ 1 + ‖x‖ ^ 2 / 16 := (hwt_bd x (hbr_sub (hB'_sub hxB'))).1
          dsimp only [Φ]
          calc σ ^ (2 : ℝ) / 4 = 1 * (σ / 2) ^ (2 : ℝ) := by rw [hsq, one_mul]
            _ ≤ (1 + ‖x‖ ^ 2 / 16) * (max (k - W1p.value u x) 0 / r) ^ (2 : ℝ) :=
              mul_le_mul hwt1 hpow (by positivity [hσ.1]) (by positivity)
        calc (σ ^ (2 : ℝ) / 4) * volume.real B'
            = ∫ _x in B', σ ^ (2 : ℝ) / 4 ∂volume := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in B', Φ x (max (k - W1p.value u x) 0 / r) ∂volume :=
              integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint_B' hpt
      have hvol_B' : volume.real B' = (σ ^ (2 : ℝ) / 16) * volume.real (ball y r) := by
        dsimp only [B']
        rw [volume_real_ball_eq_wh c' (by positivity [hσ.1]), volume_real_ball_eq_wh y hr,
          show (r * σ / 4 : ℝ) ^ 2 = (σ ^ (2 : ℝ) / 16) * r ^ 2 by
            rw [Real.rpow_two]; ring]
        ring
      have hRHS_ge : 2 * volume.real (ball y r) ≤ (128 / σ ^ (4 : ℝ)) *
          ∫ x in ball y r ∩ {x | W1p.value u x < k},
            Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
        have hcalc : (128 / σ ^ (4 : ℝ)) * ((σ ^ (2 : ℝ) / 4) * volume.real B') =
            2 * volume.real (ball y r) := by
          rw [hvol_B']
          have hσ4 : σ ^ (4 : ℝ) = σ ^ (2 : ℝ) * σ ^ (2 : ℝ) := by
            rw [← Real.rpow_add hσ.1]; norm_num
          have hσ2_pos : 0 < σ ^ (2 : ℝ) := Real.rpow_pos_of_pos hσ.1 2
          rw [hσ4]; field_simp [hσ2_pos.ne']; ring
        exact hcalc.symm.trans_le (mul_le_mul_of_nonneg_left (hRHS_B'.trans hRHS_mono1)
          (div_nonneg (by norm_num) (Real.rpow_nonneg hσ.1.le 4)))
      exact hLHS_le.trans hRHS_ge
  have hPhiLam : HasPhiLambda Φ Ω 3 3 (fun _ => 1) 2 := by
    refine ⟨by norm_num, by norm_num, by norm_num, continuousOn_const, monotoneOn_const,
      fun _ _ => ⟨zero_lt_one, le_rfl⟩, ?_⟩
    intro y z r _ _ hyz hzΩ v _ _ x₁ hx₁ x₂ hx₂
    have hx₁Ω := hzΩ (hyz hx₁); have hx₂Ω := hzΩ (hyz hx₂)
    dsimp only [Φ]
    have h1 := (hwt_bd x₁ hx₁Ω).2
    have h2 := (hwt_bd x₂ hx₂Ω).1
    have hw_nn : 0 ≤ (1 * v / r ^ (1 + (2 : ℕ) / (3 : ℝ))) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact sq_nonneg _
    calc (1 + ‖x₁‖ ^ 2 / 16) * (1 * v / r ^ (1 + (2 : ℕ) / (3 : ℝ))) ^ (2 : ℝ)
        ≤ 2 * (1 * v / r ^ (1 + (2 : ℕ) / (3 : ℝ))) ^ (2 : ℝ) := by gcongr
      _ = 2 * (1 * (1 * v / r ^ (1 + (2 : ℕ) / (3 : ℝ))) ^ (2 : ℝ)) := by ring
      _ ≤ 2 * ((1 + ‖x₂‖ ^ 2 / 16) * (1 * v / r ^ (1 + (2 : ℕ) / (3 : ℝ))) ^ (2 : ℝ)) := by
          gcongr
  have hLamDec : HasLambdaDecay 3 (fun _ => 1) 0 :=
    (hasLambdaDecay_iff _ _ _).mpr ⟨le_rfl, fun r ρ _ _ _ => by simp⟩
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hloc : LocallyIntegrableOn (fun x => (W1p.value u x) ^ (3 : ℝ)) (Ω : Set _) volume := by
    refine IntegrableOn.locallyIntegrableOn ?_
    refine Integrable.mono' (integrableOn_const (C := (14 : ℝ) ^ (3 : ℝ)) measure_ball_lt_top.ne)
      (hm_u.pow_const 3).aestronglyMeasurable.restrict ?_
    filter_upwards [hu_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hxu hxΩ
    have hx4 : ‖x‖ < 4 := by simpa [Ω, mem_ball, dist_zero_right] using hxΩ
    have hx0 : |x.ofLp 0| ≤ 4 := (PiLp.norm_apply_le x (0 : Fin 2)).trans hx4.le
    have hlo : 0 ≤ W1p.value u x := by linarith [hxu, (abs_le.1 hx0).1]
    have hhi : W1p.value u x ≤ 14 := by linarith [hxu, (abs_le.1 hx0).2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlo 3)]
    exact Real.rpow_le_rpow hlo hhi (by norm_num)
  have h8R : ball x₀ (8 * (1 / 4 : ℝ)) ⊆ ball x₀ 3 := ball_subset_ball (by norm_num)
  have hRΩ : ball x₀ 3 ⊆ (Ω : Set _) := ball_subset_ball (by norm_num)
  have hd_le : (∫ x in ball x₀ (2 * (1 / 4)), (W1p.value u x) ^ (3 : ℝ) ∂volume) ^ (1 / 3 : ℝ) ≤
      14 := by
    have hb2_sub : ball x₀ (2 * (1 / 4 : ℝ)) ⊆ (Ω : Set _) :=
      (ball_subset_ball (by norm_num)).trans (h8R.trans hRΩ)
    have hpt : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * (1 / 4 : ℝ))),
        (W1p.value u x) ^ (3 : ℝ) ≤ 14 ^ (3 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hb2_sub hu_val,
        ae_restrict_mem measurableSet_ball] with x hxu hxB
      have hx1 : ‖x‖ < 1 := by
        have := mem_ball.1 hxB
        dsimp only [x₀] at this
        rw [dist_zero_right] at this
        linarith
      have hx0 : |x.ofLp 0| ≤ 4 := (PiLp.norm_apply_le x (0 : Fin 2)).trans (by linarith)
      have hlo : 0 ≤ W1p.value u x := by linarith [hxu, (abs_le.1 hx0).1]
      have hhi : W1p.value u x ≤ 14 := by linarith [hxu, (abs_le.1 hx0).2]
      exact Real.rpow_le_rpow hlo hhi (by norm_num)
    have hint_b : IntegrableOn (fun x => (W1p.value u x) ^ (3 : ℝ))
        (ball x₀ (2 * (1 / 4 : ℝ))) volume :=
      ((hloc.mono_set ((closedBall_subset_ball (by norm_num :
          2 * (1 / 4 : ℝ) < 8 * (1 / 4 : ℝ))).trans (h8R.trans hRΩ))).integrableOn_isCompact
        (isCompact_closedBall x₀ (2 * (1 / 4 : ℝ)))).mono_set ball_subset_closedBall
    have hvol_le : volume.real (ball x₀ (2 * (1 / 4 : ℝ))) ≤ 1 := by
      rw [volume_real_ball_eq_wh x₀ (by norm_num)]
      have hω := real_volume_ball_unit_le_two_pow 2
      norm_num at hω ⊢
      linarith
    have hint_le : ∫ x in ball x₀ (2 * (1 / 4)), (W1p.value u x) ^ (3 : ℝ) ∂volume ≤
        14 ^ (3 : ℝ) := by
      calc ∫ x in ball x₀ (2 * (1 / 4)), (W1p.value u x) ^ (3 : ℝ) ∂volume
          ≤ ∫ _x in ball x₀ (2 * (1 / 4)), (14 : ℝ) ^ (3 : ℝ) ∂volume :=
            integral_mono_ae hint_b (integrableOn_const measure_ball_lt_top.ne) hpt
        _ = 14 ^ (3 : ℝ) * volume.real (ball x₀ (2 * (1 / 4 : ℝ))) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 14 ^ (3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hvol_le (by norm_num)
        _ = 14 ^ (3 : ℝ) := mul_one _
    have hint_nn : 0 ≤ ∫ x in ball x₀ (2 * (1 / 4)), (W1p.value u x) ^ (3 : ℝ) ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hb2_sub hu_nn] with x hx
      exact Real.rpow_nonneg hx 3
    calc (∫ x in ball x₀ (2 * (1 / 4)), (W1p.value u x) ^ (3 : ℝ) ∂volume) ^ (1 / 3 : ℝ)
        ≤ (14 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hint_nn hint_le (by norm_num)
      _ = 14 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hPhi_diff : Φ (EuclideanSpace.single 0 2) 1 ≠ Φ 0 1 := by
    have hn_e : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by simp
    dsimp only [Φ]
    rw [hn_e, norm_zero]
    norm_num
  have hu_nonconst : ¬ ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value u x = 10 := by
    intro hconst
    let p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    have hb_sub : ball p₂ 1 ⊆ (Ω : Set _) := fun x hx => by
      have hp2_norm : ‖p₂‖ = 2 := by simp [p₂]
      rw [mem_ball] at hx
      change x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4
      rw [mem_ball, dist_zero_right]
      linarith [dist_eq_norm x p₂ ▸ hx, norm_sub_rev x p₂, norm_le_norm_sub_add x p₂]
    have hpos_m : volume (ball p₂ 1) ≠ 0 := (measure_ball_pos volume p₂ one_pos).ne'
    have hcontra : ∀ᵐ x ∂volume.restrict (ball p₂ 1), False := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hb_sub hconst
      have h2 := ae_restrict_of_ae_restrict_of_subset hb_sub hu_val
      have hp2_0 : p₂.ofLp 0 = 2 := by simp [p₂]
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_ball] with x hx10 hxu hxB
      have hle : |x.ofLp 0 - 2| ≤ ‖x - p₂‖ := by
        simpa only [PiLp.sub_apply, hp2_0, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - p₂) (0 : Fin 2)
      have hlt1 : |x.ofLp 0 - 2| < 1 :=
        hle.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hxB)
      linarith [(abs_lt.1 hlt1).1]
    have hbot := ae_iff.1 hcontra
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hbot
    exact hpos_m hbot
  obtain ⟨θ, hθ_pos, hwh⟩ := weakHarnack_locallyIntegrable (n := 2) (p := 3 / 2) (q := 4)
    (s := 3) (A := 2) (c := 128) (b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl
  obtain ⟨C, hC_pos, hwhd⟩ := hwh (d := 14) (by norm_num)
  obtain ⟨hint_θ, havg_θ⟩ := hwhd hΦ hDG hPhiLam hLamDec hu_nn hloc (by norm_num) h8R hRΩ hd_le
  exact ⟨u, θ, C, hθ_pos, hC_pos, hΦ, hDG, hPhiLam, hLamDec, hu_nn, hloc, hPhi_diff, hu_nonconst,
    hint_θ, havg_θ⟩

end Papers.arxiv_2304_04499
