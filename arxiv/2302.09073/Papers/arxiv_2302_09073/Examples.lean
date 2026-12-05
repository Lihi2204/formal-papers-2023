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

public import Papers.arxiv_2302_09073.Preliminaries

/-!
# Section 8.1: Particular Cases of Fractional Musielak--Sobolev Spaces

Formalizes the three benchmark special cases in Section 8.1 (`main.tex:1320-1350`) of
Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`), verifying that each kernel family satisfies
the standing structural hypotheses `(g_1)-(g_5)` and `(\mathcal{B}_f)` (plus `(A_1)` automatically
in the Orlicz case and the nonlocal double-phase operator splitting `\eqref{2eq100}`):

1. `example1_variable_exponent` (`main.tex:1326-1330`): fractional Sobolev spaces with two-point
   variable exponent `G_{x,y}(t) = |t|^{p(x,y)} / p(x,y)` (`1 < p^- ≤ p(x,y) ≤ p^+ < p^-_*`,
   `s * p^+ < d`).
2. `example2_orlicz` (`main.tex:1331-1339`): spatially homogeneous fractional Orlicz--Sobolev
   spaces `G_{x,y}(t) = M(t) = ∫_0^{|t|} τ m(τ) dτ` under `\eqref{3eqg}` and `\eqref{g55}`.
3. `example3_double_phase` and `example3_double_phase_operator_splitting` (`main.tex:1340-1350`,
   `\eqref{2eq100}`): nonlocal double-phase kernels
   `G_{x,y}(t) = |t|^p / p + b(x,y) |t|^q / q` (`1 < p < q < p_*`, `s * q < d`,
   `0 ≤ b(x,y) ≤ B_max`) and weak decomposition of `(-\Delta)^s_{g_{x,y}}` into the fractional
   `p`-Laplacian plus the `b(x,y)`-weighted fractional `q`-Laplacian.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

/-! ### 1. Example (1): Variable-exponent kernel $G_{x,y}(t) = \frac{1}{p(x,y)} |t|^{p(x,y)}$ -/

/-- Two-point radial density `t ↦ t ^ (p x y - 2)` generating the variable-exponent kernel
`G_{x,y}(t) = |t| ^ (p x y) / p x y` (`main.tex:1326-1328`). -/
@[expose]
def varExpTwoPointDensity {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  t ^ (p x y - 2)

/-- Section 8.1 Example `(1)` (`main.tex:1326-1330`): for any measurable two-point exponent
`p : ℝ^d → ℝ^d → ℝ` satisfying `1 < p^- ≤ p(x,y) ≤ p^+ < p^-_*` on an open set `Ω` with
`2 ≤ d`, `s ∈ (0, 1)`, and `s * p^+ < d`, `varExpTwoPointDensity p` generates
`G_{x,y}(t) = |t|^{p(x,y)} / p(x,y)`, flux `|t|^{p(x,y) - 2} t`, and satisfies `AssumesG14`,
`AssumesBf`, and `AssumesG5`. -/
theorem example1_variable_exponent {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1)
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pMinus pPlus : ℝ} (hp_lo : 1 < pMinus) (hp_le : pMinus ≤ pPlus)
    (hs_hi : s * pPlus < (d : ℝ)) (hp_crit : pPlus < fracSobolevConjugateExp d s pMinus)
    (hp_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p z.1 z.2)
    (hp_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, pMinus ≤ p x y ∧ p x y ≤ pPlus) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
      twoPointNFunctionOfDensity (varExpTwoPointDensity p) x y t = |t| ^ p x y / p x y) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointFlux (varExpTwoPointDensity p) x y t = |t| ^ (p x y - 2) * t) ∧
    AssumesG14 d s Ω (varExpTwoPointDensity p) pMinus pPlus ∧
    AssumesBf Ω (twoPointNFunctionOfDensity (varExpTwoPointDensity p)) pPlus⁻¹ pMinus⁻¹ ∧
    AssumesG5 s Ω (diagTrace (twoPointNFunctionOfDensity (varExpTwoPointDensity p))) := by
  have hp_pos : 0 < pMinus := zero_lt_one.trans hp_lo
  have hpP_pos : 0 < pPlus := hp_pos.trans_le hp_le
  have hs_lo : s * pMinus < (d : ℝ) := (mul_le_mul_of_nonneg_left hp_le hs0.le).trans_lt hs_hi
  have hG_eq : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
      twoPointNFunctionOfDensity (varExpTwoPointDensity p) x y t = |t| ^ p x y / p x y :=
    fun x hx y hy t ↦ nFunctionOfDensity_rpow_sub_two (hp_lo.trans_le (hp_bd x hx y hy).1) t
  have hflux_eq : ∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointFlux (varExpTwoPointDensity p) x y t = |t| ^ (p x y - 2) * t := fun x y t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hpos : 0 < -t := neg_pos.2 ht
      have h1 := twoPointFlux_neg (varExpTwoPointDensity p) x y (-t)
      rw [neg_neg, twoPointFlux_of_pos _ _ _ hpos] at h1
      rw [h1, varExpTwoPointDensity, abs_of_neg ht]
      ring
    · simp
    · rw [twoPointFlux_of_pos _ _ _ ht, varExpTwoPointDensity, abs_of_pos ht, mul_comm]
  have h14 : AssumesG14 d s Ω (varExpTwoPointDensity p) pMinus pPlus := {
    hd2 := hd2
    hs0 := hs0
    hs1 := hs1
    hg_lo := hp_lo
    hg_le := hp_le
    hs_lo := hs_lo
    hg_crit := hp_crit
    ha_meas := fun _ _ ↦ measurable_const.pow (hp_meas.sub_const 2)
    ha_on := fun x hx y hy ↦ by
      obtain ⟨hlo, hhi⟩ := hp_bd x hx y hy
      have hpxy : 1 < p x y := hp_lo.trans_le hlo
      have hpxy_pos : 0 < p x y := zero_lt_one.trans hpxy
      refine ⟨isNFunctionDensity_rpow_sub_two hpxy, fun s₁ hs₁ s₂ hs₂ hst ↦ ?_,
        hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
      · have heq : ∀ u > (0 : ℝ), u * varExpTwoPointDensity p x y u = u ^ (p x y - 1) :=
          fun u hu ↦ by
            dsimp [varExpTwoPointDensity]
            rw [mul_comm, ← Real.rpow_add_one hu.ne']
            ring_nf
        dsimp only
        rw [heq s₁ hs₁, heq s₂ hs₂]
        exact Real.rpow_lt_rpow hs₁.out.le hst (sub_pos.2 hpxy)
      · rw [hG_eq x hx y hy t, abs_of_pos ht, varExpTwoPointDensity, ← Real.rpow_two,
          ← Real.rpow_add ht, show p x y - 2 + 2 = p x y by ring]
        have hnn : 0 ≤ t ^ p x y / p x y := div_nonneg (Real.rpow_nonneg ht.le _) hpxy_pos.le
        exact ⟨(mul_le_mul_of_nonneg_right hlo hnn).trans_eq (mul_div_cancel₀ _ hpxy_pos.ne'),
          (mul_div_cancel₀ (t ^ p x y) hpxy_pos.ne').symm.le.trans
            (mul_le_mul_of_nonneg_right hhi hnn)⟩ }
  have hbf : AssumesBf Ω (twoPointNFunctionOfDensity (varExpTwoPointDensity p))
      pPlus⁻¹ pMinus⁻¹ := by
    refine assumesBf_iff.2 ⟨inv_pos.2 hpP_pos, (inv_le_inv₀ hpP_pos hp_pos).2 hp_le,
      fun x hx y hy ↦ ?_⟩
    rw [hG_eq x hx y hy 1, abs_one, Real.one_rpow, one_div]
    have hpxy_pos : 0 < p x y := hp_pos.trans_le (hp_bd x hx y hy).1
    exact ⟨(inv_le_inv₀ hpP_pos hpxy_pos).2 (hp_bd x hx y hy).2,
      (inv_le_inv₀ hpxy_pos hp_pos).2 (hp_bd x hx y hy).1⟩
  exact ⟨hG_eq, hflux_eq, h14, hbf, assumesG5_of_lt_dim hΩ h14 hs_hi⟩

/-! ### 2. Example (2): Spatially homogeneous Orlicz kernel $G_{x,y}(t) = M(t)$ -/

/-- Spatially homogeneous two-point density `(x, y, t) ↦ m_dens t` generating the Orlicz kernel
`G_{x,y}(t) = M(t)` (`main.tex:1331-1339`). -/
@[expose]
def orliczTwoPointDensity {d : ℕ} (m_dens : ℝ → ℝ)
    (_ _ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  m_dens t

/-- Section 8.1 Example `(2)` (`main.tex:1331-1339`): for any spatially homogeneous $N$-function
density `m_dens : ℝ → ℝ` satisfying `\eqref{3eqg}` (`1 < m^- ≤ m(t) t / M(t) ≤ m^+ < m^-_*`,
`s * m^- < d`) and `\eqref{g55}` (`FracDonaldsonTrudinger d s M`), the constant two-point kernel
`G_{x,y}(t) = M(t)` satisfies `AssumesG14`, `AssumesBf`, `TwoPointA1` (with `β = 1`), and
`AssumesG5`. -/
theorem example2_orlicz {d : ℕ} {s : ℝ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1)
    {m_dens : ℝ → ℝ} (hm_dens : IsNFunctionDensity m_dens)
    (hm_strict : StrictMonoOn (fun t ↦ t * m_dens t) (Ioi 0))
    {mMinus mPlus : ℝ} (hm_lo : 1 < mMinus) (hm_le : mMinus ≤ mPlus)
    (hs_lo : s * mMinus < (d : ℝ)) (hm_crit : mPlus < fracSobolevConjugateExp d s mMinus)
    (hsim : HasSimonenkoBounds m_dens (nFunctionOfDensity m_dens) mMinus mPlus)
    (hdt : FracDonaldsonTrudinger d s (nFunctionOfDensity m_dens)) :
    let M := nFunctionOfDensity m_dens
    (twoPointNFunctionOfDensity (orliczTwoPointDensity (d := d) m_dens) = fun _ _ t ↦ M t) ∧
    AssumesG14 d s Ω (orliczTwoPointDensity m_dens) mMinus mPlus ∧
    AssumesBf Ω (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens)) (M 1) (M 1) ∧
    TwoPointA1 d Ω (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens)) 1 ∧
    AssumesG5 s Ω (diagTrace (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens))) := by
  intro M
  have hG_eq : twoPointNFunctionOfDensity (orliczTwoPointDensity (d := d) m_dens) =
      fun _ _ t ↦ M t := rfl
  have hM1_pos : 0 < M 1 := hm_dens.isNFunction.pos_of_ne_zero one_ne_zero
  have h14 : AssumesG14 d s Ω (orliczTwoPointDensity m_dens) mMinus mPlus := {
    hd2 := hd2
    hs0 := hs0
    hs1 := hs1
    hg_lo := hm_lo
    hg_le := hm_le
    hs_lo := hs_lo
    hg_crit := hm_crit
    ha_meas := fun _ _ ↦ measurable_const
    ha_on := fun _ _ _ _ ↦ ⟨hm_dens, hm_strict, hsim⟩ }
  have hbf : AssumesBf Ω (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens))
      (M 1) (M 1) :=
    assumesBf_iff.2 ⟨hM1_pos, le_rfl, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have ha1 : TwoPointA1 d Ω (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens)) 1 := by
    rw [hG_eq]
    exact twoPointA1_const d Ω M
  have hg5 : AssumesG5 s Ω
      (diagTrace (twoPointNFunctionOfDensity (orliczTwoPointDensity m_dens))) :=
    assumesG5_iff.2 fun _ _ ↦ hdt
  exact ⟨hG_eq, h14, hbf, ha1, hg5⟩

/-! ### 3. Example (3): Nonlocal double-phase kernel and operator splitting `\eqref{2eq100}` -/

/-- Nonlocal double-phase two-point density `t ↦ t^{p-2} + b(x,y) t^{q-2}` generating
`G_{x,y}(t) = |t|^p / p + b(x,y) |t|^q / q` (`main.tex:1340`). -/
@[expose]
def doublePhaseDensity {d : ℕ} (p q : ℝ)
    (b_dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  t ^ (p - 2) + b_dp x y * t ^ (q - 2)

/-- Section 8.1 Example `(3)` (`main.tex:1340-1350`): for `1 < p < q < p_*` with `s * q < d` and
measurable bounded nonnegative modulation `0 ≤ b_dp(x,y) ≤ B_max` on an open set `Ω`, the nonlocal
double-phase density generates `G_{x,y}(t) = |t|^p / p + b_dp(x,y) |t|^q / q`, pointwise operator
splitting `g_{x,y}(t) = |t|^{p-2} t + b_dp(x,y) |t|^{q-2} t` (`\eqref{2eq100}`), and satisfies
`AssumesG14` with `(p, q)`, `AssumesBf`, and `AssumesG5`. -/
theorem example3_double_phase {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1)
    {p q B_max : ℝ} (hp1 : 1 < p) (hpq : p < q) (hsq : s * q < (d : ℝ))
    (hq_crit : q < fracSobolevConjugateExp d s p)
    {b_dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b_dp z.1 z.2)
    (hB_nn : 0 ≤ B_max)
    (hb_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ b_dp x y ∧ b_dp x y ≤ B_max) :
    (∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp) x y t =
        |t| ^ p / p + b_dp x y * (|t| ^ q / q)) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointFlux (doublePhaseDensity p q b_dp) x y t =
        |t| ^ (p - 2) * t + b_dp x y * (|t| ^ (q - 2) * t)) ∧
    AssumesG14 d s Ω (doublePhaseDensity p q b_dp) p q ∧
    AssumesBf Ω (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp))
      p⁻¹ (p⁻¹ + B_max * q⁻¹) ∧
    AssumesG5 s Ω (diagTrace (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp))) := by
  have hq1 : 1 < q := hp1.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hsp : s * p < (d : ℝ) := (mul_le_mul_of_nonneg_left hpq.le hs0.le).trans_lt hsq
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp) x y t =
        |t| ^ p / p + b_dp x y * (|t| ^ q / q) := fun x y t ↦ by
    rw [twoPointNFunctionOfDensity_def, nFunctionOfDensity_def]
    have hp_int : IntervalIntegrable (fun τ : ℝ ↦ τ * τ ^ (p - 2)) volume 0 |t| := by
      have := (isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hp1)).1
      have hcont : ContinuousOn (fun τ : ℝ ↦ τ * τ ^ (p - 2)) (Ici 0) := by
        intro z hz
        rcases eq_or_lt_of_le hz with rfl | hz_pos
        · rw [ContinuousWithinAt, zero_mul,
            show (Ici (0 : ℝ)) = insert 0 (Ioi 0) by ext w; simp [le_iff_eq_or_lt, eq_comm],
            nhdsWithin_insert, tendsto_sup]
          exact ⟨by simpa [zero_mul] using tendsto_pure_nhds (fun s : ℝ ↦ s * s ^ (p - 2)) 0,
            (isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hp1)).2.2.2.1⟩
        · exact (continuousAt_id.mul (this.continuousAt (Ioi_mem_nhds hz_pos))).continuousWithinAt
      exact (hcont.mono (by rw [Set.uIcc_of_le (abs_nonneg t)]; exact Icc_subset_Ici_self))
        |>.intervalIntegrable
    have hq_int : IntervalIntegrable (fun τ : ℝ ↦ τ * τ ^ (q - 2)) volume 0 |t| := by
      have := (isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hq1)).1
      have hcont : ContinuousOn (fun τ : ℝ ↦ τ * τ ^ (q - 2)) (Ici 0) := by
        intro z hz
        rcases eq_or_lt_of_le hz with rfl | hz_pos
        · rw [ContinuousWithinAt, zero_mul,
            show (Ici (0 : ℝ)) = insert 0 (Ioi 0) by ext w; simp [le_iff_eq_or_lt, eq_comm],
            nhdsWithin_insert, tendsto_sup]
          exact ⟨by simpa [zero_mul] using tendsto_pure_nhds (fun s : ℝ ↦ s * s ^ (q - 2)) 0,
            (isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hq1)).2.2.2.1⟩
        · exact (continuousAt_id.mul (this.continuousAt (Ioi_mem_nhds hz_pos))).continuousWithinAt
      exact (hcont.mono (by rw [Set.uIcc_of_le (abs_nonneg t)]; exact Icc_subset_Ici_self))
        |>.intervalIntegrable
    have hfun : (fun τ : ℝ ↦ τ * doublePhaseDensity p q b_dp x y τ) =
        fun τ ↦ τ * τ ^ (p - 2) + b_dp x y * (τ * τ ^ (q - 2)) := by
      ext τ; dsimp [doublePhaseDensity]; ring
    rw [hfun, intervalIntegral.integral_add hp_int (hq_int.const_mul _),
      intervalIntegral.integral_const_mul]
    have hrp : ∫ τ in (0 : ℝ)..|t|, τ * τ ^ (p - 2) = |t| ^ p / p := by
      simpa [nFunctionOfDensity_def] using nFunctionOfDensity_rpow_sub_two hp1 t
    have hrq : ∫ τ in (0 : ℝ)..|t|, τ * τ ^ (q - 2) = |t| ^ q / q := by
      simpa [nFunctionOfDensity_def] using nFunctionOfDensity_rpow_sub_two hq1 t
    rw [hrp, hrq]
  have hflux_eq : ∀ x y : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      twoPointFlux (doublePhaseDensity p q b_dp) x y t =
        |t| ^ (p - 2) * t + b_dp x y * (|t| ^ (q - 2) * t) := fun x y t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hpos : 0 < -t := neg_pos.2 ht
      have h1 := twoPointFlux_neg (doublePhaseDensity p q b_dp) x y (-t)
      rw [neg_neg, twoPointFlux_of_pos _ _ _ hpos] at h1
      rw [h1, doublePhaseDensity, abs_of_neg ht]
      ring
    · simp
    · rw [twoPointFlux_of_pos _ _ _ ht, doublePhaseDensity, abs_of_pos ht]
      ring
  obtain ⟨hcp, hpp, hmp, hl0p, hlip⟩ :=
    isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hp1)
  obtain ⟨hcq, hpq_d, hmq, hl0q, _⟩ :=
    isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hq1)
  have h14 : AssumesG14 d s Ω (doublePhaseDensity p q b_dp) p q := {
    hd2 := hd2
    hs0 := hs0
    hs1 := hs1
    hg_lo := hp1
    hg_le := hpq.le
    hs_lo := hsp
    hg_crit := hq_crit
    ha_meas := fun _ _ ↦ measurable_const.add (hb_meas.mul measurable_const)
    ha_on := fun x hx y hy ↦ by
      have hb_nn : 0 ≤ b_dp x y := (hb_bd x hx y hy).1
      refine ⟨isNFunctionDensity_iff.2 ⟨hcp.add (continuousOn_const.mul hcq),
        fun t ht ↦ add_pos_of_pos_of_nonneg (hpp t ht) (mul_nonneg hb_nn (hpq_d t ht).le),
        ?_, ?_, ?_⟩, ?_, hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
      · intro s₁ hs₁ s₂ hs₂ hle
        dsimp [doublePhaseDensity]
        calc s₁ * (s₁ ^ (p - 2) + b_dp x y * s₁ ^ (q - 2))
            = s₁ * s₁ ^ (p - 2) + b_dp x y * (s₁ * s₁ ^ (q - 2)) := by ring
          _ ≤ s₂ * s₂ ^ (p - 2) + b_dp x y * (s₂ * s₂ ^ (q - 2)) :=
              add_le_add (hmp hs₁ hs₂ hle) (mul_le_mul_of_nonneg_left (hmq hs₁ hs₂ hle) hb_nn)
          _ = s₂ * (s₂ ^ (p - 2) + b_dp x y * s₂ ^ (q - 2)) := by ring
      · have h0 : Tendsto (fun t ↦ t * t ^ (p - 2) + b_dp x y * (t * t ^ (q - 2)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using hl0p.add (hl0q.const_mul (b_dp x y))
        exact h0.congr fun t ↦ by dsimp [doublePhaseDensity]; ring
      · refine tendsto_atTop_mono' atTop
          (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) hlip
        dsimp [doublePhaseDensity]
        have hnn : 0 ≤ b_dp x y * (t * t ^ (q - 2)) :=
          mul_nonneg hb_nn (mul_nonneg ht.le (Real.rpow_nonneg ht.le _))
        linarith
      · intro s₁ hs₁ s₂ hs₂ hlt
        have heq_r : ∀ r : ℝ, ∀ u > (0 : ℝ), u * u ^ (r - 2) = u ^ (r - 1) := fun r u hu ↦ by
          rw [mul_comm, ← Real.rpow_add_one hu.ne']; ring_nf
        dsimp only [doublePhaseDensity]
        calc s₁ * (s₁ ^ (p - 2) + b_dp x y * s₁ ^ (q - 2))
            = s₁ ^ (p - 1) + b_dp x y * s₁ ^ (q - 1) := by
                rw [mul_add, ← mul_left_comm (b_dp x y), heq_r p s₁ hs₁, heq_r q s₁ hs₁]
          _ < s₂ ^ (p - 1) + b_dp x y * s₂ ^ (q - 1) :=
              add_lt_add_of_lt_of_le (Real.rpow_lt_rpow hs₁.out.le hlt (sub_pos.2 hp1))
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hs₁.out.le hlt.le (sub_pos.2 hq1).le) hb_nn)
          _ = s₂ * (s₂ ^ (p - 2) + b_dp x y * s₂ ^ (q - 2)) := by
                rw [mul_add, ← mul_left_comm (b_dp x y), heq_r p s₂ hs₂, heq_r q s₂ hs₂]
      · rw [hG_eq x y t, abs_of_pos ht, doublePhaseDensity]
        have htp : t ^ (p - 2) * t ^ 2 = t ^ p := by
          rw [← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
        have htq : t ^ (q - 2) * t ^ 2 = t ^ q := by
          rw [← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
        have h1 : (t ^ (p - 2) + b_dp x y * t ^ (q - 2)) * t ^ 2 =
            t ^ p + b_dp x y * t ^ q := by
          rw [add_mul, mul_assoc, htp, htq]
        rw [h1]
        have hp_div_q : p / q ≤ 1 := (div_le_one hq0).2 hpq.le
        have hq_div_p : 1 ≤ q / p := (one_le_div hp0).2 hpq.le
        refine ⟨?_, ?_⟩
        · calc p * (t ^ p / p + b_dp x y * (t ^ q / q))
              = t ^ p + b_dp x y * ((p / q) * t ^ q) := by
                  rw [mul_add, mul_div_cancel₀ _ hp0.ne']
                  congr 1; ring
            _ ≤ t ^ p + b_dp x y * (1 * t ^ q) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hp_div_q (Real.rpow_nonneg ht.le _)) hb_nn)
            _ = t ^ p + b_dp x y * t ^ q := by ring
        · calc t ^ p + b_dp x y * t ^ q
              ≤ (q / p) * t ^ p + b_dp x y * t ^ q :=
                add_le_add ((le_mul_iff_one_le_left (Real.rpow_pos_of_pos ht _)).2 hq_div_p) le_rfl
            _ = q * (t ^ p / p + b_dp x y * (t ^ q / q)) := by
                rw [mul_add]
                congr 1
                · ring
                · rw [← mul_assoc, mul_comm q (b_dp x y), mul_assoc, mul_div_cancel₀ _ hq0.ne'] }
  have hbf : AssumesBf Ω (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp))
      p⁻¹ (p⁻¹ + B_max * q⁻¹) := by
    refine assumesBf_iff.2 ⟨inv_pos.2 hp0, le_add_of_nonneg_right (by positivity),
      fun x hx y hy ↦ ?_⟩
    rw [hG_eq x y 1, abs_one, Real.one_rpow, Real.one_rpow, one_div, one_div]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (hb_bd x hx y hy).1 (inv_nonneg.2 hq0.le)),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb_bd x hx y hy).2 (inv_nonneg.2 hq0.le))⟩
  exact ⟨hG_eq, hflux_eq, h14, hbf, assumesG5_of_lt_dim hΩ h14 hsq⟩

/-- Weak operator splitting `\eqref{2eq100}` (`main.tex:1341-1349`) for the nonlocal double-phase
problem on `ℝ^d`: for all `u, v ∈ W^{s, G_{x,y}}(\mathbb{R}^d)`, the Musielak `g_{x,y}`-Laplacian
pairing splits into the fractional `p`-Laplacian pairing plus the `b_dp(x,y)`-weighted fractional
`q`-Laplacian pairing. -/
theorem example3_double_phase_operator_splitting {d : ℕ} {s : ℝ}
    (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1)
    {p q B_max : ℝ} (hp1 : 1 < p) (hpq : p < q) (hsq : s * q < (d : ℝ))
    (hq_crit : q < fracSobolevConjugateExp d s p)
    {b_dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b_dp z.1 z.2)
    (hB_nn : 0 ≤ B_max)
    (hb_bd : ∀ x y, 0 ≤ b_dp x y ∧ b_dp x y ≤ B_max) :
    let hdp := (example3_double_phase isOpen_univ hd2 hs0 hs1 hp1 hpq hsq hq_crit hb_meas hB_nn
      (fun x _ y _ ↦ hb_bd x y)).2.2.1
    let _ : Fact (IsGenNFunction (uncurryTwoPoint
      (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp)))) := ⟨hdp.isGenNFunction_univ⟩
    ∀ u v : FractionalMusielakSobolev d s
        (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp)) Set.univ,
      fracGagliardoFDeriv hdp.isGenNFunctionDensity_univ hdp.hg_lo hdp.hg_le
          hdp.hasUniformSimonenkoBounds_univ u v =
        (∫ z, |fracDiffQuot s u z| ^ (p - 2) * fracDiffQuot s u z * fracDiffQuot s v z
            ∂(fracGagliardoMeasure d Set.univ)) +
          ∫ z, b_dp z.1 z.2 * (|fracDiffQuot s u z| ^ (q - 2) * fracDiffQuot s u z) *
            fracDiffQuot s v z ∂(fracGagliardoMeasure d Set.univ) := by
  intro hdp _ u v
  have hflux_dp := (example3_double_phase isOpen_univ hd2 hs0 hs1 hp1 hpq hsq hq_crit hb_meas hB_nn
    (fun x _ y _ ↦ hb_bd x y)).2.1
  -- Compare with pure p-Laplacian (`b_dp = 0`) to obtain integrability of both pieces cleanly
  have h0_all := example3_double_phase (d := d) (s := s) (Ω := Set.univ) isOpen_univ hd2 hs0 hs1
    hp1 hpq hsq hq_crit (b_dp := fun _ _ ↦ 0) (B_max := 0) measurable_const le_rfl
    (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
  have hG_dp := (example3_double_phase isOpen_univ hd2 hs0 hs1 hp1 hpq hsq hq_crit hb_meas hB_nn
    (fun x _ y _ ↦ hb_bd x y)).1
  have hG_0 := h0_all.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans (hp1.trans hpq)
  have hle_G : ∀ x y t,
      twoPointNFunctionOfDensity (doublePhaseDensity p q fun _ _ ↦ 0) x y t ≤
        twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp) x y t := fun x y t ↦ by
    rw [hG_0 x y t, hG_dp x y t, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (hb_bd x y).1
      (div_nonneg (Real.rpow_nonneg (abs_nonneg t) _) hq0.le))
  have : Fact (IsGenNFunction (uncurryTwoPoint
      (twoPointNFunctionOfDensity (doublePhaseDensity p q fun _ _ ↦ 0)))) :=
    ⟨h0_all.2.2.1.isGenNFunction_univ⟩
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint
      (doublePhaseDensity p q fun _ _ ↦ 0)))) :=
    ⟨h0_all.2.2.1.isGenNFunctionDensity_univ.isGenNFunction⟩
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint
      (doublePhaseDensity p q b_dp)))) :=
    ⟨hdp.isGenNFunctionDensity_univ.isGenNFunction⟩
  have hmem0 : ∀ w : FractionalMusielakSobolev d s
      (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp)) Set.univ,
      MemGenMusielakOrlicz (genNFunctionOfDensity (uncurryTwoPoint
        (doublePhaseDensity p q fun _ _ ↦ 0))) (fracDiffQuot s w)
        (fracGagliardoMeasure d Set.univ) := fun w ↦ by
    have hgw := w.memGenMusielakOrlicz_fracDiffQuot
    refine ⟨hgw.1, (le_iInf₂ fun r hr ↦ le_iInf fun hmod ↦
      iInf₂_le_of_le r hr (iInf_le _ ((lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans
        hmod))).trans_lt hgw.2⟩
    rw [← uncurryTwoPoint_twoPointNFunctionOfDensity]
    exact hle_G z.1 z.2 _
  let u₀_p := (hmem0 u).toMusielakOrliczSpace (fracDiffQuot s u)
  let v₀_p := (hmem0 v).toMusielakOrliczSpace (fracDiffQuot s v)
  have hip : Integrable
      (fun z ↦ |fracDiffQuot s u z| ^ (p - 2) * fracDiffQuot s u z * fracDiffQuot s v z)
      (fracGagliardoMeasure d Set.univ) := by
    have hi := MusielakOrliczSpace.integrable_mul v₀_p
      (musielakFluxMap h0_all.2.2.1.isGenNFunctionDensity_univ hp1 hpq.le
        h0_all.2.2.1.hasUniformSimonenkoBounds_univ u₀_p)
    refine hi.congr ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem0 v),
      coeFn_musielakFluxMap h0_all.2.2.1.isGenNFunctionDensity_univ hp1 hpq.le
        h0_all.2.2.1.hasUniformSimonenkoBounds_univ u₀_p,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem0 u)] with z hzv hfl hzu
    rw [hzv, hfl, hzu, ← twoPointFlux_def, h0_all.2.1 z.1 z.2, zero_mul, add_zero, mul_comm]
  have hidp : Integrable
      (fun z ↦ twoPointFlux (doublePhaseDensity p q b_dp) z.1 z.2 (fracDiffQuot s u z) *
        fracDiffQuot s v z) (fracGagliardoMeasure d Set.univ) := by
    have hmem_dp : ∀ w : FractionalMusielakSobolev d s
        (twoPointNFunctionOfDensity (doublePhaseDensity p q b_dp)) Set.univ,
        MemGenMusielakOrlicz (genNFunctionOfDensity (uncurryTwoPoint (doublePhaseDensity p q b_dp)))
          (fracDiffQuot s w) (fracGagliardoMeasure d Set.univ) := fun w ↦ by
      rw [← uncurryTwoPoint_twoPointNFunctionOfDensity]
      exact w.memGenMusielakOrlicz_fracDiffQuot
    let u_dp := (hmem_dp u).toMusielakOrliczSpace (fracDiffQuot s u)
    let v_dp := (hmem_dp v).toMusielakOrliczSpace (fracDiffQuot s v)
    have hi := MusielakOrliczSpace.integrable_mul v_dp
      (musielakFluxMap hdp.isGenNFunctionDensity_univ hp1 hpq.le
        hdp.hasUniformSimonenkoBounds_univ u_dp)
    refine hi.congr ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem_dp v),
      coeFn_musielakFluxMap hdp.isGenNFunctionDensity_univ hp1 hpq.le
        hdp.hasUniformSimonenkoBounds_univ u_dp,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem_dp u)] with z hzv hfl hzu
    rw [hzv, hfl, hzu, ← twoPointFlux_def, mul_comm]
  have hiq : Integrable
      (fun z ↦ b_dp z.1 z.2 * (|fracDiffQuot s u z| ^ (q - 2) * fracDiffQuot s u z) *
        fracDiffQuot s v z) (fracGagliardoMeasure d Set.univ) := by
    refine (hidp.sub hip).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [hflux_dp z.1 z.2]
    ring
  rw [(weak_diff_gagliardo hdp u).2 v, ← integral_add hip hiq]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [hflux_dp z.1 z.2]
  ring

end
end
end Papers.arxiv_2302_09073
