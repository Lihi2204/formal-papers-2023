module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07075.DipoleDynamics
public import Papers.arxiv_2302_07075.OpenPeriodicOrbits
public import Papers.arxiv_2302_07075.OrbitGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transverse Crossing Parity and Magnetic Latitude Asymmetry

Formalization of the qualitative crossing-index parity statements in Subsection IV.B and the
magnetic-latitude symmetry diagnostic `\lambda_{\max} + \lambda_{\min}` in Subsection IV.D of
Hanrui Pang, Siming Liu, and Rong Liu, *Orbits of charged particles with an azimuthal initial
velocity in a dipole magnetic field* (`arXiv:2302.07075v1`), proved under standard Lean axioms.

## Main declarations

* `transverse_crossing_parity`: endpoint sign-parity theorem for `C¹` functions with transverse
  interior zeros on `[a, b]`.
* `thalwegGap`, `thalwegGap_eq_zero_iff`: signed potential-thalweg discrepancy
  `\rho^2 - (z^2 + \rho^2)^{3/2}`.
* `equatorial_crossing_parity`, `thalweg_crossing_parity`: half-period endpoint parity for
  transverse crossings of the equatorial plane `z = 0` and the potential thalweg `V = 0`.
* `dipoleLatitude`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.dipoleLatitude_antiperiodic`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.dipoleLatitude_sSup_add_sInf_eq_zero`:
  antiperiodicity and vanishing of `\lambda_{\max} + \lambda_{\min}` on symmetric open periodic
  orbits.

## Source correspondence

* `apssamp.tex`, Subsection IV.B: `transverse_crossing_parity`, `thalwegGap`,
  `equatorial_crossing_parity`, `thalweg_crossing_parity`.
* `apssamp.tex`, Subsection IV.D: `dipoleLatitude`, `dipoleLatitude_antiperiodic`,
  `dipoleLatitude_sSup_add_sInf_eq_zero`.
-/

public section

namespace Papers.arxiv_2302_07075

open scoped Topology Pointwise

/-! ### Transverse Crossing Parity (Subsection IV.B) -/

private lemma hasDerivAt_sign_crossing {φ : ℝ → ℝ} {c d : ℝ}
    (hderiv : HasDerivAt φ d c) (hc : φ c = 0) (hd : d ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (c - δ) (c + δ), t ≠ c → 0 < d * (t - c) * φ t := by
  have hslope : Filter.Tendsto (fun t ↦ (φ t - φ c) / (t - c)) (𝓝[≠] c) (𝓝 d) := by
    have hshift :
        Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (φ (c + h) - φ c)) (𝓝[≠] 0) (𝓝 d) :=
      hderiv.tendsto_slope_zero
    have hcomp : Filter.Tendsto (fun t : ℝ ↦ t - c) (𝓝[≠] c) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ ↦ t - c) c := continuousAt_id.sub continuousAt_const
        simpa using this.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_ne_zero.mpr ht
    refine (hshift.comp hcomp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
  have hprod : Filter.Tendsto (fun t ↦ d * ((φ t - φ c) / (t - c))) (𝓝[≠] c) (𝓝 (d * d)) :=
    tendsto_const_nhds.mul hslope
  have hev : ∀ᶠ t in 𝓝[≠] c, 0 < d * ((φ t - φ c) / (t - c)) :=
    hprod.eventually (Ioi_mem_nhds (mul_self_pos.mpr hd))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun t ht hne ↦ ?_⟩
  have hmem : t ∈ Metric.ball c δ ∩ ({c}ᶜ : Set ℝ) := by
    refine ⟨Metric.mem_ball.mpr ?_, hne⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpos : 0 < d * ((φ t - φ c) / (t - c)) := hsub hmem
  rw [hc, sub_zero] at hpos
  have hsq : 0 < (t - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hmul := mul_pos hpos hsq
  have hid : d * (φ t / (t - c)) * (t - c) ^ 2 = d * (t - c) * φ t := by
    have htc : t - c ≠ 0 := sub_ne_zero.mpr hne
    field_simp [htc]
  linarith

private lemma no_zeros_same_sign {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hno : ∀ t ∈ Set.Icc a b, φ t ≠ 0) :
    0 < φ a * φ b := by
  have ha_ne : φ a ≠ 0 := hno a (Set.left_mem_Icc.mpr hab)
  have hb_ne : φ b ≠ 0 := hno b (Set.right_mem_Icc.mpr hab)
  by_contra hle
  push Not at hle
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hb_pos : 0 < φ b := by
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · exact False.elim (by nlinarith)
      · exact hb_pos
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
    exact hno c hc_mem hc_eq
  · have hb_neg : φ b < 0 := by
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · exact hb_neg
      · exact False.elim (by nlinarith)
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb_neg.le, ha_pos.le⟩
    exact hno c hc_mem hc_eq

private lemma transverse_zeros_finite {φ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ φ (Set.Ioo a b))
    (ha : φ a ≠ 0) (hb : φ b ≠ 0)
    (htrans : ∀ t ∈ Set.Ioo a b, φ t = 0 → deriv φ t ≠ 0) :
    ({t ∈ Set.Ioo a b | φ t = 0}).Finite := by
  set Z : Set ℝ := {t ∈ Set.Ioo a b | φ t = 0}
  by_contra hinf
  have hsub : Z ⊆ Set.Icc a b := fun _ ht ↦ Set.Ioo_subset_Icc_self ht.1
  obtain ⟨c, hc_mem, hc_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
  have hc_zero : φ c = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hcont c hc_mem) ε hε
    obtain ⟨y, ⟨hy_ball, hy_Z⟩, hy_ne⟩ :=
      accPt_iff_nhds.mp hc_acc (Metric.ball c δ) (Metric.ball_mem_nhds c hδ)
    have h1 := hdist (hsub hy_Z) hy_ball
    rw [hy_Z.2, dist_zero_left, Real.norm_eq_abs] at h1
    rw [Real.dist_eq, sub_zero]
    exact h1.le
  have hc_Ioo : c ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hc_mem.1 (fun heq ↦ ha (heq ▸ hc_zero)),
     lt_of_le_of_ne hc_mem.2 (fun heq ↦ hb (heq.symm ▸ hc_zero))⟩
  have hd_at : HasDerivAt φ (deriv φ c) c :=
    ((hdiff c hc_Ioo).differentiableAt (isOpen_Ioo.mem_nhds hc_Ioo)).hasDerivAt
  obtain ⟨δ, hδ, hsign⟩ := hasDerivAt_sign_crossing hd_at hc_zero (htrans c hc_Ioo hc_zero)
  obtain ⟨t, ⟨ht_ball, ht_Z⟩, ht_ne⟩ :=
    accPt_iff_nhds.mp hc_acc (Set.Ioo (c - δ) (c + δ))
      (Ioo_mem_nhds (by linarith) (by linarith))
  have hpos := hsign t ht_ball ht_ne
  rw [ht_Z.2, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma transverse_crossing_parity_aux :
    ∀ (n : ℕ) {φ : ℝ → ℝ} {a b : ℝ},
      a < b → ContinuousOn φ (Set.Icc a b) → DifferentiableOn ℝ φ (Set.Ioo a b) →
      φ a ≠ 0 → φ b ≠ 0 → (∀ t ∈ Set.Ioo a b, φ t = 0 → deriv φ t ≠ 0) →
      ∀ (hfin : ({t ∈ Set.Ioo a b | φ t = 0}).Finite), hfin.toFinset.card = n →
        ((φ a * φ b < 0 ↔ Odd n) ∧ (0 < φ a * φ b ↔ Even n)) := by
  intro n
  induction n with
  | zero =>
    intro φ a b hab hcont hdiff ha hb _ hfin hcard
    have hno : ∀ t ∈ Set.Icc a b, φ t ≠ 0 := by
      intro t ht hzero
      have ht_Ioo : t ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne ht.1 (fun heq ↦ ha (heq ▸ hzero)),
         lt_of_le_of_ne ht.2 (fun heq ↦ hb (heq.symm ▸ hzero))⟩
      have hmem : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨ht_Ioo, hzero⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty t hmem
    have hpos : 0 < φ a * φ b := no_zeros_same_sign hab.le hcont hno
    refine ⟨⟨fun hlt ↦ False.elim (by linarith), fun hodd ↦ False.elim (Nat.not_odd_zero hodd)⟩,
      ⟨fun _ ↦ Even.zero, fun _ ↦ hpos⟩⟩
  | succ m ih =>
    intro φ a b hab hcont hdiff ha hb htrans hfin hcard
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
    set t₁ : ℝ := hfin.toFinset.min' hne
    have ht₁_mem : t₁ ∈ hfin.toFinset := Finset.min'_mem hfin.toFinset hne
    have ht₁_set : t₁ ∈ Set.Ioo a b ∧ φ t₁ = 0 := hfin.mem_toFinset.mp ht₁_mem
    have ht₁_Ioo : t₁ ∈ Set.Ioo a b := ht₁_set.1
    have ht₁_zero : φ t₁ = 0 := ht₁_set.2
    have hno_left : ∀ t ∈ Set.Ioo a t₁, φ t ≠ 0 := by
      intro t ht hzero
      have ht_mem : t ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨⟨ht.1, ht.2.trans ht₁_Ioo.2⟩, hzero⟩
      have hle := Finset.min'_le hfin.toFinset t ht_mem
      linarith [ht.2]
    have hd_at : HasDerivAt φ (deriv φ t₁) t₁ :=
      ((hdiff t₁ ht₁_Ioo).differentiableAt (isOpen_Ioo.mem_nhds ht₁_Ioo)).hasDerivAt
    have hd_ne : deriv φ t₁ ≠ 0 := htrans t₁ ht₁_Ioo ht₁_zero
    obtain ⟨δ, hδ, hsign⟩ := hasDerivAt_sign_crossing hd_at ht₁_zero hd_ne
    set l : ℝ := t₁ - min (δ / 2) ((t₁ - a) / 2)
    set r : ℝ := t₁ + min (δ / 2) ((b - t₁) / 2)
    have hl_lt : l < t₁ := by
      have hmin_pos : 0 < min (δ / 2) ((t₁ - a) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₁_Ioo.1))
      dsimp [l]; linarith
    have ha_lt_l : a < l := by
      have hmin_le : min (δ / 2) ((t₁ - a) / 2) ≤ (t₁ - a) / 2 := min_le_right _ _
      dsimp [l]; linarith [ht₁_Ioo.1]
    have hr_gt : t₁ < r := by
      have hmin_pos : 0 < min (δ / 2) ((b - t₁) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₁_Ioo.2))
      dsimp [r]; linarith
    have hr_lt_b : r < b := by
      have hmin_le : min (δ / 2) ((b - t₁) / 2) ≤ (b - t₁) / 2 := min_le_right _ _
      dsimp [r]; linarith [ht₁_Ioo.2]
    have hl_ball : l ∈ Set.Ioo (t₁ - δ) (t₁ + δ) := by
      have hmin_le : min (δ / 2) ((t₁ - a) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [l]; constructor <;> linarith
    have hr_ball : r ∈ Set.Ioo (t₁ - δ) (t₁ + δ) := by
      have hmin_le : min (δ / 2) ((b - t₁) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [r]; constructor <;> linarith
    have hl_sign := hsign l hl_ball hl_lt.ne
    have hr_sign := hsign r hr_ball hr_gt.ne'
    have hno_al : ∀ t ∈ Set.Icc a l, φ t ≠ 0 := by
      intro t ht hzero
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ha hzero
      · exact hno_left t ⟨hgt, ht.2.trans_lt hl_lt⟩ hzero
    have hal_pos : 0 < φ a * φ l :=
      no_zeros_same_sign ha_lt_l.le
        (hcont.mono (Set.Icc_subset_Icc_right (hl_lt.le.trans ht₁_Ioo.2.le))) hno_al
    have hlr_neg : φ l * φ r < 0 := by
      have hmul : (deriv φ t₁ * (l - t₁) * φ l) * (deriv φ t₁ * (r - t₁) * φ r) > 0 :=
        mul_pos hl_sign hr_sign
      have hfac :
          (deriv φ t₁ * (l - t₁) * φ l) * (deriv φ t₁ * (r - t₁) * φ r) =
            (deriv φ t₁ ^ 2 * ((l - t₁) * (r - t₁))) * (φ l * φ r) := by ring
      rw [hfac] at hmul
      have hcoef : deriv φ t₁ ^ 2 * ((l - t₁) * (r - t₁)) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd_ne)
          (mul_neg_of_neg_of_pos (sub_neg.mpr hl_lt) (sub_pos.mpr hr_gt))
      nlinarith
    have har_neg : φ a * φ r < 0 := by
      have hprod : (φ a * φ l) * (φ l * φ r) < 0 := mul_neg_of_pos_of_neg hal_pos hlr_neg
      have hsq : 0 < φ l ^ 2 := sq_pos_of_ne_zero (hno_al l (Set.right_mem_Icc.mpr ha_lt_l.le))
      have hfac : (φ a * φ l) * (φ l * φ r) = φ l ^ 2 * (φ a * φ r) := by ring
      rw [hfac] at hprod
      nlinarith
    have hr_ne : φ r ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hlr_neg; exact lt_irrefl 0 hlr_neg
    have hsub_rb : Set.Icc r b ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc_left (ht₁_Ioo.1.le.trans hr_gt.le)
    have hsub_Ioo : Set.Ioo r b ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Ioo_left (ht₁_Ioo.1.le.trans hr_gt.le)
    have hfin_rb : ({t ∈ Set.Ioo r b | φ t = 0}).Finite :=
      hfin.subset (fun _ ht ↦ ⟨hsub_Ioo ht.1, ht.2⟩)
    have htoFinset_eq : hfin_rb.toFinset = hfin.toFinset.erase t₁ := by
      ext t
      rw [hfin_rb.mem_toFinset, Finset.mem_erase, hfin.mem_toFinset]
      constructor
      · rintro ⟨ht_Ioo, hz⟩
        exact ⟨(hr_gt.trans ht_Ioo.1).ne', hsub_Ioo ht_Ioo, hz⟩
      · rintro ⟨hne_t1, ht_Ioo, hz⟩
        refine ⟨⟨?_, ht_Ioo.2⟩, hz⟩
        by_contra hle
        push Not at hle
        have hmem_t : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨ht_Ioo, hz⟩
        have ht1_le : t₁ ≤ t := Finset.min'_le hfin.toFinset t hmem_t
        have ht1_lt : t₁ < t := lt_of_le_of_ne ht1_le (Ne.symm hne_t1)
        have ht_ball : t ∈ Set.Ioo (t₁ - δ) (t₁ + δ) := by
          have hr_le : r ≤ t₁ + δ / 2 := by
            have hmin_le : min (δ / 2) ((b - t₁) / 2) ≤ δ / 2 := min_le_left _ _
            dsimp [r]; linarith
          constructor <;> linarith
        have hpos := hsign t ht_ball ht1_lt.ne'
        rw [hz, mul_zero] at hpos
        exact lt_irrefl 0 hpos
    have hcard_rb : hfin_rb.toFinset.card = m := by
      rw [htoFinset_eq, Finset.card_erase_of_mem ht₁_mem, hcard, Nat.add_sub_cancel]
    have h_ih := ih hr_lt_b (hcont.mono hsub_rb) (hdiff.mono hsub_Ioo)
      hr_ne hb (fun t ht ↦ htrans t (hsub_Ioo ht)) hfin_rb hcard_rb
    have hflip1 : φ a * φ b < 0 ↔ 0 < φ r * φ b := by
      have hfac : (φ a * φ r) * (φ r * φ b) = φ r ^ 2 * (φ a * φ b) := by ring
      have hr2 : 0 < φ r ^ 2 := sq_pos_of_ne_zero hr_ne
      constructor <;> intro _ <;> nlinarith
    have hflip2 : 0 < φ a * φ b ↔ φ r * φ b < 0 := by
      have hfac : (φ a * φ r) * (φ r * φ b) = φ r ^ 2 * (φ a * φ b) := by ring
      have hr2 : 0 < φ r ^ 2 := sq_pos_of_ne_zero hr_ne
      constructor <;> intro _ <;> nlinarith
    rw [hflip1, hflip2, Nat.odd_add_one, Nat.even_add_one]
    have hne : φ r * φ b ≠ 0 := mul_ne_zero hr_ne hb
    refine ⟨⟨fun h ho ↦ absurd (h_ih.1.mpr ho) h.not_gt,
      fun hno ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ hno (h_ih.1.mp hlt)) hne.symm⟩,
      ⟨fun h he ↦ absurd (h_ih.2.mpr he) h.not_gt,
      fun hne_ev ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦ hne_ev (h_ih.2.mp hgt)) hne⟩⟩

/-- Crossing-number parity law for a `C¹` function `\varphi` on `[a, b]` whose zeros in `(a, b)`
are all transverse (`\varphi(t) = 0 \implies \varphi'(t) \ne 0`): the zero set in `(a, b)` is
finite, its cardinality is odd iff `\varphi(a)\varphi(b) < 0` (endpoints on opposite sides), and
even iff `\varphi(a)\varphi(b) > 0` (endpoints on the same side). -/
theorem transverse_crossing_parity {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hdiff : DifferentiableOn ℝ φ (Set.Ioo a b))
    (ha : φ a ≠ 0) (hb : φ b ≠ 0)
    (htrans : ∀ t ∈ Set.Ioo a b, φ t = 0 → deriv φ t ≠ 0) :
    ({t ∈ Set.Ioo a b | φ t = 0}).Finite ∧
      (φ a * φ b < 0 ↔ Odd ({t ∈ Set.Ioo a b | φ t = 0}).ncard) ∧
      (0 < φ a * φ b ↔ Even ({t ∈ Set.Ioo a b | φ t = 0}).ncard) := by
  have hfin := transverse_zeros_finite hcont hdiff ha hb htrans
  have hncard : ({t ∈ Set.Ioo a b | φ t = 0}).ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have haux := transverse_crossing_parity_aux hfin.toFinset.card hab hcont hdiff ha hb
    htrans hfin rfl
  rw [← hncard] at haux
  exact ⟨hfin, haux⟩

/-- Signed potential-thalweg discrepancy `\rho^2 - (z^2 + \rho^2)^{3/2}`, vanishing along
`V(z, \rho) = 0` (`r = \cos^2 \lambda`), positive on the inner side and negative on the outer
side of the thalweg. -/
noncomputable def thalwegGap (z ρ : ℝ) : ℝ :=
  ρ ^ 2 - (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)

lemma thalwegGap_def (z ρ : ℝ) :
    thalwegGap z ρ = ρ ^ 2 - (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) := by
  unfold thalwegGap; rfl

/-- For `\rho > 0`, `thalwegGap z \rho = 0` iff `(z, \rho)` lies on the potential thalweg
`V(z, \rho) = 0`. -/
theorem thalwegGap_eq_zero_iff {z ρ : ℝ} (hρ : 0 < ρ) :
    thalwegGap z ρ = 0 ↔ stormerPotential z ρ = 0 := by
  rw [thalwegGap_def, sub_eq_zero, stormerPotential_eq_zero_iff hρ]

/-- Equatorial-crossing parity (Subsection IV.B): for an open periodic orbit of period `T` whose
half-period equatorial crossings in `(0, T/2)` are transverse and `z(0) \ne 0`, `z(T/2) \ne 0`,
an odd number of crossings puts `z(0)` and `z(T/2)` on opposite sides of `z = 0`, while an even
number puts both ends on the same side. -/
theorem equatorial_crossing_parity {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsOpenPeriodicOrbit z ρ T) (hz₀ : z 0 ≠ 0) (hz_half : z (T / 2) ≠ 0)
    (htrans : ∀ t ∈ Set.Ioo 0 (T / 2), z t = 0 → deriv z t ≠ 0) :
    ({t ∈ Set.Ioo 0 (T / 2) | z t = 0}).Finite ∧
      (z 0 * z (T / 2) < 0 ↔ Odd ({t ∈ Set.Ioo 0 (T / 2) | z t = 0}).ncard) ∧
      (0 < z 0 * z (T / 2) ↔ Even ({t ∈ Set.Ioo 0 (T / 2) | z t = 0}).ncard) :=
  transverse_crossing_parity (half_pos h.isMinPosPeriod.pos)
    h.isOpenOrbit.isTrajectory.continuous_z.continuousOn
    h.isOpenOrbit.isTrajectory.differentiable_z.differentiableOn
    hz₀ hz_half htrans

/-- Thalweg-crossing parity (Subsection IV.B): along any Størmer periodic orbit whose crossings of
the potential thalweg `V = 0` in `(0, T/2)` are transverse with endpoints off the thalweg, an odd
upper index places the two static ends on opposite sides of the thalweg, while an even upper index
places both static ends on the same side. -/
theorem thalweg_crossing_parity {z ρ : ℝ → ℝ} {T : ℝ}
    (h : stormerSystem.IsOpenPeriodicOrbit z ρ T)
    (hg₀ : thalwegGap (z 0) (ρ 0) ≠ 0) (hg_half : thalwegGap (z (T / 2)) (ρ (T / 2)) ≠ 0)
    (htrans : ∀ t ∈ Set.Ioo 0 (T / 2),
      thalwegGap (z t) (ρ t) = 0 → deriv (fun s ↦ thalwegGap (z s) (ρ s)) t ≠ 0) :
    ({t ∈ Set.Ioo 0 (T / 2) | thalwegGap (z t) (ρ t) = 0}).Finite ∧
      (thalwegGap (z 0) (ρ 0) * thalwegGap (z (T / 2)) (ρ (T / 2)) < 0 ↔
        Odd ({t ∈ Set.Ioo 0 (T / 2) | thalwegGap (z t) (ρ t) = 0}).ncard) ∧
      (0 < thalwegGap (z 0) (ρ 0) * thalwegGap (z (T / 2)) (ρ (T / 2)) ↔
        Even ({t ∈ Set.Ioo 0 (T / 2) | thalwegGap (z t) (ρ t) = 0}).ncard) := by
  have htraj := h.isOpenOrbit.isTrajectory
  have hdiff : Differentiable ℝ (fun s ↦ thalwegGap (z s) (ρ s)) := by
    intro s
    have hmem := htraj.mem_domain s
    rw [stormerSystem_domain, mem_stormerDomain_iff] at hmem
    have hρ_pos : 0 < ρ s := hmem
    have hrsq_ne : z s ^ 2 + ρ s ^ 2 ≠ 0 := by positivity
    have hfun : (fun u ↦ thalwegGap (z u) (ρ u)) =
        fun u ↦ ρ u ^ 2 - (z u ^ 2 + ρ u ^ 2) ^ ((3 : ℝ) / 2) := by
      ext u; rw [thalwegGap_def]
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fun u ↦ ρ u ^ 2) s := (htraj.differentiable_rho s).pow 2
    have hd2 : DifferentiableAt ℝ (fun u ↦ (z u ^ 2 + ρ u ^ 2) ^ ((3 : ℝ) / 2)) s :=
      ((htraj.differentiable_z s).pow 2 |>.add ((htraj.differentiable_rho s).pow 2)).rpow_const
        (Or.inl hrsq_ne)
    exact hd1.sub hd2
  exact transverse_crossing_parity (half_pos h.isMinPosPeriod.pos)
    hdiff.continuous.continuousOn hdiff.differentiableOn hg₀ hg_half htrans

/-! ### Latitude Asymmetry Diagnostic (Subsection IV.D) -/

/-- Magnetic latitude `\lambda = \arcsin(z / \sqrt{z^2 + \rho^2})` relative to the equatorial
plane `z = 0`. -/
noncomputable def dipoleLatitude (z ρ : ℝ) : ℝ :=
  Real.arcsin (z / Real.sqrt (z ^ 2 + ρ ^ 2))

lemma dipoleLatitude_def (z ρ : ℝ) :
    dipoleLatitude z ρ = Real.arcsin (z / Real.sqrt (z ^ 2 + ρ ^ 2)) := by
  unfold dipoleLatitude; rfl

/-- Along a symmetric open periodic orbit of period `T`, the magnetic latitude is antiperiodic
with antiperiod `T / 2`. -/
theorem SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.dipoleLatitude_antiperiodic
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    Function.Antiperiodic (fun t ↦ dipoleLatitude (z t) (ρ t)) (T / 2) := by
  intro t
  have hz : z (t + T / 2) = -z t := h.antiperiodic_z t
  have hρ : ρ (t + T / 2) = ρ t := by
    have hs := h.half_period_symm_rho (t + T / 2)
    have ht : t + T / 2 - T / 2 = t := by ring
    rw [ht] at hs
    exact hs
  dsimp only
  rw [dipoleLatitude_def, dipoleLatitude_def, hz, hρ, neg_sq, neg_div, Real.arcsin_neg]

/-- For any symmetric open periodic orbit of period `T`, the maximum and minimum magnetic
latitudes over a full period `[0, T]` sum to zero: `\lambda_{\max} + \lambda_{\min} = 0`. -/
theorem SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.dipoleLatitude_sSup_add_sInf_eq_zero
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    let S : Set ℝ := (fun t ↦ dipoleLatitude (z t) (ρ t)) '' Set.Icc 0 T
    sSup S + sInf S = 0 := by
  dsimp only
  set lam : ℝ → ℝ := fun t ↦ dipoleLatitude (z t) (ρ t)
  set S : Set ℝ := lam '' Set.Icc 0 T
  have hanti : ∀ t : ℝ, lam (t + T / 2) = -lam t := h.dipoleLatitude_antiperiodic
  have hT_pos : 0 < T := h.isOpenPeriodicOrbit.isMinPosPeriod.pos
  have hsymm : -S = S := by
    ext y
    constructor
    · rintro ⟨t, ht, hyt⟩
      have hy : y = -lam t := by linarith
      rcases le_or_gt t (T / 2) with hle | hgt
      · refine ⟨t + T / 2, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        rw [hanti t, ← hy]
      · refine ⟨t - T / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        have h1 := hanti (t - T / 2)
        have hadd : t - T / 2 + T / 2 = t := by ring
        rw [hadd] at h1
        linarith
    · rintro ⟨t, ht, rfl⟩
      rw [Set.mem_neg]
      rcases le_or_gt t (T / 2) with hle | hgt
      · refine ⟨t + T / 2, ⟨by linarith [ht.1], by linarith⟩, hanti t⟩
      · refine ⟨t - T / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        have h1 := hanti (t - T / 2)
        have hadd : t - T / 2 + T / 2 = t := by ring
        rw [hadd] at h1
        linarith
  have hsInf_eq : sInf S = -sSup S := by
    calc sInf S = sInf (-S) := by rw [hsymm]
      _ = -sSup S := Real.sInf_neg S
  linarith

end Papers.arxiv_2302_07075
