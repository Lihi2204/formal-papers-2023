module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v1), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03003.BoseThermo

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3 (Thermodynamics): Low-Temperature Bose Regime, Residual Entropy, and Onset `T₁`

Formalizes the fixed-particle-number low-temperature Bose chemical potential `μ(T)`, ground-level
occupancy, positive residual entropy (`T → 0⁺`, Nernst holds while Planck fails for `z₀ > 1`),
and the excited-state activation onset temperature `T₁` of `arXiv:2311.03003v1`
under standard Lean axioms.

## Main declarations

* `boseFixedChemPot`, `boseEqParticles_monotoneOn`, `boseEqParticles_strictMono_of_pos`,
  `existsUnique_boseEqParticles_eq`, `boseFixedChemPot_spec`, `boseFixedChemPot_unique`:
  existence and uniqueness of the fixed-`N` chemical potential `μ(T)`.
* `boseFixedChemPot_eq_linear_of_low_T`, `tendsto_boseFixedChemPot_nhdsWithin_zero`,
  `tendsto_boseEqEntropy_fixedChemPot_nhdsWithin_zero`: linear low-temperature chemical potential
  `μ(T) = ε₀ - T θ₀(N / z₀)` and `T → 0⁺` limits of `μ(T)` and `S(T)`.
* `boseResidualEntropy_eq`, `boseResidualEntropy_pos`, `boseTotalEntropy_groundOnly_eq_zero_iff`:
  nonzero residual entropy for `z₀ > 1` and Nernst vs. Planck Third Law behavior.
* `boseOnsetTemp`, `boseOnsetTemp_pos`, `boseOnsetTemp_below`, `boseOnsetTemp_above`,
  `boseOnsetTemp_ground_strictAnti`, `boseOnsetTemp_firstExcited_pos`: excited-state activation
  onset temperature `T₁`, ground-state depletion above `T₁`, and first-excited
  filling on `(T₁, T₂]`.

## Source correspondence

* Fixed-`N` chemical potential and low-`T` ground occupancy
  (`Q-distribution-functions_2.tex:510-518`):
  `boseFixedChemPot`, `existsUnique_boseEqParticles_eq`, `boseFixedChemPot_spec`,
  `boseFixedChemPot_unique`, `boseFixedChemPot_eq_linear_of_low_T`,
  `tendsto_boseFixedChemPot_nhdsWithin_zero`,
  `tendsto_boseEqEntropy_fixedChemPot_nhdsWithin_zero`.
* Residual entropy and Nernst vs. Planck Third Law (`Q-distribution-functions_2.tex:512-514`):
  `boseResidualEntropy_eq`, `boseResidualEntropy_pos`,
  `boseTotalEntropy_groundOnly_eq_zero_iff`.
* Onset temperature `T₁` (`\label{32}`, `Q-distribution-functions_2.tex:519-529`):
  `boseOnsetTemp`, `boseOnsetTemp_pos`, `boseOnsetTemp_below`, `boseOnsetTemp_above`,
  `boseOnsetTemp_ground_strictAnti`, `boseOnsetTemp_firstExcited_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology

/-! ### Fixed-`N` chemical potential and low-`T` ground occupancy -/

/-- Fixed-particle-number equilibrium chemical potential `μ(T)` solving
`boseEqParticles s ε z T μ = N` below the energy spectrum. -/
noncomputable def boseFixedChemPot {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (N T : ℝ) : ℝ :=
  sSup {μ : ℝ | (∀ j ∈ s, μ < ε j) ∧ boseEqParticles s ε z T μ = N}

/-- Definitional equality for `boseFixedChemPot`. -/
theorem boseFixedChemPot_def {ι : Type*} :
    @boseFixedChemPot ι =
      fun s ε z N T ↦ sSup {μ : ℝ | (∀ j ∈ s, μ < ε j) ∧ boseEqParticles s ε z T μ = N} := by
  rfl

/-- Applied formula for `boseFixedChemPot`. -/
theorem boseFixedChemPot_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (N T : ℝ) :
    boseFixedChemPot s ε z N T =
      sSup {μ : ℝ | (∀ j ∈ s, μ < ε j) ∧ boseEqParticles s ε z T μ = N} := by rfl

/-- Monotonicity of `μ ↦ boseEqParticles s ε z T μ` on `(-∞, ε j₀)` for `T > 0`. -/
theorem boseEqParticles_monotoneOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    {j₀ : ι} (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) :
    MonotoneOn (boseEqParticles s ε z T) (Iio (ε j₀)) := by
  intro μ₁ _hμ₁ μ₂ hμ₂ hle
  simp only [boseEqParticles_apply]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hz j hj).le
  have hθ₂ : 0 < (ε j - μ₂) / T := div_pos (sub_pos.mpr (lt_of_lt_of_le hμ₂ (hmin j hj))) hT
  have hθ_le : (ε j - μ₂) / T ≤ (ε j - μ₁) / T := div_le_div_of_nonneg_right (by linarith) hT.le
  by_cases hz1 : 1 < z j
  · exact antitoneOn_boseExactDist hz1 hθ₂ (hθ₂.trans_le hθ_le) hθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hz1)]

/-- Strict monotonicity of `μ ↦ boseEqParticles s ε z T μ` below `ε j₀` whenever
`0 < boseEqParticles s ε z T μ₁`. -/
theorem boseEqParticles_strictMono_of_pos {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    {j₀ : ι} (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz : ∀ j ∈ s, 0 < z j) {T μ₁ μ₂ : ℝ}
    (hT : 0 < T) (hμ₂ : μ₂ < ε j₀) (hlt : μ₁ < μ₂)
    (hpos : 0 < boseEqParticles s ε z T μ₁) :
    boseEqParticles s ε z T μ₁ < boseEqParticles s ε z T μ₂ := by
  rw [boseEqParticles_apply] at hpos
  obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff_of_nonneg
    (fun k hk ↦ mul_nonneg (hz k hk).le (boseExactDist_nonneg _ _)) |>.mp hpos
  have hdist_pos : 0 < boseExactDist (z j) ((ε j - μ₁) / T) :=
    pos_of_mul_pos_right hjp (hz j hj).le
  have hz1 : 1 < z j := by
    by_contra hle
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle)] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hθ₁ : 0 < (ε j - μ₁) / T ∧ (ε j - μ₁) / T < boseThetaMax (z j) :=
    (boseExactDist_pos_iff hz1).mp hdist_pos
  have hθ₂ : 0 < (ε j - μ₂) / T := div_pos (sub_pos.mpr (lt_of_lt_of_le hμ₂ (hmin j hj))) hT
  have hθ_lt : (ε j - μ₂) / T < (ε j - μ₁) / T := div_lt_div_of_pos_right (by linarith) hT
  have hstrict : boseExactDist (z j) ((ε j - μ₁) / T) <
      boseExactDist (z j) ((ε j - μ₂) / T) :=
    strictAntiOn_boseExactDist hz1 ⟨hθ₂, (hθ_lt.trans hθ₁.2).le⟩ ⟨hθ₁.1, hθ₁.2.le⟩ hθ_lt
  simp only [boseEqParticles_apply]
  refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hz k hk).le)
    ⟨j, hj, mul_lt_mul_of_pos_left hstrict (hz j hj)⟩
  have hkθ₂ : 0 < (ε k - μ₂) / T := div_pos (sub_pos.mpr (lt_of_lt_of_le hμ₂ (hmin k hk))) hT
  have hkθ_le : (ε k - μ₂) / T ≤ (ε k - μ₁) / T :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  by_cases hzk : 1 < z k
  · exact antitoneOn_boseExactDist hzk hkθ₂ (hkθ₂.trans_le hkθ_le) hkθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]

private theorem continuousOn_boseEqParticles {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    {j₀ : ι} (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (boseEqParticles s ε z T) (Iio (ε j₀)) := by
  classical
  simp only [boseEqParticles_def, boseTotalParticles_def, boseEqDist_def]
  revert hmin
  induction s using Finset.induction_on with
  | empty => intro _; simp [continuousOn_const]
  | @insert a s ha ih =>
    intro hmin
    simp only [Finset.sum_insert ha]
    refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_)
      (ih fun j hj ↦ hmin j (Finset.mem_insert_of_mem hj))
    refine (continuousOn_boseExactDist (z a)).comp
      ((continuousOn_const.sub continuousOn_id).div_const T) fun μ (hμ : μ < ε j₀) ↦ ?_
    exact div_pos (sub_pos.mpr (lt_of_lt_of_le hμ (hmin a (Finset.mem_insert_self a s)))) hT

/-- Existence and uniqueness of the fixed-`N` equilibrium chemical potential `μ < ε j₀` at any
temperature `T > 0`. -/
theorem existsUnique_boseEqParticles_eq {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {j₀ : ι}
    (hj₀ : j₀ ∈ s) (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j)
    {N T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    ∃! μ : ℝ, μ < ε j₀ ∧ boseEqParticles s ε z T μ = N := by
  classical
  let B : ℝ := max 1 (∑ j ∈ s, |boseThetaMax (z j)|)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℝ := ε j₀ - T * B
  have ha : a < ε j₀ := by nlinarith
  have hfa : boseEqParticles s ε z T a = 0 := by
    rw [boseEqParticles_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hθ : boseThetaMax (z j) ≤ (ε j - a) / T := by
      have h1 : |boseThetaMax (z j)| ≤ ∑ k ∈ s, |boseThetaMax (z k)| :=
        Finset.single_le_sum (f := fun k ↦ |boseThetaMax (z k)|) (fun k _ ↦ abs_nonneg _) hj
      have h2 : boseThetaMax (z j) ≤ B := (le_abs_self _).trans (h1.trans (le_max_right _ _))
      have h3 : B = (ε j₀ - a) / T := by dsimp [a]; field_simp [hT.ne']; ring
      exact h2.trans (h3 ▸ div_le_div_of_nonneg_right (by linarith [hmin j hj]) hT.le)
    rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j) hθ, mul_zero]
  obtain ⟨θb, hθb_gt, hθb_pos⟩ :=
    (((tendsto_boseExactDist_nhdsWithin_zero hz₀).eventually_gt_atTop (N / z j₀)).and
      self_mem_nhdsWithin).exists
  have hθb0 : 0 < θb := hθb_pos
  let b : ℝ := ε j₀ - T * θb
  have hb : b < ε j₀ := by nlinarith
  have hfb : N < boseEqParticles s ε z T b := by
    rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀]
    have hterm : N < z j₀ * boseExactDist (z j₀) ((ε j₀ - b) / T) := by
      have heq : (ε j₀ - b) / T = θb := by dsimp [b]; field_simp [hT.ne']; ring
      rw [heq, ← div_lt_iff₀' (hz j₀ hj₀)]
      exact hθb_gt
    have hrest : 0 ≤ ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) ((ε j - b) / T) :=
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hz j (Finset.mem_of_mem_erase hj)).le (boseExactDist_nonneg _ _)
    linarith
  have hab : a ≤ b := by
    by_contra hba
    have hlt := not_le.mp hba
    have hmono := boseEqParticles_monotoneOn s ε z hmin hz hT hb ha hlt.le
    linarith
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hab
    ((continuousOn_boseEqParticles s ε z hmin hT).mono fun _ hx ↦ hx.2.trans_lt hb)
    ⟨hfa.le.trans hN.le, hfb.le⟩
  refine ⟨μ, ⟨hμ_mem.2.trans_lt hb, hμ_eq⟩, fun μ' ⟨hμ', heq'⟩ ↦ ?_⟩
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · have hlt_f := boseEqParticles_strictMono_of_pos s ε z hmin hz hT (hμ_mem.2.trans_lt hb)
      hlt (heq'.symm ▸ hN)
    linarith
  · rfl
  · have hlt_f := boseEqParticles_strictMono_of_pos s ε z hmin hz hT hμ'
      hgt (hμ_eq.symm ▸ hN)
    linarith

/-- Specification of `boseFixedChemPot`: it lies strictly below the ground energy `ε j₀` and
achieves `boseEqParticles s ε z T (boseFixedChemPot s ε z N T) = N`. -/
theorem boseFixedChemPot_spec {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s)
    (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) :
    boseFixedChemPot s ε z N T < ε j₀ ∧
      boseEqParticles s ε z T (boseFixedChemPot s ε z N T) = N := by
  obtain ⟨μ, ⟨hμ, hμ_eq⟩, huniq⟩ :=
    existsUnique_boseEqParticles_eq s ε z hj₀ hmin hz₀ hz hN hT
  have hset : {μ' : ℝ | (∀ j ∈ s, μ' < ε j) ∧ boseEqParticles s ε z T μ' = N} = {μ} := by
    ext μ'
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ huniq μ' ⟨h1 j₀ hj₀, h2⟩, fun h ↦ ?_⟩
    subst h
    exact ⟨fun j hj ↦ hμ.trans_le (hmin j hj), hμ_eq⟩
  rw [boseFixedChemPot_apply, hset, csSup_singleton]
  exact ⟨hμ, hμ_eq⟩

/-- Uniqueness characterization of `boseFixedChemPot`: any `μ < ε j₀` solving
`boseEqParticles s ε z T μ = N` equals `boseFixedChemPot s ε z N T`. -/
theorem boseFixedChemPot_unique {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s)
    (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz : ∀ j ∈ s, 0 < z j) {N T μ : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hμ : μ < ε j₀) (heq : boseEqParticles s ε z T μ = N) :
    μ = boseFixedChemPot s ε z N T := by
  have hset : {μ' : ℝ | (∀ j ∈ s, μ' < ε j) ∧ boseEqParticles s ε z T μ' = N} = {μ} := by
    ext μ'
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hμ' := h1 j₀ hj₀
      rcases lt_trichotomy μ' μ with hlt | rfl | hgt
      · exfalso
        have hf := boseEqParticles_strictMono_of_pos s ε z hmin hz hT hμ hlt (h2.symm ▸ hN)
        linarith
      · rfl
      · exfalso
        have hf := boseEqParticles_strictMono_of_pos s ε z hmin hz hT hμ' hgt (heq.symm ▸ hN)
        linarith
    · intro h
      subst h
      exact ⟨fun j hj ↦ hμ.trans_le (hmin j hj), heq⟩
  rw [boseFixedChemPot_apply, hset, csSup_singleton]

/-- Below the excited-level activation thresholds, only the ground level `j₀` is occupied and
`μ(T) = ε j₀ - T * boseGammaTheta (z j₀) (N / z j₀)`. -/
theorem boseFixedChemPot_eq_linear_of_low_T {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s) (hmin : ∀ j ∈ s, ε j₀ ≤ ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hthresh : ∀ j ∈ s.erase j₀,
      T * (boseThetaMax (z j) - boseGammaTheta (z j₀) (N / z j₀)) ≤ ε j - ε j₀) :
    boseFixedChemPot s ε z N T = ε j₀ - T * boseGammaTheta (z j₀) (N / z j₀) ∧
      boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ = N / z j₀ ∧
      (∀ j ∈ s.erase j₀, boseEqDist z ε T (boseFixedChemPot s ε z N T) j = 0) ∧
      boseEqEntropy s ε z T (boseFixedChemPot s ε z N T) =
        boseGammaEntropy (z j₀) (N / z j₀) := by
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  have hz0 : 0 < z j₀ := by linarith
  have hθ₀_pos : 0 < θ₀ := boseGammaTheta_pos hz₀ (div_nonneg hN.le hz0.le)
  let μstar : ℝ := ε j₀ - T * θ₀
  have hμstar : μstar < ε j₀ := by nlinarith
  have hground_occ : boseEqDist z ε T μstar j₀ = N / z j₀ := by
    rw [boseEqDist_apply,
      show (ε j₀ - μstar) / T = θ₀ by dsimp [μstar]; field_simp [hT.ne']; ring]
    exact boseExactDist_boseGammaTheta hz₀ (div_nonneg hN.le hz0.le)
  have hexc_zero : ∀ j ∈ s.erase j₀, boseEqDist z ε T μstar j = 0 := fun j hj ↦ by
    rw [boseEqDist_apply]
    refine boseExactDist_eq_zero_of_boseThetaMax_le (z j) ?_
    have h1 := hthresh j hj
    have h2 : boseThetaMax (z j) - θ₀ ≤ (ε j - ε j₀) / T :=
      (le_div_iff₀' hT).mpr h1
    rw [show (ε j - μstar) / T = (ε j - ε j₀) / T + θ₀ by
      dsimp [μstar]; field_simp [hT.ne']; ring]
    linarith
  have htot : boseEqParticles s ε z T μstar = N := by
    rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀]
    have h0 : ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) ((ε j - μstar) / T) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := hexc_zero j hj; rw [boseEqDist_apply] at this; rw [this, mul_zero]
    rw [← boseEqDist_apply, hground_occ, h0, add_zero, mul_div_cancel₀ _ hz0.ne']
  have hμ_eq : boseFixedChemPot s ε z N T = μstar :=
    (boseFixedChemPot_unique s ε z hj₀ hmin hz hN hT hμstar htot).symm
  refine ⟨hμ_eq, hμ_eq ▸ hground_occ, fun j hj ↦ hμ_eq ▸ hexc_zero j hj, ?_⟩
  rw [hμ_eq, boseEqEntropy_apply, ← Finset.add_sum_erase s _ hj₀]
  have h0 : ∑ j ∈ s.erase j₀,
      boseGammaEntropy (z j) (boseExactDist (z j) ((ε j - μstar) / T)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := hexc_zero j hj; rw [boseEqDist_apply] at this; rw [this, boseGammaEntropy_zero]
  rw [← boseEqDist_apply, hground_occ, h0, add_zero]

/-- Zero-temperature limit of the fixed-`N` chemical potential: `μ(T) → ε j₀` as `T → 0⁺`. -/
theorem tendsto_boseFixedChemPot_nhdsWithin_zero {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {j₀ : ι}
    (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) :
    Tendsto (boseFixedChemPot s ε z N) (𝓝[>] 0) (𝓝 (ε j₀)) := by
  classical
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  let δ : ℝ := if h : (s.erase j₀).Nonempty then
    (s.erase j₀).inf' h fun j ↦ (ε j - ε j₀) / max 1 (boseThetaMax (z j) - θ₀) else 1
  have hδ : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun j hj ↦ div_pos ?_ ?_
      · exact sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
      · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · exact zero_lt_one
  have hev : boseFixedChemPot s ε z N =ᶠ[𝓝[>] 0] fun T ↦ ε j₀ - T * θ₀ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with T ⟨hT0, hTδ⟩
    refine (boseFixedChemPot_eq_linear_of_low_T s ε z hj₀ hmin hz₀ hz hN hT0 fun j hj ↦ ?_).1
    have hnon : (s.erase j₀).Nonempty := ⟨j, hj⟩
    have hle : δ ≤ (ε j - ε j₀) / max 1 (boseThetaMax (z j) - θ₀) := by
      dsimp [δ]; rw [dite_eq_left hnon]; exact Finset.inf'_le _ hj
    have hm_pos : 0 < max 1 (boseThetaMax (z j) - θ₀) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hT_le : T ≤ (ε j - ε j₀) / max 1 (boseThetaMax (z j) - θ₀) := hTδ.le.trans hle
    have hmul : T * max 1 (boseThetaMax (z j) - θ₀) ≤ ε j - ε j₀ :=
      (le_div_iff₀ hm_pos).mp hT_le
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) hT0.le).trans hmul
  have hlim : Tendsto (fun T : ℝ ↦ ε j₀ - T * θ₀) (𝓝[>] 0) (𝓝 (ε j₀)) := by
    have h0 : Tendsto (fun T : ℝ ↦ ε j₀ - T * θ₀) (𝓝 0) (𝓝 (ε j₀ - 0 * θ₀)) :=
      tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)
    rw [zero_mul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

/-- Zero-temperature limit of the equilibrium entropy at fixed `N`: `S(T) → S₀(N)` as
`T → 0⁺`. -/
theorem tendsto_boseEqEntropy_fixedChemPot_nhdsWithin_zero {ι : Type*} (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j)
    (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) :
    Tendsto (fun T ↦ boseEqEntropy s ε z T (boseFixedChemPot s ε z N T)) (𝓝[>] 0)
      (𝓝 (boseGammaEntropy (z j₀) (N / z j₀))) := by
  classical
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  let δ : ℝ := if h : (s.erase j₀).Nonempty then
    (s.erase j₀).inf' h fun j ↦ (ε j - ε j₀) / max 1 (boseThetaMax (z j) - θ₀) else 1
  have hδ : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun j hj ↦ div_pos ?_ ?_
      · exact sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
      · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · exact zero_lt_one
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with T ⟨hT0, hTδ⟩
  refine ((boseFixedChemPot_eq_linear_of_low_T s ε z hj₀ hmin hz₀ hz hN hT0 fun j hj ↦
    ?_).2.2.2).symm
  have hnon : (s.erase j₀).Nonempty := ⟨j, hj⟩
  have hle : δ ≤ (ε j - ε j₀) / max 1 (boseThetaMax (z j) - θ₀) := by
    dsimp [δ]; rw [dite_eq_left hnon]; exact Finset.inf'_le _ hj
  have hm_pos : 0 < max 1 (boseThetaMax (z j) - θ₀) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmul : T * max 1 (boseThetaMax (z j) - θ₀) ≤ ε j - ε j₀ :=
    (le_div_iff₀ hm_pos).mp (hTδ.le.trans hle)
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) hT0.le).trans hmul

/-! ### Residual entropy and Third Law (Nernst vs. Planck) -/

/-- Residual ground-level entropy formula `S₀(N) = ln Γ(N + z₀) - ln Γ(N + 1) - ln Γ(z₀)`. -/
theorem boseResidualEntropy_eq {z₀ N : ℝ} (hz₀ : 0 < z₀) :
    boseGammaEntropy z₀ (N / z₀) =
      log (Gamma (N + z₀)) - log (Gamma (N + 1)) - log (Gamma z₀) := by
  rw [boseGammaEntropy_apply, mul_div_cancel₀ _ hz₀.ne']

/-- Strictly positive residual entropy at `T = 0` when `1 < z₀` and `0 < N` (Nernst holds,
Planck fails). -/
theorem boseResidualEntropy_pos {z₀ N : ℝ} (hz₀ : 1 < z₀) (hN : 0 < N) :
    0 < boseGammaEntropy z₀ (N / z₀) :=
  boseGammaEntropy_pos hz₀ (div_pos hN (by linarith))

/-- When only the ground level `j₀` is occupied, `boseTotalEntropy s z n` vanishes iff `z j₀ = 1`
or `N = 0`. -/
theorem boseTotalEntropy_groundOnly_eq_zero_iff {ι : Type*} (s : Finset ι) (z n : ι → ℝ)
    {j₀ : ι} (hj₀ : j₀ ∈ s) (hz₀ : 1 ≤ z j₀) {N : ℝ} (hN : 0 ≤ N) (hn₀ : n j₀ = N / z j₀)
    (hn : ∀ j ∈ s, j ≠ j₀ → n j = 0) :
    boseTotalEntropy s z n = 0 ↔ z j₀ = 1 ∨ N = 0 := by
  classical
  have hsum : boseTotalEntropy s z n = boseGammaEntropy (z j₀) (N / z j₀) := by
    rw [boseTotalEntropy_apply, ← Finset.add_sum_erase s _ hj₀]
    have h0 : ∑ j ∈ s.erase j₀, boseGammaEntropy (z j) (n j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hn j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), boseGammaEntropy_zero]
    rw [h0, add_zero, hn₀]
  rw [hsum]
  constructor
  · intro heq
    by_contra hnot
    rw [not_or] at hnot
    have hz1 : 1 < z j₀ := lt_of_le_of_ne hz₀ (Ne.symm hnot.1)
    have hN0 : 0 < N := lt_of_le_of_ne hN (Ne.symm hnot.2)
    exact (boseResidualEntropy_pos hz1 hN0).ne' heq
  · rintro (h | rfl)
    · rw [h, boseGammaEntropy_one_left]
    · rw [zero_div, boseGammaEntropy_zero]

/-! ### Excited-state activation onset temperature `T₁` -/

/-- Onset temperature `T₁` at which excited level `j₁` begins filling from the ground-only
regime. -/
noncomputable def boseOnsetTemp {ι : Type*} (ε z : ι → ℝ) (j₀ j₁ : ι) (N : ℝ) : ℝ :=
  (ε j₁ - ε j₀) / (boseThetaMax (z j₁) - boseGammaTheta (z j₀) (N / z j₀))

/-- Definitional equality for `boseOnsetTemp`. -/
theorem boseOnsetTemp_def {ι : Type*} :
    @boseOnsetTemp ι = fun ε z j₀ j₁ N ↦
      (ε j₁ - ε j₀) / (boseThetaMax (z j₁) - boseGammaTheta (z j₀) (N / z j₀)) := by rfl

/-- Applied formula for `boseOnsetTemp`. -/
@[simp] theorem boseOnsetTemp_apply {ι : Type*} (ε z : ι → ℝ) (j₀ j₁ : ι) (N : ℝ) :
    boseOnsetTemp ε z j₀ j₁ N =
      (ε j₁ - ε j₀) / (boseThetaMax (z j₁) - boseGammaTheta (z j₀) (N / z j₀)) := by rfl

/-- Positivity of `boseOnsetTemp` when `ε j₀ < ε j₁` and `θ₀ < boseThetaMax (z j₁)`. -/
theorem boseOnsetTemp_pos {ι : Type*} (ε z : ι → ℝ) {j₀ j₁ : ι} {N : ℝ} (hε : ε j₀ < ε j₁)
    (hθ : boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j₁)) :
    0 < boseOnsetTemp ε z j₀ j₁ N :=
  div_pos (sub_pos.mpr hε) (sub_pos.mpr hθ)

/-- Below and at onset temperature `T₁`, `μ(T)` varies linearly with `T`, ground occupancy is
`N / z j₀`, and all excited states are empty. -/
theorem boseOnsetTemp_below {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε z : ι → ℝ)
    {j₀ j₁ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) (hj₁ : j₁ ∈ s.erase j₀)
    (hθ₁ : boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j₁))
    (hmin₁ : ∀ j ∈ s.erase j₀, boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j) →
      boseOnsetTemp ε z j₀ j₁ N ≤
        (ε j - ε j₀) / (boseThetaMax (z j) - boseGammaTheta (z j₀) (N / z j₀))) :
    (ε j₁ - ε j₀) / boseOnsetTemp ε z j₀ j₁ N =
        boseThetaMax (z j₁) - boseGammaTheta (z j₀) (N / z j₀) ∧
      ∀ T ∈ Ioc (0 : ℝ) (boseOnsetTemp ε z j₀ j₁ N),
        boseFixedChemPot s ε z N T = ε j₀ - T * boseGammaTheta (z j₀) (N / z j₀) ∧
          boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ = N / z j₀ ∧
          ∀ j ∈ s.erase j₀, boseEqDist z ε T (boseFixedChemPot s ε z N T) j = 0 := by
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  have hε₁ : ε j₀ < ε j₁ :=
    hground j₁ (Finset.mem_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₁)
  have hT₁_pos : 0 < boseOnsetTemp ε z j₀ j₁ N := boseOnsetTemp_pos ε z hε₁ hθ₁
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  refine ⟨?_, fun T ⟨hT0, hTT₁⟩ ↦ ?_⟩
  · rw [boseOnsetTemp_apply, div_div_cancel₀ (sub_pos.mpr hε₁).ne']
  · have hlin := boseFixedChemPot_eq_linear_of_low_T s ε z hj₀ hmin hz₀ hz hN hT0 fun j hj ↦ ?_
    · exact ⟨hlin.1, hlin.2.1, hlin.2.2.1⟩
    · by_cases hjθ : θ₀ < boseThetaMax (z j)
      · have hle : T ≤ (ε j - ε j₀) / (boseThetaMax (z j) - θ₀) :=
          hTT₁.trans (hmin₁ j hj hjθ)
        exact (le_div_iff₀ (sub_pos.mpr hjθ)).mp hle
      · have hnonpos : boseThetaMax (z j) - θ₀ ≤ 0 := sub_nonpos.mpr (not_lt.mp hjθ)
        have hεj : 0 < ε j - ε j₀ :=
          sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
        exact (mul_nonpos_of_nonneg_of_nonpos hT0.le hnonpos).trans hεj.le

/-- Above onset temperature `T₁`, `μ(T)` drops below `ε j₀ - T * θ₀`, ground particle number
drops strictly below `N`, and excited states hold strictly positive population. -/
theorem boseOnsetTemp_above {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε z : ι → ℝ)
    {j₀ j₁ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) (hj₁ : j₁ ∈ s.erase j₀)
    (hθ₁ : boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j₁)) {T : ℝ}
    (hT : boseOnsetTemp ε z j₀ j₁ N < T) :
    boseFixedChemPot s ε z N T < ε j₀ - T * boseGammaTheta (z j₀) (N / z j₀) ∧
      z j₀ * boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ < N ∧
      0 < ∑ j ∈ s.erase j₀, z j * boseEqDist z ε T (boseFixedChemPot s ε z N T) j := by
  have hε₁ : ε j₀ < ε j₁ :=
    hground j₁ (Finset.mem_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₁)
  have hT₁_pos : 0 < boseOnsetTemp ε z j₀ j₁ N := boseOnsetTemp_pos ε z hε₁ hθ₁
  have hT0 : 0 < T := hT₁_pos.trans hT
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  have hz0 : 0 < z j₀ := by linarith
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  have hθ₀_pos : 0 < θ₀ := boseGammaTheta_pos hz₀ (div_nonneg hN.le hz0.le)
  have hθ₀_lt : θ₀ < boseThetaMax (z j₀) := by
    rw [← boseGammaTheta_zero (z j₀)]
    exact strictAntiOn_boseGammaTheta hz₀ (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (div_pos hN hz0).le) (div_pos hN hz0)
  let μstar : ℝ := ε j₀ - T * θ₀
  have hμstar : μstar < ε j₀ := by nlinarith
  have hj₁_pos : 0 < z j₁ := hz j₁ (Finset.mem_of_mem_erase hj₁)
  have hj₁_gt1 : 1 < z j₁ := by
    by_contra hle
    have hdig : boseThetaMax (z j₁) ≤ 0 := by
      rw [boseThetaMax_apply]
      exact sub_nonpos.mpr (strictMonoOn_digamma.monotoneOn hj₁_pos zero_lt_one (not_lt.mp hle))
    linarith [hθ₀_pos, hθ₁]
  have hj₁_occ : 0 < boseExactDist (z j₁) ((ε j₁ - μstar) / T) := by
    refine (boseExactDist_pos_iff hj₁_gt1).mpr ⟨div_pos (sub_pos.mpr (by linarith)) hT0, ?_⟩
    rw [show (ε j₁ - μstar) / T = (ε j₁ - ε j₀) / T + θ₀ by
      dsimp [μstar]; field_simp [hT0.ne']; ring]
    have hlt_T : (ε j₁ - ε j₀) / T < (ε j₁ - ε j₀) / boseOnsetTemp ε z j₀ j₁ N :=
      div_lt_div_of_pos_left (sub_pos.mpr hε₁) hT₁_pos hT
    rw [boseOnsetTemp_apply, div_div_cancel₀ (sub_pos.mpr hε₁).ne'] at hlt_T
    linarith
  have hf_gt : N < boseEqParticles s ε z T μstar := by
    rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀]
    have h0 : (ε j₀ - μstar) / T = θ₀ := by dsimp [μstar]; field_simp [hT0.ne']; ring
    have hground_eq : z j₀ * boseExactDist (z j₀) ((ε j₀ - μstar) / T) = N := by
      rw [h0, boseExactDist_boseGammaTheta hz₀ (div_pos hN hz0).le, mul_div_cancel₀ _ hz0.ne']
    have hexc_pos : 0 < ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) ((ε j - μstar) / T) :=
      lt_of_lt_of_le (mul_pos hj₁_pos hj₁_occ)
        (Finset.single_le_sum (f := fun j ↦ z j * boseExactDist (z j) ((ε j - μstar) / T))
          (fun j hj ↦ mul_nonneg (hz j (Finset.mem_of_mem_erase hj)).le
            (boseExactDist_nonneg _ _)) hj₁)
    linarith
  obtain ⟨hμ_lt, hμ_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT0
  have hμ_lt_star : boseFixedChemPot s ε z N T < μstar := by
    by_contra hle
    have hmono := boseEqParticles_monotoneOn s ε z hmin hz hT0 hμstar hμ_lt (not_lt.mp hle)
    linarith
  have hθ_gt : θ₀ < (ε j₀ - boseFixedChemPot s ε z N T) / T := by
    have h1 : T * θ₀ < ε j₀ - boseFixedChemPot s ε z N T := by
      dsimp [μstar] at hμ_lt_star; linarith
    exact (lt_div_iff₀' hT0).mpr h1
  have hground_lt : boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ < N / z j₀ := by
    rw [boseEqDist_apply, ← boseExactDist_boseGammaTheta hz₀ (div_pos hN hz0).le]
    by_cases htop : (ε j₀ - boseFixedChemPot s ε z N T) / T < boseThetaMax (z j₀)
    · exact strictAntiOn_boseExactDist hz₀ ⟨hθ₀_pos, hθ₀_lt.le⟩ ⟨hθ₀_pos.trans hθ_gt, htop.le⟩
        hθ_gt
    · rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j₀) (not_lt.mp htop)]
      exact (boseExactDist_pos_iff hz₀).mpr ⟨hθ₀_pos, hθ₀_lt⟩
  have hN_lt : z j₀ * boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ < N := by
    simpa [mul_div_cancel₀ _ hz0.ne'] using mul_lt_mul_of_pos_left hground_lt hz0
  have hexc_sum : 0 < ∑ j ∈ s.erase j₀,
      z j * boseEqDist z ε T (boseFixedChemPot s ε z N T) j := by
    rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀] at hμ_eq
    simp only [boseEqDist_apply] at hN_lt ⊢
    linarith
  exact ⟨hμ_lt_star, hN_lt, hexc_sum⟩

private theorem monotoneOn_theta0_fixedChemPot {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    {j₀ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) :
    MonotoneOn (fun T : ℝ ↦ (ε j₀ - boseFixedChemPot s ε z N T) / T) (Ioi 0) := by
  classical
  intro T₁ (hT₁ : 0 < T₁) T₂ (hT₂ : 0 < T₂) hle
  rcases eq_or_lt_of_le hle with rfl | hT_lt; · exact le_rfl
  by_contra hlt_opp
  have hθ_lt : (ε j₀ - boseFixedChemPot s ε z N T₂) / T₂ <
      (ε j₀ - boseFixedChemPot s ε z N T₁) / T₁ := not_le.mp hlt_opp
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  obtain ⟨hμ₁_lt, hμ₁_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT₁
  obtain ⟨hμ₂_lt, hμ₂_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT₂
  have hθj_lt : ∀ j ∈ s, (ε j - boseFixedChemPot s ε z N T₂) / T₂ <
      (ε j - boseFixedChemPot s ε z N T₁) / T₁ := fun j hj ↦ by
    have hsplit (T μ : ℝ) (hT : T ≠ 0) :
        (ε j - μ) / T = (ε j - ε j₀) / T + (ε j₀ - μ) / T := by
      field_simp [hT]; ring
    rw [hsplit T₂ _ hT₂.ne', hsplit T₁ _ hT₁.ne']
    rcases eq_or_ne j j₀ with rfl | hne
    · simp [hθ_lt]
    · have hgap : 0 < ε j - ε j₀ := sub_pos.mpr (hground j hj hne)
      have hdiv_lt : (ε j - ε j₀) / T₂ < (ε j - ε j₀) / T₁ :=
        div_lt_div_of_pos_left hgap hT₁ hT_lt
      linarith
  have hN2 : 0 < boseEqParticles s ε z T₂ (boseFixedChemPot s ε z N T₂) := hμ₂_eq.symm ▸ hN
  rw [boseEqParticles_apply] at hN2
  obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff_of_nonneg
    (fun k hk ↦ mul_nonneg (hz k hk).le (boseExactDist_nonneg _ _)) |>.mp hN2
  have hdist_pos : 0 < boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T₂) / T₂) :=
    pos_of_mul_pos_right hjp (hz j hj).le
  have hz1 : 1 < z j := by
    by_contra hle1
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle1)] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hθj₂ : 0 < (ε j - boseFixedChemPot s ε z N T₂) / T₂ ∧
      (ε j - boseFixedChemPot s ε z N T₂) / T₂ < boseThetaMax (z j) :=
    (boseExactDist_pos_iff hz1).mp hdist_pos
  have hlt_j : boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T₁) / T₁) <
      boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T₂) / T₂) := by
    by_cases htop : (ε j - boseFixedChemPot s ε z N T₁) / T₁ < boseThetaMax (z j)
    · exact strictAntiOn_boseExactDist hz1 ⟨hθj₂.1, hθj₂.2.le⟩
        ⟨hθj₂.1.trans (hθj_lt j hj), htop.le⟩ (hθj_lt j hj)
    · rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j) (not_lt.mp htop)]
      exact hdist_pos
  have hsum_lt : boseEqParticles s ε z T₁ (boseFixedChemPot s ε z N T₁) <
      boseEqParticles s ε z T₂ (boseFixedChemPot s ε z N T₂) := by
    simp only [boseEqParticles_apply]
    refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hz k hk).le)
      ⟨j, hj, mul_lt_mul_of_pos_left hlt_j (hz j hj)⟩
    have hθk₂ : 0 < (ε k - boseFixedChemPot s ε z N T₂) / T₂ :=
      div_pos (sub_pos.mpr (lt_of_lt_of_le hμ₂_lt (hmin k hk))) hT₂
    by_cases hzk : 1 < z k
    · exact antitoneOn_boseExactDist hzk hθk₂ (hθk₂.trans (hθj_lt k hk)) (hθj_lt k hk).le
    · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]
  linarith

/-- Ground-level occupation `n_{j₀}(T)` is antitone on `(0, ∞)` and strictly decreases with
`T` above `T₁` whenever it remains positive. -/
theorem boseOnsetTemp_ground_strictAnti {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ j₁ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j)
    (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) (hj₁ : j₁ ∈ s.erase j₀)
    (hθ₁ : boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j₁)) {T' T'' : ℝ}
    (hT' : 0 < T') (hTT : T' < T'') (hT'' : boseOnsetTemp ε z j₀ j₁ N < T'')
    (hpos : 0 < boseEqDist z ε T' (boseFixedChemPot s ε z N T') j₀) :
    boseEqDist z ε T'' (boseFixedChemPot s ε z N T'') j₀ <
      boseEqDist z ε T' (boseFixedChemPot s ε z N T') j₀ := by
  have hT''0 : 0 < T'' := hT'.trans hTT
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  have hθ_mono := monotoneOn_theta0_fixedChemPot s ε z hj₀ hground hz₀ hz hN hT' hT''0 hTT.le
  simp only [boseEqDist_apply] at hpos ⊢
  obtain ⟨hθ'_pos, hθ'_lt⟩ := (boseExactDist_pos_iff hz₀).mp hpos
  rcases eq_or_lt_of_le hθ_mono with heq | hθ_lt
  · exfalso
    dsimp only at heq
    obtain ⟨_, _, hexc⟩ :=
      boseOnsetTemp_above s ε z hj₀ hground hz₀ hz hN hj₁ hθ₁ hT''
    simp only [boseEqDist_apply] at hexc
    obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff_of_nonneg
      (fun k hk ↦ mul_nonneg (hz k (Finset.mem_of_mem_erase hk)).le (boseExactDist_nonneg _ _))
      |>.mp hexc
    have hdist_pos : 0 < boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T'') / T'') :=
      pos_of_mul_pos_right hjp (hz j (Finset.mem_of_mem_erase hj)).le
    have hz1 : 1 < z j := by
      by_contra hle1
      rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle1)] at hdist_pos
      exact lt_irrefl 0 hdist_pos
    have hθj'' := (boseExactDist_pos_iff hz1).mp hdist_pos
    have hθj_lt : (ε j - boseFixedChemPot s ε z N T'') / T'' <
        (ε j - boseFixedChemPot s ε z N T') / T' := by
      have hsplit (T μ : ℝ) (hT : T ≠ 0) :
          (ε j - μ) / T = (ε j - ε j₀) / T + (ε j₀ - μ) / T := by
        field_simp [hT]; ring
      rw [hsplit T'' _ hT''0.ne', hsplit T' _ hT'.ne', heq]
      have hgap : 0 < ε j - ε j₀ :=
        sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
      linarith [div_lt_div_of_pos_left hgap hT' hTT]
    have hstrict_j : boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T') / T') <
        boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T'') / T'') := by
      by_cases htop : (ε j - boseFixedChemPot s ε z N T') / T' < boseThetaMax (z j)
      · exact strictAntiOn_boseExactDist hz1 ⟨hθj''.1, hθj''.2.le⟩
          ⟨hθj''.1.trans hθj_lt, htop.le⟩ hθj_lt
      · rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j) (not_lt.mp htop)]
        exact hdist_pos
    have hsum_lt : boseEqParticles s ε z T' (boseFixedChemPot s ε z N T') <
        boseEqParticles s ε z T'' (boseFixedChemPot s ε z N T'') := by
      rw [boseEqParticles_apply, boseEqParticles_apply]
      refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hz k hk).le)
        ⟨j, Finset.mem_of_mem_erase hj,
          mul_lt_mul_of_pos_left hstrict_j (hz j (Finset.mem_of_mem_erase hj))⟩
      have hsplit (T μ : ℝ) (hT : T ≠ 0) :
          (ε k - μ) / T = (ε k - ε j₀) / T + (ε j₀ - μ) / T := by
        field_simp [hT]; ring
      have hθk_le : (ε k - boseFixedChemPot s ε z N T'') / T'' ≤
          (ε k - boseFixedChemPot s ε z N T') / T' := by
        rw [hsplit T'' _ hT''0.ne', hsplit T' _ hT'.ne', heq]
        rcases eq_or_ne k j₀ with rfl | hne
        · simp
        · have hgap : 0 < ε k - ε j₀ := sub_pos.mpr (hground k hk hne)
          linarith [div_lt_div_of_pos_left hgap hT' hTT]
      have hθk'' : 0 < (ε k - boseFixedChemPot s ε z N T'') / T'' := by
        have hμ'' := (boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT''0).1
        exact div_pos (sub_pos.mpr (lt_of_lt_of_le hμ'' (hmin k hk))) hT''0
      by_cases hzk : 1 < z k
      · exact antitoneOn_boseExactDist hzk hθk'' (hθk''.trans_le hθk_le) hθk_le
      · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]
    have heq1 := (boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT').2
    have heq2 := (boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT''0).2
    linarith
  · dsimp only at hθ_lt
    by_cases htop : (ε j₀ - boseFixedChemPot s ε z N T'') / T'' < boseThetaMax (z j₀)
    · exact strictAntiOn_boseExactDist hz₀ ⟨hθ'_pos, hθ'_lt.le⟩
        ⟨hθ'_pos.trans hθ_lt, htop.le⟩ hθ_lt
    · rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j₀) (not_lt.mp htop)]
      exact hpos

/-- Just above onset temperature `T₁`, when `j₁` uniquely minimizes the positive activation
threshold, only `j₀` and `j₁` are occupied on an interval `(T₁, T₂]`, and `j₁` has strictly
positive occupation. -/
theorem boseOnsetTemp_firstExcited_pos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ j₁ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j)
    (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) (hj₁ : j₁ ∈ s.erase j₀)
    (hθ₁ : boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j₁))
    (hmin₁ : ∀ j ∈ s.erase j₀, boseGammaTheta (z j₀) (N / z j₀) < boseThetaMax (z j) →
      j ≠ j₁ → boseOnsetTemp ε z j₀ j₁ N <
        (ε j - ε j₀) / (boseThetaMax (z j) - boseGammaTheta (z j₀) (N / z j₀))) :
    ∃ T₂ > boseOnsetTemp ε z j₀ j₁ N,
      ∀ T ∈ Ioc (boseOnsetTemp ε z j₀ j₁ N) T₂,
        (∀ j ∈ s.erase j₀, j ≠ j₁ →
          boseEqDist z ε T (boseFixedChemPot s ε z N T) j = 0) ∧
        0 < boseEqDist z ε T (boseFixedChemPot s ε z N T) j₁ := by
  let θ₀ : ℝ := boseGammaTheta (z j₀) (N / z j₀)
  let T₁ : ℝ := boseOnsetTemp ε z j₀ j₁ N
  let S' : Finset ι := (s.erase j₀).filter fun j ↦ θ₀ < boseThetaMax (z j) ∧ j ≠ j₁
  let T₂ : ℝ := if h : S'.Nonempty then
    S'.inf' h fun j ↦ (ε j - ε j₀) / (boseThetaMax (z j) - θ₀) else T₁ + 1
  have hT₂ : T₁ < T₂ := by
    dsimp [T₂]
    split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      exact hmin₁ j hj.1 hj.2.1 hj.2.2
    · linarith
  refine ⟨T₂, hT₂, fun T ⟨hTT₁, _⟩ ↦ ?_⟩
  have hT₁_pos : 0 < T₁ := boseOnsetTemp_pos ε z
    (hground j₁ (Finset.mem_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₁)) hθ₁
  have hT0 : 0 < T := hT₁_pos.trans hTT₁
  obtain ⟨hμ_lt, hground_lt, _⟩ := boseOnsetTemp_above s ε z hj₀ hground hz₀ hz hN hj₁ hθ₁ hTT₁
  have hother : ∀ j ∈ s.erase j₀, j ≠ j₁ →
      boseEqDist z ε T (boseFixedChemPot s ε z N T) j = 0 := fun j hj hne ↦ by
    rw [boseEqDist_apply]
    refine boseExactDist_eq_zero_of_boseThetaMax_le (z j) ?_
    have hsplit : (ε j - boseFixedChemPot s ε z N T) / T =
        (ε j - ε j₀) / T + (ε j₀ - boseFixedChemPot s ε z N T) / T := by
      field_simp [hT0.ne']; ring
    have hθ_gt : θ₀ < (ε j₀ - boseFixedChemPot s ε z N T) / T :=
      (lt_div_iff₀' hT0).mpr (by linarith)
    rw [hsplit]
    by_cases hjθ : θ₀ < boseThetaMax (z j)
    · have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨hj, hjθ, hne⟩
      have hT_le : T ≤ (ε j - ε j₀) / (boseThetaMax (z j) - θ₀) := by
        refine (‹T ≤ T₂›).trans ?_
        dsimp [T₂]; rw [dite_eq_left ⟨j, hjS'⟩]; exact Finset.inf'_le _ hjS'
      have hsub : boseThetaMax (z j) - θ₀ ≤ (ε j - ε j₀) / T :=
        (le_div_iff₀' hT0).mpr ((le_div_iff₀ (sub_pos.mpr hjθ)).mp hT_le)
      linarith
    · have hgap : 0 < (ε j - ε j₀) / T := div_pos
        (sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))) hT0
      linarith [not_lt.mp hjθ]
  refine ⟨hother, ?_⟩
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  have htot := (boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT0).2
  rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀,
    ← Finset.add_sum_erase (s.erase j₀) _ hj₁] at htot
  have hsum0 : ∑ j ∈ (s.erase j₀).erase j₁,
      z j * boseExactDist (z j) ((ε j - boseFixedChemPot s ε z N T) / T) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have h1 := hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [boseEqDist_apply] at h1; rw [h1, mul_zero]
  rw [hsum0, add_zero] at htot
  simp only [boseEqDist_apply] at hground_lt ⊢
  have hmul_pos : 0 < z j₁ * boseExactDist (z j₁) ((ε j₁ - boseFixedChemPot s ε z N T) / T) := by
    linarith
  exact pos_of_mul_pos_right hmul_pos (hz j₁ (Finset.mem_of_mem_erase hj₁)).le

end Papers.arxiv_2311_03003
