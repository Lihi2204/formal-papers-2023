module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2305_15939.SmoothProfile

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Active Potential Support, Physical Potential, and Periodic Sobolev Decay

This module formalizes the active potential mode selector `activePotIdx`, the symmetric lattice
potential `potV`, the $2\pi$-periodic physical-space potential $V(t, x)$, and the Hilbert-space
potential curve `potentialSobolev s : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen s` from Sections
2.1 and 3.4 of `main.tex`, proving quantitative derivative bounds
and Theorem 1.1's Sobolev decay $\lim_{t \to +\infty} \|\partial_t^m V(t)\|_{H^s} = 0$.

## Main declarations

* Active potential mode & lattice profile: `Papers.arxiv_2305_15939.activePotIdx`,
  `Papers.arxiv_2305_15939.iteratedDeriv_potR_eq_zero_of_ne_activePotIdx`,
  `Papers.arxiv_2305_15939.potR_eq_zero_of_ne_activePotIdx`,
  `Papers.arxiv_2305_15939.potV`.
* Periodic Sobolev potential & decay: `Papers.arxiv_2305_15939.torusLen`,
  `Papers.arxiv_2305_15939.potentialPhys`, `Papers.arxiv_2305_15939.potentialMode`,
  `Papers.arxiv_2305_15939.potentialModeSobolev`, `Papers.arxiv_2305_15939.potentialSobolev`,
  `Papers.arxiv_2305_15939.toL2_potentialSobolev_ae_eq`,
  `Papers.arxiv_2305_15939.contDiff_potentialSobolev`,
  `Papers.arxiv_2305_15939.exists_norm_iteratedDeriv_potentialSobolev_le`,
  `Papers.arxiv_2305_15939.tendsto_norm_iteratedDeriv_potentialSobolev_zero`.

## Source correspondence

* `main.tex`:
  * Theorem 1.1 potential regularity & decay (`\label{decay}`, l. 105) and Sec. 3.4 (ll. 763–777).
  * Sec. 2.1 Fourier ansatz & potential $V(t, x)$ (ll. 155–188).

## Formalization Notes

* **Erratum 1 (`main.tex`, l. 162)**: the minus sign in
  $V(t, x) = -\sum_{n \in \mathbb{Z}^2} 2 v_n(t) \sin(|n|^2 t) e^{i n \cdot x}$ flips the sign of
  $(\mathcal{FS})$ (l. 167); `potentialPhys` and `potentialSobolev` omit the spurious minus sign.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

/-! ### 1. Active Potential Mode `activePotIdx` and Lattice Profile `potV` -/

/-- Active potential mode index `activePotIdx t` at time `t`: equals `0` for `t < 0`, and on Stage
`n = stageIdx t` equals `n` during Substeps 1 and 3 (`t ≤ midTime1 n` or `midTime2 n ≤ t`) and
`n + 1` during Substep 2 (`midTime1 n < t < midTime2 n`). -/
def activePotIdx (t : ℝ) : ℕ :=
  let n := stageIdx t
  @ite _ (0 ≤ t ∧ midTime1 n < t ∧ t < midTime2 n) (Classical.propDecidable _) (n + 1) n

/-- Definitional expansion of `activePotIdx`. -/
theorem activePotIdx_def (t : ℝ) :
    activePotIdx t =
      @ite _ (0 ≤ t ∧ midTime1 (stageIdx t) < t ∧ t < midTime2 (stageIdx t))
        (Classical.propDecidable _) (stageIdx t + 1) (stageIdx t) := rfl

/-- Bounds on `activePotIdx t`: `stageIdx t ≤ activePotIdx t` and
`activePotIdx t ≤ stageIdx t + 1`. -/
theorem stageIdx_le_activePotIdx (t : ℝ) :
    stageIdx t ≤ activePotIdx t ∧ activePotIdx t ≤ stageIdx t + 1 := by
  rw [activePotIdx_def]
  by_cases h : 0 ≤ t ∧ midTime1 (stageIdx t) < t ∧ t < midTime2 (stageIdx t)
  · simp [h]
  · simp [h]

/-- `activePotIdx t → ∞` as `t → +∞`. -/
theorem tendsto_activePotIdx_atTop : Tendsto activePotIdx atTop atTop :=
  tendsto_atTop_mono (fun t ↦ (stageIdx_le_activePotIdx t).1) tendsto_stageIdx_atTop

/-- Single-active-potential-mode property: at every time `t : ℝ`, every iterated derivative
`iteratedDeriv m (potR k) t` vanishes for all `k ≠ activePotIdx t`. -/
theorem iteratedDeriv_potR_eq_zero_of_ne_activePotIdx (m : ℕ) (t : ℝ) {k : ℕ}
    (hk : k ≠ activePotIdx t) :
    iteratedDeriv m (potR k) t = 0 := by
  by_cases ht0 : 0 ≤ t
  · set n := stageIdx t
    have ⟨ht_lo, ht_hi⟩ := stageTime_stageIdx_mem ht0
    by_cases hmid : midTime1 n < t ∧ t < midTime2 n
    · have hact : activePotIdx t = n + 1 := by simp [activePotIdx_def, n, ht0, hmid]
      have hkne : k ≠ n + 1 := hact ▸ hk
      cases k with
      | zero =>
          refine iteratedDeriv_potR_zero_eq_zero m ?_ ?_
          · intro h
            rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
            · linarith [hmid.1, h.2, congrArg midTime1 h0.symm]
            · have h1le : stageTime 1 ≤ stageTime n :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hpos)
              linarith [h.2, midTime1_lt_midTime2 0, midTime2_lt_stageTime_succ 0, h1le, ht_lo]
          · intro h
            rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
            · linarith [hmid.2, h.1, congrArg midTime2 h0.symm]
            · have h1le : stageTime 1 ≤ stageTime n :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hpos)
              linarith [h.2, h1le, ht_lo]
      | succ j =>
          have hjne : j ≠ n := fun h ↦ hkne (congrArg Nat.succ h)
          refine iteratedDeriv_potR_succ_eq_zero j m ?_ ?_ ?_
          · intro h
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · have hle : stageTime (j + 1) ≤ stageTime n :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
              linarith [h.2, midTime2_lt_stageTime_succ j, ht_lo]
            · have hle : stageTime (n + 1) ≤ stageTime j :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hgt)
              linarith [h.1, stageTime_lt_midTime1 j, ht_hi]
          · intro h
            by_cases hjn1 : j + 1 = n
            · linarith [h.2, hmid.1, congrArg midTime1 hjn1]
            · rcases lt_or_gt_of_ne hjn1 with hlt | hgt
              · have hle : stageTime (j + 2) ≤ stageTime n :=
                  stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
                linarith [h.2, midTime1_lt_midTime2 (j + 1),
                  midTime2_lt_stageTime_succ (j + 1), ht_lo]
              · have hle : stageTime (n + 1) ≤ stageTime (j + 1) :=
                  stageTime_strictMono.monotone hgt
                linarith [h.1, ht_hi]
          · intro h
            by_cases hjn1 : j + 1 = n
            · linarith [h.1, hmid.2, congrArg midTime2 hjn1]
            · rcases lt_or_gt_of_ne hjn1 with hlt | hgt
              · have hle : stageTime (j + 2) ≤ stageTime n :=
                  stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
                linarith [h.2, ht_lo]
              · have hle : stageTime (n + 1) ≤ stageTime (j + 1) :=
                  stageTime_strictMono.monotone hgt
                linarith [h.1, stageTime_lt_midTime1 (j + 1),
                  midTime1_lt_midTime2 (j + 1), ht_hi]
    · have hact : activePotIdx t = n := by simp [activePotIdx_def, n, ht0, hmid]
      have hkne : k ≠ n := hact ▸ hk
      have hsub : t ≤ midTime1 n ∨ midTime2 n ≤ t := by
        rcases not_and_or.mp hmid with h1 | h2
        · exact Or.inl (le_of_not_gt h1)
        · exact Or.inr (le_of_not_gt h2)
      cases k with
      | zero =>
          have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (Ne.symm hkne)
          have h1le : stageTime 1 ≤ stageTime n := stageTime_strictMono.monotone hn_pos
          refine iteratedDeriv_potR_zero_eq_zero m ?_ ?_
          · intro h
            linarith [h.2, midTime1_lt_midTime2 0, midTime2_lt_stageTime_succ 0, h1le, ht_lo]
          · intro h; linarith [h.2, h1le, ht_lo]
      | succ j =>
          refine iteratedDeriv_potR_succ_eq_zero j m ?_ ?_ ?_
          · intro h
            by_cases hjn : j = n
            · rcases hsub with hs1 | hs2
              · linarith [h.1, hs1, congrArg midTime1 hjn]
              · linarith [h.2, hs2, congrArg midTime2 hjn]
            · rcases lt_or_gt_of_ne hjn with hlt | hgt
              · have hle : stageTime (j + 1) ≤ stageTime n :=
                  stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
                linarith [h.2, midTime2_lt_stageTime_succ j, ht_lo]
              · have hle : stageTime (n + 1) ≤ stageTime j :=
                  stageTime_strictMono.monotone hgt
                linarith [h.1, stageTime_lt_midTime1 j, ht_hi]
          · intro h
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hle : stageTime (j + 2) ≤ stageTime n :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
              linarith [h.2, midTime1_lt_midTime2 (j + 1),
                midTime2_lt_stageTime_succ (j + 1), ht_lo]
            · have hle : stageTime (n + 1) ≤ stageTime (j + 1) :=
                stageTime_strictMono.monotone hgt
              linarith [h.1, ht_hi]
          · intro h
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hle : stageTime (j + 2) ≤ stageTime n :=
                stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)
              linarith [h.2, ht_lo]
            · have hle : stageTime (n + 1) ≤ stageTime (j + 1) :=
                stageTime_strictMono.monotone hgt
              linarith [h.1, stageTime_lt_midTime1 (j + 1),
                midTime1_lt_midTime2 (j + 1), ht_hi]
  · have ht_neg : t < 0 := lt_of_not_ge ht0
    cases k with
    | zero =>
        refine iteratedDeriv_potR_zero_eq_zero m (fun h ↦ by linarith [h.1]) (fun h ↦ ?_)
        linarith [h.1, stageTime_lt_midTime1 0, midTime1_lt_midTime2 0, stageTime_zero]
    | succ j =>
        refine iteratedDeriv_potR_succ_eq_zero j m (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
        · linarith [h.1, stageTime_nonneg j, stageTime_lt_midTime1 j]
        · linarith [h.1, stageTime_nonneg (j + 1)]
        · linarith [h.1, stageTime_nonneg (j + 1), stageTime_lt_midTime1 (j + 1),
            midTime1_lt_midTime2 (j + 1)]

/-- Specializing `iteratedDeriv_potR_eq_zero_of_ne_activePotIdx` to `m = 0`: at most one potential
mode `potR k t` is nonzero at any time `t : ℝ`. -/
theorem potR_eq_zero_of_ne_activePotIdx (t : ℝ) {k : ℕ} (hk : k ≠ activePotIdx t) :
    potR k t = 0 := by
  simpa using iteratedDeriv_potR_eq_zero_of_ne_activePotIdx 0 t hk

/-- Lattice potential profile `potV n t` ($v_n(t)$): equals `potR k t` if `n = resL k` or
`n = -resL k` for some (unique) `k : ℕ`, and `0` otherwise. -/
def potV (n : Fin 2 → ℤ) (t : ℝ) : ℝ :=
  @dite _ (∃ k : ℕ, n = resL k ∨ n = -resL k) (Classical.propDecidable _)
    (fun h ↦ potR (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) t)
    (fun _ ↦ 0)

/-- Definitional expansion of `potV`. -/
theorem potV_def (n : Fin 2 → ℤ) (t : ℝ) :
    potV n t =
      @dite _ (∃ k : ℕ, n = resL k ∨ n = -resL k) (Classical.propDecidable _)
        (fun h ↦ potR (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) t)
        (fun _ ↦ 0) := rfl

/-- Uniqueness of the mode index `k` matching `n = resL k ∨ n = -resL k`. -/
theorem eq_of_resL_or_neg_eq {k j : ℕ} {n : Fin 2 → ℤ}
    (hk : n = resL k ∨ n = -resL k) (hj : n = resL j ∨ n = -resL j) : k = j := by
  rcases hk with rfl | rfl <;> rcases hj with hj | hj
  · exact resL_injective hj
  · exact absurd hj (resL_neg_ne k j)
  · exact absurd hj.symm (resL_neg_ne j k)
  · exact resL_injective (neg_injective hj)

/-- Value of `potV` at `resL k`: `potV (resL k) t = potR k t`. -/
@[simp, grind =]
theorem potV_resL (k : ℕ) (t : ℝ) : potV (resL k) t = potR k t := by
  have hex : ∃ j : ℕ, resL k = resL j ∨ resL k = -resL j := ⟨k, Or.inl rfl⟩
  let inst : DecidablePred fun j ↦ resL k = resL j ∨ resL k = -resL j :=
    fun _ ↦ Classical.propDecidable _
  have hfind : @Nat.find _ inst hex = k :=
    eq_of_resL_or_neg_eq (@Nat.find_spec _ inst hex) (Or.inl rfl)
  change @dite _ (∃ j : ℕ, resL k = resL j ∨ resL k = -resL j) (Classical.propDecidable _)
    (fun h ↦ potR (@Nat.find _ inst h) t) (fun _ ↦ 0) = potR k t
  rw [dite_eq_left hex]
  exact congrArg (fun m ↦ potR m t) hfind

/-- Even symmetry `potV (-n) t = potV n t`. -/
@[simp, grind =]
theorem potV_neg (n : Fin 2 → ℤ) (t : ℝ) : potV (-n) t = potV n t := by
  by_cases h : ∃ k : ℕ, n = resL k ∨ n = -resL k
  · obtain ⟨k, rfl | rfl⟩ := h
    · have hex1 : ∃ j : ℕ, -resL k = resL j ∨ -resL k = -resL j := ⟨k, Or.inr rfl⟩
      let inst1 : DecidablePred fun j ↦ -resL k = resL j ∨ -resL k = -resL j :=
        fun _ ↦ Classical.propDecidable _
      have hf1 : @Nat.find _ inst1 hex1 = k :=
        eq_of_resL_or_neg_eq (@Nat.find_spec _ inst1 hex1) (Or.inr rfl)
      rw [potV_resL]
      change @dite _ (∃ j : ℕ, -resL k = resL j ∨ -resL k = -resL j) (Classical.propDecidable _)
        (fun h ↦ potR (@Nat.find _ inst1 h) t) (fun _ ↦ 0) = potR k t
      rw [dite_eq_left hex1]
      exact congrArg (fun m ↦ potR m t) hf1
    · have h1 : potV (- -resL k) t = potR k t := by rw [neg_neg, potV_resL]
      have h2 : potV (-resL k) t = potR k t := by
        have hex2 : ∃ j : ℕ, -resL k = resL j ∨ -resL k = -resL j := ⟨k, Or.inr rfl⟩
        let inst2 : DecidablePred fun j ↦ -resL k = resL j ∨ -resL k = -resL j :=
          fun _ ↦ Classical.propDecidable _
        have hf2 : @Nat.find _ inst2 hex2 = k :=
          eq_of_resL_or_neg_eq (@Nat.find_spec _ inst2 hex2) (Or.inr rfl)
        change @dite _ (∃ j : ℕ, -resL k = resL j ∨ -resL k = -resL j) (Classical.propDecidable _)
          (fun h ↦ potR (@Nat.find _ inst2 h) t) (fun _ ↦ 0) = potR k t
        rw [dite_eq_left hex2]
        exact congrArg (fun m ↦ potR m t) hf2
      rw [h1, h2]
  · have hneg : ¬ ∃ k : ℕ, -n = resL k ∨ -n = -resL k := by
      rintro ⟨k, hk | hk⟩
      · exact h ⟨k, Or.inr (neg_eq_iff_eq_neg.mp hk)⟩
      · exact h ⟨k, Or.inl (neg_injective hk)⟩
    simp only [potV]
    rw [dite_eq_right hneg, dite_eq_right h]

/-- Value of `potV` at `-resL k`: `potV (-resL k) t = potR k t`. -/
@[grind =]
theorem potV_neg_resL (k : ℕ) (t : ℝ) : potV (-resL k) t = potR k t := by
  rw [potV_neg, potV_resL]

/-- Outside `{± resL k | k : ℕ}`, `potV n` is identically `0`. -/
theorem potV_eq_zero_of_forall_ne {n : Fin 2 → ℤ}
    (hn : ∀ k : ℕ, n ≠ resL k ∧ n ≠ -resL k) (t : ℝ) : potV n t = 0 := by
  have h : ¬ ∃ k : ℕ, n = resL k ∨ n = -resL k := by
    rintro ⟨k, hk | hk⟩
    · exact (hn k).1 hk
    · exact (hn k).2 hk
  simp only [potV]
  exact dite_eq_right h

/-- In particular, `potV 0 t = 0`. -/
@[simp, grind =]
theorem potV_zero (t : ℝ) : potV 0 t = 0 :=
  potV_eq_zero_of_forall_ne (fun k ↦ ⟨(resL_ne_zero k).symm,
    fun h ↦ resL_ne_zero k (neg_eq_zero.mp h.symm)⟩) t

/-! ### 2. Physical-Space and Periodic-Sobolev Potentials (`potentialPhys`, `potentialSobolev`) -/

/-- Periodic box side-length vector `torusLen = ![2π, 2π]` for the standard torus
`𝕋² = [0, 2π]²`. -/
def torusLen : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi

/-- Definitional expansion of `torusLen`. -/
theorem torusLen_def : torusLen = fun _ ↦ 2 * Real.pi := rfl

/-- Coordinate evaluation of `torusLen`. -/
@[simp, grind =]
theorem torusLen_apply (j : Fin 2) : torusLen j = 2 * Real.pi := rfl

/-- All entries of `torusLen` are strictly positive. -/
theorem torusLen_pos (j : Fin 2) : 0 < torusLen j := by simp [Real.pi_pos]

/-- Box volume of `[0, 2π]²` is `(2π)^2 = 4 π^2`. -/
theorem boxVol_torusLen : PeriodicBox.boxVol torusLen = (2 * Real.pi) ^ 2 := by
  rw [PeriodicBox.boxVol_eq_prod torusLen_pos]
  simp [sq]

/-- On `torusLen`, `PeriodicBox.freq torusLen k j = k j`. -/
@[simp, grind =]
theorem freq_torusLen (k : Fin 2 → ℤ) (j : Fin 2) :
    PeriodicBox.freq torusLen k j = (k j : ℝ) := by
  rw [PeriodicBox.freq_of_pos (torusLen_pos j), torusLen_apply]
  exact mul_div_cancel_left₀ (k j : ℝ) (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- On `torusLen`, `PeriodicBox.freqSq torusLen k = normSqZ k`. -/
@[simp, grind =]
theorem freqSq_torusLen (k : Fin 2 → ℤ) :
    PeriodicBox.freqSq torusLen k = (normSqZ k : ℝ) := by
  rw [PeriodicBox.freqSq_def, normSqZ_eq_sq_add_sq, Fin.sum_univ_two]
  simp

/-- Real smooth potential `potentialPhys t x` on `ℝ × (Fin 2 → ℝ)`:
`V(t, x) = 4 * potR (activePotIdx t) t * sin(|l_k|^2 t) * cos(l_k · x)` with `k = activePotIdx t`.
Since `potR j t = 0` for all `j ≠ activePotIdx t` and `e^{i l · x} + e^{-i l · x} = 2 cos(l · x)`,
this equals the Fourier sum `∑_{n ∈ ℤ²} 2 v_n(t) sin(|n|^2 t) e^{i n · x}` matching
`i ∂_t u = -Δ u + V u`. -/
def potentialPhys (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  let k := activePotIdx t
  4 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) *
    Real.cos ((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1)

/-- Definitional expansion of `potentialPhys`. -/
theorem potentialPhys_def (t : ℝ) (x : Fin 2 → ℝ) :
    potentialPhys t x =
      4 * potR (activePotIdx t) t * Real.sin ((normSqZ (resL (activePotIdx t)) : ℝ) * t) *
        Real.cos ((resL (activePotIdx t) 0 : ℝ) * x 0 +
          (resL (activePotIdx t) 1 : ℝ) * x 1) := rfl

/-- Single-mode physical potential `potentialMode k t x = 4 r_k(t) sin(|l_k|^2 t) cos(l_k · x)`. -/
def potentialMode (k : ℕ) (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  4 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) *
    Real.cos ((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1)

/-- Definitional expansion of `potentialMode`. -/
theorem potentialMode_def (k : ℕ) (t : ℝ) (x : Fin 2 → ℝ) :
    potentialMode k t x =
      4 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) *
        Real.cos ((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1) := rfl

/-- At every `(t, x)` and for every finite set `S : Finset ℕ` with `activePotIdx t ∈ S`,
`potentialPhys t x = ∑ k ∈ S, potentialMode k t x`. -/
theorem potentialPhys_eq_sum_potentialMode (t : ℝ) (x : Fin 2 → ℝ) {S : Finset ℕ}
    (hS : activePotIdx t ∈ S) :
    potentialPhys t x = ∑ k ∈ S, potentialMode k t x := by
  rw [Finset.sum_eq_single (activePotIdx t)]
  · rfl
  · intro k _ hk
    simp [potentialMode_def, potR_eq_zero_of_ne_activePotIdx t hk]
  · intro h; exact (h hS).elim

/-- `2π`-periodicity of `potentialPhys t` in each spatial coordinate `j : Fin 2`. -/
theorem potentialPhys_periodic (t : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    potentialPhys t (Function.update x j (x j + 2 * Real.pi)) = potentialPhys t x := by
  rw [potentialPhys_def, potentialPhys_def]
  congr 1
  set l := resL (activePotIdx t)
  fin_cases j
  · simp only [Fin.zero_eta, Function.update_self,
      Function.update_of_ne (Fin.zero_ne_one.symm)]
    have harg : (l 0 : ℝ) * (x 0 + 2 * Real.pi) + (l 1 : ℝ) * x 1 =
        ((l 0 : ℝ) * x 0 + (l 1 : ℝ) * x 1) + (l 0 : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one]
    have harg : (l 0 : ℝ) * x 0 + (l 1 : ℝ) * (x 1 + 2 * Real.pi) =
        ((l 0 : ℝ) * x 0 + (l 1 : ℝ) * x 1) + (l 1 : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- Joint smoothness `ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ potentialPhys p.1 p.2)` on
`ℝ × ℝ²`. -/
theorem contDiff_potentialPhys {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ potentialPhys p.1 p.2) := by
  have hmode : ∀ k : ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) ↦ potentialMode k p.1 p.2) := fun k ↦ by
    unfold potentialMode
    refine (((contDiff_const.mul ((contDiff_potR k).comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).mul
      (Real.contDiff_cos.comp ?_))
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
      (@ContinuousLinearMap.proj ℝ _ (Fin 2) (fun _ ↦ ℝ) _ _ _ 0).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
      (@ContinuousLinearMap.proj ℝ _ (Fin 2) (fun _ ↦ ℝ) _ _ _ 1).contDiff.comp contDiff_snd
    exact (contDiff_const.mul h0).add (contDiff_const.mul h1)
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let N := stageIdx p₀.1 + 2
  let S : Finset ℕ := Finset.range (N + 1)
  have hS_smooth : ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ ∑ k ∈ S, potentialMode k p.1 p.2) :=
    ContDiff.sum fun k _ ↦ (hmode k).of_le (by simp)
  refine hS_smooth.contDiffAt.congr_of_eventuallyEq ?_
  have hlt : p₀.1 < stageTime (stageIdx p₀.1 + 1) := by
    by_cases hp : 0 ≤ p₀.1
    · exact (stageTime_stageIdx_mem hp).2
    · linarith [stageTime_nonneg (stageIdx p₀.1 + 1)]
  have hev : ∀ᶠ p : ℝ × (Fin 2 → ℝ) in 𝓝 p₀, p.1 < stageTime (stageIdx p₀.1 + 1) :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)
  filter_upwards [hev] with p hp
  apply potentialPhys_eq_sum_potentialMode p.1 p.2
  rw [Finset.mem_range]
  have hact_le := (stageIdx_le_activePotIdx p.1).2
  by_cases hp0 : 0 ≤ p.1
  · have hlo := (stageTime_stageIdx_mem hp0).1
    have hidx : stageIdx p.1 < stageIdx p₀.1 + 1 :=
      stageTime_strictMono.lt_iff_lt.mp (hlo.trans_lt hp)
    omega
  · have hidx0 : stageIdx p.1 = 0 := by simp [stageIdx_def, hp0]
    omega

/-- Single-mode periodic Sobolev building block `potentialModeSobolev s k t` in
`PeriodicBox.PeriodicBoxSobolev torusLen s`. -/
def potentialModeSobolev (s : ℝ) (k : ℕ) (t : ℝ) :
    PeriodicBox.PeriodicBoxSobolev torusLen s :=
  (((2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) : ℝ) : ℂ)) •
    (PeriodicBox.single torusLen s (resL k) 1 + PeriodicBox.single torusLen s (-resL k) 1)

/-- Definitional expansion of `potentialModeSobolev`. -/
theorem potentialModeSobolev_def (s : ℝ) (k : ℕ) (t : ℝ) :
    potentialModeSobolev s k t =
      (((2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) : ℝ) : ℂ)) •
        (PeriodicBox.single torusLen s (resL k) 1 +
          PeriodicBox.single torusLen s (-resL k) 1) := rfl

/-- Time-dependent potential curve
`potentialSobolev s : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen s`. -/
def potentialSobolev (s : ℝ) (t : ℝ) : PeriodicBox.PeriodicBoxSobolev torusLen s :=
  potentialModeSobolev s (activePotIdx t) t

/-- Definitional expansion of `potentialSobolev`. -/
theorem potentialSobolev_def (s : ℝ) (t : ℝ) :
    potentialSobolev s t = potentialModeSobolev s (activePotIdx t) t := rfl

/-- Local finite-sum representation of `potentialSobolev s`. -/
theorem potentialSobolev_eq_sum (s : ℝ) (t : ℝ) {S : Finset ℕ} (hS : activePotIdx t ∈ S) :
    potentialSobolev s t = ∑ k ∈ S, potentialModeSobolev s k t := by
  rw [Finset.sum_eq_single (activePotIdx t)]
  · rfl
  · intro k _ hk
    simp [potentialModeSobolev_def, potR_eq_zero_of_ne_activePotIdx t hk]
  · intro h; exact (h hS).elim

/-- Fourier coefficient formula for `potentialSobolev s t`:
`(potentialSobolev s t).coeff n = 2 * potV n t * sin(|n|^2 t)`. -/
theorem potentialSobolev_coeff (s : ℝ) (t : ℝ) (n : Fin 2 → ℤ) :
    (potentialSobolev s t).coeff n =
      ((2 * potV n t * Real.sin ((normSqZ n : ℝ) * t) : ℝ) : ℂ) := by
  set k := activePotIdx t
  change (potentialModeSobolev s k t).coeff n = _
  simp only [potentialModeSobolev_def, PeriodicBox.add_coeff, PeriodicBox.smul_coeff,
    PeriodicBox.single_coeff]
  by_cases h1 : n = resL k
  · subst h1
    have hne : resL k ≠ -resL k := resL_neg_ne k k
    simp [hne, potV_resL]
  · by_cases h2 : n = -resL k
    · subst h2
      simp [h1, normSqZ_neg]
    · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
      symm
      by_cases hex : ∃ j : ℕ, n = resL j ∨ n = -resL j
      · obtain ⟨j, rfl | rfl⟩ := hex
        · have hjk : j ≠ k := fun h ↦ h1 (congrArg resL h)
          simp [potV_resL, potR_eq_zero_of_ne_activePotIdx t hjk]
        · have hjk : j ≠ k := fun h ↦ h2 (congrArg (fun m ↦ -resL m) h)
          simp [potR_eq_zero_of_ne_activePotIdx t hjk]
      · have hall : ∀ j : ℕ, n ≠ resL j ∧ n ≠ -resL j := fun j ↦
          ⟨fun h ↦ hex ⟨j, Or.inl h⟩, fun h ↦ hex ⟨j, Or.inr h⟩⟩
        simp [potV_eq_zero_of_forall_ne hall]

/-- Reality of `potentialSobolev s t` in Fourier space. -/
@[simp, grind =]
theorem conj_potentialSobolev (s : ℝ) (t : ℝ) :
    PeriodicBox.conj (potentialSobolev s t) = potentialSobolev s t := by
  ext n
  rw [PeriodicBox.conj_coeff, potentialSobolev_coeff, potentialSobolev_coeff, potV_neg,
    normSqZ_neg, Complex.conj_ofReal]

/-- Compatibility of `potentialSobolev` with Sobolev inclusions `inclusion h`. -/
@[simp, grind =]
theorem inclusion_potentialSobolev {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    PeriodicBox.inclusion h (potentialSobolev s t) = potentialSobolev r t := by
  ext n; simp [potentialSobolev_coeff]

private theorem toL2_potentialSobolev_aux (t : ℝ)
    (hL : torusLen = fun j : Fin 2 ↦ torusLen j - (0 : Fin 2 → ℝ) j)
    (hLpos : ∀ j, (0 : Fin 2 → ℝ) j < torusLen j) :
    (PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos
      (hL ▸ potentialSobolev 0 t) : (Fin 2 → ℝ) → ℂ) =ᵐ[
        volume.restrict (PeriodicBox.boxDomain (0 : Fin 2 → ℝ) torusLen)]
      fun x ↦ (potentialPhys t x : ℂ) := by
  let L := fun j : Fin 2 ↦ torusLen j - (0 : Fin 2 → ℝ) j
  have hLeq : torusLen = L := hL
  set k := activePotIdx t
  let c : ℂ := ((2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) : ℝ) : ℂ)
  let ePlus := PeriodicBox.single L 0 (resL k) 1
  let eMinus := PeriodicBox.single L 0 (-resL k) 1
  have hpot : (hLeq ▸ potentialSobolev 0 t : PeriodicBox.PeriodicBoxSobolev L 0) =
      hLeq ▸ (c • (PeriodicBox.single torusLen 0 (resL k) 1 +
        PeriodicBox.single torusLen 0 (-resL k) 1)) := by
    have hbase : potentialSobolev 0 t =
        c • (PeriodicBox.single torusLen 0 (resL k) 1 +
          PeriodicBox.single torusLen 0 (-resL k) 1) := by
      ext n
      change (potentialModeSobolev 0 k t).coeff n = _
      simp [potentialModeSobolev_def, k, c]
    rw [hbase]
  have heq_single : ∀ m : Fin 2 → ℤ,
      (hLeq ▸ PeriodicBox.single torusLen 0 m 1 : PeriodicBox.PeriodicBoxSobolev L 0) =
        PeriodicBox.single L 0 m 1 := by
    intro m
    ext n
    have hcoeff : ∀ (A B : Fin 2 → ℝ) (hAB : A = B) (u : PeriodicBox.PeriodicBoxSobolev A 0),
        (hAB ▸ u : PeriodicBox.PeriodicBoxSobolev B 0).coeff n = u.coeff n := by
      rintro A _ rfl u; rfl
    rw [hcoeff torusLen L hLeq _, PeriodicBox.single_coeff, PeriodicBox.single_coeff]
  have hpot' : (hLeq ▸ potentialSobolev 0 t : PeriodicBox.PeriodicBoxSobolev L 0) =
      c • (ePlus + eMinus) := by
    have hsmul : ∀ (A B : Fin 2 → ℝ) (hAB : A = B) (u v : PeriodicBox.PeriodicBoxSobolev A 0),
        (hAB ▸ (c • (u + v)) : PeriodicBox.PeriodicBoxSobolev B 0) =
          c • ((hAB ▸ u) + (hAB ▸ v)) := by
      rintro A _ rfl u v; rfl
    rw [hpot, hsmul torusLen L hLeq, heq_single (resL k), heq_single (-resL k)]
  have hmap : PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos (c • (ePlus + eMinus)) =
      c • (PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos ePlus +
        PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos eMinus) := by
    rw [map_smul, map_add]
  rw [hpot', hmap]
  have hp := PeriodicBox.toL2_single (0 : Fin 2 → ℝ) torusLen hLpos (resL k) 1
  have hm := PeriodicBox.toL2_single (0 : Fin 2 → ℝ) torusLen hLpos (-resL k) 1
  let lpPlus := PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos ePlus
  let lpMinus := PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen hLpos eMinus
  filter_upwards [Lp.coeFn_smul c (lpPlus + lpMinus), Lp.coeFn_add lpPlus lpMinus, hp, hm]
    with x hsmul hadd hpx hmx
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hpx, hmx, one_mul, one_mul]
  have hL_eq' : (fun j : Fin 2 ↦ torusLen j - (0 : Fin 2 → ℝ) j) = torusLen := hL.symm
  have htheta : ∀ m : Fin 2 → ℤ, PeriodicBox.boxChar (0 : Fin 2 → ℝ) torusLen m x =
      Complex.exp (Complex.I * (((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1 : ℝ) : ℂ)) := fun m ↦ by
    rw [PeriodicBox.boxChar_def, hL_eq']
    congr 2
    rw [Fin.sum_univ_two, freq_torusLen, freq_torusLen]
    simp
  rw [htheta (resL k), htheta (-resL k)]
  have hcos : Complex.exp (Complex.I * (((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((((-resL k) 0 : ℝ) * x 0 + ((-resL k) 1 : ℝ) * x 1 : ℝ) : ℂ)) =
      2 * (Real.cos ((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, ← neg_add, Complex.ofReal_neg, mul_neg]
    have hmul : ((((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1 : ℝ) : ℂ) * Complex.I) =
        Complex.I * (((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1 : ℝ) : ℂ) := mul_comm _ _
    rw [hmul]; ring
  rw [hcos, potentialPhys_def]
  simp only [c, k, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Physical-space identification: `PeriodicBox.toL2 0 torusLen _ (potentialSobolev 0 t)` agrees
almost everywhere on `(0, 2π)^2` with `x ↦ (potentialPhys t x : ℂ)`. -/
theorem toL2_potentialSobolev_ae_eq (t : ℝ) :
    (PeriodicBox.toL2 (0 : Fin 2 → ℝ) torusLen (fun j ↦ torusLen_pos j)
      ((show torusLen = fun j : Fin 2 ↦ torusLen j - (0 : Fin 2 → ℝ) j from by
        ext j; simp) ▸ potentialSobolev 0 t) : (Fin 2 → ℝ) → ℂ) =ᵐ[
        volume.restrict (PeriodicBox.boxDomain (0 : Fin 2 → ℝ) torusLen)]
      fun x ↦ (potentialPhys t x : ℂ) :=
  toL2_potentialSobolev_aux t (by ext j; simp) (fun j ↦ torusLen_pos j)

/-- Smoothness (`ContDiff ℝ n`) of the Hilbert-space potential curve `potentialSobolev s`. -/
theorem contDiff_potentialSobolev (s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (potentialSobolev s) := by
  have hmode : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (potentialModeSobolev s k) := fun k ↦ by
    unfold potentialModeSobolev
    have hscal : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ (((2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) : ℝ) : ℂ))) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul (contDiff_potR k)).mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    exact hscal.smul contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro t₀
  let S : Finset ℕ := Finset.range (stageIdx t₀ + 3)
  have hS_smooth : ContDiff ℝ n (fun t : ℝ ↦ ∑ k ∈ S, potentialModeSobolev s k t) :=
    ContDiff.sum fun k _ ↦ (hmode k).of_le (by simp)
  refine hS_smooth.contDiffAt.congr_of_eventuallyEq ?_
  have hlt : t₀ < stageTime (stageIdx t₀ + 1) := by
    by_cases ht : 0 ≤ t₀
    · exact (stageTime_stageIdx_mem ht).2
    · linarith [stageTime_nonneg (stageIdx t₀ + 1)]
  filter_upwards [gt_mem_nhds hlt] with t ht
  apply potentialSobolev_eq_sum s t
  rw [Finset.mem_range]
  have hact_le := (stageIdx_le_activePotIdx t).2
  by_cases ht0 : 0 ≤ t
  · have hlo := (stageTime_stageIdx_mem ht0).1
    have hidx : stageIdx t < stageIdx t₀ + 1 :=
      stageTime_strictMono.lt_iff_lt.mp (hlo.trans_lt ht)
    omega
  · have hidx0 : stageIdx t = 0 := by simp [stageIdx_def, ht0]
    omega

/-- Pointwise bound on the `m`-th scalar derivative of `2 * potR k t * sin(|l_k|^2 t)`. -/
theorem exists_abs_iteratedDeriv_potScalar_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (t : ℝ),
      |iteratedDeriv m (fun u ↦ 2 * potR k u * Real.sin ((normSqZ (resL k) : ℝ) * u)) t| ≤
        C * betaSeq k * (normZ (resL k)) ^ (2 * m) := by
  let C₀ : ℝ := 1 + ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * (32 * bumpDerivConst i)
  refine ⟨C₀, by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (32 * bumpDerivConst i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (bumpDerivConst_nonneg i))
    linarith, fun k t ↦ ?_⟩
  let f : ℝ → ℝ := fun u ↦ 2 * potR k u
  let g : ℝ → ℝ := fun u ↦ Real.sin ((normSqZ (resL k) : ℝ) * u)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul (contDiff_potR k)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hleib := iteratedDeriv_mul (x := t) (n := m)
    (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
  let freqVal : ℝ := (normSqZ (resL k) : ℝ)
  have hsc : ∀ q : ℕ, ∀ v : ℝ,
      |iteratedDeriv q (fun w ↦ Real.sin (freqVal * w)) v| ≤ freqVal ^ q ∧
      |iteratedDeriv q (fun w ↦ Real.cos (freqVal * w)) v| ≤ freqVal ^ q := by
    intro q
    induction q with
    | zero =>
        intro v
        simp only [iteratedDeriv_zero, pow_zero]
        exact ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
    | succ q ihq =>
        intro v
        have hfreq_nn : 0 ≤ freqVal := Int.cast_nonneg (normSqZ_nonneg (resL k))
        have hds : deriv (fun w ↦ Real.sin (freqVal * w)) =
            fun w ↦ freqVal * Real.cos (freqVal * w) := by
          ext w
          simp [mul_comm]
        have hdc : deriv (fun w ↦ Real.cos (freqVal * w)) =
            fun w ↦ (-freqVal) * Real.sin (freqVal * w) := by
          ext w
          simp [mul_comm, neg_mul]
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hds, hdc,
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          abs_mul, abs_mul, abs_neg, abs_of_nonneg hfreq_nn, pow_succ']
        exact ⟨mul_le_mul_of_nonneg_left (ihq v).2 hfreq_nn,
          mul_le_mul_of_nonneg_left (ihq v).1 hfreq_nn⟩
  have hsin_deriv : ∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j g u| ≤ (normZ (resL k)) ^ (2 * j) := by
    intro j u
    have h1 := (hsc j u).1
    change |iteratedDeriv j g u| ≤ ((normSqZ (resL k) : ℝ)) ^ j at h1
    rwa [← normZ_sq, ← pow_mul] at h1
  have hf_deriv : ∀ i : ℕ, |iteratedDeriv i f t| ≤ 32 * bumpDerivConst i * betaSeq k := fun i ↦ by
    change |iteratedDeriv i (fun u ↦ (2 : ℝ) * potR k u) t| ≤ _
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg zero_le_two]
    linarith [abs_iteratedDeriv_potR_le i k t]
  have hnorm_ge1 : 1 ≤ normZ (resL k) := by linarith [normZ_resL_ge_twenty k]
  have hfg : (fun u ↦ f u * g u) = f * g := rfl
  change |iteratedDeriv m (fun u ↦ f u * g u) t| ≤ _
  rw [hfg, hleib]
  calc |∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          iteratedDeriv i f t * iteratedDeriv (m - i) g t|
      ≤ ∑ i ∈ Finset.range (m + 1), |(m.choose i : ℝ) *
          iteratedDeriv i f t * iteratedDeriv (m - i) g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * (32 * bumpDerivConst i)) *
            (betaSeq k * (normZ (resL k)) ^ (2 * m)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_range_succ_iff] at hi
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hpow_le : (normZ (resL k)) ^ (2 * (m - i)) ≤ (normZ (resL k)) ^ (2 * m) :=
          pow_le_pow_right₀ hnorm_ge1 (by omega)
        have hgi := (hsin_deriv (m - i) t).trans hpow_le
        calc (m.choose i : ℝ) * |iteratedDeriv i f t| * |iteratedDeriv (m - i) g t|
            ≤ (m.choose i : ℝ) * (32 * bumpDerivConst i * betaSeq k) *
                (normZ (resL k)) ^ (2 * m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hf_deriv i) (Nat.cast_nonneg _))
                hgi (abs_nonneg _) ?_
              exact mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) (bumpDerivConst_nonneg i))
                  (betaSeq_nonneg k))
          _ = ((m.choose i : ℝ) * (32 * bumpDerivConst i)) *
                (betaSeq k * (normZ (resL k)) ^ (2 * m)) := by ring
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (32 * bumpDerivConst i)) *
          (betaSeq k * (normZ (resL k)) ^ (2 * m)) := (Finset.sum_mul _ _ _).symm
    _ ≤ C₀ * betaSeq k * (normZ (resL k)) ^ (2 * m) := by
        have hle_C₀ : (∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * (32 * bumpDerivConst i)) ≤ C₀ := by simp [C₀]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hle_C₀
          (mul_nonneg (betaSeq_nonneg k) (pow_nonneg (by linarith) _))

private def potScal (k : ℕ) (t : ℝ) : ℝ :=
  2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t)

private def potVec (s : ℝ) (k : ℕ) : PeriodicBox.PeriodicBoxSobolev torusLen s :=
  PeriodicBox.single torusLen s (resL k) 1 + PeriodicBox.single torusLen s (-resL k) 1

private lemma contDiff_potScal (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ (potScal k t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (contDiff_potR k)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma iteratedDeriv_potentialModeSobolev_eq (m : ℕ) (s : ℝ) (k : ℕ) (t₀ : ℝ) :
    iteratedDeriv m (potentialModeSobolev s k) t₀ =
      ((iteratedDeriv m (potScal k) t₀ : ℝ) : ℂ) • potVec s k := by
  induction m generalizing t₀ with
  | zero => rfl
  | succ m ih =>
      have hfn : iteratedDeriv m (potentialModeSobolev s k) =
          fun w ↦ ((iteratedDeriv m (potScal k) w : ℝ) : ℂ) • potVec s k := funext ih
      rw [iteratedDeriv_succ, hfn, iteratedDeriv_succ]
      have hcd_clm : HasDerivAt (fun w : ℝ ↦ ((iteratedDeriv m (potScal k) w : ℝ) : ℂ))
          ((deriv (iteratedDeriv m (potScal k)) t₀ : ℝ) : ℂ) t₀ := by
        have hd0 : DifferentiableAt ℝ (iteratedDeriv m (potScal k)) t₀ :=
          (((contDiff_const.mul (contDiff_potR k)).mul
            (Real.contDiff_sin.comp
              (contDiff_const.mul contDiff_id))).differentiable_iteratedDeriv
              m (by exact_mod_cast ENat.natCast_lt_top m)).differentiableAt
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hd0.hasDerivAt
      exact (hcd_clm.smul_const (potVec s k)).deriv

private lemma iteratedDeriv_potScal_eq_zero (m k : ℕ) {t₀ : ℝ} (hk : k ≠ activePotIdx t₀) :
    iteratedDeriv m (potScal k) t₀ = 0 := by
  let f : ℝ → ℝ := fun u ↦ 2 * potR k u
  let g : ℝ → ℝ := fun u ↦ Real.sin ((normSqZ (resL k) : ℝ) * u)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul (contDiff_potR k)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hfg : potScal k = f * g := rfl
  rw [hfg, iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi0 : iteratedDeriv i f t₀ = 0 := by
    change iteratedDeriv i (fun u ↦ (2 : ℝ) * potR k u) t₀ = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_potR_eq_zero_of_ne_activePotIdx i t₀ hk,
      mul_zero]
  rw [hi0, mul_zero, zero_mul]

private lemma norm_potVec_le (s : ℝ) (k : ℕ) :
    ‖potVec s k‖ ≤ 8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0) := by
  have htri : ‖potVec s k‖ ≤
      ‖PeriodicBox.single torusLen s (resL k) 1‖ +
        ‖PeriodicBox.single torusLen s (-resL k) 1‖ := norm_add_le _ _
  rw [PeriodicBox.norm_single, PeriodicBox.norm_single, norm_one, mul_one, mul_one,
    PeriodicBox.normWeight_neg_right, PeriodicBox.normWeight_def, boxVol_torusLen,
    Real.sqrt_sq (by positivity)] at htri
  have hpos : 0 < normZ (resL k) := lt_of_lt_of_le (by norm_num) (normZ_resL_ge_twenty k)
  have hsw : PeriodicBox.sobolevWeight torusLen s (resL k) ≤
      (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0) := by
    have hmono : PeriodicBox.sobolevWeight torusLen s (resL k) ≤
        PeriodicBox.sobolevWeight torusLen (max s 0) (resL k) :=
      PeriodicBox.sobolevWeight_le_of_le torusLen (le_max_left s 0) (resL k)
    rw [PeriodicBox.sobolevWeight_def, PeriodicBox.sobolevWeight_def, freqSq_torusLen,
      ← normZ_sq] at hmono
    have h1 : 1 + normZ (resL k) ^ 2 ≤ 2 * normZ (resL k) ^ 2 := by
      have h20 := normZ_resL_ge_twenty k; nlinarith
    calc PeriodicBox.sobolevWeight torusLen s (resL k)
        ≤ (1 + normZ (resL k) ^ 2) ^ (max s 0 / 2) := by
          simpa [PeriodicBox.sobolevWeight_def, freqSq_torusLen, normZ_sq] using hmono
      _ ≤ (2 * normZ (resL k) ^ 2) ^ (max s 0 / 2) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (2 : ℝ) ^ (max s 0 / 2) * ((normZ (resL k) ^ 2) ^ (max s 0 / 2)) :=
          Real.mul_rpow zero_le_two (sq_nonneg _)
      _ = (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0) := by
          congr 1; rw [← Real.rpow_natCast (normZ (resL k)) 2, ← Real.rpow_mul hpos.le]
          congr 1; push_cast; ring
  have h2v : ‖potVec s k‖ ≤ 4 * Real.pi * PeriodicBox.sobolevWeight torusLen s (resL k) := by
    linarith
  have hp1 : 0 ≤ Real.pi * (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg hpos.le _)
  calc ‖potVec s k‖
      ≤ 4 * Real.pi * ((2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0)) :=
        h2v.trans (mul_le_mul_of_nonneg_left hsw (by positivity))
    _ ≤ 8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k)) ^ (max s 0) := by linarith

/-- Quantitative Sobolev bound on every time derivative of `potentialSobolev s`:
`‖iteratedDeriv m (potentialSobolev s) t‖` is bounded by
`C * betaSeq (activePotIdx t) * normZ (resL (activePotIdx t)) ^ (max s 0 + 2 * m)`. -/
theorem exists_norm_iteratedDeriv_potentialSobolev_le (m : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖iteratedDeriv m (potentialSobolev s) t‖ ≤
        C * betaSeq (activePotIdx t) *
          (normZ (resL (activePotIdx t))) ^ (max s 0 + 2 * (m : ℝ)) := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := exists_abs_iteratedDeriv_potScalar_le m
  refine ⟨8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * Cs, by positivity, fun t₀ ↦ ?_⟩
  let S : Finset ℕ := Finset.range (stageIdx t₀ + 3)
  have hev : potentialSobolev s =ᶠ[𝓝 t₀] fun t ↦ ∑ k ∈ S, potentialModeSobolev s k t := by
    have hlt : t₀ < stageTime (stageIdx t₀ + 1) := by
      by_cases ht : 0 ≤ t₀
      · exact (stageTime_stageIdx_mem ht).2
      · linarith [stageTime_nonneg (stageIdx t₀ + 1)]
    filter_upwards [gt_mem_nhds hlt] with t ht
    apply potentialSobolev_eq_sum s t
    rw [Finset.mem_range]
    have hact_le := (stageIdx_le_activePotIdx t).2
    by_cases ht0 : 0 ≤ t
    · have hlo := (stageTime_stageIdx_mem ht0).1
      have hidx : stageIdx t < stageIdx t₀ + 1 :=
        stageTime_strictMono.lt_iff_lt.mp (hlo.trans_lt ht)
      omega
    · have hidx0 : stageIdx t = 0 := by simp [stageIdx_def, ht0]
      omega
  have hmem_t₀ : activePotIdx t₀ ∈ S := by
    rw [Finset.mem_range]
    have := (stageIdx_le_activePotIdx t₀).2; omega
  have hsum_deriv : ∀ F : Finset ℕ,
      iteratedDeriv m (fun t ↦ ∑ k ∈ F, potentialModeSobolev s k t) t₀ =
        ∑ k ∈ F, iteratedDeriv m (potentialModeSobolev s k) t₀ := by
    intro F
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a B ha ih =>
        have hca : ContDiff ℝ (⊤ : ℕ∞) (potentialModeSobolev s a) :=
          (contDiff_potScal a).smul contDiff_const
        have hcB : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ ∑ k ∈ B, potentialModeSobolev s k t) :=
          ContDiff.sum fun k _ ↦ (contDiff_potScal k).smul contDiff_const
        have hfn : (fun t ↦ ∑ k ∈ Finset.cons a B ha, potentialModeSobolev s k t) =
            potentialModeSobolev s a + fun t ↦ ∑ k ∈ B, potentialModeSobolev s k t := by
          ext t n
          change (∑ k ∈ Finset.cons a B ha, potentialModeSobolev s k t).coeff n =
            (potentialModeSobolev s a t + ∑ k ∈ B, potentialModeSobolev s k t).coeff n
          rw [Finset.sum_cons, PeriodicBox.add_coeff]
        rw [hfn, iteratedDeriv_add (hca.contDiffAt.of_le (by simp))
          (hcB.contDiffAt.of_le (by simp)), ih, Finset.sum_cons]
  rw [hev.iteratedDeriv_eq m, hsum_deriv S]
  set k₀ := activePotIdx t₀
  have hsingle : (∑ k ∈ S, iteratedDeriv m (potentialModeSobolev s k) t₀) =
      ((iteratedDeriv m (potScal k₀) t₀ : ℝ) : ℂ) • potVec s k₀ := by
    rw [Finset.sum_eq_single k₀]
    · exact iteratedDeriv_potentialModeSobolev_eq m s k₀ t₀
    · intro k _ hk
      rw [iteratedDeriv_potentialModeSobolev_eq, iteratedDeriv_potScal_eq_zero m k hk,
        Complex.ofReal_zero, zero_smul]
    · intro h; exact (h hmem_t₀).elim
  rw [hsingle, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hpos_L : 0 < normZ (resL k₀) := lt_of_lt_of_le (by norm_num) (normZ_resL_ge_twenty k₀)
  calc |iteratedDeriv m (potScal k₀) t₀| * ‖potVec s k₀‖
      ≤ (Cs * betaSeq k₀ * (normZ (resL k₀)) ^ (2 * m)) *
          (8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * (normZ (resL k₀)) ^ (max s 0)) :=
        mul_le_mul (hCs k₀ t₀) (norm_potVec_le s k₀) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCs_pos.le (betaSeq_nonneg k₀)) (pow_nonneg hpos_L.le _))
    _ = 8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * Cs * betaSeq k₀ *
          ((normZ (resL k₀)) ^ (max s 0) * (normZ (resL k₀)) ^ (2 * m)) := by ring
    _ = 8 * Real.pi * (2 : ℝ) ^ (max s 0 / 2) * Cs * betaSeq k₀ *
          (normZ (resL k₀)) ^ (max s 0 + 2 * (m : ℝ)) := by
        congr 1
        rw [Real.rpow_add hpos_L, ← Real.rpow_natCast (normZ (resL k₀)) (2 * m)]
        push_cast; rfl

/-- Sobolev potential decay: for every time-derivative order `m : ℕ` and Sobolev regularity
`s : ℝ`, `lim_{t → +∞} ‖∂_t^m V(t)‖_{H^s} = 0`. -/
theorem tendsto_norm_iteratedDeriv_potentialSobolev_zero (m : ℕ) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖iteratedDeriv m (potentialSobolev s) t‖) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedDeriv_potentialSobolev_le m s
  have hseq : Tendsto
      (fun k : ℕ ↦ C * betaSeq k * (normZ (resL k)) ^ (max s 0 + 2 * (m : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_betaSeq_mul_rpow_zero (max s 0 + 2 * (m : ℝ))).const_mul C
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ by ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hC (hseq.comp tendsto_activePotIdx_atTop)

end Papers.arxiv_2305_15939
