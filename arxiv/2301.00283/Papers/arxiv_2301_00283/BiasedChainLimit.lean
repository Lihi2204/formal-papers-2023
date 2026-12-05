module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Papers.arxiv_2301_00283.ScalingLimit
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Exact Jacobi Spectrum and Scaling-Limit Witness for Biased Birth-and-Death Chains

Diagonalizes the symmetric Jacobi matrix of the space-homogeneous biased birth-and-death chain
`biasedChain n hn p hp0 hp1` (`p ∈ (0, 1)`) from Section 1 of Yusuke Ide, `arXiv:2301.00283v1`
(`main.tex` line 136), and establishes a concrete non-degenerate joint witness for Theorem 4.1
(`tendstoInDistribution_dtqw_of_ctqw`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Exact Jacobi eigenvalues (`biasedChain_jacobiEig_interior`,
   `biasedChain_secondJacobiEig_eq`, `symmetricChain_secondJacobiEig_eq`)**:
   For `n ≥ 2` and `p ∈ (0, 1)`, the interior eigenvalues (`0 < ℓ < n`) of
   `biasedChain n hn p hp0 hp1` are `2 √(p(1 - p)) cos(ℓπ / n)`; in particular
   `λ_1 = 2 √(p(1 - p)) cos(π / n)`. Whenever `p ≠ 1 / 2`,
   `limsup_{n→∞} λ_1 ≤ 2 √(p(1 - p)) < 1`, whereas for the symmetric random walk `p = 1 / 2`
   we have `λ_1 = cos(π / n) → 1` so `limsup_{n→∞} λ_1 = 1` (no spectral gap), giving the exact
   characterization `limsup_{n→∞} λ_1 < 1 ↔ p ≠ 1 / 2`.
2. **Continuous uniform scaling limit for `1 / 2 < p < 1`
   (`tendstoInDistribution_biasedChain_ctqw_uniform`,
   `tendstoInDistribution_biasedChain_dtqw_uniform`)**:
   When `1 / 2 < p < 1`, the endpoint stationary weight `π_n(0)` decays exponentially as `n → ∞`
   while the interior standing waves distribute time-averaged mass uniformly across `{0, ..., n}`,
   so `X̄_n^C / n` converges weakly to the canonical uniform probability measure
   `TauCeti.Probability.uniformMeasure 0 1` on `(0, 1]`. Applying Theorem 4.1
   (`tendstoInDistribution_dtqw_of_ctqw`) immediately yields weak convergence of Szegedy's walk
   `X̄_n^D / n` to the same uniform law.
3. **Joint non-vacuity (`exists_joint_scalingLimit_witness`)**:
   Packages a concrete family of genuine `BirthDeathChain`s (`p = 3 / 4`) and the non-constant
   continuous limiting law `TauCeti.Probability.uniformMeasure 0 1` jointly satisfying all
   hypotheses and conclusions of Theorem 4.1.

## Main declarations

- `Papers.arxiv_2301_00283.biasedChain_jacobiEig_interior`,
  `Papers.arxiv_2301_00283.biasedChain_secondJacobiEig_eq`: exact closed-form interior Jacobi
  eigenvalues `2 √(p(1 - p)) cos(ℓπ / n)` (`p ∈ (0, 1)`).
- `Papers.arxiv_2301_00283.limsup_biasedChain_secondJacobiEig_lt_one`: spectral gap
  `limsup_{n→∞} λ_1 < 1` for every `p ∈ (0, 1)` with `p ≠ 1 / 2`.
- `Papers.arxiv_2301_00283.symmetricChain_secondJacobiEig_eq`,
  `Papers.arxiv_2301_00283.tendsto_symmetricChain_secondJacobiEig`,
  `Papers.arxiv_2301_00283.limsup_symmetricChain_secondJacobiEig_eq_one`,
  `Papers.arxiv_2301_00283.not_limsup_symmetricChain_secondJacobiEig_lt_one`: non-spectral-gap
  behavior (`λ_1 = cos(π / n) → 1`, `limsup_{n→∞} λ_1 = 1`) of the symmetric walk `p = 1 / 2`.
- `Papers.arxiv_2301_00283.limsup_biasedChain_secondJacobiEig_lt_one_iff`: exact spectral-gap
  characterization `limsup_{n→∞} λ_1 < 1 ↔ p ≠ 1 / 2` for `p ∈ (0, 1)`.
- `Papers.arxiv_2301_00283.tendstoInDistribution_biasedChain_ctqw_uniform`,
  `Papers.arxiv_2301_00283.tendstoInDistribution_biasedChain_dtqw_uniform`: weak convergence of
  `X̄_n^C / n` and `X̄_n^D / n` to `TauCeti.Probability.uniformMeasure 0 1` for `1 / 2 < p < 1`.
- `Papers.arxiv_2301_00283.exists_joint_scalingLimit_witness`: bundled non-degenerate joint
  inhabitation of the hypotheses of `tendstoInDistribution_dtqw_of_ctqw`.

## Source correspondence

- `main.tex`: Section 1 (line 136) and Section 4
  (, lines 671–673).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00283

open BirthDeathChain Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

section BiasedChainSpectrum

private theorem sin_nat_pi_sub (m : ℕ) (α : ℝ) :
    Real.sin ((m : ℝ) * Real.pi - α) =
      -(if m % 2 = 0 then (1 : ℝ) else -1) * Real.sin α := by
  induction m with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * Real.pi - α = ((k : ℝ) * Real.pi - α) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

private theorem cos_nat_pi_sub (m : ℕ) (α : ℝ) :
    Real.cos ((m : ℝ) * Real.pi - α) =
      (if m % 2 = 0 then (1 : ℝ) else -1) * Real.cos α := by
  induction m with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * Real.pi - α = ((k : ℝ) * Real.pi - α) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

private theorem sin_two_nat_pi_sub (m : ℕ) (α : ℝ) :
    Real.sin (2 * (m : ℝ) * Real.pi - α) = -Real.sin α := by
  have heq : 2 * (m : ℝ) * Real.pi - α = ((2 * m : ℕ) : ℝ) * Real.pi - α := by
    push_cast; ring
  rw [heq, sin_nat_pi_sub (2 * m) α]
  simp

private theorem cos_two_nat_pi_sub (m : ℕ) (α : ℝ) :
    Real.cos (2 * (m : ℝ) * Real.pi - α) = Real.cos α := by
  have heq : 2 * (m : ℝ) * Real.pi - α = ((2 * m : ℕ) : ℝ) * Real.pi - α := by
    push_cast; ring
  rw [heq, cos_nat_pi_sub (2 * m) α]
  simp

private noncomputable def biasedStandingWave (n : ℕ) (p : ℝ) (ℓ j : Fin (n + 1)) : ℝ :=
  let θ : ℝ := (ℓ : ℝ) * Real.pi / (n : ℝ)
  if (j : ℕ) = 0 then
    Real.sqrt p * Real.sin θ
  else if (j : ℕ) = n then
    (if (ℓ : ℕ) % 2 = 0 then 1 else -1) * Real.sqrt (1 - p) * Real.sin θ
  else
    (2 * p - 1) * Real.cos θ * Real.sin ((j : ℝ) * θ) + Real.sin θ * Real.cos ((j : ℝ) * θ)

private theorem biasedStandingWave_zero (n : ℕ) (p : ℝ) (ℓ : Fin (n + 1)) :
    biasedStandingWave n p ℓ 0 = Real.sqrt p * Real.sin ((ℓ : ℝ) * Real.pi / (n : ℝ)) := by
  simp [biasedStandingWave]

private theorem biasedStandingWave_last {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (ℓ : Fin (n + 1)) :
    biasedStandingWave n p ℓ (Fin.last n) =
      (if (ℓ : ℕ) % 2 = 0 then 1 else -1) * Real.sqrt (1 - p) *
        Real.sin ((ℓ : ℝ) * Real.pi / (n : ℝ)) := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [biasedStandingWave, hne]

private theorem biasedStandingWave_interior {n : ℕ} (p : ℝ) (ℓ : Fin (n + 1))
    {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    biasedStandingWave n p ℓ j =
      (2 * p - 1) * Real.cos ((ℓ : ℝ) * Real.pi / (n : ℝ)) *
          Real.sin ((j : ℝ) * ((ℓ : ℝ) * Real.pi / (n : ℝ))) +
        Real.sin ((ℓ : ℝ) * Real.pi / (n : ℝ)) *
          Real.cos ((j : ℝ) * ((ℓ : ℝ) * Real.pi / (n : ℝ))) := by
  have h0 : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj0
  have hn' : (j : ℕ) ≠ n := Nat.ne_of_lt hjn
  simp [biasedStandingWave, h0, hn']

private theorem jacobiMatrix_mulVec_biasedStandingWave {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    let B := biasedChain n (by omega) p hp0 hp1
    let θ := (ℓ : ℝ) * Real.pi / (n : ℝ)
    B.jacobiMatrix *ᵥ biasedStandingWave n p ℓ =
      (2 * Real.sqrt (p * (1 - p)) * Real.cos θ) • biasedStandingWave n p ℓ := by
  intro B θ
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hsqrt_pq : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) :=
    Real.sqrt_mul hp0.le (1 - p)
  ext j
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    let k1 : Fin (n + 1) := ⟨1, by omega⟩
    rw [mulVec, dotProduct, Finset.sum_eq_single k1]
    · have hk1_pos : 0 < (k1 : ℕ) := Nat.zero_lt_one
      have hk1_lt : (k1 : ℕ) < n := hn
      have hk1_eq : (0 : ℕ) + 1 = (k1 : ℕ) := rfl
      rw [B.jacobiMatrix_apply]
      simp only [Fin.val_zero, hk1_eq, ↓reduceIte]
      rw [B.right_zero, one_mul,
        biasedChain_pL_interior n hn1 p hp0 hp1 hk1_pos hk1_lt,
        biasedStandingWave_interior p ℓ hk1_pos hk1_lt, biasedStandingWave_zero]
      simp only [k1, Nat.cast_one, one_mul]
      rw [hsqrt_pq]
      calc Real.sqrt (1 - p) *
            ((2 * p - 1) * Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ)
          = 2 * p * Real.sqrt (1 - p) * Real.cos θ * Real.sin θ := by ring
        _ = 2 * (Real.sqrt p * Real.sqrt p) * Real.sqrt (1 - p) * Real.cos θ * Real.sin θ := by
            rw [Real.mul_self_sqrt hp0.le]
        _ = 2 * (Real.sqrt p * Real.sqrt (1 - p)) * Real.cos θ * (Real.sqrt p * Real.sin θ) := by
            ring
    · intro k _ hk
      have h1 : ¬ ((0 : ℕ) + 1 = (k : ℕ)) := fun h ↦ hk (Fin.ext h.symm)
      have h2 : ¬ ((k : ℕ) + 1 = 0) := by omega
      rw [B.jacobiMatrix_apply]
      simp only [Fin.val_zero, h1, h2, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · by_cases hjn : (j : ℕ) = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      let km : Fin (n + 1) := ⟨n - 1, by omega⟩
      have hkm_pos : 0 < (km : ℕ) := by simp only [km]; omega
      have hkm_lt : (km : ℕ) < n := by simp only [km]; omega
      rw [mulVec, dotProduct, Finset.sum_eq_single km]
      · have h1 : ¬ ((Fin.last n : ℕ) + 1 = (km : ℕ)) := by
          simp only [km, Fin.val_last]; omega
        have h2 : (km : ℕ) + 1 = (Fin.last n : ℕ) := by simp only [km, Fin.val_last]; omega
        rw [B.jacobiMatrix_apply]
        simp only [h1, h2, ↓reduceIte]
        rw [B.left_last, mul_one,
          biasedChain_pR_interior n hn1 p hp0 hp1 hkm_pos hkm_lt,
          biasedStandingWave_interior p ℓ hkm_pos hkm_lt, biasedStandingWave_last hn1]
        have harg : ((km : ℕ) : ℝ) * θ = (ℓ : ℝ) * Real.pi - θ := by
          simp only [km, θ, Nat.cast_sub hn1, Nat.cast_one]
          field_simp [hn_ne]
        rw [harg, sin_nat_pi_sub (ℓ : ℕ) θ, cos_nat_pi_sub (ℓ : ℕ) θ, hsqrt_pq]
        calc Real.sqrt p *
              ((2 * p - 1) * Real.cos θ *
                  (-(if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) * Real.sin θ) +
                Real.sin θ * ((if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) * Real.cos θ))
            = 2 * (1 - p) * Real.sqrt p * Real.cos θ *
                (if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) * Real.sin θ := by ring
          _ = 2 * (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * Real.sqrt p * Real.cos θ *
                (if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) * Real.sin θ := by
              rw [Real.mul_self_sqrt hq0]
          _ = 2 * (Real.sqrt p * Real.sqrt (1 - p)) * Real.cos θ *
                ((if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
                  Real.sqrt (1 - p) * Real.sin θ) := by ring
      · intro k _ hk
        have h1 : ¬ ((Fin.last n : ℕ) + 1 = (k : ℕ)) := by
          have := k.isLt; simp only [Fin.val_last]; omega
        have h2 : ¬ ((k : ℕ) + 1 = (Fin.last n : ℕ)) := fun h ↦ hk (Fin.ext (by
          simp only [Fin.val_last] at h; simp only [km]; omega))
        rw [B.jacobiMatrix_apply]
        simp only [h1, h2, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
      have hj_lt : (j : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      let jm : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
      let jp : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hne_mp : jm ≠ jp := fun h ↦ by
        have := congrArg Fin.val h; simp only [jm, jp] at this; omega
      have hsum : (B.jacobiMatrix *ᵥ biasedStandingWave n p ℓ) j =
          B.jacobiMatrix j jm * biasedStandingWave n p ℓ jm +
            B.jacobiMatrix j jp * biasedStandingWave n p ℓ jp := by
        rw [mulVec, dotProduct,
          ← Finset.sum_erase_add (s := Finset.univ) (a := jp) _ (Finset.mem_univ _),
          ← Finset.sum_erase_add (s := Finset.univ.erase jp) (a := jm) _
            (Finset.mem_erase.mpr ⟨hne_mp, Finset.mem_univ _⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase jp).erase jm,
            B.jacobiMatrix j k * biasedStandingWave n p ℓ k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          have hk1 : ¬ ((j : ℕ) + 1 = (k : ℕ)) := fun h ↦ hk.2.1 (Fin.ext (by simp [jp, h]))
          have hk2 : ¬ ((k : ℕ) + 1 = (j : ℕ)) := fun h ↦ hk.1 (Fin.ext (by simp [jm]; omega))
          rw [B.jacobiMatrix_apply]
          simp only [hk1, hk2, ↓reduceIte, zero_mul]
        rw [hrest, zero_add, add_comm]
      have hJm : B.jacobiMatrix j jm = Real.sqrt (B.pR jm * B.pL j) := by
        have h1 : ¬ ((j : ℕ) + 1 = (jm : ℕ)) := by simp only [jm]; omega
        have h2 : (jm : ℕ) + 1 = (j : ℕ) := by simp only [jm]; omega
        rw [B.jacobiMatrix_apply]
        simp only [h1, h2, ↓reduceIte]
      have hJp : B.jacobiMatrix j jp = Real.sqrt (B.pR j * B.pL jp) := by
        have h1 : (j : ℕ) + 1 = (jp : ℕ) := by simp [jp]
        rw [B.jacobiMatrix_apply]
        simp only [h1, ↓reduceIte]
      rw [hsum, hJm, hJp,
        biasedChain_pL_interior n hn1 p hp0 hp1 hj_pos hj_lt,
        biasedChain_pR_interior n hn1 p hp0 hp1 hj_pos hj_lt,
        biasedStandingWave_interior p ℓ hj_pos hj_lt]
      by_cases hj1 : (j : ℕ) = 1
      · have hjm0 : jm = 0 := Fin.ext (by simp [jm, hj1])
        rw [hjm0, B.right_zero, one_mul, biasedStandingWave_zero]
        by_cases hn2 : n = 2
        · have hjp_last : jp = Fin.last n := Fin.ext (by simp [jp, hj1, hn2])
          have hℓ1 : (ℓ : ℕ) = 1 := by omega
          have hθ : θ = Real.pi / 2 := by simp [θ, hℓ1, hn2]
          rw [hjp_last, B.left_last, mul_one, biasedStandingWave_last hn1]
          simp only [hℓ1, hj1, hθ, Nat.cast_one, one_mul, Nat.one_mod, one_ne_zero,
            ↓reduceIte, Real.cos_pi_div_two]
          ring
        · have hjp_pos : 0 < (jp : ℕ) := by simp [jp]
          have hjp_lt : (jp : ℕ) < n := by simp only [jp]; omega
          rw [biasedChain_pL_interior n hn1 p hp0 hp1 hjp_pos hjp_lt,
            biasedStandingWave_interior p ℓ hjp_pos hjp_lt, hsqrt_pq]
          have hjp_val : ((jp : ℕ) : ℝ) * θ = θ + θ := by
            simp only [jp, hj1]; push_cast; ring
          have hj_val : ((j : ℕ) : ℝ) * θ = θ := by simp [hj1]
          have hsin2 : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
            rw [← sq]; linarith [Real.sin_sq_add_cos_sq θ]
          rw [hjp_val, hj_val, Real.sin_add, Real.cos_add]
          calc Real.sqrt (1 - p) * (Real.sqrt p * Real.sin θ) +
                Real.sqrt p * Real.sqrt (1 - p) *
                  ((2 * p - 1) * Real.cos θ *
                      (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) +
                    Real.sin θ * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))
              = Real.sqrt (1 - p) * (Real.sqrt p * Real.sin θ) +
                  Real.sqrt p * Real.sqrt (1 - p) *
                    ((2 * p - 1) * Real.cos θ *
                        (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) +
                      Real.sin θ * (Real.cos θ * Real.cos θ - (1 - Real.cos θ ^ 2))) := by
                rw [hsin2]
            _ = 2 * (Real.sqrt p * Real.sqrt (1 - p)) * Real.cos θ *
                  ((2 * p - 1) * Real.cos θ * Real.sin θ +
                    Real.sin θ * Real.cos θ) := by ring
      · have hjm_pos : 0 < (jm : ℕ) := by simp only [jm]; omega
        have hjm_lt : (jm : ℕ) < n := by simp only [jm]; omega
        rw [biasedChain_pR_interior n hn1 p hp0 hp1 hjm_pos hjm_lt,
          biasedStandingWave_interior p ℓ hjm_pos hjm_lt]
        have hjm_val : ((jm : ℕ) : ℝ) * θ = (j : ℝ) * θ - θ := by
          simp only [jm, Nat.cast_sub hj_pos, Nat.cast_one]; ring
        by_cases hjn1 : (j : ℕ) = n - 1
        · have hjp_last : jp = Fin.last n := Fin.ext (by simp only [jp, Fin.val_last]; omega)
          rw [hjp_last, B.left_last, mul_one, biasedStandingWave_last hn1, hsqrt_pq]
          have hj_arg : (j : ℝ) * θ = (ℓ : ℝ) * Real.pi - θ := by
            rw [hjn1, Nat.cast_sub hn1, Nat.cast_one]
            simp only [θ]; field_simp [hn_ne]
          have hsin2 : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
            rw [← sq]; linarith [Real.sin_sq_add_cos_sq θ]
          rw [hjm_val, hj_arg, show (ℓ : ℝ) * Real.pi - θ - θ = (ℓ : ℝ) * Real.pi - (θ + θ) by ring,
            sin_nat_pi_sub (ℓ : ℕ) θ, cos_nat_pi_sub (ℓ : ℕ) θ,
            sin_nat_pi_sub (ℓ : ℕ) (θ + θ), cos_nat_pi_sub (ℓ : ℕ) (θ + θ),
            Real.sin_add, Real.cos_add]
          set s : ℝ := if (ℓ : ℕ) % 2 = 0 then 1 else -1
          calc Real.sqrt p * Real.sqrt (1 - p) *
                ((2 * p - 1) * Real.cos θ *
                    (-s * (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ)) +
                  Real.sin θ * (s * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))) +
                Real.sqrt p * (s * Real.sqrt (1 - p) * Real.sin θ)
              = Real.sqrt p * Real.sqrt (1 - p) *
                  ((2 * p - 1) * Real.cos θ *
                      (-s * (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ)) +
                    Real.sin θ * (s * (Real.cos θ * Real.cos θ - (1 - Real.cos θ ^ 2)))) +
                  Real.sqrt p * (s * Real.sqrt (1 - p) * Real.sin θ) := by
                rw [hsin2]
            _ = 2 * (Real.sqrt p * Real.sqrt (1 - p)) * Real.cos θ *
                  ((2 * p - 1) * Real.cos θ * (-s * Real.sin θ) +
                    Real.sin θ * (s * Real.cos θ)) := by ring
        · have hjp_pos : 0 < (jp : ℕ) := by simp [jp]
          have hjp_lt : (jp : ℕ) < n := by simp only [jp]; omega
          rw [biasedChain_pL_interior n hn1 p hp0 hp1 hjp_pos hjp_lt,
            biasedStandingWave_interior p ℓ hjp_pos hjp_lt]
          have hjp_val : ((jp : ℕ) : ℝ) * θ = (j : ℝ) * θ + θ := by
            simp only [jp]; push_cast; ring
          rw [hjm_val, hjp_val, Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
          ring

private theorem exists_jacobiEig_of_mulVec {n : ℕ} (B : BirthDeathChain n)
    {u : Fin (n + 1) → ℝ} {μ : ℝ} (hu_ne : u ≠ 0)
    (hJu : B.jacobiMatrix *ᵥ u = μ • u) :
    ∃ m : Fin (n + 1), B.jacobiEig m = μ ∧
      (∑ k : Fin (n + 1), u k ^ 2) > 0 ∧
      ∀ j : Fin (n + 1), B.jacobiEigVec m j ^ 2 = u j ^ 2 / ∑ k : Fin (n + 1), u k ^ 2 := by
  let uLp : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 u
  have huLp_ne : uLp ≠ 0 := by
    intro h0
    apply hu_ne
    ext k
    exact congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x k) h0
  have hnorm_pos : 0 < ∑ k : Fin (n + 1), u k ^ 2 := by
    have hpos : 0 < ‖uLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huLp_ne)
    rw [EuclideanSpace.norm_sq_eq] at hpos
    simpa only [uLp, Real.norm_eq_abs, sq_abs] using hpos
  have hJuLp : B.jacobiMatrix.toEuclideanLin uLp = μ • uLp := by
    ext k
    have hk := congr_fun hJu k
    simpa [Matrix.toLpLin_apply, uLp] using hk
  have horth : ∀ ℓ : Fin (n + 1), (B.jacobiEig ℓ - μ) * B.jacobiEigBasis.repr uLp ℓ = 0 := by
    intro ℓ
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr B.jacobiMatrix_isHermitian)
      (B.jacobiEigBasis ℓ) uLp
    rw [hJuLp, B.toEuclideanLin_jacobiEigBasis ℓ, real_inner_smul_left,
      real_inner_smul_right, ← B.jacobiEigBasis.repr_apply_apply uLp ℓ] at hsym
    linarith
  have hex : ∃ m : Fin (n + 1), B.jacobiEigBasis.repr uLp m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply huLp_ne
    apply B.jacobiEigBasis.repr.injective
    ext ℓ
    simp [hall ℓ]
  rcases hex with ⟨m, hm⟩
  have heig : B.jacobiEig m = μ :=
    sub_eq_zero.mp ((mul_eq_zero.mp (horth m)).resolve_right hm)
  have hu_eq : uLp = B.jacobiEigBasis.repr uLp m • B.jacobiEigBasis m := by
    conv_lhs => rw [← B.jacobiEigBasis.sum_repr uLp]
    refine Finset.sum_eq_single m (fun ℓ _ hℓ ↦ ?_)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
    have hne_eig : B.jacobiEig ℓ ≠ μ := by
      rw [← heig]
      exact fun h ↦ hℓ (B.jacobiEig_injective h)
    have hr0 : B.jacobiEigBasis.repr uLp ℓ = 0 :=
      (mul_eq_zero.mp (horth ℓ)).resolve_left (sub_ne_zero.mpr hne_eig)
    rw [hr0, zero_smul]
  have hrepr_sq : B.jacobiEigBasis.repr uLp m ^ 2 = ∑ k : Fin (n + 1), u k ^ 2 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2) hu_eq
    rw [EuclideanSpace.norm_sq_eq, norm_smul, mul_pow, (B.jacobiEigBasis.orthonormal.1 m),
      one_pow, mul_one, Real.norm_eq_abs, sq_abs] at h1
    simpa only [uLp, Real.norm_eq_abs, sq_abs] using h1.symm
  refine ⟨m, heig, hnorm_pos, fun j ↦ ?_⟩
  have huj := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) hu_eq
  simp only [uLp, PiLp.smul_apply, smul_eq_mul] at huj
  have hvj : B.jacobiEigBasis m j = B.jacobiEigVec m j := (B.jacobiEigVec_def m j).symm
  have hsq : u j ^ 2 = B.jacobiEigBasis.repr uLp m ^ 2 * B.jacobiEigVec m j ^ 2 := by
    calc u j ^ 2 = (B.jacobiEigBasis.repr uLp m * B.jacobiEigBasis m j) ^ 2 := by rw [← huj]
      _ = B.jacobiEigBasis.repr uLp m ^ 2 * B.jacobiEigVec m j ^ 2 := by rw [hvj, mul_pow]
  rw [hrepr_sq] at hsq
  rw [hsq, mul_div_cancel_left₀ _ hnorm_pos.ne']

private theorem two_sqrt_mul_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * Real.sqrt (p * (1 - p)) ≤ 1 := by
  have hnn_sq : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg _
  have hprod : 4 * (p * (1 - p)) ≤ 1 := by linarith
  have hnn : 0 ≤ 2 * Real.sqrt (p * (1 - p)) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsq : (2 * Real.sqrt (p * (1 - p))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0.le (by linarith))]
    linarith
  nlinarith

private theorem two_sqrt_mul_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) :
    2 * Real.sqrt (p * (1 - p)) < 1 := by
  have hne : 2 * p - 1 ≠ 0 := fun h ↦ hp_half (by linarith)
  have hpos_sq : 0 < (2 * p - 1) ^ 2 := sq_pos_of_ne_zero hne
  have hprod : 4 * (p * (1 - p)) < 1 := by linarith
  have hnn : 0 ≤ 2 * Real.sqrt (p * (1 - p)) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsq : (2 * Real.sqrt (p * (1 - p))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0.le (by linarith))]
    linarith
  nlinarith

private theorem strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, f i = i := by
  have hge : ∀ i : Fin m, i ≤ f i := hf.id_le
  have hle : ∀ i : Fin m, f i ≤ i := by
    intro i
    suffices ∀ k : ℕ, ∀ hk : k < m, (f ⟨m - 1 - k, by omega⟩ : ℕ) ≤ m - 1 - k by
      have hi := this (m - 1 - (i : ℕ)) (by omega)
      have heq : (⟨m - 1 - (m - 1 - (i : ℕ)), by omega⟩ : Fin m) = i := by
        ext; dsimp; omega
      rw [heq] at hi
      exact Fin.le_def.mpr (by omega)
    intro k
    induction k with
    | zero =>
      intro hk
      have := (f ⟨m - 1, by omega⟩).isLt
      omega
    | succ r ih =>
      intro hk
      have hr : r < m := by omega
      have hlt_idx : (⟨m - 1 - (r + 1), by omega⟩ : Fin m) < ⟨m - 1 - r, by omega⟩ := by
        rw [Fin.lt_def]; dsimp; omega
      have hflt : (f ⟨m - 1 - (r + 1), by omega⟩ : ℕ) < (f ⟨m - 1 - r, by omega⟩ : ℕ) :=
        hf hlt_idx
      have hih := ih hr
      omega
  exact fun i ↦ le_antisymm (hle i) (hge i)

private theorem biasedChain_jacobiEig_interior_full {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ {ℓ : Fin (n + 1)}, 0 < (ℓ : ℕ) → (ℓ : ℕ) < n →
      (biasedChain n (by omega) p hp0 hp1).jacobiEig ℓ =
        2 * Real.sqrt (p * (1 - p)) * Real.cos ((ℓ : ℝ) * Real.pi / (n : ℝ)) ∧
      (∑ k : Fin (n + 1), biasedStandingWave n p ℓ k ^ 2) > 0 ∧
      ∀ j : Fin (n + 1),
        (biasedChain n (by omega) p hp0 hp1).jacobiEigVec ℓ j ^ 2 =
          biasedStandingWave n p ℓ j ^ 2 /
            ∑ k : Fin (n + 1), biasedStandingWave n p ℓ k ^ 2 := by
  let B := biasedChain n (by omega) p hp0 hp1
  let μ : Fin (n + 1) → ℝ := fun k ↦
    if (k : ℕ) = 0 then 1
    else if (k : ℕ) = n then -1
    else 2 * Real.sqrt (p * (1 - p)) * Real.cos ((k : ℝ) * Real.pi / (n : ℝ))
  have h2sqrt_pos : 0 < 2 * Real.sqrt (p * (1 - p)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hp0 (by linarith)))
  have h2sqrt_le : 2 * Real.sqrt (p * (1 - p)) ≤ 1 := two_sqrt_mul_le_one hp0 hp1
  have hμ_anti : StrictAnti μ := by
    intro a b hab
    rw [Fin.lt_def] at hab
    have ha_le : (a : ℕ) ≤ n := by omega
    have hb_le : (b : ℕ) ≤ n := Nat.lt_succ_iff.mp b.isLt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [μ]
    by_cases ha0 : (a : ℕ) = 0
    · have hb0 : ¬ ((b : ℕ) = 0) := by omega
      simp only [ha0, hb0, ↓reduceIte]
      by_cases hbn : (b : ℕ) = n
      · simp only [hbn, ↓reduceIte]; norm_num
      · simp only [hbn, ↓reduceIte]
        have hb_pos : 0 < (b : ℝ) * Real.pi / (n : ℝ) := by
          have hb_gt : 0 < (b : ℕ) := Nat.pos_of_ne_zero hb0
          positivity
        have hb_le_pi : (b : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hn_pos]
          linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb_le) Real.pi_pos.le]
        have hcos_lt : Real.cos ((b : ℝ) * Real.pi / (n : ℝ)) < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hb_pos.le, hb_le_pi⟩ hb_pos
        nlinarith
    · have han : ¬ ((a : ℕ) = n) := by omega
      have hb0 : ¬ ((b : ℕ) = 0) := by omega
      simp only [ha0, han, hb0, ↓reduceIte]
      by_cases hbn : (b : ℕ) = n
      · simp only [hbn, ↓reduceIte]
        have ha_lt_n : (a : ℕ) < n := lt_of_le_of_ne ha_le han
        have ha_nn : 0 ≤ (a : ℝ) * Real.pi / (n : ℝ) := by positivity
        have ha_lt_pi : (a : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hn_pos]
          linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ha_lt_n) Real.pi_pos]
        have hcos_gt : -1 < Real.cos ((a : ℝ) * Real.pi / (n : ℝ)) := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨ha_nn, ha_lt_pi.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ ha_lt_pi
        nlinarith
      · simp only [hbn, ↓reduceIte]
        have hlt_ang : (a : ℝ) * Real.pi / (n : ℝ) < (b : ℝ) * Real.pi / (n : ℝ) := by
          apply div_lt_div_of_pos_right _ hn_pos
          exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos
        have ha_mem : (a : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]
          linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha_le) Real.pi_pos.le]
        have hb_mem : (b : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]
          linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb_le) Real.pi_pos.le]
        exact mul_lt_mul_of_pos_left
          (Real.strictAntiOn_cos ha_mem hb_mem hlt_ang) h2sqrt_pos
  have hex_int : ∀ k : Fin (n + 1), 0 < (k : ℕ) → (k : ℕ) < n →
      ∃ m : Fin (n + 1), B.jacobiEig m = μ k ∧
        (∑ j : Fin (n + 1), biasedStandingWave n p k j ^ 2) > 0 ∧
        ∀ j : Fin (n + 1),
          B.jacobiEigVec m j ^ 2 =
            biasedStandingWave n p k j ^ 2 /
              ∑ r : Fin (n + 1), biasedStandingWave n p k r ^ 2 := by
    intro k hk0 hkn
    have hsin_pos : 0 < Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
        linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkn) Real.pi_pos]
    have hu_ne : biasedStandingWave n p k ≠ 0 := by
      intro h0
      have h00 := congr_fun h0 0
      rw [biasedStandingWave_zero, Pi.zero_apply] at h00
      have hpos : 0 < Real.sqrt p * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) :=
        mul_pos (Real.sqrt_pos.mpr hp0) hsin_pos
      linarith
    have hμk : μ k = 2 * Real.sqrt (p * (1 - p)) * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
      have hk0' : ¬ ((k : ℕ) = 0) := Nat.ne_of_gt hk0
      have hkn' : ¬ ((k : ℕ) = n) := Nat.ne_of_lt hkn
      simp only [μ, hk0', hkn', ↓reduceIte]
    rw [hμk]
    exact exists_jacobiEig_of_mulVec B hu_ne
      (jacobiMatrix_mulVec_biasedStandingWave hn hp0 hp1 hk0 hkn)
  have hex_all : ∀ k : Fin (n + 1), ∃ m : Fin (n + 1), B.jacobiEig m = μ k := by
    intro k
    by_cases hk0 : (k : ℕ) = 0
    · refine ⟨0, ?_⟩
      simp only [μ, hk0, ↓reduceIte, B.jacobiEig_zero]
    · by_cases hkn : (k : ℕ) = n
      · refine ⟨Fin.last n, ?_⟩
        have hn0 : ¬ (n = 0) := by omega
        simp only [μ, hkn, hn0, ↓reduceIte, B.jacobiEig_last]
      · obtain ⟨m, hm, _, _⟩ := hex_int k (Nat.pos_of_ne_zero hk0)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn)
        exact ⟨m, hm⟩
  choose f hf using hex_all
  have hf_mono : StrictMono f := by
    intro a b hab
    have hlt : B.jacobiEig (f b) < B.jacobiEig (f a) := by
      rw [hf a, hf b]
      exact hμ_anti hab
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hlt (B.jacobiEig_antitone hnot)
  have hf_id : ∀ k : Fin (n + 1), f k = k := strictMono_fin_eq_id hf_mono
  intro ℓ hℓ0 hℓn
  obtain ⟨m, hm, hnorm, hv⟩ := hex_int ℓ hℓ0 hℓn
  have hm_eq : m = ℓ := by
    apply B.jacobiEig_injective
    rw [hm, ← hf ℓ, hf_id ℓ]
  subst m
  have hμℓ : μ ℓ = 2 * Real.sqrt (p * (1 - p)) * Real.cos ((ℓ : ℝ) * Real.pi / (n : ℝ)) := by
    have hℓ0' : ¬ ((ℓ : ℕ) = 0) := Nat.ne_of_gt hℓ0
    have hℓn' : ¬ ((ℓ : ℕ) = n) := Nat.ne_of_lt hℓn
    simp only [μ, hℓ0', hℓn', ↓reduceIte]
  rw [hμℓ] at hm
  exact ⟨hm, hnorm, hv⟩

/-- Exact closed-form interior Jacobi eigenvalues (`0 < ℓ < n`) of the space-homogeneous biased
chain `biasedChain n hn p hp0 hp1` for any `p ∈ (0, 1)`:
`λ_ℓ = 2 √(p(1 - p)) cos(ℓπ / n)`. -/
theorem biasedChain_jacobiEig_interior {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    (biasedChain n (by omega) p hp0 hp1).jacobiEig ℓ =
      2 * Real.sqrt (p * (1 - p)) * Real.cos ((ℓ : ℝ) * Real.pi / (n : ℝ)) :=
  (biasedChain_jacobiEig_interior_full hn hp0 hp1 hℓ0 hℓn).1

/-- Closed-form second-largest Jacobi eigenvalue `λ_1 = 2 √(p(1 - p)) cos(π / n)` of
`biasedChain n hn p hp0 hp1` for `n ≥ 2` and `p ∈ (0, 1)` (`main.tex` line 136). -/
theorem biasedChain_secondJacobiEig_eq {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (biasedChain n (by omega) p hp0 hp1).secondJacobiEig =
      2 * Real.sqrt (p * (1 - p)) * Real.cos (Real.pi / (n : ℝ)) := by
  rw [secondJacobiEig_def]
  have h := biasedChain_jacobiEig_interior hn hp0 hp1
    (ℓ := ⟨1, by omega⟩) (by simp) (by simp; omega)
  simpa using h

/-- For every `p ∈ (0, 1)` with `p ≠ 1 / 2`, the space-homogeneous biased chain satisfies the
Jacobi spectral gap condition `limsup_{n→∞} λ_1 < 1`. -/
theorem limsup_biasedChain_secondJacobiEig_lt_one
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) :
    Filter.limsup
      (fun n : ℕ+ ↦ (biasedChain n n.pos p hp0 hp1).secondJacobiEig) Filter.atTop < 1 := by
  rw [limsup_secondJacobiEig_lt_one_iff]
  refine ⟨2 * Real.sqrt (p * (1 - p)), two_sqrt_mul_lt_one hp0 hp1 hp_half, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ+)] with n hn2
  have hn2' : 2 ≤ (n : ℕ) := hn2
  rw [biasedChain_secondJacobiEig_eq hn2' hp0 hp1]
  exact mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.cos_le_one _)

/-- Closed-form second-largest Jacobi eigenvalue `λ_1 = cos(π / n)` for the symmetric random
walk (`p = 1 / 2`) on the path of length `n ≥ 2`. -/
theorem symmetricChain_secondJacobiEig_eq {n : ℕ} (hn : 2 ≤ n) :
    (biasedChain n (by omega) (1 / 2) (by norm_num) (by norm_num)).secondJacobiEig =
      Real.cos (Real.pi / (n : ℝ)) := by
  rw [biasedChain_secondJacobiEig_eq hn (by norm_num) (by norm_num)]
  have h : (2 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
    have hsq : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h, one_mul]

/-- The second-largest Jacobi eigenvalue `λ_1` of the symmetric random walk (`p = 1 / 2`)
converges to `1` as the path length `n → ∞`. -/
theorem tendsto_symmetricChain_secondJacobiEig :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        (biasedChain n n.pos (1 / 2) (by norm_num) (by norm_num)).secondJacobiEig)
      Filter.atTop (𝓝 1) := by
  have hcast : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⟨Nat.ceil b + 1, Nat.succ_pos _⟩, fun n hn ↦ ?_⟩
    have hn' : Nat.ceil b + 1 ≤ (n : ℕ) := hn
    have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have h2 : (Nat.ceil b : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hdiv : Filter.Tendsto (fun n : ℕ+ ↦ Real.pi / ((n : ℕ) : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hcos : Filter.Tendsto (fun n : ℕ+ ↦ Real.cos (Real.pi / ((n : ℕ) : ℝ)))
      Filter.atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hdiv
    rw [Real.cos_zero] at h
    exact h
  refine hcos.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ+)] with n hn2
  have hn2' : 2 ≤ (n : ℕ) := hn2
  exact (symmetricChain_secondJacobiEig_eq hn2').symm

/-- For the symmetric random walk (`p = 1 / 2`), the limit superior of the second-largest
Jacobi eigenvalue equals `1`. -/
theorem limsup_symmetricChain_secondJacobiEig_eq_one :
    Filter.limsup
      (fun n : ℕ+ ↦
        (biasedChain n n.pos (1 / 2) (by norm_num) (by norm_num)).secondJacobiEig)
      Filter.atTop = 1 :=
  tendsto_symmetricChain_secondJacobiEig.limsup_eq

/-- The symmetric random walk (`p = 1 / 2`) fails the Jacobi spectral gap condition
`limsup_{n→∞} λ_1 < 1`. -/
theorem not_limsup_symmetricChain_secondJacobiEig_lt_one :
    ¬ (Filter.limsup
      (fun n : ℕ+ ↦
        (biasedChain n n.pos (1 / 2) (by norm_num) (by norm_num)).secondJacobiEig)
      Filter.atTop < 1) := by
  rw [limsup_symmetricChain_secondJacobiEig_eq_one]
  exact lt_irrefl 1

/-- Among space-homogeneous biased chains with `p ∈ (0, 1)`, the Jacobi spectral gap condition
`limsup_{n→∞} λ_1 < 1` holds if and only if `p ≠ 1 / 2`. -/
theorem limsup_biasedChain_secondJacobiEig_lt_one_iff
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.limsup
      (fun n : ℕ+ ↦ (biasedChain n n.pos p hp0 hp1).secondJacobiEig) Filter.atTop < 1 ↔
      p ≠ 1 / 2 := by
  refine ⟨?_, limsup_biasedChain_secondJacobiEig_lt_one hp0 hp1⟩
  intro hlt hp_eq
  subst hp_eq
  exact not_limsup_symmetricChain_secondJacobiEig_lt_one hlt

end BiasedChainSpectrum

section BiasedChainUniformLimit

private theorem two_sin_mul_sum_Icc_cos (θ : ℝ) (k : ℕ) :
    2 * Real.sin θ * (∑ m ∈ Finset.Icc 1 k, Real.cos (2 * (m : ℝ) * θ)) =
      Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have hprod : 2 * Real.sin θ * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((2 * ((r + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (r : ℝ) + 1) * θ) := by
      have ha : (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ + θ := by ring
      have hb : (2 * (r : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private theorem two_sin_mul_sum_Icc_sin (θ : ℝ) (k : ℕ) :
    2 * Real.sin θ * (∑ m ∈ Finset.Icc 1 k, Real.sin (2 * (m : ℝ) * θ)) =
      Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have hprod : 2 * Real.sin θ * Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) =
        Real.cos ((2 * (r : ℝ) + 1) * θ) - Real.cos ((2 * ((r + 1 : ℕ) : ℝ) + 1) * θ) := by
      have ha : (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ + θ := by ring
      have hb : (2 * (r : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    linarith

private theorem biasedStandingWave_sq_interior {n : ℕ} (p : ℝ) (ℓ : Fin (n + 1))
    {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    let θ := (ℓ : ℝ) * Real.pi / (n : ℝ)
    let a := (2 * p - 1) * Real.cos θ
    let b := Real.sin θ
    biasedStandingWave n p ℓ j ^ 2 =
      (a ^ 2 + b ^ 2) / 2 +
        ((b ^ 2 - a ^ 2) / 2) * Real.cos (2 * (j : ℝ) * θ) +
        (a * b) * Real.sin (2 * (j : ℝ) * θ) := by
  intro θ a b
  rw [biasedStandingWave_interior p ℓ hj0 hjn]
  have h2 : 2 * (j : ℝ) * θ = (j : ℝ) * θ + (j : ℝ) * θ := by ring
  rw [h2, Real.cos_add, Real.sin_add]
  have hcs := Real.sin_sq_add_cos_sq ((j : ℝ) * θ)
  dsimp only [a, b]
  nlinarith [hcs]

private theorem sum_biasedStandingWave_sq {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    let θ := (ℓ : ℝ) * Real.pi / (n : ℝ)
    (∑ j : Fin (n + 1), biasedStandingWave n p ℓ j ^ 2) =
      ((n : ℝ) / 2) * ((2 * p - 1) ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  intro θ
  let a := (2 * p - 1) * Real.cos θ
  let b := Real.sin θ
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    dsimp only [θ]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hℓn) Real.pi_pos]
  have hsplit : (∑ j : Fin (n + 1), biasedStandingWave n p ℓ j ^ 2) =
      biasedStandingWave n p ℓ 0 ^ 2 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n),
          biasedStandingWave n p ℓ j ^ 2) +
        biasedStandingWave n p ℓ (Fin.last n) ^ 2 := by
    have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [← Finset.sum_erase_add (s := Finset.univ) (a := Fin.last n) _ (Finset.mem_univ _),
      ← Finset.sum_erase_add (s := Finset.univ.erase (Fin.last n)) (a := 0) _
        (Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ _⟩)]
    have hset : ((Finset.univ.erase (Fin.last n)).erase 0) =
        Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have := j.isLt
      omega
    rw [hset]
    ring
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n),
        biasedStandingWave n p ℓ j ^ 2) =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        ((a ^ 2 + b ^ 2) / 2 +
          ((b ^ 2 - a ^ 2) / 2) * Real.cos (2 * (m : ℝ) * θ) +
          (a * b) * Real.sin (2 * (m : ℝ) * θ)) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega,
        by simp; omega⟩, rfl⟩
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact biasedStandingWave_sq_interior p ℓ hj.2.1 hj.2.2
  have hcos_sum : ∑ m ∈ Finset.Icc 1 (n - 1), Real.cos (2 * (m : ℝ) * θ) = -1 := by
    have h1 := two_sin_mul_sum_Icc_cos θ (n - 1)
    have harg : (2 * ((n - 1 : ℕ) : ℝ) + 1) * θ = 2 * (ℓ : ℝ) * Real.pi - θ := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      dsimp only [θ]
      field_simp [hn_ne]
      ring
    rw [harg, sin_two_nat_pi_sub (ℓ : ℕ) θ] at h1
    have h2 :
        2 * Real.sin θ * (∑ m ∈ Finset.Icc 1 (n - 1), Real.cos (2 * (m : ℝ) * θ) + 1) = 0 := by
      linarith
    have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hsin_pos.ne')
    linarith
  have hsin_sum : ∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * (m : ℝ) * θ) = 0 := by
    have h1 := two_sin_mul_sum_Icc_sin θ (n - 1)
    have harg : (2 * ((n - 1 : ℕ) : ℝ) + 1) * θ = 2 * (ℓ : ℝ) * Real.pi - θ := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      dsimp only [θ]
      field_simp [hn_ne]
      ring
    rw [harg, cos_two_nat_pi_sub (ℓ : ℕ) θ, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hsin_pos.ne')
  rw [hsplit, hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hcos_sum, hsin_sum,
    biasedStandingWave_zero, biasedStandingWave_last hn1]
  have hs_sq : (if (ℓ : ℕ) % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  simp_rw [mul_pow]
  rw [hs_sq, one_mul, Real.sq_sqrt hp0.le,
    Real.sq_sqrt (by linarith : 0 ≤ 1 - p), Nat.cast_sub hn1, Nat.cast_one]
  dsimp only [a, b, θ]
  ring

private theorem biasedChain_piWeight_interior {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmn : m < n) →
      (biasedChain n (by omega) p hp0 hp1).piWeight ⟨m, by omega⟩ =
        (1 - p)⁻¹ * (p / (1 - p)) ^ (m - 1) := by
  let B := biasedChain n (by omega) p hp0 hp1
  have hn1 : 1 ≤ n := by omega
  have hq_ne : 1 - p ≠ 0 := by linarith
  intro m hm1 hmn
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hstep := B.piWeight_succ ⟨0, by omega⟩
      have h0 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
      have h1 : (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      have hj0 : 0 < ((⟨1, by omega⟩ : Fin (n + 1)) : ℕ) := by simp
      have hjn : ((⟨1, by omega⟩ : Fin (n + 1)) : ℕ) < n := by simp; omega
      rw [h0, h1, B.piWeight_zero, B.right_zero,
        biasedChain_pL_interior n hn1 p hp0 hp1 hj0 hjn] at hstep
      simpa [div_eq_mul_inv] using hstep
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_lt : r < n := by omega
      have hstep := B.piWeight_succ ⟨r, by omega⟩
      have hcs : (⟨r, by omega⟩ : Fin n).castSucc = ⟨r, by omega⟩ := rfl
      have hsc : (⟨r, by omega⟩ : Fin n).succ = ⟨r + 1, by omega⟩ := rfl
      have hjR0 : 0 < ((⟨r, by omega⟩ : Fin (n + 1)) : ℕ) := by simp; omega
      have hjRn : ((⟨r, by omega⟩ : Fin (n + 1)) : ℕ) < n := by simp; omega
      have hjL0 : 0 < ((⟨r + 1, by omega⟩ : Fin (n + 1)) : ℕ) := by simp
      have hjLn : ((⟨r + 1, by omega⟩ : Fin (n + 1)) : ℕ) < n := by simp; omega
      rw [hcs, hsc, ih hr1 hr_lt,
        biasedChain_pR_interior n hn1 p hp0 hp1 hjR0 hjRn,
        biasedChain_pL_interior n hn1 p hp0 hp1 hjL0 hjLn] at hstep
      have hexp : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [hstep, hexp, pow_succ]
      field_simp [hq_ne]

private theorem biasedChain_pi_zero_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (biasedChain n (by omega) p hp0 hp1).pi 0 ≤ ((1 - p) / p) ^ (n - 1) := by
  let B := biasedChain n (by omega) p hp0 hp1
  have hn1 : 1 ≤ n := by omega
  have hstep := B.piWeight_succ ⟨n - 1, by omega⟩
  have hcs : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
  have hsc : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
    ext; simp only [Fin.val_succ, Fin.val_last]; omega
  have hw_nm1 := biasedChain_piWeight_interior hn hp0 hp1 (n - 1) (by omega) (by omega)
  have hjR0 : 0 < ((⟨n - 1, by omega⟩ : Fin (n + 1)) : ℕ) := by simp; omega
  have hjRn : ((⟨n - 1, by omega⟩ : Fin (n + 1)) : ℕ) < n := by simp; omega
  rw [hcs, hsc, hw_nm1,
    biasedChain_pR_interior n hn1 p hp0 hp1 hjR0 hjRn, B.left_last, div_one] at hstep
  have hq_ne : 1 - p ≠ 0 := by linarith
  have hw_last : B.piWeight (Fin.last n) = (p / (1 - p)) ^ (n - 1) := by
    calc B.piWeight (Fin.last n)
        = (1 - p)⁻¹ * (p / (1 - p)) ^ (n - 2) * p := by simpa [Nat.sub_sub] using hstep
      _ = (p / (1 - p)) ^ (n - 2) * (p / (1 - p)) := by field_simp [hq_ne]
      _ = (p / (1 - p)) ^ (n - 1) := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hconst_ge : (p / (1 - p)) ^ (n - 1) ≤ B.piConst := by
    rw [← hw_last, B.piConst_def]
    exact Finset.single_le_sum (fun j _ ↦ (B.piWeight_pos j).le) (Finset.mem_univ _)
  have hpow_pos : 0 < (p / (1 - p)) ^ (n - 1) :=
    pow_pos (div_pos hp0 (by linarith)) _
  have hpi0 : B.pi 0 = 1 / B.piConst := by
    rw [B.pi_apply, B.piWeight_zero]
  rw [hpi0]
  calc 1 / B.piConst ≤ 1 / (p / (1 - p)) ^ (n - 1) :=
        one_div_le_one_div_of_le hpow_pos hconst_ge
    _ = ((1 - p) / p) ^ (n - 1) := by
        rw [one_div, ← inv_pow, inv_div]

private theorem abs_sub_sq_div_four_le (a b : ℝ) :
    |(b ^ 2 - a ^ 2) / 4| ≤ (a ^ 2 + b ^ 2) / 4 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

private theorem abs_mul_div_two_le (a b : ℝ) :
    |a * b / 2| ≤ (a ^ 2 + b ^ 2) / 4 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

private theorem abs_mode_partial_sum_sub {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2)
    {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n)
    {k : ℕ} (hk : k < n) :
    |(∑ j : Fin (n + 1) with j.1 ≤ k,
          (biasedChain n (by omega) p hp0 hp1).jacobiEigVec ℓ j ^ 2 *
            (biasedChain n (by omega) p hp0 hp1).jacobiEigVec ℓ 0 ^ 2) -
        ((k : ℝ) / (n : ℝ)) * (biasedChain n (by omega) p hp0 hp1).jacobiEigVec ℓ 0 ^ 2| ≤
      (2 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) *
          (biasedChain n (by omega) p hp0 hp1).jacobiEigVec ℓ 0 ^ 2 +
        4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2) := by
  set B := biasedChain n (by omega) p hp0 hp1
  set θ := (ℓ : ℝ) * Real.pi / (n : ℝ) with hθ_def
  set a := (2 * p - 1) * Real.cos θ with ha_def
  set b := Real.sin θ with hb_def
  set D := a ^ 2 + b ^ 2 with hD_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h2p1_ne : 2 * p - 1 ≠ 0 := fun h ↦ hp_half (by linarith)
  have h2p1_pos : 0 < (2 * p - 1) ^ 2 := sq_pos_of_ne_zero h2p1_ne
  have hD_ge : (2 * p - 1) ^ 2 ≤ D := by
    have hcs := Real.sin_sq_add_cos_sq θ
    have hle1 : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith
    rw [hD_def, ha_def, hb_def]
    nlinarith [sq_nonneg (Real.sin θ)]
  have hD_pos : 0 < D := lt_of_lt_of_le h2p1_pos hD_ge
  have hsin_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ_def]
      positivity
    · rw [hθ_def, div_lt_iff₀ hn_pos]
      linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hℓn) Real.pi_pos]
  have hv_all := (biasedChain_jacobiEig_interior_full hn hp0 hp1 hℓ0 hℓn).2.2
  have hnorm_eq : (∑ j : Fin (n + 1), biasedStandingWave n p ℓ j ^ 2) = ((n : ℝ) / 2) * D := by
    have hraw := sum_biasedStandingWave_sq hn hp0 hp1 hℓ0 hℓn
    dsimp only at hraw
    rw [hraw, hD_def, ha_def, hb_def, ← hθ_def]
    ring
  have hv0_eq : B.jacobiEigVec ℓ 0 ^ 2 = 2 * p * Real.sin θ ^ 2 / ((n : ℝ) * D) := by
    rw [hv_all 0, hnorm_eq, biasedStandingWave_zero, ← hθ_def, mul_pow, Real.sq_sqrt hp0.le]
    field_simp [hn_ne, hD_pos.ne']
  have hv0_le : B.jacobiEigVec ℓ 0 ^ 2 ≤ 2 * p / ((2 * p - 1) ^ 2 * (n : ℝ)) := by
    rw [hv0_eq]
    have hnum : 2 * p * Real.sin θ ^ 2 ≤ 2 * p := by
      have hsin_le : Real.sin θ ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.cos θ)]
      exact mul_le_of_le_one_right (by positivity) hsin_le
    have hden : (2 * p - 1) ^ 2 * (n : ℝ) ≤ (n : ℝ) * D := by
      rw [mul_comm (n : ℝ) D]
      exact mul_le_mul_of_nonneg_right hD_ge hn_pos.le
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsplit_j : (∑ j : Fin (n + 1) with j.1 ≤ k,
        B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) =
      B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 +
        (∑ j : Fin (n + 1) with 1 ≤ j.1 ∧ j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2) *
          B.jacobiEigVec ℓ 0 ^ 2 := by
    have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k) =
        insert 0 (Finset.univ.filter fun j : Fin (n + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_zero]
      omega
    have hnotmem : (0 : Fin (n + 1)) ∉
        Finset.univ.filter (fun j : Fin (n + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by simp
    rw [hset, Finset.sum_insert hnotmem, Finset.sum_mul]
  have hbij : (∑ j : Fin (n + 1) with 1 ≤ j.1 ∧ j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2) =
      (∑ m ∈ Finset.Icc 1 k,
        (D / 2 + ((b ^ 2 - a ^ 2) / 2) * Real.cos (2 * (m : ℝ) * θ) +
          (a * b) * Real.sin (2 * (m : ℝ) * θ))) / (((n : ℝ) / 2) * D) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Icc.mpr hj.2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hsq := biasedStandingWave_sq_interior p ℓ hj.2.1 (lt_of_le_of_lt hj.2.2 hk)
      dsimp only at hsq
      rw [hv_all j, hnorm_eq, hsq, ← hθ_def, ← ha_def, ← hb_def, ← hD_def]
  set cSum : ℝ := ∑ m ∈ Finset.Icc 1 k, Real.cos (2 * (m : ℝ) * θ) with hcSum_def
  set sSum : ℝ := ∑ m ∈ Finset.Icc 1 k, Real.sin (2 * (m : ℝ) * θ) with hsSum_def
  set S : ℝ := ((b ^ 2 - a ^ 2) / 2) * cSum + (a * b) * sSum with hS_def
  have hsum_Icc : (∑ m ∈ Finset.Icc 1 k,
        (D / 2 + ((b ^ 2 - a ^ 2) / 2) * Real.cos (2 * (m : ℝ) * θ) +
          (a * b) * Real.sin (2 * (m : ℝ) * θ))) / (((n : ℝ) / 2) * D) =
      (k : ℝ) / (n : ℝ) + S / (((n : ℝ) / 2) * D) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hcSum_def, ← hsSum_def, add_assoc, ← hS_def]
    field_simp [hn_ne, hD_pos.ne']
  have hS_sin : |S * Real.sin θ| ≤ D := by
    have hId : S * Real.sin θ =
        ((b ^ 2 - a ^ 2) / 4) * (Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ) +
          (a * b / 2) * (Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ)) := by
      have hc : cSum * Real.sin θ =
          (Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ) / 2 := by
        have h := two_sin_mul_sum_Icc_cos θ k
        rw [← hcSum_def] at h
        linarith
      have hs : sSum * Real.sin θ =
          (Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ)) / 2 := by
        have h := two_sin_mul_sum_Icc_sin θ k
        rw [← hsSum_def] at h
        linarith
      rw [hS_def, add_mul, mul_assoc, hc, mul_assoc, hs]
      ring
    have hb_sin : |Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ| ≤ 2 := by
      have h1 := Real.abs_sin_le_one ((2 * (k : ℝ) + 1) * θ)
      have h2 := Real.abs_sin_le_one θ
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hb_cos : |Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ)| ≤ 2 := by
      have h1 := Real.abs_cos_le_one θ
      have h2 := Real.abs_cos_le_one ((2 * (k : ℝ) + 1) * θ)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hba : |(b ^ 2 - a ^ 2) / 4| ≤ D / 4 := by
      rw [hD_def]
      exact abs_sub_sq_div_four_le a b
    have hab : |a * b / 2| ≤ D / 4 := by
      rw [hD_def]
      exact abs_mul_div_two_le a b
    rw [hId]
    calc |((b ^ 2 - a ^ 2) / 4) * (Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ) +
            (a * b / 2) * (Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ))|
        ≤ |((b ^ 2 - a ^ 2) / 4) * (Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ)| +
            |(a * b / 2) * (Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ))| := abs_add_le _ _
      _ = |(b ^ 2 - a ^ 2) / 4| * |Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin θ| +
            |a * b / 2| * |Real.cos θ - Real.cos ((2 * (k : ℝ) + 1) * θ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (D / 4) * 2 + (D / 4) * 2 := by gcongr
      _ = D := by ring
  have hS_term :
      |S / (((n : ℝ) / 2) * D) * B.jacobiEigVec ℓ 0 ^ 2| ≤
        4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2) := by
    have hrew : S / (((n : ℝ) / 2) * D) * B.jacobiEigVec ℓ 0 ^ 2 =
        (S * Real.sin θ) * (4 * p * Real.sin θ / ((n : ℝ) ^ 2 * D ^ 2)) := by
      rw [hv0_eq]
      field_simp [hn_ne, hD_pos.ne']
      ring
    have hfac_nn : 0 ≤ 4 * p * Real.sin θ / ((n : ℝ) ^ 2 * D ^ 2) := by positivity
    rw [hrew, abs_mul, abs_of_nonneg hfac_nn]
    calc |S * Real.sin θ| * (4 * p * Real.sin θ / ((n : ℝ) ^ 2 * D ^ 2))
        ≤ D * (4 * p * Real.sin θ / ((n : ℝ) ^ 2 * D ^ 2)) :=
          mul_le_mul_of_nonneg_right hS_sin hfac_nn
      _ = 4 * p * Real.sin θ / ((n : ℝ) ^ 2 * D) := by
          field_simp [hn_ne, hD_pos.ne']
      _ ≤ 4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
          · exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one θ)
          · rw [mul_comm ((n : ℝ) ^ 2) D]
            exact mul_le_mul_of_nonneg_right hD_ge (sq_nonneg _)
  rw [hsplit_j, hbij, hsum_Icc]
  have halg : B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 +
        ((k : ℝ) / (n : ℝ) + S / (((n : ℝ) / 2) * D)) * B.jacobiEigVec ℓ 0 ^ 2 -
        ((k : ℝ) / (n : ℝ)) * B.jacobiEigVec ℓ 0 ^ 2 =
      B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 +
        S / (((n : ℝ) / 2) * D) * B.jacobiEigVec ℓ 0 ^ 2 := by ring
  rw [halg]
  calc |B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 +
          S / (((n : ℝ) / 2) * D) * B.jacobiEigVec ℓ 0 ^ 2|
      ≤ |B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2| +
          |S / (((n : ℝ) / 2) * D) * B.jacobiEigVec ℓ 0 ^ 2| := abs_add_le _ _
    _ ≤ (2 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) * B.jacobiEigVec ℓ 0 ^ 2 +
          4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact add_le_add (mul_le_mul_of_nonneg_right hv0_le (sq_nonneg _)) hS_term

private theorem abs_biasedChain_ctqwCDF_nat_sub_div {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2)
    {k : ℕ} (hk : k < n) :
    let B := biasedChain n (by omega) p hp0 hp1
    |B.ctqwCDF k - (k : ℝ) / (n : ℝ)| ≤
      4 * B.pi 0 + 6 * p / ((2 * p - 1) ^ 2 * (n : ℝ)) := by
  intro B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2p1_pos : 0 < (2 * p - 1) ^ 2 :=
    sq_pos_of_ne_zero (fun h ↦ hp_half (by linarith))
  let intSet : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n)
  have hsplit_univ : ∀ f : Fin (n + 1) → ℝ,
      (∑ ℓ : Fin (n + 1), f ℓ) = f 0 + (∑ ℓ ∈ intSet, f ℓ) + f (Fin.last n) := by
    intro f
    have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [← Finset.sum_erase_add (s := Finset.univ) (a := Fin.last n) _ (Finset.mem_univ _),
      ← Finset.sum_erase_add (s := Finset.univ.erase (Fin.last n)) (a := 0) _
        (Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ _⟩)]
    have hset : ((Finset.univ.erase (Fin.last n)).erase 0) = intSet := by
      ext ℓ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, intSet, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have := ℓ.isLt
      omega
    rw [hset]
    ring
  have hv0_sum : (∑ ℓ ∈ intSet, B.jacobiEigVec ℓ 0 ^ 2) = 1 - 2 * B.pi 0 := by
    have h1 : ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ 0 ^ 2 = 1 := by
      simpa [sq] using B.sum_jacobiEigVec_mul 0 0
    rw [hsplit_univ, B.jacobiEigVec_zero_sq_eq_pi 0, B.jacobiEigVec_last_sq_eq_pi 0] at h1
    linarith
  have hcdf_eq : B.ctqwCDF k =
      (∑ j : Fin (n + 1) with j.1 ≤ k,
        (B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2 +
          B.jacobiEigVec (Fin.last n) j ^ 2 * B.jacobiEigVec (Fin.last n) 0 ^ 2)) +
        ∑ ℓ ∈ intSet, ∑ j : Fin (n + 1) with j.1 ≤ k,
          B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 := by
    rw [B.ctqwCDF_nat_eq_spectral_sum hk.le]
    simp_rw [hsplit_univ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := _) (t := intSet),
      add_right_comm, ← Finset.sum_add_distrib]
  let edgeTerm : ℝ := ∑ j : Fin (n + 1) with j.1 ≤ k,
    (B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2 +
      B.jacobiEigVec (Fin.last n) j ^ 2 * B.jacobiEigVec (Fin.last n) 0 ^ 2)
  have hedge_nn : 0 ≤ edgeTerm :=
    Finset.sum_nonneg fun _ _ ↦
      add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hedge_le : edgeTerm ≤ 2 * B.pi 0 := by
    have heq : edgeTerm = 2 * B.pi 0 * (∑ j : Fin (n + 1) with j.1 ≤ k, B.pi j) := by
      dsimp only [edgeTerm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [B.jacobiEigVec_zero_sq_eq_pi j, B.jacobiEigVec_zero_sq_eq_pi 0,
        B.jacobiEigVec_last_sq_eq_pi j, B.jacobiEigVec_last_sq_eq_pi 0]
      ring
    rw [heq]
    have hsub : (∑ j : Fin (n + 1) with j.1 ≤ k, B.pi j) ≤ 1 := by
      rw [← B.sum_pi_eq_one]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (B.pi_pos j).le
    nlinarith [B.pi_pos 0]
  have hk_div_le : (k : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk.le)
  have hrew_diff : B.ctqwCDF k - (k : ℝ) / (n : ℝ) =
      (edgeTerm - 2 * ((k : ℝ) / (n : ℝ)) * B.pi 0) +
        ∑ ℓ ∈ intSet,
          ((∑ j : Fin (n + 1) with j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) -
            ((k : ℝ) / (n : ℝ)) * B.jacobiEigVec ℓ 0 ^ 2) := by
    rw [hcdf_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hv0_sum]
    ring
  have h_edge_abs : |edgeTerm - 2 * ((k : ℝ) / (n : ℝ)) * B.pi 0| ≤ 4 * B.pi 0 := by
    have hk_nn : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hpi0_pos := B.pi_pos 0
    rw [abs_le]
    constructor <;> nlinarith
  have h_int_abs :
      |∑ ℓ ∈ intSet,
          ((∑ j : Fin (n + 1) with j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) -
            ((k : ℝ) / (n : ℝ)) * B.jacobiEigVec ℓ 0 ^ 2)| ≤
        6 * p / ((2 * p - 1) ^ 2 * (n : ℝ)) := by
    have hcard : (intSet.card : ℝ) ≤ (n : ℝ) := by
      have hsub : intSet ⊆ Finset.univ.erase 0 := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_gt (Fin.lt_def.mpr hℓ.2.1), Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc
      exact_mod_cast hc
    have hv0_int_le : (∑ ℓ ∈ intSet, B.jacobiEigVec ℓ 0 ^ 2) ≤ 1 := by
      linarith [B.pi_pos 0]
    calc |∑ ℓ ∈ intSet,
            ((∑ j : Fin (n + 1) with j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) -
              ((k : ℝ) / (n : ℝ)) * B.jacobiEigVec ℓ 0 ^ 2)|
        ≤ ∑ ℓ ∈ intSet,
            |(∑ j : Fin (n + 1) with j.1 ≤ k, B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) -
              ((k : ℝ) / (n : ℝ)) * B.jacobiEigVec ℓ 0 ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ intSet,
            ((2 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) * B.jacobiEigVec ℓ 0 ^ 2 +
              4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          rw [Finset.mem_filter] at hℓ
          exact abs_mode_partial_sum_sub hn hp0 hp1 hp_half hℓ.2.1 hℓ.2.2 hk
      _ = (2 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) * (∑ ℓ ∈ intSet, B.jacobiEigVec ℓ 0 ^ 2) +
            (intSet.card : ℝ) * (4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) * 1 +
            (n : ℝ) * (4 * p / ((2 * p - 1) ^ 2 * (n : ℝ) ^ 2)) := by
          gcongr
      _ = 6 * p / ((2 * p - 1) ^ 2 * (n : ℝ)) := by
          field_simp [hn_pos.ne', h2p1_pos.ne']
          ring
  rw [hrew_diff]
  exact (abs_add_le _ _).trans (add_le_add h_edge_abs h_int_abs)

/-- For `1 / 2 < p < 1`, the rescaled time-averaged CTQW position `X̄_n^C / n` on `biasedChain`
converges weakly as `n → ∞` to the uniform distribution `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem tendstoInDistribution_biasedChain_ctqw_uniform
    {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop (id : ℝ → ℝ)
      (fun n : ℕ+ ↦ (biasedChain n n.pos p (by linarith) hp1).ctqwPMF.toMeasure)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  have hp0 : 0 < p := by linarith
  have hp_ne : p ≠ 1 / 2 := by linarith
  refine MeasureTheory.TendstoInDistribution.of_tendsto_cdf
    (fun n : ℕ+ ↦ (measurable_scaledPos n).aemeasurable) measurable_id.aemeasurable fun x ↦ ?_
  rw [Measure.map_id, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
  have hsub_nat : Filter.Tendsto (Subtype.val : ℕ+ → ℕ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, by positivity⟩, fun a ha ↦ le_trans (le_max_left b 1) ha⟩
  have hinv_n : Filter.Tendsto (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hsub_nat
  by_cases hx0 : x < 0
  · have hcdf_eq :
        (if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 1 else (x - 0) / (1 - 0)) = 0 := by
      simp [hx0.le]
    rw [hcdf_eq]
    refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [(biasedChain n n.pos p hp0 hp1).cdf_map_ctqwPMF_scaledPos x,
      (biasedChain n n.pos p hp0 hp1).ctqwCDF_of_lt_zero
        (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr n.pos) hx0)]
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · have hcdf_eq :
          (if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 1 else (x - 0) / (1 - 0)) = 1 := by
        simp [show ¬ (x ≤ 0) by linarith, hx1]
      rw [hcdf_eq]
      refine tendsto_const_nhds.congr' ?_
      refine Filter.Eventually.of_forall fun n ↦ ?_
      dsimp only
      rw [(biasedChain n n.pos p hp0 hp1).cdf_map_ctqwPMF_scaledPos x,
        (biasedChain n n.pos p hp0 hp1).ctqwCDF_of_ge_nat
          (le_mul_of_one_le_right (Nat.cast_nonneg _) hx1)]
    · push Not at hx1
      have hcdf_eq :
          (if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 1 else (x - 0) / (1 - 0)) = x := by
        split_ifs <;> [linarith; linarith; ring]
      rw [hcdf_eq, ← tendsto_sub_nhds_zero_iff]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let r : ℝ := (1 - p) / p
      have hr0 : 0 ≤ r := div_nonneg (by linarith) hp0.le
      have hr1 : r < 1 := (div_lt_one hp0).mpr (by linarith)
      have hpow_zero : Filter.Tendsto (fun n : ℕ+ ↦ r ^ ((n : ℕ) - 1)) Filter.atTop (𝓝 0) := by
        have hsub1 : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℕ) - 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦
            ⟨⟨b + 1, by positivity⟩, fun a ha ↦ by
              have ha' : b + 1 ≤ (a : ℕ) := ha
              omega⟩
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hsub1
      let C : ℝ := 6 * p / (2 * p - 1) ^ 2 + 1
      have hupper_zero : Filter.Tendsto
          (fun n : ℕ+ ↦ 4 * r ^ ((n : ℕ) - 1) + C * ((1 : ℝ) / (n : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa using (hpow_zero.const_mul 4).add (hinv_n.const_mul C)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper_zero
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ+)] with n hn2
      have hn2' : 2 ≤ (n : ℕ) := hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      let B := biasedChain n n.pos p hp0 hp1
      let k : ℕ := Nat.floor ((n : ℝ) * x)
      have hk_lt : k < (n : ℕ) :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr (by nlinarith)
      rw [Real.norm_eq_abs, B.cdf_map_ctqwPMF_scaledPos x,
        B.ctqwCDF_eq_ctqwCDF_floor (mul_nonneg (Nat.cast_nonneg _) hx0)]
      have hfloor_diff : |(k : ℝ) / (n : ℝ) - x| ≤ 1 / (n : ℝ) := by
        have hle : (k : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx0)
        have hlt : (n : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * x)
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]
          have hmul : (-(1 / (n : ℝ)) + x) * (n : ℝ) = -1 + (n : ℝ) * x := by
            field_simp [hn_pos.ne']
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
          have hmul : (1 / (n : ℝ) + x) * (n : ℝ) = 1 + (n : ℝ) * x := by
            field_simp [hn_pos.ne']
          linarith
      have hcdf_diff := abs_biasedChain_ctqwCDF_nat_sub_div hn2' hp0 hp1 hp_ne hk_lt
      have hpi0 := biasedChain_pi_zero_le hn2' hp0 hp1
      calc |B.ctqwCDF (k : ℝ) - x|
          = |(B.ctqwCDF (k : ℝ) - (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ) - x)| := by ring_nf
        _ ≤ |B.ctqwCDF (k : ℝ) - (k : ℝ) / (n : ℝ)| + |(k : ℝ) / (n : ℝ) - x| := abs_add_le _ _
        _ ≤ (4 * B.pi 0 + 6 * p / ((2 * p - 1) ^ 2 * (n : ℝ))) + 1 / (n : ℝ) :=
            add_le_add hcdf_diff hfloor_diff
        _ ≤ 4 * r ^ ((n : ℕ) - 1) + C * ((1 : ℝ) / (n : ℝ)) := by
            have hC : 6 * p / ((2 * p - 1) ^ 2 * (n : ℝ)) + 1 / (n : ℝ) =
                C * ((1 : ℝ) / (n : ℝ)) := by
              dsimp only [C]
              field_simp [hn_pos.ne']
            linarith

/-- Corollary of Theorem 4.1: for `1 / 2 < p < 1`, the rescaled
time-averaged Szegedy walk position `X̄_n^D / n` on `biasedChain` also converges weakly as `n → ∞`
to the uniform distribution `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem tendstoInDistribution_biasedChain_dtqw_uniform
    {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop (id : ℝ → ℝ)
      (fun n : ℕ+ ↦ (biasedChain n n.pos p (by linarith) hp1).dtqwPMF.toMeasure)
      (TauCeti.Probability.uniformMeasure 0 1) :=
  tendstoInDistribution_dtqw_of_ctqw
    (fun n : ℕ+ ↦ biasedChain n n.pos p (by linarith) hp1) id
    (limsup_biasedChain_secondJacobiEig_lt_one (by linarith) hp1 (by linarith))
    (tendstoInDistribution_biasedChain_ctqw_uniform hp_half hp1)

/-- Concrete non-degenerate joint inhabitation of the hypotheses and conclusion of Theorem 4.1
(`tendstoInDistribution_dtqw_of_ctqw`): exhibits a sequence of genuine `BirthDeathChain`s
(`biasedChain` with `p = 3 / 4`) and the non-constant continuous limiting law
`TauCeti.Probability.uniformMeasure 0 1` (taking interior CDF value `1 / 2` at `x = 1 / 2`)
satisfying both the spectral gap condition and weak convergence of `X̄_n^C / n` and
`X̄_n^D / n`. -/
theorem exists_joint_scalingLimit_witness :
    ∃ (B : (n : ℕ+) → BirthDeathChain n) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (Xbar : ℝ → ℝ),
      ProbabilityTheory.cdf (μ.map Xbar) (1 / 2) = 1 / 2 ∧
      Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1 ∧
      MeasureTheory.TendstoInDistribution
        (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
        (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ ∧
      MeasureTheory.TendstoInDistribution
        (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
        (fun n : ℕ+ ↦ (B n).dtqwPMF.toMeasure) μ := by
  refine ⟨fun n : ℕ+ ↦ biasedChain n n.pos (3 / 4) (by norm_num) (by norm_num),
    TauCeti.Probability.uniformMeasure 0 1, inferInstance, id, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_id, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    norm_num
  · exact limsup_biasedChain_secondJacobiEig_lt_one (by norm_num) (by norm_num) (by norm_num)
  · exact tendstoInDistribution_biasedChain_ctqw_uniform (by norm_num) (by norm_num)
  · exact tendstoInDistribution_biasedChain_dtqw_uniform (by norm_num) (by norm_num)

end BiasedChainUniformLimit

end Papers.arxiv_2301_00283
