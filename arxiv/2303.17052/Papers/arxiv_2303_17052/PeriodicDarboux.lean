module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in
   the Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2303_17052.DarbouxTransform
public import Papers.arxiv_2303_17052.DispersionAndRoots
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.StandingWaves
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# One-Fold Darboux Transformation with Periodic Eigenfunctions

Formalizes Remarks `\ref{remark-dn}` and `\ref{remark-cn}` of Jinbing Chen and
Dmitry E. Pelinovsky, *"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik
equation"* (`arXiv:2303.17052v1`, `ALwaves.tex`):

* Canonical periodic Lax-pair eigenfunctions `dnoidalPeriodicEigen` and `cnoidalPeriodicEigen`
  built from the static separated eigenfunctions at the band-endpoint roots, together with their
  Lax-pair solution and global nonvanishing proofs.
* General real standing-wave simplification `darbouxPotential_real_standingWave` yielding
  $\hat{U}_n = -\sigma_1 \sqrt{F_1} / U_n$ at all sites $n \in \mathbb{Z}$.
* Half-period translation of the dnoidal standing wave (`darbouxPotentialSeq_dnoidalRoot1` with
  no sign flip at $\lambda_1, \sigma_1 = -1$, and `darbouxPotentialSeq_dnoidalRoot2` with sign
  flip $-1$ at $\lambda_2, \sigma_1 = +1$).
* Quarter-period translation of the cnoidal standing wave up to a unit-modulus complex phase
  factor (`darbouxPotential_cnoidal_rational`, `darbouxPotentialSeq_cnoidal_eq_jacobiSn_div_dn`,
  `darbouxPotentialSeq_cnoidal`, `norm_cnoidalPeriodicDarboux_phase`), valid at every site
  $n \in \mathbb{Z}$ including zeros of $\mathrm{cn}(\alpha n; k)$.
* Ablowitz--Ladik solution invariance for both transformed standing waves
  (`isAblowitzLadikSolution_dnoidalPeriodicDarboux`,
  `isAblowitzLadikSolution_cnoidalPeriodicDarboux`).

## Main declarations

* `Papers.arxiv_2303_17052.darbouxPotentialSeq_standingWave_separated`: factorization of the
  standing-wave time phase out of `darbouxPotentialSeq`.
* `Papers.arxiv_2303_17052.dnoidalPeriodicEigen`,
  `Papers.arxiv_2303_17052.cnoidalPeriodicEigen`: canonical periodic Lax-pair eigenfunctions.
* `Papers.arxiv_2303_17052.isLaxPairSolution_dnoidalPeriodicEigen`,
  `Papers.arxiv_2303_17052.isLaxPairSolution_cnoidalPeriodicEigen`,
  `Papers.arxiv_2303_17052.dnoidalPeriodicEigen_ne_zero`,
  `Papers.arxiv_2303_17052.cnoidalPeriodicEigen_ne_zero`: Lax-pair and nonvanishing properties.
* `Papers.arxiv_2303_17052.darbouxPotential_real_standingWave`,
  `Papers.arxiv_2303_17052.darbouxPotential_dnoidal`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_dnoidalRoot1`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_dnoidalRoot2`: Remark `\ref{remark-dn}`.
* `Papers.arxiv_2303_17052.darbouxPotential_cnoidal_rational`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_cnoidal_eq_jacobiSn_div_dn`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_cnoidal`,
  `Papers.arxiv_2303_17052.norm_cnoidalPeriodicDarboux_phase`: Remark `\ref{remark-cn}`.
* `Papers.arxiv_2303_17052.isAblowitzLadikSolution_dnoidalPeriodicDarboux`,
  `Papers.arxiv_2303_17052.isAblowitzLadikSolution_cnoidalPeriodicDarboux`: Ablowitz--Ladik
  solution invariance.

## Source correspondence

* `ALwaves.tex` Section 6, Remarks `\ref{remark-dn}` and `\ref{remark-cn}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real TauCeti.Real

/-! ### Standing-wave factorization and canonical periodic eigenfunctions -/

/-- For any standing wave and static separated Lax eigenfunction, the one-fold Darboux
transformation factors out the standing-wave time phase $e^{2i\omega t}$. -/
theorem darbouxPotentialSeq_standingWave_separated (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ)
    (P Q : ℤ → ℂ) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq (standingWave U ω) lam1
        (separatedAnsatz ω (fun _ ↦ P) (fun _ ↦ Q)) t n =
      darbouxPotential (U n) lam1 (P n) (Q n) * exp (2 * I * (ω : ℂ) * (t : ℂ)) := by
  rw [darbouxPotentialSeq_apply, darbouxPotential_def, darbouxPotential_def, standingWave_def,
    separatedAnsatz_zero, separatedAnsatz_one]
  have he1 : normSq (exp (I * (ω : ℂ) * (t : ℂ))) = 1 := by
    rw [show I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
      normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have he2 : normSq (exp (-I * (ω : ℂ) * (t : ℂ))) = 1 := by
    rw [show -I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
      normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have heprod : exp (I * (ω : ℂ) * (t : ℂ)) * starRingEnd ℂ (exp (-I * (ω : ℂ) * (t : ℂ))) =
      exp (2 * I * (ω : ℂ) * (t : ℂ)) := by
    rw [← exp_conj, map_mul, map_mul, map_neg, conj_I, conj_ofReal, conj_ofReal, ← Complex.exp_add]
    congr 1
    ring
  rw [normSq_mul, normSq_mul, he1, he2, mul_one, mul_one, map_mul]
  linear_combination
    (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) /
      (starRingEnd ℂ lam1 ^ 2 *
        ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) * heprod

/-- Canonical periodic Lax-pair eigenfunction on the dnoidal standing-wave background at a real
band-endpoint root $r$ with sign branch $\sigma_1 \in \{+1, -1\}$. -/
noncomputable def dnoidalPeriodicEigen (α k r : ℝ) (σ1 : ℤ) : ℝ → ℤ → Fin 2 → ℂ :=
  separatedAnsatz (dnoidalFreq α k)
    (fun _ ↦ canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1)
    (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1)

theorem dnoidalPeriodicEigen_def (α k r : ℝ) (σ1 : ℤ) :
    dnoidalPeriodicEigen α k r σ1 =
      separatedAnsatz (dnoidalFreq α k)
        (fun _ ↦ canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
          (r : ℂ) σ1)
        (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
          (r : ℂ) σ1) := by
  rfl

@[simp]
theorem dnoidalPeriodicEigen_apply (α k r : ℝ) (σ1 : ℤ) (t : ℝ) (n : ℤ) :
    dnoidalPeriodicEigen α k r σ1 t n =
      separatedAnsatz (dnoidalFreq α k)
        (fun _ ↦ canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
          (r : ℂ) σ1)
        (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
          (r : ℂ) σ1) t n := by
  rfl

/-- Canonical periodic Lax-pair eigenfunction on the cnoidal standing-wave background at the
complex band-endpoint root $\lambda_1$ with branch $\sigma_1 = +1$. -/
noncomputable def cnoidalPeriodicEigen (α k : ℝ) : ℝ → ℤ → Fin 2 → ℂ :=
  separatedAnsatz (cnoidalFreq α k)
    (fun _ ↦ canonicalStaticEigenP (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
      (cnoidalRoot α k) 1)
    (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
      (cnoidalRoot α k) 1)

theorem cnoidalPeriodicEigen_def (α k : ℝ) :
    cnoidalPeriodicEigen α k =
      separatedAnsatz (cnoidalFreq α k)
        (fun _ ↦ canonicalStaticEigenP (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
          (cnoidalRoot α k) 1)
        (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
          (cnoidalRoot α k) 1) := by
  rfl

@[simp]
theorem cnoidalPeriodicEigen_apply (α k : ℝ) (t : ℝ) (n : ℤ) :
    cnoidalPeriodicEigen α k t n =
      separatedAnsatz (cnoidalFreq α k)
        (fun _ ↦ canonicalStaticEigenP (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
          (cnoidalRoot α k) 1)
        (fun _ ↦ canonicalStaticEigenQ (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k)
          (cnoidalRoot α k) 1) t n := by
  rfl

private theorem separatedAnsatz_ne_zero_of_normSq_pos {ω : ℝ} {P Q : ℤ → ℂ} {t : ℝ} {n : ℤ}
    (hpos : 0 < normSq (P n) + normSq (Q n)) :
    separatedAnsatz ω (fun _ ↦ P) (fun _ ↦ Q) t n ≠ 0 := by
  intro hz
  have h0 : P n = 0 := by
    have h := congrFun hz 0
    simp only [separatedAnsatz_zero, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
      or_false] at h
    exact h
  have h1 : Q n = 0 := by
    have h := congrFun hz 1
    simp only [separatedAnsatz_one, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
      or_false] at h
    exact h
  simp only [h0, h1, map_zero, add_zero, lt_self_iff_false] at hpos

/-- The canonical periodic eigenfunction at `dnoidalRoot1` ($\sigma_1 = -1$) solves the
non-standard Lax pair on the dnoidal standing-wave background. -/
theorem isLaxPairSolution_dnoidalPeriodicEigen_root1 {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    IsLaxPairSolution
      (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
      (dnoidalRoot1 α k : ℂ)
      (dnoidalPeriodicEigen α k (dnoidalRoot1 α k) (-1)) := by
  rw [dnoidalPeriodicEigen_def, isLaxPairSolution_standingWave_iff,
    isSeparatedLaxSolution_const_iff]
  obtain ⟨hr1_pos, _, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  exact (canonicalStaticEigen_spec (isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK)
    (conservedF0_dnoidal α k 0) (ofReal_ne_zero.2 hr1_pos.ne') (Or.inr rfl)
    (dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK)).1

/-- The canonical periodic eigenfunction at `dnoidalRoot2` ($\sigma_1 = +1$) solves the
non-standard Lax pair on the dnoidal standing-wave background. -/
theorem isLaxPairSolution_dnoidalPeriodicEigen_root2 {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    IsLaxPairSolution
      (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
      (dnoidalRoot2 α k : ℂ)
      (dnoidalPeriodicEigen α k (dnoidalRoot2 α k) 1) := by
  rw [dnoidalPeriodicEigen_def, isLaxPairSolution_standingWave_iff,
    isSeparatedLaxSolution_const_iff]
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  exact (canonicalStaticEigen_spec (isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK)
    (conservedF0_dnoidal α k 0) (ofReal_ne_zero.2 (hr1_pos.trans hr1_lt_r2).ne') (Or.inl rfl)
    (dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK)).1

/-- Unified Lax-pair verification for `dnoidalPeriodicEigen` at both band-endpoint branches
$(\lambda_1, -1)$ and $(\lambda_2, +1)$. -/
theorem isLaxPairSolution_dnoidalPeriodicEigen {α k r : ℝ} {σ1 : ℤ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k)
    (hbranch : (r = dnoidalRoot1 α k ∧ σ1 = -1) ∨ (r = dnoidalRoot2 α k ∧ σ1 = 1)) :
    IsLaxPairSolution
      (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
      (r : ℂ) (dnoidalPeriodicEigen α k r σ1) := by
  rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isLaxPairSolution_dnoidalPeriodicEigen_root1 hk0 hk1 hα0 hαK
  · exact isLaxPairSolution_dnoidalPeriodicEigen_root2 hk0 hk1 hα0 hαK

/-- Everywhere nonvanishing of `dnoidalPeriodicEigen` at both band-endpoint branches. -/
theorem dnoidalPeriodicEigen_ne_zero {α k r : ℝ} {σ1 : ℤ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k)
    (hbranch : (r = dnoidalRoot1 α k ∧ σ1 = -1) ∨ (r = dnoidalRoot2 α k ∧ σ1 = 1))
    (t : ℝ) (n : ℤ) :
    dnoidalPeriodicEigen α k r σ1 t n ≠ 0 := by
  rw [dnoidalPeriodicEigen_apply]
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact separatedAnsatz_ne_zero_of_normSq_pos
      (canonicalStaticEigen_normSq_add_pos (isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK)
        (conservedF0_dnoidal α k 0) (ofReal_ne_zero.2 hr1_pos.ne') (Or.inr rfl)
        (dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK) (dnoidalRoot1_nondeg hk0 hk1 hα0 hαK) n)
  · exact separatedAnsatz_ne_zero_of_normSq_pos
      (canonicalStaticEigen_normSq_add_pos (isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK)
        (conservedF0_dnoidal α k 0) (ofReal_ne_zero.2 (hr1_pos.trans hr1_lt_r2).ne') (Or.inl rfl)
        (dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK) (dnoidalRoot2_nondeg hk0 hk1 hα0 hαK) n)

/-- The canonical periodic eigenfunction on the cnoidal standing-wave background solves the
non-standard Lax pair at `cnoidalRoot α k`. -/
theorem isLaxPairSolution_cnoidalPeriodicEigen {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    IsLaxPairSolution
      (standingWave (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k))
      (cnoidalRoot α k) (cnoidalPeriodicEigen α k) := by
  rw [cnoidalPeriodicEigen_def, isLaxPairSolution_standingWave_iff,
    isSeparatedLaxSolution_const_iff]
  exact (canonicalStaticEigen_spec (isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K)
    (conservedF0_cnoidal α k 0) (cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K) (Or.inl rfl)
    (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K)).1

/-- Everywhere nonvanishing of `cnoidalPeriodicEigen`. -/
theorem cnoidalPeriodicEigen_ne_zero {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (t : ℝ) (n : ℤ) :
    cnoidalPeriodicEigen α k t n ≠ 0 := by
  rw [cnoidalPeriodicEigen_apply]
  exact separatedAnsatz_ne_zero_of_normSq_pos
    (canonicalStaticEigen_normSq_add_pos (isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K)
      (conservedF0_cnoidal α k 0) (cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K) (Or.inl rfl)
      (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K) (cnoidalRoot_nondeg hk0 hk1 hα0 hα2K) n)

/-! ### Half-period translation of the dnoidal wave -/

/-- General one-fold Darboux identity for a real standing-wave profile $U$ at a nonzero real
spectral parameter $r$ and real invariant $F_1 \ge 0$:
$\hat{U}_n = -\sigma_1 \sqrt{F_1} / U_n$, handling sites where $P_n = 0$ or $Q_n = 0$ without
spurious division. -/
theorem darbouxPotential_real_standingWave {U : ℤ → ℝ} {r F1 : ℝ} {σ1 : ℤ} {P Q : ℤ → ℂ} {n : ℤ}
    (hU : U n ≠ 0) (hr : r ≠ 0) (hpq : P n ≠ 0 ∨ Q n ≠ 0)
    (hP2 : P n ^ 2 = (r : ℂ) * (U n : ℂ) - (r : ℂ)⁻¹ * (U (n - 1) : ℂ))
    (hQ2 : Q n ^ 2 = (r : ℂ) * (U (n - 1) : ℂ) - (r : ℂ)⁻¹ * (U n : ℂ))
    (hPQ : P n * Q n = (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ)) :
    darbouxPotential (U n : ℂ) (r : ℂ) (P n) (Q n) =
      -(σ1 : ℂ) * (Real.sqrt F1 : ℂ) / (U n : ℂ) := by
  rw [darbouxPotential_def]
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hUc : (U n : ℂ) ≠ 0 := ofReal_ne_zero.2 hU
  have hnr : (normSq (r : ℂ) : ℂ) = (r : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  have hden_pos : 0 < normSq (r : ℂ) * normSq (P n) + normSq (Q n) := by
    have hr_pos : 0 < normSq (r : ℂ) := normSq_pos.2 hrc
    rcases hpq with hp | hq
    · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos (normSq_pos.2 hp)) (normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr_pos.le (normSq_nonneg _)) (normSq_pos.2 hq)
  have hden_ne : (r : ℂ) ^ 2 * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ) ≠ 0 := by
    rw [← hnr, ← ofReal_mul, ← ofReal_add]
    exact ofReal_ne_zero.2 hden_pos.ne'
  rw [hnr, conj_ofReal]
  suffices hnum :
      -((normSq (P n) : ℂ) + (r : ℂ) ^ 2 * (normSq (Q n) : ℂ)) * (U n : ℂ) ^ 2 +
        ((r : ℂ)⁻¹ - (r : ℂ) ^ 3) * (U n : ℂ) * (P n * starRingEnd ℂ (Q n)) +
        (σ1 : ℂ) * (Real.sqrt F1 : ℂ) *
          ((r : ℂ) ^ 2 * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ)) = 0 by
    have hri : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrc
    field_simp [hrc, hUc, hden_ne]
    linear_combination (r : ℂ) * hnum - (U n : ℂ) * (P n * starRingEnd ℂ (Q n)) * hri
  by_cases hp0 : P n = 0
  · have hu1 : (U (n - 1) : ℂ) = (r : ℂ) ^ 2 * (U n : ℂ) := by
      rw [hp0, zero_pow two_ne_zero] at hP2
      have hmul := congrArg ((r : ℂ) * ·) hP2
      field_simp [hrc] at hmul
      linear_combination hmul
    have hs : (σ1 : ℂ) * (Real.sqrt F1 : ℂ) = (r : ℂ) ^ 2 * (U n : ℂ) ^ 2 := by
      rw [hp0, zero_mul, hu1] at hPQ
      linear_combination -hPQ
    simp only [hp0, map_zero, ofReal_zero, zero_mul, mul_zero, zero_add]
    rw [hs]
    ring
  · by_cases hq0 : Q n = 0
    · have hu1 : (r : ℂ) ^ 2 * (U (n - 1) : ℂ) = (U n : ℂ) := by
        rw [hq0, zero_pow two_ne_zero] at hQ2
        have hmul := congrArg ((r : ℂ) * ·) hQ2
        field_simp [hrc] at hmul
        linear_combination -hmul
      have hs : (r : ℂ) ^ 2 * ((σ1 : ℂ) * (Real.sqrt F1 : ℂ)) = (U n : ℂ) ^ 2 := by
        rw [hq0, mul_zero] at hPQ
        linear_combination -(r : ℂ) ^ 2 * hPQ + (U n : ℂ) * hu1
      simp only [hq0, map_zero, ofReal_zero, mul_zero, add_zero]
      linear_combination (normSq (P n) : ℂ) * hs
    · have hfac_ne : starRingEnd ℂ (P n) * Q n ≠ 0 :=
        mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hp0) hq0
      apply mul_right_cancel₀ hfac_ne
      rw [zero_mul]
      have hP2_conj : starRingEnd ℂ (P n) ^ 2 =
          (r : ℂ) * (U n : ℂ) - (r : ℂ)⁻¹ * (U (n - 1) : ℂ) := by
        have hc := congrArg (starRingEnd ℂ) hP2
        simp only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] at hc
        exact hc
      have hPQ_conj : starRingEnd ℂ (P n) * starRingEnd ℂ (Q n) =
          (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ) := by
        have hc := congrArg (starRingEnd ℂ) hPQ
        simp only [map_mul, map_sub, conj_ofReal, map_intCast] at hc
        exact hc
      have hnp_mul : (normSq (P n) : ℂ) * (starRingEnd ℂ (P n) * Q n) =
          ((r : ℂ) * (U n : ℂ) - (r : ℂ)⁻¹ * (U (n - 1) : ℂ)) *
            ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ)) := by
        rw [← mul_conj (P n), ← hP2_conj, ← hPQ]
        ring
      have hnq_mul : (normSq (Q n) : ℂ) * (starRingEnd ℂ (P n) * Q n) =
          ((r : ℂ) * (U (n - 1) : ℂ) - (r : ℂ)⁻¹ * (U n : ℂ)) *
            ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ)) := by
        rw [← mul_conj (Q n), ← hQ2, ← hPQ_conj]
        ring
      have hpq_mul : (P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n) =
          ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ)) ^ 2 := by
        calc (P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n)
            = (P n * Q n) * (starRingEnd ℂ (P n) * starRingEnd ℂ (Q n)) := by ring
          _ = ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (U n : ℂ) * (U (n - 1) : ℂ)) ^ 2 := by
              rw [hPQ, hPQ_conj, sq]
      calc (-((normSq (P n) : ℂ) + (r : ℂ) ^ 2 * (normSq (Q n) : ℂ)) * (U n : ℂ) ^ 2 +
              ((r : ℂ)⁻¹ - (r : ℂ) ^ 3) * (U n : ℂ) * (P n * starRingEnd ℂ (Q n)) +
              (σ1 : ℂ) * (Real.sqrt F1 : ℂ) *
                ((r : ℂ) ^ 2 * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) *
            (starRingEnd ℂ (P n) * Q n)
          = (-(U n : ℂ) ^ 2 + (σ1 : ℂ) * (Real.sqrt F1 : ℂ) * (r : ℂ) ^ 2) *
              ((normSq (P n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) +
            (-(r : ℂ) ^ 2 * (U n : ℂ) ^ 2 + (σ1 : ℂ) * (Real.sqrt F1 : ℂ)) *
              ((normSq (Q n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) +
            ((r : ℂ)⁻¹ - (r : ℂ) ^ 3) * (U n : ℂ) *
              ((P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n)) := by ring
        _ = 0 := by
            rw [hnp_mul, hnq_mul, hpq_mul]
            field_simp [hrc]
            ring

/-- Spatial profile identity for the dnoidal standing wave: for both dnoidal band-endpoint
branches, the one-fold Darboux potential satisfies
$\hat{U}_n = -\sigma_1 \frac{\mathrm{sn}(\alpha; k)}{\mathrm{cn}(\alpha; k)}
\frac{\sqrt{1 - k^2}}{\mathrm{dn}(\alpha n; k)} =
-\sigma_1 \frac{\mathrm{sn}(\alpha; k)}{\mathrm{cn}(\alpha; k)} \mathrm{dn}(\alpha n + K(k); k)$.
-/
theorem darbouxPotential_dnoidal {α k r : ℝ} {σ1 : ℤ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k)
    (hbranch : (r = dnoidalRoot1 α k ∧ σ1 = -1) ∨ (r = dnoidalRoot2 α k ∧ σ1 = 1)) (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let ω : ℝ := dnoidalFreq α k
    darbouxPotential (dnoidalProfile α k n : ℂ) (r : ℂ)
        (canonicalStaticEigenP U ω (r : ℂ) σ1 n) (canonicalStaticEigenQ U ω (r : ℂ) σ1 n) =
      -(σ1 : ℂ) *
        (((jacobiSn k α / jacobiCn k α) * (Real.sqrt (1 - k ^ 2) / jacobiDn k (α * n)) : ℝ) : ℂ) ∧
    darbouxPotential (dnoidalProfile α k n : ℂ) (r : ℂ)
        (canonicalStaticEigenP U ω (r : ℂ) σ1 n) (canonicalStaticEigenQ U ω (r : ℂ) σ1 n) =
      -(σ1 : ℂ) *
        (((jacobiSn k α / jacobiCn k α) * jacobiDn k (α * n + legendreK k) : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨hsn0, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hprof := isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK
  have hF0 := conservedF0_dnoidal α k 0
  have hF1_eq := conservedF1_dnoidal hk0 hk1 hα0 hαK 0
  have hsqrtF1 := sqrt_conservedF1_dnoidal hk0 hk1 hα0 hαK
  have hF1_nn : 0 ≤ conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0 := by
    rw [hF1_eq]
    exact mul_nonneg (by linarith) (by positivity)
  have hreal_sqrt :
      Real.sqrt (conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0) =
        Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 := by
    have hc : ((Real.sqrt (conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ))
        (dnoidalFreq α k) 0) : ℝ) : ℂ) =
      ((Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 : ℝ) : ℂ) := by
      rw [← hsqrtF1, Complex.sqrt_of_nonneg (Complex.zero_le_real.2 hF1_nn), ofReal_re]
    exact ofReal_inj.1 hc
  have hr_ne : r ≠ 0 := by
    rcases hbranch with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hr1_pos.ne'
    · exact (hr1_pos.trans hr1_lt_r2).ne'
  have hσ : σ1 = 1 ∨ σ1 = -1 := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hω : (dnoidalFreq α k : ℂ) =
      1 / 2 * ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) +
        (σ1 : ℂ) * ((conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ))
          (dnoidalFreq α k) 0 : ℂ)).sqrt := by
    rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK
    · exact dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK
  have hnondeg :
      (r : ℂ) * (dnoidalProfile α k 0 : ℂ) - (r : ℂ)⁻¹ * (dnoidalProfile α k (-1) : ℂ) ≠ 0 ∨
      (r : ℂ) * starRingEnd ℂ (dnoidalProfile α k (-1) : ℂ) -
        (r : ℂ)⁻¹ * starRingEnd ℂ (dnoidalProfile α k 0 : ℂ) ≠ 0 := by
    rcases hbranch with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact dnoidalRoot1_nondeg hk0 hk1 hα0 hαK
    · exact dnoidalRoot2_nondeg hk0 hk1 hα0 hαK
  have hspec := (canonicalStaticEigen_spec hprof hF0 (ofReal_ne_zero.2 hr_ne) hσ hω).2 n
  have hpos_ns := canonicalStaticEigen_normSq_add_pos hprof hF0 (ofReal_ne_zero.2 hr_ne) hσ hω
    hnondeg n
  have hpq :
      canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) (r : ℂ) σ1 n ≠
          0 ∨
      canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) (r : ℂ) σ1 n ≠
          0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, map_zero, add_zero] at hpos_ns
    exact lt_irrefl _ hpos_ns
  have hP2 : canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1 n ^ 2 = (r : ℂ) * (dnoidalProfile α k n : ℂ) -
        (r : ℂ)⁻¹ * (dnoidalProfile α k (n - 1) : ℂ) := hspec.1
  have hQ2 : canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1 n ^ 2 = (r : ℂ) * (dnoidalProfile α k (n - 1) : ℂ) -
        (r : ℂ)⁻¹ * (dnoidalProfile α k n : ℂ) := by
    simpa only [conj_ofReal] using hspec.2.1
  have hPQ : canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1 n *
      canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
      (r : ℂ) σ1 n =
      (σ1 : ℂ) *
        (Real.sqrt (conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0) : ℂ) -
        (dnoidalProfile α k n : ℂ) * (dnoidalProfile α k (n - 1) : ℂ) := by
    have h := hspec.2.2
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.2 hF1_nn), ofReal_re] at h
    simp only [conj_ofReal] at h
    linear_combination h
  have h1 := darbouxPotential_real_standingWave (dnoidalProfile_pos hk0 hk1 hα0 hαK n).ne'
    hr_ne hpq hP2 hQ2 hPQ
  have hdiv_real :
      Real.sqrt (conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0) /
          dnoidalProfile α k n =
        (jacobiSn k α / jacobiCn k α) * (Real.sqrt (1 - k ^ 2) / jacobiDn k (α * n)) := by
    rw [hreal_sqrt, dnoidalProfile_def]
    have hsn_ne : jacobiSn k α ≠ 0 := hsn0.ne'
    have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
    have hdn_ne : jacobiDn k (α * n) ≠ 0 := (jacobiDn_pos hk2 (α * n)).ne'
    field_simp [hsn_ne, hcn_ne, hdn_ne]
  have hstep1 :
      darbouxPotential (dnoidalProfile α k n : ℂ) (r : ℂ)
          (canonicalStaticEigenP (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
            (r : ℂ) σ1 n)
          (canonicalStaticEigenQ (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k)
            (r : ℂ) σ1 n) =
        -(σ1 : ℂ) *
          (((jacobiSn k α / jacobiCn k α) *
            (Real.sqrt (1 - k ^ 2) / jacobiDn k (α * n)) : ℝ) : ℂ) := by
    rw [h1, mul_div_assoc, ← ofReal_div, hdiv_real]
  refine ⟨hstep1, ?_⟩
  rw [hstep1, ← jacobiDn_add_legendreK hk2 (α * n)]

/-- For the branch $(\lambda_1, \sigma_1 = -1)$, the one-fold Darboux transformation with the
periodic eigenfunction at `dnoidalRoot1` produces the half-period translated dnoidal wave with no
sign flip. -/
theorem darbouxPotentialSeq_dnoidalRoot1 {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq
        (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
        (dnoidalRoot1 α k : ℂ)
        (dnoidalPeriodicEigen α k (dnoidalRoot1 α k) (-1)) t n =
      standingWave
        (fun m ↦ (((jacobiSn k α / jacobiCn k α) * jacobiDn k (α * m + legendreK k) : ℝ) : ℂ))
        (dnoidalFreq α k) t n := by
  rw [dnoidalPeriodicEigen_def, darbouxPotentialSeq_standingWave_separated,
    (darbouxPotential_dnoidal hk0 hk1 hα0 hαK (Or.inl ⟨rfl, rfl⟩) n).2, standingWave_def]
  simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]

/-- For the branch $(\lambda_2, \sigma_1 = +1)$, the one-fold Darboux transformation with the
periodic eigenfunction at `dnoidalRoot2` produces the half-period translated dnoidal wave with a
sign flip $-1$. -/
theorem darbouxPotentialSeq_dnoidalRoot2 {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq
        (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
        (dnoidalRoot2 α k : ℂ)
        (dnoidalPeriodicEigen α k (dnoidalRoot2 α k) 1) t n =
      -standingWave
        (fun m ↦ (((jacobiSn k α / jacobiCn k α) * jacobiDn k (α * m + legendreK k) : ℝ) : ℂ))
        (dnoidalFreq α k) t n := by
  rw [dnoidalPeriodicEigen_def, darbouxPotentialSeq_standingWave_separated,
    (darbouxPotential_dnoidal hk0 hk1 hα0 hαK (Or.inr ⟨rfl, rfl⟩) n).2, standingWave_def]
  simp only [Int.cast_one, neg_mul, one_mul]

/-- The Darboux-transformed dnoidal standing wave at either periodic band-endpoint branch solves
the focusing Ablowitz--Ladik equation. -/
theorem isAblowitzLadikSolution_dnoidalPeriodicDarboux {α k r : ℝ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hαK : α < legendreK k)
    (hbranch : (r = dnoidalRoot1 α k ∧ σ1 = -1) ∨ (r = dnoidalRoot2 α k ∧ σ1 = 1)) :
    IsAblowitzLadikSolution
      (darbouxPotentialSeq
        (standingWave (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k))
        (r : ℂ) (dnoidalPeriodicEigen α k r σ1)) := by
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr_ne : (r : ℂ) ≠ 0 := by
    rcases hbranch with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ofReal_ne_zero.2 hr1_pos.ne'
    · exact ofReal_ne_zero.2 (hr1_pos.trans hr1_lt_r2).ne'
  exact isAblowitzLadikSolution_darboux
    ((isAblowitzLadikSolution_standingWave_iff _ _).2
      (isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK))
    hr_ne
    (isLaxPairSolution_dnoidalPeriodicEigen hk0 hk1 hα0 hαK hbranch)
    ⟨0, 0, dnoidalPeriodicEigen_ne_zero hk0 hk1 hα0 hαK hbranch 0 0⟩

/-! ### Quarter-period translation of the cnoidal wave -/

private theorem cnoidalRoot_sq_and_inv_sq_identities {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    let lam1 : ℂ := cnoidalRoot α k
    let lam1b : ℂ := starRingEnd ℂ lam1
    let w : ℂ := (jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
    let wb : ℂ := (jacobiCn k α : ℂ) - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
    (w * wb = (jacobiDn k α : ℂ) ^ 2) ∧
    (lam1b⁻¹ ^ 2 + lam1 ^ 2 = 2 * w / (jacobiDn k α : ℂ) ^ 2) ∧
    (lam1b⁻¹ ^ 2 - lam1 ^ 2 =
      2 * (k : ℂ) * (jacobiSn k α : ℂ) * w / (jacobiDn k α : ℂ) ^ 2) ∧
    (lam1b ^ 2 + lam1⁻¹ ^ 2 = 2 * wb / (jacobiDn k α : ℂ) ^ 2) ∧
    (lam1⁻¹ ^ 2 - lam1b ^ 2 =
      2 * (k : ℂ) * (jacobiSn k α : ℂ) * wb / (jacobiDn k α : ℂ) ^ 2) := by
  dsimp only
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hsn_le : jacobiSn k α ≤ 1 := by rw [jacobiSn_def]; exact Real.sin_le_one _
  have h1mk_ne : ((1 - k * jacobiSn k α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by nlinarith)
  have hdn_ne : (jacobiDn k α : ℂ) ≠ 0 := ofReal_ne_zero.2 hdn0.ne'
  set w : ℂ := (jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  set wb : ℂ := (jacobiCn k α : ℂ) - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  have hwwb : w * wb = (jacobiDn k α : ℂ) ^ 2 := by
    have hsq1 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
    have hid : jacobiCn k α ^ 2 + (1 - k ^ 2) * jacobiSn k α ^ 2 = jacobiDn k α ^ 2 := by
      rw [jacobiDn_sq hk2.le α]; linarith [jacobiSn_sq_add_jacobiCn_sq k α]
    dsimp only [w, wb]
    calc ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) *
          ((jacobiCn k α : ℂ) - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ))
        = ((jacobiCn k α ^ 2 + Real.sqrt (1 - k ^ 2) ^ 2 * jacobiSn k α ^ 2 : ℝ) : ℂ) := by
          push_cast; ring_nf; rw [I_sq]; ring
      _ = (jacobiDn k α : ℂ) ^ 2 := by rw [hsq1, hid, ofReal_pow]
  have hw_ne : w ≠ 0 := fun hw ↦
    pow_ne_zero 2 hdn_ne (by rw [hw, zero_mul] at hwwb; exact hwwb.symm)
  have hdn_fac : (jacobiDn k α : ℂ) ^ 2 =
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * ((1 + k * jacobiSn k α : ℝ) : ℂ) := by
    rw [← ofReal_pow, jacobiDn_sq hk2.le α]; push_cast; ring
  have hsq : cnoidalRoot α k ^ 2 =
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * w / (jacobiDn k α : ℂ) ^ 2 := cnoidalRoot_sq α k
  have hinv_sq : (cnoidalRoot α k)⁻¹ ^ 2 =
      ((1 + k * jacobiSn k α : ℝ) : ℂ) * wb / (jacobiDn k α : ℂ) ^ 2 := by
    rw [inv_pow, hsq, inv_div,
      div_eq_div_iff (mul_ne_zero h1mk_ne hw_ne) (pow_ne_zero 2 hdn_ne)]
    linear_combination (jacobiDn k α : ℂ) ^ 2 * hdn_fac -
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * ((1 + k * jacobiSn k α : ℝ) : ℂ) * hwwb
  have hconj_w : starRingEnd ℂ w = wb := by
    simp only [w, wb, map_add, map_mul, conj_ofReal, conj_I]; ring
  have hconj_wb : starRingEnd ℂ wb = w := by
    simp only [w, wb, map_sub, map_mul, conj_ofReal, conj_I]; ring
  have hconj_sq : starRingEnd ℂ (cnoidalRoot α k) ^ 2 =
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * wb / (jacobiDn k α : ℂ) ^ 2 := by
    have h := congrArg (starRingEnd ℂ) hsq
    simpa only [map_pow, map_div₀, map_mul, conj_ofReal, hconj_w] using h
  have hconj_inv_sq : (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ^ 2 =
      ((1 + k * jacobiSn k α : ℝ) : ℂ) * w / (jacobiDn k α : ℂ) ^ 2 := by
    have h := congrArg (starRingEnd ℂ) hinv_sq
    simpa only [map_pow, map_inv₀, map_div₀, map_mul, conj_ofReal, hconj_wb] using h
  refine ⟨hwwb, ?_, ?_, ?_, ?_⟩
  · rw [hconj_inv_sq, hsq]; push_cast; ring
  · rw [hconj_inv_sq, hsq]; push_cast; ring
  · rw [hconj_sq, hinv_sq]; push_cast; ring
  · rw [hconj_sq, hinv_sq]; push_cast; ring

/-- Intermediate rational representation of the one-fold Darboux potential for the cnoidal wave
(`ALwaves.tex` Remark `\ref{remark-cn}`). -/
theorem darbouxPotential_cnoidal_rational {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    let lam1 : ℂ := cnoidalRoot α k
    let lam1b : ℂ := starRingEnd ℂ lam1
    let F1 : ℝ := conservedF1 U ω 0
    let sF1 : ℂ := ((F1 : ℂ)).sqrt
    let P := canonicalStaticEigenP U ω lam1 1
    let Q := canonicalStaticEigenQ U ω lam1 1
    (lam1b ^ 2 + lam1⁻¹ ^ 2) * U n - 2 * U (n - 1) +
        sF1⁻¹ * (lam1⁻¹ ^ 2 - lam1b ^ 2) * U n ^ 2 * U (n - 1) ≠ 0 ∧
    darbouxPotential (U n) lam1 (P n) (Q n) =
      ((lam1b⁻¹ ^ 2 + lam1 ^ 2) * U n * U (n - 1) - 2 * U n ^ 2 -
          sF1 * (lam1b⁻¹ ^ 2 - lam1 ^ 2)) /
        ((lam1b ^ 2 + lam1⁻¹ ^ 2) * U n - 2 * U (n - 1) +
          sF1⁻¹ * (lam1⁻¹ ^ 2 - lam1b ^ 2) * U n ^ 2 * U (n - 1)) := by
  dsimp only
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hprof := isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K
  have hF0 := conservedF0_cnoidal α k 0
  have hlam1_ne : cnoidalRoot α k ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have hlam1b_ne : starRingEnd ℂ (cnoidalRoot α k) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).2 hlam1_ne
  set U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
  set ω : ℝ := cnoidalFreq α k
  set lam1 : ℂ := cnoidalRoot α k
  set lam1b : ℂ := starRingEnd ℂ lam1
  set sF1 : ℂ := ((conservedF1 U ω 0 : ℂ)).sqrt
  set P := canonicalStaticEigenP U ω lam1 1
  set Q := canonicalStaticEigenQ U ω lam1 1
  have hspec := (canonicalStaticEigen_spec hprof hF0 hlam1_ne (Or.inl rfl)
    (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K)).2 n
  have hsF1_val : sF1 =
      I * ((k * Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 2 : ℝ) : ℂ) :=
    sqrt_conservedF1_cnoidal hk0 hk1 hα0 hα2K
  have ha_pos : 0 < k * Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 2 := by
    have hk_comp : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have hsF1_ne : sF1 ≠ 0 := by
    rw [hsF1_val]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ha_pos.ne')
  have hsF1_conj : starRingEnd ℂ sF1 = -sF1 := by
    rw [hsF1_val, map_mul, conj_I, conj_ofReal]; ring
  have hP2 : P n ^ 2 = lam1 * U n - lam1⁻¹ * U (n - 1) := hspec.1
  have hQ2 : Q n ^ 2 = lam1 * U (n - 1) - lam1⁻¹ * U n := by
    have h := hspec.2.1
    simp only [U, conj_ofReal] at h
    exact h
  have hPQ : P n * Q n = sF1 - U n * U (n - 1) := by
    have h := hspec.2.2
    simp only [U, conj_ofReal, Int.cast_one, one_mul] at h
    linear_combination h
  have hPQ_ne : P n * Q n ≠ 0 := by
    intro hz
    have him := congrArg Complex.im (hPQ.symm.trans hz)
    rw [hsF1_val] at him
    simp only [U, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, add_zero,
      mul_zero, sub_zero, zero_im] at him
    linarith
  have hP_ne : P n ≠ 0 := left_ne_zero_of_mul hPQ_ne
  have hQ_ne : Q n ≠ 0 := right_ne_zero_of_mul hPQ_ne
  have hfac_ne : starRingEnd ℂ (P n) * Q n ≠ 0 :=
    mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hP_ne) hQ_ne
  have hT_pos : 0 < normSq lam1 * normSq (P n) + normSq (Q n) :=
    add_pos (mul_pos (normSq_pos.2 hlam1_ne) (normSq_pos.2 hP_ne)) (normSq_pos.2 hQ_ne)
  have hT_ne : (normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_add]
    exact ofReal_ne_zero.2 hT_pos.ne'
  have hP2_conj : starRingEnd ℂ (P n) ^ 2 = lam1b * U n - lam1b⁻¹ * U (n - 1) := by
    have hc := congrArg (starRingEnd ℂ) hP2
    simp only [U, map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] at hc
    exact hc
  have hPQ_conj : starRingEnd ℂ (P n) * starRingEnd ℂ (Q n) = -sF1 - U n * U (n - 1) := by
    have hc := congrArg (starRingEnd ℂ) hPQ
    simp only [U, map_mul, map_sub, conj_ofReal, hsF1_conj] at hc
    exact hc
  have hnl1 : (normSq lam1 : ℂ) = lam1 * lam1b := by rw [mul_conj]
  have hnp_mul : (normSq (P n) : ℂ) * (starRingEnd ℂ (P n) * Q n) =
      (lam1b * U n - lam1b⁻¹ * U (n - 1)) * (sF1 - U n * U (n - 1)) := by
    rw [← mul_conj (P n), ← hP2_conj, ← hPQ]; ring
  have hnq_mul : (normSq (Q n) : ℂ) * (starRingEnd ℂ (P n) * Q n) =
      (lam1 * U (n - 1) - lam1⁻¹ * U n) * (-sF1 - U n * U (n - 1)) := by
    rw [← mul_conj (Q n), ← hQ2, ← hPQ_conj]; ring
  have hpq_mul : (P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n) =
      U n ^ 2 * U (n - 1) ^ 2 - sF1 ^ 2 := by
    calc (P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n)
        = (P n * Q n) * (starRingEnd ℂ (P n) * starRingEnd ℂ (Q n)) := by ring
      _ = U n ^ 2 * U (n - 1) ^ 2 - sF1 ^ 2 := by rw [hPQ, hPQ_conj]; ring
  set D_rat : ℂ :=
    (lam1b ^ 2 + lam1⁻¹ ^ 2) * U n - 2 * U (n - 1) +
      sF1⁻¹ * (lam1⁻¹ ^ 2 - lam1b ^ 2) * U n ^ 2 * U (n - 1)
  have hD_rel :
      ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ)) *
          (starRingEnd ℂ (P n) * Q n) =
        lam1 * sF1 * D_rat := by
    calc ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ)) *
            (starRingEnd ℂ (P n) * Q n)
        = (normSq lam1 : ℂ) * ((normSq (P n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) +
            ((normSq (Q n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) := by ring
      _ = lam1 * sF1 * D_rat := by
          rw [hnp_mul, hnq_mul, hnl1]
          dsimp only [D_rat]
          field_simp [hlam1_ne, hlam1b_ne, hsF1_ne]
          ring
  have hD_ne : D_rat ≠ 0 := by
    intro hDz
    rw [hDz, mul_zero] at hD_rel
    exact mul_ne_zero hT_ne hfac_ne hD_rel
  refine ⟨hD_ne, ?_⟩
  rw [darbouxPotential_def]
  set N_rat : ℂ :=
    (lam1b⁻¹ ^ 2 + lam1 ^ 2) * U n * U (n - 1) - 2 * U n ^ 2 -
      sF1 * (lam1b⁻¹ ^ 2 - lam1 ^ 2)
  have hN_rel :
      (-(lam1 * lam1b * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) * U n +
          lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) *
        (starRingEnd ℂ (P n) * Q n) =
      lam1 * lam1b ^ 2 * sF1 * N_rat := by
    calc (-(lam1 * lam1b * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) * U n +
            lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) *
          (starRingEnd ℂ (P n) * Q n)
        = -(lam1 * lam1b * U n) * ((normSq (P n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) -
          (lam1 * lam1b * (normSq lam1 : ℂ) * U n) *
            ((normSq (Q n) : ℂ) * (starRingEnd ℂ (P n) * Q n)) +
          (lam1 * (1 - (normSq lam1 : ℂ) ^ 2)) *
            ((P n * starRingEnd ℂ (Q n)) * (starRingEnd ℂ (P n) * Q n)) := by ring
      _ = lam1 * lam1b ^ 2 * sF1 * N_rat := by
          rw [hnp_mul, hnq_mul, hpq_mul, hnl1]
          dsimp only [N_rat]
          field_simp [hlam1_ne, hlam1b_ne, hsF1_ne]
          ring
  change -(lam1 * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) /
      (lam1b * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) * U n +
    lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n) /
      (lam1b ^ 2 * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) =
    N_rat / D_rat
  have hlhs_combine :
      -(lam1 * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) /
          (lam1b * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) * U n +
        lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n) /
          (lam1b ^ 2 * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) =
        (-(lam1 * lam1b * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) * U n +
            lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) /
          (lam1b ^ 2 * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) := by
    field_simp [hlam1b_ne, hT_ne]
  rw [hlhs_combine, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hlam1b_ne) hT_ne) hD_ne]
  apply mul_right_cancel₀ hfac_ne
  calc (-(lam1 * lam1b * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) * U n +
          lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) * D_rat *
        (starRingEnd ℂ (P n) * Q n)
      = ((-(lam1 * lam1b * ((normSq (P n) : ℂ) + (normSq lam1 : ℂ) * (normSq (Q n) : ℂ))) * U n +
            lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * P n * starRingEnd ℂ (Q n)) *
          (starRingEnd ℂ (P n) * Q n)) * D_rat := by ring
    _ = (lam1 * lam1b ^ 2 * sF1 * N_rat) * D_rat := by rw [hN_rel]
    _ = N_rat * (lam1b ^ 2 * (lam1 * sF1 * D_rat)) := by ring
    _ = N_rat * (lam1b ^ 2 *
          (((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ)) *
            (starRingEnd ℂ (P n) * Q n))) := by rw [← hD_rel]
    _ = N_rat * (lam1b ^ 2 * ((normSq lam1 : ℂ) * (normSq (P n) : ℂ) + (normSq (Q n) : ℂ))) *
          (starRingEnd ℂ (P n) * Q n) := by ring

private theorem cnoidal_upsilon_cross_mul {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (n : ℤ) :
    let s : ℂ := (jacobiSn k α : ℂ)
    let c : ℂ := (jacobiCn k α : ℂ)
    let d : ℂ := (jacobiDn k α : ℂ)
    let k' : ℂ := (Real.sqrt (1 - k ^ 2) : ℂ)
    let sn_n : ℂ := (jacobiSn k (α * n) : ℂ)
    let cn_n : ℂ := (jacobiCn k (α * n) : ℂ)
    let dn_n : ℂ := (jacobiDn k (α * n) : ℂ)
    let cn_m : ℂ := (jacobiCn k (α * ((n - 1 : ℤ) : ℝ)) : ℂ)
    d * dn_n * (cn_n * cn_m - c * cn_n ^ 2 - I * k' * s * sn_n ^ 2) =
      I * (c - I * k' * s) * sn_n *
        (k' * (cn_n - c * cn_m) - I * s * cn_m * dn_n ^ 2) := by
  dsimp only
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hshift : α * ((n - 1 : ℤ) : ℝ) = α * n - α := by push_cast; ring
  have hcn_sub : jacobiCn k (α * ((n - 1 : ℤ) : ℝ)) =
      (jacobiCn k (α * n) * jacobiCn k α +
        jacobiSn k (α * n) * jacobiDn k (α * n) * jacobiSn k α * jacobiDn k α) /
        (1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2) := by
    rw [hshift, jacobiCn_sub hk2 (α * n) α]
  have hΔ_pos : 0 < 1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2 :=
    one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 (α * n) α
  set s : ℂ := (jacobiSn k α : ℂ)
  set c : ℂ := (jacobiCn k α : ℂ)
  set d : ℂ := (jacobiDn k α : ℂ)
  set k' : ℂ := (Real.sqrt (1 - k ^ 2) : ℂ)
  set sn_n : ℂ := (jacobiSn k (α * n) : ℂ)
  set cn_n : ℂ := (jacobiCn k (α * n) : ℂ)
  set dn_n : ℂ := (jacobiDn k (α * n) : ℂ)
  set Δ : ℂ := 1 - (k : ℂ) ^ 2 * sn_n ^ 2 * s ^ 2
  have hΔ_ne : Δ ≠ 0 := by
    dsimp only [Δ, sn_n, s]
    exact_mod_cast hΔ_pos.ne'
  have hcn_m_eq : (jacobiCn k (α * ((n - 1 : ℤ) : ℝ)) : ℂ) =
      (cn_n * c + sn_n * dn_n * s * d) / Δ := by
    rw [hcn_sub]
    dsimp only [Δ, sn_n, cn_n, dn_n, s, c, d]
    push_cast
    rfl
  rw [hcn_m_eq]
  have hk'_sq : k' ^ 2 = 1 - (k : ℂ) ^ 2 := by
    dsimp only [k']; rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hc2 : c ^ 2 = 1 - s ^ 2 := by
    have h : s ^ 2 + c ^ 2 = 1 := by
      dsimp only [s, c]; exact_mod_cast jacobiSn_sq_add_jacobiCn_sq k α
    linear_combination h
  have hcn2 : cn_n ^ 2 = 1 - sn_n ^ 2 := by
    have h : sn_n ^ 2 + cn_n ^ 2 = 1 := by
      dsimp only [sn_n, cn_n]; exact_mod_cast jacobiSn_sq_add_jacobiCn_sq k (α * n)
    linear_combination h
  have hd_sq : d ^ 2 = 1 - (k : ℂ) ^ 2 * s ^ 2 := by
    dsimp only [d, s]; exact_mod_cast jacobiDn_sq hk2.le α
  have hdn_sq : dn_n ^ 2 = 1 - (k : ℂ) ^ 2 * sn_n ^ 2 := by
    dsimp only [dn_n, sn_n]; exact_mod_cast jacobiDn_sq hk2.le (α * n)
  have hstep1 :
      cn_n * Δ - c * (cn_n * c + sn_n * dn_n * s * d) =
        s * dn_n * (s * cn_n * dn_n - c * d * sn_n) := by
    dsimp only [Δ]
    linear_combination -cn_n * hc2 - s ^ 2 * cn_n * hdn_sq
  have hstep2 :
      (k' ^ 2 * s ^ 2 + c ^ 2) * cn_n * dn_n - c * s * d * sn_n * (k' ^ 2 - dn_n ^ 2) =
        d ^ 2 * cn_n * dn_n + (k : ℂ) ^ 2 * c * s * sn_n * cn_n ^ 2 * d := by
    linear_combination
      (s ^ 2 * cn_n * dn_n - c * s * d * sn_n) * hk'_sq +
      (cn_n * dn_n) * hc2 -
      (cn_n * dn_n) * hd_sq +
      (c * s * d * sn_n) * hdn_sq -
      ((k : ℂ) ^ 2 * c * s * d * sn_n) * hcn2
  have hstep3 : c ^ 2 + s ^ 2 * dn_n ^ 2 = Δ := by
    dsimp only [Δ]
    linear_combination hc2 + s ^ 2 * hdn_sq
  have hI2 : I ^ 2 = -1 := I_sq
  have hnum_eq :
      d * dn_n * (cn_n * (cn_n * c + sn_n * dn_n * s * d) -
          c * cn_n ^ 2 * Δ - I * k' * s * sn_n ^ 2 * Δ) =
        I * (c - I * k' * s) * sn_n *
          (k' * (cn_n * Δ - c * (cn_n * c + sn_n * dn_n * s * d)) -
            I * s * (cn_n * c + sn_n * dn_n * s * d) * dn_n ^ 2) := by
    rw [hstep1]
    calc d * dn_n * (cn_n * (cn_n * c + sn_n * dn_n * s * d) -
            c * cn_n ^ 2 * Δ - I * k' * s * sn_n ^ 2 * Δ)
        = s * sn_n * dn_n * (d ^ 2 * cn_n * dn_n +
            (k : ℂ) ^ 2 * c * s * sn_n * cn_n ^ 2 * d - I * k' * d * sn_n * Δ) := by
          dsimp only [Δ]; ring
      _ = s * sn_n * dn_n * ((k' ^ 2 * s ^ 2 + c ^ 2) * cn_n * dn_n -
            c * s * d * sn_n * (k' ^ 2 - dn_n ^ 2) -
            I * k' * d * sn_n * (c ^ 2 + s ^ 2 * dn_n ^ 2)) := by
          rw [hstep2, hstep3]
      _ = I * (c - I * k' * s) * sn_n *
            (k' * (s * dn_n * (s * cn_n * dn_n - c * d * sn_n)) -
              I * s * (cn_n * c + sn_n * dn_n * s * d) * dn_n ^ 2) := by
          ring_nf
          simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
          ring
  have hlhs_div :
      d * dn_n * (cn_n * ((cn_n * c + sn_n * dn_n * s * d) / Δ) -
          c * cn_n ^ 2 - I * k' * s * sn_n ^ 2) =
        (d * dn_n * (cn_n * (cn_n * c + sn_n * dn_n * s * d) -
          c * cn_n ^ 2 * Δ - I * k' * s * sn_n ^ 2 * Δ)) / Δ := by
    field_simp [hΔ_ne]
  have hrhs_div :
      I * (c - I * k' * s) * sn_n *
          (k' * (cn_n - c * ((cn_n * c + sn_n * dn_n * s * d) / Δ)) -
            I * s * ((cn_n * c + sn_n * dn_n * s * d) / Δ) * dn_n ^ 2) =
        (I * (c - I * k' * s) * sn_n *
          (k' * (cn_n * Δ - c * (cn_n * c + sn_n * dn_n * s * d)) -
            I * s * (cn_n * c + sn_n * dn_n * s * d) * dn_n ^ 2)) / Δ := by
    field_simp [hΔ_ne]
  rw [hlhs_div, hrhs_div, hnum_eq]

/-- Remark `\ref{remark-cn}` intermediate formula (`ALwaves.tex` L1122): for every
$n \in \mathbb{Z}$ (including zeros of $\mathrm{cn}(\alpha n; k)$) and $t \in \mathbb{R}$,
$\hat{u}_n(t) = \frac{i k \sqrt{1-k^2}\,\mathrm{sn}(\alpha; k)
(\mathrm{cn}(\alpha; k) + i \sqrt{1-k^2}\,\mathrm{sn}(\alpha; k))\,\mathrm{sn}(\alpha n; k)}
{\mathrm{dn}^2(\alpha; k)\,\mathrm{dn}(\alpha n; k)} e^{2i\omega t}$. -/
theorem darbouxPotentialSeq_cnoidal_eq_jacobiSn_div_dn {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq
        (standingWave (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k))
        (cnoidalRoot α k) (cnoidalPeriodicEigen α k) t n =
      (I * (k : ℂ) * (Real.sqrt (1 - k ^ 2) : ℂ) * (jacobiSn k α : ℂ) *
          ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) *
          (jacobiSn k (α * n) : ℂ)) /
        ((jacobiDn k α : ℂ) ^ 2 * (jacobiDn k (α * n) : ℂ)) *
        exp (2 * I * (cnoidalFreq α k : ℂ) * (t : ℂ)) := by
  rw [cnoidalPeriodicEigen_def, darbouxPotentialSeq_standingWave_separated]
  congr 1
  obtain ⟨hD_ne, hrat⟩ := darbouxPotential_cnoidal_rational hk0 hk1 hα0 hα2K n
  rw [hrat]
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
  have hk'_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hk'_ne : (Real.sqrt (1 - k ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk'_pos.ne'
  have hsn_ne : (jacobiSn k α : ℂ) ≠ 0 := ofReal_ne_zero.2 hsn0.ne'
  have hdn_ne : (jacobiDn k α : ℂ) ≠ 0 := ofReal_ne_zero.2 hdn0.ne'
  have hdn_n_ne : (jacobiDn k (α * n) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (jacobiDn_pos hk2 (α * n)).ne'
  obtain ⟨hwwb, hsum1, hdiff1, hsum2, hdiff2⟩ :=
    cnoidalRoot_sq_and_inv_sq_identities hk0 hk1 hα0 hα2K
  set s : ℂ := (jacobiSn k α : ℂ)
  set c : ℂ := (jacobiCn k α : ℂ)
  set d : ℂ := (jacobiDn k α : ℂ)
  set k' : ℂ := (Real.sqrt (1 - k ^ 2) : ℂ)
  set w : ℂ := c + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  set wb : ℂ := c - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  set sn_n : ℂ := (jacobiSn k (α * n) : ℂ)
  set cn_n : ℂ := (jacobiCn k (α * n) : ℂ)
  set dn_n : ℂ := (jacobiDn k (α * n) : ℂ)
  set cn_m : ℂ := (jacobiCn k (α * ((n - 1 : ℤ) : ℝ)) : ℂ)
  have hw_eq : w = c + I * k' * s := by dsimp only [w, c, k', s]; push_cast; ring
  have hwb_eq : wb = c - I * k' * s := by dsimp only [wb, c, k', s]; push_cast; ring
  have hwb_ne : wb ≠ 0 := fun h ↦
    pow_ne_zero 2 hdn_ne (by rw [h, mul_zero] at hwwb; exact hwwb.symm)
  have hsF1 : ((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ))
      (cnoidalFreq α k) 0 : ℂ)).sqrt = I * (k : ℂ) * k' * s ^ 2 / d ^ 2 := by
    rw [sqrt_conservedF1_cnoidal hk0 hk1 hα0 hα2K]
    dsimp only [k', s, d]; push_cast; ring
  have hsc_n : sn_n ^ 2 + cn_n ^ 2 = 1 := by
    dsimp only [sn_n, cn_n]; exact_mod_cast jacobiSn_sq_add_jacobiCn_sq k (α * n)
  have hdn_n_sq : dn_n ^ 2 = 1 - (k : ℂ) ^ 2 * sn_n ^ 2 := by
    dsimp only [dn_n, sn_n]; exact_mod_cast jacobiDn_sq hk2.le (α * n)
  have hk'_sq : k' ^ 2 = 1 - (k : ℂ) ^ 2 := by
    dsimp only [k']; rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hprof_n : (cnoidalProfile α k n : ℂ) = (k : ℂ) * s / d * cn_n := by
    rw [cnoidalProfile_def, ofReal_mul, ofReal_div, ofReal_mul]
  have hprof_m : (cnoidalProfile α k (n - 1) : ℂ) = (k : ℂ) * s / d * cn_m := by
    rw [cnoidalProfile_def, ofReal_mul, ofReal_div, ofReal_mul]
  set UN : ℂ := cn_n * cn_m - c * cn_n ^ 2 - I * k' * s * sn_n ^ 2
  set UD : ℂ := k' * (cn_n - c * cn_m) - I * s * cn_m * dn_n ^ 2
  have hNum_eq :
      ((starRingEnd ℂ (cnoidalRoot α k))⁻¹ ^ 2 + cnoidalRoot α k ^ 2) *
          (cnoidalProfile α k n : ℂ) * (cnoidalProfile α k (n - 1) : ℂ) -
        2 * (cnoidalProfile α k n : ℂ) ^ 2 -
        ((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) 0 : ℂ)).sqrt *
          ((starRingEnd ℂ (cnoidalRoot α k))⁻¹ ^ 2 - cnoidalRoot α k ^ 2) =
      (2 * (k : ℂ) ^ 2 * s ^ 2 * w / d ^ 4) * UN := by
    rw [hsum1, hdiff1, hsF1, hprof_n, hprof_m]
    field_simp [hdn_ne]
    dsimp only [UN]
    rw [← hwwb, hwb_eq]
    linear_combination I * k' * s * w * hsc_n
  have hDen_eq :
      (starRingEnd ℂ (cnoidalRoot α k) ^ 2 + (cnoidalRoot α k)⁻¹ ^ 2) *
          (cnoidalProfile α k n : ℂ) -
        2 * (cnoidalProfile α k (n - 1) : ℂ) +
        (((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ))
          (cnoidalFreq α k) 0 : ℂ)).sqrt)⁻¹ *
          ((cnoidalRoot α k)⁻¹ ^ 2 - starRingEnd ℂ (cnoidalRoot α k) ^ 2) *
          (cnoidalProfile α k n : ℂ) ^ 2 * (cnoidalProfile α k (n - 1) : ℂ) =
      (2 * (k : ℂ) * s * wb / (k' * d ^ 3)) * UD := by
    rw [hsum2, hdiff2, hsF1, hprof_n, hprof_m]
    field_simp [hk_ne, hk'_ne, hsn_ne, hdn_ne, I_ne_zero]
    dsimp only [UD]
    have hcn_sq : cn_n ^ 2 = 1 - sn_n ^ 2 := by linear_combination hsc_n
    rw [← hwwb, hw_eq, hdn_n_sq, hcn_sq]
    ring_nf
    rw [hk'_sq]
    ring_nf
    simp only [I_sq]
    ring
  rw [hNum_eq, hDen_eq]
  rw [hDen_eq] at hD_ne
  have hUD_ne : UD ≠ 0 := right_ne_zero_of_mul hD_ne
  have hcross : d * dn_n * UN = I * wb * sn_n * UD := by
    rw [hwb_eq]
    exact cnoidal_upsilon_cross_mul hk0 hk1 n
  have hlhs_eq :
      ((2 * (k : ℂ) ^ 2 * s ^ 2 * w / d ^ 4) * UN) /
        ((2 * (k : ℂ) * s * wb / (k' * d ^ 3)) * UD) =
      ((k : ℂ) * k' * s * w * UN) / (d * wb * UD) := by
    field_simp [hk_ne, hk'_ne, hsn_ne, hdn_ne, hwb_ne, hUD_ne]
  change ((2 * (k : ℂ) ^ 2 * s ^ 2 * w / d ^ 4) * UN) /
      ((2 * (k : ℂ) * s * wb / (k' * d ^ 3)) * UD) =
    I * (k : ℂ) * k' * s * w * sn_n / (d ^ 2 * dn_n)
  rw [hlhs_eq, div_eq_div_iff (mul_ne_zero (mul_ne_zero hdn_ne hwb_ne) hUD_ne)
    (mul_ne_zero (pow_ne_zero 2 hdn_ne) hdn_n_ne)]
  calc (k : ℂ) * k' * s * w * UN * (d ^ 2 * dn_n)
      = (k : ℂ) * k' * s * w * d * (d * dn_n * UN) := by ring
    _ = (k : ℂ) * k' * s * w * d * (I * wb * sn_n * UD) := by rw [hcross]
    _ = I * (k : ℂ) * k' * s * w * sn_n * (d * wb * UD) := by ring

/-- Remark `\ref{remark-cn}` (`ALwaves.tex` L1123--1124): the one-fold Darboux transformation
with the periodic eigenfunction of the cnoidal wave produces the quarter-period translated
cnoidal wave multiplied by a unit-modulus complex phase factor, for all $n \in \mathbb{Z}$ and
$t \in \mathbb{R}$. -/
theorem darbouxPotentialSeq_cnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq
        (standingWave (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k))
        (cnoidalRoot α k) (cnoidalPeriodicEigen α k) t n =
      -I * (((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) /
          (jacobiDn k α : ℂ)) *
        standingWave
          (fun m ↦ ((k * jacobiSn k α / jacobiDn k α *
            jacobiCn k (α * m + legendreK k) : ℝ) : ℂ))
          (cnoidalFreq α k) t n := by
  rw [darbouxPotentialSeq_cnoidal_eq_jacobiSn_div_dn hk0 hk1 hα0 hα2K t n, standingWave_def]
  have hk2 : k ^ 2 < 1 := by nlinarith
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hdn_ne : (jacobiDn k α : ℂ) ≠ 0 := ofReal_ne_zero.2 hdn0.ne'
  have hdn_n_ne : (jacobiDn k (α * n) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (jacobiDn_pos hk2 (α * n)).ne'
  rw [jacobiCn_add_legendreK hk2 (α * n)]
  push_cast
  field_simp [hdn_ne, hdn_n_ne]

/-- The complex phase factor in Remark `\ref{remark-cn}` has unit modulus. -/
theorem norm_cnoidalPeriodicDarboux_phase {α k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ‖-I * (((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) /
      (jacobiDn k α : ℂ))‖ = 1 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hdn_pos : 0 < jacobiDn k α := jacobiDn_pos hk2 α
  rw [norm_mul, norm_neg, norm_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hdn_pos.le]
  have hw_norm :
      ‖(jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)‖ = jacobiDn k α := by
    have hns := normSq_jacobiCn_add_I_sqrt_mul_jacobiSn (α := α) hk0 hk1
    rw [normSq_eq_norm_sq] at hns
    exact (sq_eq_sq₀ (norm_nonneg _) hdn_pos.le).1 hns
  rw [hw_norm, div_self hdn_pos.ne']

/-- The Darboux-transformed cnoidal standing wave solves the focusing Ablowitz--Ladik equation. -/
theorem isAblowitzLadikSolution_cnoidalPeriodicDarboux {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    IsAblowitzLadikSolution
      (darbouxPotentialSeq
        (standingWave (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k))
        (cnoidalRoot α k) (cnoidalPeriodicEigen α k)) :=
  isAblowitzLadikSolution_darboux
    ((isAblowitzLadikSolution_standingWave_iff _ _).2
      (isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K))
    (cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K)
    (isLaxPairSolution_cnoidalPeriodicEigen hk0 hk1 hα0 hα2K)
    ⟨0, 0, cnoidalPeriodicEigen_ne_zero hk0 hk1 hα0 hα2K 0 0⟩

end Papers.arxiv_2303_17052

end
