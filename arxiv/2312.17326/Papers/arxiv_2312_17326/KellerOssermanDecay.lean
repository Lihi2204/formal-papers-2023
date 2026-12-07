module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On a Dini
   type blow-up condition for nonlinear higher order differential inequalities",
   arXiv:2312.17326v1, https://arxiv.org/abs/2312.17326. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17326.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Keller–Osserman $L^1$ Decay, Ball-Energy Iteration, and the $n \le m$ Blow-Up Case

Formalizes the geometric volume scaling of balls and dyadic shells in $\mathbb{R}^n$, Jensen's
inequality for convex absorption nonlinearities $g$, the inductive ball-energy inequality of
Lemma 3.2, the Keller–Osserman $L^1$ decay estimate of Theorem 3.1 under the upper Dini-type
integral condition, and the $1 \le n \le m$ blow-up case of Remark 2.1.

## Main declarations

- `Papers.arxiv_2312_17326.unitBallVolume`: Lebesgue measure $\mathrm{mes}\,B_1$ of the unit open
  ball in $\mathbb{R}^n$.
- `Papers.arxiv_2312_17326.volume_real_ball`: scaling identity
  $\mathrm{mes}\,B_r = (\mathrm{mes}\,B_1) r^n$ for $r \ge 0$ and $n \ge 1$.
- `Papers.arxiv_2312_17326.volume_real_annulus_half`: half-shell volume identity
  $\mathrm{mes}(B_r \setminus B_{r/2}) = (1 - 2^{-n})(\mathrm{mes}\,B_1) r^n$.
- `Papers.arxiv_2312_17326.jensen_ball`: Jensen's inequality for $g(|u|)$ on $B_r$.
- `Papers.arxiv_2312_17326.jensen_annulus_half`: Jensen's inequality for $g(|u|)$ on
  $B_r \setminus B_{r/2}$.
- `Papers.arxiv_2312_17326.lemma_3_2_of_shell_estimate`: Lemma 3.2,
  $E(r) - E(r/2) \ge C r^n g(\sigma r^{m-n} E(r/2))$ for all $r > 0$.
- `Papers.arxiv_2312_17326.theorem_3_1_of_shell_estimate`: Theorem 3.1,
  $\lim_{r \to \infty} r^{-n} \int_{B_r} |u|\,dx = 0$ under the upper Dini condition.
- `Papers.arxiv_2312_17326.remark_2_1_of_shell_estimate`: Remark 2.1, every global weak solution
  is trivial when $1 \le n \le m$ and the upper Dini condition holds.

## Source correspondence

- `main.tex`, Section 2 and Section 3.
- Target source version: `arXiv:2312.17326v1`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2312_17326

/-! ### Ball and Half-Shell Lebesgue Volume Scaling -/

/-- Lebesgue volume `mes B₁` of the unit open ball in `ℝⁿ`. -/
@[expose] def unitBallVolume (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  rfl

/-- The unit ball in `ℝⁿ` (`n ≥ 1`) has strictly positive Lebesgue volume. -/
theorem unitBallVolume_pos {n : ℕ} (_hn : 1 ≤ n) : 0 < unitBallVolume n := by
  rw [unitBallVolume_def, measureReal_def]
  refine ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'

/-- Scaling of the Lebesgue volume of an open ball `B_r ⊂ ℝⁿ` (`n ≥ 1`, `r ≥ 0`):
`mes B_r = (mes B₁) * r ^ n`. -/
theorem volume_real_ball {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = unitBallVolume n * r ^ n := by
  rcases hr.eq_or_lt with rfl | hpos
  · have hn0 : n ≠ 0 := by omega
    simp [measureReal_def, zero_pow hn0]
  · rw [unitBallVolume_def, measureReal_def, measureReal_def,
      Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hpos,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hpos.le n), mul_comm]

/-- Lebesgue volume of the dyadic half-annulus `B_r \ B_{r/2}` in `ℝⁿ` (`n ≥ 1`, `r > 0`):
`mes(B_r \ B_{r/2}) = (1 - (1 / 2) ^ n) * (mes B₁) * r ^ n`. -/
theorem volume_real_annulus_half {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) =
      (1 - (1 / 2 : ℝ) ^ n) * unitBallVolume n * r ^ n := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r :=
    Metric.ball_subset_ball (by linarith)
  rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
    volume_real_ball hn hr.le, volume_real_ball hn (by linarith : 0 ≤ r / 2)]
  have hpow : (r / 2) ^ n = (1 / 2 : ℝ) ^ n * r ^ n := by
    rw [div_eq_mul_inv, mul_pow, one_div, mul_comm]
  rw [hpow]
  ring

private theorem volume_real_annulus_half_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) := by
  rw [volume_real_annulus_half hn hr]
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hn
  have h1 : 0 < 1 - (1 / 2 : ℝ) ^ n := by linarith
  exact mul_pos (mul_pos h1 (unitBallVolume_pos hn)) (pow_pos hr n)

/-! ### Jensen's Inequality on Balls and Half-Annuli -/

private theorem jensen_bounded_set {n : ℕ} {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume)
    {t : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (ht_sub : t ⊆ Metric.closedBall 0 R)
    (ht_pos : 0 < volume.real t) :
    volume.real t * g ((∫ x in t, |u x| ∂volume) / volume.real t) ≤
      ∫ x in t, g |u x| ∂volume := by
  have h0 : volume t ≠ 0 := by
    intro hzero
    simp [measureReal_def, hzero] at ht_pos
  have htop : volume t ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono ht_sub)
  have hu_int : IntegrableOn (fun x ↦ |u x|) t volume :=
    ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ht_sub).norm
  have hgu_int : IntegrableOn (g ∘ fun x ↦ |u x|) t volume :=
    (hgu_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ht_sub
  have hj := hg.2.1.map_set_average_le hg.2.2.1 isClosed_Ici h0 htop
    (ae_of_all _ fun x ↦ abs_nonneg (u x)) hu_int hgu_int
  change g (⨍ x in t, |u x| ∂volume) ≤ ⨍ x in t, g |u x| ∂volume at hj
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    ← div_eq_inv_mul, ← div_eq_inv_mul, le_div_iff₀ ht_pos, mul_comm] at hj
  exact hj

/-- Jensen's inequality for an admissible convex nonlinearity `g` applied to `|u|` on the open
ball `B_r ⊂ ℝⁿ` (`n ≥ 1`, `r > 0`). -/
theorem jensen_ball {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume) :
    unitBallVolume n * r ^ n *
        g ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume) /
          (unitBallVolume n * r ^ n)) ≤
      ballEnergy g u r := by
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      unitBallVolume n * r ^ n :=
    volume_real_ball hn hr.le
  have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [hvol]
    exact mul_pos (unitBallVolume_pos hn) (pow_pos hr n)
  have hj := jensen_bounded_set hg hu_loc hgu_loc Metric.ball_subset_closedBall hpos
  rwa [hvol, ← ballEnergy_def] at hj

/-- Jensen's inequality for an admissible convex nonlinearity `g` applied to `|u|` on the dyadic
half-annulus `B_r \ B_{r/2}` (`n ≥ 1`, `r > 0`). -/
theorem jensen_annulus_half {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) *
      g ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2), |u x| ∂volume) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2))) ≤
      ballEnergy g u r - ballEnergy g u (r / 2) := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆
      Metric.closedBall 0 r :=
    sdiff_subset.trans Metric.ball_subset_closedBall
  have hj := jensen_bounded_set hg hu_loc hgu_loc hsub (volume_real_annulus_half_pos hn hr)
  rwa [← ballEnergy_sub hgu_loc (by linarith : r / 2 ≤ r)] at hj

/-! ### Lemma 3.2: Ball-Energy Difference Inequality -/

/-- **Lemma 3.2**: Given the shell $L^1$ estimate of Lemma 3.1, the ball energy $E(r)$ satisfies
$$E(r) - E(r/2) \ge C r^n g\!\left(\frac{\sigma}{r^{n-m}} E(r/2)\right)$$
for all $r > 0$, with positive constants $C, \sigma$ independent of $r$. -/
theorem lemma_3_2_of_shell_estimate {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume)
    (hL31 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      C₀ * (r₂ - r₁) ^ m * ballEnergy g u r₁ ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u x| ∂volume) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ r : ℝ, 0 < r →
      C * r ^ n * g (σ / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) ≤
        ballEnergy g u r - ballEnergy g u (r / 2) := by
  obtain ⟨C₀, hC₀_pos, hL31⟩ := hL31
  let κ : ℝ := (1 - (1 / 2 : ℝ) ^ n) * unitBallVolume n
  have hpow_half : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hn
  have hκ_pos : 0 < κ := mul_pos (by linarith) (unitBallVolume_pos hn)
  refine ⟨κ, C₀ / (κ * (2 : ℝ) ^ m), hκ_pos, by positivity, fun r hr ↦ ?_⟩
  let A_ann : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)
  have hvol_ann : volume.real A_ann = κ * r ^ n := volume_real_annulus_half hn hr
  have hshell := hL31 (r / 2) r (by linarith) (by linarith) (by linarith)
  have hsub_half : r - r / 2 = r / 2 := by ring
  rw [hsub_half] at hshell
  have havg_ge :
      C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) ≤
        (∫ x in A_ann, |u x| ∂volume) / volume.real A_ann := by
    rw [hvol_ann, le_div_iff₀ (mul_pos hκ_pos (pow_pos hr n))]
    have hrpow : r ^ ((n : ℝ) - m) = r ^ n / r ^ m := by
      rw [Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_natCast]
    have halg : C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) *
        (κ * r ^ n) = C₀ * (r / 2) ^ m * ballEnergy g u (r / 2) := by
      rw [hrpow, div_pow]
      have hκ_ne : κ ≠ 0 := hκ_pos.ne'
      have hrn_ne : r ^ n ≠ 0 := (pow_pos hr n).ne'
      have hrm_ne : r ^ m ≠ 0 := (pow_pos hr m).ne'
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hκ_ne, hrn_ne, hrm_ne, h2m_ne]
    rw [halg]
    exact hshell
  have harg_nonneg :
      0 ≤ C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) := by
    have : 0 < r ^ ((n : ℝ) - m) := Real.rpow_pos_of_pos hr _
    exact mul_nonneg (by positivity) (ballEnergy_nonneg hg u (r / 2))
  have hg_mono :
      g (C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) ≤
        g ((∫ x in A_ann, |u x| ∂volume) / volume.real A_ann) :=
    hg.mono harg_nonneg havg_ge
  rw [hvol_ann] at hg_mono
  have hj := jensen_annulus_half hn hr hg hu_loc hgu_loc
  rw [hvol_ann] at hj
  calc
    κ * r ^ n * g (C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2))
      ≤ κ * r ^ n * g ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2), |u x| ∂volume) / (κ * r ^ n)) :=
        mul_le_mul_of_nonneg_left hg_mono (mul_pos hκ_pos (pow_pos hr n)).le
    _ ≤ ballEnergy g u r - ballEnergy g u (r / 2) := hj

/-! ### Theorem 3.1: Keller–Osserman $L^1$ Decay via Dyadic Iteration -/

private noncomputable def diniIntegrand (m : ℕ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (g ζ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)

private theorem integral_dini_half_ge {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : AdmissibleNonlinearity g) (hDini : DiniUpperCondition m g)
    {z : ℝ} (hz : 2 ≤ z) :
    (1 / 2 : ℝ) * (z / g z) ^ ((1 : ℝ) / m) ≤
      ∫ ζ in Ioc (z / 2) z, diniIntegrand m g ζ ∂volume := by
  have hz_pos : 0 < z := by linarith
  have hgz_pos : 0 < g z := hg.pos_of_pos hz_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hexp1 : (1 : ℝ) / m - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hm_pos]
    exact hm_one
  have hexp2 : -(1 : ℝ) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hm_pos.le
  let c : ℝ := diniIntegrand m g z
  have hc_le : ∀ ζ ∈ Ioc (z / 2) z, c ≤ diniIntegrand m g ζ := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := by linarith [hζ.1]
    have hgζ_pos : 0 < g ζ := hg.pos_of_pos hζ_pos
    have h1 : z ^ ((1 : ℝ) / m - 1) ≤ ζ ^ ((1 : ℝ) / m - 1) :=
      Real.rpow_le_rpow_of_nonpos hζ_pos hζ.2 hexp1
    have h2 : (g z) ^ (-(1 : ℝ) / m) ≤ (g ζ) ^ (-(1 : ℝ) / m) :=
      Real.rpow_le_rpow_of_nonpos hgζ_pos (hg.mono hζ_pos.le hζ.2) hexp2
    exact mul_le_mul h2 h1 (Real.rpow_nonneg hz_pos.le _) (Real.rpow_nonneg hgζ_pos.le _)
  have hsub : Ioc (z / 2) z ⊆ Ioi 1 :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith))
  have hint : IntegrableOn (diniIntegrand m g) (Ioc (z / 2) z) volume :=
    hDini.mono_set hsub
  have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hint measurableSet_Ioc hc_le
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : z / 2 ≤ z), smul_eq_mul] at hmono
  have hlen : z - z / 2 = z / 2 := by ring
  rw [hlen] at hmono
  have halg : (z / 2) * c = (1 / 2 : ℝ) * (z / g z) ^ ((1 : ℝ) / m) := by
    dsimp only [c, diniIntegrand]
    have hz_rpow : z * z ^ ((1 : ℝ) / m - 1) = z ^ ((1 : ℝ) / m) := by
      calc
        z * z ^ ((1 : ℝ) / m - 1)
          = z ^ (1 : ℝ) * z ^ ((1 : ℝ) / m - 1) := by rw [Real.rpow_one]
        _ = z ^ ((1 : ℝ) + ((1 : ℝ) / m - 1)) := by rw [← Real.rpow_add hz_pos]
        _ = z ^ ((1 : ℝ) / m) := by ring_nf
    have hgz_rpow : (g z) ^ (-(1 : ℝ) / m) = ((g z)⁻¹) ^ ((1 : ℝ) / m) := by
      rw [neg_div, Real.rpow_neg hgz_pos.le, Real.inv_rpow hgz_pos.le]
    calc
      (z / 2) * ((g z) ^ (-(1 : ℝ) / m) * z ^ ((1 : ℝ) / m - 1))
        = (1 / 2 : ℝ) * ((g z) ^ (-(1 : ℝ) / m) * (z * z ^ ((1 : ℝ) / m - 1))) := by ring
      _ = (1 / 2 : ℝ) * (z ^ ((1 : ℝ) / m) * ((g z)⁻¹) ^ ((1 : ℝ) / m)) := by
          rw [hz_rpow, hgz_rpow, mul_comm (((g z)⁻¹) ^ ((1 : ℝ) / m))]
      _ = (1 / 2 : ℝ) * (z * (g z)⁻¹) ^ ((1 : ℝ) / m) := by
          rw [← Real.mul_rpow hz_pos.le (inv_nonneg.mpr hgz_pos.le)]
      _ = (1 / 2 : ℝ) * (z / g z) ^ ((1 : ℝ) / m) := by rw [← div_eq_mul_inv]
  rwa [halg] at hmono

private theorem sum_dini_rpow_le_of_doubling {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : AdmissibleNonlinearity g) (hDini : DiniUpperCondition m g)
    {z : ℕ → ℝ} (hz0 : 2 ≤ z 0) (hzd : ∀ k : ℕ, 2 * z k ≤ z (k + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, (z k / g (z k)) ^ ((1 : ℝ) / m) ≤
      2 * ∫ ζ in Ioi 1, diniIntegrand m g ζ ∂volume := by
  have hz_ge : ∀ k : ℕ, 2 ≤ z k := by
    intro k
    induction k with
    | zero => exact hz0
    | succ k ih => linarith [hzd k]
  have hz_mono : Monotone z := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    linarith [hz_ge k, hzd k]
  let J : ℕ → Set ℝ := fun k ↦ Ioc (z k / 2) (z k)
  have hJ_disj : ∀ i j : ℕ, i ≠ j → Disjoint (J i) (J j) := by
    suffices hlt : ∀ i j : ℕ, i < j → Disjoint (J i) (J j) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt i j h
      · exact (hlt j i h).symm
    intro i j hij
    have hi_le : z i ≤ z (j - 1) := hz_mono (Nat.le_sub_one_of_lt hij)
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
    have hstep : 2 * z (j - 1) ≤ z j := by
      have := hzd (j - 1)
      rwa [hj_eq] at this
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have : z i ≤ z j / 2 := by linarith
    linarith [hxi.2, hxj.1]
  have hJ_union : ∀ K : ℕ,
      (⋃ k ∈ Finset.range K, J k) ⊆ Ioi 1 ∧
        ∑ k ∈ Finset.range K, ∫ ζ in J k, diniIntegrand m g ζ ∂volume =
          ∫ ζ in ⋃ k ∈ Finset.range K, J k, diniIntegrand m g ζ ∂volume := by
    intro K
    induction K with
    | zero =>
      simp
    | succ K ih =>
      have hJK_sub : J K ⊆ Ioi 1 :=
        Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith [hz_ge K]))
      have hunion_eq : (⋃ k ∈ Finset.range (K + 1), J k) =
          (⋃ k ∈ Finset.range K, J k) ∪ J K := by
        simp [Finset.range_add_one, Set.union_comm]
      have hdisj_union : Disjoint (⋃ k ∈ Finset.range K, J k) (J K) := by
        refine Set.disjoint_iUnion_left.mpr fun k ↦ Set.disjoint_iUnion_left.mpr fun hk ↦ ?_
        rw [Finset.mem_range] at hk
        exact hJ_disj k K hk.ne
      refine ⟨?_, ?_⟩
      · rw [hunion_eq]
        exact Set.union_subset ih.1 hJK_sub
      · rw [Finset.sum_range_succ, ih.2, hunion_eq]
        exact (setIntegral_union hdisj_union measurableSet_Ioc
          (hDini.mono_set ih.1) (hDini.mono_set hJK_sub)).symm
  have hΦ_nonneg : ∀ ζ ∈ Ioi (1 : ℝ), 0 ≤ diniIntegrand m g ζ := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
    have hgζ_pos : 0 < g ζ := hg.pos_of_pos hζ_pos
    exact mul_nonneg (Real.rpow_nonneg hgζ_pos.le _) (Real.rpow_nonneg hζ_pos.le _)
  have hsum_int :
      ∑ k ∈ Finset.range N, ∫ ζ in J k, diniIntegrand m g ζ ∂volume ≤
        ∫ ζ in Ioi 1, diniIntegrand m g ζ ∂volume := by
    rw [(hJ_union N).2]
    exact setIntegral_mono_set hDini
      (ae_restrict_of_forall_mem measurableSet_Ioi hΦ_nonneg)
      (ae_of_all _ fun ζ hζ ↦ (hJ_union N).1 hζ)
  calc
    ∑ k ∈ Finset.range N, (z k / g (z k)) ^ ((1 : ℝ) / m)
      ≤ ∑ k ∈ Finset.range N, 2 * ∫ ζ in J k, diniIntegrand m g ζ ∂volume := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        linarith [integral_dini_half_ge hm hg hDini (hz_ge k)]
    _ = 2 * ∑ k ∈ Finset.range N, ∫ ζ in J k, diniIntegrand m g ζ ∂volume := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ∫ ζ in Ioi 1, diniIntegrand m g ζ ∂volume := by linarith

/-- **Theorem 3.1**: Under the upper Dini-type condition $\int_1^\infty g^{-1/m}(\zeta)
\zeta^{1/m - 1}\,d\zeta < \infty$, every global weak solution satisfies the Keller–Osserman
$L^1$ decay property
$$\lim_{r \to \infty} \frac{1}{r^n} \int_{B_r} |u|\,dx = 0.$$ -/
theorem theorem_3_1_of_shell_estimate {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (hDini : DiniUpperCondition m g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume)
    (hL31 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      C₀ * (r₂ - r₁) ^ m * ballEnergy g u r₁ ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u x| ∂volume) :
    Tendsto (fun r : ℝ ↦ (1 / r ^ n) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hL31⟩ := hL31
  let M : ℝ → ℝ := fun r ↦
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume
  let w : ℝ → ℝ := fun r ↦ M r / (unitBallVolume n * r ^ n)
  have hM_nonneg : ∀ r : ℝ, 0 ≤ M r := fun r ↦
    setIntegral_nonneg measurableSet_ball fun x _ ↦ abs_nonneg (u x)
  have hw_nonneg : ∀ {r : ℝ}, 0 < r → 0 ≤ w r := fun hr ↦
    div_nonneg (hM_nonneg _) (mul_pos (unitBallVolume_pos hn) (pow_pos hr n)).le
  have hstep_w : ∀ {r δ : ℝ}, 0 < r → 0 < δ → δ ≤ r →
      (C₀ / (2 : ℝ) ^ n) * δ ^ m * g (w r) ≤ w (r + δ) := by
    intro r δ hr hδ hδr
    have hint_rd : IntegrableOn (fun x ↦ |u x|)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + δ)) volume :=
      ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 (r + δ))).mono_set
        Metric.ball_subset_closedBall).norm
    have hsdiff : M (r + δ) - M r =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume := by
      dsimp only [M]
      rw [← setIntegral_sdiff measurableSet_ball hint_rd (Metric.ball_subset_ball (by linarith))]
    have hsh := hL31 r (r + δ) hr (by linarith) (by linarith)
    have hsub : (r + δ) - r = δ := by ring
    rw [hsub, ← hsdiff] at hsh
    have hj := jensen_ball hn hr hg hu_loc hgu_loc
    have hM_ge : C₀ * unitBallVolume n * δ ^ m * r ^ n * g (w r) ≤ M (r + δ) := by
      have := mul_le_mul_of_nonneg_left hj (mul_pos hC₀_pos (pow_pos hδ m)).le
      linarith [hM_nonneg r]
    dsimp only [w]
    rw [le_div_iff₀ (mul_pos (unitBallVolume_pos hn) (pow_pos (by linarith : 0 < r + δ) n))]
    have hrpow_le : (r + δ) ^ n ≤ (2 : ℝ) ^ n * r ^ n := by
      calc
        (r + δ) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = (2 : ℝ) ^ n * r ^ n := mul_pow 2 r n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hvol_pos : 0 < unitBallVolume n := unitBallVolume_pos hn
    have hg_nonneg : 0 ≤ g (w r) := hg.nonneg_of_nonneg (hw_nonneg hr)
    calc
      (C₀ / (2 : ℝ) ^ n) * δ ^ m * g (w r) * (unitBallVolume n * (r + δ) ^ n)
        ≤ (C₀ / (2 : ℝ) ^ n) * δ ^ m * g (w r) * (unitBallVolume n * ((2 : ℝ) ^ n * r ^ n)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow_le hvol_pos.le) ?_
          exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hδ.le m)) hg_nonneg
      _ = C₀ * unitBallVolume n * δ ^ m * r ^ n * g (w r) := by
          field_simp [h2n_pos.ne']
      _ ≤ M (r + δ) := hM_ge
  suffices hw_tendsto : Tendsto w atTop (𝓝 0) by
    refine Tendsto.congr' ?_ (by simpa using hw_tendsto.const_mul (unitBallVolume n))
    filter_upwards [eventually_gt_atTop 0] with r hr
    dsimp only [w, M]
    have hvol_ne : unitBallVolume n ≠ 0 := (unitBallVolume_pos hn).ne'
    have hrn_ne : r ^ n ≠ 0 := (pow_pos hr n).ne'
    field_simp [hvol_ne, hrn_ne]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hgε_pos : 0 < g ε := hg.pos_of_pos hε_pos
  have hcε_pos : 0 < C₀ * g ε / (2 : ℝ) ^ n := by positivity
  let C₁ : ℝ := ((2 : ℝ) ^ (n + 1) / C₀) ^ ((1 : ℝ) / m)
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) _
  let I_dini : ℝ := 2 * ∫ ζ in Ioi 1, diniIntegrand m g ζ ∂volume
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let B : ℝ := min (1 / ((2 : ℝ) ^ ((1 : ℝ) / m) * C₁)) ((1 / (2 * g 0 + 1)) ^ ((1 : ℝ) / m))
  have hg0_nonneg : 0 ≤ g 0 := hg.zero_nonneg
  have hB_pos : 0 < B := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hI_nonneg : 0 ≤ I_dini := by
    simpa [I_dini] using sum_dini_rpow_le_of_doubling hm hg hDini
      (z := fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) (by norm_num)
      (fun k ↦ by ring_nf; exact le_rfl) 0
  obtain ⟨W₀, hW₀_two, hW₀_B⟩ : ∃ W₀ : ℝ, 2 ≤ W₀ ∧ (W₀ / g W₀) ^ ((1 : ℝ) / m) ≤ B := by
    let z_pow : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1)
    have hz_pow0 : 2 ≤ z_pow 0 := by norm_num [z_pow]
    have hz_powd : ∀ k : ℕ, 2 * z_pow k ≤ z_pow (k + 1) := fun k ↦ by
      dsimp only [z_pow]
      ring_nf
      exact le_rfl
    by_contra hall
    push Not at hall
    obtain ⟨N, hN⟩ := exists_nat_gt (I_dini / B)
    have hsum_le := sum_dini_rpow_le_of_doubling hm hg hDini hz_pow0 hz_powd N
    have hsum_ge : (N : ℝ) * B ≤ ∑ k ∈ Finset.range N, (z_pow k / g (z_pow k)) ^ ((1 : ℝ) / m) := by
      calc
        (N : ℝ) * B = ∑ _k ∈ Finset.range N, B := by simp [nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, (z_pow k / g (z_pow k)) ^ ((1 : ℝ) / m) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact (hall (z_pow k) (by
              have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              simpa [z_pow] using this)).le
    have hNB : (N : ℝ) * B ≤ I_dini := hsum_ge.trans hsum_le
    rw [div_lt_iff₀ hB_pos] at hN
    linarith
  have hW₀_pos : 0 < W₀ := by linarith
  have hgW₀_pos : 0 < g W₀ := hg.pos_of_pos hW₀_pos
  have hgW₀_half : (1 / 2 : ℝ) * g W₀ ≤ g W₀ - g 0 := by
    have h1 : (W₀ / g W₀) ^ ((1 : ℝ) / m) ≤ (1 / (2 * g 0 + 1)) ^ ((1 : ℝ) / m) :=
      hW₀_B.trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg hW₀_pos.le hgW₀_pos.le) _) h1 hm_pos.le
    rw [← Real.rpow_mul (div_nonneg hW₀_pos.le hgW₀_pos.le),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * g 0 + 1)),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one,
      div_le_div_iff₀ hgW₀_pos (by positivity : (0 : ℝ) < 2 * g 0 + 1)] at h2
    have hW₀_g0 : 2 * g 0 ≤ W₀ * (2 * g 0 + 1) := by nlinarith
    linarith
  let δ_of : ℝ → ℝ := fun y ↦ C₁ * (y / g y) ^ ((1 : ℝ) / m)
  have hδ_le_one : ∀ {y : ℝ}, W₀ ≤ y → δ_of y ≤ 1 := by
    intro y hy
    have hy_pos : 0 < y := hW₀_pos.trans_le hy
    have hgy_pos : 0 < g y := hg.pos_of_pos hy_pos
    have hconv := hg.2.1.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (show y ∈ Ici 0 from hy_pos.le)
      (show 0 ≤ 1 - W₀ / y by rw [sub_nonneg, div_le_one hy_pos]; exact hy)
      (by positivity : 0 ≤ W₀ / y) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hy_pos.ne'] at hconv
    have hconv2 : g W₀ - g 0 ≤ (W₀ / y) * g y := by
      have : (1 - W₀ / y) * g 0 + (W₀ / y) * g y ≤ g 0 + (W₀ / y) * g y := by
        nlinarith [div_nonneg hW₀_pos.le hy_pos.le]
      linarith
    have hratio : y / g y ≤ 2 * (W₀ / g W₀) := by
      have h1 : (1 / 2 : ℝ) * g W₀ ≤ (W₀ / y) * g y := hgW₀_half.trans hconv2
      rw [div_le_iff₀ hgy_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * y / g W₀)
      have halg1 : (2 * y / g W₀) * ((1 / 2 : ℝ) * g W₀) = y := by
        field_simp [hgW₀_pos.ne']
      have halg2 : (2 * y / g W₀) * ((W₀ / y) * g y) = 2 * (W₀ / g W₀) * g y := by
        field_simp [hgW₀_pos.ne', hy_pos.ne']
      linarith
    have hrpow_le : (y / g y) ^ ((1 : ℝ) / m) ≤ (2 * (W₀ / g W₀)) ^ ((1 : ℝ) / m) :=
      Real.rpow_le_rpow (div_nonneg hy_pos.le hgy_pos.le) hratio (by positivity)
    rw [Real.mul_rpow (by norm_num) (div_nonneg hW₀_pos.le hgW₀_pos.le)] at hrpow_le
    have hB1 : (W₀ / g W₀) ^ ((1 : ℝ) / m) ≤ 1 / ((2 : ℝ) ^ ((1 : ℝ) / m) * C₁) :=
      hW₀_B.trans (min_le_left _ _)
    calc
      δ_of y = C₁ * (y / g y) ^ ((1 : ℝ) / m) := rfl
      _ ≤ C₁ * ((2 : ℝ) ^ ((1 : ℝ) / m) * (W₀ / g W₀) ^ ((1 : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left hrpow_le hC₁_pos.le
      _ ≤ C₁ * ((2 : ℝ) ^ ((1 : ℝ) / m) * (1 / ((2 : ℝ) ^ ((1 : ℝ) / m) * C₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB1 (by positivity)) hC₁_pos.le
      _ = 1 := by
          have h2m_ne : (2 : ℝ) ^ ((1 : ℝ) / m) ≠ 0 := by positivity
          field_simp [hC₁_pos.ne', h2m_ne]
  let R_start : ℝ := max 1 (W₀ / (C₀ * g ε / (2 : ℝ) ^ n))
  obtain ⟨r_init, hr_init_ge, hr_init_w⟩ := hfreq R_start
  have hr_init_one : 1 ≤ r_init := (le_max_left _ _).trans hr_init_ge
  have hr_init_pos : 0 < r_init := zero_lt_one.trans_le hr_init_one
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nonneg hr_init_pos)] at hr_init_w
  let R₀ : ℝ := 2 * r_init
  have hR₀_one : 1 ≤ R₀ := by linarith
  have hw_R₀ : W₀ ≤ w R₀ := by
    have h2r : R₀ = r_init + r_init := by ring
    rw [h2r]
    have hstep0 := hstep_w hr_init_pos hr_init_pos le_rfl
    have hg_ge : g ε ≤ g (w r_init) := hg.mono hε_pos.le hr_init_w
    have hrm_ge : r_init ≤ r_init ^ m := by
      simpa using pow_le_pow_right₀ hr_init_one hm
    have hbound : W₀ ≤ (C₀ * g ε / (2 : ℝ) ^ n) * r_init := by
      have h2 := (le_max_right (1 : ℝ) (W₀ / (C₀ * g ε / (2 : ℝ) ^ n))).trans hr_init_ge
      rwa [div_le_iff₀ hcε_pos, mul_comm] at h2
    calc
      W₀ ≤ (C₀ * g ε / (2 : ℝ) ^ n) * r_init := hbound
      _ ≤ (C₀ / (2 : ℝ) ^ n) * r_init ^ m * g (w r_init) := by
          have : (C₀ * g ε / (2 : ℝ) ^ n) * r_init =
              (C₀ / (2 : ℝ) ^ n) * r_init * g ε := by ring
          rw [this]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrm_ge (by positivity))
            hg_ge hgε_pos.le (mul_nonneg (by positivity) (pow_nonneg hr_init_pos.le m))
      _ ≤ w (r_init + r_init) := hstep0
  let R : ℕ → ℝ := Nat.rec R₀ fun _ prev ↦ prev + δ_of (w prev)
  have hR_succ : ∀ k : ℕ, R (k + 1) = R k + δ_of (w (R k)) := fun _ ↦ rfl
  have hdouble_step : ∀ {r : ℝ}, 1 ≤ r → W₀ ≤ w r →
      0 < δ_of (w r) ∧ δ_of (w r) ≤ 1 ∧ 2 * w r ≤ w (r + δ_of (w r)) := by
    intro r hr_one hwr
    have hwr_pos : 0 < w r := hW₀_pos.trans_le hwr
    have hgwr : 0 < g (w r) := hg.pos_of_pos hwr_pos
    have hδ_pos : 0 < δ_of (w r) :=
      mul_pos hC₁_pos (Real.rpow_pos_of_pos (div_pos hwr_pos hgwr) _)
    have hδ_le : δ_of (w r) ≤ 1 := hδ_le_one hwr
    have hstep := hstep_w (zero_lt_one.trans_le hr_one) hδ_pos (hδ_le.trans hr_one)
    refine ⟨hδ_pos, hδ_le, ?_⟩
    have hδm : (δ_of (w r)) ^ m = (2 : ℝ) ^ (n + 1) / C₀ * (w r / g (w r)) := by
      dsimp only [δ_of, C₁]
      rw [← Real.rpow_natCast,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (div_nonneg hwr_pos.le hgwr.le) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (div_nonneg hwr_pos.le hgwr.le),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one]
    rw [hδm] at hstep
    have halg : (C₀ / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + 1) / C₀ * (w r / g (w r))) *
        g (w r) = 2 * w r := by
      rw [pow_succ]
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hC₀_pos.ne', h2n_ne, hgwr.ne']
    linarith
  have hind : ∀ k : ℕ, 1 ≤ R k ∧ W₀ ≤ w (R k) ∧ 0 < δ_of (w (R k)) ∧
      δ_of (w (R k)) ≤ 1 ∧ 2 * w (R k) ≤ w (R (k + 1)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hδ0_pos, hδ0_le, hdouble0⟩ := hdouble_step hR₀_one hw_R₀
      exact ⟨hR₀_one, hw_R₀, hδ0_pos, hδ0_le, hdouble0⟩
    | succ k ih =>
      obtain ⟨hRk_one, _, hδk_pos, _, hdouble_k⟩ := ih
      have hRk1_one : 1 ≤ R (k + 1) := by
        rw [hR_succ]
        linarith
      have hwk1_ge : W₀ ≤ w (R (k + 1)) := by linarith
      obtain ⟨hδk1_pos, hδk1_le, hdouble_k1⟩ := hdouble_step hRk1_one hwk1_ge
      exact ⟨hRk1_one, hwk1_ge, hδk1_pos, hδk1_le, hdouble_k1⟩
  let δ : ℕ → ℝ := fun k ↦ δ_of (w (R k))
  have hsum_δ : Summable δ := by
    refine summable_of_sum_range_le (c := C₁ * I_dini)
      (fun k ↦ (hind k).2.2.1.le) fun N ↦ ?_
    have hle_sum : ∑ k ∈ Finset.range N, δ k =
        C₁ * ∑ k ∈ Finset.range N, (w (R k) / g (w (R k))) ^ ((1 : ℝ) / m) := by
      rw [Finset.mul_sum]
    have hdini_sum := sum_dini_rpow_le_of_doubling hm hg hDini
      (z := fun k ↦ w (R k)) (hW₀_two.trans (hind 0).2.1) (fun k ↦ (hind k).2.2.2.2) N
    rw [hle_sum]
    exact mul_le_mul_of_nonneg_left hdini_sum hC₁_pos.le
  let R_inf : ℝ := R₀ + ∑' k : ℕ, δ k
  have hR_eq_sum : ∀ k : ℕ, R k = R₀ + ∑ i ∈ Finset.range k, δ i := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      calc
        R (k + 1) = R k + δ k := rfl
        _ = (R₀ + ∑ i ∈ Finset.range k, δ i) + δ k := by rw [ih]
        _ = R₀ + ∑ i ∈ Finset.range (k + 1), δ i := by rw [Finset.sum_range_succ, add_assoc]
  have hR_le_inf : ∀ k : ℕ, R k ≤ R_inf := by
    intro k
    rw [hR_eq_sum]
    exact add_le_add_right (hsum_δ.sum_le_tsum (Finset.range k) fun i _ ↦ (hind i).2.2.1.le) R₀
  have hw_pow2 : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ w (R k) := by
    intro k
    induction k with
    | zero => simpa using hW₀_two.trans (hind 0).2.1
    | succ k ih =>
      calc
        (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
        _ ≤ 2 * w (R k) := by linarith
        _ ≤ w (R (k + 1)) := (hind k).2.2.2.2
  have hM_unbounded : ∀ k : ℕ, unitBallVolume n * (2 : ℝ) ^ (k + 1) ≤ M R_inf := by
    intro k
    have hRk_pos : 0 < R k := zero_lt_one.trans_le (hind k).1
    have hRk_pow1 : 1 ≤ (R k) ^ n := one_le_pow₀ (hind k).1
    have hMk_ge : unitBallVolume n * (2 : ℝ) ^ (k + 1) ≤ M (R k) := by
      have hw_def : M (R k) = unitBallVolume n * (R k) ^ n * w (R k) := by
        dsimp only [w]
        rw [mul_div_cancel₀ _ (mul_pos (unitBallVolume_pos hn) (pow_pos hRk_pos n)).ne']
      rw [hw_def]
      calc
        unitBallVolume n * (2 : ℝ) ^ (k + 1)
          = unitBallVolume n * 1 * (2 : ℝ) ^ (k + 1) := by ring
        _ ≤ unitBallVolume n * (R k) ^ n * w (R k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRk_pow1 (unitBallVolume_pos hn).le)
              (hw_pow2 k) (by positivity)
              (mul_nonneg (unitBallVolume_pos hn).le (pow_nonneg hRk_pos.le n))
    have hM_mono : M (R k) ≤ M R_inf := by
      refine setIntegral_mono_set ?_ (ae_of_all _ fun x ↦ abs_nonneg (u x))
        (ae_of_all _ fun x hx ↦ Metric.ball_subset_ball (hR_le_inf k) hx)
      exact ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 R_inf)).mono_set
        Metric.ball_subset_closedBall).norm
    exact hMk_ge.trans hM_mono
  obtain ⟨K, hK⟩ := exists_nat_gt (M R_inf / unitBallVolume n)
  have h2K : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := K)).trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have hcontra := hM_unbounded K
  rw [← le_div_iff₀' (unitBallVolume_pos hn)] at hcontra
  linarith

/-! ### Remark 2.1: The $1 \le n \le m$ Blow-Up Case -/

/-- **Remark 2.1**: When $1 \le n \le m$ and the upper Dini-type condition holds, every global weak
solution is trivial ($u = 0$ almost everywhere). -/
theorem remark_2_1_of_shell_estimate {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (hDini : DiniUpperCondition m g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume)
    (hL31 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      C₀ * (r₂ - r₁) ^ m * ballEnergy g u r₁ ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u x| ∂volume) :
    IsTrivialSolution u := by
  have hm : 1 ≤ m := hn.trans hnm
  by_contra hnt
  obtain ⟨r₀, hr₀_pos, hE₀_pos⟩ := exists_pos_ballEnergy_of_not_trivial hg hgu_loc hnt
  obtain ⟨C₀, hC₀_pos, hL31_all⟩ := hL31
  obtain ⟨C, σ, hC_pos, hσ_pos, hL32⟩ :=
    lemma_3_2_of_shell_estimate hn hm hg hu_loc hgu_loc ⟨C₀, hC₀_pos, hL31_all⟩
  have ht := theorem_3_1_of_shell_estimate hn hm hg hDini hu_loc hgu_loc ⟨C₀, hC₀_pos, hL31_all⟩
  let η : ℝ := σ * ballEnergy g u r₀
  have hη_pos : 0 < η := mul_pos hσ_pos hE₀_pos
  have hgη_pos : 0 < g η := hg.pos_of_pos hη_pos
  let c : ℝ := C₀ * C * g η / (2 : ℝ) ^ n
  have hc_pos : 0 < c := by positivity
  have ht2 : Tendsto (fun r : ℝ ↦ (1 / (2 * r) ^ n) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r), |u x| ∂volume)
      atTop (𝓝 0) :=
    ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hev := ht2.eventually (gt_mem_nhds hc_pos)
  obtain ⟨r, hr_lt, hr_ge⟩ := (hev.and (eventually_ge_atTop (max (2 * r₀) 1))).exists
  have hr_2r0 : 2 * r₀ ≤ r := (le_max_left _ _).trans hr_ge
  have hr_one : 1 ≤ r := (le_max_right _ _).trans hr_ge
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_one
  have hexp_nonpos : (n : ℝ) - m ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hnm)
  have hrpow_le_one : r ^ ((n : ℝ) - m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr_one hexp_nonpos
  have hrpow_pos : 0 < r ^ ((n : ℝ) - m) := Real.rpow_pos_of_pos hr_pos _
  have hE_half : ballEnergy g u r₀ ≤ ballEnergy g u (r / 2) :=
    ballEnergy_mono hg hgu_loc (by linarith)
  have harg_ge : η ≤ σ / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) := by
    have hσ_le : σ ≤ σ / r ^ ((n : ℝ) - m) := le_div_self hσ_pos.le hrpow_pos hrpow_le_one
    exact mul_le_mul hσ_le hE_half hE₀_pos.le (div_nonneg hσ_pos.le hrpow_pos.le)
  have hE_ge : C * g η * r ^ n ≤ ballEnergy g u r := by
    have h32 := hL32 r hr_pos
    have hg_ge : g η ≤ g (σ / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) :=
      hg.mono hη_pos.le harg_ge
    have hE_nonneg : 0 ≤ ballEnergy g u (r / 2) := ballEnergy_nonneg hg u (r / 2)
    have h1 : C * g η * r ^ n ≤
        C * r ^ n * g (σ / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) := by
      have : C * g η * r ^ n = C * r ^ n * g η := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hg_ge (mul_pos hC_pos (pow_pos hr_pos n)).le
    linarith
  have hshell := hL31_all r (2 * r) hr_pos (by linarith) le_rfl
  have h2r_sub : 2 * r - r = r := by ring
  rw [h2r_sub] at hshell
  have hint_2r : IntegrableOn (fun x ↦ |u x|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) volume :=
    ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * r))).mono_set
      Metric.ball_subset_closedBall).norm
  have hshell_le :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r), |u x| ∂volume :=
    setIntegral_mono_set hint_2r (ae_of_all _ fun x ↦ abs_nonneg (u x))
      (ae_of_all _ fun _ hx ↦ hx.1)
  have hrm_ge : 1 ≤ r ^ m := one_le_pow₀ hr_one
  have h2rn_pos : (0 : ℝ) < (2 * r) ^ n := pow_pos (by linarith) n
  have hlower : c ≤ (1 / (2 * r) ^ n) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r), |u x| ∂volume := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h2rn_pos]
    have halg : c * (2 * r) ^ n = C₀ * 1 * (C * g η * r ^ n) := by
      dsimp only [c]
      rw [mul_pow]
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n_ne]
    rw [halg]
    calc
      C₀ * 1 * (C * g η * r ^ n)
        ≤ C₀ * r ^ m * ballEnergy g u r :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrm_ge hC₀_pos.le)
            hE_ge (mul_nonneg (mul_nonneg hC_pos.le hgη_pos.le) (pow_nonneg hr_pos.le n))
            (mul_nonneg hC₀_pos.le (pow_nonneg hr_pos.le m))
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) \
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume := hshell
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r), |u x| ∂volume := hshell_le
  linarith

end Papers.arxiv_2312_17326
