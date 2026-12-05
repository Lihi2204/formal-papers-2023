module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Alireza Hosseini, Kamal
   Jamshidi, "An Alternative Approach to Inverse Z-Transform of Rational Functions",
   arXiv:2310.09808, https://arxiv.org/abs/2310.09808. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZTransform
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2310_09808.Combinatorics
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Rational Inverse Z-Transform Methods and Real Partial Fraction Decomposition

This module formalizes Sections 2 and 3.1--3.2 of Vaez--Hosseini--Jamshidi (`arXiv:2310.09808v1`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, under standard Lean axioms.

## Main declarations (`main.tex`, `arXiv:2310.09808v1`)

- Section 2.1 (`\eqref{calculating_residues}`, L92--95):
  `Papers.arxiv_2310_09808.residue_rational_mul_zpow`,
  `Papers.arxiv_2310_09808.tendsto_iteratedDeriv_rational_mul_zpow`.
- Section 2.2 (`\eqref{first terms}`, `\eqref{long_div_2}`, L101--110):
  `Papers.arxiv_2310_09808.long_division_vanishing_of_lt`,
  `Papers.arxiv_2310_09808.long_division_leading_coeff`.
- Section 2.3 (Table `\ref{tab:inverse_z_transforms}`, L121--154):
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_moreira_origin`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_moreira_real_single`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_moreira_real_multiple`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_moreira_complex_single`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_moreira_complex_multiple`.
- Section 2.4 (`\eqref{Juric1}`--`\eqref{Juric5}`, L156--184):
  `Papers.arxiv_2310_09808.juricCoeff`, `Papers.arxiv_2310_09808.juricCoeff_zero`,
  `Papers.arxiv_2310_09808.juricCoeff_one`, `Papers.arxiv_2310_09808.juricCoeff_two`,
  `Papers.arxiv_2310_09808.juric_partial_fraction`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_juric`,
  `Papers.arxiv_2310_09808.juric_inverse_zTransform`.
- Section 3 (Eq. `(18)`, L188--199):
  `Papers.arxiv_2310_09808.realLinearFactor`, `Papers.arxiv_2310_09808.realQuadFactor`,
  `Papers.arxiv_2310_09808.realQuadFactor_irreducible`,
  `Papers.arxiv_2310_09808.real_partial_fraction_existence`,
  `Papers.arxiv_2310_09808.real_partial_fraction_unique`,
  `Papers.arxiv_2310_09808.real_partial_fraction_eval_complex`.
- Section 3.2 (`\eqref{real_poles_1}`--`\eqref{real_poles_2}`, `\eqref{removal_of_u}`, L207--240):
  `Papers.arxiv_2310_09808.chen_chien_wu_unitStep_one`,
  `Papers.arxiv_2310_09808.chen_chien_wu_unitStep_shift`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_real_pole_pow`,
  `Papers.arxiv_2310_09808.real_pole_pow_eq_symm`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_real_pole_pow_symm`,
  `Papers.arxiv_2310_09808.tendsto_real_pole_coeff_zero`.

## Formalization Notes

- In `\eqref{calculating_residues}` (`main.tex` L94), the left-hand side writes
  $\mathrm{Res}_{z = z_k}(X(z) z^{n-1})$ with index $z_k$ while the right-hand side
  evaluates at $z_i$; the pole is $z_i$ throughout.
- In Section 2.4 (`main.tex` L171--174), $D_k(z)$ is printed as $(z - z_k)^{m_k} D(z)$ instead of
  the quotient $D(z) / (z - z_k)^{m_k} = \prod_{s \neq k} (z - z_s)^{m_s}$ (with removable
  singularity value $\lim_{z \to z_k} D(z) / (z - z_k)^{m_k}$ at $z = z_k$).
-/

@[expose] public section

namespace Papers.arxiv_2310_09808

open Filter Topology
open scoped Polynomial Finset ContDiff

/-! ### Section 2.1: Multiple-pole residue formula -/

private lemma analyticAt_poly_eval (P : ℂ[X]) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ P.eval z) z₀ := by
  have heq : (fun z ↦ P.eval z) = fun z ↦ ∑ i ∈ P.support, P.coeff i * z ^ i := by
    funext z; exact P.eval_eq_sum
  rw [heq]
  induction P.support using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact AnalyticAt.add (by fun_prop) ih

private lemma continuous_poly_eval (P : ℂ[X]) : Continuous (fun z ↦ P.eval z) :=
  continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_poly_eval P z).continuousAt

/-- **Multiple-pole residue formula (`\eqref{calculating_residues}`, Section 2.1):**
for $X(z) = N(z)/D(z)$ with $D(z) = (z - z_i)^m D_i(z)$, $m \ge 1$, $D_i(z_i) \ne 0$, and $n \ge 1$,
the residue of $X(z) z^{n-1}$ at $z_i$ equals
$\frac{1}{(m - 1)!} \frac{d^{m-1}}{dz^{m-1}}\big[(N(z)/D_i(z)) z^{n-1}\big]_{z = z_i}$. -/
theorem residue_rational_mul_zpow (N D D_i : ℂ[X]) (z_i : ℂ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hD : D = (Polynomial.X - Polynomial.C z_i) ^ m * D_i)
    (hDi : D_i.eval z_i ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ (N.eval z / D.eval z) * z ^ ((n : ℤ) - 1)) z_i =
      iteratedDeriv (m - 1) (fun z ↦ (N.eval z / D_i.eval z) * z ^ (n - 1)) z_i /
        ((m - 1).factorial : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ (N.eval z / D_i.eval z) * z ^ (n - 1)
  have hg : AnalyticAt ℂ g z_i :=
    ((analyticAt_poly_eval N z_i).div (analyticAt_poly_eval D_i z_i) hDi).mul (by fun_prop)
  have hcongr : (fun z ↦ (N.eval z / D.eval z) * z ^ ((n : ℤ) - 1)) =ᶠ[𝓝[≠] z_i]
      fun z ↦ g z / (z - z_i) ^ ((m - 1) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z - z_i ≠ 0 := sub_ne_zero.mpr hz
    rw [hD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, show (m - 1) + 1 = m by omega]
    dsimp only [g]; field_simp [hzne]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg (m - 1)]

/-- **Limit form of the multiple-pole residue formula (`\eqref{calculating_residues}`,
Section 2.1):**
as $z \to z_i$ ($z \ne z_i$), $\frac{1}{(m - 1)!}\frac{d^{m-1}}{dz^{m-1}}[(z - z_i)^m X(z) z^{n-1}]$
converges to $\mathrm{Res}_{z = z_i}(X(z) z^{n-1})$. -/
theorem tendsto_iteratedDeriv_rational_mul_zpow (N D D_i : ℂ[X]) (z_i : ℂ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hD : D = (Polynomial.X - Polynomial.C z_i) ^ m * D_i)
    (hDi : D_i.eval z_i ≠ 0) :
    Tendsto
      (fun z ↦
        iteratedDeriv (m - 1)
          (fun w ↦ (w - z_i) ^ m * ((N.eval w / D.eval w) * w ^ ((n : ℤ) - 1))) z /
          ((m - 1).factorial : ℂ))
      (𝓝[≠] z_i)
      (𝓝 (TauCeti.Contour.residue (fun z ↦ (N.eval z / D.eval z) * z ^ ((n : ℤ) - 1)) z_i)) := by
  let g : ℂ → ℂ := fun z ↦ (N.eval z / D_i.eval z) * z ^ (n - 1)
  have hg : AnalyticAt ℂ g z_i :=
    ((analyticAt_poly_eval N z_i).div (analyticAt_poly_eval D_i z_i) hDi).mul (by fun_prop)
  have hgan : ∀ k : ℕ, AnalyticAt ℂ (iteratedDeriv k g) z_i := by
    intro k; induction k with
    | zero => simpa only [iteratedDeriv_zero] using hg
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hcont : ContinuousAt (fun z ↦ iteratedDeriv (m - 1) g z / ((m - 1).factorial : ℂ)) z_i :=
    (hgan (m - 1)).continuousAt.div_const _
  rw [residue_rational_mul_zpow N D D_i z_i hm hn hD hDi]
  refine hcont.continuousWithinAt.tendsto.congr' ?_
  have hDi_ne : ∀ᶠ z in 𝓝 z_i, D_i.eval z ≠ 0 :=
    (analyticAt_poly_eval D_i z_i).continuousAt.eventually_ne hDi
  have hopen : IsOpen ({z : ℂ | D_i.eval z ≠ 0} ∩ ({z_i}ᶜ)) :=
    (isOpen_ne_fun (continuous_poly_eval D_i) continuous_const).inter isOpen_ne
  filter_upwards [nhdsWithin_le_nhds hDi_ne, self_mem_nhdsWithin] with z hzDi hzne
  have hev : (fun w ↦ (w - z_i) ^ m * ((N.eval w / D.eval w) * w ^ ((n : ℤ) - 1))) =ᶠ[𝓝 z] g := by
    filter_upwards [hopen.mem_nhds ⟨hzDi, hzne⟩] with w hw
    have hw_sub : w - z_i ≠ 0 := sub_ne_zero.mpr hw.2
    rw [hD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
      zpow_natCast]
    dsimp only [g]; field_simp [hw_sub, hw.1]
  rw [hev.iteratedDeriv_eq]

/-! ### Section 2.2: Long division initial terms -/

private noncomputable def revPoly (P : ℂ[X]) (p : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (p + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (p - i)

private lemma revPoly_eval_zero (P : ℂ[X]) (p : ℕ) :
    (revPoly P p).eval 0 = P.coeff p := by
  rw [revPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single p]
  · simp
  · intro i hi hip
    have hip_lt : i < p := by have := Finset.mem_range.mp hi; omega
    simp [Nat.sub_ne_zero_of_lt hip_lt]
  · intro hp_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) hp_not

private lemma mul_revPoly_eval_inv {P : ℂ[X]} {p : ℕ} (hP : P.natDegree ≤ p)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ p * (revPoly P p).eval z⁻¹ = P.eval z := by
  rw [revPoly, Polynomial.eval_finsetSum, Finset.mul_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow]
  have hpow : z ^ p = z ^ i * z ^ (p - i) := by rw [← pow_add, Nat.add_sub_of_le hip]
  have hzne : z ^ (p - i) ≠ 0 := pow_ne_zero _ hz
  calc
    z ^ p * (P.coeff i * (z ^ (p - i))⁻¹)
      = P.coeff i * (z ^ i * (z ^ (p - i) * (z ^ (p - i))⁻¹)) := by rw [hpow]; ring
    _ = P.coeff i * z ^ i := by rw [mul_inv_cancel₀ hzne, mul_one]

private lemma exists_rev_power_series (P Q : ℂ[X]) {p q : ℕ}
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hP_deg : P.natDegree ≤ p) (hpq : p ≤ q) :
    ∃ (c : ℕ → ℂ) (r' : ℝ),
      (∀ n < q - p, c n = 0) ∧
      c (q - p) = P.coeff p ∧
      Complex.HasUnilateralZTransformOn c (fun z ↦ P.eval z / Q.eval z) r' := by
  have hQ0 : (revPoly Q q).eval 0 = 1 := by
    rw [revPoly_eval_zero, ← hQ_deg, hQ_monic.coeff_natDegree]
  let g : ℂ → ℂ := fun w ↦ (revPoly P p).eval w / (revPoly Q q).eval w
  have hg : AnalyticAt ℂ g 0 :=
    ((analyticAt_poly_eval (revPoly P p) 0).div
      (analyticAt_poly_eval (revPoly Q q) 0) (by simp [hQ0]))
  obtain ⟨r_ball, hpg⟩ := hg.hasFPowerSeriesAt
  obtain ⟨δ, -, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpg.r_pos
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ_lt.1
  let coeffG : ℕ → ℂ := fun m ↦ iteratedDeriv m g 0 / (m.factorial : ℂ)
  let c : ℕ → ℂ := fun n ↦ if q - p ≤ n then coeffG (n - (q - p)) else 0
  have hc_lt : ∀ n < q - p, c n = 0 := by
    intro n hn; dsimp only [c]
    split_ifs
    · omega
    · rfl
  refine ⟨c, δ⁻¹, hc_lt, ?_, ?_⟩
  · dsimp only [c, coeffG]
    split_ifs
    · simp [g, revPoly_eval_zero, hQ0]
    · omega
  · rw [Complex.hasUnilateralZTransformOn_iff]
    refine ⟨inv_nonneg.mpr hδ_pos.le, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hδ_pos).trans hz
    have hzne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hinv_lt : ‖z⁻¹‖ < δ := by rw [norm_inv]; exact (inv_lt_comm₀ hδ_pos hz_pos).mp hz
    have hz_eball : z⁻¹ ∈ Metric.eball 0 r_ball := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hinv_lt).trans hδ_lt.2
    have hsum_g : HasSum (fun m : ℕ ↦ coeffG m * (z⁻¹) ^ m) (g z⁻¹) := by
      have hs := hpg.hasSum hz_eball
      rw [zero_add] at hs
      refine hs.congr_fun fun m ↦ ?_
      dsimp only [coeffG]
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
    have hsum_mul := hsum_g.mul_left ((z⁻¹) ^ (q - p))
    have hrhs : (z⁻¹) ^ (q - p) * g z⁻¹ = P.eval z / Q.eval z := by
      rw [← mul_revPoly_eval_inv hP_deg hzne, ← mul_revPoly_eval_inv hQ_deg.le hzne,
        ← div_mul_div_comm]
      congr 1
      have hq_split : z ^ q = z ^ p * z ^ (q - p) := by rw [← pow_add, Nat.add_sub_of_le hpq]
      rw [hq_split, inv_pow]; field_simp [pow_ne_zero p hzne, pow_ne_zero (q - p) hzne]
    rw [hrhs] at hsum_mul
    have hsum_shift : HasSum (fun m : ℕ ↦ c (m + (q - p)) * z ^ (-((m + (q - p) : ℕ) : ℤ)))
        (P.eval z / Q.eval z) := by
      refine hsum_mul.congr_fun fun m ↦ ?_
      dsimp only [c, coeffG]
      split_ifs
      · rw [Nat.add_sub_cancel, zpow_neg, zpow_natCast, pow_add, mul_inv_rev, ← inv_pow, ← inv_pow]
        exact mul_left_comm _ _ _
      · omega
    have hsum_full :=
      (hasSum_nat_add_iff (q - p) (f := fun n ↦ c n * z ^ (-(n : ℤ)))).mp hsum_shift
    have hinit_zero : ∑ i ∈ Finset.range (q - p), c i * z ^ (-(i : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hc_lt i (Finset.mem_range.mp hi), zero_mul]
    have hrhs_eq : P.eval z / Q.eval z + ∑ i ∈ Finset.range (q - p), c i * z ^ (-(i : ℤ)) =
        P.eval z / Q.eval z := by rw [hinit_zero, add_zero]
    exact (congrArg (HasSum (fun n ↦ c n * z ^ (-(n : ℤ)))) hrhs_eq).mp hsum_full

/-- **Long-division initial vanishing (`\eqref{first terms}`, Section 2.2):**
if $Q \in \mathbb{C}[X]$ is monic of degree $q$, $\deg P \le p < q$, and
$x : \mathbb{N} \to \mathbb{C}$ has unilateral Z-transform $P(z)/Q(z)$, then
$x[0] = x[1] = \dots = x[q - p - 1] = 0$. -/
theorem long_division_vanishing_of_lt {x : ℕ → ℂ} {P Q : ℂ[X]} {p q : ℕ} {r : ℝ}
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hP_deg : P.natDegree ≤ p) (hpq : p < q)
    (hx : Complex.HasUnilateralZTransformOn x (fun z ↦ P.eval z / Q.eval z) r) :
    ∀ n < q - p, x n = 0 := by
  obtain ⟨c, r', hc0, _, hc⟩ := exists_rev_power_series P Q hQ_monic hQ_deg hP_deg hpq.le
  intro n hn
  rw [hx.eq_of_forall_gt hc r' fun _ _ ↦ rfl]
  exact hc0 n hn

/-- **Long-division first nonzero term (`\eqref{long_div_2}`, Section 2.2):**
if $Q \in \mathbb{C}[X]$ is monic of degree $q$, $\deg P \le p \le q$, and
$x : \mathbb{N} \to \mathbb{C}$ has unilateral Z-transform $P(z)/Q(z)$, then
$x[q - p] = P.\mathrm{coeff}\ p$ ($= b_0$). -/
theorem long_division_leading_coeff {x : ℕ → ℂ} {P Q : ℂ[X]} {p q : ℕ} {r : ℝ}
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hP_deg : P.natDegree ≤ p) (hpq : p ≤ q)
    (hx : Complex.HasUnilateralZTransformOn x (fun z ↦ P.eval z / Q.eval z) r) :
    x (q - p) = P.coeff p := by
  obtain ⟨c, r', _, hcp, hc⟩ := exists_rev_power_series P Q hQ_monic hQ_deg hP_deg hpq
  rw [hx.eq_of_forall_gt hc r' fun _ _ ↦ rfl]
  exact hcp

/-! ### Section 2.3: Moreira--Basilio Table 1 -/

/-- **Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 1:**
$A / z^{n_0} \leftrightarrow A \delta[n - n_0]$ on $0 < \|z\|$. -/
theorem hasUnilateralZTransformOn_moreira_origin (A : ℂ) (n₀ : ℕ) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ A * Complex.unitImpulse ((n : ℤ) - n₀))
      (fun z ↦ A / z ^ n₀) 0 := by
  refine ((Complex.hasUnilateralZTransformOn_unitImpulse_sub n₀).const_mul A).congr fun z _ ↦ ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 2:**
$A z / (z - r) \leftrightarrow A r^n$ on $\|r\| < \|z\|$. -/
theorem hasUnilateralZTransformOn_moreira_real_single (A r : ℂ) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ A * r ^ n)
      (fun z ↦ A * z / (z - r)) ‖r‖ := by
  refine ((Complex.hasUnilateralZTransformOn_mul_inv_sub r).const_mul A).congr fun z _ ↦ ?_
  ring

/-- Bridge between the natural-number exponent $n + 1 - q$ and the integer exponent $n - q + 1$
with `fallingFact` in Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 3 (holding
for all $r \in \mathbb{C}$ and $n \in \mathbb{N}$ since `fallingFact` vanishes when $n < q - 1$). -/
theorem moreira_real_multiple_term_eq (A r : ℂ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    A * r ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
        ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)) =
      A * r ^ ((n : ℤ) - (q : ℤ) + 1) / ((q - 1).factorial : ℂ) *
        fallingFact (n : ℂ) (q - 1) := by
  rw [← fallingFact_def]
  by_cases hqn : q ≤ n + 1
  · have hexp : (n : ℤ) - (q : ℤ) + 1 = ((n + 1 - q : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  · have hlt : n < q - 1 := by omega
    have hff0 : fallingFact (n : ℂ) (q - 1) = 0 := by
      rw [fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
    rw [hff0, mul_zero, mul_zero]

/-- **Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 3:**
$A z / (z - r)^q \leftrightarrow \frac{A r^{n - q + 1}}{(q - 1)!} \prod_{i=0}^{q-2} (n - i)$
for $q \ge 1$ on $\|r\| < \|z\|$. -/
theorem hasUnilateralZTransformOn_moreira_real_multiple (A r : ℂ) {q : ℕ} (hq : 1 ≤ q) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ A * r ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
        ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)))
      (fun z ↦ A * z / (z - r) ^ q) ‖r‖ := by
  have hbase := (Complex.hasUnilateralZTransformOn_mul_inv_sub_pow hq r).const_mul A
  have htr : (fun z ↦ A * (z * (z - r)⁻¹ ^ q)) = fun z ↦ A * z / (z - r) ^ q := by
    funext z
    rw [div_eq_mul_inv, inv_pow, mul_assoc]
  have hseq : (fun n : ℕ ↦ A * ((Nat.choose n (q - 1) : ℂ) * r ^ (n + 1 - q))) =
      fun n : ℕ ↦ A * r ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
        ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)) := by
    funext n
    rw [← fallingFact_def, fallingFact_eq_factorial_mul_choose (R := ℂ) n (q - 1)]
    have hfac : (((q - 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  rwa [htr, hseq] at hbase

private lemma norm_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 4:**
$\frac{A e^{i\phi} z}{z - r e^{i\theta}} + \frac{A e^{-i\phi} z}{z - r e^{-i\theta}}
\leftrightarrow 2 A r^n \cos(n\theta + \phi)$ on $r < \|z\|$. -/
theorem hasUnilateralZTransformOn_moreira_complex_single (A r θ phi : ℝ) (hr : 0 ≤ r) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ 2 * (A : ℂ) * (r : ℂ) ^ n *
        Complex.cos ((n : ℂ) * (θ : ℂ) + (phi : ℂ)))
      (fun z ↦
        (A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I) * z /
            (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          (A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I) * z /
            (z - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)))
      r := by
  let p₁ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let p₂ : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  have hp₁ : ‖p₁‖ = r := norm_ofReal_mul_exp_mul_I hr θ
  have hp₂ : ‖p₂‖ = r := by
    simpa [p₂, Complex.ofReal_neg, neg_mul] using norm_ofReal_mul_exp_mul_I hr (-θ)
  have h₁ := hp₁ ▸ hasUnilateralZTransformOn_moreira_real_single
    ((A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)) p₁
  have h₂ := hp₂ ▸ hasUnilateralZTransformOn_moreira_real_single
    ((A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I)) p₂
  have hsum := h₁.add h₂
  have hseq : (fun n : ℕ ↦
      (A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I) * p₁ ^ n +
        (A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I) * p₂ ^ n) =
      fun n : ℕ ↦ 2 * (A : ℂ) * (r : ℂ) ^ n *
        Complex.cos ((n : ℂ) * (θ : ℂ) + (phi : ℂ)) := by
    funext n
    dsimp only [p₁, p₂]
    have hterm (x y : ℂ) : (A : ℂ) * Complex.exp x * ((r : ℂ) ^ n * Complex.exp y) =
        (A : ℂ) * (r : ℂ) ^ n * Complex.exp (x + y) := by rw [Complex.exp_add]; ring
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hterm, hterm, Complex.cos]
    have harg₁ : (phi : ℂ) * Complex.I + (n : ℂ) * ((θ : ℂ) * Complex.I) =
        ((n : ℂ) * (θ : ℂ) + (phi : ℂ)) * Complex.I := by ring
    have harg₂ : -(phi : ℂ) * Complex.I + (n : ℂ) * (-(θ : ℂ) * Complex.I) =
        -(((n : ℂ) * (θ : ℂ) + (phi : ℂ)) * Complex.I) := by ring
    rw [harg₁, harg₂, neg_mul]
    ring
  rwa [hseq] at hsum

/-- Bridge between the natural-number exponent $n + 1 - q$ and the integer exponent $n - q + 1$
with `fallingFact` in Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 5. -/
theorem moreira_complex_multiple_term_eq (A r θ phi : ℝ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    2 * (A : ℂ) * (r : ℂ) ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
        Complex.cos (((n + 1 - q : ℕ) : ℂ) * (θ : ℂ) + (phi : ℂ)) *
        ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)) =
      2 * (A : ℂ) * (r : ℂ) ^ ((n : ℤ) - (q : ℤ) + 1) / ((q - 1).factorial : ℂ) *
        Complex.cos ((((n : ℤ) - (q : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ) + (phi : ℂ)) *
        fallingFact (n : ℂ) (q - 1) := by
  rw [← fallingFact_def]
  by_cases hqn : q ≤ n + 1
  · have hexp : (n : ℤ) - (q : ℤ) + 1 = ((n + 1 - q : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, Int.cast_natCast]
  · have hlt : n < q - 1 := by omega
    have hff0 : fallingFact (n : ℂ) (q - 1) = 0 := by
      rw [fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
    rw [hff0, mul_zero, mul_zero]

/-- **Moreira--Basilio Table `\ref{tab:inverse_z_transforms}`, Row 5:**
$\frac{A e^{i\phi} z}{(z - r e^{i\theta})^q} + \frac{A e^{-i\phi} z}{(z - r e^{-i\theta})^q}
\leftrightarrow \frac{2 A r^{n - q + 1}}{(q - 1)!} \cos((n - q + 1)\theta + \phi)
\prod_{i=0}^{q-2} (n - i)$ for $q \ge 1$ on $r < \|z\|$. -/
theorem hasUnilateralZTransformOn_moreira_complex_multiple (A r θ phi : ℝ) (hr : 0 ≤ r)
    {q : ℕ} (hq : 1 ≤ q) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦
        2 * (A : ℂ) * (r : ℂ) ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
          Complex.cos (((n + 1 - q : ℕ) : ℂ) * (θ : ℂ) + (phi : ℂ)) *
          ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)))
      (fun z ↦
        (A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I) * z /
            (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ q +
          (A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I) * z /
            (z - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) ^ q)
      r := by
  let p₁ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let p₂ : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  have hp₁ : ‖p₁‖ = r := norm_ofReal_mul_exp_mul_I hr θ
  have hp₂ : ‖p₂‖ = r := by
    simpa [p₂, Complex.ofReal_neg, neg_mul] using norm_ofReal_mul_exp_mul_I hr (-θ)
  have h₁ := hp₁ ▸ hasUnilateralZTransformOn_moreira_real_multiple
    ((A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I)) p₁ hq
  have h₂ := hp₂ ▸ hasUnilateralZTransformOn_moreira_real_multiple
    ((A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I)) p₂ hq
  have hsum := h₁.add h₂
  have hseq : (fun n : ℕ ↦
      (A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I) * p₁ ^ (n + 1 - q) /
          ((q - 1).factorial : ℂ) *
          ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)) +
        (A : ℂ) * Complex.exp (-(phi : ℂ) * Complex.I) * p₂ ^ (n + 1 - q) /
          ((q - 1).factorial : ℂ) *
          ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ))) =
      fun n : ℕ ↦
        2 * (A : ℂ) * (r : ℂ) ^ (n + 1 - q) / ((q - 1).factorial : ℂ) *
          Complex.cos (((n + 1 - q : ℕ) : ℂ) * (θ : ℂ) + (phi : ℂ)) *
          ∏ i ∈ Finset.range (q - 1), ((n : ℂ) - (i : ℂ)) := by
    funext n
    set m := n + 1 - q
    dsimp only [p₁, p₂]
    have hterm (x y : ℂ) : (A : ℂ) * Complex.exp x * ((r : ℂ) ^ m * Complex.exp y) =
        (A : ℂ) * (r : ℂ) ^ m * Complex.exp (x + y) := by rw [Complex.exp_add]; ring
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hterm, hterm, Complex.cos]
    have harg₁ : (phi : ℂ) * Complex.I + (m : ℂ) * ((θ : ℂ) * Complex.I) =
        ((m : ℂ) * (θ : ℂ) + (phi : ℂ)) * Complex.I := by ring
    have harg₂ : -(phi : ℂ) * Complex.I + (m : ℂ) * (-(θ : ℂ) * Complex.I) =
        -(((m : ℂ) * (θ : ℂ) + (phi : ℂ)) * Complex.I) := by ring
    rw [harg₁, harg₂, neg_mul]
    ring
  rwa [hseq] at hsum

/-! ### Section 2.4: Jurić's method -/

/-- **Jurić recursive partial-fraction coefficient (`\eqref{Juric2}`, Section 2.4):**
for polynomials $N, D_k \in \mathbb{C}[X]$ and a pole $z_k \in \mathbb{C}$,
$$c_{k, j} = \frac{1}{j! D_k(z_k)}
\left(N^{(j)}(z_k) - \sum_{l=0}^{j-1} c_{k, l} (j)_l D_k^{(j - l)}(z_k)\right).$$ -/
noncomputable def juricCoeff (N D_k : ℂ[X]) (z_k : ℂ) : ℕ → ℂ
  | j =>
    ((j.factorial : ℂ) * D_k.eval z_k)⁻¹ *
      (iteratedDeriv j (fun z ↦ N.eval z) z_k -
        ∑ l ∈ (Finset.range j).attach,
          juricCoeff N D_k z_k l.1 * fallingFact (j : ℂ) l.1 *
            iteratedDeriv (j - l.1) (fun z ↦ D_k.eval z) z_k)
termination_by j => j
decreasing_by
  exact Finset.mem_range.mp l.2

/-- Unfolding recurrence for `juricCoeff` (`\eqref{Juric2}`). -/
theorem juricCoeff_eq (N D_k : ℂ[X]) (z_k : ℂ) (j : ℕ) :
    juricCoeff N D_k z_k j =
      (iteratedDeriv j (fun z ↦ N.eval z) z_k -
        ∑ l ∈ Finset.range j,
          juricCoeff N D_k z_k l * fallingFact (j : ℂ) l *
            iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k) /
        ((j.factorial : ℂ) * D_k.eval z_k) := by
  conv_lhs => rw [juricCoeff]
  rw [Finset.sum_attach (Finset.range j)
    (fun l ↦ juricCoeff N D_k z_k l * fallingFact (j : ℂ) l *
      iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k),
    div_eq_inv_mul]

/-- Closed form for $c_{k, 0}$ (`\eqref{Juric3}`, Section 2.4): $c_{k, 0} = N(z_k) / D_k(z_k)$. -/
theorem juricCoeff_zero (N D_k : ℂ[X]) (z_k : ℂ) :
    juricCoeff N D_k z_k 0 = N.eval z_k / D_k.eval z_k := by
  rw [juricCoeff_eq]
  simp

/-- Closed form for $c_{k, 1}$ (`\eqref{Juric4}`, Section 2.4):
$c_{k, 1} = (N'(z_k) - c_{k, 0} D_k'(z_k)) / D_k(z_k)$. -/
theorem juricCoeff_one (N D_k : ℂ[X]) (z_k : ℂ) :
    juricCoeff N D_k z_k 1 =
      (deriv (fun z ↦ N.eval z) z_k -
        juricCoeff N D_k z_k 0 * deriv (fun z ↦ D_k.eval z) z_k) / D_k.eval z_k := by
  rw [juricCoeff_eq]
  simp [iteratedDeriv_one]

/-- Closed form for $c_{k, 2}$ (`\eqref{Juric5}`, Section 2.4):
$c_{k, 2} = (N''(z_k) - c_{k, 0} D_k''(z_k) - 2 c_{k, 1} D_k'(z_k)) / (2 D_k(z_k))$. -/
theorem juricCoeff_two (N D_k : ℂ[X]) (z_k : ℂ) :
    juricCoeff N D_k z_k 2 =
      (iteratedDeriv 2 (fun z ↦ N.eval z) z_k -
        juricCoeff N D_k z_k 0 * iteratedDeriv 2 (fun z ↦ D_k.eval z) z_k -
        2 * juricCoeff N D_k z_k 1 * deriv (fun z ↦ D_k.eval z) z_k) /
        (2 * D_k.eval z_k) := by
  rw [juricCoeff_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_ofNat, fallingFact_zero, mul_one, tsub_zero, fallingFact_one,
    Nat.reduceSub, iteratedDeriv_one, Nat.factorial_two]
  ring

/-- Taylor-derivative characterization of `juricCoeff`: whenever $D_k(z_k) \ne 0$,
$c_{k, j} = \frac{1}{j!} \frac{d^j}{dz^j}\big[N(z) / D_k(z)\big]_{z = z_k}$. -/
theorem juricCoeff_eq_iteratedDeriv_div (N D_k : ℂ[X]) {z_k : ℂ}
    (hDk : D_k.eval z_k ≠ 0) (j : ℕ) :
    juricCoeff N D_k z_k j =
      iteratedDeriv j (fun z ↦ N.eval z / D_k.eval z) z_k / (j.factorial : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ N.eval z / D_k.eval z
  have hg : AnalyticAt ℂ g z_k :=
    (analyticAt_poly_eval N z_k).div (analyticAt_poly_eval D_k z_k) hDk
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hev : (fun z ↦ N.eval z) =ᶠ[𝓝 z_k] fun z ↦ D_k.eval z * g z := by
      filter_upwards [(analyticAt_poly_eval D_k z_k).continuousAt.eventually_ne hDk] with z hz
      dsimp only [g]
      field_simp [hz]
    have hleib := iteratedDeriv_fun_mul (n := j) (x := z_k)
      (analyticAt_poly_eval D_k z_k).contDiffAt hg.contDiffAt
    rw [juricCoeff_eq, hev.iteratedDeriv_eq, hleib, ← Finset.sum_range_reflect,
      Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    dsimp only [g]
    have hsum_eq :
        ∑ l ∈ Finset.range j,
          juricCoeff N D_k z_k l * fallingFact (j : ℂ) l *
            iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k =
        ∑ l ∈ Finset.range j,
          (Nat.choose j (j - l) : ℂ) * iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k *
            iteratedDeriv (j - (j - l)) (fun z ↦ N.eval z / D_k.eval z) z_k := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l < j := Finset.mem_range.mp hl
      have hfac : ((l.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hdesc : fallingFact (j : ℂ) l = (Nat.choose j l : ℂ) * (l.factorial : ℂ) := by
        rw [fallingFact_eq_factorial_mul_choose, mul_comm]
      rw [ih l hlj, hdesc, Nat.sub_sub_self hlj.le, Nat.choose_symm hlj.le]
      field_simp [hfac]
    have hcancel :
        (∑ l ∈ Finset.range j,
          (Nat.choose j (j - l) : ℂ) * iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k *
            iteratedDeriv (j - (j - l)) (fun z ↦ N.eval z / D_k.eval z) z_k) +
          (Nat.choose j (j - j) : ℂ) * iteratedDeriv (j - j) (fun z ↦ D_k.eval z) z_k *
            iteratedDeriv (j - (j - j)) (fun z ↦ N.eval z / D_k.eval z) z_k -
        ∑ l ∈ Finset.range j,
          juricCoeff N D_k z_k l * fallingFact (j : ℂ) l *
            iteratedDeriv (j - l) (fun z ↦ D_k.eval z) z_k =
        (Nat.choose j 0 : ℂ) * iteratedDeriv 0 (fun z ↦ D_k.eval z) z_k *
          iteratedDeriv j (fun z ↦ N.eval z / D_k.eval z) z_k := by
      rw [hsum_eq, Nat.sub_self, Nat.sub_zero]; ring
    rw [hcancel]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero]
    have hjfac : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hjfac, hDk]

private lemma juric_partial_fraction_exists {ι : Type*} (s : Finset ι)
    (N : ℂ[X]) (poles : ι → ℂ) (mult : ι → ℕ)
    (hinj : Set.InjOn poles s) (_hmult : ∀ k ∈ s, 1 ≤ mult k)
    (hdeg : N.natDegree < ∑ k ∈ s, mult k) :
    ∃ a : ι → ℕ → ℂ, ∀ w : ℂ, (∀ k ∈ s, w ≠ poles k) →
      N.eval w / (∏ k ∈ s, (w - poles k) ^ mult k) =
        ∑ k ∈ s, ∑ j ∈ Finset.range (mult k), a k j / (w - poles k) ^ (mult k - j) := by
  classical
  let g : ι → ℂ[X] := fun k ↦ Polynomial.X - Polynomial.C (poles k)
  have hg_monic : ∀ k ∈ s, (g k).Monic := fun k _ ↦ Polynomial.monic_X_sub_C _
  have hgg : Set.Pairwise s fun i j ↦ IsCoprime (g i) (g j) := fun i hi j hj hij ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (hinj hi hj h)))
  obtain ⟨q, r, hr_deg, hpoly⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow N hg_monic hgg mult
  have hq_zero : q = 0 := by
    by_contra hq_ne
    let D_poly : ℂ[X] := ∏ k ∈ s, (g k) ^ mult k
    have hD_monic : D_poly.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k hk ↦ (hg_monic k hk).pow _
    have hD_deg : D_poly.natDegree = ∑ k ∈ s, mult k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k hk ↦ (hg_monic k hk).pow _]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [(hg_monic k hk).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hrem_deg : (∑ k ∈ s, ∑ j : Fin (mult k),
        r k j * (g k) ^ j.1 * ∏ i ∈ s.erase k, (g i) ^ mult i).degree < D_poly.degree := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Polynomial.degree_eq_natDegree hD_monic.ne_zero]
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ ↦ ?_
      by_cases hr0 : r k j = 0
      · simp [hr0]
      · have herase_monic : (∏ i ∈ s.erase k, (g i) ^ mult i).Monic :=
          Polynomial.monic_prod_of_monic _ _
            fun i hi ↦ (hg_monic i (Finset.mem_of_mem_erase hi)).pow _
        have herase_deg : (∏ i ∈ s.erase k, (g i) ^ mult i).natDegree =
            ∑ i ∈ s.erase k, mult i := by
          rw [Polynomial.natDegree_prod_of_monic _ _
            fun i hi ↦ (hg_monic i (Finset.mem_of_mem_erase hi)).pow _]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [(hg_monic i (Finset.mem_of_mem_erase hi)).natDegree_pow,
              Polynomial.natDegree_X_sub_C, mul_one]
        have hrj_lt : (r k j).degree < 1 := (Polynomial.degree_X_sub_C (poles k)) ▸ hr_deg k hk j
        rw [Polynomial.degree_eq_natDegree hr0] at hrj_lt
        have hrj_ndeg : (r k j).natDegree < 1 := WithBot.coe_lt_coe.mp hrj_lt
        have hterm_ne : r k j * (g k) ^ j.1 * ∏ i ∈ s.erase k, (g i) ^ mult i ≠ 0 :=
          mul_ne_zero (mul_ne_zero hr0 ((hg_monic k hk).pow j.1).ne_zero) herase_monic.ne_zero
        rw [Polynomial.degree_eq_natDegree hterm_ne]
        refine WithBot.coe_lt_coe.mpr ?_
        rw [hD_deg, ← Finset.add_sum_erase s mult hk]
        calc
          (r k j * (g k) ^ (j : ℕ) * ∏ i ∈ s.erase k, (g i) ^ mult i).natDegree
            ≤ (r k j * (g k) ^ (j : ℕ)).natDegree +
                (∏ i ∈ s.erase k, (g i) ^ mult i).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (r k j).natDegree + ((g k) ^ (j : ℕ)).natDegree +
                ∑ i ∈ s.erase k, mult i := by
              rw [herase_deg]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ < mult k + ∑ i ∈ s.erase k, mult i := by
              have h3 : ((g k) ^ (j : ℕ)).natDegree = (j : ℕ) := by
                rw [(hg_monic k hk).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              have hj_lt : (j : ℕ) < mult k := j.2
              omega
    have hqD_deg : (q * D_poly).degree = q.degree + D_poly.degree := Polynomial.degree_mul
    have hN_deg : N.degree = (q * D_poly).degree := by
      rw [hpoly]
      exact Polynomial.degree_add_eq_left_of_degree_lt (hqD_deg ▸
        lt_of_lt_of_le hrem_deg (le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hq_ne)))
    have hlt_deg : N.degree < D_poly.degree := by
      by_cases hN0 : N = 0
      · subst hN0; simp [Polynomial.degree_eq_natDegree hD_monic.ne_zero]
      · rw [Polynomial.degree_eq_natDegree hN0, Polynomial.degree_eq_natDegree hD_monic.ne_zero,
          hD_deg]
        exact WithBot.coe_lt_coe.mpr hdeg
    rw [hN_deg, hqD_deg] at hlt_deg
    exact absurd hlt_deg (not_lt_of_ge
      (le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hq_ne)))
  refine ⟨fun k j ↦ if h : j < mult k then (r k ⟨j, h⟩).coeff 0 else 0, ?_⟩
  intro w hw
  have heval := congrArg (Polynomial.eval w) hpoly
  rw [hq_zero, zero_mul, zero_add] at heval
  simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
  rw [heval, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  dsimp only
  rw [dite_eq_left j.2]
  have hr_lt : (r k j).degree < 1 := (Polynomial.degree_X_sub_C (poles k)) ▸ hr_deg k hk j
  have hr_eval : (r k j).eval w = (r k j).coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 1)]
    · simp
    · by_cases hr0 : r k j = 0
      · simp [hr0]
      · rw [Polynomial.degree_eq_natDegree hr0] at hr_lt
        have : (r k j).natDegree < 1 := WithBot.coe_lt_coe.mp hr_lt
        omega
  rw [hr_eval, ← Finset.mul_prod_erase s _ hk]
  have herase_ne : (∏ i ∈ s.erase k, (w - poles i) ^ mult i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      pow_ne_zero _ (sub_ne_zero.mpr (hw i (Finset.mem_of_mem_erase hi)))
  have hw_sub : w - poles k ≠ 0 := sub_ne_zero.mpr (hw k hk)
  have hexp_split : (w - poles k) ^ mult k =
      (w - poles k) ^ (j : ℕ) * (w - poles k) ^ (mult k - (j : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le j.2.le]
  rw [hexp_split]; field_simp [herase_ne, hw_sub]

private lemma residue_pow_sub_mul_const_div_pow_sub (c z₀ : ℂ) (p q : ℕ) :
    TauCeti.Contour.residue (fun w ↦ (w - z₀) ^ p * (c / (w - z₀) ^ q)) z₀ =
      if q = p + 1 then c else 0 := by
  by_cases hqp : q ≤ p
  · have han : AnalyticAt ℂ (fun w ↦ (w - z₀) ^ (p - q) * c) z₀ := by fun_prop
    have hcongr : (fun w ↦ (w - z₀) ^ p * (c / (w - z₀) ^ q)) =ᶠ[𝓝[≠] z₀]
        fun w ↦ (w - z₀) ^ (p - q) * c := by
      filter_upwards [self_mem_nhdsWithin] with w hne
      have hw : w - z₀ ≠ 0 := sub_ne_zero.mpr hne
      conv_lhs => rw [show p = (p - q) + q by omega, pow_add]
      field_simp [hw]
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
      TauCeti.Contour.residue_eq_zero_of_analyticAt han, ite_eq_right (by omega)]
  · set d := q - p - 1
    have hcongr : (fun w ↦ (w - z₀) ^ p * (c / (w - z₀) ^ q)) =ᶠ[𝓝[≠] z₀]
        fun w ↦ c / (w - z₀) ^ (d + 1) := by
      filter_upwards [self_mem_nhdsWithin] with w hne
      have hw : w - z₀ ≠ 0 := sub_ne_zero.mpr hne
      rw [show q = p + (d + 1) by omega, pow_add]
      field_simp [hw]
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr, TauCeti.Contour.residue_const_div_sub_pow]
    by_cases hd : d = 0
    · simp [hd, show q = p + 1 by omega]
    · simp [hd, show q ≠ p + 1 by omega]

/-- **Jurić partial fraction identity (Section 2.4):**
for a strictly proper rational function $N(z) / \prod_{k \in s} (z - z_k)^{m_k}$ with distinct
poles $z_k$ of multiplicities $m_k \ge 1$ and
$D_k(z) = \prod_{i \in s \setminus \{k\}} (z - z_i)^{m_i}$,
$$\frac{N(z)}{\prod_{k \in s} (z - z_k)^{m_k}} =
\sum_{k \in s} \sum_{j = 0}^{m_k - 1} \frac{c_{k, j}}{(z - z_k)^{m_k - j}}.$$ -/
theorem juric_partial_fraction {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (N : ℂ[X]) (poles : ι → ℂ) (mult : ι → ℕ)
    (hinj : Set.InjOn poles s) (hmult : ∀ k ∈ s, 1 ≤ mult k)
    (hdeg : N.natDegree < ∑ k ∈ s, mult k)
    {z : ℂ} (hz : ∀ k ∈ s, z ≠ poles k) :
    N.eval z / (∏ k ∈ s, (z - poles k) ^ mult k) =
      ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
        juricCoeff N (∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
            (poles k) j / (z - poles k) ^ (mult k - j) := by
  obtain ⟨a, ha⟩ := juric_partial_fraction_exists s N poles mult hinj hmult hdeg
  have hcoeff : ∀ k₀ ∈ s, ∀ j₀ ∈ Finset.range (mult k₀), a k₀ j₀ =
      juricCoeff N (∏ i ∈ s.erase k₀, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
        (poles k₀) j₀ := by
    intro k₀ hk₀ j₀ hj₀
    have hj₀_lt : j₀ < mult k₀ := Finset.mem_range.mp hj₀
    let D_k₀ : ℂ[X] := ∏ i ∈ s.erase k₀, (Polynomial.X - Polynomial.C (poles i)) ^ mult i
    have hDk₀_ne : D_k₀.eval (poles k₀) ≠ 0 := by
      dsimp only [D_k₀]; rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦
        (Finset.ne_of_mem_erase hi) (hinj (Finset.mem_of_mem_erase hi) hk₀ h.symm))
    let m₀ := mult k₀ - (j₀ + 1)
    have hm₀_eq : m₀ + (j₀ + 1) = mult k₀ := Nat.sub_add_cancel hj₀_lt
    have hopen : IsOpen (⋂ k ∈ s.erase k₀, {w : ℂ | w ≠ poles k}) :=
      isOpen_biInter_finset fun _ _ ↦ isOpen_ne
    have hmem_open : poles k₀ ∈ ⋂ k ∈ s.erase k₀, {w : ℂ | w ≠ poles k} :=
      Set.mem_iInter₂.mpr fun i hi h ↦
        (Finset.ne_of_mem_erase hi) (hinj (Finset.mem_of_mem_erase hi) hk₀ h.symm)
    have hlhs_eq : (fun w ↦ (w - poles k₀) ^ m₀ * (N.eval w / (∏ k ∈ s, (w - poles k) ^ mult k)))
        =ᶠ[𝓝[≠] (poles k₀)] fun w ↦ (N.eval w / D_k₀.eval w) / (w - poles k₀) ^ (j₀ + 1) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem_open), self_mem_nhdsWithin] with
        w hw hne
      have hw_sub : w - poles k₀ ≠ 0 := sub_ne_zero.mpr hne
      rw [← Finset.mul_prod_erase s _ hk₀]
      have hDk_eval : (∏ i ∈ s.erase k₀, (w - poles i) ^ mult i) = D_k₀.eval w := by
        dsimp only [D_k₀]; simp [Polynomial.eval_prod]
      have hpow_eq : (w - poles k₀) ^ mult k₀ =
          (w - poles k₀) ^ m₀ * (w - poles k₀) ^ (j₀ + 1) := by
        rw [← pow_add]; congr 1; exact hm₀_eq.symm
      rw [hDk_eval, hpow_eq]; field_simp [hw_sub]
    have hrhs_eq : (fun w ↦ (w - poles k₀) ^ m₀ * (N.eval w / (∏ k ∈ s, (w - poles k) ^ mult k)))
        =ᶠ[𝓝[≠] (poles k₀)] fun w ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
          (w - poles k₀) ^ m₀ * (a k j / (w - poles k) ^ (mult k - j)) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem_open), self_mem_nhdsWithin] with
        w hw hne
      have hw_all : ∀ k ∈ s, w ≠ poles k := fun k hk ↦ by
        by_cases hkk₀ : k = k₀
        · subst hkk₀; exact hne
        · exact Set.mem_iInter₂.mp hw k (Finset.mem_erase.mpr ⟨hkk₀, hk⟩)
      rw [ha w hw_all, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    have hres_lhs : TauCeti.Contour.residue
        (fun w ↦ (N.eval w / D_k₀.eval w) / (w - poles k₀) ^ (j₀ + 1)) (poles k₀) =
        juricCoeff N D_k₀ (poles k₀) j₀ := by
      have hg_an : AnalyticAt ℂ (fun w ↦ N.eval w / D_k₀.eval w) (poles k₀) :=
        (analyticAt_poly_eval N (poles k₀)).div (analyticAt_poly_eval D_k₀ (poles k₀)) hDk₀_ne
      rw [TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an j₀,
        juricCoeff_eq_iteratedDeriv_div N D_k₀ hDk₀_ne j₀]
    have hres_rhs : TauCeti.Contour.residue (fun w ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
        (w - poles k₀) ^ m₀ * (a k j / (w - poles k) ^ (mult k - j))) (poles k₀) = a k₀ j₀ := by
      let f : ι → ℕ → ℂ → ℂ := fun k j w ↦
        (w - poles k₀) ^ m₀ * (a k j / (w - poles k) ^ (mult k - j))
      have hmero_outer : ∀ k ∈ s, MeromorphicAt (fun w ↦ ∑ j ∈ Finset.range (mult k), f k j w)
          (poles k₀) := fun k _ ↦ by
        rw [show (fun w ↦ ∑ j ∈ Finset.range (mult k), f k j w) =
          ∑ j ∈ Finset.range (mult k), f k j by funext w; simp]
        exact MeromorphicAt.sum fun j _ ↦ by dsimp [f]; fun_prop
      rw [show (fun w ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k), f k j w) =
            ∑ k ∈ s, fun w ↦ ∑ j ∈ Finset.range (mult k), f k j w by funext w; simp,
        TauCeti.Contour.residue_sum s hmero_outer, Finset.sum_eq_single k₀]
      · have hmero_inner : ∀ j ∈ Finset.range (mult k₀), MeromorphicAt (f k₀ j) (poles k₀) :=
          fun j _ ↦ by dsimp [f]; fun_prop
        rw [show (fun w ↦ ∑ j ∈ Finset.range (mult k₀), f k₀ j w) =
              ∑ j ∈ Finset.range (mult k₀), f k₀ j by funext w; simp,
          TauCeti.Contour.residue_sum (Finset.range (mult k₀)) hmero_inner,
          Finset.sum_eq_single j₀]
        · dsimp only [f]; rw [residue_pow_sub_mul_const_div_pow_sub]
          split_ifs with h
          · rfl
          · exfalso; dsimp only [m₀] at h; omega
        · intro j hj hjj₀
          have hj_lt : j < mult k₀ := Finset.mem_range.mp hj
          dsimp only [f]; rw [residue_pow_sub_mul_const_div_pow_sub]
          split_ifs with h
          · exfalso; dsimp only [m₀] at h; omega
          · rfl
        · intro hj₀_not; exact absurd hj₀ hj₀_not
      · intro k hk hkk₀
        have hsub_ne : poles k₀ - poles k ≠ 0 := sub_ne_zero.mpr fun h ↦ hkk₀ (hinj hk₀ hk h).symm
        have han : AnalyticAt ℂ (fun w ↦ ∑ j ∈ Finset.range (mult k), f k j w) (poles k₀) := by
          induction (Finset.range (mult k)) using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact analyticAt_const
          | insert j t hjt ih =>
            simp only [Finset.sum_insert hjt]
            refine AnalyticAt.add ?_ ih
            dsimp [f]; fun_prop (disch := exact pow_ne_zero _ hsub_ne)
        exact TauCeti.Contour.residue_eq_zero_of_analyticAt han
      · intro hk₀_not; exact absurd hk₀ hk₀_not
    have hcongr_res := (TauCeti.Contour.residue_congr_nhdsNE hlhs_eq).symm.trans
      (TauCeti.Contour.residue_congr_nhdsNE hrhs_eq)
    rw [hres_lhs, hres_rhs] at hcongr_res; exact hcongr_res.symm
  rw [ha z hz]
  exact Finset.sum_congr rfl fun k₀ hk₀ ↦ Finset.sum_congr rfl fun j₀ hj₀ ↦
    by rw [hcoeff k₀ hk₀ j₀ hj₀]

/-- **Jurić inverse-Z-transform basis kernel (`\eqref{Juric1}`, Section 2.4):**
equals $\binom{n}{j} z_k^{n - j}$ when $z_k \ne 0$, and $\delta[n - j]$ when $z_k = 0$. -/
noncomputable def juricBasis (z_k : ℂ) (j n : ℕ) : ℂ :=
  if z_k = 0 then Complex.unitImpulse ((n : ℤ) - j)
  else (Nat.choose n j : ℂ) * z_k ^ (n - j)

/-- Unfolding identity for `juricBasis`. -/
theorem juricBasis_def (z_k : ℂ) (j n : ℕ) :
    juricBasis z_k j n =
      if z_k = 0 then Complex.unitImpulse ((n : ℤ) - j)
      else (Nat.choose n j : ℂ) * z_k ^ (n - j) := rfl

private lemma hasUnilateralZTransformOn_juricBasis (z_k : ℂ) (j : ℕ) :
    Complex.HasUnilateralZTransformOn (juricBasis z_k j)
      (fun z ↦ z / (z - z_k) ^ (j + 1)) ‖z_k‖ := by
  by_cases hz₀ : z_k = 0
  · subst hz₀; rw [norm_zero]
    have hbase := hasUnilateralZTransformOn_moreira_origin 1 j
    have hseq : (fun n : ℕ ↦ 1 * Complex.unitImpulse ((n : ℤ) - j)) = juricBasis 0 j := by
      funext n; simp [juricBasis_def]
    rw [hseq] at hbase
    refine hbase.congr fun z hz ↦ ?_
    have hzne : z ≠ 0 := norm_pos_iff.mp hz
    simp only [sub_zero, pow_succ']; field_simp [hzne]
  · have hbase := Complex.hasUnilateralZTransformOn_mul_inv_sub_pow (q := j + 1) (by omega) z_k
    rw [Complex.hasUnilateralZTransformOn_iff]
    refine ⟨hbase.r_nonneg, fun z hz ↦ ?_⟩
    have htr : z * (z - z_k)⁻¹ ^ (j + 1) = z / (z - z_k) ^ (j + 1) := by
      rw [div_eq_mul_inv, inv_pow]
    refine (htr ▸ hbase.hasSum hz).congr_fun fun n ↦ ?_
    simp [juricBasis_def, hz₀]

/-- **Forward unilateral Z-transform of the Jurić expansion (`\eqref{Juric1}`, Section 2.4):**
if $N(z) / D(z) = N(z) / \prod_{k \in s} (z - z_k)^{m_k}$ is strictly proper with distinct poles
$z_k$ of multiplicities $m_k \ge 1$, then the Jurić series
$x_{\mathrm{J}}[n] = \sum_{k \in s} \sum_{j = 0}^{m_k - 1} c_{k, m_k - 1 - j}\,
\mathrm{juricBasis}(z_k, j, n)$
has unilateral Z-transform $z \mapsto z \cdot (N(z) / D(z))$ on $\sum_{k \in s} \|z_k\| < \|z\|$. -/
theorem hasUnilateralZTransformOn_juric {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (N : ℂ[X]) (poles : ι → ℂ) (mult : ι → ℕ)
    (hinj : Set.InjOn poles s) (hmult : ∀ k ∈ s, 1 ≤ mult k)
    (hdeg : N.natDegree < ∑ k ∈ s, mult k) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
        juricCoeff N
            (∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
            (poles k) (mult k - 1 - j) *
          juricBasis (poles k) j n)
      (fun z ↦ z * (N.eval z / (∏ k ∈ s, (z - poles k) ^ mult k)))
      (∑ k ∈ s, ‖poles k‖) := by
  have hr_nonneg : 0 ≤ ∑ k ∈ s, ‖poles k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hsum : Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
        juricCoeff N
            (∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
            (poles k) (mult k - 1 - j) *
          juricBasis (poles k) j n)
      (fun z ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
        juricCoeff N
            (∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
            (poles k) (mult k - 1 - j) *
          (z / (z - poles k) ^ (j + 1)))
      (∑ k ∈ s, ‖poles k‖) := by
    refine Complex.HasUnilateralZTransformOn.sum s hr_nonneg fun k hk ↦ ?_
    refine Complex.HasUnilateralZTransformOn.sum (Finset.range (mult k)) hr_nonneg fun j _ ↦ ?_
    have hle : ‖poles k‖ ≤ ∑ i ∈ s, ‖poles i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg _) hk
    exact ((hasUnilateralZTransformOn_juricBasis (poles k) j).mono hle).const_mul _
  refine hsum.congr fun z hz ↦ ?_
  have hz_ne : ∀ k ∈ s, z ≠ poles k := by
    intro k hk hzk
    have hle : ‖poles k‖ ≤ ∑ i ∈ s, ‖poles i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg _) hk
    rw [← hzk] at hle
    exact not_lt_of_ge hle hz
  rw [juric_partial_fraction s N poles mult hinj hmult hdeg hz_ne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < mult k := Finset.mem_range.mp hj
  have hj_eq : mult k - 1 - (mult k - 1 - j) = j := by omega
  have hexp : mult k - 1 - j + 1 = mult k - j := by omega
  rw [hj_eq, hexp]
  ring

/-- **Jurić inverse Z-transform theorem (`\eqref{Juric1}`, Section 2.4):**
if $x : \mathbb{N} \to \mathbb{C}$ has unilateral Z-transform $X(z)$ agreeing with
$z \cdot (N(z) / D(z))$ for $\|z\| > r_0$, where $D(z) = \prod_{k \in s} (z - z_k)^{m_k}$ has
distinct poles $z_k$ of multiplicities $m_k \ge 1$ and $\deg N < \sum_{k \in s} m_k$, then
$$x[n] = \sum_{k \in s} \sum_{j = 0}^{m_k - 1}
c_{k, m_k - 1 - j}\, \mathrm{juricBasis}(z_k, j, n).$$ -/
theorem juric_inverse_zTransform {x : ℕ → ℂ} {X : ℂ → ℂ} {r r₀ : ℝ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (N : ℂ[X]) (poles : ι → ℂ) (mult : ι → ℕ)
    (hinj : Set.InjOn poles s) (hmult : ∀ k ∈ s, 1 ≤ mult k)
    (hdeg : N.natDegree < ∑ k ∈ s, mult k)
    (hx : Complex.HasUnilateralZTransformOn x X r)
    (hX : ∀ ⦃z : ℂ⦄, r₀ < ‖z‖ →
      X z = z * (N.eval z / (∏ k ∈ s, (z - poles k) ^ mult k))) (n : ℕ) :
    x n = ∑ k ∈ s, ∑ j ∈ Finset.range (mult k),
      juricCoeff N
          (∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (poles i)) ^ mult i)
          (poles k) (mult k - 1 - j) *
        juricBasis (poles k) j n := by
  have hj := hasUnilateralZTransformOn_juric s N poles mult hinj hmult hdeg
  exact congrFun (hx.eq_of_forall_gt hj r₀ hX) n

/-! ### Section 3 & Section 3.2: Real Partial Fraction Expansion and Real Non-Zero Poles -/

/-- Monic real linear factor $X - r \in \mathbb{R}[X]$ in the real partial fraction
decomposition `(18)`. -/
noncomputable def realLinearFactor (r : ℝ) : ℝ[X] :=
  Polynomial.X - Polynomial.C r

/-- Unfolding identity for `realLinearFactor`. -/
theorem realLinearFactor_def (r : ℝ) :
    realLinearFactor r = Polynomial.X - Polynomial.C r := rfl

/-- Monic real quadratic factor $X^2 - 2 a X + (a^2 + b^2) \in \mathbb{R}[X]$ in the real
partial fraction decomposition `(18)`. -/
noncomputable def realQuadFactor (a b : ℝ) : ℝ[X] :=
  Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (a ^ 2 + b ^ 2)

/-- Unfolding identity for `realQuadFactor`. -/
theorem realQuadFactor_def (a b : ℝ) :
    realQuadFactor a b =
      Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (a ^ 2 + b ^ 2) := rfl

private lemma realQuadFactor_eq_sq_add (a b : ℝ) :
    realQuadFactor a b = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2) := by
  rw [realQuadFactor_def]
  simp only [map_mul, map_ofNat, map_add, map_pow]
  ring

private lemma realLinearFactor_monic (r : ℝ) : (realLinearFactor r).Monic :=
  Polynomial.monic_X_sub_C r

private lemma realQuadFactor_monic (a b : ℝ) : (realQuadFactor a b).Monic := by
  rw [realQuadFactor_eq_sq_add]
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 ?_ ?_
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
    · simp
  · rw [Polynomial.coeff_add, Polynomial.coeff_C]
    have hdeg2 : ((Polynomial.X - Polynomial.C a) ^ 2).natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hcoeff2 : ((Polynomial.X - Polynomial.C a) ^ 2).coeff 2 = 1 := by
      have h := ((Polynomial.monic_X_sub_C a).pow 2).leadingCoeff
      change ((Polynomial.X - Polynomial.C a) ^ 2).coeff
        ((Polynomial.X - Polynomial.C a) ^ 2).natDegree = 1 at h
      rwa [hdeg2] at h
    simp [hcoeff2]

private lemma realQuadFactor_natDegree (a b : ℝ) : (realQuadFactor a b).natDegree = 2 := by
  rw [realQuadFactor_eq_sq_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
  · rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
    simp

private lemma realQuadFactor_eval_pos {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    0 < (realQuadFactor a b).eval x := by
  rw [realQuadFactor_eq_sq_add]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

private lemma poly_eq_linear_of_natDegree_le_one (p : ℝ[X]) (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]
    simp

/-- Whenever $b \ne 0$, the real quadratic factor $X^2 - 2 a X + (a^2 + b^2)$ is irreducible
over $\mathbb{R}$. -/
theorem realQuadFactor_irreducible {a b : ℝ} (hb : b ≠ 0) :
    Irreducible (realQuadFactor a b) := by
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [realQuadFactor_natDegree] at hdeg
    omega
  · have hne : p * q ≠ 0 := hpq ▸ (realQuadFactor_monic a b).ne_zero
    have hp0 : p ≠ 0 := left_ne_zero_of_mul hne
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hne
    have hdeg_sum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, realQuadFactor_natDegree]
    by_cases hp_deg : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ hp0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, hc, map_zero]))
    · by_cases hq_deg : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ hq0
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero]))
      · have hp1 : p.natDegree = 1 := by omega
        have hc1 : p.coeff 1 ≠ 0 := by
          rw [← hp1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        have hlin := poly_eq_linear_of_natDegree_le_one p hp1.le
        let x₀ : ℝ := -(p.coeff 0) / p.coeff 1
        have hpx₀ : p.eval x₀ = 0 := by
          conv_lhs => rw [hlin]
          simp only [x₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          field_simp [hc1]
          ring
        have hqx₀ := congrArg (Polynomial.eval x₀) hpq
        rw [Polynomial.eval_mul, hpx₀, zero_mul] at hqx₀
        exact absurd hqx₀ (realQuadFactor_eval_pos hb x₀).ne'

private lemma realFactors_pairwise_coprime {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {r : ι₁ → ℝ} (hr_inj : Set.InjOn r s₁)
    {a b : ι₂ → ℝ} (hb : ∀ h ∈ s₂, b h ≠ 0)
    (hab_inj : Set.InjOn (fun h ↦ (a h, (b h) ^ 2)) s₂) :
    Set.Pairwise (s₁.disjSum s₂) fun x y ↦
      IsCoprime
        (Sum.elim (fun h ↦ realLinearFactor (r h)) (fun h ↦ realQuadFactor (a h) (b h)) x)
        (Sum.elim (fun h ↦ realLinearFactor (r h)) (fun h ↦ realQuadFactor (a h) (b h)) y) := by
  intro x hx y hy hxy
  rcases x with h₁ | h₁ <;> rcases y with h₂ | h₂
  · have h₁' : h₁ ∈ s₁ := Finset.inl_mem_disjSum.mp hx
    have h₂' : h₂ ∈ s₁ := Finset.inl_mem_disjSum.mp hy
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
        hxy (congrArg Sum.inl (hr_inj h₁' h₂' h))))
  · have h₂' : h₂ ∈ s₂ := Finset.inr_mem_disjSum.mp hy
    dsimp only [Sum.elim]
    refine ((realQuadFactor_irreducible (hb h₂ h₂')).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd (realLinearFactor_monic (r h₁)).ne_zero
    rw [realQuadFactor_natDegree, realLinearFactor_def, Polynomial.natDegree_X_sub_C] at hle
    omega
  · have h₁' : h₁ ∈ s₂ := Finset.inr_mem_disjSum.mp hx
    dsimp only [Sum.elim]
    refine (realQuadFactor_irreducible (hb h₁ h₁')).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle := Polynomial.natDegree_le_of_dvd hdvd (realLinearFactor_monic (r h₂)).ne_zero
    rw [realQuadFactor_natDegree, realLinearFactor_def, Polynomial.natDegree_X_sub_C] at hle
    omega
  · have h₁' : h₁ ∈ s₂ := Finset.inr_mem_disjSum.mp hx
    have h₂' : h₂ ∈ s₂ := Finset.inr_mem_disjSum.mp hy
    dsimp only [Sum.elim]
    refine (realQuadFactor_irreducible (hb h₁ h₁')).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have heq : realQuadFactor (a h₂) (b h₂) = realQuadFactor (a h₁) (b h₁) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (realQuadFactor_monic _ _) (realQuadFactor_monic _ _) hdvd
        (by rw [realQuadFactor_natDegree, realQuadFactor_natDegree])
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
    simp only [realQuadFactor_def, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hc1 hc0
    norm_num at hc1 hc0
    have ha : a h₁ = a h₂ := by linarith
    rw [ha] at hc0
    have hb2 : (b h₁) ^ 2 = (b h₂) ^ 2 := by linarith
    exact hxy (congrArg Sum.inr (hab_inj h₁' h₂' (Prod.ext ha hb2)))

private lemma rem_lt_two_eq_linear (rem : ℝ[X]) (hdeg : rem.degree < 2) :
    rem = Polynomial.C (rem.coeff 1) * Polynomial.X + Polynomial.C (rem.coeff 0) := by
  refine poly_eq_linear_of_natDegree_le_one rem ?_
  by_cases hr0 : rem = 0
  · simp [hr0]
  · rw [Polynomial.degree_eq_natDegree hr0] at hdeg
    have : rem.natDegree < 2 := WithBot.coe_lt_coe.mp hdeg
    omega

private noncomputable def realSumFactors {ι₁ ι₂ : Type*} (r : ι₁ → ℝ) (a b : ι₂ → ℝ) :
    ι₁ ⊕ ι₂ → ℝ[X] :=
  Sum.elim (fun h ↦ realLinearFactor (r h)) (fun h ↦ realQuadFactor (a h) (b h))

private lemma realSumFactors_monic {ι₁ ι₂ : Type*} (r : ι₁ → ℝ) (a b : ι₂ → ℝ)
    (x : ι₁ ⊕ ι₂) : (realSumFactors r a b x).Monic := by
  rcases x with h | h
  · exact realLinearFactor_monic (r h)
  · exact realQuadFactor_monic (a h) (b h)

private lemma realSumFactors_inv_mul {ι₁ ι₂ : Type*} (r : ι₁ → ℝ) (a b : ι₂ → ℝ)
    (x : ι₁ ⊕ ι₂) :
    (algebraMap ℝ[X] (RatFunc ℝ) (realSumFactors r a b x))⁻¹ *
      algebraMap ℝ[X] (RatFunc ℝ) (realSumFactors r a b x) = 1 := by
  refine inv_mul_cancel₀ ?_
  rw [← map_zero (algebraMap ℝ[X] (RatFunc ℝ))]
  exact (FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)).ne
    (realSumFactors_monic r a b x).ne_zero

/-- **Existence of the real partial fraction decomposition (`Eq. (18)`, Section 3):**
for any $N \in \mathbb{R}[X]$ and denominator factored into distinct real linear powers
$(X - r_h)^{u_h}$ and irreducible real quadratic powers $(X^2 - 2 a_h X + (a_h^2 + b_h^2))^{k_h}$
($b_h \ne 0$), there exist a quotient polynomial $P \in \mathbb{R}[X]$ and real coefficients
$A_{hj}, B_{hj}, C_{hj} \in \mathbb{R}$ satisfying `(18)` in `RatFunc ℝ`. -/
theorem real_partial_fraction_existence {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (N : ℝ[X])
    (r : ι₁ → ℝ) (u : ι₁ → ℕ) (hr_inj : Set.InjOn r s₁)
    (a b : ι₂ → ℝ) (k : ι₂ → ℕ) (hb : ∀ h ∈ s₂, b h ≠ 0)
    (hab_inj : Set.InjOn (fun h ↦ (a h, (b h) ^ 2)) s₂) :
    ∃ (P : ℝ[X]) (A : ∀ h, Fin (u h) → ℝ) (B C : ∀ h, Fin (k h) → ℝ),
      algebraMap ℝ[X] (RatFunc ℝ) N /
          ((∏ h ∈ s₁, algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ^ u h) *
            (∏ h ∈ s₂, algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ^ k h)) =
        algebraMap ℝ[X] (RatFunc ℝ) P +
          (∑ h ∈ s₁, ∑ j : Fin (u h),
            algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (A h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ^ (j.1 + 1)) +
          (∑ h ∈ s₂, ∑ j : Fin (k h),
            algebraMap ℝ[X] (RatFunc ℝ)
                (Polynomial.C (B h j) * Polynomial.X + Polynomial.C (C h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ^ (j.1 + 1)) := by
  classical
  obtain ⟨P, rem, hrem_deg, hpfe⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      N (fun x _ ↦ realSumFactors_monic r a b x)
      (realFactors_pairwise_coprime hr_inj hb hab_inj)
      (Sum.elim u k) (fun x _ ↦ realSumFactors_inv_mul r a b x)
  refine ⟨P,
    fun h j ↦ (rem (Sum.inl h) j).coeff 0,
    fun h j ↦ (rem (Sum.inr h) j).coeff 1,
    fun h j ↦ (rem (Sum.inr h) j).coeff 0, ?_⟩
  rw [div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  simp_rw [← inv_pow]
  have hprod_split :
      (∏ x ∈ s₁.disjSum s₂,
          (algebraMap ℝ[X] (RatFunc ℝ) (realSumFactors r a b x))⁻¹ ^ Sum.elim u k x) =
        (∏ h ∈ s₁, (algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)))⁻¹ ^ u h) *
          (∏ h ∈ s₂, (algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)))⁻¹ ^ k h) := by
    rw [Finset.prod_disjSum]; rfl
  rw [← hprod_split, hpfe, Finset.sum_disjSum, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun h hh ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    have hr_lt : (rem (Sum.inl h) j).degree < 1 := by
      simpa [realSumFactors, realLinearFactor_def] using
        hrem_deg (Sum.inl h) (Finset.inl_mem_disjSum.mpr hh) j
    have hr_eq : rem (Sum.inl h) j = Polynomial.C ((rem (Sum.inl h) j).coeff 0) := by
      ext i
      rcases i with _ | i
      · simp
      · have hi : (rem (Sum.inl h) j).degree < ((i + 1 : ℕ) : WithBot ℕ) :=
          hr_lt.trans_le (WithBot.coe_le_coe.mpr (Nat.le_add_left 1 i))
        simp [Polynomial.coeff_eq_zero_of_degree_lt hi]
    dsimp only [realSumFactors, Sum.elim]
    rw [← hr_eq, div_eq_mul_inv, inv_pow]
  · refine Finset.sum_congr rfl fun h hh ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    have hr_lt : (rem (Sum.inr h) j).degree < 2 := by
      simpa [realSumFactors, Polynomial.degree_eq_natDegree (realQuadFactor_monic _ _).ne_zero,
        realQuadFactor_natDegree] using
        hrem_deg (Sum.inr h) (Finset.inr_mem_disjSum.mpr hh) j
    have hr_eq := rem_lt_two_eq_linear (rem (Sum.inr h) j) hr_lt
    dsimp only [realSumFactors, Sum.elim]
    rw [← hr_eq, div_eq_mul_inv, inv_pow]

private lemma linear_poly_degree_lt_two (b c : ℝ) :
    (Polynomial.C b * Polynomial.X + Polynomial.C c).degree < 2 := by
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · exact ((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)).trans_lt (by decide)
  · exact Polynomial.degree_C_le.trans_lt (by decide)

/-- **Uniqueness of the real partial fraction decomposition (`Eq. (18)`, Section 3):**
the quotient polynomial $P \in \mathbb{R}[X]$ and coefficients
$A_{hj}, B_{hj}, C_{hj} \in \mathbb{R}$ in `(18)` are uniquely determined. -/
theorem real_partial_fraction_unique {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (r : ι₁ → ℝ) (u : ι₁ → ℕ) (hr_inj : Set.InjOn r s₁)
    (a b : ι₂ → ℝ) (k : ι₂ → ℕ) (hb : ∀ h ∈ s₂, b h ≠ 0)
    (hab_inj : Set.InjOn (fun h ↦ (a h, (b h) ^ 2)) s₂)
    {P₁ P₂ : ℝ[X]} {A₁ A₂ : ∀ h, Fin (u h) → ℝ} {B₁ B₂ C₁ C₂ : ∀ h, Fin (k h) → ℝ}
    (heq :
      algebraMap ℝ[X] (RatFunc ℝ) P₁ +
          (∑ h ∈ s₁, ∑ j : Fin (u h),
            algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (A₁ h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ^ (j.1 + 1)) +
          (∑ h ∈ s₂, ∑ j : Fin (k h),
            algebraMap ℝ[X] (RatFunc ℝ)
                (Polynomial.C (B₁ h j) * Polynomial.X + Polynomial.C (C₁ h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ^ (j.1 + 1)) =
        algebraMap ℝ[X] (RatFunc ℝ) P₂ +
          (∑ h ∈ s₁, ∑ j : Fin (u h),
            algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (A₂ h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ^ (j.1 + 1)) +
          (∑ h ∈ s₂, ∑ j : Fin (k h),
            algebraMap ℝ[X] (RatFunc ℝ)
                (Polynomial.C (B₂ h j) * Polynomial.X + Polynomial.C (C₂ h j)) /
              algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ^ (j.1 + 1))) :
    P₁ = P₂ ∧
      (∀ h ∈ s₁, ∀ j, A₁ h j = A₂ h j) ∧
      (∀ h ∈ s₂, ∀ j, B₁ h j = B₂ h j ∧ C₁ h j = C₂ h j) := by
  classical
  let rem₁ : (x : ι₁ ⊕ ι₂) → Fin (Sum.elim u k x) → ℝ[X] :=
    Sum.rec (fun h j ↦ Polynomial.C (A₁ h j))
      (fun h j ↦ Polynomial.C (B₁ h j) * Polynomial.X + Polynomial.C (C₁ h j))
  let rem₂ : (x : ι₁ ⊕ ι₂) → Fin (Sum.elim u k x) → ℝ[X] :=
    Sum.rec (fun h j ↦ Polynomial.C (A₂ h j))
      (fun h j ↦ Polynomial.C (B₂ h j) * Polynomial.X + Polynomial.C (C₂ h j))
  have hdeg_rem : ∀ (x : ι₁ ⊕ ι₂) (_ : x ∈ s₁.disjSum s₂) (j : Fin (Sum.elim u k x)),
      (rem₁ x j).degree < (realSumFactors r a b x).degree ∧
        (rem₂ x j).degree < (realSumFactors r a b x).degree := by
    rintro (h | h) _ j
    · dsimp only [Sum.elim] at j
      dsimp only [rem₁, rem₂, realSumFactors, Sum.elim]
      rw [realLinearFactor_def, Polynomial.degree_X_sub_C]
      exact ⟨Polynomial.degree_C_le.trans_lt (by decide),
        Polynomial.degree_C_le.trans_lt (by decide)⟩
    · dsimp only [Sum.elim] at j
      dsimp only [rem₁, rem₂, realSumFactors, Sum.elim]
      rw [Polynomial.degree_eq_natDegree (realQuadFactor_monic _ _).ne_zero,
        realQuadFactor_natDegree]
      exact ⟨linear_poly_degree_lt_two _ _, linear_poly_degree_lt_two _ _⟩
  have heq' :
      algebraMap ℝ[X] (RatFunc ℝ) P₁ + ∑ x ∈ s₁.disjSum s₂, ∑ j,
        algebraMap ℝ[X] (RatFunc ℝ) (rem₁ x j) *
          (algebraMap ℝ[X] (RatFunc ℝ) (realSumFactors r a b x))⁻¹ ^ (j.1 + 1) =
      algebraMap ℝ[X] (RatFunc ℝ) P₂ + ∑ x ∈ s₁.disjSum s₂, ∑ j,
        algebraMap ℝ[X] (RatFunc ℝ) (rem₂ x j) *
          (algebraMap ℝ[X] (RatFunc ℝ) (realSumFactors r a b x))⁻¹ ^ (j.1 + 1) := by
    simp only [Finset.sum_disjSum, ← add_assoc, rem₁, rem₂, realSumFactors, Sum.elim,
      div_eq_mul_inv, inv_pow] at heq ⊢
    exact heq
  obtain ⟨hP, hrem⟩ :=
    Polynomial.quo_add_sum_rem_mul_pow_inverse_unique
      (fun x _ ↦ realSumFactors_monic r a b x)
      (realFactors_pairwise_coprime hr_inj hb hab_inj)
      (fun x _ ↦ realSumFactors_inv_mul r a b x)
      (fun x hx j ↦ (hdeg_rem x hx j).1) (fun x hx j ↦ (hdeg_rem x hx j).2) heq'
  refine ⟨hP, ?_, ?_⟩
  · intro h hh j
    have hj := congrFun (hrem (Sum.inl h) (Finset.inl_mem_disjSum.mpr hh)) j
    simpa [rem₁, rem₂] using congrArg (fun p : ℝ[X] ↦ p.coeff 0) hj
  · intro h hh j
    have hj := congrFun (hrem (Sum.inr h) (Finset.inr_mem_disjSum.mpr hh)) j
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hj
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hj
    simp only [rem₁, rem₂, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hc1 hc0
    norm_num at hc1 hc0
    exact ⟨hc1, hc0⟩

private lemma prod_realLinear_eval_ne_zero {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (u : ι → ℕ) {z : ℂ} (hz : ∀ h ∈ s, z ≠ (r h : ℂ)) :
    (∏ x ∈ s, (z - (r x : ℂ)) ^ u x) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x hx ↦ pow_ne_zero _ (sub_ne_zero.mpr (hz x hx))

private lemma prod_realQuad_eval_ne_zero {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (k : ι → ℕ) {z : ℂ}
    (hz : ∀ h ∈ s, z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2) ≠ 0) :
    (∏ x ∈ s, (z ^ 2 - 2 * (a x : ℂ) * z + ((a x : ℂ) ^ 2 + (b x : ℂ) ^ 2)) ^ k x) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x hx ↦ pow_ne_zero _ (hz x hx)

/-- **Pointwise complex evaluation of the real partial fraction expansion (`Eq. (18)`, Section 3):**
at every $z \in \mathbb{C}$ away from the real and complex-conjugate poles, `Eq. (18)` holds as an
identity in $\mathbb{C}$. -/
theorem real_partial_fraction_eval_complex {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (N : ℝ[X])
    (r : ι₁ → ℝ) (u : ι₁ → ℕ) (hr_inj : Set.InjOn r s₁)
    (a b : ι₂ → ℝ) (k : ι₂ → ℕ) (hb : ∀ h ∈ s₂, b h ≠ 0)
    (hab_inj : Set.InjOn (fun h ↦ (a h, (b h) ^ 2)) s₂) :
    ∃ (P : ℝ[X]) (A : ∀ h, Fin (u h) → ℝ) (B C : ∀ h, Fin (k h) → ℝ),
      ∀ z : ℂ,
        (∀ h ∈ s₁, z ≠ (r h : ℂ)) →
        (∀ h ∈ s₂, z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2) ≠ 0) →
        (N.map (algebraMap ℝ ℂ)).eval z /
            ((∏ h ∈ s₁, (z - (r h : ℂ)) ^ u h) *
              (∏ h ∈ s₂, (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ k h)) =
          (P.map (algebraMap ℝ ℂ)).eval z +
            (∑ h ∈ s₁, ∑ j : Fin (u h),
              (A h j : ℂ) / (z - (r h : ℂ)) ^ (j.1 + 1)) +
            (∑ h ∈ s₂, ∑ j : Fin (k h),
              ((B h j : ℂ) * z + (C h j : ℂ)) /
                (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ (j.1 + 1)) := by
  classical
  obtain ⟨P, A, B, C, hpfe⟩ :=
    real_partial_fraction_existence s₁ s₂ N r u hr_inj a b k hb hab_inj
  refine ⟨P, A, B, C, fun z hz₁ hz₂ ↦ ?_⟩
  let D : ℝ[X] :=
    (∏ h ∈ s₁, realLinearFactor (r h) ^ u h) * (∏ h ∈ s₂, realQuadFactor (a h) (b h) ^ k h)
  have hD_map : (D.map (algebraMap ℝ ℂ)).eval z =
      (∏ h ∈ s₁, (z - (r h : ℂ)) ^ u h) *
        (∏ h ∈ s₂, (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ k h) := by
    dsimp only [D]
    simp [realLinearFactor_def, realQuadFactor_def]
  have hD_ne : (D.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    rw [hD_map]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun h hh ↦ pow_ne_zero _ (sub_ne_zero.mpr (hz₁ h hh)))
      (Finset.prod_ne_zero_iff.mpr fun h hh ↦ pow_ne_zero _ (hz₂ h hh))
  have hpoly : N = P * D +
      (∑ h ∈ s₁, ∑ j : Fin (u h),
        Polynomial.C (A h j) * realLinearFactor (r h) ^ (u h - (j.1 + 1)) *
          (∏ h' ∈ s₁.erase h, realLinearFactor (r h') ^ u h') *
          (∏ h' ∈ s₂, realQuadFactor (a h') (b h') ^ k h')) +
      (∑ h ∈ s₂, ∑ j : Fin (k h),
        (Polynomial.C (B h j) * Polynomial.X + Polynomial.C (C h j)) *
          realQuadFactor (a h) (b h) ^ (k h - (j.1 + 1)) *
          (∏ h' ∈ s₁, realLinearFactor (r h') ^ u h') *
          (∏ h' ∈ s₂.erase h, realQuadFactor (a h') (b h') ^ k h')) := by
    refine FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ) ?_
    have hD_rf_ne : algebraMap ℝ[X] (RatFunc ℝ) D ≠ 0 := by
      rw [← map_zero (algebraMap ℝ[X] (RatFunc ℝ))]
      refine (FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)).ne fun hD0 ↦ ?_
      rw [hD0, Polynomial.map_zero, Polynomial.eval_zero] at hD_ne
      exact hD_ne rfl
    have hmul := congrArg (· * algebraMap ℝ[X] (RatFunc ℝ) D) hpfe
    have hD_rf_eq : algebraMap ℝ[X] (RatFunc ℝ) D =
        (∏ h ∈ s₁, algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ^ u h) *
          (∏ h ∈ s₂, algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ^ k h) := by
      simp [D]
    rw [hD_rf_eq, div_mul_cancel₀ _ (hD_rf_eq ▸ hD_rf_ne), ← hD_rf_eq] at hmul
    rw [hmul]
    simp only [D, map_add, map_mul, map_sum, map_prod, map_pow, add_mul, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun h hh ↦ Fintype.sum_congr _ _ fun j ↦ ?_
      have hlin_ne : algebraMap ℝ[X] (RatFunc ℝ) (realLinearFactor (r h)) ≠ 0 :=
        (map_zero (algebraMap ℝ[X] (RatFunc ℝ))) ▸
          (FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)).ne (realLinearFactor_monic _).ne_zero
      have hsplit : u h = (j.1 + 1) + (u h - (j.1 + 1)) := by omega
      rw [← Finset.mul_prod_erase s₁ _ hh]
      conv_lhs => rhs; lhs; rw [hsplit, pow_add]
      field_simp [pow_ne_zero (j.1 + 1) hlin_ne]
    · refine Finset.sum_congr rfl fun h hh ↦ Fintype.sum_congr _ _ fun j ↦ ?_
      have hquad_ne : algebraMap ℝ[X] (RatFunc ℝ) (realQuadFactor (a h) (b h)) ≠ 0 :=
        (map_zero (algebraMap ℝ[X] (RatFunc ℝ))) ▸
          (FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)).ne (realQuadFactor_monic _ _).ne_zero
      have hsplit : k h = (j.1 + 1) + (k h - (j.1 + 1)) := by omega
      rw [← Finset.mul_prod_erase s₂ _ hh]
      conv_lhs => rhs; rhs; rw [hsplit, pow_add]
      field_simp [pow_ne_zero (j.1 + 1) hquad_ne]
  have hlin_eval : ∀ x, ((realLinearFactor (r x)).map (algebraMap ℝ ℂ)).eval z = z - (r x : ℂ) := by
    intro x; simp [realLinearFactor_def]
  have hquad_eval : ∀ x, ((realQuadFactor (a x) (b x)).map (algebraMap ℝ ℂ)).eval z =
      z ^ 2 - 2 * (a x : ℂ) * z + ((a x : ℂ) ^ 2 + (b x : ℂ) ^ 2) := by
    intro x; simp [realQuadFactor_def]
  have heval := congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval z) hpoly
  rw [← hD_map, heval]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_prod,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.eval_pow, add_div]
  congr 1
  · congr 1
    · exact mul_div_cancel_right₀ _ hD_ne
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hP₁_ne := prod_realLinear_eval_ne_zero (s₁.erase h) r u
        fun x hx ↦ hz₁ x (Finset.mem_of_mem_erase hx)
      have hP₂_ne := prod_realQuad_eval_ne_zero s₂ a b k hz₂
      have hsub_ne : z - (r h : ℂ) ≠ 0 := sub_ne_zero.mpr (hz₁ h hh)
      rw [Finset.sum_div]
      refine Fintype.sum_congr _ _ fun j ↦ ?_
      have hpow_u : (z - (r h : ℂ)) ^ u h =
          (z - (r h : ℂ)) ^ (j.1 + 1) * (z - (r h : ℂ)) ^ (u h - (j.1 + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hD_map, ← Finset.mul_prod_erase s₁ _ hh, hpow_u]
      simp only [hlin_eval, hquad_eval, Polynomial.map_C, Polynomial.eval_C]
      rw [mul_div_mul_right _ _ hP₂_ne, mul_div_mul_right _ _ hP₁_ne,
        mul_div_mul_right _ _ (pow_ne_zero _ hsub_ne)]
      exact rfl
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hQ₁_ne := prod_realLinear_eval_ne_zero s₁ r u hz₁
    have hQ₂_ne := prod_realQuad_eval_ne_zero (s₂.erase h) a b k
      fun x hx ↦ hz₂ x (Finset.mem_of_mem_erase hx)
    rw [Finset.sum_div]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    have hpow_k : (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ k h =
        (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ (j.1 + 1) *
          (z ^ 2 - 2 * (a h : ℂ) * z + ((a h : ℂ) ^ 2 + (b h : ℂ) ^ 2)) ^ (k h - (j.1 + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hD_map, ← Finset.mul_prod_erase s₂ _ hh, hpow_k]
    simp only [hlin_eval, hquad_eval, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_C, Polynomial.eval_X]
    conv_lhs => lhs; rw [mul_right_comm]
    conv_lhs => rhs; rw [mul_comm]
    rw [mul_div_mul_right _ _ hQ₁_ne, mul_div_mul_right _ _ hQ₂_ne,
      mul_div_mul_right _ _ (pow_ne_zero _ (hz₂ h hh)), add_div]
    exact rfl

/-- **Chen--Chien--Wu unit-step absorption for $k = 1$ (`\eqref{removal_of_u}`, Section 3.2):**
$u[n - 1] = \binom{n - 1}{0}$ for every $n \in \mathbb{N}$ under the convention of Remark
`\ref{remark_1}`. -/
theorem chen_chien_wu_unitStep_one (n : ℕ) :
    Complex.unitStep ((n : ℤ) - 1) = (paperChoose ((n : ℤ) - 1) 0 : ℂ) := by
  cases n with
  | zero => simp [Complex.unitStep_of_neg]
  | succ n =>
    rw [Complex.unitStep_of_nonneg (by omega), paperChoose_zero_right,
      ite_eq_left (by omega), Nat.cast_one]

/-- **Chen--Chien--Wu unit-step shift and removal (`\eqref{removal_of_u}`, Section 3.2):**
for $k \ge 1$ and every $n \in \mathbb{N}$,
$(n - 1)_{k - 1} u[n - 1] = (n - 1)_{k - 1} u[n - k] = (k - 1)! \binom{n - 1}{k - 1}$. -/
theorem chen_chien_wu_unitStep_shift {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    fallingFact ((n : ℂ) - 1) (k - 1) * Complex.unitStep ((n : ℤ) - 1) =
        fallingFact ((n : ℂ) - 1) (k - 1) * Complex.unitStep ((n : ℤ) - k) ∧
      fallingFact ((n : ℂ) - 1) (k - 1) * Complex.unitStep ((n : ℤ) - k) =
        ((k - 1).factorial : ℂ) * (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ) := by
  by_cases hkn : k ≤ n
  · rw [Complex.unitStep_of_nonneg (by omega : 0 ≤ (n : ℤ) - 1),
      Complex.unitStep_of_nonneg (by omega : 0 ≤ (n : ℤ) - k), mul_one,
      show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
      show (n : ℂ) - 1 = (((n : ℤ) - 1 : ℤ) : ℂ) by push_cast; rfl,
      fallingFact_int_eq_factorial_mul_paperChoose (by omega : 0 ≤ (n : ℤ) - 1) (k - 1)]
    exact ⟨rfl, rfl⟩
  · rw [Complex.unitStep_of_neg (by omega : (n : ℤ) - k < 0), mul_zero,
      paperChoose_eq_zero_of_lt (by omega : (n : ℤ) - 1 < (k : ℤ) - 1), Nat.cast_zero, mul_zero]
    cases n with
    | zero => simp
    | succ n =>
      have hff0 : fallingFact (((n + 1 : ℕ) : ℂ) - 1) (k - 1) = 0 := by
        rw [show (((n + 1 : ℕ) : ℂ) - 1) = (n : ℂ) by push_cast; ring,
          fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      rw [hff0, zero_mul]
      exact ⟨rfl, rfl⟩

/-- **Real non-zero pole theorem (`\eqref{real_poles_1}`, Section 3.2):**
for $k \ge 1$ and $a \in \mathbb{C}$,
$\mathcal{Z}^{-1}\!\left(\frac{1}{(z - a)^k}\right)[n] = \binom{n - 1}{k - 1} a^{n - k}$
on $\|a\| < \|z\|$. -/
theorem hasUnilateralZTransformOn_real_pole_pow {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ) * a ^ (n - k))
      (fun z ↦ 1 / (z - a) ^ k) ‖a‖ := by
  have hbase := Complex.hasUnilateralZTransformOn_inv_sub_pow hk a
  have hseq : (fun n : ℕ ↦ if k ≤ n then (Nat.choose (n - 1) (k - 1) : ℂ) * a ^ (n - k) else 0) =
      fun n : ℕ ↦ (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ) * a ^ (n - k) := by
    funext n; by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, paperChoose_natCast]
    · rw [ite_eq_right hkn, paperChoose_eq_zero_of_lt (by omega : (n : ℤ) - 1 < (k : ℤ) - 1),
        Nat.cast_zero, zero_mul]
  have htr : (fun z : ℂ ↦ (z - a)⁻¹ ^ k) = fun z : ℂ ↦ 1 / (z - a) ^ k := by
    funext z; rw [one_div, inv_pow]
  rwa [hseq, htr] at hbase

/-- **Binomial symmetry for real non-zero poles (`\eqref{real_poles_1}`--`\eqref{real_poles_2}`,
Section 3.2):**
$\binom{n - 1}{k - 1} a^{n - k} = \binom{n - 1}{n - k} a^{n - k}$. -/
theorem real_pole_pow_eq_symm (a : ℂ) (n k : ℕ) :
    (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ) * a ^ (n - k) =
      (paperChoose ((n : ℤ) - 1) ((n : ℤ) - k) : ℂ) * a ^ (n - k) := by
  rw [paperChoose_pred_symm]

/-- **Symmetric form of the real non-zero pole theorem (`\eqref{real_poles_2}`, Section 3.2):**
$\mathcal{Z}^{-1}\!\left(\frac{1}{(z - a)^k}\right)[n] = \binom{n - 1}{n - k} a^{n - k}$
on $\|a\| < \|z\|$. -/
theorem hasUnilateralZTransformOn_real_pole_pow_symm {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    Complex.HasUnilateralZTransformOn
      (fun n : ℕ ↦ (paperChoose ((n : ℤ) - 1) ((n : ℤ) - k) : ℂ) * a ^ (n - k))
      (fun z ↦ 1 / (z - a) ^ k) ‖a‖ := by
  simpa only [real_pole_pow_eq_symm a _ k] using hasUnilateralZTransformOn_real_pole_pow hk a

/-- **Zero-pole limit (Section 3.2, L219):**
for $k \ge 1$ and $n \in \mathbb{N}$,
$\lim_{\epsilon \to 0} \binom{n - 1}{k - 1} \epsilon^{n - k} = \delta[n - k]$. -/
theorem tendsto_real_pole_coeff_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Tendsto (fun ε : ℂ ↦ (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ) * ε ^ (n - k))
      (𝓝 0) (𝓝 (Complex.unitImpulse ((n : ℤ) - k))) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [paperChoose_eq_zero_of_lt (by omega : (n : ℤ) - 1 < (k : ℤ) - 1),
      Complex.unitImpulse_of_ne (by omega : (n : ℤ) - k ≠ 0)]
  · have hpc : paperChoose ((n : ℤ) - 1) ((n : ℤ) - 1) = 1 := by
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, paperChoose_natCast, Nat.choose_self]
    simp [hpc]
  · rw [Complex.unitImpulse_of_ne (by omega : (n : ℤ) - k ≠ 0)]
    simpa [zero_pow (by omega : n - k ≠ 0)] using
      ((continuous_pow (n - k)).continuousAt.tendsto (x := (0 : ℂ))).const_mul
        (paperChoose ((n : ℤ) - 1) ((k : ℤ) - 1) : ℂ)

end Papers.arxiv_2310_09808
