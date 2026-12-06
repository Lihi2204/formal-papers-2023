module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Carlson–PVW Inequalities, $H^2$ Subordination, and Kayumov–Ponnusamy Area Bounds

Proves the analytic toolbox for `arXiv:2308.13188v1`, reusing canonical `Complex.IsUnitDiscSelfMap`,
`Complex.taylorCoeffAtZero`, and `Complex.discSubdiskArea` foundations from `PaperLib` under
standard Lean axioms:

## Main declarations

- `carlson_pvw_odd`, `carlson_pvw_even`, `carlson_pvw_tail_series`, `carlson_pvw_series`:
  Carlson's and Ponnusamy–Vijayakumar–Wirths' refined squared-tail coefficient and power-series
  inequalities for $f \in \mathcal{B}$, together with the tail-index generalization at $N \ge 1$.
- `radial_l2_le_one_sub_sq`, `rogosinski_subordination_partial_sq`,
  `radial_l2_subordination_bound`, `tsum_norm_sq_mul_antitone_le`,
  `tsum_norm_mul_pow_le_of_le_norm_zero`: Parseval tail bound, Rogosinski's partial-sum inequality
  via Toeplitz subordination, Littlewood–Rogosinski's radial $L^2$ subordination bound, and
  antitone-weight Abel series bounds.
- `planarAreaSr_eq_tsum`, `planarAreaSr_le`: Parseval identity
  $S_r(f)/\pi = \sum_{n=1}^\infty n |a_n|^2 r^{2n}$ and Kayumov–Ponnusamy's sharp planar area
  bound for $0 \le r \le 1/\sqrt{2}$.

## Source correspondence

- `main.tex` (Sections 2–3, and the
  Kayumov–Ponnusamy area bound in Section 2.1(II)).

## Formalization notes

None.
-/

public section

open Metric Set
open scoped ComplexConjugate Real BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Carlson–PVW Coefficient and Power-Series Inequalities -/

section CarlsonAndPVW

private lemma isDiskSchur_of_isUnitDiscSelfMap {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) :
    Complex.IsDiskSchur f :=
  Complex.isDiskSchur_iff.mpr ⟨hf.differentiableOn, fun _ hz ↦ (hf.norm_lt_one hz).le⟩

private lemma taylorCoeffZero_eq_taylorCoeffAtZero (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffZero f k = Complex.taylorCoeffAtZero f k := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffAtZero_def, div_eq_inv_mul]

/-- **Carlson–Ponnusamy–Vijayakumar–Wirths inequality (odd index)**:
for any $f \in \mathcal{B}$ with $f(z) = \sum_{n=0}^\infty a_n z^n$ and $m \in \mathbb{N}$,
$|a_{2m+1}| + \sum_{k=1}^m |a_k|^2 \le 1 - |a_0|^2$. -/
theorem carlson_pvw_odd {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) (m : ℕ) :
    ‖Complex.taylorCoeffAtZero f (2 * m + 1)‖ +
        ∑ k ∈ Finset.Icc 1 m, ‖Complex.taylorCoeffAtZero f k‖ ^ 2 ≤
      1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 := by
  have h := (isDiskSchur_of_isUnitDiscSelfMap hf).norm_taylorCoeffZero_two_mul_add_one_le m
  simp_rw [taylorCoeffZero_eq_taylorCoeffAtZero] at h
  linarith

/-- **Ponnusamy–Vijayakumar–Wirths inequality (even index)**:
for any $f \in \mathcal{B}$ with $f(z) = \sum_{n=0}^\infty a_n z^n$ and $m \ge 1$,
$|a_{2m}| + \sum_{k=1}^{m-1} |a_k|^2 + |a_m|^2 / (1 + |a_0|) \le 1 - |a_0|^2$. -/
theorem carlson_pvw_even {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {m : ℕ} (hm : 1 ≤ m) :
    ‖Complex.taylorCoeffAtZero f (2 * m)‖ +
        (∑ k ∈ Finset.Icc 1 (m - 1), ‖Complex.taylorCoeffAtZero f k‖ ^ 2) +
        ‖Complex.taylorCoeffAtZero f m‖ ^ 2 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) ≤
      1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 := by
  have h := (isDiskSchur_of_isUnitDiscSelfMap hf).norm_taylorCoeffZero_two_mul_le hm
  simp_rw [taylorCoeffZero_eq_taylorCoeffAtZero] at h
  linarith

/-- **Tail-indexed Carlson–PVW series inequality**:
for any $f \in \mathcal{B}$, $N \ge 1$, $t = \lfloor (N - 1)/2 \rfloor$, and $0 \le r < 1$,
$\sum_{k=N}^\infty |a_k| r^k + \sum_{k=1}^t |a_k|^2 \frac{r^N}{1-r} +
\left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right) \sum_{k=t+1}^\infty |a_k|^2 r^{2k}
\le (1 - |a_0|^2) \frac{r^N}{1-r}$. -/
theorem carlson_pvw_tail_series {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let t : ℕ := (N - 1) / 2
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * (r ^ N / (1 - r)) := by
  intro t
  have h := (isDiskSchur_of_isUnitDiscSelfMap hf).refined_bohr_tail_sign_le hN ⟨hr0, hr1⟩
  simp_rw [taylorCoeffZero_eq_taylorCoeffAtZero] at h
  have hsign : Real.sign ((t : ℕ) : ℝ) *
      (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2 * (r ^ N / (1 - r))) =
      (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) := by
    rw [← Finset.sum_mul]
    rcases eq_or_ne t 0 with ht0 | ht_ne
    · simp [ht0]
    · rw [Real.sign_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht_ne)), one_mul]
  have h1 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * r ^ (n + N)) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) :=
    tsum_congr fun n ↦ by rw [add_comm n N]
  have h2 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + t + 1)‖ ^ 2 * r ^ (2 * (n + t + 1))) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k)) :=
    tsum_congr fun n ↦ by rw [show n + t + 1 = t + 1 + n by omega]
  dsimp only [t] at hsign h1 h2 ⊢
  rwa [hsign, h1, h2, mul_div_assoc] at h

/-- **Carlson–PVW power-series inequality**:
for any $f \in \mathcal{B}$ and $0 \le r < 1$,
$\sum_{k=1}^\infty |a_k| r^k + \left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k} \le (1 - |a_0|^2) \frac{r}{1-r}$. -/
theorem carlson_pvw_series {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * (r / (1 - r)) := by
  have h := (isDiskSchur_of_isUnitDiscSelfMap hf).refined_bohr_tail_one_le ⟨hr0, hr1⟩
  simp_rw [taylorCoeffZero_eq_taylorCoeffAtZero] at h
  rwa [mul_div_assoc] at h

end CarlsonAndPVW

/-! ### Subordination, Rogosinski Inequality, and Antitone Abel Bounds -/

section SubordinationAndAbel

/-- **Parseval radial tail bound**: for any $f \in \mathcal{B}$ and $0 \le r < 1$,
$\sum_{k=1}^\infty |a_k|^2 r^{2k} \le 1 - |a_0|^2$. -/
theorem radial_l2_le_one_sub_sq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) ≤
      1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hs_r : Summable fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf.differentiableOn hr_abs)
  have hs_1 : Summable fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hf.summable_norm_taylorCoeffAtZero_sq
  have hle := hs_r.tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)) hs_1
  simpa [Complex.taylorCoeffAtZero_zero] using hle.trans hf.tsum_norm_taylorCoeffAtZero_succ_sq_le

private lemma contDiffAt_zero_of_diffOn {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) : ContDiffAt ℂ n g 0 :=
  (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top

private lemma taylorCoeffAtZero_mul {w u : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w (ball (0 : ℂ) 1))
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (m : ℕ) :
    Complex.taylorCoeffAtZero (fun z ↦ w z * u z) m =
      ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffAtZero w (m - j) * Complex.taylorCoeffAtZero u j := by
  have hw_cd := contDiffAt_zero_of_diffOn hw m
  have hu_cd := contDiffAt_zero_of_diffOn hu m
  rw [Complex.taylorCoeffAtZero_def, iteratedDeriv_fun_mul hw_cd hu_cd, Finset.mul_sum,
    ← Finset.sum_range_reflect
      (fun j ↦ Complex.taylorCoeffAtZero w (m - j) * Complex.taylorCoeffAtZero u j) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : (m.factorial : ℂ) =
      (m.choose j : ℂ) * (j.factorial : ℂ) * ((m - j).factorial : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjm
    push_cast [← hnat]
    ring
  rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega,
    Complex.taylorCoeffAtZero_def, Complex.taylorCoeffAtZero_def, hfac]
  have h1 : (m.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
  have h2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h3 : ((m - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2, h3]

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_Icc_one_succ (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g k = (∑ k ∈ Finset.Icc 1 m, g k) + g (m + 1) := by
  rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_succ_top (by omega),
    show Finset.Ico 1 (m + 1) = Finset.Icc 1 m by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

private lemma sum_Icc_one_eq_sum_range_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ k ∈ Finset.range N, g (k + 1) :=
  Finset.sum_bij (fun n _ ↦ n - 1)
    (fun _ hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
    (fun _ hn₁ _ hn₂ h ↦ by
      have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
    fun n hn ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]

private lemma rogosinski_step_le {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ‖Complex.taylorCoeffAtZero f m‖ ^ 2 ≤
      (1 - ‖f 0‖ ^ 2) ^ 2 +
        ‖f 0‖ ^ 2 * ∑ m ∈ Finset.Icc 1 (M - 1), ‖Complex.taylorCoeffAtZero f m‖ ^ 2 := by
  let a₀ : ℂ := f 0
  have ha₀_lt : ‖a₀‖ < 1 := hf.norm_apply_zero_lt_one
  have ha₀_sq_pos : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  let u : ℂ → ℂ := fun z ↦ 1 - star a₀ * f z
  have hu_ne : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := fun z hz h ↦ by
    have hfz : ‖f z‖ < 1 := hf.norm_lt_one hz
    have hmul : ‖star a₀ * f z‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg a₀, norm_nonneg (f z)]
    rw [(sub_eq_zero.mp h).symm, norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const (star a₀)).mul hf.differentiableOn)
  let w : ℂ → ℂ := fun z ↦ (f z - a₀) / u z
  have hw_diff : DifferentiableOn ℂ w (ball (0 : ℂ) 1) :=
    (hf.differentiableOn.sub (differentiableOn_const a₀)).div hu_diff hu_ne
  have hw_maps : MapsTo w (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp only [w, u]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hu_ne z hz))]
    have hfz : ‖f z‖ < 1 := hf.norm_lt_one hz
    have hsq : Complex.normSq (1 - star a₀ * f z) - Complex.normSq (f z - a₀) =
        (1 - ‖a₀‖ ^ 2) * (1 - ‖f z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hdiff_pos : Complex.normSq (f z - a₀) < Complex.normSq (1 - star a₀ * f z) := by
      linarith [mul_pos ha₀_sq_pos (by nlinarith [norm_nonneg (f z)] : 0 < 1 - ‖f z‖ ^ 2)]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdiff_pos
    nlinarith [norm_nonneg (f z - a₀), norm_nonneg (1 - star a₀ * f z)]
  have hw : Complex.IsDiskSchur w :=
    Complex.isDiskSchur_iff.mpr ⟨hw_diff, fun z hz ↦ (mem_ball_zero_iff.mp (hw_maps hz)).le⟩
  have hw0 : w 0 = 0 := by dsimp only [w, a₀]; simp
  have hw_coeff0 : Complex.taylorCoeffZero w 0 = 0 := by
    rw [Complex.taylorCoeffZero_zero, hw0]
  have hwu_coeff : ∀ m : ℕ, Complex.taylorCoeffAtZero (fun z ↦ w z * u z) m =
      if m = 0 then 0 else Complex.taylorCoeffAtZero f m := fun m ↦ by
    have heq : EqOn (fun z ↦ w z * u z) (fun z ↦ f z - a₀) (ball (0 : ℂ) 1) := fun z hz ↦ by
      dsimp only [w]; exact div_mul_cancel₀ _ (hu_ne z hz)
    rw [Complex.taylorCoeffAtZero_congr heq m]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Complex.taylorCoeffAtZero_zero, a₀]
    · rw [ite_eq_right hm0, Complex.taylorCoeffAtZero_def, Complex.taylorCoeffAtZero_def,
        iteratedDeriv_fun_sub (contDiffAt_zero_of_diffOn hf.differentiableOn m) contDiffAt_const,
        iteratedDeriv_const, ite_eq_right hm0, sub_zero]
  have hu_coeff0 : Complex.taylorCoeffAtZero u 0 = ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.taylorCoeffAtZero_zero]
    dsimp only [u]
    rw [mul_comm (star a₀) a₀, mul_star_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hu_coeff_pos : ∀ j : ℕ, 1 ≤ j →
      Complex.taylorCoeffAtZero u j = -(star a₀) * Complex.taylorCoeffAtZero f j := fun j hj ↦ by
    have hu_eq : u = fun z ↦ (1 : ℂ) + (-(star a₀)) * f z := by ext z; dsimp only [u]; ring
    rw [hu_eq, Complex.taylorCoeffAtZero_def, Complex.taylorCoeffAtZero_def,
      iteratedDeriv_const_add (by omega : 0 < j), iteratedDeriv_const_mul_field]
    ring
  let c : ℕ → ℂ := fun j ↦ if j < M then Complex.taylorCoeffAtZero u j else 0
  have htoeplitz_eq : ∀ m ∈ Finset.range (M + 1),
      ∑ j ∈ Finset.range (m + 1), Complex.taylorCoeffZero w (m - j) * c j =
        if m = 0 then 0 else Complex.taylorCoeffAtZero f m := fun m hm ↦ by
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsum_eq : ∑ j ∈ Finset.range (m + 1), Complex.taylorCoeffZero w (m - j) * c j =
        ∑ j ∈ Finset.range (m + 1),
          Complex.taylorCoeffAtZero w (m - j) * Complex.taylorCoeffAtZero u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [taylorCoeffZero_eq_taylorCoeffAtZero]
      rcases lt_or_eq_of_le (hj_le.trans hm_le) with hjM | hjM
      · simp [c, hjM]
      · have hm_eq : m = j := le_antisymm (hjM ▸ hm_le) hj_le
        rw [hm_eq, Nat.sub_self, ← taylorCoeffZero_eq_taylorCoeffAtZero, hw_coeff0, zero_mul,
          zero_mul]
    rw [hsum_eq, ← taylorCoeffAtZero_mul hw_diff hu_diff m, hwu_coeff m]
  have hschur := hw.sum_norm_toeplitz_mul_sq_le M c
  have hlhs_eq : ∑ m ∈ Finset.range (M + 1),
      ‖∑ j ∈ Finset.range (m + 1), Complex.taylorCoeffZero w (m - j) * c j‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 M, ‖Complex.taylorCoeffAtZero f m‖ ^ 2 := by
    have h1 : ∑ m ∈ Finset.range (M + 1),
        ‖∑ j ∈ Finset.range (m + 1), Complex.taylorCoeffZero w (m - j) * c j‖ ^ 2 =
        ∑ m ∈ Finset.range (M + 1),
          ‖if m = 0 then (0 : ℂ) else Complex.taylorCoeffAtZero f m‖ ^ 2 :=
      Finset.sum_congr rfl fun m hm ↦ by rw [htoeplitz_eq m hm]
    rw [h1, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M),
      show Finset.Ico 1 (M + 1) = Finset.Icc 1 M by
        ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
    simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [ite_eq_right (by have := (Finset.mem_Icc.mp hm).1; omega)]
  have hrhs_eq : ∑ j ∈ Finset.range (M + 1), ‖c j‖ ^ 2 =
      (1 - ‖f 0‖ ^ 2) ^ 2 +
        ‖f 0‖ ^ 2 * ∑ m ∈ Finset.Icc 1 (M - 1), ‖Complex.taylorCoeffAtZero f m‖ ^ 2 := by
    have hsplit : ∑ j ∈ Finset.range M, ‖Complex.taylorCoeffAtZero u j‖ ^ 2 =
        (1 - ‖f 0‖ ^ 2) ^ 2 +
          ‖f 0‖ ^ 2 * ∑ m ∈ Finset.Icc 1 (M - 1), ‖Complex.taylorCoeffAtZero f m‖ ^ 2 := by
      have hM_eq : M = (M - 1) + 1 := by omega
      have htail : ∑ m ∈ Finset.Icc 1 (M - 1), ‖Complex.taylorCoeffAtZero u m‖ ^ 2 =
          ‖a₀‖ ^ 2 * ∑ m ∈ Finset.Icc 1 (M - 1), ‖Complex.taylorCoeffAtZero f m‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hu_coeff_pos m (Finset.mem_Icc.mp hm).1, norm_mul, norm_neg, norm_star, mul_pow]
      conv_lhs => rw [hM_eq, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
      rw [show Finset.Ico 1 (M - 1 + 1) = Finset.Icc 1 (M - 1) by
          ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
        hu_coeff0, Complex.norm_of_nonneg ha₀_sq_pos.le, htail]
    have hcon : ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 =
        ∑ j ∈ Finset.range M, ‖Complex.taylorCoeffAtZero u j‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.mem_range.mp hj]
    rw [Finset.sum_range_succ, show c M = 0 by simp [c], norm_zero,
      zero_pow two_ne_zero, add_zero, hcon, hsplit]
  linarith [hschur, hlhs_eq, hrhs_eq]

/-- **Rogosinski's partial-sum $L^2$ subordination inequality**:
for any $f \in \mathcal{B}$ and $N \in \mathbb{N}$,
$\sum_{n=1}^N |a_n|^2 \le \sum_{n=1}^N (1 - |a_0|^2)^2 |a_0|^{2(n-1)}$. -/
theorem rogosinski_subordination_partial_sq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖Complex.taylorCoeffAtZero f n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ (n - 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hstep := rogosinski_step_le hf (Nat.succ_pos k)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hstep
    simp only [Complex.taylorCoeffAtZero_zero] at ih ⊢
    have hrhs : ∑ n ∈ Finset.Icc 1 (k + 1),
          (1 - ‖f 0‖ ^ 2) ^ 2 * (‖f 0‖ ^ 2) ^ (n - 1) =
        (1 - ‖f 0‖ ^ 2) ^ 2 +
          ‖f 0‖ ^ 2 * ∑ n ∈ Finset.Icc 1 k, (1 - ‖f 0‖ ^ 2) ^ 2 * (‖f 0‖ ^ 2) ^ (n - 1) := by
      rw [sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ',
        sum_Icc_one_eq_sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hrhs]
    exact hstep.trans (add_le_add_right (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) _)

private lemma abel_sum_le_of_partial_le {a b lam : ℕ → ℝ}
    (hpart : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n ≤ ∑ n ∈ Finset.Icc 1 N, b n)
    (hlam_nn : ∀ n : ℕ, 0 ≤ lam n)
    (hlam_anti : ∀ n : ℕ, 1 ≤ n → lam (n + 1) ≤ lam n) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * lam n ≤ ∑ n ∈ Finset.Icc 1 N, b n * lam n := by
  have hab_id : ∀ (u : ℕ → ℝ) (M : ℕ), 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, u n * lam n =
        (∑ k ∈ Finset.Icc 1 (M - 1), (∑ n ∈ Finset.Icc 1 k, u n) * (lam k - lam (k + 1))) +
          (∑ n ∈ Finset.Icc 1 M, u n) * lam M := by
    intro u M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Icc_one_succ, ih, Nat.add_sub_cancel M 1]
      have hs := sum_Icc_one_succ (fun k ↦ (∑ n ∈ Finset.Icc 1 k, u n) * (lam k - lam (k + 1)))
        (M - 1)
      rw [Nat.sub_add_cancel hM] at hs
      rw [hs, sum_Icc_one_succ u M]
      ring
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    rw [hab_id a N hN1, hab_id b N hN1]
    exact add_le_add (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hpart k)
      (sub_nonneg.mpr (hlam_anti k (Finset.mem_Icc.mp hk).1)))
      (mul_le_mul_of_nonneg_right (hpart N) (hlam_nn N))

/-- **Littlewood–Rogosinski radial $L^2$ subordination bound**:
for any $f \in \mathcal{B}$ and $0 \le r < 1$,
$\sum_{k=1}^\infty |a_k|^2 r^{2k} \le \frac{(1 - |a_0|^2)^2 r^2}{1 - |a_0|^2 r^2}$. -/
theorem radial_l2_subordination_bound {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 * r ^ 2 /
        (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 * r ^ 2) := by
  have h := hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le (u := r ^ 2)
    (sq_nonneg r) (pow_le_one₀ hr0 hr1.le)
  rw [Complex.taylorCoeffAtZero_zero, mul_comm ((1 - ‖f 0‖ ^ 2) ^ 2) (r ^ 2)]
  simpa only [pow_mul] using h

end SubordinationAndAbel

/-! ### Planar Area $S_r(f)$ Formula and Kayumov–Ponnusamy Bound -/

section PlanarArea

/-- **Planar area Parseval formula**: for any $f \in \mathcal{B}$ and $0 \le r < 1$,
$S_r(f) / \pi = \sum_{n=1}^\infty n |a_n|^2 r^{2n}$. -/
theorem planarAreaSr_eq_tsum {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.discSubdiskArea f r / Real.pi =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 *
        r ^ (2 * (n + 1)) := by
  exact (Complex.discSubdiskArea_div_pi_eq_tsum_succ hf.differentiableOn hr0 hr1).trans
    (tsum_congr fun n ↦ by push_cast; rfl)

private lemma sum_range_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 1 / (1 - x) ^ 2 := by
  have hid : (1 - x) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k =
      1 - ((N + 1 : ℕ) : ℝ) * x ^ N + (N : ℝ) * x ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; rw [pow_succ x N]; ring
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hrem : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ N - (N : ℝ) * x ^ (N + 1) := by
    rw [pow_succ, show ((N + 1 : ℕ) : ℝ) * x ^ N - (N : ℝ) * (x ^ N * x) =
      (N : ℝ) * x ^ N * (1 - x) + x ^ N by push_cast; ring]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) h1x.le)
      (pow_nonneg hx0 _)
  rw [le_div_iff₀ (sq_pos_of_pos h1x), mul_comm, hid]
  linarith

/-- **Kayumov–Ponnusamy sharp planar area bound**:
for any $f \in \mathcal{B}$ and $0 \le r \le 1/\sqrt{2}$,
$S_r(f) / \pi \le \frac{r^2 (1 - |a_0|^2)^2}{(1 - |a_0|^2 r^2)^2}$. -/
theorem planarAreaSr_le {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / Real.sqrt 2) :
    Complex.discSubdiskArea f r / Real.pi ≤
      r ^ 2 * (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 /
        (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 * r ^ 2) ^ 2 := by
  have hr_sq : r ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ hr0 hr1 2).trans_eq <| by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr_lt1 : r < 1 := by nlinarith
  rw [planarAreaSr_eq_tsum hf hr0 hr_lt1]
  have ha0_lt : ‖Complex.taylorCoeffAtZero f 0‖ < 1 := by
    simpa using hf.norm_apply_zero_lt_one
  have ha0_sq_lt : ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (Complex.taylorCoeffAtZero f 0)]
  have hden_pos : 0 < 1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 * r ^ 2 := by
    nlinarith [sq_nonneg ‖Complex.taylorCoeffAtZero f 0‖, sq_nonneg r]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  rw [show ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 *
        r ^ (2 * (n + 1)) =
      ∑ k ∈ Finset.range N, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 *
        (((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1))) by
    refine Finset.sum_congr rfl fun k _ ↦ by ring,
    ← sum_Icc_one_eq_sum_range_succ
      (fun n ↦ ‖Complex.taylorCoeffAtZero f n‖ ^ 2 * ((n : ℝ) * r ^ (2 * n))) N]
  have habel := abel_sum_le_of_partial_le (fun M ↦ rogosinski_subordination_partial_sq hf M)
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 (2 * n))) (fun n hn ↦ by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      have hn_r : ((n + 1 : ℕ) : ℝ) * r ^ 2 ≤ (n : ℝ) := by
        have h1 : (n : ℝ) ≥ 1 := by exact_mod_cast hn
        calc ((n + 1 : ℕ) : ℝ) * r ^ 2 ≤ ((n : ℝ) + 1) * (1 / 2) := by
              push_cast; exact mul_le_mul_of_nonneg_left hr_sq (by positivity)
          _ ≤ (n : ℝ) := by linarith
      calc ((n + 1 : ℕ) : ℝ) * (r ^ (2 * n) * r ^ 2) =
            (((n + 1 : ℕ) : ℝ) * r ^ 2) * r ^ (2 * n) := by ring
        _ ≤ (n : ℝ) * r ^ (2 * n) := mul_le_mul_of_nonneg_right hn_r (pow_nonneg hr0 _)) N
  refine habel.trans ?_
  rw [sum_Icc_one_eq_sum_range_succ]
  have hgeo : ∑ k ∈ Finset.range N, (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ (k + 1 - 1) *
        (((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1))) =
      r ^ 2 * (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        ∑ k ∈ Finset.range N,
          ((k + 1 : ℕ) : ℝ) * (‖Complex.taylorCoeffAtZero f 0‖ ^ 2 * r ^ 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel, mul_pow, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul r 2 k]
    ring
  rw [hgeo, div_eq_mul_inv]
  have hsum := sum_range_succ_mul_pow_le (x := ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 * r ^ 2)
    (by positivity) (by nlinarith [sq_nonneg r]) N
  rw [one_div] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end PlanarArea

/-! ### Abel Subordination and Linear Majorant Bounds -/

section SubordinationGrowth

/-- **Monotone-weight Rogosinski–Abel series inequality**: for any $f \in \mathcal{B}$ and any
non-negative sequence $\lambda_n$ ($n \ge 1$) satisfying $\lambda_{n+1} \le \lambda_n$ and
summability against $|a_0|^{2(n-1)}$,
$\sum_{k=1}^\infty |a_k|^2 \lambda_k \le (1 - |a_0|^2)^2 \sum_{k=1}^\infty |a_0|^{2(k-1)}
\lambda_k$. -/
theorem tsum_norm_sq_mul_antitone_le {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {lam : ℕ → ℝ} (hlam_nn : ∀ n : ℕ, 0 ≤ lam n)
    (hlam_anti : ∀ n : ℕ, 1 ≤ n → lam (n + 1) ≤ lam n)
    (hsumm : Summable fun k : ℕ ↦ (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ k * lam (k + 1)) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * lam (k + 1) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        ∑' k : ℕ, (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ k * lam (k + 1) := by
  refine Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (sq_nonneg _) (hlam_nn (k + 1)))
    fun N ↦ ?_
  rw [← sum_Icc_one_eq_sum_range_succ (fun n ↦ ‖Complex.taylorCoeffAtZero f n‖ ^ 2 * lam n) N]
  refine (abel_sum_le_of_partial_le (fun M ↦ rogosinski_subordination_partial_sq hf M)
    hlam_nn hlam_anti N).trans ?_
  rw [sum_Icc_one_eq_sum_range_succ]
  have hrew : ∑ k ∈ Finset.range N, (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ (k + 1 - 1) * lam (k + 1) =
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ 2 *
        ∑ k ∈ Finset.range N, (‖Complex.taylorCoeffAtZero f 0‖ ^ 2) ^ k * lam (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left
    (hsumm.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (pow_nonneg (sq_nonneg _) k) (hlam_nn (k + 1)))
    (sq_nonneg _)

/-- **Subordination linear majorant bound for $r \le |a_0|$**: for any $f \in \mathcal{B}$ and
$0 \le r \le |a_0| < 1$, $\sum_{k=1}^\infty |a_k| r^k \le \frac{(1 - |a_0|^2) r}{1 - |a_0| r}$. -/
theorem tsum_norm_mul_pow_le_of_le_norm_zero {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    (r : ℝ) (hr0 : 0 ≤ r) (hra : r ≤ ‖Complex.taylorCoeffAtZero f 0‖) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * r /
        (1 - ‖Complex.taylorCoeffAtZero f 0‖ * r) := by
  have hra0 : r ≤ ‖f 0‖ := by simpa using hra
  have h := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
    hr0 (by linarith [hf.norm_apply_zero_lt_one, hra0]) hra0
  simpa [Complex.taylorCoeffAtZero_zero, mul_comm r] using h

end SubordinationGrowth

end Papers.arxiv_2308_13188
