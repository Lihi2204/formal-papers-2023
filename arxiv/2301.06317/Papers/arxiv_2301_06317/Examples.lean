module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.AuYeung
public import PaperLib.NumberTheory.Harmonic.EulerSum
public import PaperLib.NumberTheory.Harmonic.LinearEulerSum
public import Papers.arxiv_2301_06317.TypeTwo

/-!
# Section 1 Identities and Examples 1–2 (`Example 1`, `Example 2`)

Formalizes the remaining Section 1 identities and the first two Section 4 examples of Batir and
Choi, *Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`) inside
`namespace Papers.arxiv_2301_06317`. (`Example 3` and repaired `Example 4` live in
`Papers/arxiv_2301_06317/ExamplesZeta.lean`, and Goldbach–Euler `\eqref{GB-Th}` lives in
`Papers/arxiv_2301_06317/GoldbachEuler.lean`.)

## Main declarations

* `Papers.arxiv_2301_06317.polygamma_add_one_eq`: polygamma shift recurrence `\eqref{Polyg-rr}`.
* `Papers.arxiv_2301_06317.hasSum_euler_harmonic_sq_shifted`,
  `Papers.arxiv_2301_06317.tsum_euler_harmonic_sq_eq`: Euler's classical identity `\eqref{e:3}`.
* `Papers.arxiv_2301_06317.linearEulerSum_eq_tsumC`,
  `Papers.arxiv_2301_06317.linearEulerSum_symm_eq`: linear harmonic sum bridge
  `\eqref{Euler-sum}` and symmetry `\eqref{Euler-sum-Symm}`.
* `Papers.arxiv_2301_06317.nonlinearEulerSum`,
  `Papers.arxiv_2301_06317.nonlinearEulerSum_def`,
  `Papers.arxiv_2301_06317.nonlinearEulerSum_singleton`,
  `Papers.arxiv_2301_06317.nonlinearEulerSum_pair`:
  nonlinear harmonic sum `\eqref{Non-Euler-sum}`.
* `Papers.arxiv_2301_06317.hasSum_example1_diff`, `Papers.arxiv_2301_06317.tsum_example1_diff`,
  `Papers.arxiv_2301_06317.linearEulerSum_two_two_complex`,
  `Papers.arxiv_2301_06317.nonlinearEulerSum_one_one_two`,
  `Papers.arxiv_2301_06317.hasSum_example1_sq`, `Papers.arxiv_2301_06317.tsum_example1_sq`:
  `Example 1` (`\eqref{PR-ex1-a}`–`\eqref{PR-ex1-d}`).
* `Papers.arxiv_2301_06317.hasSum_example2_one_zero`,
  `Papers.arxiv_2301_06317.tsum_example2_one_zero`,
  `Papers.arxiv_2301_06317.hasSum_example2_one`, `Papers.arxiv_2301_06317.tsum_example2_one`,
  `Papers.arxiv_2301_06317.hasSum_example2_one_half`,
  `Papers.arxiv_2301_06317.tsum_example2_one_half`: `Example 2`
  (`\eqref{ER-ex2-a}`–`\eqref{ER-ex2-b-1/2}`).

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 1, `\eqref{Polyg-rr}` (L96–98), `\eqref{e:3}` (L139–141),
    `\eqref{Euler-sum}`–`\eqref{Non-Euler-sum}` (L151–169).
  - Section 4 (`\label{PR}`, L1156–1213): `Example 1` and `Example 2`.

## Formalization notes

None for Section 1 or `Example 1`–`Example 2` (`Example 2` explicitly includes the omitted
half-integer exclusions from `\ref{Cor2.6}`).
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators

/-! ### Section 1 identities: polygamma shift, Euler's `ζ(3)` sum, linear & nonlinear Euler sums -/

/-- Polygamma recurrence `\eqref{Polyg-rr}` for all `k : ℕ`:
`ψ^{(k)}(z + 1) = ψ^{(k)}(z) + (-1)^k k! / z^{k + 1}` for `z ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem polygamma_add_one_eq (k : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) ≠ 0) :
    Complex.polygamma k (z + 1) =
      Complex.polygamma k z + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1) := by
  cases k with
  | zero =>
    have hz' : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ hz m (by linear_combination hm)
    simp only [Complex.polygamma_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      zero_add, pow_one, one_div]
    exact Complex.digamma_apply_add_one z hz'
  | succ k =>
    exact Complex.polygamma_add_one (Nat.succ_pos k) hz

/-- Euler's 1775 identity `\eqref{e:3}` (first equality, `HasSum` form):
`∑_{k=1}^∞ H_k / (k + 1)^2 = ζ(3)`. -/
theorem hasSum_euler_harmonic_sq_shifted :
    HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) / ((k + 2 : ℕ) : ℂ) ^ 2) (riemannZeta 3) := by
  have h := hasSum_euler_harmonic_shifted (m := 2) le_rfl
  simp only [Nat.reduceSub, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    sub_zero, Nat.cast_ofNat, show (2 + 1 : ℕ) = 3 by omega] at h
  simpa using h

/-- Euler's 1775 identity `\eqref{e:3}` (`tsum` form):
`∑_{k=1}^∞ H_k / (k + 1)^2 = (1 / 2) ∑_{k=1}^∞ H_k / k^2 = ζ(3)`. -/
theorem tsum_euler_harmonic_sq_eq :
    (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 2 : ℕ) : ℂ) ^ 2) =
        1 / 2 * (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ 2) ∧
      1 / 2 * (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ 2) = riemannZeta 3 := by
  have h1 := hasSum_euler_harmonic_sq_shifted.tsum_eq
  have h2 := tsum_euler_harmonic (m := 2) le_rfl
  simp only [Nat.reduceSub, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    sub_zero, Nat.cast_ofNat, show (2 + 1 : ℕ) = 3 by omega] at h2
  have h2' : 1 / 2 * (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ 2) =
      riemannZeta 3 := by
    linear_combination 1 / 4 * h2
  exact ⟨h1.trans h2'.symm, h2'⟩

/-- Bridge from `Harmonic.linearEulerSum p q` (`\eqref{Euler-sum}`) to complex generalized
harmonic sums for `1 ≤ p`, `2 ≤ q`. -/
theorem linearEulerSum_eq_tsumC {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (Harmonic.linearEulerSum p q : ℂ) =
      ∑' k : ℕ, genHarmonicC (k + 1) p / ((k + 1 : ℕ) : ℂ) ^ q := by
  have hs := Harmonic.summable_linearEulerSum hp hq
  have hhas : HasSum (fun k : ℕ ↦ genHarmonicC (k + 1) p / ((k + 1 : ℕ) : ℂ) ^ q)
      (Harmonic.linearEulerSum p q : ℂ) := by
    have hre := Complex.ofRealCLM.hasSum hs.hasSum
    rw [← Harmonic.linearEulerSum_def p q] at hre
    refine hre.congr_fun fun k ↦ ?_
    rw [← Complex.ofReal_natCast p, genHarmonicC_ofReal]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow]
    push_cast
    rfl
  exact hhas.tsum_eq.symm

/-- Linear Euler sum symmetry `\eqref{Euler-sum-Symm}` for `2 ≤ p`, `2 ≤ q`:
`S(p, q) + S(q, p) = ζ(p) ζ(q) + ζ(p + q)`. -/
theorem linearEulerSum_symm_eq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (Harmonic.linearEulerSum p q : ℂ) + (Harmonic.linearEulerSum q p : ℂ) =
      riemannZeta (p : ℂ) * riemannZeta (q : ℂ) + riemannZeta ((p + q : ℕ) : ℂ) := by
  have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) (Harmonic.linearEulerSum_add_symm hp hq)
  push_cast at hr
  have hpz : ((riemannZeta (p : ℂ)).re : ℂ) = riemannZeta (p : ℂ) :=
    Harmonic.coe_re_riemannZeta_nat hp
  have hqz : ((riemannZeta (q : ℂ)).re : ℂ) = riemannZeta (q : ℂ) :=
    Harmonic.coe_re_riemannZeta_nat hq
  have hpqz : ((riemannZeta ((p + q : ℕ) : ℂ)).re : ℂ) = riemannZeta ((p + q : ℕ) : ℂ) :=
    Harmonic.coe_re_riemannZeta_nat (by omega)
  rw [hpz, hqz] at hr
  push_cast at hpqz
  rw [hpqz] at hr
  push_cast
  exact hr

/-- Nonlinear Euler harmonic sum `\eqref{Non-Euler-sum}`:
`S(r₁, …, r_ℓ; q) := ∑_{n=1}^∞ (∏_{i=1}^ℓ H_n^{(r_i)}) / n^q`. -/
def nonlinearEulerSum (R : List ℕ) (q : ℕ) : ℂ :=
  ∑' k : ℕ, (R.map fun r : ℕ ↦ genHarmonicC (k + 1) (r : ℂ)).prod / ((k + 1 : ℕ) : ℂ) ^ q

/-- Definitional expansion of `nonlinearEulerSum`. -/
theorem nonlinearEulerSum_def (R : List ℕ) (q : ℕ) :
    nonlinearEulerSum R q =
      ∑' k : ℕ,
        (R.map fun r : ℕ ↦ genHarmonicC (k + 1) (r : ℂ)).prod / ((k + 1 : ℕ) : ℂ) ^ q :=
  (rfl)

/-- Singleton nonlinear Euler sum agrees with `Harmonic.linearEulerSum`. -/
theorem nonlinearEulerSum_singleton {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    nonlinearEulerSum [r] q = (Harmonic.linearEulerSum r q : ℂ) := by
  rw [nonlinearEulerSum_def, linearEulerSum_eq_tsumC hr hq]
  simp

/-- Pair nonlinear Euler sum `S(p, p; q)` agrees with `Harmonic.quadraticEulerSum p q`. -/
theorem nonlinearEulerSum_pair {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    nonlinearEulerSum [p, p] q = (Harmonic.quadraticEulerSum p q : ℂ) := by
  have hs := Harmonic.summable_quadraticEulerSum hp hq
  have hhas : HasSum
      (fun k : ℕ ↦
        (([p, p] : List ℕ).map fun r : ℕ ↦ genHarmonicC (k + 1) (r : ℂ)).prod /
          ((k + 1 : ℕ) : ℂ) ^ q)
      (Harmonic.quadraticEulerSum p q : ℂ) := by
    have hre := Complex.ofRealCLM.hasSum hs.hasSum
    rw [← Harmonic.quadraticEulerSum_def p q] at hre
    refine hre.congr_fun fun k ↦ ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← sq]
    rw [← Complex.ofReal_natCast p, genHarmonicC_ofReal]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow]
    push_cast
    rfl
  exact hhas.tsum_eq

/-! ### Example 1 (`\eqref{PR-ex1-a}`–`\eqref{PR-ex1-d}`) -/

/-- **`Example 1`, equation `\eqref{PR-ex1-a}` (`HasSum` form)**:
for `1 ≤ m`, `∑_{k=1}^∞ (H_k^2 - H_k^{(2)}) / k^{m + 1} = S(1^2; m + 1) - S(2, m + 1)`. -/
theorem hasSum_example1_diff {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      (nonlinearEulerSum [1, 1] (m + 1) - (Harmonic.linearEulerSum 2 (m + 1) : ℂ)) := by
  have hs_quad : Summable (fun k : ℕ ↦
      ((harmonic (k + 1) : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ (m + 1))) := by
    have hs := (Harmonic.summable_quadraticEulerSum le_rfl (by omega : 2 ≤ m + 1)).hasSum
    have hre := Complex.ofRealCLM.hasSum hs
    refine (hre.congr_fun fun k ↦ ?_).summable
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow, Nat.cast_one,
      Harmonic.genHarmonic_one]
    push_cast
    rfl
  have hs_lin : Summable (fun k : ℕ ↦
      genHarmonicC (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) := by
    have hs := (Harmonic.summable_linearEulerSum (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 1)).hasSum
    have hre := Complex.ofRealCLM.hasSum hs
    refine (hre.congr_fun fun k ↦ ?_).summable
    rw [show (2 : ℂ) = (((2 : ℕ) : ℝ) : ℂ) by norm_num, genHarmonicC_ofReal]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow]
    push_cast
    rfl
  have h1 : HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      (nonlinearEulerSum [1, 1] (m + 1)) := by
    rw [nonlinearEulerSum_def]
    have htsum : (∑' k : ℕ,
        (([1, 1] : List ℕ).map fun r : ℕ ↦ genHarmonicC (k + 1) (r : ℂ)).prod /
          ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
        ∑' k : ℕ, (harmonic (k + 1) : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ (m + 1) := by
      refine tsum_congr fun k ↦ ?_
      simp [sq]
    rw [htsum]
    exact hs_quad.hasSum
  have h2 : HasSum (fun k : ℕ ↦ genHarmonicC (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      (Harmonic.linearEulerSum 2 (m + 1) : ℂ) := by
    rw [linearEulerSum_eq_tsumC (by omega) (by omega)]
    exact hs_lin.hasSum
  refine (h1.sub h2).congr_fun fun k ↦ ?_
  ring

/-- **`Example 1`, equation `\eqref{PR-ex1-a}` (`tsum` form)**. -/
theorem tsum_example1_diff {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ,
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
      nonlinearEulerSum [1, 1] (m + 1) - (Harmonic.linearEulerSum 2 (m + 1) : ℂ) :=
  (hasSum_example1_diff hm).tsum_eq

/-- **`Example 1`, equation `\eqref{PR-ex1-c}`**: `S(2, 2) = 7 / 4 * ζ(4)`. -/
theorem linearEulerSum_two_two_complex :
    (Harmonic.linearEulerSum 2 2 : ℂ) = 7 / 4 * riemannZeta 4 := by
  have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) Harmonic.linearEulerSum_two_two
  push_cast at hr
  have hz4 : ((riemannZeta 4).re : ℂ) = riemannZeta 4 := by
    simpa using Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 4)
  rwa [hz4] at hr

/-- **`Example 1`, equation `\eqref{PR-ex1-d}`** (Au-Yeung): `S(1^2; 2) = 17 / 4 * ζ(4)`. -/
theorem nonlinearEulerSum_one_one_two :
    nonlinearEulerSum [1, 1] 2 = 17 / 4 * riemannZeta 4 := by
  rw [nonlinearEulerSum_pair le_rfl (by omega)]
  have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) Harmonic.quadraticEulerSum_one_two
  push_cast at hr
  have hz4 : ((riemannZeta 4).re : ℂ) = riemannZeta 4 := by
    simpa using Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 4)
  rwa [hz4] at hr

/-- **`Example 1`, equation `\eqref{PR-ex1-b}` (`HasSum` form)**:
`∑_{k=1}^∞ (H_k^2 - H_k^{(2)}) / k^2 = S(1^2; 2) - S(2, 2) = 5 / 2 * ζ(4)`. -/
theorem hasSum_example1_sq :
    HasSum (fun k : ℕ ↦
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ 2)
      (5 / 2 * riemannZeta 4) := by
  have h := hasSum_example1_diff (m := 1) le_rfl
  rw [nonlinearEulerSum_one_one_two, linearEulerSum_two_two_complex] at h
  convert h using 1
  ring

/-- **`Example 1`, equation `\eqref{PR-ex1-b}` (`tsum` form, also matching `\ref{Cor2.4}` at
`m = 1`)**. -/
theorem tsum_example1_sq :
    (∑' k : ℕ, ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ 2) =
        nonlinearEulerSum [1, 1] 2 - (Harmonic.linearEulerSum 2 2 : ℂ) ∧
      nonlinearEulerSum [1, 1] 2 - (Harmonic.linearEulerSum 2 2 : ℂ) = 5 / 2 * riemannZeta 4 := by
  have h1 := tsum_example1_diff (m := 1) le_rfl
  have h2 := tsum_quadratic_harmonic_diff (m := 1) le_rfl
  have hz2 : ((riemannZeta 2).re : ℂ) = riemannZeta 2 := by
    simpa using Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 2)
  have hz4 : ((riemannZeta 4).re : ℂ) = riemannZeta 4 := by
    simpa using Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 4)
  have hz24 : riemannZeta 2 * riemannZeta 2 = 5 / 2 * riemannZeta 4 := by
    rw [← hz2, ← hz4, Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re]
    push_cast
    ring
  simp only [Nat.reduceAdd, Nat.cast_one, show (1 - 1 : ℕ) = 0 by omega,
    Finset.Icc_eq_empty_of_lt (by omega : 2 > 1), Finset.sum_empty,
    Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), sub_zero, mul_zero, add_zero,
    Nat.cast_ofNat] at h1 h2
  rw [hz24] at h2
  have hval : (∑' k : ℕ, ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) /
      ((k + 1 : ℕ) : ℂ) ^ 2) = 5 / 2 * riemannZeta 4 := by
    convert h2 using 1
    ring
  exact ⟨h1, h1.symm.trans hval⟩

/-! ### Example 2 (`\eqref{ER-ex2-a}`–`\eqref{ER-ex2-b-1/2}`) -/

private theorem gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

private theorem poly_half_add_nat_ne_zero (k : ℕ) : (1 / 2 : ℂ) + (k : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **`Example 2`, equation `\eqref{ER-ex2-a}` (`HasSum` form)**:
`∑_{k=1}^∞ (2 H_{2k} - H_k) * choose(2k, k) / ((k + 1) * 4^{k + 1}) = 1`. -/
theorem hasSum_example2_one_zero :
    HasSum (fun k : ℕ ↦
        (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
          ((2 * (k + 1)).choose (k + 1) : ℂ) /
          (((k + 2 : ℕ) : ℂ) * (4 : ℂ) ^ (k + 2))) 1 := by
  have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp_half : ∀ k : ℕ, 1 ≤ k → (1 : ℂ) ≠ (1 - 2 * (k : ℂ)) / 2 := fun k hk h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbase := hasSum_central_binom_harmonic_series (p := 1) 0 hp1 hp_half
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, iteratedDeriv_zero,
    Complex.Gamma_one, one_div] at hbase
  have hG32 : Complex.Gamma ((1 : ℂ) + 2⁻¹) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 : ℂ) + 2⁻¹ = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num), gamma_one_half_eq_sqrt_pi]
  have hdig32 : Complex.digamma ((1 : ℂ) + 2⁻¹) = Complex.digamma (1 / 2 : ℂ) + 2 := by
    have hd := Complex.digamma_apply_add_one (1 / 2 : ℂ)
      (fun m hm ↦ poly_half_add_nat_ne_zero m (by linear_combination hm))
    rw [show (1 : ℂ) + 2⁻¹ = (1 / 2 : ℂ) + 1 by norm_num, hd]
    norm_num
  have hrhs : (Real.sqrt Real.pi : ℂ) * ((Complex.Gamma ((1 : ℂ) + 2⁻¹))⁻¹ *
      (Complex.digamma 2⁻¹ - Complex.digamma ((1 : ℂ) + 2⁻¹))) = -4 := by
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    rw [hG32, hdig32, show (2⁻¹ : ℂ) = 1 / 2 by norm_num]
    field_simp [hsqrt_ne]
    ring
  rw [hrhs] at hbase
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  simp only [Finset.sum_range_one, Nat.cast_zero, harmonic_zero, Rat.cast_zero, mul_zero,
    sub_self, Nat.choose_zero_right, zero_mul, pow_zero, add_zero, one_mul,
    zero_div, sub_zero] at hshift
  have hscaled := hshift.mul_left (-1 / 4 : ℂ)
  rw [show (-1 / 4 : ℂ) * (-4 : ℂ) = 1 by norm_num] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  rw [pow_succ ((4 : ℂ)) (k + 1)]
  have h1 : (1 : ℂ) + ((k + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [h1]
  ring

/-- **`Example 2`, equation `\eqref{ER-ex2-a}` (`tsum` form)**. -/
theorem tsum_example2_one_zero :
    (∑' k : ℕ, (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
        ((2 * (k + 1)).choose (k + 1) : ℂ) / (((k + 2 : ℕ) : ℂ) * (4 : ℂ) ^ (k + 2))) = 1 :=
  hasSum_example2_one_zero.tsum_eq

/-- **`Example 2`, equation `\eqref{ER-ex2-b}` (`HasSum` form)**:
for `p ∈ ℂ \ ℤ_{≤ 0}` with `p ≠ (1 - 2k)/2` (`k ≥ 1`),
`∑_{k=1}^∞ (2 H_{2k} - H_k) choose(2k, k) / ((p + k)^2 4^k)` equals
`Γ(1/2) Γ(p) / Γ(p + 1/2) * ((ψ(p) - ψ(p + 1/2)) * (ψ(1/2) - ψ(p + 1/2)) - ψ'(p + 1/2))`. -/
theorem hasSum_example2_one {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_half : ∀ k : ℕ, 1 ≤ k → p ≠ (1 - 2 * (k : ℂ)) / 2) :
    HasSum (fun k : ℕ ↦
        (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
          ((2 * (k + 1)).choose (k + 1) : ℂ) /
          ((p + ((k + 1 : ℕ) : ℂ)) ^ 2 * (4 : ℂ) ^ (k + 1)))
      (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma p / Complex.Gamma (p + 1 / 2) *
        ((Complex.digamma p - Complex.digamma (p + 1 / 2)) *
            (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (p + 1 / 2)) -
          Complex.polygamma 1 (p + 1 / 2))) := by
  have hp_ne : ∀ m : ℕ, p ≠ -(m : ℂ) := fun m hm ↦ hp m (by linear_combination hm)
  have hp12_ne : ∀ m : ℕ, p + 1 / 2 ≠ -(m : ℂ) := fun m hm ↦ by
    rcases m with _ | m
    · exact hp_half 1 le_rfl (by push_cast at hm ⊢; linear_combination hm)
    · exact hp_half (m + 2) (by omega) (by push_cast at hm ⊢; linear_combination hm)
  have hG1 : HasDerivAt Complex.Gamma (Complex.Gamma p * Complex.digamma p) p := by
    have hdiff := (Complex.differentiableAt_Gamma p hp_ne).hasDerivAt
    have hd : deriv Complex.Gamma p = Complex.Gamma p * Complex.digamma p := by
      rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hp_ne)]
    rwa [hd] at hdiff
  have hG2 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s + 1 / 2))
      (Complex.Gamma (p + 1 / 2) * Complex.digamma (p + 1 / 2)) p := by
    have hdiff := (Complex.differentiableAt_Gamma (p + 1 / 2) hp12_ne).hasDerivAt
    have hd : deriv Complex.Gamma (p + 1 / 2) =
        Complex.Gamma (p + 1 / 2) * Complex.digamma (p + 1 / 2) := by
      rw [Complex.digamma_def, logDeriv_apply,
        mul_div_cancel₀ _ (Complex.Gamma_ne_zero hp12_ne)]
    have hc := hdiff.comp p ((hasDerivAt_id' p).add_const (1 / 2 : ℂ))
    dsimp [Function.comp_def] at hc
    rwa [mul_one, hd] at hc
  have hG2_ne : Complex.Gamma (p + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero hp12_ne
  have hquot : HasDerivAt (fun s : ℂ ↦ Complex.Gamma s / Complex.Gamma (s + 1 / 2))
      (Complex.Gamma p / Complex.Gamma (p + 1 / 2) *
        (Complex.digamma p - Complex.digamma (p + 1 / 2))) p := by
    refine (hG1.div hG2 hG2_ne).congr_deriv ?_
    field_simp [hG2_ne]
  have hpg : HasDerivAt (fun s : ℂ ↦ Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))
      (-Complex.polygamma 1 (p + 1 / 2)) p := by
    have hd0 : HasDerivAt Complex.digamma (Complex.polygamma 1 (p + 1 / 2)) (p + 1 / 2) := by
      have hdiff := (Complex.differentiableAt_polygamma (z := p + 1 / 2) 0 (fun m hm ↦
        hp12_ne m (by linear_combination hm))).hasDerivAt
      rw [← Complex.polygamma_succ 0 (p + 1 / 2)] at hdiff
      have hpg0 : Complex.polygamma 0 = Complex.digamma := funext Complex.polygamma_zero
      rwa [hpg0] at hdiff
    have hc := hd0.comp p ((hasDerivAt_id' p).add_const (1 / 2 : ℂ))
    dsimp [Function.comp_def] at hc
    rw [mul_one] at hc
    exact hc.const_sub (Complex.digamma (1 / 2 : ℂ))
  have hprod := hquot.fun_mul hpg
  have hbase := hasSum_central_binom_harmonic_series (p := p) 1 hp hp_half
  rw [iteratedDeriv_one, hprod.deriv, ← gamma_one_half_eq_sqrt_pi] at hbase
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  simp only [Finset.sum_range_one, Nat.cast_zero, harmonic_zero, Rat.cast_zero, mul_zero,
    sub_self, Nat.choose_zero_right, zero_mul, pow_zero, add_zero, one_mul, zero_div,
    sub_zero] at hshift
  have hneg := hshift.neg
  have hrhs : -(Complex.Gamma (1 / 2 : ℂ) * (-1 : ℂ) ^ 1 / ((1 : ℕ).factorial : ℂ) *
      (Complex.Gamma p / Complex.Gamma (p + 1 / 2) *
          (Complex.digamma p - Complex.digamma (p + 1 / 2)) *
          (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (p + 1 / 2)) +
        Complex.Gamma p / Complex.Gamma (p + 1 / 2) * (-Complex.polygamma 1 (p + 1 / 2)))) =
      Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma p / Complex.Gamma (p + 1 / 2) *
        ((Complex.digamma p - Complex.digamma (p + 1 / 2)) *
            (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (p + 1 / 2)) -
          Complex.polygamma 1 (p + 1 / 2)) := by
    norm_num
    ring
  rw [hrhs] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  ring

/-- **`Example 2`, equation `\eqref{ER-ex2-b}` (`tsum` form)**. -/
theorem tsum_example2_one {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_half : ∀ k : ℕ, 1 ≤ k → p ≠ (1 - 2 * (k : ℂ)) / 2) :
    (∑' k : ℕ, (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
        ((2 * (k + 1)).choose (k + 1) : ℂ) /
        ((p + ((k + 1 : ℕ) : ℂ)) ^ 2 * (4 : ℂ) ^ (k + 1))) =
      Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma p / Complex.Gamma (p + 1 / 2) *
        ((Complex.digamma p - Complex.digamma (p + 1 / 2)) *
            (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (p + 1 / 2)) -
          Complex.polygamma 1 (p + 1 / 2)) :=
  (hasSum_example2_one hp hp_half).tsum_eq

/-- **`Example 2`, equation `\eqref{ER-ex2-b-1/2}` (`HasSum` form)**:
`∑_{k=1}^∞ (2 H_{2k} - H_k) choose(2k, k) / ((k + 1/2)^2 4^k) = π (4 log^2 2 - π^2 / 6)`. -/
theorem hasSum_example2_one_half :
    HasSum (fun k : ℕ ↦
        (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
          ((2 * (k + 1)).choose (k + 1) : ℂ) /
          ((((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2 * (4 : ℂ) ^ (k + 1)))
      ((Real.pi : ℂ) * (4 * (Complex.log 2) ^ 2 - (Real.pi : ℂ) ^ 2 / 6)) := by
  have hp_half : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℂ) ≠ (1 - 2 * (k : ℂ)) / 2 := fun k hk h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h := hasSum_example2_one poly_half_add_nat_ne_zero hp_half
  have hpre : Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) /
      Complex.Gamma ((1 / 2 : ℂ) + 1 / 2) = (Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, div_one,
      gamma_one_half_eq_sqrt_pi, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsq : (Complex.digamma (1 / 2 : ℂ) - Complex.digamma ((1 / 2 : ℂ) + 1 / 2)) *
        (Complex.digamma (1 / 2 : ℂ) - Complex.digamma ((1 / 2 : ℂ) + 1 / 2)) -
      Complex.polygamma 1 ((1 / 2 : ℂ) + 1 / 2) =
      4 * (Complex.log 2) ^ 2 - (Real.pi : ℂ) ^ 2 / 6 := by
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.digamma_one_half,
      Complex.digamma_one, Complex.polygamma_one_one]
    ring
  rw [hpre, hsq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [add_comm (1 / 2 : ℂ) ((k + 1 : ℕ) : ℂ)]

/-- **`Example 2`, equation `\eqref{ER-ex2-b-1/2}` (`tsum` form)**. -/
theorem tsum_example2_one_half :
    (∑' k : ℕ, (2 * (harmonic (2 * (k + 1)) : ℂ) - (harmonic (k + 1) : ℂ)) *
        ((2 * (k + 1)).choose (k + 1) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2 * (4 : ℂ) ^ (k + 1))) =
      (Real.pi : ℂ) * (4 * (Complex.log 2) ^ 2 - (Real.pi : ℂ) ^ 2 / 6) :=
  hasSum_example2_one_half.tsum_eq

end

end Papers.arxiv_2301_06317
