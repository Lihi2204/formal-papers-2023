module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Haonan Zhang,
   "Approximation of polynomials from Walsh tail spaces", arXiv:2311.09021,
   https://arxiv.org/abs/2311.09021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.BohnenblustHille
public import PaperLib.Analysis.Interpolation.SequenceCouple
public import Papers.arxiv_2311_09021.Defs

/-!
# Tail Approximation of General Polynomials via Figiel Projections and Bohnenblust–Hille

Formalization of the general polynomial tail-approximation theory of Eskenazis–Zhang
(`arXiv:2311.09021`, *Approximation of polynomials from Walsh tail spaces*):

1. **Figiel's Rademacher projection bounds**: level-$\ell$ and truncated degree-$\le d$
   $L^\infty$ estimates for degree-$\le k$ Walsh polynomials (`figiel_fourierLevelProj_norm_le`,
   `figiel_fourierTruncProj_norm_le`), together with the factorial and $e\,k^d$ bounds on the
   extremal Chebyshev coefficients `Polynomial.Chebyshev.chebyshevTildeCoeff`.
2. **Discrete Bohnenblust–Hille inequality**: $\ell_{2d/(d+1)}$ coefficient bound
   `bohnenblustHille_polynomial_ineq` on `fourierVec n d f` (whose ambient dimension is
   `degLECard n d = ∑ j ∈ Finset.range (d + 1), n.choose j` by `degLECard_eq_sum`), together
   with exact `degLESubsets` and `Finset (Fin n)` sum formulations matching the sharp constant
   `discreteBohnenblustHilleConst d ≥ 1` (`one_le_discreteBohnenblustHilleConst`).
3. **Dual Bohnenblust–Hille exponent and Figiel–BH factor**: `bhConjExponent d` equal to `⊤`
   for $d \le 1$ and $\frac{2d}{d-1}$ for $d \ge 2$ (agreeing with
   `(2 * (d : ℝ≥0∞)) / ((d : ℝ≥0∞) - 1)` for all $d \ge 1$), Hölder conjugacy against
   `TauCeti.bhExponent d`, and `sigmaFigielBH k d`.
4. **Dual interpolation inequality and main theorem**: `lem_dual_main` bounding the intersection
   norm on `fourierVec n d f` by the $L^\infty$ distance to `walshMidSubspace n d k`, yielding
   `tailInfDist_le_seqKFunctional_sigma`, `tailInfDist_le_seqKFunctional_explicit`, and
   `tailInfDist_le_seqKFunctional_main` with $C_d = e\,B_d$.
5. **Dual Bohnenblust–Hille inequality and optimality**:
   `tailInfDist_le_discreteBohnenblustHille_mul` for arbitrary functions
   $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ and least-constant characterization
   `discreteBohnenblustHilleConst_le_of_forall_tailInfDist`.
6. **Active joint non-vacuity witnesses**: explicit computations at `(d, k, n) = (1, 2, 3)` and
   `(d, k, n) = (2, 3, 4)` verifying all hypotheses jointly with strictly positive LHS and RHS.

## Main declarations

- Figiel bounds: `figiel_fourierLevelProj_norm_le`, `sum_norm_fourierLevelProj_le`,
  `figiel_fourierTruncProj_norm_le`, `abs_chebyshevTildeCoeff_le_factorial`,
  `sum_abs_chebyshevTildeCoeff_le_exp_mul`, `figiel_fourierTruncProj_norm_le_exp_mul`.
- Discrete Bohnenblust–Hille: `norm_toLp_bhExponent_fourierVec_eq`,
  `norm_toLp_bhExponent_fourierVec_eq_sum_univ`, `bohnenblustHille_polynomial_ineq`,
  `bohnenblustHille_degLESubsets_ineq`, `bohnenblustHille_sum_ineq`,
  `bohnenblustHille_exponent_optimal`.
- Dual exponent & $\sigma$: `bhConjExponent`, `bhConjExponent_def`, `bhConjExponent_zero`,
  `bhConjExponent_one`, `bhConjExponent_two`, `bhConjExponent_of_two_le`,
  `bhConjExponent_eq_div`, `one_le_bhConjExponent`, `instFactOneLeBhConjExponent`,
  `fact_one_le_bhConjExponent`, `holderConjugate_bhExponent_bhConjExponent`, `sigmaFigielBH`,
  `sigmaFigielBH_def`, `one_le_sigmaFigielBH`, `sigmaFigielBH_pos`, `sigmaFigielBH_le_exp`.
- Main theorem: `lem_dual_main`, `tailInfDist_le_seqKFunctional_sigma`,
  `tailInfDist_le_seqKFunctional_explicit`, `tailInfDist_le_seqKFunctional_main`,
  `tailInfDist_le_seqKFunctional_degree_one`.
- Dual Bohnenblust–Hille (`eq:dual-bh`): `norm_toLp_bhConjExponent_fourierVec_eq_of_two_le`,
  `norm_toLp_bhConjExponent_fourierVec_one`, `tailInfDist_le_discreteBohnenblustHille_mul`,
  `tailInfDist_le_discreteBohnenblustHille_sum_of_two_le`,
  `tailInfDist_le_discreteBohnenblustHille_top_one`,
  `discreteBohnenblustHilleConst_le_of_forall_tailInfDist`,
  `discreteBohnenblustHilleConst_le_of_forall_tailInfDist_sum`.
- Joint non-vacuity witnesses: `generalPolynomials_fin_three_witness`,
  `generalPolynomials_fin_four_witness`.

## Source correspondence

- `main.tex`:
  - lines 285–288: `bohnenblustHille_polynomial_ineq`,
    `bohnenblustHille_degLESubsets_ineq`, `bohnenblustHille_sum_ineq`,
    `bohnenblustHille_exponent_optimal`.
  - lines 319–331:
    `figiel_fourierLevelProj_norm_le`, `figiel_fourierTruncProj_norm_le`,
    `abs_chebyshevTildeCoeff_le_factorial`, `sum_abs_chebyshevTildeCoeff_le_exp_mul`.
  - lines 335–352: `sigmaFigielBH`, `lem_dual_main`.
  - lines 188–194, 356–395:
    `bhConjExponent`, `tailInfDist_le_seqKFunctional_sigma`,
    `tailInfDist_le_seqKFunctional_explicit`, `tailInfDist_le_seqKFunctional_main`.
  - lines 290–311, 397–402: `tailInfDist_le_discreteBohnenblustHille_mul`,
    `discreteBohnenblustHilleConst_le_of_forall_tailInfDist`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction.WalshTail

open MeasureTheory
open scoped BigOperators BooleanFunction ENNReal

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _))
        f =
      @norm (Ω[ι] → ℝ)
        (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _)) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

/-! ### 1. Figiel's Rademacher Projection Bounds -/

section FigielBounds

/-- **Figiel's level-$\ell$ Rademacher projection inequality**: for any $n, k, \ell \in \mathbb{N}$
and $f \in \mathscr{P}_{\le k}^n$,
$\|\mathrm{Rad}_\ell f\|_\infty \le |\tilde{c}(k, \ell)|\,\|f\|_\infty$. -/
theorem figiel_fourierLevelProj_norm_le {n k : ℕ} (l : ℕ) {f : Ω[Fin n] → ℝ}
    (hf : f ∈ walshLowSubspace n k) :
    ‖fourierLevelProj l f‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ := by
  simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
    (mem_walshLowSubspace_iff.mp hf).norm_fourierLevelProj_le l

/-- Sum-of-levels Figiel bound: for any $n, k, d \in \mathbb{N}$ and $f \in \mathscr{P}_{\le k}^n$,
$\sum_{\ell = 0}^d \|\mathrm{Rad}_\ell f\|_\infty \le
(\sum_{\ell = 0}^d |\tilde{c}(k, \ell)|)\,\|f\|_\infty$. -/
theorem sum_norm_fourierLevelProj_le {n k : ℕ} (d : ℕ) {f : Ω[Fin n] → ℝ}
    (hf : f ∈ walshLowSubspace n k) :
    ∑ l ∈ Finset.range (d + 1), ‖fourierLevelProj l f‖ ≤
      (∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖f‖ := by
  have hdeg : HasFourierDegreeLE k f := mem_walshLowSubspace_iff.mp hf
  calc ∑ l ∈ Finset.range (d + 1), ‖fourierLevelProj l f‖
      ≤ ∑ l ∈ Finset.range (d + 1),
          |Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖f‖ :=
        Finset.sum_le_sum fun l _ ↦ by
          simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
            hdeg.norm_fourierLevelProj_le l
    _ = (∑ l ∈ Finset.range (d + 1),
          |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖f‖ := (Finset.sum_mul _ _ _).symm

/-- **Figiel's truncated Rademacher projection inequality**: for any $n, k, d \in \mathbb{N}$ and
$f \in \mathscr{P}_{\le k}^n$,
$\|\mathrm{Rad}_{\le d} f\|_\infty \le \sum_{\ell = 0}^d \|\mathrm{Rad}_\ell f\|_\infty$ and
$\|\mathrm{Rad}_{\le d} f\|_\infty \le
(\sum_{\ell = 0}^d |\tilde{c}(k, \ell)|)\,\|f\|_\infty$. -/
theorem figiel_fourierTruncProj_norm_le {n k : ℕ} (d : ℕ) {f : Ω[Fin n] → ℝ}
    (hf : f ∈ walshLowSubspace n k) :
    ‖fourierTruncProj d f‖ ≤ ∑ l ∈ Finset.range (d + 1), ‖fourierLevelProj l f‖ ∧
      ‖fourierTruncProj d f‖ ≤
        (∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖f‖ :=
  ⟨by simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
      norm_fourierTruncProj_le_sum d f,
    by simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
      (mem_walshLowSubspace_iff.mp hf).norm_fourierTruncProj_le d⟩

/-- Factorial upper bound $|\tilde{c}(k, \ell)| \le \frac{k^\ell}{\ell!}$ on the extremal
Chebyshev coefficient. -/
theorem abs_chebyshevTildeCoeff_le_factorial (k l : ℕ) :
    |Polynomial.Chebyshev.chebyshevTildeCoeff k l| ≤ (k : ℝ) ^ l / (l.factorial : ℝ) :=
  Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le k l

/-- Exponential–polynomial bound on the sum of extremal Chebyshev coefficients: whenever $d \le k$,
$\sum_{\ell = 0}^d |\tilde{c}(k, \ell)| \le e\,k^d$. -/
theorem sum_abs_chebyshevTildeCoeff_le_exp_mul {k d : ℕ} (hdk : d ≤ k) :
    ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l| ≤
      Real.exp 1 * (k : ℝ) ^ d :=
  (Finset.sum_le_sum fun l _ ↦ abs_chebyshevTildeCoeff_le_factorial k l).trans
    (sum_pow_div_factorial_le_exp_mul hdk)

/-- Exponential–polynomial Figiel bound: for $d \le k$ and $f \in \mathscr{P}_{\le k}^n$,
$\|\mathrm{Rad}_{\le d} f\|_\infty \le e\,k^d\,\|f\|_\infty$. -/
theorem figiel_fourierTruncProj_norm_le_exp_mul {n k d : ℕ} (hdk : d ≤ k)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n k) :
    ‖fourierTruncProj d f‖ ≤ Real.exp 1 * (k : ℝ) ^ d * ‖f‖ := by
  simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
    (mem_walshLowSubspace_iff.mp hf).norm_fourierTruncProj_le_exp_mul hdk

end FigielBounds

/-! ### 2. Discrete Bohnenblust–Hille Inequality on `fourierVec` -/

section DiscreteBohnenblustHille

/-- Exact $\ell_{2d/(d+1)}$ norm formula on `fourierVec n d f` for $d \ge 1$. -/
theorem norm_toLp_bhExponent_fourierVec_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d)) (fourierVec n d f)‖ =
      (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) := by
  have hp_pos : 0 < TauCeti.bhExponent d := TauCeti.bhExponent_pos hd
  have htoReal : (ENNReal.ofReal (TauCeti.bhExponent d)).toReal = TauCeti.bhExponent d :=
    ENNReal.toReal_ofReal hp_pos.le
  rw [norm_toLp_fourierVec_eq (by rw [htoReal]; exact hp_pos) n d f, htoReal]

/-- For $d \ge 1$ and $f \in \mathscr{P}_{\le d}^n$, the $\ell_{2d/(d+1)}$ norm of
`fourierVec n d f` equals the full hypercube sum
$(\sum_{S \subseteq [n]} |\widehat{f}(S)|^{2d/(d+1)})^{(d+1)/(2d)}$. -/
theorem norm_toLp_bhExponent_fourierVec_eq_sum_univ {d n : ℕ} (hd : 1 ≤ d) {f : Ω[Fin n] → ℝ}
    (hf : f ∈ walshLowSubspace n d) :
    ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d)) (fourierVec n d f)‖ =
      (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) := by
  have hp_pos : 0 < TauCeti.bhExponent d := TauCeti.bhExponent_pos hd
  have hdeg : HasFourierDegreeLE d f := mem_walshLowSubspace_iff.mp hf
  rw [norm_toLp_bhExponent_fourierVec_eq hd n f]; congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
  rw [hdeg S (lt_of_not_ge fun hle ↦ hnot (mem_degLESubsets_iff.mpr hle)), abs_zero,
    Real.zero_rpow hp_pos.ne']

/-- **Discrete Bohnenblust–Hille inequality on `fourierVec`**: for $1 \le d \le n$ and every
$f \in \mathscr{P}_{\le d}^n$,
$\|\widehat{f}\|_{\ell_{2d/(d+1)}^m} \le B_d\,\|f\|_\infty$. -/
theorem bohnenblustHille_polynomial_ineq {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n d) :
    ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d)) (fourierVec n d f)‖ ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  rw [norm_toLp_bhExponent_fourierVec_eq_sum_univ hd hf]
  exact (mem_walshLowSubspace_iff.mp hf).sum_rpow_fourierCoeff_le_sharp hd hdn

/-- Exact `degLESubsets` sum form of the discrete Bohnenblust–Hille inequality for $1 \le d \le n$
and $f \in \mathscr{P}_{\le d}^n$. -/
theorem bohnenblustHille_degLESubsets_ineq {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n d) :
    (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  rw [← norm_toLp_bhExponent_fourierVec_eq hd n f]
  exact bohnenblustHille_polynomial_ineq hd hdn hf

/-- Full-hypercube sum form of the discrete Bohnenblust–Hille inequality for $1 \le d \le n$ and
$f \in \mathscr{P}_{\le d}^n$. -/
theorem bohnenblustHille_sum_ineq {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n d) :
    (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ :=
  (mem_walshLowSubspace_iff.mp hf).sum_rpow_fourierCoeff_le_sharp hd hdn

/-- **Optimality of the Bohnenblust–Hille exponent (`main.tex:288`)**: for every degree $d \ge 1$,
every smaller exponent $0 < q < \frac{2d}{d+1}$, and every constant $C \in \mathbb{R}$, there exist
$n \ge d$ and $f \in \mathscr{P}_{\le d}^n$ such that
$C\,\|f\|_\infty < \bigl(\sum_{S \subseteq [n]} |\widehat{f}(S)|^q\bigr)^{1/q}$. -/
theorem bohnenblustHille_exponent_optimal {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q)
    (hq : q < TauCeti.bhExponent d) (C : ℝ) :
    ∃ n : ℕ, d ≤ n ∧ ∃ f : Ω[Fin n] → ℝ, f ∈ walshLowSubspace n d ∧
      C * ‖f‖ < (∑ S : Finset (Fin n), |fourierCoeff f S| ^ q) ^ (1 / q) := by
  obtain ⟨n, hdn, f, hf, hlt⟩ :=
    not_exists_const_forall_sum_rpow_fourierCoeff_le_of_lt_bhExponent hd hq0 hq C
  exact ⟨n, hdn, f, mem_walshLowSubspace_iff.mpr hf, hlt⟩

end DiscreteBohnenblustHille

/-! ### 3. Dual Bohnenblust–Hille Exponent `bhConjExponent` and `sigmaFigielBH` -/

section DualExponentAndSigma

/-- Extended conjugate exponent $p_d^* = \frac{2d}{d - 1} \in [1, \infty]$ of the
Bohnenblust–Hille exponent $p_d = \frac{2d}{d + 1}$: equal to $\infty$ when $d \le 1$ and
$\mathrm{ENNReal.ofReal}(2d / (d - 1))$ when $d \ge 2$. -/
def bhConjExponent (d : ℕ) : ℝ≥0∞ :=
  if d ≤ 1 then ⊤ else ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) - 1))

/-- Definitional unfolding of `bhConjExponent`. -/
lemma bhConjExponent_def (d : ℕ) :
    bhConjExponent d = if d ≤ 1 then ⊤ else ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) - 1)) :=
  rfl

/-- At $d = 0$, `bhConjExponent 0 = ⊤`. -/
@[simp, grind =]
lemma bhConjExponent_zero : bhConjExponent 0 = ⊤ := by simp [bhConjExponent_def]

/-- At $d = 1$, `bhConjExponent 1 = ⊤`. -/
@[simp, grind =]
lemma bhConjExponent_one : bhConjExponent 1 = ⊤ := by simp [bhConjExponent_def]

/-- Evaluation of `bhConjExponent d` for $d \ge 2$. -/
lemma bhConjExponent_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    bhConjExponent d = ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) - 1)) := by
  have hnot : ¬ d ≤ 1 := by omega
  simp [bhConjExponent_def, hnot]

/-- At $d = 2$, `bhConjExponent 2 = 4`. -/
@[simp, grind =]
lemma bhConjExponent_two : bhConjExponent 2 = 4 := by
  rw [bhConjExponent_of_two_le le_rfl]
  norm_num

/-- Real `.toReal` value of `bhConjExponent d` for $d \ge 2$. -/
lemma bhConjExponent_toReal_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (bhConjExponent d).toReal = (2 * (d : ℝ)) / ((d : ℝ) - 1) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < (d : ℝ) - 1 := by linarith
  rw [bhConjExponent_of_two_le hd, ENNReal.toReal_ofReal (div_nonneg (by positivity) hden_pos.le)]

/-- Unified extended-real formula `bhConjExponent d = (2 * (d : ℝ≥0∞)) / ((d : ℝ≥0∞) - 1)` valid
for every $d \ge 1$ (including $d = 1$, where division by $0$ in $\mathbb{R}_{\ge 0}^\infty$
yields $\infty$). -/
theorem bhConjExponent_eq_div {d : ℕ} (hd : 1 ≤ d) :
    bhConjExponent d = (2 * (d : ℝ≥0∞)) / ((d : ℝ≥0∞) - 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · rw [bhConjExponent_one, Nat.cast_one, mul_one, tsub_self, ENNReal.div_zero (by norm_num)]
  · have hd2 : 2 ≤ d := hd_gt
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hden_pos : 0 < (d : ℝ) - 1 := by linarith
    rw [bhConjExponent_of_two_le hd2, ENNReal.ofReal_div_of_pos hden_pos,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sub (d : ℝ) zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- Every value of `bhConjExponent` satisfies $1 \le \mathrm{bhConjExponent}(d)$. -/
theorem one_le_bhConjExponent (d : ℕ) : 1 ≤ bhConjExponent d := by
  by_cases hd : d ≤ 1
  · simp [bhConjExponent_def, hd]
  · have hd2 : 2 ≤ d := by omega
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    rw [bhConjExponent_of_two_le hd2, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- Canonical `Fact (1 ≤ bhConjExponent d)` instance for all $d \in \mathbb{N}$. -/
instance instFactOneLeBhConjExponent (d : ℕ) : Fact (1 ≤ bhConjExponent d) :=
  ⟨one_le_bhConjExponent d⟩

/-- `Fact (1 ≤ bhConjExponent d)` for all $d \in \mathbb{N}$. -/
theorem fact_one_le_bhConjExponent (d : ℕ) : Fact (1 ≤ bhConjExponent d) :=
  instFactOneLeBhConjExponent d

private lemma one_le_ofReal_bhExponent {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ ENNReal.ofReal (TauCeti.bhExponent d) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (TauCeti.one_le_bhExponent hd)

/-- **Hölder conjugacy** of the Bohnenblust–Hille exponent `ENNReal.ofReal (TauCeti.bhExponent d)`
and its dual `bhConjExponent d` for every $d \ge 1$ (including $(1, \infty)$ at $d = 1$). -/
theorem holderConjugate_bhExponent_bhConjExponent {d : ℕ} (hd : 1 ≤ d) :
    (ENNReal.ofReal (TauCeti.bhExponent d)).HolderConjugate (bhConjExponent d) := by
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · simpa [TauCeti.bhExponent_one, bhConjExponent_one] using ENNReal.HolderConjugate.instOneInfty
  · have hd2 : 2 ≤ d := hd_gt
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hden_pos : 0 < (d : ℝ) - 1 := by linarith
    have hconjR : Real.HolderConjugate (TauCeti.bhExponent d) ((2 * (d : ℝ)) / ((d : ℝ) - 1)) :=
      { inv_add_inv_eq_inv := by
          rw [TauCeti.bhExponent_def, inv_div, inv_div, inv_one]; field_simp; ring
        left_pos := TauCeti.bhExponent_pos hd
        right_pos := div_pos (by positivity) hden_pos }
    rw [bhConjExponent_of_two_le hd2, ENNReal.holderConjugate_iff]
    exact hconjR.inv_add_inv_ennreal

/-- Combined Figiel–Bohnenblust–Hille factor
$\sigma(k, d) := B_d \sum_{\ell = 0}^d |\tilde{c}(k, \ell)|$. -/
def sigmaFigielBH (k d : ℕ) : ℝ :=
  discreteBohnenblustHilleConst d *
    ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|

/-- Definitional unfolding of `sigmaFigielBH`. -/
lemma sigmaFigielBH_def (k d : ℕ) :
    sigmaFigielBH k d =
      discreteBohnenblustHilleConst d *
        ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l| := rfl

private lemma one_le_sum_abs_chebyshevTildeCoeff (k d : ℕ) :
    1 ≤ ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l| := by
  have hsingle := Finset.single_le_sum
    (f := fun l ↦ |Polynomial.Chebyshev.chebyshevTildeCoeff k l|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ d))
  rwa [Polynomial.Chebyshev.abs_chebyshevTildeCoeff_zero_right] at hsingle

/-- Lower bound $1 \le \sigma(k, d)$ for every $k \in \mathbb{N}$ and $d \ge 1$. -/
theorem one_le_sigmaFigielBH (k : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1 ≤ sigmaFigielBH k d := by
  rw [sigmaFigielBH_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_discreteBohnenblustHilleConst hd)
    (one_le_sum_abs_chebyshevTildeCoeff k d)

/-- Strict positivity $0 < \sigma(k, d)$ for every $k \in \mathbb{N}$ and $d \ge 1$. -/
theorem sigmaFigielBH_pos (k : ℕ) {d : ℕ} (hd : 1 ≤ d) : 0 < sigmaFigielBH k d :=
  zero_lt_one.trans_le (one_le_sigmaFigielBH k hd)

private lemma discreteBohnenblustHilleConst_nonneg (d : ℕ) :
    0 ≤ discreteBohnenblustHilleConst d := by
  rw [discreteBohnenblustHilleConst_def]; exact Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Exponential–polynomial upper bound $\sigma(k, d) \le e\,B_d\,k^d$ whenever $d \le k$. -/
theorem sigmaFigielBH_le_exp {k d : ℕ} (hdk : d ≤ k) :
    sigmaFigielBH k d ≤ Real.exp 1 * discreteBohnenblustHilleConst d * (k : ℝ) ^ d := by
  rw [sigmaFigielBH_def]
  calc discreteBohnenblustHilleConst d *
        ∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|
      ≤ discreteBohnenblustHilleConst d * (Real.exp 1 * (k : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left (sum_abs_chebyshevTildeCoeff_le_exp_mul hdk)
          (discreteBohnenblustHilleConst_nonneg d)
    _ = Real.exp 1 * discreteBohnenblustHilleConst d * (k : ℝ) ^ d := by ring

end DualExponentAndSigma

/-! ### 4. Dual Intersection Estimate and Main Tail-Approximation Theorem -/

section MainTheorem

private lemma fourierVec_eq_zero_of_mem_walshTailSubspace {n d : ℕ} {g : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n d) : fourierVec n d g = 0 := by
  ext i; rw [fourierVec_apply, Pi.zero_apply]
  exact mem_walshTailSubspace_iff.mp hg ((degLEEquivFin n d).symm i).1
    ((degLEEquivFin n d).symm i).2

private lemma norm_toLp_two_fourierVec_le_norm (n d : ℕ) (u : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp 2 (fourierVec n d u)‖ ≤ ‖u‖ := by
  have h2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hcube : ‖WithLp.toLp 2 (fourierVec n d u)‖ ≤ cubeELpNorm 2 u := by
    rw [norm_toLp_fourierVec_eq h2_pos n d u, ENNReal.toReal_ofNat]
    have hsum_le :
        ∑ S ∈ degLESubsets n d, |fourierCoeff u S| ^ (2 : ℝ) ≤ cubeELpNorm 2 u ^ 2 := by
      rw [cubeELpNorm_two_sq, parseval]
      simp_rw [show ∀ S : Finset (Fin n), |fourierCoeff u S| ^ (2 : ℝ) = fourierCoeff u S ^ 2
        from fun S ↦ by rw [Real.rpow_two, sq_abs]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hpow.trans_eq ?_
    rw [← Real.rpow_natCast (cubeELpNorm 2 u) 2, ← Real.rpow_mul (cubeELpNorm_nonneg 2 u)]
    norm_num
  exact hcube.trans
    ((cubeELpNorm_mono (by norm_num : (2 : ℝ≥0∞) ≤ ⊤) u).trans_eq (cubeELpNorm_top_eq_norm u))

/-- **Dual intersection inequality**: for $1 \le d \le k \le n$ and every
$f \in \mathscr{P}_{\le k}^n$,
$\max\bigl(\|\widehat{\mathrm{Rad}_{\le d} f}\|_{\ell_2^m}, \sigma(k, d)^{-1}
\|\widehat{\mathrm{Rad}_{\le d} f}\|_{\ell_{2d/(d+1)}^m}\bigr) \le
\inf_{g \in \mathscr{P}_{> d}^n \cap \mathscr{P}_{\le k}^n} \|f - g\|_\infty$. -/
theorem lem_dual_main {n k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hkn : k ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n k) :
    max ‖WithLp.toLp 2 (fourierVec n d f)‖
        (‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d)) (fourierVec n d f)‖ /
          sigmaFigielBH k d) ≤
      sInf {r : ℝ | ∃ g ∈ walshMidSubspace n d k, r = ‖f - g‖} := by
  refine le_csInf ⟨‖f‖, 0, (walshMidSubspace n d k).zero_mem, by simp⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  have hg_tail : g ∈ walshTailSubspace n d := (mem_walshMidSubspace_iff.mp hg).1
  have hg_low : g ∈ walshLowSubspace n k := (mem_walshMidSubspace_iff.mp hg).2
  have hvec_eq : fourierVec n d f = fourierVec n d (f - g) := by
    rw [fourierVec_sub, fourierVec_eq_zero_of_mem_walshTailSubspace hg_tail, sub_zero]
  refine max_le (hvec_eq ▸ norm_toLp_two_fourierVec_le_norm n d (f - g)) ?_
  rw [div_le_iff₀ (sigmaFigielBH_pos k hd), hvec_eq, ← fourierVec_fourierTruncProj n d (f - g)]
  have hbh := bohnenblustHille_polynomial_ineq hd (hdk.trans hkn)
    (fourierTruncProj_mem_walshLowSubspace n d (f - g))
  have hfigiel := (figiel_fourierTruncProj_norm_le d ((walshLowSubspace n k).sub_mem hf hg_low)).2
  have hBd_nn : 0 ≤ discreteBohnenblustHilleConst d := (discreteBohnenblustHilleConst_pos hd).le
  calc ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d))
          (fourierVec n d (fourierTruncProj d (f - g)))‖
      ≤ discreteBohnenblustHilleConst d * ‖fourierTruncProj d (f - g)‖ := hbh
    _ ≤ discreteBohnenblustHilleConst d *
          ((∑ l ∈ Finset.range (d + 1), |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) *
            ‖f - g‖) := mul_le_mul_of_nonneg_left hfigiel hBd_nn
    _ = ‖f - g‖ * sigmaFigielBH k d := by rw [sigmaFigielBH_def]; ring

/-- **Sharp $\sigma(k, d)$ K-functional tail bound**: for $1 \le d \le k \le n$ and every
$f \in \mathscr{P}_{\le d}^n$,
$\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_1 \le
\mathsf{K}(\widehat{f}, \sigma(k, d); \ell_2^m, \ell_{2d/(d-1)}^m)$. -/
theorem tailInfDist_le_seqKFunctional_sigma {n k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkn : k ≤ n) {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n d) :
    tailInfDist n k 1 f ≤
      TauCeti.seqKFunctional 2 (bhConjExponent d) (sigmaFigielBH k d) (fourierVec n d f) := by
  rw [tailInfDist_eq_sSup_cubeInner n k (r := ⊤) (s := 1) f]
  have hσ_pos : 0 < sigmaFigielBH k d := sigmaFigielBH_pos k hd
  have hK_nn : 0 ≤ TauCeti.seqKFunctional 2 (bhConjExponent d) (sigmaFigielBH k d)
      (fourierVec n d f) :=
    TauCeti.seqKFunctional_nonneg hσ_pos.le
  refine csSup_le ⟨0, 0, (walshLowSubspace n k).zero_mem, by simp, by simp⟩ ?_
  rintro v ⟨h, hh, hh_norm, rfl⟩
  have hfact_bh : Fact (1 ≤ ENNReal.ofReal (TauCeti.bhExponent d)) :=
    ⟨one_le_ofReal_bhExponent hd⟩
  have hconj_bh :
      (ENNReal.ofReal (TauCeti.bhExponent d)).HolderConjugate (bhConjExponent d) :=
    holderConjugate_bhExponent_bhConjExponent hd
  have hdot_eq : cubeInner f h = dotProduct (fourierVec n d f) (fourierVec n d h) :=
    (dotProduct_fourierVec_eq_cubeInner (mem_walshLowSubspace_iff.mp hf)).symm
  have hpair := TauCeti.abs_dotProduct_le_seqKFunctional_mul_max
    (p₀ := 2) (p₁ := ENNReal.ofReal (TauCeti.bhExponent d))
    (q₀ := 2) (q₁ := bhConjExponent d) hσ_pos (fourierVec n d f) (fourierVec n d h)
  have hdual := lem_dual_main hd hdk hkn hh
  have hsInf_le : sInf {r : ℝ | ∃ g ∈ walshMidSubspace n d k, r = ‖h - g‖} ≤ ‖h‖ :=
    csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _⟩
      ⟨0, (walshMidSubspace n d k).zero_mem, by simp⟩
  have hnorm_h : ‖h‖ ≤ 1 := by rwa [← cubeELpNorm_top_eq_norm]
  rw [hdot_eq]
  exact hpair.trans (mul_le_of_le_one_right hK_nn (hdual.trans (hsInf_le.trans hnorm_h)))

/-- **Explicit-constant general polynomial tail approximation bound**: for $1 \le d \le k \le n$
and every $f \in \mathscr{P}_{\le d}^n$,
$\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_1 \le
\mathsf{K}(\widehat{f}, e\,B_d\,k^d; \ell_2^m, \ell_{2d/(d-1)}^m)$. -/
theorem tailInfDist_le_seqKFunctional_explicit {n k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkn : k ≤ n) {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n d) :
    tailInfDist n k 1 f ≤
      TauCeti.seqKFunctional 2 (bhConjExponent d)
        (Real.exp 1 * discreteBohnenblustHilleConst d * (k : ℝ) ^ d) (fourierVec n d f) :=
  (tailInfDist_le_seqKFunctional_sigma hd hdk hkn hf).trans
    (TauCeti.seqKFunctional_mono (sigmaFigielBH_pos k hd).le (sigmaFigielBH_le_exp hdk)
      (fourierVec n d f))

/-- **Main theorem (`thm:main` / `eq:main`)**: for every degree $d \ge 1$, there exists a
dimension-free constant $C_d > 0$ (explicitly $C_d = e\,B_d$) such that for all $n \ge k \ge d$
and every Walsh polynomial $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of degree at
most $d$,
$\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_1 \le
\mathsf{K}(\widehat{f}, C_d\,k^d; \ell_2^m, \ell_{2d/(d-1)}^m)$,
where $m = \mathrm{degLECard}(n, d) = \sum_{j = 0}^d \binom{n}{j}$. -/
theorem tailInfDist_le_seqKFunctional_main :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {n k : ℕ}, d ≤ k → k ≤ n → ∀ f : Ω[Fin n] → ℝ, f ∈ walshLowSubspace n d →
        tailInfDist n k 1 f ≤
          TauCeti.seqKFunctional 2 (bhConjExponent d) (C_d * (k : ℝ) ^ d) (fourierVec n d f) := by
  intro d hd
  refine ⟨Real.exp 1 * discreteBohnenblustHilleConst d,
    mul_pos (Real.exp_pos 1) (discreteBohnenblustHilleConst_pos hd), fun hdk hkn f hf ↦
      tailInfDist_le_seqKFunctional_explicit hd hdk hkn hf⟩

/-- Degree-$1$ specialization of the general polynomial tail bound, recovering the
$(\ell_2^m, \ell_\infty^m)$ K-functional upper bound at scale $e\,k$. -/
theorem tailInfDist_le_seqKFunctional_degree_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : f ∈ walshLowSubspace n 1) :
    tailInfDist n k 1 f ≤
      TauCeti.seqKFunctional 2 ⊤ (Real.exp 1 * (k : ℝ)) (fourierVec n 1 f) := by
  have h := tailInfDist_le_seqKFunctional_explicit le_rfl hk hkn hf
  simpa only [bhConjExponent_one, discreteBohnenblustHilleConst_one, mul_one, pow_one] using h

end MainTheorem

/-! ### 5. Dual Bohnenblust–Hille Inequality and Least-Constant Optimality -/

section DualBohnenblustHille

/-- Explicit $\ell_{2d/(d-1)}$ norm formula on `fourierVec n d f` for $d \ge 2$. -/
theorem norm_toLp_bhConjExponent_fourierVec_eq_of_two_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp (bhConjExponent d) (fourierVec n d f)‖ =
      (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ (2 * (d : ℝ) / ((d : ℝ) - 1))) ^
        (((d : ℝ) - 1) / (2 * (d : ℝ))) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < (d : ℝ) - 1 := by linarith
  have htoReal : (bhConjExponent d).toReal = 2 * (d : ℝ) / ((d : ℝ) - 1) :=
    bhConjExponent_toReal_of_two_le hd
  have hpos : 0 < (bhConjExponent d).toReal := by
    rw [htoReal]; exact div_pos (by positivity) hden_pos
  rw [norm_toLp_fourierVec_eq hpos n d f, htoReal, one_div_div]

/-- At $d = 1$, `WithLp.toLp (bhConjExponent 1) (fourierVec n 1 f)` is the $\ell_\infty$ norm
`sup'_{|S| \le 1} |\widehat{f}(S)|`. -/
theorem norm_toLp_bhConjExponent_fourierVec_one (n : ℕ) (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp (bhConjExponent 1) (fourierVec n 1 f)‖ =
      (degLESubsets n 1).sup' (degLESubsets_nonempty n 1) (fun S ↦ |fourierCoeff f S|) := by
  rw [bhConjExponent_one, norm_toLp_top_fourierVec_eq]

/-- **Dual Bohnenblust–Hille inequality (`eq:dual-bh`)**: for $1 \le d \le n$ and every
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$\inf_{g \in \mathscr{P}_{> d}^n} \|f - g\|_1 \le B_d\,\|\widehat{f}^{\le d}\|_{\ell_{p_d^*}^m}$. -/
theorem tailInfDist_le_discreteBohnenblustHille_mul {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n d 1 f ≤
      discreteBohnenblustHilleConst d *
        ‖WithLp.toLp (bhConjExponent d) (fourierVec n d f)‖ := by
  rw [tailInfDist_eq_sSup_cubeInner n d (r := ⊤) (s := 1) f]
  refine csSup_le ⟨0, 0, (walshLowSubspace n d).zero_mem, by simp, by simp⟩ ?_
  rintro v ⟨h, hh, hh_norm, rfl⟩
  have hfact_bh : Fact (1 ≤ ENNReal.ofReal (TauCeti.bhExponent d)) :=
    ⟨one_le_ofReal_bhExponent hd⟩
  have hconj_bh :
      (ENNReal.ofReal (TauCeti.bhExponent d)).HolderConjugate (bhConjExponent d) :=
    holderConjugate_bhExponent_bhConjExponent hd
  have hdot_eq : cubeInner f h = dotProduct (fourierVec n d f) (fourierVec n d h) := by
    rw [cubeInner_comm, ← dotProduct_fourierVec_eq_cubeInner (mem_walshLowSubspace_iff.mp hh),
      dotProduct_comm]
  have hpair := TauCeti.abs_dotProduct_le_max_mul_seqKFunctional
    (p₀ := ENNReal.ofReal (TauCeti.bhExponent d))
    (p₁ := ENNReal.ofReal (TauCeti.bhExponent d))
    (q₀ := bhConjExponent d) (q₁ := bhConjExponent d)
    one_pos (fourierVec n d f) (fourierVec n d h)
  rw [div_one, max_self,
    TauCeti.seqKFunctional_diag (ENNReal.ofReal (TauCeti.bhExponent d)) zero_le_one,
    min_self, one_mul] at hpair
  have hnorm_h : ‖h‖ ≤ 1 := by rwa [← cubeELpNorm_top_eq_norm]
  have hbh : ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent d)) (fourierVec n d h)‖ ≤
      discreteBohnenblustHilleConst d :=
    (bohnenblustHille_polynomial_ineq hd hdn hh).trans
      (mul_le_of_le_one_right (discreteBohnenblustHilleConst_pos hd).le hnorm_h)
  rw [hdot_eq, mul_comm (discreteBohnenblustHilleConst d)]
  exact hpair.trans (mul_le_mul_of_nonneg_left hbh (norm_nonneg _))

/-- Explicit sum form of `eq:dual-bh` for $2 \le d \le n$:
$\inf_{g \in \mathscr{P}_{> d}^n} \|f - g\|_1 \le
B_d \bigl(\sum_{|S| \le d} |\widehat{f}(S)|^{2d/(d-1)}\bigr)^{(d-1)/(2d)}$. -/
theorem tailInfDist_le_discreteBohnenblustHille_sum_of_two_le {d n : ℕ} (hd : 2 ≤ d)
    (hdn : d ≤ n) (f : Ω[Fin n] → ℝ) :
    tailInfDist n d 1 f ≤
      discreteBohnenblustHilleConst d *
        (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ (2 * (d : ℝ) / ((d : ℝ) - 1))) ^
          (((d : ℝ) - 1) / (2 * (d : ℝ))) := by
  rw [← norm_toLp_bhConjExponent_fourierVec_eq_of_two_le hd n f]
  exact tailInfDist_le_discreteBohnenblustHille_mul (by omega) hdn f

/-- Explicit $d = 1$ endpoint form of `eq:dual-bh`: for $n \ge 1$ and every
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$\inf_{g \in \mathscr{P}_{> 1}^n} \|f - g\|_1 \le
\max_{|S| \le 1} |\widehat{f}(S)|$. -/
theorem tailInfDist_le_discreteBohnenblustHille_top_one {n : ℕ} (hn : 1 ≤ n)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n 1 1 f ≤
      (degLESubsets n 1).sup' (degLESubsets_nonempty n 1) (fun S ↦ |fourierCoeff f S|) := by
  have h := tailInfDist_le_discreteBohnenblustHille_mul le_rfl hn f
  rwa [discreteBohnenblustHilleConst_one, one_mul,
    norm_toLp_bhConjExponent_fourierVec_one] at h

/-- **Least-constant optimality of $B_d$ in `eq:dual-bh`**: for every $d \ge 1$,
`discreteBohnenblustHilleConst d` is the smallest constant $C \ge 0$ such that
$\inf_{g \in \mathscr{P}_{> d}^n} \|f - g\|_1 \le C\,\|\widehat{f}^{\le d}\|_{\ell_{p_d^*}^m}$
for all $n \ge d$ and all $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$. -/
theorem discreteBohnenblustHilleConst_le_of_forall_tailInfDist {d : ℕ} (hd : 1 ≤ d)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ,
      tailInfDist n d 1 f ≤
        C * ‖WithLp.toLp (bhConjExponent d) (fourierVec n d f)‖) :
    discreteBohnenblustHilleConst d ≤ C := by
  refine discreteBohnenblustHilleConst_le_of_forall hC fun {n} hdn g hg ↦ ?_
  have hg_mem : g ∈ walshLowSubspace n d := mem_walshLowSubspace_iff.mpr hg
  have hfact_bh : Fact (1 ≤ ENNReal.ofReal (TauCeti.bhExponent d)) :=
    ⟨one_le_ofReal_bhExponent hd⟩
  rw [← norm_toLp_bhExponent_fourierVec_eq_sum_univ hd hg_mem]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · have hconj_bh :
        (ENNReal.ofReal (TauCeti.bhExponent d)).HolderConjugate (bhConjExponent d) :=
      holderConjugate_bhExponent_bhConjExponent hd
    have hdual_sup := TauCeti.sSup_abs_dotProduct_seqKFunctional_eq_max
      (p₀ := bhConjExponent d) (p₁ := bhConjExponent d)
      (q₀ := ENNReal.ofReal (TauCeti.bhExponent d))
      (q₁ := ENNReal.ofReal (TauCeti.bhExponent d))
      one_pos (fourierVec n d g)
    rw [div_one, max_self] at hdual_sup
    have hset_eq :
        {r : ℝ | ∃ y : Fin (degLECard n d) → ℝ,
          TauCeti.seqKFunctional (bhConjExponent d) (bhConjExponent d) 1 y ≤ 1 ∧
            r = |dotProduct (fourierVec n d g) y|} =
          {r : ℝ | ∃ y : Fin (degLECard n d) → ℝ,
            ‖WithLp.toLp (bhConjExponent d) y‖ ≤ 1 ∧
              r = |dotProduct (fourierVec n d g) y|} := by
      ext r; simp only [Set.mem_ofPred_eq, TauCeti.seqKFunctional_diag (bhConjExponent d)
        zero_le_one, min_self, one_mul]
    rw [hset_eq] at hdual_sup; rw [← hdual_sup]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro r ⟨y, hy_norm, rfl⟩
    let f : Ω[Fin n] → ℝ := fun x ↦
      ∑ i : Fin (degLECard n d), y i * walshChar ((degLEEquivFin n d).symm i).1 x
    have hf_coeff : ∀ S : Finset (Fin n),
        fourierCoeff f S = if hS : S.card ≤ d then y (degLEEquivFin n d ⟨S, hS⟩) else 0 := by
      intro S
      classical
      change fourierCoeff (fun x ↦ ∑ i : Fin (degLECard n d),
        y i * walshChar ((degLEEquivFin n d).symm i).1 x) S = _
      rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
      split_ifs with hS
      · let i₀ : Fin (degLECard n d) := degLEEquivFin n d ⟨S, hS⟩
        have hi₀_val : ((degLEEquivFin n d).symm i₀).1 = S := by simp [i₀]
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro j _ hji
          have hne : ((degLEEquivFin n d).symm j).1 ≠ S := fun heq ↦ hji
            ((degLEEquivFin n d).symm.injective (Subtype.ext (heq.trans hi₀_val.symm)))
          simp [hne]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [show ((degLEEquivFin n d).symm i).1 ≠ S from
          fun heq ↦ hS (heq ▸ ((degLEEquivFin n d).symm i).2)]
    have hf_vec : fourierVec n d f = y := by
      ext i; rw [fourierVec_apply, hf_coeff]; simp [((degLEEquivFin n d).symm i).2]
    have hdot_eq : dotProduct (fourierVec n d g) y = cubeInner f g := by
      rw [← hf_vec, dotProduct_fourierVec_eq_cubeInner hg, cubeInner_comm]
    have htail_le : |cubeInner f g| ≤ tailInfDist n d 1 f * ‖g‖ :=
      (div_le_iff₀ (norm_pos_iff.mpr hg0)).mp
        (abs_cubeInner_div_norm_le_tailInfDist (f := f) hg_mem hg0)
    have hC_le : tailInfDist n d 1 f ≤ C :=
      (h hdn f).trans (by rw [hf_vec]; exact mul_le_of_le_one_right hC hy_norm)
    rw [hdot_eq]
    exact htail_le.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg g))

/-- Sum-form least-constant characterization of $B_d$ in `eq:dual-bh` for $d \ge 2$. -/
theorem discreteBohnenblustHilleConst_le_of_forall_tailInfDist_sum {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ,
      tailInfDist n d 1 f ≤
        C * (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ (2 * (d : ℝ) / ((d : ℝ) - 1))) ^
          (((d : ℝ) - 1) / (2 * (d : ℝ)))) :
    discreteBohnenblustHilleConst d ≤ C := by
  refine discreteBohnenblustHilleConst_le_of_forall_tailInfDist (by omega) hC fun hdn f ↦ ?_
  rw [norm_toLp_bhConjExponent_fourierVec_eq_of_two_le hd _ f]
  exact h hdn f

end DualBohnenblustHille

/-! ### 6. Active Joint Non-Vacuity Witnesses -/

section Witnesses

private def fin3BoolEquiv : Ω[Fin 3] ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

private lemma sum_fin3Bool (φ : Ω[Fin 3] → ℝ) :
    (@Finset.sum Ω[Fin 3] ℝ _ (@Finset.univ Ω[Fin 3] instFintypeBoolCube) φ) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, φ ![a, b, c] := by
  have hu :
      (@Finset.univ Ω[Fin 3] instFintypeBoolCube) = (@Finset.univ Ω[Fin 3] Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hu, Fintype.sum_equiv fin3BoolEquiv φ (fun p ↦ φ ![p.1, p.2.1, p.2.2]) (fun x ↦ by
    dsimp [fin3BoolEquiv]; congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma cubeELpNorm_one_eq_sum_fin3 (φ : Ω[Fin 3] → ℝ) :
    cubeELpNorm 1 φ = (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, |φ ![a, b, c]|) / 8 := by
  rw [cubeELpNorm_one_eq, cubeExpect_def, Fintype.card_fin, sum_fin3Bool]; norm_num

private lemma fourierCoeff_rademacherSum (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (rademacherSum n) S = if S.card = 1 then 1 else 0 := by
  rw [show rademacherSum n = elemSymmPolyCube n 1 from
    funext fun x ↦ (elemSymmPolyCube_one n x).symm, fourierCoeff_elemSymmPolyCube]

private def quadWitnessFin4 (x : Ω[Fin 4]) : ℝ :=
  1 + σ (x 0) + σ (x 1) - σ (x 0) * σ (x 1)

private lemma fourierCoeff_quadWitnessFin4 (S : Finset (Fin 4)) :
    fourierCoeff quadWitnessFin4 S =
      (if S = ∅ then 1 else 0) + (if S = {0} then 1 else 0) +
        (if S = {1} then 1 else 0) - (if S = {0, 1} then 1 else 0) := by
  have hfun : quadWitnessFin4 = fun x ↦
      walshChar (∅ : Finset (Fin 4)) x + walshChar ({0} : Finset (Fin 4)) x +
        walshChar ({1} : Finset (Fin 4)) x - walshChar ({0, 1} : Finset (Fin 4)) x :=
    funext fun x ↦ by
      rw [quadWitnessFin4, walshChar_empty, walshChar_singleton, walshChar_singleton,
        walshChar_def, Finset.prod_pair (by decide)]
  rw [hfun, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add, fourierCoeff_walshChar,
    fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]
  simp [eq_comm]

private lemma abs_quadWitnessFin4 (x : Ω[Fin 4]) : |quadWitnessFin4 x| = 2 := by
  rw [quadWitnessFin4]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

private lemma sum_degLESubsets_quadWitnessFin4 (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) :
    ∑ S ∈ degLESubsets 4 2, φ (fourierCoeff quadWitnessFin4 S) =
      φ 1 + φ 1 + φ 1 + φ (-1) := by
  let T : Finset (Finset (Fin 4)) := {∅, {0}, {1}, {0, 1}}
  have hT_sub : T ⊆ degLESubsets 4 2 := fun S hS ↦ by
    rw [mem_degLESubsets_iff]; fin_cases hS <;> decide
  have hsum_eq : ∑ S ∈ degLESubsets 4 2, φ (fourierCoeff quadWitnessFin4 S) =
      ∑ S ∈ T, φ (fourierCoeff quadWitnessFin4 S) := by
    symm; refine Finset.sum_subset hT_sub fun S _ hnot ↦ ?_
    rw [fourierCoeff_quadWitnessFin4]
    simp [show S ≠ ∅ from fun h ↦ hnot (by simp [T, h]),
      show S ≠ {0} from fun h ↦ hnot (by simp [T, h]),
      show S ≠ {1} from fun h ↦ hnot (by simp [T, h]),
      show S ≠ {0, 1} from fun h ↦ hnot (by simp [T, h]), hφ0]
  rw [hsum_eq, show T = insert (∅ : Finset (Fin 4)) (insert ({0} : Finset (Fin 4))
    (insert ({1} : Finset (Fin 4)) {{0, 1}})) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [fourierCoeff_quadWitnessFin4, show (∅ : Finset (Fin 4)) ≠ {0} by decide,
    show (∅ : Finset (Fin 4)) ≠ {1} by decide, show (∅ : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({0} : Finset (Fin 4)) ≠ ∅ by decide, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
    show ({0} : Finset (Fin 4)) ≠ {0, 1} by decide, show ({1} : Finset (Fin 4)) ≠ ∅ by decide,
    show ({1} : Finset (Fin 4)) ≠ {0} by decide, show ({1} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ ∅ by decide, show ({0, 1} : Finset (Fin 4)) ≠ {0} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {1} by decide, ↓reduceIte]
  norm_num; ring

/-- **Active joint non-vacuity witness at `(d, k, n) = (1, 2, 3)`**: the Rademacher sum
$f(x) = \sigma(x_0) + \sigma(x_1) + \sigma(x_2)$ on `Fin 3 → Bool` satisfies all hypotheses of
`lem_dual_main`, `tailInfDist_le_seqKFunctional_main`, and
`tailInfDist_le_discreteBohnenblustHille_mul` simultaneously with strictly positive LHS and RHS:
`tailInfDist 3 2 1 f = 1`, `tailInfDist 3 1 1 f = 1`, `‖toLp 2 (fourierVec 3 1 f)‖ = √3`,
`sigmaFigielBH 2 1 = 2`, and `discreteBohnenblustHilleConst 1 * ‖toLp (bhConjExponent 1) ...‖ = 1`.
-/
theorem generalPolynomials_fin_three_witness :
    let f : Ω[Fin 3] → ℝ := rademacherSum 3
    f ∈ walshLowSubspace 3 1 ∧ f ∈ walshLowSubspace 3 2 ∧
      0 < tailInfDist 3 2 1 f ∧ tailInfDist 3 2 1 f = 1 ∧
      0 < tailInfDist 3 1 1 f ∧ tailInfDist 3 1 1 f = 1 ∧
      sigmaFigielBH 2 1 = 2 ∧
      max ‖WithLp.toLp 2 (fourierVec 3 1 f)‖
          (‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 1)) (fourierVec 3 1 f)‖ /
            sigmaFigielBH 2 1) = Real.sqrt 3 ∧
      0 < sInf {r : ℝ | ∃ g ∈ walshMidSubspace 3 1 2, r = ‖f - g‖} ∧
      0 < TauCeti.seqKFunctional 2 (bhConjExponent 1)
          (Real.exp 1 * discreteBohnenblustHilleConst 1 * (2 : ℝ) ^ 1) (fourierVec 3 1 f) ∧
      discreteBohnenblustHilleConst 1 * ‖WithLp.toLp (bhConjExponent 1) (fourierVec 3 1 f)‖ =
        1 := by
  intro f
  have hf1 : f ∈ walshLowSubspace 3 1 :=
    mem_walshLowSubspace_iff.mpr (hasFourierDegreeLE_rademacherSum 3)
  have hf2 : f ∈ walshLowSubspace 3 2 := walshLowSubspace_mono (by decide) hf1
  have hf_ne : f ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz (fun _ ↦ false)
    simp [f, rademacherSum_def, CommunicationComplexity.boolSign_false] at h0
  have hnorm_f : ‖f‖ = 3 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ by
      rw [Real.norm_eq_abs, show f x = rademacherSum 3 x from rfl, rademacherSum_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp))
    (by simpa [f, Real.norm_eq_abs, rademacherSum_def, CommunicationComplexity.boolSign_false] using
      norm_le_pi_norm f (fun _ ↦ false))
  have hinner_f : cubeInner f f = 3 := by
    rw [cubeInner_def, show (fun x ↦ f x * f x) = fun x ↦ f x ^ 2 by funext x; ring,
      ← cubeLpNorm_two_sq, cubeLpNorm_two_rademacherSum]; norm_num
  have hdist31 : tailInfDist 3 1 1 f = 1 := tailInfDist_fin_three_witness.1
  have hdist32 : tailInfDist 3 2 1 f = 1 := by
    refine le_antisymm ?_ ?_
    · refine (tailInfDist_le ((walshTailSubspace 3 2).neg_mem
        (walshChar_mem_walshTailSubspace (S := (Finset.univ : Finset (Fin 3)))
          (by decide)))).trans_eq ?_
      rw [cubeELpNorm_one_eq_sum_fin3]
      simp only [f, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, Fintype.sum_bool, rademacherSum_def,
        Fin.sum_univ_three, walshChar_def, Fin.prod_univ_three,
        CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := f) hf2 hf_ne
      rwa [hinner_f, hnorm_f, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        div_self (by norm_num)] at hdiv
  have hT21 : Polynomial.Chebyshev.chebyshevTildeCoeff 2 1 = 1 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd (by decide)]; simp
  have hσ21 : sigmaFigielBH 2 1 = 2 := by
    rw [sigmaFigielBH_def, discreteBohnenblustHilleConst_one, one_mul, Finset.sum_range_succ,
      Finset.sum_range_one, Polynomial.Chebyshev.abs_chebyshevTildeCoeff_zero_right, hT21]; norm_num
  have hsum_deg1 : ∑ S ∈ degLESubsets 3 1, |fourierCoeff f S| = 3 := by
    have hset : degLESubsets 3 1 = {∅, {0}, {1}, {2}} := by
      ext S; rw [mem_degLESubsets_iff]; fin_cases S <;> decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [f, fourierCoeff_rademacherSum]; norm_num
  have hnorm_l2 : ‖WithLp.toLp 2 (fourierVec 3 1 f)‖ = Real.sqrt 3 := by
    rw [norm_toLp_fourierVec_eq (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) 3 1 f,
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    have hsum_sq : ∑ S ∈ degLESubsets 3 1, |fourierCoeff f S| ^ (2 : ℝ) = 3 := by
      rw [← hsum_deg1]
      exact Finset.sum_congr rfl fun S _ ↦ by
        simp only [f, fourierCoeff_rademacherSum]; split_ifs <;> norm_num
    rw [hsum_sq]
  have hnorm_bh :
      ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 1)) (fourierVec 3 1 f)‖ = 3 := by
    rw [norm_toLp_bhExponent_fourierVec_eq le_rfl 3 f, TauCeti.bhExponent_one]
    simp only [Real.rpow_one, div_one]; exact hsum_deg1
  have hmax :
      max ‖WithLp.toLp 2 (fourierVec 3 1 f)‖
          (‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 1)) (fourierVec 3 1 f)‖ /
            sigmaFigielBH 2 1) = Real.sqrt 3 := by
    rw [hnorm_l2, hnorm_bh, hσ21, max_eq_left]
    rw [div_le_iff₀ zero_lt_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hlem := lem_dual_main le_rfl (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hf2
  have hthm := tailInfDist_le_seqKFunctional_explicit le_rfl (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 3) hf1
  have htop_norm : ‖WithLp.toLp (bhConjExponent 1) (fourierVec 3 1 f)‖ = 1 := by
    rw [norm_toLp_bhConjExponent_fourierVec_one]
    refine le_antisymm (Finset.sup'_le _ _ fun S _ ↦ by
      rw [fourierCoeff_rademacherSum]; split_ifs <;> norm_num) ?_
    have hmem : ({0} : Finset (Fin 3)) ∈ degLESubsets 3 1 := mem_degLESubsets_iff.mpr (by decide)
    have hle := Finset.le_sup' (fun S ↦ |fourierCoeff f S|) hmem
    rw [show f = rademacherSum 3 from rfl, fourierCoeff_rademacherSum] at hle
    simp only [show ({0} : Finset (Fin 3)).card = 1 by decide, ↓reduceIte, abs_one] at hle
    exact hle
  refine ⟨hf1, hf2, by linarith, hdist32, by linarith, hdist31, hσ21, hmax,
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (hmax ▸ hlem),
    lt_of_lt_of_le (by linarith : 0 < tailInfDist 3 2 1 f) hthm,
    by rw [discreteBohnenblustHilleConst_one, one_mul, htop_norm]⟩

/-- **Active joint non-vacuity witness at `(d, k, n) = (2, 3, 4)`**: the quadratic Hadamard
polynomial $f_2(x) = 1 + \sigma(x_0) + \sigma(x_1) - \sigma(x_0)\sigma(x_1)$ on `Fin 4 → Bool`
satisfies all hypotheses of `lem_dual_main`, `tailInfDist_le_seqKFunctional_main`, and
`tailInfDist_le_discreteBohnenblustHille_mul` simultaneously with strictly positive LHS and RHS.
-/
theorem generalPolynomials_fin_four_witness :
    let f : Ω[Fin 4] → ℝ := fun x ↦ 1 + σ (x 0) + σ (x 1) - σ (x 0) * σ (x 1)
    f ∈ walshLowSubspace 4 2 ∧ f ∈ walshLowSubspace 4 3 ∧
      0 < tailInfDist 4 3 1 f ∧ tailInfDist 4 3 1 f = 2 ∧
      0 < tailInfDist 4 2 1 f ∧ tailInfDist 4 2 1 f = 2 ∧
      max ‖WithLp.toLp 2 (fourierVec 4 2 f)‖
          (‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 2)) (fourierVec 4 2 f)‖ /
            sigmaFigielBH 3 2) = 2 ∧
      sInf {r : ℝ | ∃ g ∈ walshMidSubspace 4 2 3, r = ‖f - g‖} = 2 ∧
      0 < TauCeti.seqKFunctional 2 (bhConjExponent 2)
          (Real.exp 1 * discreteBohnenblustHilleConst 2 * (3 : ℝ) ^ 2) (fourierVec 4 2 f) ∧
      ‖WithLp.toLp (bhConjExponent 2) (fourierVec 4 2 f)‖ = Real.sqrt 2 ∧
      2 ≤ discreteBohnenblustHilleConst 2 *
          ‖WithLp.toLp (bhConjExponent 2) (fourierVec 4 2 f)‖ := by
  intro f
  have hf_eq : f = quadWitnessFin4 := rfl
  have hf2_deg : HasFourierDegreeLE 2 f := fun S hS ↦ by
    have hne0 : S ≠ ∅ := fun h ↦ by simp [h] at hS
    have hne1 : S ≠ {0} := fun h ↦ by simp [h] at hS
    have hne2 : S ≠ {1} := fun h ↦ by simp [h] at hS
    have hne3 : S ≠ {0, 1} := fun h ↦ by
      have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      rw [h, hc] at hS; omega
    rw [hf_eq, fourierCoeff_quadWitnessFin4]; simp [hne0, hne1, hne2, hne3]
  have hf2 : f ∈ walshLowSubspace 4 2 := mem_walshLowSubspace_iff.mpr hf2_deg
  have hf3 : f ∈ walshLowSubspace 4 3 := walshLowSubspace_mono (by decide) hf2
  have hf_ne : f ≠ 0 := fun hz ↦ by
    have h0 := abs_quadWitnessFin4 (fun _ ↦ false); rw [← hf_eq, hz] at h0; norm_num at h0
  have hnorm_f : ‖f‖ = 2 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, hf_eq, abs_quadWitnessFin4] using le_rfl)
    (by simpa only [Real.norm_eq_abs, hf_eq, abs_quadWitnessFin4] using
      norm_le_pi_norm f (fun _ ↦ false))
  have h1_f : cubeELpNorm 1 f = 2 := by
    rw [cubeELpNorm_one_eq, hf_eq]; simpa only [abs_quadWitnessFin4] using cubeExpect_const (2 : ℝ)
  have hinner_f : cubeInner f f = 4 := by
    rw [cubeInner_def, hf_eq, show (fun x : Ω[Fin 4] ↦ quadWitnessFin4 x * quadWitnessFin4 x) =
      fun _ ↦ (4 : ℝ) from funext fun x ↦ by rw [← sq, ← sq_abs, abs_quadWitnessFin4]; norm_num,
      cubeExpect_const]
  have hdist43 : tailInfDist 4 3 1 f = 2 := by
    refine le_antisymm ((tailInfDist_le_cubeELpNorm 4 3 1 f).trans_eq h1_f) ?_
    have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := f) hf3 hf_ne
    rw [hinner_f, hnorm_f, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hdiv; linarith
  have hdist42 : tailInfDist 4 2 1 f = 2 := by
    refine le_antisymm ((tailInfDist_le_cubeELpNorm 4 2 1 f).trans_eq h1_f) ?_
    have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := f) hf2 hf_ne
    rw [hinner_f, hnorm_f, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hdiv; linarith
  have hT3_eq : Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ) =
      4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) by rfl, show (1 : ℤ) + 1 = 2 by rfl,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at h
    rw [h]; ring
  have hT31 : |Polynomial.Chebyshev.chebyshevTildeCoeff 3 1| = 3 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even (by decide) (by decide), hT3_eq]
    simp
  have hT32 : |Polynomial.Chebyshev.chebyshevTildeCoeff 3 2| = 2 := by
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd (by decide),
      show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) from rfl,
      ← Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even (le_rfl : 2 ≤ 2) (by decide),
      Polynomial.Chebyshev.chebyshevTildeCoeff_self]
    norm_num
  have hσ_lb : 6 * Real.sqrt 2 ≤ sigmaFigielBH 3 2 := by
    rw [sigmaFigielBH_def]
    have hsum_cheb : ∑ l ∈ Finset.range 3, |Polynomial.Chebyshev.chebyshevTildeCoeff 3 l| = 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Polynomial.Chebyshev.abs_chebyshevTildeCoeff_zero_right, hT31, hT32]; norm_num
    rw [hsum_cheb]; linarith [sqrt_two_le_discreteBohnenblustHilleConst_two.1]
  have hnorm_l2 : ‖WithLp.toLp 2 (fourierVec 4 2 f)‖ = 2 := by
    rw [norm_toLp_fourierVec_eq (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) 4 2 f,
      ENNReal.toReal_ofNat, hf_eq,
      sum_degLESubsets_quadWitnessFin4 (fun t ↦ |t| ^ (2 : ℝ)) (by norm_num)]
    norm_num
  have hnorm_bh :
      ‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 2)) (fourierVec 4 2 f)‖ =
        2 * Real.sqrt 2 := by
    rw [norm_toLp_bhExponent_fourierVec_eq (by decide : 1 ≤ 2) 4 f, TauCeti.bhExponent_two, hf_eq]
    have hsum_eq :
        ∑ S ∈ degLESubsets 4 2, |fourierCoeff quadWitnessFin4 S| ^ (4 / 3 : ℝ) = 4 := by
      rw [sum_degLESubsets_quadWitnessFin4 (fun t ↦ |t| ^ (4 / 3 : ℝ))
        (by rw [abs_zero, Real.zero_rpow (by norm_num)])]; norm_num
    have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) = 2 * Real.sqrt 2 := by
      calc (4 : ℝ) ^ (3 / 4 : ℝ) = (2 ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := by rw [← Real.rpow_mul zero_le_two]; norm_num
        _ = 2 * Real.sqrt 2 := by rw [Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rwa [hsum_eq, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
  have hmax :
      max ‖WithLp.toLp 2 (fourierVec 4 2 f)‖
          (‖WithLp.toLp (ENNReal.ofReal (TauCeti.bhExponent 2)) (fourierVec 4 2 f)‖ /
            sigmaFigielBH 3 2) = 2 := by
    rw [hnorm_l2, hnorm_bh, max_eq_left]
    rw [div_le_iff₀ (sigmaFigielBH_pos 3 (by decide))]
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    nlinarith [hσ_lb]
  have hlem := lem_dual_main (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) hf3
  have hsInf_eq : sInf {r : ℝ | ∃ g ∈ walshMidSubspace 4 2 3, r = ‖f - g‖} = 2 :=
    le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _⟩
      ⟨0, (walshMidSubspace 4 2 3).zero_mem, by simp [hnorm_f]⟩) (by rwa [hmax] at hlem)
  have hthm := tailInfDist_le_seqKFunctional_explicit (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) hf2
  have hnorm_dual : ‖WithLp.toLp (bhConjExponent 2) (fourierVec 4 2 f)‖ = Real.sqrt 2 := by
    rw [norm_toLp_bhConjExponent_fourierVec_eq_of_two_le le_rfl 4 f, hf_eq,
      show (2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - 1) = 4 by norm_num,
      show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num]
    have hsum_eq : ∑ S ∈ degLESubsets 4 2, |fourierCoeff quadWitnessFin4 S| ^ (4 : ℝ) = 4 := by
      rw [sum_degLESubsets_quadWitnessFin4 (fun t ↦ |t| ^ (4 : ℝ)) (by norm_num)]; norm_num
    have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
      calc (4 : ℝ) ^ (1 / 4 : ℝ) = (2 ^ (2 : ℝ)) ^ (1 / 4 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul zero_le_two]; norm_num
        _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    rwa [hsum_eq]
  have hdb_ge : 2 ≤ discreteBohnenblustHilleConst 2 *
      ‖WithLp.toLp (bhConjExponent 2) (fourierVec 4 2 f)‖ := by
    rw [hnorm_dual]
    have hmul := mul_le_mul_of_nonneg_right sqrt_two_le_discreteBohnenblustHilleConst_two.1
      (Real.sqrt_nonneg 2)
    rwa [Real.mul_self_sqrt zero_le_two] at hmul
  exact ⟨hf2, hf3, by linarith, hdist43, by linarith, hdist42, hmax, hsInf_eq,
    lt_of_lt_of_le (by linarith : 0 < tailInfDist 4 3 1 f) hthm, hnorm_dual, hdb_ge⟩

end Witnesses

end BooleanFunction.WalshTail
