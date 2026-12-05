module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_05112.Deterministic
public import Papers.arxiv_2305_05112.Probabilistic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Performance of the Probabilistic Tropical Code Construction and Method Comparison

This module completes the formalization of Section IV-C and Section V of
"Constructions for Nonadaptive Tropical Group Testing" by Nicholas Kwan and Lele Wang
(arXiv:2305.05112v1) under standard Lean axioms:

1. The bridge from high-probability $(d - 1)$-double disjunctness of a random binary incidence
   matrix $M$ to the $(t, n, d, \varepsilon)$-tropical code guarantee for the random exponential
   schedule matrix `expScheduleMatrix M`, both for arbitrary row distributions and for any
   nonnegative solution to the Section IV-B weight linear system (Equation (4)).
2. The concrete weight-symmetric row distribution `constructedDoublyDisjunctPMF t n d ε` of
   Section IV-B and its $(t, n, d, \varepsilon)$-tropical code performance guarantees under the
   exact binomial-ratio bound, the repaired non-asymptotic exponential threshold
   `expTestThreshold n d ε`, and the closed-form test-count threshold
   $$t > 2e\left(d^2\log\left(\frac{ne}{d}\right) + d\log\left(\frac{d}{\varepsilon}\right)
     + 2d\right).$$
3. The Section V formalization, finite-parameter threshold comparison, and asymptotic scaling
   analysis ($O(d \log \binom{n}{d} + d \log(d/\varepsilon))$,
   $O(d^2 \log n + d \log(d/\varepsilon))$, and $o(d^2 \log n + d \log(d/\varepsilon))$ when
   $d = \Theta(n)$) of all three tropical code construction methods:
   - Method 1: Deterministic $(d - 1)$-disjunct matrix followed by vertex doubling and the
     exponential schedule assignment ($\varepsilon = 0$).
   - Method 2: Probabilistic $(d - 1)$-disjunct matrix (`constructedDisjunctPMF t n d ε`) followed
     by vertex doubling and the exponential schedule assignment.
   - Method 3: Direct probabilistic $(d - 1)$-doubly disjunct matrix
     (`constructedDoublyDisjunctPMF t n d ε`) followed by the exponential schedule assignment,
     achieving a strictly smaller test-count threshold than Method 2.
4. Concrete non-degenerate intended-domain witnesses for the Fano plane ($7$ tests, $7$
   individuals, $d = 2$), the doubled Fano plane ($14$ tests, $7$ individuals, $d = 3$), and the
   probabilistic construction ($n = 6$, $d = 2$, $\varepsilon = 1/2$).

## Main declarations

* `Papers.arxiv_2305_05112.tropicalErrorEvent_expScheduleMatrix_subset`,
  `Papers.arxiv_2305_05112.errorProb_expScheduleMatrix_le_measureReal_not_isDoublyDisjunctMatrix`,
  `isProbTropicalCode_expScheduleMatrix_of_isDoublyDisjunctRowDistribution`,
  `Papers.arxiv_2305_05112.isProbTropicalCode_of_nonneg_solution_designSystem`:
  Reduction of the tropical decoding error probability $P_e^{n, d}(\mathrm{expScheduleMatrix}(M))$
  to the probability that $M$ fails to be $(d - 1)$-doubly disjunct, and its instantiation to any
  nonnegative solution of the Section IV-B linear system (Equation (4)).
* `Papers.arxiv_2305_05112.constructedDoublyDisjunctPMF`,
  `Papers.arxiv_2305_05112.expTestThreshold`,
  `Papers.arxiv_2305_05112.isProbTropicalCode_constructedDoublyDisjunctPMF_of_ratio_bound`,
  `Papers.arxiv_2305_05112.isProbTropicalCode_constructedDoublyDisjunctPMF_of_exp_bound`,
  `Papers.arxiv_2305_05112.isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound`,
  `Papers.arxiv_2305_05112.thm_performance`:
  The concrete Section IV-B row distribution and the main performance theorem establishing that the
  resulting i.i.d. random exponential schedule matrix is a $(t, n, d, \varepsilon)$-tropical code.
* `Papers.arxiv_2305_05112.method1_isTropicalCode_of_isDisjunctMatrix`,
  `Papers.arxiv_2305_05112.method1_isTropicalCode_of_isExactDisjunctMatrix`,
  `Papers.arxiv_2305_05112.method1_isProbTropicalCode_zero`,
  `Papers.arxiv_2305_05112.constructedDisjunctPMF`,
  `Papers.arxiv_2305_05112.errorProb_expScheduleMatrix_doubleIncidenceMatrix_le`,
  `Papers.arxiv_2305_05112.method2_isProbTropicalCode_of_disjunctTestThreshold`,
  `Papers.arxiv_2305_05112.comparison_method3_vs_method2`,
  `Papers.arxiv_2305_05112.expTestThreshold_isBigO_log_choose`,
  `Papers.arxiv_2305_05112.expTestThreshold_isBigO_sq_log`,
  `Papers.arxiv_2305_05112.expTestThreshold_isLittleO_sq_log_of_linear`:
  Formalization, test-threshold comparison, and Section V asymptotic analysis of all three
  construction methods.
* `Papers.arxiv_2305_05112.isTropicalCode_fanoPlane_two`,
  `Papers.arxiv_2305_05112.isTropicalCode_doubleFanoPlane_three`,
  `Papers.arxiv_2305_05112.exists_intended_domain_probabilistic_witness`:
  Concrete intended-domain witnesses for deterministic and probabilistic tropical codes.

## Source correspondence

* Section IV-C, Theorem 3 (`\label{thm:performance}`, lines 431–436, 445–484) and repaired
  Equation (5) (`\label{eq:grossbound}`, line 478):
  `tropicalErrorEvent_expScheduleMatrix_subset`,
  `errorProb_expScheduleMatrix_le_measureReal_not_isDoublyDisjunctMatrix`,
  `isProbTropicalCode_expScheduleMatrix_of_isDoublyDisjunctRowDistribution`,
  `isProbTropicalCode_of_nonneg_solution_designSystem`,
  `constructedDoublyDisjunctPMF`,
  `expTestThreshold`,
  `isProbTropicalCode_constructedDoublyDisjunctPMF_of_ratio_bound`,
  `directGrossTestThreshold_le_exp_mul`,
  `isProbTropicalCode_constructedDoublyDisjunctPMF_of_exp_bound`,
  `isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound`,
  `thm_performance`.
* Section V (Comparison, lines 487–500):
  `method1_isTropicalCode_of_isDisjunctMatrix`,
  `method1_isTropicalCode_of_isExactDisjunctMatrix`,
  `method1_isProbTropicalCode_zero`,
  `tropicalErrorEvent_expScheduleMatrix_doubleIncidenceMatrix_subset`,
  `errorProb_expScheduleMatrix_doubleIncidenceMatrix_le`,
  `constructedDisjunctPMF`,
  `method2_isProbTropicalCode_of_ratio_bound`,
  `method2_isProbTropicalCode_of_disjunctTestThreshold`,
  `comparison_method3_vs_method2`,
  `expTestThreshold_le_mul_log_choose_add_log_div`,
  `expTestThreshold_le_mul_sq_log_add_log_div`,
  `expTestThreshold_isBigO_log_choose`,
  `expTestThreshold_isBigO_sq_log`,
  `expTestThreshold_isLittleO_sq_log_of_linear`.

## Formalization Notes

Theorem 3 and the repaired non-asymptotic threshold `expTestThreshold`
(replacing the asymptotic factor $\sqrt{(n-d)/n}$ in Equation (5) `\label{eq:grossbound}`) require
$d \ge 2$ when $P(s = 0) = 0$; concrete counterexamples to the $d = 1$ boundary case and the
unrepaired Equation (5) are proved in `Papers.arxiv_2305_05112.Errata` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

/-! ### Section IV-C: Bridge from Double Disjunctness to Probabilistic Tropical Codes -/

/-- For any random $t \times n$ binary incidence matrix $M$ on $\Omega$ and defect bound $d$, the
tropical decoding error event of the exponential schedule matrix $\omega \mapsto
\mathrm{expScheduleMatrix}(M(\omega))$ is contained in the event that $M(\omega)$ fails to be
$(d - 1)$-doubly disjunct. -/
theorem tropicalErrorEvent_expScheduleMatrix_subset {Ω : Type*} {t n : ℕ}
    (M : Ω → Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) :
    tropicalErrorEvent (fun ω ↦ expScheduleMatrix (M ω)) d ⊆
      {ω | ¬ IsDoublyDisjunctMatrix (M ω) (d - 1)} := by
  rw [tropicalErrorEvent_eq_compl_isTropicalCode]
  intro ω hω hdd
  exact hω (isTropicalCode_expScheduleMatrix hdd)

/-- Under any finite measure $P$ on $\Omega$, the error probability
$P_e^{n, d}(\mathrm{expScheduleMatrix}(M))$ is bounded above by the probability that the underlying
random incidence matrix $M$ fails to be $(d - 1)$-doubly disjunct. -/
theorem errorProb_expScheduleMatrix_le_measureReal_not_isDoublyDisjunctMatrix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {t n : ℕ}
    (M : Ω → Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) :
    errorProb P (fun ω ↦ expScheduleMatrix (M ω)) d ≤
      P.real {ω | ¬ IsDoublyDisjunctMatrix (M ω) (d - 1)} :=
  measureReal_mono (tropicalErrorEvent_expScheduleMatrix_subset M d)

/-- For $1 \le d \le n$, under any finite measure $P$ on $\Omega$, the error probability
$P_e^{n, d}(\mathrm{expScheduleMatrix}(M))$ is bounded above by the probability that $M$ fails to be
exact-$(d - 1)$ doubly disjunct. -/
theorem errorProb_expScheduleMatrix_le_measureReal_not_isExactDoublyDisjunctMatrix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {t n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (M : Ω → Matrix (Fin t) (Fin n) (Fin 2)) :
    errorProb P (fun ω ↦ expScheduleMatrix (M ω)) d ≤
      P.real {ω | ¬ IsExactDoublyDisjunctMatrix (M ω) (d - 1)} := by
  have hlt : d - 1 < n := by omega
  have hset :
      {ω : Ω | ¬ IsDoublyDisjunctMatrix (M ω) (d - 1)} =
        {ω : Ω | ¬ IsExactDoublyDisjunctMatrix (M ω) (d - 1)} := by
    ext ω
    simp [isExactDoublyDisjunctMatrix_iff_isDoublyDisjunctMatrix hlt]
  rw [← hset]
  exact errorProb_expScheduleMatrix_le_measureReal_not_isDoublyDisjunctMatrix P M d

/-- **From Doubly Disjunct Row Distribution to Probabilistic Tropical Code.**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$, and any row distribution
$p : (\mathrm{Fin}\ n \to \mathrm{Fin}\ 2) \to \mathbb{R}$ satisfying
`IsDoublyDisjunctRowDistribution` with
$\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$, the random exponential schedule
matrix `expScheduleMatrix` under the $t$-row i.i.d. measure `iidMatrixMeasure t p` is a
$(t, n, d, \varepsilon)$-tropical code. -/
theorem isProbTropicalCode_expScheduleMatrix_of_isDoublyDisjunctRowDistribution
    {t n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : (Fin n → Fin 2) → ℝ}
    (hp : IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p) :
    IsProbTropicalCode (iidMatrixMeasure t p) expScheduleMatrix d ε :=
  (errorProb_expScheduleMatrix_le_measureReal_not_isDoublyDisjunctMatrix
    (iidMatrixMeasure t p) id d).trans
    (measureReal_not_isDoublyDisjunctMatrix_le hd1 hdn ht hε0 hε1 hp)

/-- **From Any Nonnegative Solution of Equation (4) to a Probabilistic Tropical Code.**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$, and any nonnegative solution
$p_{\mathrm{vec}} \in \mathbb{R}_{\ge 0}^n$ to the Section IV-B weight linear system
`designSystemMatrix n d *ᵥ pVec = ![1, (4 + 2 log((d / ε) choose(n, d))) / t]`, the induced
weight-symmetric row distribution `weightSymmetricPMF pVec` satisfies
`IsDoublyDisjunctRowDistribution`, induces a probability measure `iidMatrixMeasure t`, and yields a
$(t, n, d, \varepsilon)$-tropical code via `expScheduleMatrix`. -/
theorem isProbTropicalCode_of_nonneg_solution_designSystem
    {t n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {pVec : Fin n → ℝ} (hp_nonneg : ∀ w, 0 ≤ pVec w)
    (hp_eq :
      designSystemMatrix n d *ᵥ pVec =
        ![1, (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)]) :
    IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (weightSymmetricPMF pVec) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (weightSymmetricPMF pVec)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (weightSymmetricPMF pVec))
      expScheduleMatrix d ε := by
  let q : ℝ := (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)
  have hvalid : IsValidRowDistribution d q (weightSymmetricPMF pVec) :=
    isValidRowDistribution_weightSymmetricPMF hd1 hp_nonneg hp_eq
  have hq_eq :
      (2 + (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))) / (t : ℝ) = q := by
    dsimp [q]
    ring
  have hdd :
      IsDoublyDisjunctRowDistribution n d (t : ℝ)
        (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
        (weightSymmetricPMF pVec) := by
    rw [isDoublyDisjunctRowDistribution_iff, hq_eq]
    exact hvalid
  exact ⟨hdd,
    hvalid.isProbabilityMeasure_iidMatrixMeasure t,
    isProbTropicalCode_expScheduleMatrix_of_isDoublyDisjunctRowDistribution
      hd1 hdn ht hε0 hε1 hdd⟩

/-! ### Section IV-C: Concrete Row Distribution and Main Performance Theorem -/

/-- The concrete weight-symmetric row probability distribution on $\{0, 1\}^n$ constructed in
Section IV-B for $t$ tests, $n$ individuals, defect upper bound $d$, and target error tolerance
$\varepsilon$, using the explicit two-weight solution to the design linear system with target
isolation marginal
$$q = \frac{4 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)}{t}.$$ -/
noncomputable def constructedDoublyDisjunctPMF (t n d : ℕ) (ε : ℝ) : (Fin n → Fin 2) → ℝ :=
  weightSymmetricPMF
    (explicitWeightSolution n d
      ((4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)))

/-- Unfolding lemma for `constructedDoublyDisjunctPMF`. -/
theorem constructedDoublyDisjunctPMF_def (t n d : ℕ) (ε : ℝ) :
    constructedDoublyDisjunctPMF t n d ε =
      weightSymmetricPMF
        (explicitWeightSolution n d
          ((4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ))) :=
  rfl

/-- `constructedDoublyDisjunctPMF` assigns probability $0$ to the all-zero test row. -/
@[simp, grind =]
theorem constructedDoublyDisjunctPMF_zero (t n d : ℕ) (ε : ℝ) :
    constructedDoublyDisjunctPMF t n d ε 0 = 0 :=
  weightSymmetricPMF_zero _

private theorem log_div_mul_choose_pos' {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hN_ge1 : 1 ≤ (d : ℝ) * (n.choose d : ℝ) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hchoose_ge1
  have harg_gt1 : 1 < ((d : ℝ) / ε) * (n.choose d : ℝ) := by
    have hrew : ((d : ℝ) / ε) * (n.choose d : ℝ) = ((d : ℝ) * (n.choose d : ℝ)) / ε := by ring
    rw [hrew, one_lt_div hε0]
    exact lt_of_lt_of_le hε1 hN_ge1
  exact Real.log_pos harg_gt1

/-- **Performance of the Constructed Row Distribution under the Exact Binomial-Ratio Bound.**
If $2 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$, and
$$\frac{4 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)}{t}
  \le \frac{\binom{n - d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}},$$
then `constructedDoublyDisjunctPMF t n d ε` is a valid doubly disjunct row distribution,
`iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε)` is a probability measure on $t \times n$
binary matrices, and `expScheduleMatrix` is a $(t, n, d, \varepsilon)$-tropical code. -/
theorem isProbTropicalCode_constructedDoublyDisjunctPMF_of_ratio_bound
    {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hratio :
      (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ) ≤
        weightIsolationRatio n d (n / d)) :
    IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (constructedDoublyDisjunctPMF t n d ε) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε))
      expScheduleMatrix d ε := by
  have hd1 : 1 ≤ d := by omega
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    log_div_mul_choose_pos' hd1 hdn hε0 hε1
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let q : ℝ := (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  obtain ⟨hp_nonneg, hp_eq⟩ := explicitWeightSolution_spec hd2 hdn hq0 hratio
  exact isProbTropicalCode_of_nonneg_solution_designSystem hd1 hdn ht hε0 hε1 hp_nonneg hp_eq

/-- The repaired non-asymptotic exponential test-count threshold corresponding to Equation (5)
after dropping the asymptotic Stirling factor $\sqrt{(n - d) / n}$:
$$e d \left(4 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)\right).$$ -/
noncomputable def expTestThreshold (n d : ℕ) (ε : ℝ) : ℝ :=
  Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))

/-- Unfolding lemma for `expTestThreshold`. -/
theorem expTestThreshold_def (n d : ℕ) (ε : ℝ) :
    expTestThreshold n d ε =
      Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) :=
  rfl

/-- For $1 \le d \le n$ and $\varepsilon \in (0, 1)$, the unrelaxed asymptotic binomial-logarithm
threshold `directGrossTestThreshold n d ε` is bounded above by `expTestThreshold n d ε`. -/
theorem directGrossTestThreshold_le_exp_mul {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    directGrossTestThreshold n d ε ≤
      Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) := by
  rw [directGrossTestThreshold_def]
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    log_div_mul_choose_pos' hd1 hdn hε0 hε1
  have hsqrt_le : Real.sqrt (((n - d : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hsub_le : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n d
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (div_le_one hn_pos).mpr hsub_le
  have hfactor_nonneg :
      0 ≤ Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hsqrt_le hfactor_nonneg]

/-- **Performance of the Constructed Row Distribution under the Unrelaxed Exponential Bound.**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and
$$t > e d \left(4 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)\right),$$
the concrete Section IV-B row distribution `constructedDoublyDisjunctPMF t n d ε` is a valid doubly
disjunct row distribution, induces a probability measure `iidMatrixMeasure t`, and yields a
$(t, n, d, \varepsilon)$-tropical code via `expScheduleMatrix`. -/
theorem isProbTropicalCode_constructedDoublyDisjunctPMF_of_exp_bound
    {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) < (t : ℝ)) :
    IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (constructedDoublyDisjunctPMF t n d ε) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε))
      expScheduleMatrix d ε := by
  have hd1 : 1 ≤ d := by omega
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    log_div_mul_choose_pos' hd1 hdn hε0 hε1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlhs_pos :
      0 < Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) := by
    positivity
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_trans hlhs_pos ht)
  obtain ⟨_, hbound, _⟩ :=
    exists_doublyDisjunctRowDistribution_of_gross_bound hd2 hdn hε0 hε1 ht
  have hrew :
      (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ) =
        (2 + (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))) / (t : ℝ) := by
    ring
  refine isProbTropicalCode_constructedDoublyDisjunctPMF_of_ratio_bound hd2 hdn ht_pos hε0 hε1 ?_
  rw [hrew]
  exact hbound.le

/-- **Main Performance Theorem for the Concrete Section IV-B Probabilistic Construction.**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and
$$t > 2e\left(d^2\log\left(\frac{ne}{d}\right) + d\log\left(\frac{d}{\varepsilon}\right)
  + 2d\right),$$
the concrete weight-symmetric row distribution `constructedDoublyDisjunctPMF t n d ε` satisfies
`IsDoublyDisjunctRowDistribution`, induces a probability measure on $t \times n$ binary matrices,
and makes `expScheduleMatrix` a $(t, n, d, \varepsilon)$-tropical code. -/
theorem isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound
    {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht :
      2 * Real.exp 1 *
        ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) < (t : ℝ)) :
    IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (constructedDoublyDisjunctPMF t n d ε) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (constructedDoublyDisjunctPMF t n d ε))
      expScheduleMatrix d ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog := log_div_mul_choose_le (by omega) hdn hε0
  have hinner :
      (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
        2 * ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) := by
    nlinarith
  have hgross :
      Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
        2 * Real.exp 1 *
          ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
            (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le
    linarith
  exact isProbTropicalCode_constructedDoublyDisjunctPMF_of_exp_bound hd2 hdn hε0 hε1
    (lt_of_le_of_lt hgross ht)

/-- **Existential Form of the Probabilistic Tropical Code Performance Theorem.**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and
$$t > 2e\left(d^2\log\left(\frac{ne}{d}\right) + d\log\left(\frac{d}{\varepsilon}\right)
  + 2d\right),$$
there exists a row distribution $p : (\mathrm{Fin}\ n \to \mathrm{Fin}\ 2) \to \mathbb{R}$
satisfying `IsDoublyDisjunctRowDistribution` such that `iidMatrixMeasure t p` is a probability
measure and `expScheduleMatrix` is a $(t, n, d, \varepsilon)$-tropical code. -/
theorem thm_performance {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht :
      2 * Real.exp 1 *
        ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) < (t : ℝ)) :
    ∃ p : (Fin n → Fin 2) → ℝ,
      IsDoublyDisjunctRowDistribution n d (t : ℝ)
        (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p ∧
      IsProbabilityMeasure (iidMatrixMeasure t p) ∧
      IsProbTropicalCode (iidMatrixMeasure t p) expScheduleMatrix d ε :=
  ⟨constructedDoublyDisjunctPMF t n d ε,
    isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound hd2 hdn hε0 hε1 ht⟩

/-! ### Section V: Comparison of All Three Tropical Code Construction Methods -/

/-- **Method 1 (Deterministic $(d - 1)$-Disjunct Matrix + Vertex Doubling + Exponential Schedule).**
Given any deterministic $(d - 1)$-disjunct $t \times n$ binary incidence matrix $M$, doubling its
vertices and applying the exponential schedule produces a combinatorial $(2t, n, d)$-tropical code
`expScheduleMatrix (doubleIncidenceMatrix M)`. -/
theorem method1_isTropicalCode_of_isDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDisjunctMatrix M (d - 1)) :
    IsTropicalCode (expScheduleMatrix (doubleIncidenceMatrix M)) d :=
  isTropicalCode_expScheduleMatrix_doubleIncidenceMatrix hM

/-- **Method 1 (Exact-$(d - 1)$ Disjunct Matrix Formulation).**
For $1 \le d \le n$ and any exact-$(d - 1)$ disjunct $t \times n$ binary incidence matrix $M$,
`expScheduleMatrix (doubleIncidenceMatrix M)` is a combinatorial $(2t, n, d)$-tropical code. -/
theorem method1_isTropicalCode_of_isExactDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hM : IsExactDisjunctMatrix M (d - 1)) :
    IsTropicalCode (expScheduleMatrix (doubleIncidenceMatrix M)) d :=
  method1_isTropicalCode_of_isDisjunctMatrix
    ((isExactDisjunctMatrix_iff_isDisjunctMatrix (by omega : d - 1 < n)).mp hM)

/-- **Method 1 as a Zero-Error ($\varepsilon = 0$) Probabilistic Tropical Code.**
Given any deterministic $(d - 1)$-disjunct $t \times n$ binary matrix $M$, the constant random
schedule matrix $\omega \mapsto \mathrm{expScheduleMatrix}(\mathrm{doubleIncidenceMatrix}(M))$ is a
$(2t, n, d, 0)$-tropical code on any measurable space $(\Omega, P)$. -/
theorem method1_isProbTropicalCode_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t n d : ℕ} {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDisjunctMatrix M (d - 1)) :
    IsProbTropicalCode P (fun _ ↦ expScheduleMatrix (doubleIncidenceMatrix M)) d 0 :=
  isProbTropicalCode_zero_of_forall_isTropicalCode P
    (fun _ ↦ method1_isTropicalCode_of_isDisjunctMatrix hM)

/-- For any random $t \times n$ binary incidence matrix $M$ on $\Omega$, the tropical decoding error
event of the doubled exponential schedule matrix
$\omega \mapsto \mathrm{expScheduleMatrix}(\mathrm{doubleIncidenceMatrix}(M(\omega)))$ is contained
in the event that $M(\omega)$ fails to be $(d - 1)$-disjunct. -/
theorem tropicalErrorEvent_expScheduleMatrix_doubleIncidenceMatrix_subset {Ω : Type*} {t n : ℕ}
    (M : Ω → Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) :
    tropicalErrorEvent (fun ω ↦ expScheduleMatrix (doubleIncidenceMatrix (M ω))) d ⊆
      {ω | ¬ IsDisjunctMatrix (M ω) (d - 1)} := by
  rw [tropicalErrorEvent_eq_compl_isTropicalCode]
  intro ω hω hdisj
  exact hω (method1_isTropicalCode_of_isDisjunctMatrix hdisj)

/-- **Method 2 Error Probability Bound.**
Under any finite measure $P$ on $\Omega$, the decoding error probability of the doubled exponential
schedule matrix $\omega \mapsto
\mathrm{expScheduleMatrix}(\mathrm{doubleIncidenceMatrix}(M(\omega)))$ is bounded above by the
probability that $M(\omega)$ fails to be $(d - 1)$-disjunct. -/
theorem errorProb_expScheduleMatrix_doubleIncidenceMatrix_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {t n : ℕ}
    (M : Ω → Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) :
    errorProb P (fun ω ↦ expScheduleMatrix (doubleIncidenceMatrix (M ω))) d ≤
      P.real {ω | ¬ IsDisjunctMatrix (M ω) (d - 1)} :=
  measureReal_mono (tropicalErrorEvent_expScheduleMatrix_doubleIncidenceMatrix_subset M d)

/-- The concrete weight-symmetric row probability distribution on $\{0, 1\}^n$ for Method 2
(Section V), obtained by replacing the target row-isolation marginal $(2 + \Delta)/t$ with
$$(1 + \Delta) / t = \frac{2 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)}{t}$$
to construct a $(d - 1)$-disjunct matrix of $t$ rows probabilistically before doubling its rows to
$2t$ tests. -/
noncomputable def constructedDisjunctPMF (t n d : ℕ) (ε : ℝ) : (Fin n → Fin 2) → ℝ :=
  weightSymmetricPMF
    (explicitWeightSolution n d
      ((2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)))

/-- Unfolding lemma for `constructedDisjunctPMF`. -/
theorem constructedDisjunctPMF_def (t n d : ℕ) (ε : ℝ) :
    constructedDisjunctPMF t n d ε =
      weightSymmetricPMF
        (explicitWeightSolution n d
          ((2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ))) :=
  rfl

/-- `constructedDisjunctPMF` assigns probability $0$ to the all-zero test row. -/
@[simp, grind =]
theorem constructedDisjunctPMF_zero (t n d : ℕ) (ε : ℝ) :
    constructedDisjunctPMF t n d ε 0 = 0 :=
  weightSymmetricPMF_zero _

/-- **Method 2 under the Exact Binomial-Ratio Bound.**
If $2 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$, and
$$\frac{2 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)}{t}
  \le \frac{\binom{n - d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}},$$
then `constructedDisjunctPMF t n d ε` is a valid disjunct row distribution, induces a probability
measure `iidMatrixMeasure t (constructedDisjunctPMF t n d ε)`, and yields a
$(2t, n, d, \varepsilon)$-tropical code via
$M \mapsto \mathrm{expScheduleMatrix}(\mathrm{doubleIncidenceMatrix}(M))$. -/
theorem method2_isProbTropicalCode_of_ratio_bound
    {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hratio :
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ) ≤
        weightIsolationRatio n d (n / d)) :
    IsDisjunctRowDistribution n d (t : ℝ)
      (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (constructedDisjunctPMF t n d ε) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (constructedDisjunctPMF t n d ε)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (constructedDisjunctPMF t n d ε))
      (fun M ↦ expScheduleMatrix (doubleIncidenceMatrix M)) d ε := by
  have hd1 : 1 ≤ d := by omega
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    log_div_mul_choose_pos' hd1 hdn hε0 hε1
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let q : ℝ := (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  obtain ⟨hp_nonneg, hp_eq⟩ := explicitWeightSolution_spec hd2 hdn hq0 hratio
  have hvalid : IsValidRowDistribution d q (constructedDisjunctPMF t n d ε) :=
    isValidRowDistribution_weightSymmetricPMF hd1 hp_nonneg hp_eq
  have hq_eq :
      (1 + (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))) / (t : ℝ) = q := by
    dsimp [q]
    ring
  have hdisj :
      IsDisjunctRowDistribution n d (t : ℝ)
        (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
        (constructedDisjunctPMF t n d ε) := by
    rw [isDisjunctRowDistribution_iff, hq_eq]
    exact hvalid
  have hcode :
      IsProbTropicalCode (iidMatrixMeasure t (constructedDisjunctPMF t n d ε))
        (fun M ↦ expScheduleMatrix (doubleIncidenceMatrix M)) d ε :=
    (errorProb_expScheduleMatrix_doubleIncidenceMatrix_le
      (iidMatrixMeasure t (constructedDisjunctPMF t n d ε)) id d).trans
      (measureReal_not_isDisjunctMatrix_le hd1 hdn ht hε0 hε1 hdisj)
  exact ⟨hdisj, hvalid.isProbabilityMeasure_iidMatrixMeasure t, hcode⟩

/-- **Method 2 Performance Guarantee (Probabilistic $(d - 1)$-Disjunct Matrix + Vertex Doubling).**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and base row count
$$t > \mathrm{disjunctTestThreshold}\ n\ d\ \varepsilon
  = e\left(2 d^2 \log\left(\frac{n e}{d}\right)
    + 2 d \log\left(\frac{d}{\varepsilon}\right) + 3 d\right)$$
(so the doubled matrix uses $2t > \mathrm{doubledDisjunctTestThreshold}\ n\ d\ \varepsilon$ tests),
`constructedDisjunctPMF t n d ε` is a valid disjunct row distribution, induces a probability measure
`iidMatrixMeasure t`, and produces a $(2t, n, d, \varepsilon)$-tropical code via
$M \mapsto \mathrm{expScheduleMatrix}(\mathrm{doubleIncidenceMatrix}(M))$. -/
theorem method2_isProbTropicalCode_of_disjunctTestThreshold
    {t n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : disjunctTestThreshold n d ε < (t : ℝ)) :
    IsDisjunctRowDistribution n d (t : ℝ)
      (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      (constructedDisjunctPMF t n d ε) ∧
    IsProbabilityMeasure (iidMatrixMeasure t (constructedDisjunctPMF t n d ε)) ∧
    IsProbTropicalCode (iidMatrixMeasure t (constructedDisjunctPMF t n d ε))
      (fun M ↦ expScheduleMatrix (doubleIncidenceMatrix M)) d ε := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hexp_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog1_pos : 0 < Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) :=
    Real.log_pos ((one_lt_div hd_pos).mpr (by nlinarith))
  have hlog2_pos : 0 < Real.log ((d : ℝ) / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (lt_of_lt_of_le hε1 (by exact_mod_cast hd1)))
  have hthresh_pos : 0 < disjunctTestThreshold n d ε := by
    rw [disjunctTestThreshold_def]
    positivity
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_trans hthresh_pos ht)
  obtain ⟨_, hbound, _⟩ :=
    exists_disjunctRowDistribution_of_test_bound hd2 hdn hε0 hε1 ht
  have hrew :
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) / (t : ℝ) =
        (1 + (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))) / (t : ℝ) := by
    ring
  refine method2_isProbTropicalCode_of_ratio_bound hd2 hdn ht_pos hε0 hε1 ?_
  rw [hrew]
  exact hbound.le

/-- **Section V Comparison Summary: Method 3 (Direct Probabilistic Doubly Disjunct Construction) vs.
Method 2 (Probabilistic Disjunct Construction + Vertex Doubling).**
For $2 \le d \le n$ and $\varepsilon \in (0, 1)$:
1. The test-count threshold `directTestThreshold n d ε` for Method 3 is strictly smaller than the
   doubled test-count threshold `doubledDisjunctTestThreshold n d ε` for Method 2.
2. Any $t_3 > \mathrm{directTestThreshold}\ n\ d\ \varepsilon$ yields a
   $(t_3, n, d, \varepsilon)$-tropical code directly via `constructedDoublyDisjunctPMF`.
3. Any $t_2 > \mathrm{disjunctTestThreshold}\ n\ d\ \varepsilon$ (so
   $2 t_2 > \mathrm{doubledDisjunctTestThreshold}\ n\ d\ \varepsilon$) yields a
   $(2 t_2, n, d, \varepsilon)$-tropical code via `constructedDisjunctPMF` and vertex doubling. -/
theorem comparison_method3_vs_method2 {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    directTestThreshold n d ε < doubledDisjunctTestThreshold n d ε ∧
    (∀ t₃ : ℕ, directTestThreshold n d ε < (t₃ : ℝ) →
      IsProbTropicalCode (iidMatrixMeasure t₃ (constructedDoublyDisjunctPMF t₃ n d ε))
        expScheduleMatrix d ε) ∧
    (∀ t₂ : ℕ, disjunctTestThreshold n d ε < (t₂ : ℝ) →
      doubledDisjunctTestThreshold n d ε < ((2 * t₂ : ℕ) : ℝ) ∧
      IsProbTropicalCode (iidMatrixMeasure t₂ (constructedDisjunctPMF t₂ n d ε))
        (fun M ↦ expScheduleMatrix (doubleIncidenceMatrix M)) d ε) := by
  refine ⟨directTestThreshold_lt_doubledDisjunctTestThreshold (by omega) hdn hε0 hε1, ?_, ?_⟩
  · intro t₃ ht₃
    exact (isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound hd2 hdn hε0 hε1 ht₃).2.2
  · intro t₂ ht₂
    refine ⟨?_, (method2_isProbTropicalCode_of_disjunctTestThreshold hd2 hdn hε0 hε1 ht₂).2.2⟩
    rw [doubledDisjunctTestThreshold_def, Nat.cast_mul, Nat.cast_ofNat]
    linarith

/-! ### Section V: Asymptotic Scaling of the Test-Count Threshold -/

/-- For $2 \le d \le n$ and $\varepsilon \in (0, 1)$, the repaired exponential test-count threshold
satisfies the uniform non-asymptotic bound
$$\mathrm{expTestThreshold}(n, d, \varepsilon)
  \le 10 e \left(d \log \binom{n}{d} + d \log\left(\frac{d}{\varepsilon}\right)\right).$$ -/
theorem expTestThreshold_le_mul_log_choose_add_log_div {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    expTestThreshold n d ε ≤
      10 * Real.exp 1 *
        ((d : ℝ) * Real.log (n.choose d : ℝ) + (d : ℝ) * Real.log ((d : ℝ) / ε)) := by
  rw [expTestThreshold_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) := lt_of_lt_of_le zero_lt_one hchoose_ge1
  have hdiv_gt2 : (2 : ℝ) < (d : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith
  have harg_gt2 : (2 : ℝ) < ((d : ℝ) / ε) * (n.choose d : ℝ) := by nlinarith
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_trans h2 (Real.log_lt_log zero_lt_two harg_gt2)
  have hlog_mul :
      Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) =
        Real.log ((d : ℝ) / ε) + Real.log (n.choose d : ℝ) :=
    Real.log_mul (div_pos hd_pos hε0).ne' hchoose_pos.ne'
  have hinner :
      4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) ≤
        10 * (Real.log (n.choose d : ℝ) + Real.log ((d : ℝ) / ε)) := by
    rw [hlog_mul] at hlog_gt_half ⊢
    linarith
  have hfac_nonneg : 0 ≤ Real.exp 1 * (d : ℝ) := by positivity
  calc
    Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))
      ≤ Real.exp 1 * (d : ℝ) * (10 * (Real.log (n.choose d : ℝ) + Real.log ((d : ℝ) / ε))) :=
        mul_le_mul_of_nonneg_left hinner hfac_nonneg
    _ = 10 * Real.exp 1 *
          ((d : ℝ) * Real.log (n.choose d : ℝ) + (d : ℝ) * Real.log ((d : ℝ) / ε)) := by ring

/-- For $2 \le d \le n$ and $\varepsilon \in (0, 1)$, the repaired exponential test-count threshold
satisfies the uniform non-asymptotic bound
$$\mathrm{expTestThreshold}(n, d, \varepsilon)
  \le 10 e \left(d^2 \log n + d \log\left(\frac{d}{\varepsilon}\right)\right).$$ -/
theorem expTestThreshold_le_mul_sq_log_add_log_div {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    expTestThreshold n d ε ≤
      10 * Real.exp 1 *
        ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * Real.log ((d : ℝ) / ε)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hchoose_le_nat : n.choose d ≤ n ^ d := by
    calc
      n.choose d ≤ n.descFactorial d := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact Nat.div_le_self _ _
      _ ≤ n ^ d := Nat.descFactorial_le_pow n d
  have hchoose_le : (n.choose d : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast hchoose_le_nat
  have hlog_choose : Real.log (n.choose d : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) := by
    calc
      Real.log (n.choose d : ℝ) ≤ Real.log ((n : ℝ) ^ d) :=
        Real.log_le_log hchoose_pos hchoose_le
      _ = (d : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) d
  have hstep := expTestThreshold_le_mul_log_choose_add_log_div hd2 hdn hε0 hε1
  have hmul : (d : ℝ) * Real.log (n.choose d : ℝ) ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_choose hd_pos.le
    nlinarith
  have hc_nonneg : 0 ≤ 10 * Real.exp 1 := by positivity
  calc
    expTestThreshold n d ε
      ≤ 10 * Real.exp 1 *
          ((d : ℝ) * Real.log (n.choose d : ℝ) + (d : ℝ) * Real.log ((d : ℝ) / ε)) := hstep
    _ ≤ 10 * Real.exp 1 *
          ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * Real.log ((d : ℝ) / ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nonneg

/-- **Section V Asymptotic Scaling I (`main.tex`, line 496):**
Along any parameter sequence $(d(n), \varepsilon(n))$ with eventually $2 \le d(n) \le n$ and
$0 < \varepsilon(n) < 1$, the repaired test-count threshold satisfies
$$t = O\left(d \log \binom{n}{d} + d \log\left(\frac{d}{\varepsilon}\right)\right).$$ -/
theorem expTestThreshold_isBigO_log_choose {d : ℕ → ℕ} {ε : ℕ → ℝ}
    (hparam : ∀ᶠ n in atTop, 2 ≤ d n ∧ d n ≤ n ∧ 0 < ε n ∧ ε n < 1) :
    (fun n ↦ expTestThreshold n (d n) (ε n)) =O[atTop]
      (fun n ↦
        (d n : ℝ) * Real.log (n.choose (d n) : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 * Real.exp 1, hparam.mono fun n ⟨hd2, hdn, hε0, hε1⟩ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (((d n : ℝ) / ε n) * (n.choose (d n) : ℝ)) :=
    log_div_mul_choose_pos' (by omega) hdn hε0 hε1
  have hlhs_nonneg : 0 ≤ expTestThreshold n (d n) (ε n) := by
    rw [expTestThreshold_def]
    positivity
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose (d n) : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hlog_choose_nonneg : 0 ≤ Real.log (n.choose (d n) : ℝ) := Real.log_nonneg hchoose_ge1
  have hlog_div_nonneg : 0 ≤ Real.log ((d n : ℝ) / ε n) := by
    apply Real.log_nonneg
    rw [one_le_div hε0]
    exact le_trans hε1.le (by exact_mod_cast (by omega : 1 ≤ d n))
  have hrhs_nonneg :
      0 ≤ (d n : ℝ) * Real.log (n.choose (d n) : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε n) := by
    positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact expTestThreshold_le_mul_log_choose_add_log_div hd2 hdn hε0 hε1

/-- **Section V Asymptotic Scaling II (`main.tex`, line 496):**
Along any parameter sequence $(d(n), \varepsilon(n))$ with eventually $2 \le d(n) \le n$ and
$0 < \varepsilon(n) < 1$ (in particular when $d = o(n)$ is sublinear), the repaired test-count
threshold satisfies
$$t = O\left(d^2 \log n + d \log\left(\frac{d}{\varepsilon}\right)\right).$$ -/
theorem expTestThreshold_isBigO_sq_log {d : ℕ → ℕ} {ε : ℕ → ℝ}
    (hparam : ∀ᶠ n in atTop, 2 ≤ d n ∧ d n ≤ n ∧ 0 < ε n ∧ ε n < 1) :
    (fun n ↦ expTestThreshold n (d n) (ε n)) =O[atTop]
      (fun n ↦ (d n : ℝ) ^ 2 * Real.log (n : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 * Real.exp 1, hparam.mono fun n ⟨hd2, hdn, hε0, hε1⟩ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (((d n : ℝ) / ε n) * (n.choose (d n) : ℝ)) :=
    log_div_mul_choose_pos' (by omega) hdn hε0 hε1
  have hlhs_nonneg : 0 ≤ expTestThreshold n (d n) (ε n) := by
    rw [expTestThreshold_def]
    positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlog_div_nonneg : 0 ≤ Real.log ((d n : ℝ) / ε n) := by
    apply Real.log_nonneg
    rw [one_le_div hε0]
    exact le_trans hε1.le (by exact_mod_cast (by omega : 1 ≤ d n))
  have hrhs_nonneg :
      0 ≤ (d n : ℝ) ^ 2 * Real.log (n : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε n) := by
    positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact expTestThreshold_le_mul_sq_log_add_log_div hd2 hdn hε0 hε1

/-- **Section V Asymptotic Scaling III (`main.tex`, line 496):**
When $d(n) = \Theta(n)$ (eventually $2 \le d(n) \le n$ and $c n \le d(n)$ for a constant $c > 0$)
and $\varepsilon \in (0, 1)$ is fixed, the repaired test-count threshold is sub-asymptotic to
$d^2 \log n + d \log(d / \varepsilon)$:
$$t = o\left(d^2 \log n + d \log\left(\frac{d}{\varepsilon}\right)\right).$$ -/
theorem expTestThreshold_isLittleO_sq_log_of_linear {d : ℕ → ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdom : ∀ᶠ n in atTop, 2 ≤ d n ∧ d n ≤ n)
    (hlin : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (d n : ℝ)) :
    (fun n ↦ expTestThreshold n (d n) ε) =o[atTop]
      (fun n ↦ (d n : ℝ) ^ 2 * Real.log (n : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε)) := by
  obtain ⟨c, hc0, hclin⟩ := hlin
  let C : ℝ := 2 * Real.exp 1 * (max (Real.log (Real.exp 1 / c)) 0 + 3 + Real.log (1 / ε))
  have hlog_inv_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hC_pos : 0 < C := by
    dsimp [C]
    have hmax : 0 ≤ max (Real.log (Real.exp 1 / c)) 0 := le_max_right _ _
    positivity
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_large : ∀ᶠ n : ℕ in atTop, C / δ ≤ Real.log (n : ℝ) :=
    hlog_tendsto.eventually (Filter.eventually_ge_atTop (C / δ))
  filter_upwards [hdom, hclin, hlog_large] with n ⟨hd2, hdn⟩ hcn hlogn
  have hd1 : 1 ≤ d n := by omega
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd1
  have hd_ge1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hlog_pos : 0 < Real.log (((d n : ℝ) / ε) * (n.choose (d n) : ℝ)) :=
    log_div_mul_choose_pos' hd1 hdn hε0 hε1
  have hlhs_nonneg : 0 ≤ expTestThreshold n (d n) ε := by
    rw [expTestThreshold_def]
    positivity
  have hlog_div_nonneg : 0 ≤ Real.log ((d n : ℝ) / ε) := by
    apply Real.log_nonneg
    rw [one_le_div hε0]
    exact le_trans hε1.le hd_ge1
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hrhs_nonneg :
      0 ≤ (d n : ℝ) ^ 2 * Real.log (n : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε) := by
    positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  have hlog_bd := log_div_mul_choose_le hd1 hdn hε0
  have hstep1 :
      expTestThreshold n (d n) ε ≤
        2 * Real.exp 1 *
          ((d n : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) +
            (d n : ℝ) * Real.log ((d n : ℝ) / ε) + 2 * (d n : ℝ)) := by
    rw [expTestThreshold_def]
    have hinner :
        (d n : ℝ) * (4 + 2 * Real.log (((d n : ℝ) / ε) * (n.choose (d n) : ℝ))) ≤
          2 * ((d n : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) +
            (d n : ℝ) * Real.log ((d n : ℝ) / ε) + 2 * (d n : ℝ)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le
    linarith
  have hratio_le : (n : ℝ) * Real.exp 1 / (d n : ℝ) ≤ Real.exp 1 / c := by
    rw [div_le_div_iff₀ hd_pos hc0]
    have := mul_le_mul_of_nonneg_right hcn (Real.exp_pos 1).le
    linarith
  have hlog_ratio :
      Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) ≤ max (Real.log (Real.exp 1 / c)) 0 := by
    have harg_pos : 0 < (n : ℝ) * Real.exp 1 / (d n : ℝ) := by positivity
    exact (Real.log_le_log harg_pos hratio_le).trans (le_max_left _ _)
  have hlog_d_div :
      Real.log ((d n : ℝ) / ε) ≤ (d n : ℝ) + Real.log (1 / ε) := by
    have hrew : (d n : ℝ) / ε = (d n : ℝ) * (1 / ε) := by ring
    rw [hrew, Real.log_mul hd_pos.ne' (one_div_pos.mpr hε0).ne']
    have hlog_le : Real.log (d n : ℝ) ≤ (d n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hd_pos]
    linarith
  have hd_le_sq : (d n : ℝ) ≤ (d n : ℝ) ^ 2 := by nlinarith
  have hquad :
      (d n : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) +
        (d n : ℝ) * Real.log ((d n : ℝ) / ε) + 2 * (d n : ℝ) ≤
        (max (Real.log (Real.exp 1 / c)) 0 + 3 + Real.log (1 / ε)) * (d n : ℝ) ^ 2 := by
    have h1 :
        (d n : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) ≤
          (d n : ℝ) ^ 2 * max (Real.log (Real.exp 1 / c)) 0 :=
      mul_le_mul_of_nonneg_left hlog_ratio (sq_nonneg _)
    have h2 :
        (d n : ℝ) * Real.log ((d n : ℝ) / ε) ≤
          (d n : ℝ) ^ 2 + (d n : ℝ) ^ 2 * Real.log (1 / ε) := by
      have ha : (d n : ℝ) * Real.log ((d n : ℝ) / ε) ≤
          (d n : ℝ) * ((d n : ℝ) + Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hlog_d_div hd_pos.le
      have hb : (d n : ℝ) * Real.log (1 / ε) ≤ (d n : ℝ) ^ 2 * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_right hd_le_sq hlog_inv_pos.le
      nlinarith
    nlinarith
  have hboundC : expTestThreshold n (d n) ε ≤ C * (d n : ℝ) ^ 2 := by
    calc
      expTestThreshold n (d n) ε
        ≤ 2 * Real.exp 1 *
            ((d n : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d n : ℝ)) +
              (d n : ℝ) * Real.log ((d n : ℝ) / ε) + 2 * (d n : ℝ)) := hstep1
      _ ≤ 2 * Real.exp 1 *
            ((max (Real.log (Real.exp 1 / c)) 0 + 3 + Real.log (1 / ε)) * (d n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = C * (d n : ℝ) ^ 2 := by
          dsimp [C]
          ring
  have hC_le : C ≤ δ * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hδ).mp hlogn
    linarith
  have hstep_final :
      C * (d n : ℝ) ^ 2 ≤ δ * ((d n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hC_le (sq_nonneg (d n : ℝ))
    linarith
  have hsecond_nonneg : 0 ≤ (d n : ℝ) * Real.log ((d n : ℝ) / ε) := by positivity
  calc
    expTestThreshold n (d n) ε ≤ C * (d n : ℝ) ^ 2 := hboundC
    _ ≤ δ * ((d n : ℝ) ^ 2 * Real.log (n : ℝ)) := hstep_final
    _ ≤ δ * ((d n : ℝ) ^ 2 * Real.log (n : ℝ) + (d n : ℝ) * Real.log ((d n : ℝ) / ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ.le

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- The $7 \times 7$ binary incidence matrix of the Fano plane is $1$-doubly disjunct. -/
theorem isDoublyDisjunctMatrix_incidenceMatrix_fanoBlocks :
    IsDoublyDisjunctMatrix (incidenceMatrix fanoBlocks) 1 := by
  change IsFoldDisjunctBlocks (matrixBlocks (incidenceMatrix fanoBlocks)) 1 2
  rw [matrixBlocks_incidenceMatrix, ← isFoldDisjunctDesign_image_iff fanoBlocks_injective]
  exact isDoublyDisjunctDesign_fanoPlane_one

/-- The $7 \times 7$ binary incidence matrix of the Fano plane is $2$-disjunct. -/
theorem isDisjunctMatrix_incidenceMatrix_fanoBlocks :
    IsDisjunctMatrix (incidenceMatrix fanoBlocks) 2 := by
  change IsFoldDisjunctBlocks (matrixBlocks (incidenceMatrix fanoBlocks)) 2 1
  rw [matrixBlocks_incidenceMatrix, ← isFoldDisjunctDesign_image_iff fanoBlocks_injective]
  exact isDisjunctDesign_fanoPlane_two

/-- **Concrete Deterministic Witness (Section II, Fano Plane):**
The exponential schedule matrix of the $7 \times 7$ Fano plane incidence matrix is a combinatorial
$(7, 7, 2)$-tropical code ($7$ tests, $7$ individuals, up to $d = 2$ infected individuals). -/
theorem isTropicalCode_fanoPlane_two :
    IsTropicalCode (expScheduleMatrix (incidenceMatrix fanoBlocks)) 2 :=
  isTropicalCode_expScheduleMatrix isDoublyDisjunctMatrix_incidenceMatrix_fanoBlocks

/-- **Concrete Method 1 Witness (Section III & Section V, Doubled Fano Plane):**
Applying vertex doubling and the exponential schedule to the $2$-disjunct $7 \times 7$ Fano plane
incidence matrix produces a combinatorial $(14, 7, 3)$-tropical code ($14$ tests, $7$ individuals,
up to $d = 3$ infected individuals). -/
theorem isTropicalCode_doubleFanoPlane_three :
    IsTropicalCode (expScheduleMatrix (doubleIncidenceMatrix (incidenceMatrix fanoBlocks))) 3 :=
  method1_isTropicalCode_of_isDisjunctMatrix isDisjunctMatrix_incidenceMatrix_fanoBlocks

/-- **Concrete Probabilistic Witness (Section IV-C, $n = 6$, $d = 2$, $\varepsilon = 1/2$):**
The hypotheses of the probabilistic performance theorem are jointly satisfied on the concrete
non-degenerate domain parameters $n = 6$ individuals, defect bound $d = 2$, and error tolerance
$\varepsilon = 1/2$, yielding an explicit test count $t$ for which
`constructedDoublyDisjunctPMF t 6 2 (1 / 2)` is a probability distribution and `expScheduleMatrix`
is a $(t, 6, 2, 1/2)$-tropical code. -/
theorem exists_intended_domain_probabilistic_witness :
    ∃ t : ℕ,
      (2 : ℕ) ≤ 2 ∧
      (2 : ℕ) ≤ 6 ∧
      (0 : ℝ) < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < 1 ∧
      directTestThreshold 6 2 (1 / 2) < (t : ℝ) ∧
      IsDoublyDisjunctRowDistribution 6 2 (t : ℝ)
        (2 + 2 * Real.log (((2 : ℝ) / (1 / 2 : ℝ)) * ((6 : ℕ).choose 2 : ℝ)))
        (constructedDoublyDisjunctPMF t 6 2 (1 / 2)) ∧
      IsProbabilityMeasure
        (iidMatrixMeasure t (constructedDoublyDisjunctPMF t 6 2 (1 / 2))) ∧
      IsProbTropicalCode
        (iidMatrixMeasure t (constructedDoublyDisjunctPMF t 6 2 (1 / 2)))
        expScheduleMatrix 2 (1 / 2) := by
  let t : ℕ := ⌈directTestThreshold 6 2 (1 / 2)⌉₊ + 1
  have hd2 : (2 : ℕ) ≤ 2 := le_rfl
  have hdn : (2 : ℕ) ≤ 6 := by decide
  have hε0 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have ht : directTestThreshold 6 2 (1 / 2) < (t : ℝ) := by
    dsimp [t]
    push_cast
    linarith [Nat.le_ceil (directTestThreshold 6 2 (1 / 2))]
  obtain ⟨hdd, hprob, hcode⟩ :=
    isProbTropicalCode_constructedDoublyDisjunctPMF_of_test_bound hd2 hdn hε0 hε1 ht
  exact ⟨t, hd2, hdn, hε0, hε1, ht, hdd, hprob, hcode⟩

end Papers.arxiv_2305_05112
