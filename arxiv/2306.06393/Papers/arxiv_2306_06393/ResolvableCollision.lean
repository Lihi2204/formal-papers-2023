module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilberto Berardinelli, Ramoni Adeogun, "On
   the required radio resources for ultra-reliable communication in highly interfered
   scenarios", arXiv:2306.06393 (v1), https://arxiv.org/abs/2306.06393, DOI:
   https://doi.org/10.1109/LCOMM.2023.3265265. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2306_06393.CollisionFree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Resource Dimensioning with Resolvable Collisions and Lambert W Analysis

This module formalizes Section IV ("Dimensioning with resolvable collisions") and Subsection IV-A
(Theorem IV.1 and Equations (9)–(17)) of Gilberto Berardinelli and Ramoni Adeogun, *On the required
radio resources for ultra-reliable communication in highly interfered scenarios*
(`arXiv:2306.06393v1`), using the canonical `Real.lambertW`, `Real.lambertWNeg`, and
`ProbabilityTheory.binomial` carriers under standard Lean axioms.

## Source correspondence

* Equation (9) (`main.tex:197-199`) -> `collisionCountPMF`, `collisionCountPMF_zero`,
  `collisionCountPMF_one`, `sum_collisionCountPMF`, `collisionCountPMF_nonneg`,
  `collisionCountPMF_eq_binomial_real_singleton`
* Equation (10) (`\label{eq:failureNc}`, `main.tex:203-208`) -> `failureProbNc`,
  `failureProbNc_eq_binomial_real_Iic`, `failureProbNc_zero`, `failureProbNc_eq_zero_of_le`,
  `failureProbNc_antitone`
* Theorem IV.1, Equation (11) (`\label{eq:secondproof0}`, `main.tex:212-221`) ->
  `continuousRequiredRU1`, `requiredRU1`, `requiredRU1_eq_floor`,
  `poissonFailureProb1_eq_iff_continuousRequiredRU1`, `exactRequiredRU1`,
  `tendsto_exactRequiredRU1_div_continuousRequiredRU1`, `lambertLinearizedSolution_branchPoint`
* Equation (12) (`\label{eq:secondproof}`, `main.tex:225-228`) -> `failureProb1`,
  `failureProb1Real`, `failureProbNc_one`
* Product-rule identity (`main.tex:229`) -> `hasDerivAt_noCollisionProb0Real_nru`,
  `deriv_mul_noCollisionProb0Real_nru`
* Equations (13)–(16) (`\label{eq:secondproof2}`, `\label{eq:secondproof3}`,
  `\label{eq:secondproof4}`, `main.tex:233-253`) -> `log_lambertW`, `log_neg_lambertWNeg`,
  `linearizedExponentialEq_iff_reciprocal`, `linearizedReciprocal_eq_iff_mul_exp`,
  `linearizedNru_from_reciprocal`
* Equation (17) (`\label{eq:secondproof4a}`, `main.tex:255-271`) -> `neg_div_exp_one_eq`,
  `branchPointConstantB`, `branchPointConstantB_spec`, `lambertLinearizedSolution_branchPoint`,
  `lambertW_pos_arg_witness`, `lambertW_pos_arg_not_two_valued`, `lambertW_neg_arg_branch_signs`
-/

public section

namespace Papers.arxiv_2306_06393

open Filter Set
open scoped Topology unitInterval

/-! ### Canonical Lambert W Helper Identities -/

/-- Branch-point identity $-1 / e = -e^{-1}$. -/
theorem neg_div_exp_one_eq : -1 / Real.exp 1 = -Real.exp (-1) := by
  rw [Real.exp_neg, neg_div, one_div]

/-- Logarithmic identity $\ln(-W_{-1}(x)) = \ln(-x) - W_{-1}(x)$ on $[-e^{-1}, 0)$. -/
theorem log_neg_lambertWNeg {x : ℝ} (hx_ge : -Real.exp (-1) ≤ x) (hx_lt : x < 0) :
    Real.log (-Real.lambertWNeg x) = Real.log (-x) - Real.lambertWNeg x := by
  have hw_neg : 0 < -Real.lambertWNeg x := by linarith [Real.lambertWNeg_le_neg_one hx_ge hx_lt]
  have heq : -x = (-Real.lambertWNeg x) * Real.exp (Real.lambertWNeg x) := by
    rw [neg_mul, Real.lambertWNeg_mul_exp hx_ge hx_lt]
  rw [heq, Real.log_mul hw_neg.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Logarithmic identity $\ln(W_0(x)) = \ln(x) - W_0(x)$ for $x > 0$. -/
theorem log_lambertW {x : ℝ} (hx : 0 < x) :
    Real.log (Real.lambertW x) = Real.log x - Real.lambertW x := by
  linarith [Real.lambertW_add_log_eq_log hx]

/-! ### Section IV: Binomial Collision Distribution and Resolvable-Collision Failure Probability -/

/-- Binomial collision probability mass function $P(N_{\mathrm{c}} = c)$. -/
noncomputable def collisionCountPMF (nru n : ℝ) (d c : ℕ) : ℝ :=
  (Nat.choose d c : ℝ) * (n / nru) ^ c * (1 - n / nru) ^ (d - c)

theorem collisionCountPMF_def (nru n : ℝ) (d c : ℕ) :
    collisionCountPMF nru n d c =
      (Nat.choose d c : ℝ) * (n / nru) ^ c * (1 - n / nru) ^ (d - c) := by rfl

/-- At $c = 0$ collisions, `collisionCountPMF` equals $(1 - n / N_{\mathrm{RU}})^d$. -/
@[simp, grind =]
theorem collisionCountPMF_zero (nru n : ℝ) (d : ℕ) :
    collisionCountPMF nru n d 0 = (1 - n / nru) ^ d := by simp [collisionCountPMF_def]

/-- At $c = 1$ collision, `collisionCountPMF` equals
$d (n / N_{\mathrm{RU}}) (1 - n / N_{\mathrm{RU}})^{d - 1}$. -/
theorem collisionCountPMF_one (nru n : ℝ) (d : ℕ) :
    collisionCountPMF nru n d 1 = (d : ℝ) * (n / nru) * (1 - n / nru) ^ (d - 1) := by
  simp [collisionCountPMF_def]

/-- The binomial collision probabilities $P(N_{\mathrm{c}} = c)$ sum to $1$ over $0 \le c \le d$. -/
theorem sum_collisionCountPMF (nru n : ℝ) (d : ℕ) :
    ∑ c ∈ Finset.range (d + 1), collisionCountPMF nru n d c = 1 := by
  have h := (add_pow (n / nru) (1 - n / nru) d).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [collisionCountPMF_def]; ring

/-- For $0 \le n \le N_{\mathrm{RU}}$ and $N_{\mathrm{RU}} > 0$, `collisionCountPMF` is
nonnegative. -/
theorem collisionCountPMF_nonneg {nru n : ℝ} (hn0 : 0 ≤ n) (hnnru : n ≤ nru) (hnru : 0 < nru)
    (d c : ℕ) : 0 ≤ collisionCountPMF nru n d c := by
  rw [collisionCountPMF_def]
  have h1 : 0 ≤ n / nru := div_nonneg hn0 hnru.le
  have h2 : 0 ≤ 1 - n / nru := sub_nonneg.mpr ((div_le_one hnru).mpr hnnru)
  positivity

/-- For $0 \le n \le N_{\mathrm{RU}}$ and $N_{\mathrm{RU}} > 0$, $P(N_{\mathrm{c}} = c)$ equals
the singleton mass of Mathlib's canonical `ProbabilityTheory.binomial` distribution. -/
theorem collisionCountPMF_eq_binomial_real_singleton {nru n : ℝ}
    (hn0 : 0 ≤ n) (hnnru : n ≤ nru) (hnru : 0 < nru) (d c : ℕ) :
    collisionCountPMF nru n d c =
      (ProbabilityTheory.binomial d
        ⟨n / nru, ⟨div_nonneg hn0 hnru.le, (div_le_one hnru).mpr hnnru⟩⟩).real {c} := by
  rw [collisionCountPMF_def, ProbabilityTheory.binomial_real_singleton]

/-- Transmission failure probability
$P_{f, N_{\mathrm{c}}^{\max}} = (1 - \sum_{c=0}^{N_{\mathrm{c}}^{\max}} P(N_{\mathrm{c}} = c))^n$
when the receiver resolves up to $N_{\mathrm{c}}^{\max}$ simultaneous collisions per repetition. -/
noncomputable def failureProbNc (nru : ℝ) (n d ncMax : ℕ) : ℝ :=
  (1 - ∑ c ∈ Finset.range (ncMax + 1), collisionCountPMF nru n d c) ^ n

theorem failureProbNc_def (nru : ℝ) (n d ncMax : ℕ) :
    failureProbNc nru n d ncMax =
      (1 - ∑ c ∈ Finset.range (ncMax + 1), collisionCountPMF nru n d c) ^ n := by rfl

/-- For $n \le N_{\mathrm{RU}}$ and $N_{\mathrm{RU}} > 0$, `failureProbNc` equals the $n$-th power
of the complementary CDF of `ProbabilityTheory.binomial`. -/
theorem failureProbNc_eq_binomial_real_Iic {nru : ℝ} {n d ncMax : ℕ}
    (hnnru : (n : ℝ) ≤ nru) (hnru : 0 < nru) :
    failureProbNc nru n d ncMax =
      (1 - (ProbabilityTheory.binomial d
        ⟨(n : ℝ) / nru,
          ⟨div_nonneg (Nat.cast_nonneg n) hnru.le, (div_le_one hnru).mpr hnnru⟩⟩).real
        (Set.Iic ncMax)) ^ n := by
  rw [failureProbNc_def]
  congr 2
  have hIic : Set.Iic ncMax = ⋃ c ∈ Finset.range (ncMax + 1), ({c} : Set ℕ) := by
    ext c
    simp
  rw [hIic, MeasureTheory.measureReal_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun c _ ↦
    collisionCountPMF_eq_binomial_real_singleton (Nat.cast_nonneg n) hnnru hnru d c

/-- For $N_{\mathrm{c}}^{\max} = 0$, `failureProbNc` reduces to `failureProb0`. -/
@[simp, grind =]
theorem failureProbNc_zero {nru : ℝ} (hnru : nru ≠ 0) (n d : ℕ) :
    failureProbNc nru n d 0 = failureProb0 nru n d := by
  rw [failureProbNc_def, Finset.sum_range_one, collisionCountPMF_zero, failureProb0_eq hnru]

/-- When $N_{\mathrm{c}}^{\max} \ge d$ and $n \ge 1$, the failure probability vanishes. -/
theorem failureProbNc_eq_zero_of_le {nru : ℝ} {n d ncMax : ℕ} (hn : 0 < n) (hd : d ≤ ncMax) :
    failureProbNc nru n d ncMax = 0 := by
  rw [failureProbNc_def]
  have hsum : ∑ c ∈ Finset.range (ncMax + 1), collisionCountPMF nru n d c = 1 := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)), sum_collisionCountPMF]
    intro c _ hc
    rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hc
    simp [collisionCountPMF_def, Nat.choose_eq_zero_of_lt hc]
  rw [hsum, sub_self, zero_pow hn.ne']

/-- Increasing $N_{\mathrm{c}}^{\max}$ monotonically decreases $P_{f, N_{\mathrm{c}}^{\max}}$. -/
theorem failureProbNc_antitone {nru : ℝ} {n d : ℕ} (hn : (n : ℝ) ≤ nru) (hnru : 0 < nru) :
    Antitone (fun ncMax ↦ failureProbNc nru n d ncMax) := by
  intro a b hab
  simp only [failureProbNc_eq_binomial_real_Iic hn hnru]
  set p : I := ⟨(n : ℝ) / nru, ⟨div_nonneg (Nat.cast_nonneg n) hnru.le, (div_le_one hnru).mpr hn⟩⟩
  have hmono := MeasureTheory.measureReal_mono (μ := ProbabilityTheory.binomial d p)
    (Set.Iic_subset_Iic.mpr hab)
  have hle1 : (ProbabilityTheory.binomial d p).real (Set.Iic b) ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

/-! ### Subsection IV-A: Single Resolvable Collision ($N_{\mathrm{c}}^{\max} = 1$) -/

/-- Transmission failure probability $P_{f,1}$ for $N_{\mathrm{c}}^{\max} = 1$ with natural
parameters $n$ and $d$. -/
noncomputable def failureProb1 (nru : ℝ) (n d : ℕ) : ℝ :=
  (1 - (1 - (n : ℝ) / nru) ^ d - (n : ℝ) * (d : ℝ) / nru * (1 - (n : ℝ) / nru) ^ (d - 1)) ^ n

theorem failureProb1_def (nru : ℝ) (n d : ℕ) :
    failureProb1 nru n d =
      (1 - (1 - (n : ℝ) / nru) ^ d -
        (n : ℝ) * (d : ℝ) / nru * (1 - (n : ℝ) / nru) ^ (d - 1)) ^ n := by rfl

/-- Real-parameter transmission failure probability $P_{f,1}$ for $N_{\mathrm{c}}^{\max} = 1$. -/
noncomputable def failureProb1Real (nru n d : ℝ) : ℝ :=
  (1 - (1 - n / nru) ^ d - n * d / nru * (1 - n / nru) ^ (d - 1)) ^ n

theorem failureProb1Real_def (nru n d : ℝ) :
    failureProb1Real nru n d =
      (1 - (1 - n / nru) ^ d - n * d / nru * (1 - n / nru) ^ (d - 1)) ^ n := by rfl

/-- For $N_{\mathrm{c}}^{\max} = 1$, `failureProbNc nru n d 1` equals `failureProb1 nru n d`. -/
@[simp, grind =]
theorem failureProbNc_one (nru : ℝ) (n d : ℕ) :
    failureProbNc nru n d 1 = failureProb1 nru n d := by
  rw [failureProbNc_def, Finset.sum_range_succ, Finset.sum_range_one, collisionCountPMF_zero,
    collisionCountPMF_one, failureProb1_def]; ring_nf

/-- Derivative of $f(N_{\mathrm{RU}}) = (1 - n / N_{\mathrm{RU}})^d$ at $N_{\mathrm{RU}} \ne 0$. -/
theorem hasDerivAt_noCollisionProb0Real_nru {n nru : ℝ} (hnru : nru ≠ 0) (d : ℕ) :
    HasDerivAt (fun x : ℝ ↦ (1 - n / x) ^ d)
      (n * (d : ℝ) / nru ^ 2 * (1 - n / nru) ^ (d - 1)) nru := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - n / x) (n / nru ^ 2) nru := by
    have hinv : HasDerivAt (fun x : ℝ ↦ n / x) (n * -(nru ^ 2)⁻¹) nru := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hnru).const_mul n
    exact (hinv.const_sub 1).congr_deriv (by ring)
  exact (h1.pow d).congr_deriv (by ring)

/-- Product-rule identity
$[N_{\mathrm{RU}} f(N_{\mathrm{RU}})]' = (1 - n / N_{\mathrm{RU}})^d
  + (n d / N_{\mathrm{RU}}) (1 - n / N_{\mathrm{RU}})^{d - 1}$. -/
theorem deriv_mul_noCollisionProb0Real_nru {n nru : ℝ} (hnru : nru ≠ 0) (d : ℕ) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - n / x) ^ d)
      ((1 - n / nru) ^ d + n * (d : ℝ) / nru * (1 - n / nru) ^ (d - 1)) nru := by
  refine ((hasDerivAt_id nru).mul (hasDerivAt_noCollisionProb0Real_nru (n := n) hnru d)).congr_deriv
    ?_
  dsimp [id]; field_simp [hnru]

/-- Continuous required resource units
$N_{\mathrm{RU}} = -n d / (W_{-1}(((P_f^{(\mathrm{T})})^{1/n} - 1) / e) + 1)$. -/
noncomputable def continuousRequiredRU1 (pf n d : ℝ) : ℝ :=
  -(n * d / (Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1))

theorem continuousRequiredRU1_def (pf n d : ℝ) :
    continuousRequiredRU1 pf n d =
      -(n * d / (Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1)) := by rfl

/-- Integer required resource units
$N_{\mathrm{RU}} = -\lceil n d / (W_{-1}(((P_f^{(\mathrm{T})})^{1/n} - 1) / e) + 1) \rceil$. -/
noncomputable def requiredRU1 (pf n d : ℝ) : ℤ :=
  -⌈n * d / (Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1)⌉

theorem requiredRU1_def (pf n d : ℝ) :
    requiredRU1 pf n d =
      -⌈n * d / (Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1)⌉ := by rfl

/-- Pulling the minus sign out of the ceiling yields the floor of
`continuousRequiredRU1 pf n d`. -/
theorem requiredRU1_eq_floor (pf n d : ℝ) :
    requiredRU1 pf n d = ⌊continuousRequiredRU1 pf n d⌋ := by
  rw [requiredRU1_def, continuousRequiredRU1_def, Int.floor_neg]

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $n > 0$,
$((P_f^{(\mathrm{T})})^{1/n} - 1) / e \in (-e^{-1}, 0)$. -/
theorem arg_lambertWNeg_mem_Ioo {pf n : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    (pf ^ (1 / n) - 1) / Real.exp 1 ∈ Ioo (-Real.exp (-1)) 0 := by
  have hy0 : 0 < pf ^ (1 / n) := Real.rpow_pos_of_pos hpf0 _
  have hy1 : pf ^ (1 / n) < 1 := Real.rpow_lt_one hpf0.le hpf1 (one_div_pos.mpr hn)
  rw [← neg_div_exp_one_eq]
  exact ⟨div_lt_div_of_pos_right (by linarith) (Real.exp_pos 1),
    div_neg_of_neg_of_pos (by linarith) (Real.exp_pos 1)⟩

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $n > 0$, and $d > 0$, `continuousRequiredRU1 pf n d` is
strictly positive. -/
theorem continuousRequiredRU1_pos {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    0 < continuousRequiredRU1 pf n d := by
  have hz := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  have hw : Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1 < 0 := by
    linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  rw [continuousRequiredRU1_def, neg_pos]
  exact div_neg_of_pos_of_neg (mul_pos hn hd) hw

/-- Asymptotic single-repetition success probability $(1 + \lambda) e^{-\lambda}$. -/
noncomputable def poissonSuccessProb1 (lam : ℝ) : ℝ :=
  (1 + lam) * Real.exp (-lam)

theorem poissonSuccessProb1_def (lam : ℝ) :
    poissonSuccessProb1 lam = (1 + lam) * Real.exp (-lam) := by rfl

/-- Asymptotic $n$-repetition failure probability $(1 - (1 + \lambda) e^{-\lambda})^n$. -/
noncomputable def poissonFailureProb1 (lam n : ℝ) : ℝ :=
  (1 - poissonSuccessProb1 lam) ^ n

theorem poissonFailureProb1_def (lam n : ℝ) :
    poissonFailureProb1 lam n = (1 - poissonSuccessProb1 lam) ^ n := by rfl

private lemma poissonSuccessProb1_lt_one {lam : ℝ} (hlam : 0 < lam) :
    poissonSuccessProb1 lam < 1 := by
  rw [poissonSuccessProb1_def, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos lam)]
  have h2 : 1 + lam + lam ^ 2 / 2 ≤ Real.exp lam := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hlam.le 3
  nlinarith [sq_pos_of_pos hlam]

/-- For $n > 0$, $\lambda \mapsto (1 - (1 + \lambda) e^{-\lambda})^n$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_poissonFailureProb1 {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun lam ↦ poissonFailureProb1 lam n) (Ioi 0) := by
  have hderiv : ∀ lam : ℝ, HasDerivAt poissonSuccessProb1 (-lam * Real.exp (-lam)) lam := fun lam ↦
    (((hasDerivAt_id lam).const_add 1).mul (hasDerivAt_neg lam).exp).congr_deriv
      (by dsimp [id]; ring)
  have hanti : StrictAntiOn poissonSuccessProb1 (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioi, mem_Ioi] at hx; rw [(hderiv x).deriv]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (Real.exp_pos (-x))
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  exact Real.rpow_lt_rpow (sub_pos.mpr (poissonSuccessProb1_lt_one hx)).le
    (sub_lt_sub_left (hanti hx hy hxy) 1) hn

/-- As $d \to \infty$ with $\lambda = n d / N_{\mathrm{RU}}$ fixed,
$P_{f, 1}(n d / \lambda, n, d) \to (1 - (1 + \lambda) e^{-\lambda})^n$. -/
theorem tendsto_failureProb1_poisson (lam : ℝ) (n : ℕ) :
    Tendsto (fun d : ℕ ↦ failureProb1 ((n : ℝ) * (d : ℝ) / lam) n d) atTop
      (𝓝 ((1 - (1 + lam) * Real.exp (-lam)) ^ n)) := by
  by_cases hn : n = 0
  · subst hn; simp [failureProb1_def]
  by_cases hlam : lam = 0
  · subst hlam; simp [failureProb1_def]
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_exp : Tendsto (fun d : ℕ ↦ (1 + (-lam) / (d : ℝ)) ^ d) atTop (𝓝 (Real.exp (-lam))) :=
    Real.tendsto_one_add_div_pow_exp (-lam)
  have h_base : Tendsto (fun d : ℕ ↦ 1 + (-lam) / (d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h_exp_sub1 : Tendsto (fun d : ℕ ↦ (1 + (-lam) / (d : ℝ)) ^ (d - 1)) atTop
      (𝓝 (Real.exp (-lam))) := by
    have h_div := h_exp.div h_base one_ne_zero
    rw [div_one] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_ge_atTop 1, h_base.eventually_ne one_ne_zero] with d hd1 h_ne
    dsimp only [Pi.div_apply]
    have hpow : (1 + (-lam) / (d : ℝ)) ^ d =
        (1 + (-lam) / (d : ℝ)) ^ (d - 1) * (1 + (-lam) / (d : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [hpow, mul_div_cancel_right₀ _ h_ne]
  have h_sum := (((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp).sub
    ((tendsto_const_nhds (x := lam)).mul h_exp_sub1)).pow n
  have h_lim : (1 - Real.exp (-lam) - lam * Real.exp (-lam)) ^ n =
      (1 - (1 + lam) * Real.exp (-lam)) ^ n := by ring
  rw [← h_lim]
  refine h_sum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [failureProb1_def]
  have hr1 : (n : ℝ) / ((n : ℝ) * (d : ℝ) / lam) = lam / (d : ℝ) := by
    field_simp [hn_cast, hd_cast, hlam]
  have hr2 : (n : ℝ) * (d : ℝ) / ((n : ℝ) * (d : ℝ) / lam) = lam := by
    field_simp [hn_cast, hd_cast, hlam]
  rw [hr1, hr2]; ring_nf

/-- Solving $(1 - (1 + \lambda) e^{-\lambda})^n = P_f^{(\mathrm{T})}$ for $N_{\mathrm{RU}} > 0$
with $\lambda = n d / N_{\mathrm{RU}}$ yields `continuousRequiredRU1`. -/
theorem poissonFailureProb1_eq_iff_continuousRequiredRU1 {pf n d nru : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) (hnru : 0 < nru) :
    poissonFailureProb1 (n * d / nru) n = pf ↔ nru = continuousRequiredRU1 pf n d := by
  set lam := n * d / nru
  have hlam : 0 < lam := div_pos (mul_pos hn hd) hnru
  have hz := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  have h_rpow : (1 - poissonSuccessProb1 lam) ^ n = pf ↔
      1 - poissonSuccessProb1 lam = pf ^ (1 / n) := by
    have hbase : 0 < 1 - poissonSuccessProb1 lam := sub_pos.mpr (poissonSuccessProb1_lt_one hlam)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, ← Real.rpow_mul hbase.le, mul_one_div_cancel hn.ne', Real.rpow_one]
    · rw [h, ← Real.rpow_mul hpf0.le, one_div_mul_cancel hn.ne', Real.rpow_one]
  have h_lambert : 1 - poissonSuccessProb1 lam = pf ^ (1 / n) ↔
      Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) = -(1 + lam) := by
    rw [Real.lambertWNeg_eq_iff hz.1.le hz.2 (by linarith), poissonSuccessProb1_def]
    have hexp : Real.exp (-(1 + lam)) = Real.exp (-lam) / Real.exp 1 := by
      rw [neg_add, Real.exp_add, Real.exp_neg, div_eq_mul_inv, mul_comm]
    rw [hexp, ← mul_div_assoc, div_left_inj₀ (Real.exp_pos 1).ne']
    constructor <;> intro h <;> linarith
  rw [poissonFailureProb1_def, h_rpow, h_lambert, continuousRequiredRU1_def]
  have hw_ne : Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1 ≠ 0 := by
    linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  dsimp only [lam]
  constructor <;> intro h
  · have h2 : n * d = -(Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1) + 1) * nru :=
      (div_eq_iff hnru.ne').mp (by linarith)
    symm; rw [neg_eq_iff_eq_neg, div_eq_iff hw_ne]; linarith
  · rw [h]; field_simp [hw_ne, (mul_pos hn hd).ne']; ring

/-! ### Finite-$d$ Exact Solution and Asymptotic Convergence -/

/-- For $d \ge 2$ and $x \ne 0$, the derivative of
$S(x) = (1 - n / x)^d + (n d / x) (1 - n / x)^{d - 1}$ is
$(n^2 d (d - 1) / x^3) (1 - n / x)^{d - 2}$. -/
theorem hasDerivAt_successProb1 {n x : ℝ} (hx : x ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    HasDerivAt
      (fun y : ℝ ↦ (1 - n / y) ^ d + n * (d : ℝ) / y * (1 - n / y) ^ (d - 1))
      (n ^ 2 * (d : ℝ) * ((d : ℝ) - 1) / x ^ 3 * (1 - n / x) ^ (d - 2)) x := by
  have hd1 : 1 ≤ d := by omega
  have h1 := hasDerivAt_noCollisionProb0Real_nru (n := n) hx d
  have hinv : HasDerivAt (fun y : ℝ ↦ n * (d : ℝ) / y) (-(n * (d : ℝ) / x ^ 2)) x := by
    have h : HasDerivAt (fun y : ℝ ↦ n * (d : ℝ) / y) (n * (d : ℝ) * -(x ^ 2)⁻¹) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul (n * (d : ℝ))
    exact h.congr_deriv (by ring)
  have hpow : HasDerivAt (fun y : ℝ ↦ (1 - n / y) ^ (d - 1))
      (n * ((d : ℝ) - 1) / x ^ 2 * (1 - n / x) ^ (d - 2)) x := by
    have h := hasDerivAt_noCollisionProb0Real_nru (n := n) hx (d - 1)
    rwa [Nat.cast_sub hd1, Nat.cast_one] at h
  exact (h1.add (hinv.mul hpow)).congr_deriv (by ring)

private lemma successProb1_lt_one {n x : ℝ} {d : ℕ} (hn : 0 < n) (hx : n < x) (hd : 2 ≤ d) :
    (1 - n / x) ^ d + n * (d : ℝ) / x * (1 - n / x) ^ (d - 1) < 1 := by
  have hx0 : 0 < x := lt_trans hn hx
  have hsub : Finset.range 2 ⊆ (Finset.range (d + 1)).erase 2 := fun c hc ↦
    Finset.mem_erase.mpr ⟨by rw [Finset.mem_range] at hc; omega,
      Finset.mem_range.mpr (by rw [Finset.mem_range] at hc; omega)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦
    collisionCountPMF_nonneg hn.le hx.le hx0 d c
  have hsplit : ∑ c ∈ (Finset.range (d + 1)).erase 2, collisionCountPMF x n d c +
      collisionCountPMF x n d 2 = 1 := by
    rw [← sum_collisionCountPMF x n d, Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega))]
  have hpos2 : 0 < collisionCountPMF x n d 2 := by
    rw [collisionCountPMF_def]
    have hch : (0 : ℝ) < (Nat.choose d 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
    have h1 : 0 < n / x := div_pos hn hx0
    have h2 : 0 < 1 - n / x := sub_pos.mpr ((div_lt_one hx0).mpr hx)
    positivity
  have h01 : ∑ c ∈ Finset.range 2, collisionCountPMF x n d c =
      (1 - n / x) ^ d + n * (d : ℝ) / x * (1 - n / x) ^ (d - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, collisionCountPMF_zero,
      collisionCountPMF_one]; ring
  linarith

/-- For $n \ge 1$ and $d \ge 2$, $N_{\mathrm{RU}} \mapsto P_{f, 1}(N_{\mathrm{RU}}, n, d)$ is
strictly decreasing on $(n, \infty)$. -/
theorem strictAntiOn_failureProb1 {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) :
    StrictAntiOn (fun nru : ℝ ↦ failureProb1 nru n d) (Ioi (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S : ℝ → ℝ := fun y ↦
    (1 - (n : ℝ) / y) ^ d + (n : ℝ) * (d : ℝ) / y * (1 - (n : ℝ) / y) ^ (d - 1)
  have hS_mono : StrictMonoOn S (Ioi (n : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (n : ℝ))
      (fun x hx ↦ (hasDerivAt_successProb1 (n := (n : ℝ)) (lt_trans hnR hx).ne' hd)
        |>.continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioi, mem_Ioi] at hx
        have hx0 : 0 < x := lt_trans hnR hx
        rw [(hasDerivAt_successProb1 (n := (n : ℝ)) hx0.ne' hd).deriv]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have h1x : 0 < 1 - (n : ℝ) / x := sub_pos.mpr ((div_lt_one hx0).mpr hx)
        positivity
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy; dsimp only
  have hfx : failureProb1 x n d = (1 - S x) ^ n := by rw [failureProb1_def]; ring
  have hfy : failureProb1 y n d = (1 - S y) ^ n := by rw [failureProb1_def]; ring
  rw [hfx, hfy]
  exact pow_lt_pow_left₀ (sub_lt_sub_left (hS_mono hx hy hxy) 1)
    (sub_nonneg.mpr (successProb1_lt_one hnR hy hd).le) hn.ne'

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $n \ge 1$, and $d \ge 2$, the finite-$d$ equation
$P_{f, 1}(N_{\mathrm{RU}}, n, d) = P_f^{(\mathrm{T})}$ admits a unique real solution
$N_{\mathrm{RU}} > n$. -/
theorem existsUnique_failureProb1_eq {pf : ℝ} {n d : ℕ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 2 ≤ d) :
    ∃! nru : ℝ, (n : ℝ) < nru ∧ failureProb1 nru n d = pf := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_at_n : failureProb1 (n : ℝ) n d = 1 := by
    rw [failureProb1_def, div_self hnR.ne', sub_self,
      zero_pow (by omega : d ≠ 0), zero_pow (by omega : d - 1 ≠ 0)]; simp
  have h_tendsto : Tendsto (fun x : ℝ ↦ failureProb1 x n d) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ 1 - (n : ℝ) / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
    have hdiv2 : Tendsto (fun x : ℝ ↦ (n : ℝ) * (d : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [failureProb1_def, zero_pow hn.ne'] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hbase.pow d)).sub
        (hdiv2.mul (hbase.pow (d - 1)))).pow n
  obtain ⟨b, hb_gt, hb_lt⟩ :=
    ((eventually_gt_atTop (n : ℝ)).and (h_tendsto.eventually (Iio_mem_nhds hpf0))).exists
  have hcont : ContinuousOn (fun x : ℝ ↦ failureProb1 x n d) (Icc (n : ℝ) b) := by
    have hne : ∀ x ∈ Icc (n : ℝ) b, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hnR hx.1).ne'
    have h1 : ContinuousOn (fun x : ℝ ↦ 1 - (n : ℝ) / x) (Icc (n : ℝ) b) :=
      continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)
    have h2 : ContinuousOn (fun x : ℝ ↦ (n : ℝ) * (d : ℝ) / x) (Icc (n : ℝ) b) :=
      continuousOn_const.div continuousOn_id hne
    exact (((continuousOn_const.sub (h1.pow d)).sub (h2.mul (h1.pow (d - 1)))).pow n).congr
      fun x _ ↦ (failureProb1_def x n d).symm
  obtain ⟨nru, hnru_mem, hnru_eq⟩ :=
    intermediate_value_Icc' hb_gt.le hcont ⟨hb_lt.le, h_at_n ▸ hpf1.le⟩
  dsimp only at hnru_eq
  have hnru_gt : (n : ℝ) < nru := lt_of_le_of_ne hnru_mem.1 fun h ↦ by
    rw [← h, h_at_n] at hnru_eq; linarith
  exact ⟨nru, ⟨hnru_gt, hnru_eq⟩, fun y ⟨hy_gt, hy_eq⟩ ↦
    (strictAntiOn_failureProb1 hn hd).injOn hy_gt hnru_gt (hy_eq.trans hnru_eq.symm)⟩

/-- Unique exact finite-$d$ solution $N_{\mathrm{RU}} > n$ of
$P_{f, 1}(N_{\mathrm{RU}}, n, d) = P_f^{(\mathrm{T})}$ for $P_f^{(\mathrm{T})} \in (0, 1)$,
$n \ge 1$, $d \ge 2$ (and $0$ otherwise). -/
noncomputable def exactRequiredRU1 (pf : ℝ) (n d : ℕ) : ℝ := by
  classical
  exact if h : pf ∈ Ioo (0 : ℝ) 1 ∧ 0 < n ∧ 2 ≤ d then
    Classical.choose (existsUnique_failureProb1_eq h.1.1 h.1.2 h.2.1 h.2.2).exists
  else 0

/-- Specification of `exactRequiredRU1 pf n d`: $N_{\mathrm{RU}} > n$ and
$P_{f, 1}(N_{\mathrm{RU}}, n, d) = P_f^{(\mathrm{T})}$. -/
theorem exactRequiredRU1_spec {pf : ℝ} {n d : ℕ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 2 ≤ d) :
    (n : ℝ) < exactRequiredRU1 pf n d ∧ failureProb1 (exactRequiredRU1 pf n d) n d = pf := by
  have h : pf ∈ Ioo (0 : ℝ) 1 ∧ 0 < n ∧ 2 ≤ d := ⟨⟨hpf0, hpf1⟩, hn, hd⟩
  have heq : exactRequiredRU1 pf n d =
      Classical.choose (existsUnique_failureProb1_eq h.1.1 h.1.2 h.2.1 h.2.2).exists := by
    classical
    simp [exactRequiredRU1, h]
  rw [heq]
  exact Classical.choose_spec (existsUnique_failureProb1_eq h.1.1 h.1.2 h.2.1 h.2.2).exists

/-- As $d \to \infty$, `exactRequiredRU1 pf n d / continuousRequiredRU1 pf n d` converges to $1$. -/
theorem tendsto_exactRequiredRU1_div_continuousRequiredRU1 {pf : ℝ} {n : ℕ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    Tendsto (fun d : ℕ ↦ exactRequiredRU1 pf n d / continuousRequiredRU1 pf (n : ℝ) (d : ℝ))
      atTop (𝓝 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hnR
  set lamStar := -(Real.lambertWNeg ((pf ^ (1 / (n : ℝ)) - 1) / Real.exp 1) + 1)
  have hlamStar_pos : 0 < lamStar := by linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  have hcont_eq : ∀ d : ℕ, continuousRequiredRU1 pf (n : ℝ) (d : ℝ) =
      (n : ℝ) * (d : ℝ) / lamStar := fun d ↦ by
    rw [continuousRequiredRU1_def]; dsimp only [lamStar]; rw [div_neg]
  have hpf_star : poissonFailureProb1 lamStar (n : ℝ) = pf := by
    have h1 := (poissonFailureProb1_eq_iff_continuousRequiredRU1
      hpf0 hpf1 hnR one_pos (continuousRequiredRU1_pos hpf0 hpf1 hnR one_pos)).mpr rfl
    have hdiv : (n : ℝ) * 1 / continuousRequiredRU1 pf (n : ℝ) 1 = lamStar := by
      have hru := hcont_eq 1; rw [Nat.cast_one] at hru
      rw [hru, div_div_cancel₀ (mul_pos hnR one_pos).ne']
    exact hdiv ▸ h1
  have hpf_nat : ∀ lam : ℝ,
      (1 - (1 + lam) * Real.exp (-lam)) ^ n = poissonFailureProb1 lam (n : ℝ) := fun lam ↦ by
    rw [poissonFailureProb1_def, poissonSuccessProb1_def, Real.rpow_natCast]
  have hratio : ∀ (c : ℝ), 0 < c → ∀ d : ℕ, 0 < d →
      ((n : ℝ) * (d : ℝ) / (lamStar / c)) / continuousRequiredRU1 pf (n : ℝ) (d : ℝ) = c := by
    intro c hc d hd; rw [hcont_eq d]
    field_simp [(mul_pos hnR (Nat.cast_pos.mpr hd)).ne', hlamStar_pos.ne', hc.ne']
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set a' := max a (1 / 2)
    have ha'0 : 0 < a' := lt_of_lt_of_le (by norm_num) (le_max_right a (1 / 2))
    have hlam_gt : lamStar < lamStar / a' := by
      rw [lt_div_iff₀ ha'0]; nlinarith [max_lt ha (by norm_num : (1 : ℝ) / 2 < 1)]
    have hpf_lt : pf < poissonFailureProb1 (lamStar / a') (n : ℝ) :=
      hpf_star ▸ strictMonoOn_poissonFailureProb1 hnR hlamStar_pos
        (lt_trans hlamStar_pos hlam_gt) hlam_gt
    have ht := tendsto_failureProb1_poisson (lamStar / a') n; rw [hpf_nat] at ht
    filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop ⌈lamStar / a'⌉₊,
      ht.eventually (Ioi_mem_nhds hpf_lt)] with d hd2 hd_lam h_lt
    have hd_gt : lamStar / a' < (d : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hd_lam)
    have hspec := exactRequiredRU1_spec hpf0 hpf1 hn hd2
    have hx_gt : (n : ℝ) < (n : ℝ) * (d : ℝ) / (lamStar / a') := by
      rw [lt_div_iff₀ (lt_trans hlamStar_pos hlam_gt)]; nlinarith
    have h_ex_gt : (n : ℝ) * (d : ℝ) / (lamStar / a') < exactRequiredRU1 pf n d := by
      by_contra! hle
      linarith [(strictAntiOn_failureProb1 hn hd2).antitoneOn hspec.1 hx_gt hle, hspec.2]
    have hcont_pos :=
      continuousRequiredRU1_pos hpf0 hpf1 hnR (Nat.cast_pos.mpr (by omega : 0 < d))
    calc a ≤ a' := le_max_left a (1 / 2)
      _ = ((n : ℝ) * (d : ℝ) / (lamStar / a')) / continuousRequiredRU1 pf (n : ℝ) (d : ℝ) :=
        (hratio a' ha'0 d (by omega)).symm
      _ < exactRequiredRU1 pf n d / continuousRequiredRU1 pf (n : ℝ) (d : ℝ) :=
        div_lt_div_of_pos_right h_ex_gt hcont_pos
  · have hb0 : 0 < b := lt_trans zero_lt_one hb
    have hlam_pos : 0 < lamStar / b := div_pos hlamStar_pos hb0
    have hlam_lt : lamStar / b < lamStar := by rw [div_lt_iff₀ hb0]; nlinarith
    have hpf_gt : poissonFailureProb1 (lamStar / b) (n : ℝ) < pf :=
      hpf_star ▸ strictMonoOn_poissonFailureProb1 hnR hlam_pos hlamStar_pos hlam_lt
    have ht := tendsto_failureProb1_poisson (lamStar / b) n; rw [hpf_nat] at ht
    filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop ⌈lamStar / b⌉₊,
      ht.eventually (Iio_mem_nhds hpf_gt)] with d hd2 hd_lam h_lt
    have hd_gt : lamStar / b < (d : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hd_lam)
    have hspec := exactRequiredRU1_spec hpf0 hpf1 hn hd2
    have hx_gt : (n : ℝ) < (n : ℝ) * (d : ℝ) / (lamStar / b) := by
      rw [lt_div_iff₀ hlam_pos]; nlinarith
    have h_ex_lt : exactRequiredRU1 pf n d < (n : ℝ) * (d : ℝ) / (lamStar / b) := by
      by_contra! hle
      linarith [(strictAntiOn_failureProb1 hn hd2).antitoneOn hx_gt hspec.1 hle, hspec.2]
    have hcont_pos :=
      continuousRequiredRU1_pos hpf0 hpf1 hnR (Nat.cast_pos.mpr (by omega : 0 < d))
    calc exactRequiredRU1 pf n d / continuousRequiredRU1 pf (n : ℝ) (d : ℝ)
      _ < ((n : ℝ) * (d : ℝ) / (lamStar / b)) / continuousRequiredRU1 pf (n : ℝ) (d : ℝ) :=
        div_lt_div_of_pos_right h_ex_lt hcont_pos
      _ = b := hratio b hb0 d (by omega)

/-! ### Linearized ODE, Lambert W Branch-Point Derivation, and Branch-Sign Erratum -/

/-- Reformulating $N_{\mathrm{RU}} e^{-n d / N_{\mathrm{RU}}} = a N_{\mathrm{RU}} + b$ via
$w = 1 / N_{\mathrm{RU}}$ gives $e^{-n d w} - b w - a = 0$. -/
theorem linearizedExponentialEq_iff_reciprocal {nru n d a b : ℝ} (hnru : nru ≠ 0) :
    nru * Real.exp (-(n * d / nru)) = a * nru + b ↔
      Real.exp (-(n * d * (1 / nru))) - b * (1 / nru) - a = 0 := by
  have harg : -(n * d / nru) = -(n * d * (1 / nru)) := by ring
  rw [harg]
  set E := Real.exp (-(n * d * (1 / nru)))
  constructor <;> intro h
  · have h1 := congrArg (· / nru) h
    rw [mul_div_cancel_left₀ _ hnru, add_div, mul_div_cancel_right₀ _ hnru] at h1
    linarith [show b * (1 / nru) = b / nru by ring]
  · rw [show E = a + b * (1 / nru) by linarith]; field_simp [hnru]

/-- For $n d \ne 0$ and $b \ne 0$, $e^{-n d w} - b w - a = 0$ iff
$W = n d (b w + a) / b$ satisfies $W e^W = n d e^{a n d / b} / b$. -/
theorem linearizedReciprocal_eq_iff_mul_exp {n d a b w : ℝ}
    (hnd : n * d ≠ 0) (hb : b ≠ 0) :
    Real.exp (-(n * d * w)) - b * w - a = 0 ↔
      (n * d * (b * w + a) / b) * Real.exp (n * d * (b * w + a) / b) =
        n * d * Real.exp (a * n * d / b) / b := by
  have hsplit : Real.exp (n * d * (b * w + a) / b) =
      Real.exp (n * d * w) * Real.exp (a * n * d / b) := by
    rw [← Real.exp_add]; congr 1; field_simp [hb]
  rw [hsplit]
  have he1 : Real.exp (a * n * d / b) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (n * d * w) ≠ 0 := (Real.exp_pos _).ne'
  constructor <;> intro h
  · rw [show b * w + a = Real.exp (-(n * d * w)) by linarith, Real.exp_neg]; field_simp [hb, he2]
  · have h1 : (b * w + a) * Real.exp (n * d * w) = 1 := by
      have h2 : n * d * ((b * w + a) * Real.exp (n * d * w)) * Real.exp (a * n * d / b) / b =
          n * d * 1 * Real.exp (a * n * d / b) / b := by linear_combination h
      exact (mul_right_inj' hnd).mp ((mul_left_inj' he1).mp ((div_left_inj₀ hb).mp h2))
    have hbw : b * w + a = Real.exp (-(n * d * w)) := by
      rw [Real.exp_neg, ← one_div, eq_div_iff he2]; exact h1
    linarith

/-- Expressing $N_{\mathrm{RU}} = 1 / w$ from $w = -(a n d - b W) / (n d b)$ gives
$N_{\mathrm{RU}} = -n d b / (a n d - b W)$. -/
theorem linearizedNru_from_reciprocal (n d a b W : ℝ) :
    1 / (-(a * n * d - b * W) / (n * d * b)) = -(n * d * b / (a * n * d - b * W)) := by
  rw [neg_div, div_neg, one_div_div]

/-- Integration constant $b = n d a / W_{-1}(-a / e)$ selected at the branch point $x = -1 / e$. -/
noncomputable def branchPointConstantB (n d a : ℝ) : ℝ :=
  n * d * a / Real.lambertWNeg (-a / Real.exp 1)

theorem branchPointConstantB_def (n d a : ℝ) :
    branchPointConstantB n d a = n * d * a / Real.lambertWNeg (-a / Real.exp 1) := by rfl

/-- For $a \in (0, 1)$ and $n d \ne 0$, $b = n d a / W_{-1}(-a / e)$ satisfies
$q e^{a q} + 1 / e = 0$ for $q = n d / b$. -/
theorem branchPointConstantB_spec {n d a : ℝ}
    (hnd : n * d ≠ 0) (ha0 : 0 < a) (ha1 : a < 1) :
    (n * d / branchPointConstantB n d a) *
        Real.exp (a * (n * d / branchPointConstantB n d a)) + 1 / Real.exp 1 = 0 := by
  rw [branchPointConstantB_def]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hz_ge : -Real.exp (-1) ≤ -a / Real.exp 1 := by
    rw [← neg_div_exp_one_eq]; exact div_le_div_of_nonneg_right (by linarith) hexp.le
  have hmul := Real.lambertWNeg_mul_exp hz_ge (div_neg_of_neg_of_pos (by linarith) hexp)
  set w := Real.lambertWNeg (-a / Real.exp 1)
  have hq : n * d / (n * d * a / w) = w / a := by
    rw [div_div_eq_mul_div, mul_div_mul_left _ _ hnd]
  rw [hq, mul_div_cancel₀ _ ha0.ne', show w / a * Real.exp w = w * Real.exp w / a by ring, hmul]
  field_simp [ha0.ne', hexp.ne']; ring

/-- Substituting $W = -1$ and $b = n d a / W_{-1}(-a / e)$ with
$a = 1 - (P_f^{(\mathrm{T})})^{1/n}$ into $-n d b / (a n d - b W)$ yields
`continuousRequiredRU1 pf n d`. -/
theorem lambertLinearizedSolution_branchPoint {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    -(n * d * branchPointConstantB n d (1 - pf ^ (1 / n)) /
        ((1 - pf ^ (1 / n)) * n * d -
          branchPointConstantB n d (1 - pf ^ (1 / n)) * (-1))) =
      continuousRequiredRU1 pf n d := by
  rw [branchPointConstantB_def, continuousRequiredRU1_def]
  have ha_ne : 1 - pf ^ (1 / n) ≠ 0 := by
    linarith [Real.rpow_lt_one hpf0.le hpf1 (one_div_pos.mpr hn)]
  rw [show -(1 - pf ^ (1 / n)) / Real.exp 1 = (pf ^ (1 / n) - 1) / Real.exp 1 by ring]
  have hz := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  set w := Real.lambertWNeg ((pf ^ (1 / n) - 1) / Real.exp 1)
  have hw_lt : w < -1 := Real.lambertWNeg_lt_neg_one hz.1 hz.2
  field_simp [ha_ne, (mul_pos hn hd).ne', show w ≠ 0 by linarith, show w + 1 ≠ 0 by linarith]
  ring

/-- Non-vacuity witness: $P_f^{(\mathrm{T})} = 1/2$, $n = 1$, $d = 1$ satisfy all standing
hypotheses with $a = 1 - (P_f^{(\mathrm{T})})^{1/n} = 1/2 > 0$. -/
theorem lambertW_pos_arg_witness :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < 1 - (1 / 2 : ℝ) ^ (1 / (1 : ℝ)) := by
  norm_num

/-- For $a > 0$, $a / e \notin [-e^{-1}, 0)$ and $w e^w = a / e$ has the unique real solution
$w = W_0(a / e)$. -/
theorem lambertW_pos_arg_not_two_valued {a : ℝ} (ha : 0 < a) :
    a / Real.exp 1 ∉ Ico (-Real.exp (-1)) 0 ∧
      ∀ w : ℝ, w * Real.exp w = a / Real.exp 1 ↔ w = Real.lambertW (a / Real.exp 1) := by
  have hpos : 0 < a / Real.exp 1 := div_pos ha (Real.exp_pos 1)
  exact ⟨fun h ↦ not_lt_of_ge hpos.le h.2, Real.mul_exp_eq_iff_of_nonneg hpos.le⟩

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $n > 0$, and $d > 0$, with
$a = 1 - (P_f^{(\mathrm{T})})^{1/n}$, $-a / e \in (-e^{-1}, 0)$, $W_0(-a / e)$ gives a negative
$-n d / (W + 1)$, and $W_{-1}(-a / e)$ gives a strictly positive $-n d / (W + 1)$. -/
theorem lambertW_neg_arg_branch_signs {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    let a := 1 - pf ^ (1 / n);
    -a / Real.exp 1 ∈ Ioo (-Real.exp (-1)) 0 ∧
      -(n * d / (Real.lambertW (-a / Real.exp 1) + 1)) < 0 ∧
      0 < -(n * d / (Real.lambertWNeg (-a / Real.exp 1) + 1)) := by
  intro a
  have harg : -a / Real.exp 1 = (pf ^ (1 / n) - 1) / Real.exp 1 := by dsimp [a]; ring
  have hz : -a / Real.exp 1 ∈ Ioo (-Real.exp (-1)) 0 :=
    harg ▸ arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  exact ⟨hz,
    neg_lt_zero.mpr (div_pos (mul_pos hn hd) (by linarith [Real.lambertW_neg_one_lt hz.1])),
    neg_pos.mpr (div_neg_of_pos_of_neg (mul_pos hn hd)
      (by linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]))⟩

end Papers.arxiv_2306_06393
