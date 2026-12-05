module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjiv Kumar Bariwal, Gourav Arora, Rajesh
   Kumar, "Semi-analytical Solutions for Breakage and Aggregation-breakage Equations via
   Daftardar-Jafari Method", arXiv:2303.17265, https://arxiv.org/abs/2303.17265. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17265/README.md.
-/

public import Papers.arxiv_2303_17265.Defs

/-!
# Breakage Examples 1 and 2 via the Daftardar–Jafari Method

Formalizes Section 3 Examples 1 and 2 of Bariwal, Arora, and Kumar (`arXiv:2303.17265v1`),
bridging `breakageOp` via `breakageTimeOp` to `DaftardarJafari.djmTerm` and
`DaftardarJafari.djmPartialSumAdd`, proving the exact DJM recurrences, closed-form series
identities, unconditional limits, classical PDE solutions `IsBreakageSol`, and moments
`densityMoment`.

## Main declarations

* `Papers.arxiv_2303_17265.breakageTimeOp`, `Papers.arxiv_2303_17265.breakageOp_add`,
  `Papers.arxiv_2303_17265.breakageTimeOp_add`, `Papers.arxiv_2303_17265.breakageDJMSeq`,
  `Papers.arxiv_2303_17265.breakageDJMSum`: time-integrated breakage operator and DJM bridge.
* `Papers.arxiv_2303_17265.ex1Term`, `Papers.arxiv_2303_17265.ex1Term_eq_zpow`,
  `Papers.arxiv_2303_17265.ex1PartialSum`, `Papers.arxiv_2303_17265.ex1PartialSum_eq_zpow`,
  `Papers.arxiv_2303_17265.ex1Term_recurrence`, `Papers.arxiv_2303_17265.breakageDJMSeq_ex1`,
  `Papers.arxiv_2303_17265.breakageDJMSum_ex1`: Example 1 DJM terms, recurrence, and bridge.
* `Papers.arxiv_2303_17265.ex1Exact`, `Papers.arxiv_2303_17265.ex1PaperExact`,
  `Papers.arxiv_2303_17265.hasSum_ex1Term`, `Papers.arxiv_2303_17265.tendsto_ex1PartialSum`,
  `Papers.arxiv_2303_17265.isBreakageSol_ex1Exact`,
  `Papers.arxiv_2303_17265.not_isBreakageSol_ex1PaperExact`: Example 1 convergence, repaired
  exact PDE solution, and discrepancy witness.
* `Papers.arxiv_2303_17265.densityMoment_zero_ex1Exact`,
  `Papers.arxiv_2303_17265.densityMoment_one_ex1Exact`,
  `Papers.arxiv_2303_17265.densityMoment_two_ex1Exact`,
  `Papers.arxiv_2303_17265.densityMoment_ex1Term`,
  `Papers.arxiv_2303_17265.densityMoment_zero_ex1PartialSum`,
  `Papers.arxiv_2303_17265.densityMoment_one_ex1PartialSum`,
  `Papers.arxiv_2303_17265.densityMoment_two_ex1PartialSum`,
  `Papers.arxiv_2303_17265.tendsto_densityMoment_two_ex1PartialSum`: Example 1 moments.
* `Papers.arxiv_2303_17265.ex2Term`, `Papers.arxiv_2303_17265.ex2Term_eq_zpow`,
  `Papers.arxiv_2303_17265.ex2PartialSum`, `Papers.arxiv_2303_17265.ex2PartialSum_eq_zpow`,
  `Papers.arxiv_2303_17265.ex2Term_recurrence`, `Papers.arxiv_2303_17265.breakageDJMSeq_ex2`,
  `Papers.arxiv_2303_17265.breakageDJMSum_ex2`: Example 2 DJM terms, recurrence, and bridge.
* `Papers.arxiv_2303_17265.ex2Exact`, `Papers.arxiv_2303_17265.hasSum_ex2Term`,
  `Papers.arxiv_2303_17265.tendsto_ex2PartialSum`,
  `Papers.arxiv_2303_17265.isBreakageSol_ex2Exact`: Example 2 convergence and classical PDE
  solution.
* `Papers.arxiv_2303_17265.densityMoment_one_ex2Term_succ`,
  `Papers.arxiv_2303_17265.densityMoment_one_ex2PartialSum`,
  `Papers.arxiv_2303_17265.densityMoment_one_ex2Exact`,
  `Papers.arxiv_2303_17265.densityMoment_zero_ex2Term_succ`,
  `Papers.arxiv_2303_17265.densityMoment_two_ex2Term_succ`,
  `Papers.arxiv_2303_17265.not_summable_densityMoment_two_ex2Term`: Example 2 mass conservation
  and second-moment divergence.

## Source correspondence

* `semi.tex` (`arXiv:2303.17265v1`, Section 3, lines 152–274):
  * Operator split (lines 153–157): `Papers.arxiv_2303_17265.breakageTimeOp`,
    `Papers.arxiv_2303_17265.breakageDJMSeq`, `Papers.arxiv_2303_17265.breakageDJMSum`.
  * Example 1 (`\label{recursion1}`, lines 158–221):
    `Papers.arxiv_2303_17265.ex1Term`, `Papers.arxiv_2303_17265.ex1PartialSum`,
    `Papers.arxiv_2303_17265.ex1Term_recurrence`, `Papers.arxiv_2303_17265.breakageDJMSeq_ex1`,
    `Papers.arxiv_2303_17265.ex1Exact`, `Papers.arxiv_2303_17265.hasSum_ex1Term`,
    `Papers.arxiv_2303_17265.isBreakageSol_ex1Exact`, and Example 1 moments.
  * Example 2 (`\label{recursion2}`, lines 222–274):
    `Papers.arxiv_2303_17265.ex2Term`, `Papers.arxiv_2303_17265.ex2PartialSum`,
    `Papers.arxiv_2303_17265.ex2Term_recurrence`, `Papers.arxiv_2303_17265.breakageDJMSeq_ex2`,
    `Papers.arxiv_2303_17265.ex2Exact`, `Papers.arxiv_2303_17265.hasSum_ex2Term`,
    `Papers.arxiv_2303_17265.isBreakageSol_ex2Exact`, and Example 2 moments.

## Formalization Notes

* Line 179 of `semi.tex` writes `\lim_{n \to \infty} \Phi_n(t, u) = (1 + t^2) e^{-u(1 + t)}`,
  whereas `\label{problem1sol}` sums to `(1 + t)^2 e^{-u(1 + t)}`
  (`Papers.arxiv_2303_17265.ex1Exact`);
  `Papers.arxiv_2303_17265.not_isBreakageSol_ex1PaperExact` witnesses that
  `Papers.arxiv_2303_17265.ex1PaperExact` does not satisfy the pure breakage PDE.
-/

@[expose] public section

namespace Papers.arxiv_2303_17265

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Breakage DJM Time-Integration Bridge -/

section BreakageDJMBridge

/-- Time-integrated pure breakage operator `∫ s in 0..t, breakageOp B S c s u`. -/
def breakageTimeOp (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, breakageOp B S c s u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.breakageTimeOp`. -/
theorem breakageTimeOp_def (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    breakageTimeOp B S c = fun t u ↦ ∫ s in (0 : ℝ)..t, breakageOp B S c s u := rfl

@[simp, grind =]
theorem breakageTimeOp_apply (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) :
    breakageTimeOp B S c t u = ∫ s in (0 : ℝ)..t, breakageOp B S c s u := rfl

/-- Additivity of `Papers.arxiv_2303_17265.breakageOp` in the density when birth terms are
integrable. -/
theorem breakageOp_add {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ} {s u : ℝ}
    (h₁ : IntegrableOn (fun v ↦ B u v * c₁ s v * S v) (Set.Ioi u))
    (h₂ : IntegrableOn (fun v ↦ B u v * c₂ s v * S v) (Set.Ioi u)) :
    breakageOp B S (c₁ + c₂) s u = breakageOp B S c₁ s u + breakageOp B S c₂ s u := by
  have heq : Set.EqOn (fun v ↦ B u v * (c₁ + c₂) s v * S v)
      (fun v ↦ B u v * c₁ s v * S v + B u v * c₂ s v * S v) (Set.Ioi u) := by
    intro v _; simp only [Pi.add_apply]; ring
  rw [breakageOp_apply, breakageOp_apply, breakageOp_apply,
    setIntegral_congr_fun measurableSet_Ioi heq, integral_add h₁ h₂]
  simp only [Pi.add_apply]; ring

/-- Additivity of `Papers.arxiv_2303_17265.breakageTimeOp` under spatial and interval
integrability. -/
theorem breakageTimeOp_add {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ} {t u : ℝ}
    (h₁ : ∀ s ∈ Set.uIcc 0 t, IntegrableOn (fun v ↦ B u v * c₁ s v * S v) (Set.Ioi u))
    (h₂ : ∀ s ∈ Set.uIcc 0 t, IntegrableOn (fun v ↦ B u v * c₂ s v * S v) (Set.Ioi u))
    (hi₁ : IntervalIntegrable (fun s ↦ breakageOp B S c₁ s u) volume 0 t)
    (hi₂ : IntervalIntegrable (fun s ↦ breakageOp B S c₂ s u) volume 0 t) :
    breakageTimeOp B S (c₁ + c₂) t u = breakageTimeOp B S c₁ t u + breakageTimeOp B S c₂ t u := by
  have hcongr : Set.EqOn (fun s ↦ breakageOp B S (c₁ + c₂) s u)
      (fun s ↦ breakageOp B S c₁ s u + breakageOp B S c₂ s u) (Set.uIcc 0 t) :=
    fun s hs ↦ breakageOp_add (h₁ s hs) (h₂ s hs)
  rw [breakageTimeOp_apply, breakageTimeOp_apply, breakageTimeOp_apply,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi₁ hi₂]

/-- General `m`-th Daftardar–Jafari term for the pure breakage initial-value problem. -/
def breakageDJMSeq (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ :=
  DaftardarJafari.djmTerm (fun _ u ↦ c0 u) (breakageTimeOp B S) 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.breakageDJMSeq`. -/
theorem breakageDJMSeq_def (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) :
    breakageDJMSeq B S c0 = DaftardarJafari.djmTerm (fun _ u ↦ c0 u) (breakageTimeOp B S) 0 := rfl

@[simp, grind =]
theorem breakageDJMSeq_apply (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (m : ℕ) (t u : ℝ) :
    breakageDJMSeq B S c0 m t u = ((breakageTimeOp B S)^[m] (fun _ u ↦ c0 u)) t u := by
  rw [breakageDJMSeq_def, DaftardarJafari.djmTerm_zero_right]

/-- Zeroth DJM breakage term `c_0(t, u) = c0(u)`. -/
theorem breakageDJMSeq_zero (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (t u : ℝ) :
    breakageDJMSeq B S c0 0 t u = c0 u := by simp

/-- Inductive step `c_{m + 1}(t, u) = breakageTimeOp B S (c_m) t u` for `breakageDJMSeq`. -/
theorem breakageDJMSeq_succ (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (m : ℕ) (t u : ℝ) :
    breakageDJMSeq B S c0 (m + 1) t u =
      ∫ s in (0 : ℝ)..t, breakageOp B S (breakageDJMSeq B S c0 m) s u := by
  rw [breakageDJMSeq_def, DaftardarJafari.djmTerm_succ,
    DaftardarJafari.djmNonlinTerm_zero_right, add_zero, breakageTimeOp_apply, ← breakageDJMSeq_def]

/-- General `n`-th Daftardar–Jafari partial sum `∑ m ≤ n, c_m(t, u)` for pure breakage. -/
def breakageDJMSum (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ :=
  DaftardarJafari.djmPartialSumAdd (fun _ u ↦ c0 u) (breakageTimeOp B S) 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.breakageDJMSum`. -/
theorem breakageDJMSum_def (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) :
    breakageDJMSum B S c0 =
      DaftardarJafari.djmPartialSumAdd (fun _ u ↦ c0 u) (breakageTimeOp B S) 0 := rfl

@[simp, grind =]
theorem breakageDJMSum_apply (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (n : ℕ) (t u : ℝ) :
    breakageDJMSum B S c0 n t u = ∑ m ∈ Finset.range (n + 1), breakageDJMSeq B S c0 m t u := by
  rw [breakageDJMSum_def, DaftardarJafari.djmPartialSumAdd_def]
  simp only [Finset.sum_apply, breakageDJMSeq_def]

end BreakageDJMBridge

/-! ### 2. Shared Exponential-Polynomial Integrals and Helpers -/

section Helpers

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-v)) (Set.Ioi u) := by
  simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_Ioi_of_nonneg k one_pos hu

private lemma tendsto_pow_mul_exp_neg_atTop (d : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-x)) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-x)) x :=
  (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_exp_linear (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a + b * s)) (b * Real.exp (a + b * t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ a + b * s) b t :=
    (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (by ring)
  exact (harg.exp).congr_deriv (by ring)

private lemma hasDerivAt_pow_succ_mul_exp_neg (d : ℕ) (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ (d + 1) * Real.exp (-v))
      (((d + 1 : ℝ) * x ^ d - x ^ (d + 1)) * Real.exp (-x)) x :=
  ((hasDerivAt_pow (d + 1) x).mul (hasDerivAt_exp_neg x)).congr_deriv (by push_cast; ring)

private lemma integrableOn_pow_sub_mul_exp_neg (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ ↦ (v ^ (d + 1) - (d + 1 : ℝ) * v ^ d) * Real.exp (-v))
      (Set.Ioi u) := by
  have heq : (fun v : ℝ ↦ (v ^ (d + 1) - (d + 1 : ℝ) * v ^ d) * Real.exp (-v)) =
      fun v : ℝ ↦ v ^ (d + 1) * Real.exp (-v) - (d + 1 : ℝ) * (v ^ d * Real.exp (-v)) := by
    ext v; ring
  rw [heq]
  exact (integrableOn_pow_mul_exp_neg_Ioi (d + 1) hu).sub
    ((integrableOn_pow_mul_exp_neg_Ioi d hu).const_mul _)

private lemma integral_Ioi_pow_sub_mul_exp_neg (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioi u, (v ^ (d + 1) - (d + 1 : ℝ) * v ^ d) * Real.exp (-v)) =
      u ^ (d + 1) * Real.exp (-u) := by
  have hderiv : ∀ x ∈ Set.Ici u, HasDerivAt (fun v : ℝ ↦ -(v ^ (d + 1) * Real.exp (-v)))
      ((x ^ (d + 1) - (d + 1 : ℝ) * x ^ d) * Real.exp (-x)) x := fun x _ ↦
    ((hasDerivAt_pow_succ_mul_exp_neg d x).neg).congr_deriv (by ring)
  have htend : Tendsto (fun v : ℝ ↦ -(v ^ (d + 1) * Real.exp (-v))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop (d + 1)).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_pow_sub_mul_exp_neg d hu) htend

private lemma integral_Ioi_exp_neg_self (u : ℝ) :
    (∫ v in Set.Ioi u, Real.exp (-v)) = Real.exp (-u) := by
  simpa only [one_mul, div_one] using integral_Ioi_exp_neg_mul one_pos u

private lemma integral_pow_mul_exp_neg_Ioi (k : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simpa using integral_Ioi_exp_neg_self 0
  | succ d ih =>
    have h0 :
        (∫ v in Set.Ioi (0 : ℝ), (v ^ (d + 1) - (d + 1 : ℝ) * v ^ d) * Real.exp (-v)) = 0 := by
      simpa using integral_Ioi_pow_sub_mul_exp_neg d le_rfl
    have heq : (fun v : ℝ ↦ (v ^ (d + 1) - (d + 1 : ℝ) * v ^ d) * Real.exp (-v)) =
        fun v ↦ v ^ (d + 1) * Real.exp (-v) - (d + 1 : ℝ) * (v ^ d * Real.exp (-v)) := by
      ext v; ring
    rw [heq, integral_sub (integrableOn_pow_mul_exp_neg_Ioi (d + 1) le_rfl)
      ((integrableOn_pow_mul_exp_neg_Ioi d le_rfl).const_mul _), integral_const_mul, ih] at h0
    rw [Nat.factorial_succ]; push_cast; linarith

private lemma breakageOp_congr_of_pos {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc : ∀ s v : ℝ, 0 < v → c₁ s v = c₂ s v) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp B S c₁ s u = breakageOp B S c₂ s u := by
  rw [breakageOp_apply, breakageOp_apply, hc s u hu]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [hc s v (hu.trans hv)]

private lemma eqOn_binary_id (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    Set.EqOn (fun v ↦ binaryBreakageKernel u v * f v * id v) (fun v ↦ 2 * f v) (Set.Ioi u) := by
  intro v hv; dsimp only; have hv0 : v ≠ 0 := (hu.trans hv).ne'
  rw [binaryBreakageKernel_of_le hv.le, id_eq]; field_simp

private lemma eqOn_binary_sq (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    Set.EqOn (fun v ↦ binaryBreakageKernel u v * f v * v ^ 2)
      (fun v ↦ 2 * (v * f v)) (Set.Ioi u) := by
  intro v hv; dsimp only; have hv0 : v ≠ 0 := (hu.trans hv).ne'
  rw [binaryBreakageKernel_of_le hv.le]; field_simp

private lemma densityMoment_finset_sum (j : ℕ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ m ∈ s, IntegrableOn (fun u : ℝ ↦ u ^ j * f m u) (Set.Ioi 0)) :
    densityMoment j (fun u ↦ ∑ m ∈ s, f m u) = ∑ m ∈ s, densityMoment j (f m) := by
  rw [densityMoment_apply]; simp_rw [Finset.mul_sum]; rw [integral_finsetSum s hf]; rfl

private lemma integrableOn_comb3_pow_exp_neg (a b c : ℝ) (p q r : ℕ) :
    IntegrableOn (fun u : ℝ ↦ a * (u ^ p * Real.exp (-u)) +
      b * (u ^ q * Real.exp (-u)) + c * (u ^ r * Real.exp (-u))) (Set.Ioi 0) :=
  (((integrableOn_pow_mul_exp_neg_Ioi p le_rfl).const_mul a).add
    ((integrableOn_pow_mul_exp_neg_Ioi q le_rfl).const_mul b)).add
    ((integrableOn_pow_mul_exp_neg_Ioi r le_rfl).const_mul c)

private lemma integral_Ioi_comb3_pow_exp_neg (a b c : ℝ) (p q r : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), a * (u ^ p * Real.exp (-u)) +
      b * (u ^ q * Real.exp (-u)) + c * (u ^ r * Real.exp (-u))) =
      a * (p.factorial : ℝ) + b * (q.factorial : ℝ) + c * (r.factorial : ℝ) := by
  have hi1 : IntegrableOn (fun u : ℝ ↦ a * (u ^ p * Real.exp (-u)) +
      b * (u ^ q * Real.exp (-u))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_Ioi p le_rfl).const_mul a).add
      ((integrableOn_pow_mul_exp_neg_Ioi q le_rfl).const_mul b)
  rw [integral_add hi1 ((integrableOn_pow_mul_exp_neg_Ioi r le_rfl).const_mul c),
    integral_add ((integrableOn_pow_mul_exp_neg_Ioi p le_rfl).const_mul a)
      ((integrableOn_pow_mul_exp_neg_Ioi q le_rfl).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi p, integral_pow_mul_exp_neg_Ioi q, integral_pow_mul_exp_neg_Ioi r]

private lemma integral_neg_pow_mul_const (d : ℕ) (t C : ℝ) :
    (∫ s in (0 : ℝ)..t, -((-s) ^ d * C)) = (-t) ^ (d + 1) / (d + 1 : ℝ) * C := by
  have heq : (fun s : ℝ ↦ -((-s) ^ d * C)) = fun s : ℝ ↦ ((-1 : ℝ) ^ d * (-C)) * s ^ d := by
    ext s; rw [show (-s) = (-1 : ℝ) * s by ring, mul_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero d),
    sub_zero, show (-t) ^ (d + 1) = (-1 : ℝ) ^ (d + 1) * t ^ (d + 1) by rw [← mul_pow]; ring_nf,
    pow_succ (-1 : ℝ) d]
  ring

private lemma factorial_div_succ (k : ℕ) :
    (k.factorial : ℝ) = ((k + 1).factorial : ℝ) / ((k : ℝ) + 1) := by
  rw [Nat.factorial_succ]; push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma hasSum_exp_neg_mul_series (u x : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-u) * (x ^ m / (m.factorial : ℝ)))
      (Real.exp (-u) * Real.exp x) := by
  have h : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  exact h.mul_left (Real.exp (-u))

private lemma hasSum_shift_one {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun m ↦ match m with | 0 => 0 | k + 1 => f k) a := by
  rw [← hasSum_nat_add_iff' 1]; simpa using h

end Helpers

/-! ### 3. Example 1 (`S(v) = v`, `B(u, v) = 2 / v`, `c0(u) = exp (-u)`) -/

section Example1

/-- The `m`-th DJM term `c_m(t, u)` for Example 1 (`S(v) = v`, `B(u, v) = 2 / v`,
`c_0(u) = e^{-u}`), written in total polynomial-exponential form. -/
def ex1Term (m : ℕ) (t u : ℝ) : ℝ :=
  match m with
  | 0 => Real.exp (-u)
  | 1 => (-t) * Real.exp (-u) * (u - 2)
  | k + 2 => (-t) ^ (k + 2) * Real.exp (-u) / ((k + 2).factorial : ℝ) *
      (u ^ (k + 2) - 2 * (k + 2 : ℝ) * u ^ (k + 1) + ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k)

/-- Definitional characterization of `Papers.arxiv_2303_17265.ex1Term`. -/
theorem ex1Term_def (m : ℕ) (t u : ℝ) :
    ex1Term m t u = match m with
      | 0 => Real.exp (-u)
      | 1 => (-t) * Real.exp (-u) * (u - 2)
      | k + 2 => (-t) ^ (k + 2) * Real.exp (-u) / ((k + 2).factorial : ℝ) *
          (u ^ (k + 2) - 2 * (k + 2 : ℝ) * u ^ (k + 1) +
            ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k) := rfl

@[simp, grind =] theorem ex1Term_zero (t u : ℝ) : ex1Term 0 t u = Real.exp (-u) := rfl
@[simp, grind =] theorem ex1Term_one (t u : ℝ) : ex1Term 1 t u = (-t) * Real.exp (-u) * (u - 2) :=
  rfl

@[simp, grind =]
theorem ex1Term_add_two (k : ℕ) (t u : ℝ) :
    ex1Term (k + 2) t u = (-t) ^ (k + 2) * Real.exp (-u) / ((k + 2).factorial : ℝ) *
      (u ^ (k + 2) - 2 * (k + 2 : ℝ) * u ^ (k + 1) + ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k) := rfl

/-- Exact `zpow` form of `Papers.arxiv_2303_17265.ex1Term` for `u ≠ 0`, matching `semi.tex`. -/
theorem ex1Term_eq_zpow (m : ℕ) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ex1Term m t u =
      (-t) ^ m * u ^ ((m : ℤ) - 2) * Real.exp (-u) / (m.factorial : ℝ) *
        (u ^ 2 - 2 * (m : ℝ) * u + (m : ℝ) * ((m : ℝ) - 1)) := by
  match m with
  | 0 =>
    simp only [ex1Term_zero, pow_zero, one_mul, Nat.cast_zero, zero_sub, mul_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu; field_simp; ring
  | 1 =>
    simp only [ex1Term_one, pow_one, Nat.cast_one, Nat.factorial_one, div_one]
    rw [show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]; field_simp; ring
  | k + 2 =>
    rw [ex1Term_add_two, show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, zpow_natCast]
    push_cast; ring

/-- The `n`-th DJM partial sum `∑ m ≤ n, ex1Term m t u` for Example 1. -/
def ex1PartialSum (n : ℕ) (t u : ℝ) : ℝ := ∑ m ∈ Finset.range (n + 1), ex1Term m t u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex1PartialSum`. -/
theorem ex1PartialSum_def (n : ℕ) (t u : ℝ) :
    ex1PartialSum n t u = ∑ m ∈ Finset.range (n + 1), ex1Term m t u := rfl

@[simp, grind =]
theorem ex1PartialSum_apply (n : ℕ) (t u : ℝ) :
    ex1PartialSum n t u = ∑ m ∈ Finset.range (n + 1), ex1Term m t u := rfl

/-- Closed `zpow` partial-sum representation for `u ≠ 0`. -/
theorem ex1PartialSum_eq_zpow (n : ℕ) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ex1PartialSum n t u = ∑ m ∈ Finset.range (n + 1),
      (-t) ^ m * u ^ ((m : ℤ) - 2) * Real.exp (-u) / (m.factorial : ℝ) *
        (u ^ 2 - 2 * (m : ℝ) * u + (m : ℝ) * ((m : ℝ) - 1)) :=
  Finset.sum_congr rfl fun m _ ↦ ex1Term_eq_zpow m t hu

private lemma integral_Ioi_ex1_poly (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioi u,
      (v ^ (k + 2) - 2 * (k + 2 : ℝ) * v ^ (k + 1) + ((k + 2 : ℝ) * (k + 1 : ℝ)) * v ^ k) *
        Real.exp (-v)) =
      (u ^ (k + 2) - (k + 2 : ℝ) * u ^ (k + 1)) * Real.exp (-u) := by
  have hk2 : k + 1 + 1 = k + 2 := by omega
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hi1 := integrableOn_pow_sub_mul_exp_neg (k + 1) hu
  have hi2 := (integrableOn_pow_sub_mul_exp_neg k hu).const_mul (k + 2 : ℝ)
  have h1 := integral_Ioi_pow_sub_mul_exp_neg (k + 1) hu
  have h2 := integral_Ioi_pow_sub_mul_exp_neg k hu
  rw [hk2, hcast] at hi1 h1
  have heq : (fun v : ℝ ↦
      (v ^ (k + 2) - 2 * (k + 2 : ℝ) * v ^ (k + 1) + ((k + 2 : ℝ) * (k + 1 : ℝ)) * v ^ k) *
        Real.exp (-v)) =
      fun v ↦ (v ^ (k + 2) - (k + 2 : ℝ) * v ^ (k + 1)) * Real.exp (-v) -
        (k + 2 : ℝ) * ((v ^ (k + 1) - (k + 1 : ℝ) * v ^ k) * Real.exp (-v)) := by ext v; ring
  rw [heq, integral_sub hi1 hi2, integral_const_mul, h1, h2]; ring

private lemma breakageOp_ex1Term (m : ℕ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel id (ex1Term m) s u =
      match m with
      | 0 => -(Real.exp (-u) * (u - 2))
      | 1 => s * (Real.exp (-u) * (u ^ 2 - 4 * u + 2))
      | k + 2 => -((-s) ^ (k + 2) * (Real.exp (-u) / ((k + 2).factorial : ℝ) *
          (u ^ (k + 3) - 2 * (k + 3 : ℝ) * u ^ (k + 2) +
            ((k + 3 : ℝ) * (k + 2 : ℝ)) * u ^ (k + 1)))) := by
  rw [breakageOp_apply, setIntegral_congr_fun measurableSet_Ioi (eqOn_binary_id _ hu),
    integral_const_mul, id_eq]
  match m with
  | 0 => simp only [ex1Term_zero]; rw [integral_Ioi_exp_neg_self u]; ring
  | 1 =>
    have hmul : (fun v : ℝ ↦ ex1Term 1 s v) =
        fun v ↦ (-s) * ((v ^ 1 - 1 * v ^ 0) * Real.exp (-v) - Real.exp (-v)) := by
      ext v; rw [ex1Term_one, pow_one, pow_zero]; ring
    have hi1 : IntegrableOn (fun v : ℝ ↦ (v ^ 1 - 1 * v ^ 0) * Real.exp (-v)) (Set.Ioi u) := by
      simpa using integrableOn_pow_sub_mul_exp_neg 0 hu.le
    have hi2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi u) := by
      simpa using integrableOn_pow_mul_exp_neg_Ioi 0 hu.le
    have hval : (∫ v in Set.Ioi u, (v ^ 1 - 1 * v ^ 0) * Real.exp (-v)) = u * Real.exp (-u) := by
      simpa using integral_Ioi_pow_sub_mul_exp_neg 0 hu.le
    rw [hmul, integral_const_mul, integral_sub hi1 hi2, hval, integral_Ioi_exp_neg_self u,
      ex1Term_one]; ring
  | k + 2 =>
    have hmul : (fun v : ℝ ↦ ex1Term (k + 2) s v) =
        fun v ↦ ((-s) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          ((v ^ (k + 2) - 2 * (k + 2 : ℝ) * v ^ (k + 1) +
            ((k + 2 : ℝ) * (k + 1 : ℝ)) * v ^ k) * Real.exp (-v)) := by
      ext v; rw [ex1Term_add_two]; ring
    rw [hmul, integral_const_mul, integral_Ioi_ex1_poly k hu.le, ex1Term_add_two]; ring

/-- **DJM recurrence for Example 1**: integrating
`breakageOp binaryBreakageKernel id (ex1Term m)` in time from `0` to `t` yields
`ex1Term (m + 1) t u` for all `m : ℕ`, `t : ℝ`, and `0 < u`. -/
theorem ex1Term_recurrence (m : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ s in (0 : ℝ)..t, breakageOp binaryBreakageKernel id (ex1Term m) s u) =
      ex1Term (m + 1) t u := by
  rw [intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex1Term m s hu]
  match m with
  | 0 =>
    dsimp only; simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [ex1Term_one]; ring
  | 1 =>
    dsimp only; rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero,
      sub_zero, ex1Term_add_two]; norm_num [Nat.factorial]; ring
  | k + 2 =>
    dsimp only; rw [integral_neg_pow_mul_const, ex1Term_add_two, Nat.factorial_succ (k + 2)]
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hkf : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp; ring

/-- **DJM bridge for Example 1**: for `S(v) = v`, `B = binaryBreakageKernel`, and
`c_0(u) = exp (-u)`, the general DJM sequence `breakageDJMSeq` coincides with `ex1Term` for all
`m : ℕ`, `t : ℝ`, and `0 < u`. -/
theorem breakageDJMSeq_ex1 (m : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageDJMSeq binaryBreakageKernel id (fun v ↦ Real.exp (-v)) m t u = ex1Term m t u := by
  induction m generalizing t u with
  | zero => simp
  | succ k ih =>
    rw [breakageDJMSeq_succ, intervalIntegral.integral_congr fun s _ ↦
      breakageOp_congr_of_pos (fun τ v hv ↦ ih τ hv) s hu, ex1Term_recurrence k t hu]

/-- **Partial-sum DJM bridge for Example 1**: `breakageDJMSum` agrees with `ex1PartialSum` for
all `n : ℕ`, `t : ℝ`, and `0 < u`. -/
theorem breakageDJMSum_ex1 (n : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageDJMSum binaryBreakageKernel id (fun v ↦ Real.exp (-v)) n t u =
      ex1PartialSum n t u := by
  rw [breakageDJMSum_apply, ex1PartialSum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ breakageDJMSeq_ex1 m t hu

/-- Closed-form exact solution `(1 + t) ^ 2 * exp (-u * (1 + t))` of Example 1. -/
def ex1Exact (t u : ℝ) : ℝ := (1 + t) ^ 2 * Real.exp (-u * (1 + t))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex1Exact`. -/
theorem ex1Exact_def : ex1Exact = fun t u ↦ (1 + t) ^ 2 * Real.exp (-u * (1 + t)) := rfl

@[simp, grind =]
theorem ex1Exact_apply (t u : ℝ) : ex1Exact t u = (1 + t) ^ 2 * Real.exp (-u * (1 + t)) := rfl

/-- The formula `(1 + t ^ 2) * exp (-u * (1 + t))` printed on line 179 of `semi.tex`. -/
def ex1PaperExact (t u : ℝ) : ℝ := (1 + t ^ 2) * Real.exp (-u * (1 + t))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex1PaperExact`. -/
theorem ex1PaperExact_def : ex1PaperExact = fun t u ↦ (1 + t ^ 2) * Real.exp (-u * (1 + t)) := rfl

@[simp, grind =]
theorem ex1PaperExact_apply (t u : ℝ) :
    ex1PaperExact t u = (1 + t ^ 2) * Real.exp (-u * (1 + t)) := rfl

/-- **Unconditional convergence of the Example 1 DJM series**: for every `t, u : ℝ`,
`∑' m, ex1Term m t u = (1 + t) ^ 2 * exp (-u * (1 + t))`. -/
theorem hasSum_ex1Term (t u : ℝ) : HasSum (fun m ↦ ex1Term m t u) (ex1Exact t u) := by
  have hbase := hasSum_exp_neg_mul_series u (-(u * t))
  let f₀ : ℕ → ℝ := fun m ↦ Real.exp (-u) * ((-(u * t)) ^ m / (m.factorial : ℝ))
  let f₁ : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | k + 1 => (2 * t) * f₀ k
  let f₂ : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | 1 => 0 | k + 2 => t ^ 2 * f₀ k
  have hf₁ : HasSum f₁ (2 * t * (Real.exp (-u) * Real.exp (-(u * t)))) :=
    hasSum_shift_one (hbase.mul_left (2 * t))
  have hf₂ : HasSum f₂ (t ^ 2 * (Real.exp (-u) * Real.exp (-(u * t)))) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, f₂]
    exact hbase.mul_left (t ^ 2)
  have hterm : (fun m ↦ f₀ m + f₁ m + f₂ m) = fun m ↦ ex1Term m t u := by
    ext m
    match m with
    | 0 => simp [f₀, f₁, f₂]
    | 1 =>
      simp only [f₀, f₁, f₂, ex1Term_one, pow_one, pow_zero, Nat.factorial_one,
        Nat.factorial_zero, Nat.cast_one, div_one]; ring
    | k + 2 =>
      simp only [f₀, f₁, f₂, ex1Term_add_two]
      have hf1 : ((k + 1).factorial : ℝ) = ((k + 2).factorial : ℝ) / ((k : ℝ) + 2) := by
        rw [show k + 2 = (k + 1) + 1 by omega, factorial_div_succ (k + 1)]; push_cast; ring
      have hf0 : (k.factorial : ℝ) =
          ((k + 2).factorial : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
        rw [factorial_div_succ k, hf1, div_div]
      have hmul (n : ℕ) : (-(u * t)) ^ n = (-t) ^ n * u ^ n := by
        rw [show -(u * t) = (-t) * u by ring, mul_pow]
      rw [hf1, hf0, hmul k, hmul (k + 1), hmul (k + 2), pow_succ (-t) (k + 1), pow_succ (-t) k]
      have hne : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; ring
  have hval : Real.exp (-u) * Real.exp (-(u * t)) +
      2 * t * (Real.exp (-u) * Real.exp (-(u * t))) +
      t ^ 2 * (Real.exp (-u) * Real.exp (-(u * t))) = ex1Exact t u := by
    rw [ex1Exact_apply, ← Real.exp_add, show -u + -(u * t) = -u * (1 + t) by ring]; ring
  rw [← hterm, ← hval]; exact (hbase.add hf₁).add hf₂

/-- Convergence of the `n`-th partial sum `ex1PartialSum n t u` to `ex1Exact t u` for all
`t, u : ℝ`. -/
theorem tendsto_ex1PartialSum (t u : ℝ) :
    Tendsto (fun n ↦ ex1PartialSum n t u) atTop (𝓝 (ex1Exact t u)) := by
  simpa only [ex1PartialSum_apply] using
    (tendsto_add_atTop_iff_nat 1).mpr (hasSum_ex1Term t u).tendsto_sum_nat

/-- **Classical PDE solution for Example 1**: `ex1Exact` solves the pure breakage equation with
`B = binaryBreakageKernel`, `S(v) = v`, and `c_0(u) = exp (-u)`. -/
theorem isBreakageSol_ex1Exact :
    IsBreakageSol binaryBreakageKernel id (fun u ↦ Real.exp (-u)) ex1Exact := by
  rw [isBreakageSol_iff]
  refine ⟨fun t _ u _ ↦ by rw [ex1Exact_apply]; positivity,
    fun u _ ↦ by simp [ex1Exact_apply], fun t ht u hu ↦ ?_, fun t ht u hu ↦ ?_⟩
  · have ht1 : 0 < 1 + t := by linarith
    have heq : Set.EqOn (fun v ↦ binaryBreakageKernel u v * ex1Exact t v * id v)
        (fun v ↦ (2 * (1 + t) ^ 2) * (v ^ 0 * Real.exp (-((1 + t) * v)))) (Set.Ioi u) := by
      intro v hv; rw [eqOn_binary_id (ex1Exact t) hu hv]; dsimp only
      rw [ex1Exact_apply, pow_zero, one_mul, show -v * (1 + t) = -((1 + t) * v) by ring]; ring
    exact IntegrableOn.congr_fun
      ((integrableOn_pow_mul_exp_neg_mul_Ioi_of_nonneg 0 ht1 hu.le).const_mul _)
      (fun v hv ↦ (heq hv).symm) measurableSet_Ioi
  · have ht1 : 0 < 1 + t := by linarith
    have heq : Set.EqOn (fun v ↦ 2 * ex1Exact t v)
        (fun v ↦ (2 * (1 + t) ^ 2) * Real.exp (-((1 + t) * v))) (Set.Ioi u) := fun v _ ↦ by
      dsimp only; rw [ex1Exact_apply, show -v * (1 + t) = -((1 + t) * v) by ring]; ring
    have hbreak : breakageOp binaryBreakageKernel id ex1Exact t u =
        (2 * (1 + t) - u * (1 + t) ^ 2) * Real.exp (-u * (1 + t)) := by
      rw [breakageOp_apply, setIntegral_congr_fun measurableSet_Ioi (eqOn_binary_id _ hu),
        setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_Ioi_exp_neg_mul ht1 u, ex1Exact_apply, id_eq,
        show -((1 + t) * u) = -u * (1 + t) by ring]
      have ht10 : 1 + t ≠ 0 := ht1.ne'; field_simp
    rw [hbreak]
    have hp : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t :=
      (((hasDerivAt_id' t).const_add 1).pow 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-u * (1 + s)))
        (-u * Real.exp (-u * (1 + t))) t :=
      ((hasDerivAt_exp_linear (-u) (-u) t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring_nf)).congr_deriv (by ring_nf)
    exact ((hp.mul hexp).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply, ex1Exact_apply])).congr_deriv
      (by ring)

/-- Discrepancy witness for `semi.tex` line 179: `ex1PaperExact` does not solve the Example 1
breakage PDE. -/
theorem not_isBreakageSol_ex1PaperExact :
    ¬ IsBreakageSol binaryBreakageKernel id (fun u ↦ Real.exp (-u)) ex1PaperExact := by
  intro hsol
  have hderiv := hsol.hasDerivAt le_rfl one_pos
  have heq : Set.EqOn (fun v ↦ 2 * ex1PaperExact 0 v)
      (fun v ↦ 2 * Real.exp (-(1 * v))) (Set.Ioi 1) := fun v _ ↦ by
    dsimp only; rw [ex1PaperExact_apply]; norm_num
  have hbreak : breakageOp binaryBreakageKernel id ex1PaperExact 0 1 = Real.exp (-1) := by
    rw [breakageOp_apply, setIntegral_congr_fun measurableSet_Ioi (eqOn_binary_id _ one_pos),
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_exp_neg_mul one_pos 1, ex1PaperExact_apply, id_eq]
    norm_num; ring
  have hp : HasDerivAt (fun s : ℝ ↦ ex1PaperExact s 1) (-Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 * (1 + s))) (-Real.exp (-1)) 0 :=
      ((hasDerivAt_exp_linear (-1) (-1) 0).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring_nf)).congr_deriv (by norm_num)
    exact ((h1.mul h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply, ex1PaperExact_apply])).congr_deriv
      (by norm_num)
  have huniq := hderiv.unique hp
  rw [hbreak] at huniq; linarith [Real.exp_pos (-1)]

/-- Zeroth moment `μ_0(t) = 1 + t` of the Example 1 exact solution for `0 ≤ t`. -/
theorem densityMoment_zero_ex1Exact {t : ℝ} (ht : 0 ≤ t) :
    densityMoment 0 (ex1Exact t) = 1 + t := by
  have ht1 : 0 < 1 + t := by linarith
  have heq : Set.EqOn (fun u : ℝ ↦ u ^ 0 * ex1Exact t u)
      (fun u : ℝ ↦ (1 + t) ^ 2 * Real.exp (-((1 + t) * u))) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [ex1Exact_apply, pow_zero, one_mul]; ring_nf
  rw [densityMoment_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_exp_neg_mul ht1 0]
  have ht10 : 1 + t ≠ 0 := ht1.ne'; simp only [mul_zero, neg_zero, Real.exp_zero]; field_simp

/-- First moment (volume conservation) `μ_1(t) = 1` of the Example 1 exact solution for `0 ≤ t`. -/
theorem densityMoment_one_ex1Exact {t : ℝ} (ht : 0 ≤ t) :
    densityMoment 1 (ex1Exact t) = 1 := by
  have ht1 : 0 < 1 + t := by linarith
  have heq : Set.EqOn (fun u : ℝ ↦ u ^ 1 * ex1Exact t u)
      (fun u : ℝ ↦ (1 + t) ^ 2 * (u * Real.exp (-((1 + t) * u)))) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [ex1Exact_apply, pow_one]; ring_nf
  rw [densityMoment_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_mul_exp_neg_mul ht1 0]
  have ht10 : 1 + t ≠ 0 := ht1.ne'
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, add_zero]; field_simp

/-- Second moment `μ_2(t) = 2 / (1 + t)` of the Example 1 exact solution for `0 ≤ t`. -/
theorem densityMoment_two_ex1Exact {t : ℝ} (ht : 0 ≤ t) :
    densityMoment 2 (ex1Exact t) = 2 / (1 + t) := by
  have ht1 : 0 < 1 + t := by linarith
  have heq : Set.EqOn (fun u : ℝ ↦ u ^ 2 * ex1Exact t u)
      (fun u : ℝ ↦ (1 + t) ^ 2 * (u ^ 2 * Real.exp (-((1 + t) * u)))) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [ex1Exact_apply]; ring_nf
  rw [densityMoment_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_sq_mul_exp_neg_mul ht1 0]
  have ht10 : 1 + t ≠ 0 := ht1.ne'
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp

private lemma eq_comb3_mul_ex1Term (j k : ℕ) (t : ℝ) :
    (fun u : ℝ ↦ u ^ j * ex1Term (k + 2) t u) = fun u ↦
      ((-t) ^ (k + 2) / ((k + 2).factorial : ℝ)) * (u ^ (j + k + 2) * Real.exp (-u)) +
      ((-t) ^ (k + 2) / ((k + 2).factorial : ℝ) * (-2 * (k + 2 : ℝ))) *
        (u ^ (j + k + 1) * Real.exp (-u)) +
      ((-t) ^ (k + 2) / ((k + 2).factorial : ℝ) * ((k + 2 : ℝ) * (k + 1 : ℝ))) *
        (u ^ (j + k) * Real.exp (-u)) := by
  ext u; rw [ex1Term_add_two]; simp only [pow_add]; ring

private lemma integrableOn_mul_ex1Term (j m : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * ex1Term m t u) (Set.Ioi 0) := by
  match m with
  | 0 => simpa [ex1Term_zero] using integrableOn_pow_mul_exp_neg_Ioi j le_rfl
  | 1 =>
    have heq : (fun u : ℝ ↦ u ^ j * ex1Term 1 t u) =
        fun u ↦ (-t) * (u ^ (j + 1) * Real.exp (-u)) + (2 * t) * (u ^ j * Real.exp (-u)) := by
      ext u; rw [ex1Term_one, pow_succ]; ring
    rw [heq]; exact ((integrableOn_pow_mul_exp_neg_Ioi (j + 1) le_rfl).const_mul _).add
      ((integrableOn_pow_mul_exp_neg_Ioi j le_rfl).const_mul _)
  | k + 2 =>
    rw [eq_comb3_mul_ex1Term]
    exact integrableOn_comb3_pow_exp_neg _ _ _ (j + k + 2) (j + k + 1) (j + k)

/-- Exact `j`-th moment of every DJM term `ex1Term m t`. -/
theorem densityMoment_ex1Term (j m : ℕ) (t : ℝ) :
    densityMoment j (ex1Term m t) =
      match m with
      | 0 => (j.factorial : ℝ)
      | 1 => (-t) * (j.factorial : ℝ) * ((j : ℝ) - 1)
      | k + 2 => (-t) ^ (k + 2) * (((j + k).factorial : ℝ) / ((k + 2).factorial : ℝ)) *
          (j : ℝ) * ((j : ℝ) - 1) := by
  rw [densityMoment_apply]
  match m with
  | 0 => simpa [ex1Term_zero] using integral_pow_mul_exp_neg_Ioi j
  | 1 =>
    have heq : (fun u : ℝ ↦ u ^ j * ex1Term 1 t u) =
        fun u ↦ (-t) * (u ^ (j + 1) * Real.exp (-u)) + (2 * t) * (u ^ j * Real.exp (-u)) := by
      ext u; rw [ex1Term_one, pow_succ]; ring
    rw [heq, integral_add ((integrableOn_pow_mul_exp_neg_Ioi (j + 1) le_rfl).const_mul _)
      ((integrableOn_pow_mul_exp_neg_Ioi j le_rfl).const_mul _),
      integral_const_mul, integral_const_mul, integral_pow_mul_exp_neg_Ioi (j + 1),
      integral_pow_mul_exp_neg_Ioi j, Nat.factorial_succ]; push_cast; ring
  | k + 2 =>
    rw [eq_comb3_mul_ex1Term, integral_Ioi_comb3_pow_exp_neg, Nat.factorial_succ (j + k + 1),
      Nat.factorial_succ (j + k)]
    dsimp only; push_cast; ring

/-- Zeroth moment `μ_0 = 1 + t` of the `n`-th Example 1 DJM partial sum for all `n ≥ 1`. -/
theorem densityMoment_zero_ex1PartialSum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    densityMoment 0 (ex1PartialSum n t) = 1 + t := by
  rw [show ex1PartialSum n t = fun u ↦ ∑ m ∈ Finset.range (n + 1), ex1Term m t u from
      funext (ex1PartialSum_apply n t),
    densityMoment_finset_sum 0 _ _ fun m _ ↦ integrableOn_mul_ex1Term 0 m t]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = k + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun m _ ↦ by rw [densityMoment_ex1Term 0 (m + 2) t]; simp,
    zero_add, densityMoment_ex1Term 0 1 t, densityMoment_ex1Term 0 0 t]
  norm_num [Nat.factorial]; ring

/-- **Exact mass conservation at every truncation order** for Example 1: `μ_1 = 1` for all
`n : ℕ` and `t : ℝ`. -/
theorem densityMoment_one_ex1PartialSum (n : ℕ) (t : ℝ) :
    densityMoment 1 (ex1PartialSum n t) = 1 := by
  rw [show ex1PartialSum n t = fun u ↦ ∑ m ∈ Finset.range (n + 1), ex1Term m t u from
      funext (ex1PartialSum_apply n t),
    densityMoment_finset_sum 1 _ _ fun m _ ↦ integrableOn_mul_ex1Term 1 m t, Finset.sum_range_succ']
  have hzero : ∀ m ∈ Finset.range n, densityMoment 1 (ex1Term (m + 1) t) = 0 := fun m _ ↦ by
    cases m with
    | zero => rw [densityMoment_ex1Term 1 1 t]; norm_num
    | succ k => rw [densityMoment_ex1Term 1 (k + 2) t]; norm_num
  rw [Finset.sum_eq_zero hzero, zero_add, densityMoment_ex1Term 1 0 t]; norm_num [Nat.factorial]

/-- Exact second moment `μ_2 = 2 * ∑ m ≤ n, (-t) ^ m` of the `n`-th Example 1 partial sum. -/
theorem densityMoment_two_ex1PartialSum (n : ℕ) (t : ℝ) :
    densityMoment 2 (ex1PartialSum n t) = 2 * ∑ m ∈ Finset.range (n + 1), (-t) ^ m := by
  rw [show ex1PartialSum n t = fun u ↦ ∑ m ∈ Finset.range (n + 1), ex1Term m t u from
      funext (ex1PartialSum_apply n t),
    densityMoment_finset_sum 2 _ _ fun m _ ↦ integrableOn_mul_ex1Term 2 m t]
  have hterm : ∀ m : ℕ, densityMoment 2 (ex1Term m t) = 2 * (-t) ^ m := fun m ↦ by
    match m with
    | 0 => rw [densityMoment_ex1Term 2 0 t]; norm_num [Nat.factorial]
    | 1 => rw [densityMoment_ex1Term 2 1 t]; norm_num [Nat.factorial]; ring
    | r + 2 =>
      rw [densityMoment_ex1Term 2 (r + 2) t]; dsimp only
      have hr : ((r + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show 2 + r = r + 2 by omega]; norm_num; field_simp
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum]

/-- Convergence of the truncated second moment `densityMoment 2 (ex1PartialSum n t)` to
`2 / (1 + t)` for `|t| < 1`. -/
theorem tendsto_densityMoment_two_ex1PartialSum {t : ℝ} (ht : |t| < 1) :
    Tendsto (fun n ↦ densityMoment 2 (ex1PartialSum n t)) atTop (𝓝 (2 / (1 + t))) := by
  have hgeom : HasSum (fun m : ℕ ↦ (-t) ^ m) (1 / (1 - (-t))) := by
    rw [one_div]; exact hasSum_geometric_of_abs_lt_one (by simpa [abs_neg] using ht)
  have hlim : Tendsto (fun n ↦ 2 * ∑ m ∈ Finset.range (n + 1), (-t) ^ m) atTop
      (𝓝 (2 * (1 / (1 - (-t))))) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hgeom.tendsto_sum_nat).const_mul 2
  rw [show 2 * (1 / (1 - (-t))) = 2 / (1 + t) by ring] at hlim
  exact hlim.congr fun n ↦ (densityMoment_two_ex1PartialSum n t).symm

end Example1

/-! ### 4. Example 2 (`S(v) = v ^ 2`, `B(u, v) = 2 / v`, `c0(u) = exp (-u)`) -/

section Example2

/-- The `m`-th DJM term `c_m(t, u)` for Example 2 (`S(v) = v ^ 2`, `B(u, v) = 2 / v`,
`c_0(u) = e^{-u}`), written in total polynomial-exponential form. -/
def ex2Term (m : ℕ) (t u : ℝ) : ℝ :=
  match m with
  | 0 => Real.exp (-u)
  | k + 1 => (-t) ^ (k + 1) * u ^ (2 * k) * Real.exp (-u) / ((k + 1).factorial : ℝ) *
      (u ^ 2 - 2 * (k + 1 : ℝ) * u - 2 * (k + 1 : ℝ))

/-- Definitional characterization of `Papers.arxiv_2303_17265.ex2Term`. -/
theorem ex2Term_def (m : ℕ) (t u : ℝ) :
    ex2Term m t u = match m with
      | 0 => Real.exp (-u)
      | k + 1 => (-t) ^ (k + 1) * u ^ (2 * k) * Real.exp (-u) / ((k + 1).factorial : ℝ) *
          (u ^ 2 - 2 * (k + 1 : ℝ) * u - 2 * (k + 1 : ℝ)) := rfl

@[simp, grind =] theorem ex2Term_zero (t u : ℝ) : ex2Term 0 t u = Real.exp (-u) := rfl

@[simp, grind =]
theorem ex2Term_succ (k : ℕ) (t u : ℝ) :
    ex2Term (k + 1) t u = (-t) ^ (k + 1) * u ^ (2 * k) * Real.exp (-u) /
      ((k + 1).factorial : ℝ) * (u ^ 2 - 2 * (k + 1 : ℝ) * u - 2 * (k + 1 : ℝ)) := rfl

/-- Exact `zpow` form of `Papers.arxiv_2303_17265.ex2Term` for `u ≠ 0`, matching `semi.tex`
lines 235 and 239. -/
theorem ex2Term_eq_zpow (m : ℕ) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ex2Term m t u =
      (-t) ^ m * u ^ (2 * (m : ℤ) - 2) * Real.exp (-u) / (m.factorial : ℝ) *
        (u ^ 2 - 2 * (m : ℝ) * u - 2 * (m : ℝ)) := by
  match m with
  | 0 =>
    simp only [ex2Term_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_sub, sub_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu; field_simp; ring
  | k + 1 =>
    rw [ex2Term_succ, show 2 * ((k + 1 : ℕ) : ℤ) - 2 = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast; ring

/-- The `n`-th DJM partial sum `∑ m ≤ n, ex2Term m t u` for Example 2. -/
def ex2PartialSum (n : ℕ) (t u : ℝ) : ℝ := ∑ m ∈ Finset.range (n + 1), ex2Term m t u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex2PartialSum`. -/
theorem ex2PartialSum_def (n : ℕ) (t u : ℝ) :
    ex2PartialSum n t u = ∑ m ∈ Finset.range (n + 1), ex2Term m t u := rfl

@[simp, grind =]
theorem ex2PartialSum_apply (n : ℕ) (t u : ℝ) :
    ex2PartialSum n t u = ∑ m ∈ Finset.range (n + 1), ex2Term m t u := rfl

/-- Closed `zpow` partial-sum representation for `u ≠ 0`. -/
theorem ex2PartialSum_eq_zpow (n : ℕ) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ex2PartialSum n t u = ∑ m ∈ Finset.range (n + 1),
      (-t) ^ m * u ^ (2 * (m : ℤ) - 2) * Real.exp (-u) / (m.factorial : ℝ) *
        (u ^ 2 - 2 * (m : ℝ) * u - 2 * (m : ℝ)) :=
  Finset.sum_congr rfl fun m _ ↦ ex2Term_eq_zpow m t hu

private lemma integral_Ioi_ex2_poly (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioi u,
      (v ^ (2 * k + 3) - 2 * (k + 1 : ℝ) * v ^ (2 * k + 2) -
        2 * (k + 1 : ℝ) * v ^ (2 * k + 1)) * Real.exp (-v)) =
      (u ^ (2 * k + 3) + u ^ (2 * k + 2)) * Real.exp (-u) := by
  have hk3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  have hk2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  have hc3 : ((2 * k + 2 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
  have hc2 : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 2 := by push_cast; ring
  have hi1 := integrableOn_pow_sub_mul_exp_neg (2 * k + 2) hu
  have hi2 := integrableOn_pow_sub_mul_exp_neg (2 * k + 1) hu
  have h1 := integral_Ioi_pow_sub_mul_exp_neg (2 * k + 2) hu
  have h2 := integral_Ioi_pow_sub_mul_exp_neg (2 * k + 1) hu
  rw [hk3, hc3] at hi1 h1; rw [hk2, hc2] at hi2 h2
  have heq : (fun v : ℝ ↦
      (v ^ (2 * k + 3) - 2 * (k + 1 : ℝ) * v ^ (2 * k + 2) -
        2 * (k + 1 : ℝ) * v ^ (2 * k + 1)) * Real.exp (-v)) =
      fun v ↦ (v ^ (2 * k + 3) - (2 * (k : ℝ) + 3) * v ^ (2 * k + 2)) * Real.exp (-v) +
        (v ^ (2 * k + 2) - (2 * (k : ℝ) + 2) * v ^ (2 * k + 1)) * Real.exp (-v) := by ext v; ring
  rw [heq, integral_add hi1 hi2, h1, h2]; ring

private lemma breakageOp_ex2Term (m : ℕ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel (fun v ↦ v ^ 2) (ex2Term m) s u =
      match m with
      | 0 => -(Real.exp (-u) * (u ^ 2 - 2 * u - 2))
      | k + 1 => -((-s) ^ (k + 1) * (u ^ (2 * k + 2) * Real.exp (-u) /
          ((k + 1).factorial : ℝ) * (u ^ 2 - 2 * (k + 2 : ℝ) * u - 2 * (k + 2 : ℝ)))) := by
  rw [breakageOp_apply, setIntegral_congr_fun measurableSet_Ioi (eqOn_binary_sq _ hu),
    integral_const_mul]
  match m with
  | 0 =>
    simp only [ex2Term_zero]
    have hmul : (∫ v in Set.Ioi u, v * Real.exp (-v)) = Real.exp (-u) * (1 + u) := by
      simpa only [one_mul, one_pow, div_one] using integral_Ioi_mul_exp_neg_mul one_pos u
    rw [hmul]; ring
  | k + 1 =>
    have hmul : (fun v : ℝ ↦ v * ex2Term (k + 1) s v) =
        fun v ↦ ((-s) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ((v ^ (2 * k + 3) - 2 * (k + 1 : ℝ) * v ^ (2 * k + 2) -
            2 * (k + 1 : ℝ) * v ^ (2 * k + 1)) * Real.exp (-v)) := by
      ext v; rw [ex2Term_succ, show 2 * k + 3 = 2 * k + 1 + 2 by omega,
        show 2 * k + 2 = 2 * k + 1 + 1 by omega, pow_add, pow_add, pow_one, pow_two]; ring
    rw [hmul, integral_const_mul, integral_Ioi_ex2_poly k hu.le, ex2Term_succ,
      show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ (u : ℝ) (2 * k + 2)]; ring

/-- **DJM recurrence for Example 2**: integrating
`breakageOp binaryBreakageKernel (fun v ↦ v ^ 2) (ex2Term m)` in time from `0` to `t` yields
`ex2Term (m + 1) t u` for all `m : ℕ`, `t : ℝ`, and `0 < u`. -/
theorem ex2Term_recurrence (m : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ s in (0 : ℝ)..t,
      breakageOp binaryBreakageKernel (fun v ↦ v ^ 2) (ex2Term m) s u) = ex2Term (m + 1) t u := by
  rw [intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex2Term m s hu]
  match m with
  | 0 =>
    dsimp only; simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ex2Term_succ,
      mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one]; ring
  | k + 1 =>
    dsimp only; rw [integral_neg_pow_mul_const, ex2Term_succ,
      show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ (k + 1)]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hkf : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp; ring

/-- **DJM bridge for Example 2**: for `S(v) = v ^ 2`, `B = binaryBreakageKernel`, and
`c_0(u) = exp (-u)`, `breakageDJMSeq` coincides with `ex2Term` for all `m : ℕ`, `t : ℝ`, and
`0 < u`. -/
theorem breakageDJMSeq_ex2 (m : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageDJMSeq binaryBreakageKernel (fun v ↦ v ^ 2) (fun v ↦ Real.exp (-v)) m t u =
      ex2Term m t u := by
  induction m generalizing t u with
  | zero => simp
  | succ k ih =>
    rw [breakageDJMSeq_succ, intervalIntegral.integral_congr fun s _ ↦
      breakageOp_congr_of_pos (fun τ v hv ↦ ih τ hv) s hu, ex2Term_recurrence k t hu]

/-- **Partial-sum DJM bridge for Example 2**: `breakageDJMSum` agrees with `ex2PartialSum` for
all `n : ℕ`, `t : ℝ`, and `0 < u`. -/
theorem breakageDJMSum_ex2 (n : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageDJMSum binaryBreakageKernel (fun v ↦ v ^ 2) (fun v ↦ Real.exp (-v)) n t u =
      ex2PartialSum n t u := by
  rw [breakageDJMSum_apply, ex2PartialSum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ breakageDJMSeq_ex2 m t hu

/-- Closed-form exact solution `(1 + 2 * t + 2 * t * u) * exp (-u * (1 + t * u))` of Example 2. -/
def ex2Exact (t u : ℝ) : ℝ := (1 + 2 * t + 2 * t * u) * Real.exp (-u * (1 + t * u))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex2Exact`. -/
theorem ex2Exact_def :
    ex2Exact = fun t u ↦ (1 + 2 * t + 2 * t * u) * Real.exp (-u * (1 + t * u)) := rfl

@[simp, grind =]
theorem ex2Exact_apply (t u : ℝ) :
    ex2Exact t u = (1 + 2 * t + 2 * t * u) * Real.exp (-u * (1 + t * u)) := rfl

/-- **Unconditional convergence of the Example 2 DJM series**: for every `t, u : ℝ`,
`∑' m, ex2Term m t u = (1 + 2 * t + 2 * t * u) * exp (-u * (1 + t * u))`. -/
theorem hasSum_ex2Term (t u : ℝ) : HasSum (fun m ↦ ex2Term m t u) (ex2Exact t u) := by
  have hbase := hasSum_exp_neg_mul_series u (-(t * u ^ 2))
  let g₀ : ℕ → ℝ := fun m ↦ Real.exp (-u) * ((-(t * u ^ 2)) ^ m / (m.factorial : ℝ))
  let g₁ : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | k + 1 => (2 * t * (1 + u)) * g₀ k
  have hg₁ : HasSum g₁ ((2 * t * (1 + u)) * (Real.exp (-u) * Real.exp (-(t * u ^ 2)))) :=
    hasSum_shift_one (hbase.mul_left (2 * t * (1 + u)))
  have hterm : (fun m ↦ g₀ m + g₁ m) = fun m ↦ ex2Term m t u := by
    ext m
    match m with
    | 0 => simp [g₀, g₁]
    | k + 1 =>
      simp only [g₀, g₁, ex2Term_succ]
      have hpow0 : (-(t * u ^ 2)) ^ k = (-t) ^ k * u ^ (2 * k) := by
        rw [show -(t * u ^ 2) = (-t) * u ^ 2 by ring, mul_pow, ← pow_mul]
      have hpow1 : (-(t * u ^ 2)) ^ (k + 1) = (-t) ^ (k + 1) * u ^ (2 * k) * u ^ 2 := by
        rw [pow_succ, hpow0, pow_succ (-t) k]; ring
      rw [factorial_div_succ k, hpow0, hpow1, pow_succ (-t) k]
      have hne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; ring
  have hval : Real.exp (-u) * Real.exp (-(t * u ^ 2)) +
      (2 * t * (1 + u)) * (Real.exp (-u) * Real.exp (-(t * u ^ 2))) = ex2Exact t u := by
    rw [ex2Exact_apply, ← Real.exp_add, show -u + -(t * u ^ 2) = -u * (1 + t * u) by ring]; ring
  rw [← hterm, ← hval]; exact hbase.add hg₁

/-- Convergence of the `n`-th partial sum `ex2PartialSum n t u` to `ex2Exact t u` for all
`t, u : ℝ`. -/
theorem tendsto_ex2PartialSum (t u : ℝ) :
    Tendsto (fun n ↦ ex2PartialSum n t u) atTop (𝓝 (ex2Exact t u)) := by
  simpa only [ex2PartialSum_apply] using
    (tendsto_add_atTop_iff_nat 1).mpr (hasSum_ex2Term t u).tendsto_sum_nat

private lemma integrableOn_ex2Exact_tail {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ ↦ 2 * v * ex2Exact t v) (Set.Ioi u) := by
  have hdom : IntegrableOn (fun v : ℝ ↦ (2 * (1 + 2 * t)) * (v ^ 1 * Real.exp (-v)) +
      (4 * t) * (v ^ 2 * Real.exp (-v))) (Set.Ioi u) :=
    ((integrableOn_pow_mul_exp_neg_Ioi 1 hu).const_mul _).add
      ((integrableOn_pow_mul_exp_neg_Ioi 2 hu).const_mul _)
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ 2 * v * ex2Exact t v)
      (volume.restrict (Set.Ioi u)) :=
    (by rw [ex2Exact_def]; fun_prop :
      Continuous fun v : ℝ ↦ 2 * v * ex2Exact t v).aestronglyMeasurable
  refine hdom.mono' hmeas
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv ↦ ?_))
  have hv0 : 0 ≤ v := hu.trans hv.le
  have hexp_le : Real.exp (-v * (1 + t * v)) ≤ Real.exp (-v) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sq_nonneg v)])
  have hlin : 0 ≤ 1 + 2 * t + 2 * t * v := by nlinarith [mul_nonneg ht hv0]
  have hcoeff : 0 ≤ 2 * v * (1 + 2 * t + 2 * t * v) :=
    mul_nonneg (mul_nonneg zero_le_two hv0) hlin
  have hnonneg : 0 ≤ 2 * v * ex2Exact t v := by
    rw [ex2Exact_apply]
    exact mul_nonneg (mul_nonneg zero_le_two hv0) (mul_nonneg hlin (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hnonneg, ex2Exact_apply]
  calc 2 * v * ((1 + 2 * t + 2 * t * v) * Real.exp (-v * (1 + t * v)))
      = (2 * v * (1 + 2 * t + 2 * t * v)) * Real.exp (-v * (1 + t * v)) := by ring
    _ ≤ (2 * v * (1 + 2 * t + 2 * t * v)) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_left hexp_le hcoeff
    _ = (2 * (1 + 2 * t)) * (v ^ 1 * Real.exp (-v)) + (4 * t) * (v ^ 2 * Real.exp (-v)) := by ring

private lemma tendsto_one_add_mul_exp_neg_quad {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun v : ℝ ↦ (1 + v) * Real.exp (-v * (1 + t * v))) atTop (𝓝 0) := by
  have htend : Tendsto (fun v : ℝ ↦ (1 + v) * Real.exp (-v)) atTop (𝓝 0) := by
    have heq : (fun v : ℝ ↦ (1 + v) * Real.exp (-v)) =
        fun v : ℝ ↦ v ^ 0 * Real.exp (-v) + v ^ 1 * Real.exp (-v) := by
      ext v; simp [pow_zero, pow_one]; ring
    rw [heq]; simpa using (tendsto_pow_mul_exp_neg_atTop 0).add (tendsto_pow_mul_exp_neg_atTop 1)
  refine squeeze_zero' ?_ ?_ htend
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sq_nonneg v)])) (by linarith)

private lemma hasDerivAt_exp_neg_quad (t v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x * (1 + t * x)))
      ((-1 - 2 * t * v) * Real.exp (-v * (1 + t * v))) v := by
  have harg : HasDerivAt (fun x : ℝ ↦ -x * (1 + t * x)) (-1 - 2 * t * v) v :=
    ((hasDerivAt_neg v).mul (((hasDerivAt_id' v).const_mul t).const_add 1)).congr_deriv (by ring)
  exact (harg.exp).congr_deriv (by ring)

private lemma integral_Ioi_ex2Exact_birth {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioi u, 2 * v * ex2Exact t v) = 2 * (1 + u) * Real.exp (-u * (1 + t * u)) := by
  let F : ℝ → ℝ := fun v ↦ -2 * (1 + v) * Real.exp (-v * (1 + t * v))
  have hderiv : ∀ v ∈ Set.Ici u, HasDerivAt F (2 * v * ex2Exact t v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (1 + x)) (-2) v :=
      (((hasDerivAt_id' v).const_add 1).const_mul (-2 : ℝ)).congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_exp_neg_quad t v)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp [F])).congr_deriv (by rw [ex2Exact_apply]; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hF : F = fun v ↦ (-2 : ℝ) * ((1 + v) * Real.exp (-v * (1 + t * v))) := by ext v; ring
    rw [hF]; simpa using (tendsto_one_add_mul_exp_neg_quad ht).const_mul (-2 : ℝ)
  have hres :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_ex2Exact_tail ht hu) htend
  rw [hres]; simp only [F]; ring

/-- **Classical PDE solution for Example 2**: `ex2Exact` solves the pure breakage equation with
`B = binaryBreakageKernel`, `S(v) = v ^ 2`, and `c_0(u) = exp (-u)`. -/
theorem isBreakageSol_ex2Exact :
    IsBreakageSol binaryBreakageKernel (fun v ↦ v ^ 2) (fun u ↦ Real.exp (-u)) ex2Exact := by
  rw [isBreakageSol_iff]
  refine ⟨fun t ht u hu ↦ by
      rw [ex2Exact_apply]
      exact mul_nonneg (by nlinarith [mul_nonneg ht hu.le]) (Real.exp_pos _).le,
    fun u _ ↦ by simp [ex2Exact_apply], fun t ht u hu ↦ ?_, fun t ht u hu ↦ ?_⟩
  · exact (integrableOn_ex2Exact_tail ht hu.le).congr_fun
      (fun v hv ↦ by simpa only [mul_assoc] using (eqOn_binary_sq (ex2Exact t) hu hv).symm)
      measurableSet_Ioi
  · have heq : Set.EqOn (fun v ↦ binaryBreakageKernel u v * ex2Exact t v * v ^ 2)
        (fun v ↦ 2 * v * ex2Exact t v) (Set.Ioi u) := fun v hv ↦ by
      simpa only [mul_assoc] using eqOn_binary_sq (ex2Exact t) hu hv
    have hbreak : breakageOp binaryBreakageKernel (fun v ↦ v ^ 2) ex2Exact t u =
        (2 + 2 * u - u ^ 2 - 2 * t * u ^ 2 - 2 * t * u ^ 3) * Real.exp (-u * (1 + t * u)) := by
      rw [breakageOp_apply, setIntegral_congr_fun measurableSet_Ioi heq,
        integral_Ioi_ex2Exact_birth ht hu.le, ex2Exact_apply]; ring
    rw [hbreak]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s + 2 * s * u) (2 + 2 * u) t :=
      ((((hasDerivAt_id' t).const_mul (2 + 2 * u)).add_const 1).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-u * (1 + s * u)))
        (-(u ^ 2) * Real.exp (-u * (1 + t * u))) t :=
      ((hasDerivAt_exp_linear (-u) (-(u ^ 2)) t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring_nf)).congr_deriv (by ring_nf)
    exact ((h1.mul h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply, ex2Exact_apply])).congr_deriv
      (by ring)

private lemma eq_comb3_mul_ex2Term (j m : ℕ) (t : ℝ) :
    (fun u : ℝ ↦ u ^ j * ex2Term (m + 1) t u) = fun u ↦
      ((-t) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (u ^ (j + 2 * m + 2) * Real.exp (-u)) +
      ((-t) ^ (m + 1) / ((m + 1).factorial : ℝ) * (-2 * (m + 1 : ℝ))) *
        (u ^ (j + 2 * m + 1) * Real.exp (-u)) +
      ((-t) ^ (m + 1) / ((m + 1).factorial : ℝ) * (-2 * (m + 1 : ℝ))) *
        (u ^ (j + 2 * m) * Real.exp (-u)) := by
  ext u; rw [ex2Term_succ]; simp only [pow_add]; ring

private lemma integrableOn_mul_ex2Term (j m : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * ex2Term m t u) (Set.Ioi 0) := by
  match m with
  | 0 => simpa [ex2Term_zero] using integrableOn_pow_mul_exp_neg_Ioi j le_rfl
  | k + 1 =>
    rw [eq_comb3_mul_ex2Term]
    exact integrableOn_comb3_pow_exp_neg _ _ _ (j + 2 * k + 2) (j + 2 * k + 1) (j + 2 * k)

private lemma densityMoment_ex2Term_succ (j m : ℕ) (t : ℝ) :
    densityMoment j (ex2Term (m + 1) t) =
      ((-t) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((j + 2 * m + 2).factorial : ℝ) -
          2 * (m + 1 : ℝ) * ((j + 2 * m + 1).factorial : ℝ) -
          2 * (m + 1 : ℝ) * ((j + 2 * m).factorial : ℝ)) := by
  rw [densityMoment_apply, eq_comb3_mul_ex2Term, integral_Ioi_comb3_pow_exp_neg]; ring

/-- Every higher DJM term `ex2Term (m + 1) t` has vanishing first moment (`μ_1 = 0`). -/
theorem densityMoment_one_ex2Term_succ (m : ℕ) (t : ℝ) :
    densityMoment 1 (ex2Term (m + 1) t) = 0 := by
  rw [densityMoment_ex2Term_succ 1 m t, show 1 + 2 * m + 2 = (2 * m + 2) + 1 by omega,
    show 1 + 2 * m + 1 = (2 * m + 1) + 1 by omega, show 1 + 2 * m = 2 * m + 1 by omega,
    Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1)]
  push_cast; ring

/-- **Exact mass conservation at every truncation order** for Example 2: `μ_1 = 1` for all
`n : ℕ` and `t : ℝ`. -/
theorem densityMoment_one_ex2PartialSum (n : ℕ) (t : ℝ) :
    densityMoment 1 (ex2PartialSum n t) = 1 := by
  rw [show ex2PartialSum n t = fun u ↦ ∑ m ∈ Finset.range (n + 1), ex2Term m t u from
      funext (ex2PartialSum_apply n t),
    densityMoment_finset_sum 1 _ _ fun m _ ↦ integrableOn_mul_ex2Term 1 m t, Finset.sum_range_succ',
    Finset.sum_eq_zero fun m _ ↦ densityMoment_one_ex2Term_succ m t, zero_add, densityMoment_apply]
  simpa [ex2Term_zero] using integral_pow_mul_exp_neg_Ioi 1

/-- First moment (volume conservation) `μ_1(t) = 1` of the Example 2 exact solution for `0 ≤ t`. -/
theorem densityMoment_one_ex2Exact {t : ℝ} (ht : 0 ≤ t) :
    densityMoment 1 (ex2Exact t) = 1 := by
  rw [densityMoment_apply]
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ex2Exact t u) (Set.Ioi 0) := by
    have hmul : (fun u : ℝ ↦ u ^ 1 * ex2Exact t u) =
        fun u ↦ (1 / 2 : ℝ) * (2 * u * ex2Exact t u) := by ext u; ring
    rw [hmul]; exact (integrableOn_ex2Exact_tail ht le_rfl).const_mul (1 / 2 : ℝ)
  let H : ℝ → ℝ := fun u ↦ -(1 + u) * Real.exp (-u * (1 + t * u))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt H (u ^ 1 * ex2Exact t u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 + x)) (-1) u :=
      (((hasDerivAt_id' u).const_add 1).neg).congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_exp_neg_quad t u)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp [H])).congr_deriv
      (by rw [ex2Exact_apply, pow_one]; ring)
  have htend : Tendsto H atTop (𝓝 0) := by
    have hH : H = fun u ↦ -(1 : ℝ) * ((1 + u) * Real.exp (-u * (1 + t * u))) := by ext u; ring
    rw [hH]; simpa using (tendsto_one_add_mul_exp_neg_quad ht).const_mul (-(1 : ℝ))
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]; simp [H]

/-- Exact zeroth-moment term formula for `ex2Term (m + 1) t`. -/
theorem densityMoment_zero_ex2Term_succ (m : ℕ) (t : ℝ) :
    densityMoment 0 (ex2Term (m + 1) t) =
      -2 * (-t) ^ (m + 1) * ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
  rw [densityMoment_ex2Term_succ 0 m t, zero_add, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp; ring

/-- Exact second-moment term formula for `ex2Term (m + 1) t`. -/
theorem densityMoment_two_ex2Term_succ (m : ℕ) (t : ℝ) :
    densityMoment 2 (ex2Term (m + 1) t) =
      (-t) ^ (m + 1) * 2 * (m + 2 : ℝ) * ((2 * m + 2).factorial : ℝ) / ((m + 1).factorial : ℝ) := by
  rw [densityMoment_ex2Term_succ 2 m t, show 2 + 2 * m + 2 = (2 * m + 3) + 1 by omega,
    show 2 + 2 * m + 1 = (2 * m + 2) + 1 by omega, show 2 + 2 * m = 2 * m + 2 by omega,
    Nat.factorial_succ (2 * m + 3), Nat.factorial_succ (2 * m + 2)]
  push_cast
  have hmf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp; ring

private lemma factorial_mul_pow_le_factorial_add (k m : ℕ) :
    k.factorial * k ^ m ≤ (k + m).factorial := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]
    calc k.factorial * k ^ r * k ≤ (k + r).factorial * k := Nat.mul_le_mul_right k ih
      _ ≤ (k + r).factorial * (k + r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + r + 1) * (k + r).factorial := mul_comm _ _

/-- **Divergence of the Example 2 second-moment DJM series**: for every `t ≠ 0`, the series
`∑ m, densityMoment 2 (ex2Term m t)` is not summable, explaining why the truncated second moment
diverges from the exact second moment (`semi.tex`, Figure 3(d), line 256). -/
theorem not_summable_densityMoment_two_ex2Term {t : ℝ} (ht : t ≠ 0) :
    ¬ Summable (fun m ↦ densityMoment 2 (ex2Term m t)) := by
  intro hsum
  have htend : Tendsto (fun m ↦ |densityMoment 2 (ex2Term (m + 1) t)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((tendsto_add_atTop_iff_nat 1).mpr hsum.tendsto_atTop_zero).abs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / |t|)
  let m : ℕ := max N M
  have hlt1 : |densityMoment 2 (ex2Term (m + 1) t)| < 1 := by
    simpa [Real.dist_eq, abs_abs] using hN m (le_max_left N M)
  have htm : 1 ≤ |t| * (m + 1 : ℝ) :=
    ((div_le_iff₀ (abs_pos.mpr ht)).mp
      (hM.le.trans (by exact_mod_cast Nat.le_succ_of_le (le_max_right N M)))).trans_eq
      (mul_comm _ _)
  have hfac : ((m + 1).factorial : ℝ) * (m + 1 : ℝ) ^ (m + 1) ≤
      ((2 * m + 2).factorial : ℝ) := by
    have hnat := factorial_mul_pow_le_factorial_add (m + 1) (m + 1)
    rw [show m + 1 + (m + 1) = 2 * m + 2 by omega] at hnat
    exact_mod_cast hnat
  have hge2 : 2 ≤ |densityMoment 2 (ex2Term (m + 1) t)| := by
    rw [densityMoment_two_ex2Term_succ m t, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 2).factorial : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
    have hpow_ge : 1 ≤ (|t| * (m + 1 : ℝ)) ^ (m + 1) := one_le_pow₀ htm
    have hdiv_ge : (m + 1 : ℝ) ^ (m + 1) ≤
        ((2 * m + 2).factorial : ℝ) / ((m + 1).factorial : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))).mpr (by linarith)
    calc (2 : ℝ) ≤ 2 * (m + 2 : ℝ) * (|t| * (m + 1 : ℝ)) ^ (m + 1) := by nlinarith
      _ = |t| ^ (m + 1) * 2 * (m + 2 : ℝ) * (m + 1 : ℝ) ^ (m + 1) := by rw [mul_pow]; ring
      _ ≤ |t| ^ (m + 1) * 2 * (m + 2 : ℝ) *
            (((2 * m + 2).factorial : ℝ) / ((m + 1).factorial : ℝ)) := by gcongr
      _ = |t| ^ (m + 1) * 2 * (m + 2 : ℝ) * ((2 * m + 2).factorial : ℝ) /
            ((m + 1).factorial : ℝ) := by ring
  linarith

end Example2

end

end Papers.arxiv_2303_17265
