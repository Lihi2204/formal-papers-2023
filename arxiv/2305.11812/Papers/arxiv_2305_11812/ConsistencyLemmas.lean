module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.IntervalAndManski
public import Papers.arxiv_2305_11812.LipschitzLP

/-!
# Monotonicity LP, Envelope Stability, Nearest-Overlap Convergence, and Dense Overlap Net

Monotonicity linear program closed form, envelope stability and discretization lemmas, literal
Assumption 3 counterexample, repaired nearest-overlap convergence in probability, and countable
dense overlap net construction for Khan, Saveski, and Ugander (2023), "Off-policy evaluation
beyond overlap: partial identification through smoothness" (`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».overlapSlopeLowerBound`,
  `Papers.«arxiv-2305.11812».psi2HatLip_eq_zero_of_full_overlap`,
  `Papers.«arxiv-2305.11812».psi2HatLipUpper_eq_zero_of_full_overlap`:
  empirical lower bound on $L$ from overlap pairs (`lipschitz_ope.tex:77`) and collapse of the
  no-overlap bounds to zero under full overlap (`contents/app_sims.tex:42`).
- `Papers.«arxiv-2305.11812».IsFeasibleMonoLP`,
  `Papers.«arxiv-2305.11812».IsFeasibleMonoBoundedLP`,
  `Papers.«arxiv-2305.11812».SatisfiesOverlapMonotone`,
  `Papers.«arxiv-2305.11812».sInf_lpObj_eq_psi2HatMono`,
  `Papers.«arxiv-2305.11812».sInf_lpObj_eq_psi2HatMonoBounded`:
  monotonicity linear program (`\label{eq:oracle_lp_mono}`) and closed-form optimality via
  preorder transitivity (`contents/estimator.tex:242-255`).
- `Papers.«arxiv-2305.11812».abs_lpPointwiseLower_sub_le`,
  `Papers.«arxiv-2305.11812».abs_lpPointwiseLower_sub_le_sSup`,
  `Papers.«arxiv-2305.11812».abs_lpPointwiseBoundedLower_sub_le`,
  `Papers.«arxiv-2305.11812».abs_lpPointwiseLower_sub_mcShaneLower_le_two_mul_dist`:
  envelope stability in $\mu$ (`\label{lem:sup_diff}`, Lemma 1) and discretization bound in terms
  of nearest-overlap distance (`\label{lem:max_sup_bound}`, Lemma 2).
- `Papers.«arxiv-2305.11812».lemma3_literal_counterexample`,
  `Papers.«arxiv-2305.11812».overlap_ball_miss_prob_tendsto_zero`,
  `Papers.«arxiv-2305.11812».nnIndex_overlap_dist_prob_tendsto_zero`:
  counterexample to literal Assumption 3(b) (`SatisfiesDensityAssumpLiteral`) for Lemma 3 and
  repaired convergence in probability (`\label{lem:nn_convergence}`, Lemma 3) under
  `SatisfiesOverlapDensity`.
- `Papers.«arxiv-2305.11812».exists_countable_dense_overlap`,
  `Papers.«arxiv-2305.11812».finMcShaneLower`,
  `Papers.«arxiv-2305.11812».tendsto_finMcShaneLower`,
  `Papers.«arxiv-2305.11812».finMcShaneLower_le_lpPointwiseLower_of_balls`:
  countable dense overlap sequence in any Borel pseudometric probability space satisfying
  `SatisfiesOverlapDensity` and monotone finite-prefix approximation to `mcShaneLower`.

## Source correspondence

- `contents/estimator.tex`: Section 3.3 (`\label{eq:oracle_lp_mono}`), Assumption 3
  (`\label{ass:density}`).
- `contents/proofs.tex`: Appendix A.2 (`\label{lem:sup_diff}`, `\label{lem:max_sup_bound}`,
  `\label{lem:nn_convergence}`).
- `contents/app_sims.tex:42`, `lipschitz_ope.tex:77`: full-overlap collapse and empirical slope
  lower bound on $L$.

## Formalization notes

- Assumption 3(b) (`contents/estimator.tex:162`) and the proof of Lemma 3
  (`contents/proofs.tex:239-244`) omit the overlap restriction $\pi_b(X_i) > 0$ inside
  $\mathbb{P}(d(X_i, x) \le \epsilon) > \delta$. Theorem `lemma3_literal_counterexample` exhibits
  a continuous covariate law on $[0, 1]$ satisfying `SatisfiesDensityAssumpLiteral` where an
  isolated overlap point $x = 0$ has zero probability of any observed overlap point falling within
  radius $1/2$. Repaired Lemma 3 holds under `SatisfiesOverlapDensity`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Empirical slope bound, full-overlap collapse, and monotonicity LP -/

section MonotonicityAndBasicProps

variable {𝒳 : Type*}

/-- Empirical pairwise slope lower bound on $L$ over the overlap region (`lipschitz_ope.tex:77`):
whenever $\hat{\mu}$ satisfies Assumption 1 (`SatisfiesOverlapLipschitz`), every pair of observed
overlap points at positive distance satisfies
$|\hat{\mu}(X_i) - \hat{\mu}(X_j)| / d(X_i, X_j) \le L$. -/
theorem overlapSlopeLowerBound [PseudoMetricSpace 𝒳] {π_b μ_hat : 𝒳 → ℝ} {L : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) {i j : Fin n}
    (hi : 0 < π_b (X i)) (hj : 0 < π_b (X j)) (hd : 0 < dist (X i) (X j)) :
    |μ_hat (X i) - μ_hat (X j)| / dist (X i) (X j) ≤ L :=
  (div_le_iff₀ hd).mpr ((satisfiesOverlapLipschitz_iff.mp hLip) i j hi hj)

/-- Under full sample overlap ($\pi_b(X_i) > 0$ for all $i$), the lower Lipschitz partial
identification term `psi2HatLip` vanishes (`contents/app_sims.tex:42`). -/
theorem psi2HatLip_eq_zero_of_full_overlap [PseudoMetricSpace 𝒳] {π_b π_e μ_hat : 𝒳 → ℝ} {L : ℝ}
    {n : ℕ} {X : Fin n → 𝒳} (hfull : ∀ i : Fin n, 0 < π_b (X i)) :
    psi2HatLip π_b π_e μ_hat L X = 0 := by
  rw [psi2HatLip_def]
  exact mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ ↦ by rw [noOverlapInd_of_ne_zero (hfull i).ne', mul_zero])

/-- Under full sample overlap ($\pi_b(X_i) > 0$ for all $i$), the upper Lipschitz partial
identification term `psi2HatLipUpper` vanishes (`contents/app_sims.tex:42`). -/
theorem psi2HatLipUpper_eq_zero_of_full_overlap [PseudoMetricSpace 𝒳] {π_b π_e μ_hat : 𝒳 → ℝ}
    {L : ℝ} {n : ℕ} {X : Fin n → 𝒳} (hfull : ∀ i : Fin n, 0 < π_b (X i)) :
    psi2HatLipUpper π_b π_e μ_hat L X = 0 := by
  rw [psi2HatLipUpper_def]
  exact mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ ↦ by rw [noOverlapInd_of_ne_zero (hfull i).ne', mul_zero])

/-- Assumption 1 analogue for the Section 3.3 monotonicity LP: $\hat{\mu}$ respects the preorder
`r` across observed overlap points (`contents/estimator.tex:250-252`). -/
def SatisfiesOverlapMonotone (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ}
    (X : Fin n → 𝒳) : Prop :=
  ∀ i j : Fin n, 0 < π_b (X i) → 0 < π_b (X j) → r (X i) (X j) → μ_hat (X i) ≤ μ_hat (X j)

/-- Definitional unfolding of `SatisfiesOverlapMonotone`. -/
theorem satisfiesOverlapMonotone_def (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ}
    (X : Fin n → 𝒳) :
    SatisfiesOverlapMonotone r π_b μ_hat X =
      ∀ i j : Fin n, 0 < π_b (X i) → 0 < π_b (X j) → r (X i) (X j) →
        μ_hat (X i) ≤ μ_hat (X j) := by rfl

/-- Equivalence characterization for `SatisfiesOverlapMonotone`. -/
@[simp]
theorem satisfiesOverlapMonotone_iff {r : 𝒳 → 𝒳 → Prop} {π_b μ_hat : 𝒳 → ℝ} {n : ℕ}
    {X : Fin n → 𝒳} :
    SatisfiesOverlapMonotone r π_b μ_hat X ↔
      ∀ i j : Fin n, 0 < π_b (X i) → 0 < π_b (X j) → r (X i) (X j) →
        μ_hat (X i) ≤ μ_hat (X j) := by rfl

/-- Feasibility predicate for the Section 3.3 monotonicity linear program
(`\label{eq:oracle_lp_mono}`, `contents/estimator.tex:247-253`). -/
def IsFeasibleMonoLP (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (t : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, r (X i) (X j) → t i ≤ t j) ∧ ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i)

/-- Definitional unfolding of `IsFeasibleMonoLP`. -/
theorem isFeasibleMonoLP_def (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (t : Fin n → ℝ) :
    IsFeasibleMonoLP r π_b μ_hat X t =
      ((∀ i j : Fin n, r (X i) (X j) → t i ≤ t j) ∧
        ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i)) := by rfl

/-- Equivalence characterization for `IsFeasibleMonoLP`. -/
@[simp]
theorem isFeasibleMonoLP_iff {r : 𝒳 → 𝒳 → Prop} {π_b μ_hat : 𝒳 → ℝ} {n : ℕ} {X : Fin n → 𝒳}
    {t : Fin n → ℝ} :
    IsFeasibleMonoLP r π_b μ_hat X t ↔
      (∀ i j : Fin n, r (X i) (X j) → t i ≤ t j) ∧
        ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i) := by rfl

/-- Feasibility predicate for the bounded monotonicity linear program over
$\mathcal{P}_{\prec}^{\mathrm{mono}} \cap \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$. -/
def IsFeasibleMonoBoundedLP (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) (l u : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (t : Fin n → ℝ) : Prop :=
  IsFeasibleMonoLP r π_b μ_hat X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u

/-- Definitional unfolding of `IsFeasibleMonoBoundedLP`. -/
theorem isFeasibleMonoBoundedLP_def (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) (l u : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (t : Fin n → ℝ) :
    IsFeasibleMonoBoundedLP r π_b μ_hat l u X t =
      (IsFeasibleMonoLP r π_b μ_hat X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u) := by rfl

/-- Equivalence characterization for `IsFeasibleMonoBoundedLP`. -/
@[simp]
theorem isFeasibleMonoBoundedLP_iff {r : 𝒳 → 𝒳 → Prop} {π_b μ_hat : 𝒳 → ℝ} {l u : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} {t : Fin n → ℝ} :
    IsFeasibleMonoBoundedLP r π_b μ_hat l u X t ↔
      IsFeasibleMonoLP r π_b μ_hat X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u := by rfl

/-- Pointwise lower envelope $\sup \{ \hat{\mu}(X_j) \mid \pi_b(X_j) > 0 \land X_j \prec X_i \}$
for the monotonicity LP (`contents/estimator.tex:254-255`). -/
noncomputable def monoPointwiseLower (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (i : Fin n) : ℝ :=
  sSup ((fun j : Fin n ↦ μ_hat (X j)) '' {j | 0 < π_b (X j) ∧ r (X j) (X i)})

/-- Definitional unfolding of `monoPointwiseLower`. -/
theorem monoPointwiseLower_def (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (i : Fin n) :
    monoPointwiseLower r π_b μ_hat X i =
      sSup ((fun j : Fin n ↦ μ_hat (X j)) '' {j | 0 < π_b (X j) ∧ r (X j) (X i)}) := by rfl

/-- Pointwise lower envelope $\sup (\{\ell\} \cup \{ \hat{\mu}(X_j) \mid \pi_b(X_j) > 0 \land
X_j \prec X_i \})$ for the bounded monotonicity LP. -/
noncomputable def monoPointwiseBoundedLower (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) (l : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (i : Fin n) : ℝ :=
  sSup (insert l ((fun j : Fin n ↦ μ_hat (X j)) '' {j | 0 < π_b (X j) ∧ r (X j) (X i)}))

/-- Definitional unfolding of `monoPointwiseBoundedLower`. -/
theorem monoPointwiseBoundedLower_def (r : 𝒳 → 𝒳 → Prop) (π_b μ_hat : 𝒳 → ℝ) (l : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (i : Fin n) :
    monoPointwiseBoundedLower r π_b μ_hat l X i =
      sSup (insert l ((fun j : Fin n ↦ μ_hat (X j)) ''
        {j | 0 < π_b (X j) ∧ r (X j) (X i)})) := by rfl

/-- Closed-form lower estimator for the unbounded monotonicity LP. -/
noncomputable def psi2HatMono (r : 𝒳 → 𝒳 → Prop) (π_b π_e μ_hat : 𝒳 → ℝ) {n : ℕ}
    (X : Fin n → 𝒳) : ℝ :=
  lpObj π_b π_e X (monoPointwiseLower r π_b μ_hat X)

/-- Definitional unfolding of `psi2HatMono`. -/
theorem psi2HatMono_def (r : 𝒳 → 𝒳 → Prop) (π_b π_e μ_hat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatMono r π_b π_e μ_hat X =
      lpObj π_b π_e X (monoPointwiseLower r π_b μ_hat X) := by rfl

/-- Closed-form lower estimator for the bounded monotonicity LP. -/
noncomputable def psi2HatMonoBounded (r : 𝒳 → 𝒳 → Prop) (π_b π_e μ_hat : 𝒳 → ℝ) (l : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) : ℝ :=
  lpObj π_b π_e X (monoPointwiseBoundedLower r π_b μ_hat l X)

/-- Definitional unfolding of `psi2HatMonoBounded`. -/
theorem psi2HatMonoBounded_def (r : 𝒳 → 𝒳 → Prop) (π_b π_e μ_hat : 𝒳 → ℝ) (l : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) :
    psi2HatMonoBounded r π_b π_e μ_hat l X =
      lpObj π_b π_e X (monoPointwiseBoundedLower r π_b μ_hat l X) := by rfl

/-- Feasibility of `monoPointwiseLower` via the no-interaction property of transitive preorders
(`contents/estimator.tex:254-255`) when each sample point has an overlap predecessor. -/
theorem monoPointwiseLower_isFeasible {r : 𝒳 → 𝒳 → Prop} [IsPreorder 𝒳 r] {π_b μ_hat : 𝒳 → ℝ}
    {n : ℕ} {X : Fin n → 𝒳} (hmono : SatisfiesOverlapMonotone r π_b μ_hat X)
    (hpred : ∀ i : Fin n, ∃ j : Fin n, 0 < π_b (X j) ∧ r (X j) (X i)) :
    IsFeasibleMonoLP r π_b μ_hat X (monoPointwiseLower r π_b μ_hat X) := by
  refine ⟨fun i k hik ↦ ?_, fun i hi ↦ ?_⟩
  · rcases hpred i with ⟨j₀, hj₀⟩
    refine csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦ h ▸ ?_
    exact le_csSup (Set.Finite.bddAbove (Set.toFinite _))
      ⟨j, ⟨hj.1, _root_.trans hj.2 hik⟩, rfl⟩
  · refine le_antisymm ?_ ?_
    · exact csSup_le ⟨_, ⟨i, ⟨hi, refl (X i)⟩, rfl⟩⟩
        fun _ ⟨j, hj, h⟩ ↦ h ▸ hmono j i hj.1 hi hj.2
    · exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨i, ⟨hi, refl (X i)⟩, rfl⟩

/-- Closed-form minimum of the unbounded monotonicity LP (`\label{eq:oracle_lp_mono}`). -/
theorem sInf_lpObj_eq_psi2HatMono {r : 𝒳 → 𝒳 → Prop} [IsPreorder 𝒳 r] {π_b π_e μ_hat : 𝒳 → ℝ}
    {n : ℕ} {X : Fin n → 𝒳} (hπe : ∀ x, 0 ≤ π_e x)
    (hmono : SatisfiesOverlapMonotone r π_b μ_hat X)
    (hpred : ∀ i : Fin n, ∃ j : Fin n, 0 < π_b (X j) ∧ r (X j) (X i)) :
    sInf (lpObj π_b π_e X '' {t | IsFeasibleMonoLP r π_b μ_hat X t}) =
      psi2HatMono r π_b π_e μ_hat X := by
  have hfeas := monoPointwiseLower_isFeasible hmono hpred
  have hle : ∀ t, IsFeasibleMonoLP r π_b μ_hat X t →
      psi2HatMono r π_b π_e μ_hat X ≤ lpObj π_b π_e X t := fun t ht ↦ by
    rw [psi2HatMono_def, lpObj_def, lpObj_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hπe (X i)))
      (noOverlapInd_nonneg π_b (X i))
    rcases hpred i with ⟨j₀, hj₀⟩
    refine csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun v ⟨j, hj, hv⟩ ↦ ?_
    linarith [hv, ht.2 j hj.1, ht.1 j i hj.2]
  exact le_antisymm
    (csInf_le ⟨psi2HatMono r π_b π_e μ_hat X, by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
      ⟨_, hfeas, rfl⟩)
    (le_csInf ⟨_, _, hfeas, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht))

/-- Feasibility of `monoPointwiseBoundedLower` for any preorder without predecessor assumptions. -/
theorem monoPointwiseBoundedLower_isFeasible {r : 𝒳 → 𝒳 → Prop} [IsPreorder 𝒳 r]
    {π_b μ_hat : 𝒳 → ℝ} {l u : ℝ} {n : ℕ} {X : Fin n → 𝒳} (hlu : l ≤ u)
    (hmono : SatisfiesOverlapMonotone r π_b μ_hat X)
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    IsFeasibleMonoBoundedLP r π_b μ_hat l u X (monoPointwiseBoundedLower r π_b μ_hat l X) := by
  have hfin (k : Fin n) :
      BddAbove (insert l ((fun j : Fin n ↦ μ_hat (X j)) ''
        {j | 0 < π_b (X j) ∧ r (X j) (X k)})) :=
    (Set.Finite.insert l (Set.toFinite _)).bddAbove
  refine ⟨⟨fun i k hik ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · refine csSup_le ⟨l, Set.mem_insert _ _⟩ fun v hv ↦ ?_
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, rfl⟩
    · exact le_csSup (hfin k) (Set.mem_insert _ _)
    · exact le_csSup (hfin k) (Set.mem_insert_of_mem l ⟨j, ⟨hj.1, _root_.trans hj.2 hik⟩, rfl⟩)
  · refine le_antisymm (csSup_le ⟨l, Set.mem_insert _ _⟩ fun v hv ↦ ?_) ?_
    · rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, rfl⟩
      · exact (hbdd i hi).1
      · exact hmono j i hj.1 hi hj.2
    · exact le_csSup (hfin i) (Set.mem_insert_of_mem l ⟨i, ⟨hi, refl (X i)⟩, rfl⟩)
  · exact le_csSup (hfin i) (Set.mem_insert _ _)
  · refine csSup_le ⟨l, Set.mem_insert _ _⟩ fun v hv ↦ ?_
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, rfl⟩
    · exact hlu
    · exact (hbdd j hj.1).2

/-- Closed-form minimum of the bounded monotonicity LP via preorder transitivity. -/
theorem sInf_lpObj_eq_psi2HatMonoBounded {r : 𝒳 → 𝒳 → Prop} [IsPreorder 𝒳 r]
    {π_b π_e μ_hat : 𝒳 → ℝ} {l u : ℝ} {n : ℕ} {X : Fin n → 𝒳} (hlu : l ≤ u)
    (hπe : ∀ x, 0 ≤ π_e x) (hmono : SatisfiesOverlapMonotone r π_b μ_hat X)
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    sInf (lpObj π_b π_e X '' {t | IsFeasibleMonoBoundedLP r π_b μ_hat l u X t}) =
      psi2HatMonoBounded r π_b π_e μ_hat l X := by
  have hfeas := monoPointwiseBoundedLower_isFeasible hlu hmono hbdd
  have hle : ∀ t, IsFeasibleMonoBoundedLP r π_b μ_hat l u X t →
      psi2HatMonoBounded r π_b π_e μ_hat l X ≤ lpObj π_b π_e X t := fun t ht ↦ by
    rw [psi2HatMonoBounded_def, lpObj_def, lpObj_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hπe (X i)))
      (noOverlapInd_nonneg π_b (X i))
    refine csSup_le ⟨l, Set.mem_insert _ _⟩ fun v hv ↦ ?_
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, rfl⟩
    · exact (ht.2 i).1
    · linarith [ht.1.2 j hj.1, ht.1.1 j i hj.2]
  exact le_antisymm
    (csInf_le ⟨psi2HatMonoBounded r π_b π_e μ_hat l X, by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
      ⟨_, hfeas, rfl⟩)
    (le_csInf ⟨_, _, hfeas, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht))

/-- Concrete two-point instantiation on $\mathbb{R}$ inhabiting `SatisfiesOverlapMonotone`,
`IsFeasibleMonoLP`, and `IsFeasibleMonoBoundedLP`. -/
theorem monoLP_twoPoint_instantiation :
    let π_b : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then 1 / 2 else 0
    let μ_hat : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    let X : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    SatisfiesOverlapMonotone (· ≤ ·) π_b μ_hat X ∧
      IsFeasibleMonoLP (· ≤ ·) π_b μ_hat X (monoPointwiseLower (· ≤ ·) π_b μ_hat X) ∧
      IsFeasibleMonoBoundedLP (· ≤ ·) π_b μ_hat 0 1 X
        (monoPointwiseBoundedLower (· ≤ ·) π_b μ_hat 0 X) := by
  intro π_b μ_hat X
  have hm : SatisfiesOverlapMonotone (· ≤ ·) π_b μ_hat X :=
    satisfiesOverlapMonotone_iff.mpr fun i j _ _ hij ↦
      max_le_max_left 0 (min_le_min_left 1 hij)
  have hpred : ∀ i : Fin 2, ∃ j : Fin 2, 0 < π_b (X j) ∧ X j ≤ X i := fun i ↦
    ⟨0, by norm_num [π_b, X], by fin_cases i <;> norm_num [X]⟩
  have hbdd : ∀ j : Fin 2, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc (0 : ℝ) 1 := fun j _ ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  exact ⟨hm, monoPointwiseLower_isFeasible hm hpred,
    monoPointwiseBoundedLower_isFeasible zero_le_one hm hbdd⟩

end MonotonicityAndBasicProps

/-! ### Envelope stability and discretization bounds (Lemmas 1 and 2) -/

section EnvelopeLemmas

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Lemma 1 (`\label{lem:sup_diff}`, `contents/proofs.tex:179-185`), point-bound form avoiding
totalized `sSup`: if $|\mu_1(X_j) - \mu_2(X_j)| \le B$ on all observed overlap points, then the
finite-sample Lipschitz lower envelopes differ by at most $B$. -/
theorem abs_lpPointwiseLower_sub_le {π_b μ₁ μ₂ : 𝒳 → ℝ} {L B : ℝ} {n : ℕ} {X : Fin n → 𝒳}
    (hov : ∃ j : Fin n, 0 < π_b (X j)) (i : Fin n)
    (hB : ∀ j : Fin n, 0 < π_b (X j) → |μ₁ (X j) - μ₂ (X j)| ≤ B) :
    |lpPointwiseLower π_b μ₁ L X i - lpPointwiseLower π_b μ₂ L X i| ≤ B := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add.mpr (lpPointwiseLower_le hov fun j hj ↦ ?_)
    have h1 := (abs_sub_le_iff.mp (hB j hj)).1
    have h2 := le_lpPointwiseLower (μ_hat := μ₂) (L := L) (X := X) (i := i) hj
    linarith
  · refine sub_le_iff_le_add.mpr (lpPointwiseLower_le hov fun j hj ↦ ?_)
    have h1 := (abs_sub_le_iff.mp (hB j hj)).2
    have h2 := le_lpPointwiseLower (μ_hat := μ₁) (L := L) (X := X) (i := i) hj
    linarith

/-- Lemma 1 (`\label{lem:sup_diff}`, `contents/proofs.tex:179-185`), supremum form:
$\left|\max_{j:\pi_b(X_j)>0}(\mu_1(X_j)-Ld(X_i,X_j)) -
\max_{j:\pi_b(X_j)>0}(\mu_2(X_j)-Ld(X_i,X_j))\right| \le \sup_{x:\pi_b(x)>0}|\mu_1(x)-\mu_2(x)|$. -/
theorem abs_lpPointwiseLower_sub_le_sSup {π_b μ₁ μ₂ : 𝒳 → ℝ} {L : ℝ} {n : ℕ} {X : Fin n → 𝒳}
    (hov : ∃ j : Fin n, 0 < π_b (X j))
    (hbdd : BddAbove ((fun x ↦ |μ₁ x - μ₂ x|) '' overlapSet π_b)) (i : Fin n) :
    |lpPointwiseLower π_b μ₁ L X i - lpPointwiseLower π_b μ₂ L X i| ≤
      sSup ((fun x ↦ |μ₁ x - μ₂ x|) '' overlapSet π_b) :=
  abs_lpPointwiseLower_sub_le hov i fun j hj ↦
    le_csSup hbdd ⟨X j, mem_overlapSet_iff.mpr hj, rfl⟩

/-- Bounded envelope version of Lemma 1 for `lpPointwiseBoundedLower`. -/
theorem abs_lpPointwiseBoundedLower_sub_le {π_b μ₁ μ₂ : 𝒳 → ℝ} {L l B : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} (hov : ∃ j : Fin n, 0 < π_b (X j)) (i : Fin n)
    (hB : ∀ j : Fin n, 0 < π_b (X j) → |μ₁ (X j) - μ₂ (X j)| ≤ B) :
    |lpPointwiseBoundedLower π_b μ₁ L l X i - lpPointwiseBoundedLower π_b μ₂ L l X i| ≤ B := by
  rw [lpPointwiseBoundedLower_def, lpPointwiseBoundedLower_def]
  have h := abs_lpPointwiseLower_sub_le (L := L) hov i hB
  rcases le_total l (lpPointwiseLower π_b μ₁ L X i) with h1 | h1 <;>
    rcases le_total l (lpPointwiseLower π_b μ₂ L X i) with h2 | h2
  · simpa [max_eq_right h1, max_eq_right h2] using h
  · rw [max_eq_right h1, max_eq_left h2]
    rcases hov with ⟨j₀, hj₀⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB j₀ hj₀)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [(abs_sub_le_iff.mp h).1]
  · rw [max_eq_left h1, max_eq_right h2]
    rcases hov with ⟨j₀, hj₀⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB j₀ hj₀)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith [(abs_sub_le_iff.mp h).2]
  · rcases hov with ⟨j₀, hj₀⟩
    simpa [max_eq_left h1, max_eq_left h2] using (abs_nonneg _).trans (hB j₀ hj₀)

/-- General approximate-point lower bound on `lpPointwiseLower` (proof core of Lemma 2 without
requiring supremum attainment): for any $y \in \mathrm{overlapSet}(\pi_b)$ and observed overlap
index $j^*$, $\mu_0(y) - L d(X_i, y) - 2 L d(y, X_{j^*}) \le \mathrm{lpPointwiseLower}_i$. -/
theorem sub_two_mul_dist_le_lpPointwiseLower {π_b μ₀ : 𝒳 → ℝ} {L : ℝ} {n : ℕ} {X : Fin n → 𝒳}
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (hL : 0 ≤ L) {y : 𝒳} (hy : y ∈ overlapSet π_b) {j_star : Fin n} (hj : 0 < π_b (X j_star))
    (i : Fin n) :
    μ₀ y - L * dist (X i) y - 2 * L * dist y (X j_star) ≤ lpPointwiseLower π_b μ₀ L X i := by
  have h1 := le_lpPointwiseLower (μ_hat := μ₀) (L := L) (X := X) (i := i) hj
  have h2 := (abs_sub_le_iff.mp (hLip y hy (X j_star) (mem_overlapSet_iff.mpr hj))).1
  have h3 := mul_le_mul_of_nonneg_left (dist_triangle (X i) y (X j_star)) hL
  linarith

/-- Lemma 2 (`\label{lem:max_sup_bound}`, `contents/proofs.tex:199-209`): when the McShane
supremum $\sup_{x:\pi_b(x)>0}(\mu_{P_0}(x) - L d(X_i, x))$ is attained at $x^*$ in the overlap
region and $j^*$ is an observed overlap point (in particular $j^* = \mathrm{nnIndex}$ closest to
$x^*$), the finite-sample maximum differs from the population supremum by at most
$2 L d(x^*, X_{j^*})$. -/
theorem abs_lpPointwiseLower_sub_mcShaneLower_le_two_mul_dist {π_b μ₀ : 𝒳 → ℝ} {L : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    {i j_star : Fin n} {x_star : 𝒳} (hx_star : x_star ∈ overlapSet π_b)
    (hatt : mcShaneLower π_b μ₀ L (X i) = μ₀ x_star - L * dist (X i) x_star)
    (hj_star : 0 < π_b (X j_star)) :
    |lpPointwiseLower π_b μ₀ L X i - mcShaneLower π_b μ₀ L (X i)| ≤
      2 * L * dist x_star (X j_star) := by
  have hle : lpPointwiseLower π_b μ₀ L X i ≤ mcShaneLower π_b μ₀ L (X i) :=
    lpPointwiseLower_le ⟨j_star, hj_star⟩ fun j hj ↦
      le_mcShaneLower ⟨x_star, hx_star⟩ hL hLip (mem_overlapSet_iff.mpr hj)
  have hge := sub_two_mul_dist_le_lpPointwiseLower hLip hL hx_star hj_star i
  rw [← hatt] at hge
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

end EnvelopeLemmas

/-! ### Erratum 1 counterexample and repaired Lemma 3 (`\label{lem:nn_convergence}`) -/

section Lemma3AndCounterexample

/-- Erratum 1 counterexample (`contents/estimator.tex:160-163`, `contents/proofs.tex:222-245`):
on $X \sim \mathrm{Unif}([0, 1])$ with $\pi_b(x) = \frac{1}{2}\mathbf{1}_{\{0\} \cup [3/4, 1]}(x)$,
literal Assumption 3 (`SatisfiesDensityAssumpLiteral`) holds everywhere on `overlapSet π_b`, yet
at the overlap point $x = 0$ and $\epsilon = 1/2$, with probability $1$ no i.i.d. sample point in
the overlap region ever falls within distance $1/2$ of $0$, so the probability that the closest
observed overlap point has distance $> 1/2$ from $0$ is at least $1 / 4 \not\to 0$. -/
theorem lemma3_literal_counterexample :
    let P_X : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P₀ : Measure (ℝ × ℝ) := P_X.map (fun x : ℝ ↦ (x, (0 : ℝ)))
    let π_b : ℝ → ℝ := fun x ↦ if x = 0 ∨ x ∈ Set.Icc (3 / 4 : ℝ) 1 then 1 / 2 else 0
    let P_inf : Measure (ℕ → ℝ × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀
    IsProbabilityMeasure P₀ ∧
      0 < π_b 0 ∧
      SatisfiesDensityAssumpLiteral (P₀.map Prod.fst) π_b ∧
      ¬ SatisfiesOverlapDensity (P₀.map Prod.fst) π_b ∧
      (∀ n : ℕ, P_inf.real {ω | ∃ j : Fin n, 0 < π_b (ω j).1 ∧ dist (0 : ℝ) (ω j).1 ≤ 1 / 2} =
        0) ∧
      ¬ Tendsto (fun n : ℕ ↦ P_inf.real {ω | (∃ j : Fin n, 0 < π_b (ω j).1) ∧
          ∀ j : Fin n, 0 < π_b (ω j).1 → (1 / 2 : ℝ) < dist (0 : ℝ) (ω j).1})
        atTop (𝓝 0) := by
  intro P_X P₀ π_b P_inf
  have hPX_prob : IsProbabilityMeasure P_X := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hm0 : Measurable (fun x : ℝ ↦ (x, (0 : ℝ))) := measurable_id.prodMk measurable_const
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr hPX_prob
  have hfst : P₀.map Prod.fst = P_X := by
    dsimp only [P₀]
    rw [Measure.map_map measurable_fst hm0, show (Prod.fst ∘ fun x : ℝ ↦ (x, (0 : ℝ))) = id
      from rfl, Measure.map_id]
  have hπb_meas : Measurable π_b := by
    have hs : MeasurableSet {x : ℝ | x = 0 ∨ x ∈ Set.Icc (3 / 4 : ℝ) 1} :=
      (measurableSet_singleton (0 : ℝ)).union measurableSet_Icc
    exact Measurable.ite hs measurable_const measurable_const
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [π_b]; split_ifs <;> constructor <;> norm_num
  have hobs_prob : IsProbabilityMeasure (obsLaw π_b P₀) :=
    isProbabilityMeasure_obsLaw hπb_meas hπb_Icc
  have hobs_fst : (obsLaw π_b P₀).map Prod.fst = P_X := by
    rw [obsLaw_map_fst hπb_meas hπb_Icc, hfst]
  have hπ0 : 0 < π_b 0 := by simp [π_b]
  have hlit : SatisfiesDensityAssumpLiteral (P₀.map Prod.fst) π_b := by
    rw [hfst, satisfiesDensityAssumpLiteral_def]
    intro x hx
    right
    intro ε hε
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [π_b] at hx
      split_ifs at hx with h
      · rcases h with rfl | hI
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨by linarith [hI.1], hI.2⟩
      · exact absurd hx (lt_irrefl 0)
    refine ⟨min (1 / 2) ε / 2, by positivity, ?_⟩
    by_cases hx_half : x ≤ 1 / 2
    · have hsub : Set.Icc x (x + min (1 / 2) ε) ⊆ {y : ℝ | dist y x ≤ ε} := fun y hy ↦ by
        rw [Set.mem_ofPred_eq, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2, min_le_right (1 / 2) ε]
      have hsub_01 : Set.Icc x (x + min (1 / 2) ε) ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨by linarith [hx_mem.1, hy.1], by linarith [hy.2, min_le_left (1 / 2) ε]⟩
      have hvol : P_X.real (Set.Icc x (x + min (1 / 2) ε)) = min (1 / 2) ε := by
        dsimp only [P_X]
        rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr hsub_01, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.toReal_ofReal (by positivity)]
      calc min (1 / 2) ε / 2 < min (1 / 2) ε := half_lt_self (by positivity)
        _ = P_X.real (Set.Icc x (x + min (1 / 2) ε)) := hvol.symm
        _ ≤ P_X.real {y : ℝ | dist y x ≤ ε} := measureReal_mono hsub
    · have hsub : Set.Icc (x - min (1 / 2) ε) x ⊆ {y : ℝ | dist y x ≤ ε} := fun y hy ↦ by
        rw [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.1, min_le_right (1 / 2) ε]
      have hsub_01 : Set.Icc (x - min (1 / 2) ε) x ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨by linarith [hy.1, min_le_left (1 / 2) ε], by linarith [hy.2, hx_mem.2]⟩
      have hvol : P_X.real (Set.Icc (x - min (1 / 2) ε) x) = min (1 / 2) ε := by
        dsimp only [P_X]
        rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr hsub_01, Real.volume_Icc, sub_sub_cancel,
          ENNReal.toReal_ofReal (by positivity)]
      calc min (1 / 2) ε / 2 < min (1 / 2) ε := half_lt_self (by positivity)
        _ = P_X.real (Set.Icc (x - min (1 / 2) ε) x) := hvol.symm
        _ ≤ P_X.real {y : ℝ | dist y x ≤ ε} := measureReal_mono hsub
  have hsmall_zero : P_X {y : ℝ | dist y 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b y} = 0 := by
    have hsub : {y : ℝ | dist y 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b y} ⊆ {(0 : ℝ)} := by
      intro y ⟨hd, hy⟩
      rw [Real.dist_eq, sub_zero] at hd
      dsimp only [π_b] at hy
      split_ifs at hy with h
      · rcases h with rfl | hI
        · rfl
        · exfalso; linarith [(abs_le.mp hd).2, hI.1]
      · exact absurd hy (lt_irrefl 0)
    have h0 : P_X {(0 : ℝ)} = 0 := by
      dsimp only [P_X]
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    exact measure_mono_null hsub h0
  have hnot_ov : ¬ SatisfiesOverlapDensity (P₀.map Prod.fst) π_b := by
    rw [hfst, satisfiesOverlapDensity_def]
    intro hovd
    rcases hovd 0 hπ0 with hatom | hball
    · have h0 : P_X {(0 : ℝ)} = 0 := by
        dsimp only [P_X]
        rw [Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      exact absurd hatom (by simp [h0])
    · rcases hball (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
      rw [measureReal_def, hsmall_zero, ENNReal.toReal_zero] at hδ
      linarith
  have hzero_n : ∀ n : ℕ,
      P_inf.real {ω | ∃ j : Fin n, 0 < π_b (ω j).1 ∧ dist (0 : ℝ) (ω j).1 ≤ 1 / 2} = 0 := by
    intro n
    have hsub : {ω : ℕ → ℝ × Bool × ℝ |
        ∃ j : Fin n, 0 < π_b (ω j).1 ∧ dist (0 : ℝ) (ω j).1 ≤ 1 / 2} ⊆
        ⋃ j : Fin n, {ω | dist (ω j).1 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b (ω j).1} := by
      rintro ω ⟨j, hj1, hj2⟩
      exact Set.mem_iUnion.mpr ⟨j, by rw [dist_comm]; exact hj2, hj1⟩
    have hj0 (j : Fin n) : P_inf {ω | dist (ω j).1 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b (ω j).1} = 0 := by
      have hm_set : MeasurableSet {y : ℝ | dist y 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b y} :=
        (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const).inter
          (measurableSet_lt measurable_const hπb_meas)
      have heq : {ω : ℕ → ℝ × Bool × ℝ | dist (ω j).1 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b (ω j).1} =
          (Prod.fst ∘ fun ω : ℕ → ℝ × Bool × ℝ ↦ ω j) ⁻¹'
            {y : ℝ | dist y 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b y} := rfl
      rw [heq, ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply (j : ℕ))) hm_set,
        ← Measure.map_map measurable_fst (measurable_pi_apply (j : ℕ)),
        Measure.infinitePi_map_eval, hobs_fst, hsmall_zero]
    have hunion0 : P_inf (⋃ j : Fin n, {ω | dist (ω j).1 0 ≤ (1 / 2 : ℝ) ∧ 0 < π_b (ω j).1}) =
        0 := measure_iUnion_null hj0
    rw [measureReal_def, measure_mono_null hsub hunion0, ENNReal.toReal_zero]
  refine ⟨hP₀_prob, hπ0, hlit, hnot_ov, hzero_n, ?_⟩
  intro htend
  have hmono_ev : ∀ n : ℕ, 1 ≤ n →
      (1 / 4 : ℝ) ≤ P_inf.real {ω | (∃ j : Fin n, 0 < π_b (ω j).1) ∧
        ∀ j : Fin n, 0 < π_b (ω j).1 → (1 / 2 : ℝ) < dist (0 : ℝ) (ω j).1} := by
    intro n hn
    let A : Set (ℕ → ℝ × Bool × ℝ) := {ω | (ω 0).1 ∈ Set.Icc (3 / 4 : ℝ) 1}
    let B : Set (ℕ → ℝ × Bool × ℝ) :=
      {ω | ∃ j : Fin n, 0 < π_b (ω j).1 ∧ dist (0 : ℝ) (ω j).1 ≤ 1 / 2}
    have hAB : A \ B ⊆ {ω | (∃ j : Fin n, 0 < π_b (ω j).1) ∧
        ∀ j : Fin n, 0 < π_b (ω j).1 → (1 / 2 : ℝ) < dist (0 : ℝ) (ω j).1} := by
      rintro ω ⟨hA, hnotB⟩
      have h0_pos : 0 < π_b (ω 0).1 := by
        dsimp only [π_b]
        split_ifs with h
        · norm_num
        · exact absurd (Or.inr hA) h
      refine ⟨⟨⟨0, hn⟩, h0_pos⟩, fun j hj ↦ ?_⟩
      by_contra hle
      exact hnotB ⟨j, hj, not_lt.mp hle⟩
    have hA_eq : P_inf.real A = 1 / 4 := by
      have heq : A = (Prod.fst ∘ fun ω : ℕ → ℝ × Bool × ℝ ↦ ω 0) ⁻¹' Set.Icc (3 / 4 : ℝ) 1 := rfl
      rw [measureReal_def, heq,
        ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply 0)) measurableSet_Icc,
        ← Measure.map_map measurable_fst (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, hobs_fst]
      dsimp only [P_X]
      have hIcc_sub : Set.Icc (3 / 4 : ℝ) 1 ⊆ Set.Icc 0 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hIcc_sub,
        Real.volume_Icc]
      norm_num
    have hA_le : P_inf.real A ≤ P_inf.real (A \ B) + P_inf.real B := by
      have hsub_u : A ⊆ (A \ B) ∪ B := fun ω hω ↦ by by_cases h : ω ∈ B <;> simp [hω, h]
      calc P_inf.real A ≤ P_inf.real ((A \ B) ∪ B) := measureReal_mono hsub_u
        _ ≤ P_inf.real (A \ B) + P_inf.real B := measureReal_union_le _ _
    have hB0 : P_inf.real B = 0 := hzero_n n
    linarith [measureReal_mono (μ := P_inf) hAB]
  rcases (Metric.tendsto_atTop.mp htend) (1 / 8) (by norm_num) with ⟨N, hN⟩
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  linarith [hmono_ev (max N 1) (le_max_right N 1)]

private lemma overlap_ball_real_pos {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {π_b : 𝒳 → ℝ}
    (hdens : SatisfiesOverlapDensity P_X π_b) {x : 𝒳} (hx : x ∈ overlapSet π_b) {ε : ℝ}
    (hε : 0 < ε) :
    0 < P_X.real {y : 𝒳 | dist y x ≤ ε ∧ 0 < π_b y} := by
  have hx_pos : 0 < π_b x := mem_overlapSet_iff.mp hx
  rw [satisfiesOverlapDensity_def] at hdens
  rcases hdens x hx_pos with hatom | hball
  · have hpos : 0 < P_X {y : 𝒳 | dist y x ≤ ε ∧ 0 < π_b y} :=
      hatom.trans_le (measure_mono fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨by simp [hε.le], hx_pos⟩)
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top P_X _)
  · rcases hball ε hε with ⟨δ, hδ_pos, hδ⟩
    exact hδ_pos.trans hδ

/-- Repaired Lemma 3 (`\label{lem:nn_convergence}`, `contents/proofs.tex:222-245`), cylinder-miss
form: under `SatisfiesOverlapDensity`, for any $x \in \mathrm{overlapSet}(\pi_b)$ and
$\epsilon > 0$, the probability that none of the first $n$ i.i.d. observations lies in
$\{y \mid \pi_b(y) > 0 \land d(x, y) \le \epsilon\}$ converges to $0$ exponentially fast. -/
theorem overlap_ball_miss_prob_tendsto_zero {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) (hπ_Icc : ∀ y, π_b y ∈ Set.Icc (0 : ℝ) 1)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b) {x : 𝒳} (hx : x ∈ overlapSet π_b)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
      {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist x (ω j).1 ≤ ε)}) atTop (𝓝 0) := by
  let μ : Measure (𝒳 × Bool × ℝ) := obsLaw π_b P₀
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw hπb hπ_Icc
  let P_inf : Measure (ℕ → 𝒳 × Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let B_X : Set 𝒳 := {y : 𝒳 | dist y x ≤ ε ∧ 0 < π_b y}
  have hBX_meas : MeasurableSet B_X :=
    (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const).inter
      (measurableSet_lt measurable_const hπb)
  let B : Set (𝒳 × Bool × ℝ) := Prod.fst ⁻¹' B_X
  have hB_meas : MeasurableSet B := hBX_meas.preimage measurable_fst
  have hB_pos : 0 < μ.real B := by
    have hmap : μ B = (P₀.map Prod.fst) B_X := by
      rw [← Measure.map_apply measurable_fst hBX_meas, obsLaw_map_fst hπb hπ_Icc]
    rw [measureReal_def, hmap, ← measureReal_def]
    exact overlap_ball_real_pos hdens hx hε
  have hBc_lt : μ.real Bᶜ < 1 := by
    rw [measureReal_compl hB_meas, probReal_univ]
    linarith
  have hBc_nn : 0 ≤ μ.real Bᶜ := measureReal_nonneg
  have heq (n : ℕ) : P_inf.real {ω | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist x (ω j).1 ≤ ε)} =
      (μ.real Bᶜ) ^ n := by
    have hset : {ω : ℕ → 𝒳 × Bool × ℝ | ∀ j : Fin n, ¬ (0 < π_b (ω j).1 ∧ dist x (ω j).1 ≤ ε)} =
        (Finset.range n : Set ℕ).pi (fun _ ↦ Bᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, B, B_X,
        Set.mem_compl_iff, Set.mem_preimage]
      refine ⟨fun h k hk ↦ ?_, fun h j ↦ ?_⟩
      · intro hmem
        exact h ⟨k, hk⟩ ⟨hmem.2, by rw [dist_comm]; exact hmem.1⟩
      · intro hmem
        exact h j.1 j.2 ⟨by rw [dist_comm]; exact hmem.2, hmem.1⟩
    rw [measureReal_def, hset, Measure.infinitePi_pi _ (fun _ _ ↦ hB_meas.compl),
      Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hBc_nn hBc_lt).congr fun n ↦ (heq n).symm

/-- Repaired Lemma 3 (`\label{lem:nn_convergence}`, `contents/proofs.tex:222-245`), nearest-overlap
minimizer form: for any fixed $x \in \mathrm{overlapSet}(\pi_b)$ and any sequence of overlap
distance minimizers $j^*_n(\omega) \in \arg\min_{j:\pi_b(X_j)>0} d(X_j, x)$, the probability that
$d(x, X_{j^*_n}) > \epsilon$ converges to $0$ as $n \to \infty$. -/
theorem nnIndex_overlap_dist_prob_tendsto_zero {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P₀]
    {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) (hπ_Icc : ∀ y, π_b y ∈ Set.Icc (0 : ℝ) 1)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b) {x : 𝒳} (hx : x ∈ overlapSet π_b)
    (j_star : ∀ n : ℕ, (ℕ → 𝒳 × Bool × ℝ) → Fin (n + 1))
    (hmin : ∀ (n : ℕ) (ω : ℕ → 𝒳 × Bool × ℝ) (j : Fin (n + 1)), 0 < π_b (ω j).1 →
      0 < π_b (ω (j_star n ω)).1 ∧ dist (ω (j_star n ω)).1 x ≤ dist (ω j).1 x)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ obsLaw π_b P₀).real
      {ω | ε < dist x (ω (j_star n ω)).1}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb hπ_Icc
  have hmiss := (overlap_ball_miss_prob_tendsto_zero hπb hπ_Icc hdens hx hε).comp
    (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmiss
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω j ⟨hj_pos, hj_le⟩ ↦ ?_
  have hm := (hmin n ω j hj_pos).2
  rw [dist_comm] at hj_le
  have hω' : ε < dist (ω (j_star n ω)).1 x := by rw [dist_comm]; exact hω
  exact absurd (hm.trans hj_le) (not_le.mpr hω')

end Lemma3AndCounterexample

/-! ### Countable dense overlap net and monotone McShane approximation -/

section SeparableOverlap

private lemma card_le_of_pairwise_separated {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) {r : ℝ} (hr : 0 < r) {m : ℕ}
    {S : Finset 𝒳}
    (hS_mass : ∀ u ∈ S,
      (1 : ℝ) / (m + 1 : ℝ) ≤ P_X.real {z : 𝒳 | dist z u ≤ r / 3 ∧ 0 < π_b z})
    (hS_sep : (S : Set 𝒳).Pairwise (fun u v ↦ r < dist u v)) :
    S.card ≤ m + 1 := by
  let B : 𝒳 → Set 𝒳 := fun u ↦ {z : 𝒳 | dist z u ≤ r / 3 ∧ 0 < π_b z}
  have hB_meas (u : 𝒳) : MeasurableSet (B u) :=
    (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const).inter
      (measurableSet_lt measurable_const hπb)
  have hdisj : (S : Set 𝒳).PairwiseDisjoint B := by
    intro u hu v hv huv
    refine Set.disjoint_left.mpr fun z hzu hzv ↦ ?_
    have hlt : dist u v < r := by
      calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
        _ = dist z u + dist z v := by rw [dist_comm u z]
        _ ≤ r / 3 + r / 3 := add_le_add hzu.1 hzv.1
        _ < r := by linarith
    exact absurd (hS_sep hu hv huv) (not_lt.mpr hlt.le)
  have hsum_le : ∑ u ∈ S, P_X.real (B u) ≤ 1 := by
    have h1 : P_X (⋃ u ∈ S, B u) = ∑ u ∈ S, P_X (B u) :=
      measure_biUnion_finset hdisj fun u _ ↦ hB_meas u
    have hfin_u (u : 𝒳) : P_X (B u) ≠ ⊤ := measure_ne_top P_X _
    have hreal : P_X.real (⋃ u ∈ S, B u) = ∑ u ∈ S, P_X.real (B u) := by
      simp only [measureReal_def, h1]
      exact ENNReal.toReal_sum fun u _ ↦ hfin_u u
    calc ∑ u ∈ S, P_X.real (B u) = P_X.real (⋃ u ∈ S, B u) := hreal.symm
      _ ≤ P_X.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have hlb : (S.card : ℝ) * (1 / (m + 1 : ℝ)) ≤ ∑ u ∈ S, P_X.real (B u) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hS_mass
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hcard_real : (S.card : ℝ) ≤ m + 1 := by
    have := hlb.trans hsum_le
    rwa [mul_one_div, div_le_one hm_pos] at this
  exact_mod_cast hcard_real

private lemma exists_finset_net_on_level {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    let A := {y ∈ overlapSet π_b |
      (1 : ℝ) / (m + 1 : ℝ) ≤ P_X.real {z : 𝒳 | dist z y ≤ r / 3 ∧ 0 < π_b z}}
    ∃ F : Finset 𝒳, (F : Set 𝒳) ⊆ A ∧ ∀ y ∈ A, ∃ u ∈ F, dist y u ≤ r := by
  classical
  intro A
  suffices ∀ rem : ℕ, ∀ S : Finset 𝒳, (S : Set 𝒳) ⊆ A →
      (S : Set 𝒳).Pairwise (fun u v ↦ r < dist u v) → m + 1 - S.card ≤ rem →
      ∃ F : Finset 𝒳, (F : Set 𝒳) ⊆ A ∧ ∀ y ∈ A, ∃ u ∈ F, dist y u ≤ r by
    exact this (m + 1) ∅ (by simp) (by simp) (by simp)
  intro rem
  induction rem with
  | zero =>
    intro S hS_sub hS_sep hrem
    refine ⟨S, hS_sub, fun y hy ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hy_notMem : y ∉ S := fun hyS ↦ by
      have := hno y hyS; simp at this; linarith
    let S' := insert y S
    have hS'_sub : (S' : Set 𝒳) ⊆ A := by
      rw [Finset.coe_insert]; exact Set.insert_subset hy hS_sub
    have hS'_sep : (S' : Set 𝒳).Pairwise (fun u v ↦ r < dist u v) := by
      rw [Finset.coe_insert]
      exact hS_sep.insert fun u hu _ ↦ ⟨hno u hu, by rw [dist_comm]; exact hno u hu⟩
    have hcard := card_le_of_pairwise_separated hπb hr (fun u hu ↦ (hS'_sub hu).2) hS'_sep
    rw [Finset.card_insert_of_notMem hy_notMem] at hcard
    omega
  | succ rem ih =>
    intro S hS_sub hS_sep hrem
    by_cases hcov : ∀ y ∈ A, ∃ u ∈ S, dist y u ≤ r
    · exact ⟨S, hS_sub, hcov⟩
    · push Not at hcov
      rcases hcov with ⟨y, hyA, hy_far⟩
      have hy_notMem : y ∉ S := fun hyS ↦ by
        have := hy_far y hyS; simp at this; linarith
      let S' := insert y S
      have hS'_sub : (S' : Set 𝒳) ⊆ A := by
        rw [Finset.coe_insert]; exact Set.insert_subset hyA hS_sub
      have hS'_sep : (S' : Set 𝒳).Pairwise (fun u v ↦ r < dist u v) := by
        rw [Finset.coe_insert]
        exact hS_sep.insert fun u hu _ ↦ ⟨hy_far u hu, by rw [dist_comm]; exact hy_far u hu⟩
      have hcard := card_le_of_pairwise_separated hπb hr (fun u hu ↦ (hS'_sub hu).2) hS'_sep
      rw [Finset.card_insert_of_notMem hy_notMem] at hcard
      refine ih S' hS'_sub hS'_sep ?_
      rw [Finset.card_insert_of_notMem hy_notMem]
      omega

/-- Under `SatisfiesOverlapDensity`, every nonempty `overlapSet π_b` in an arbitrary Borel
pseudometric probability space admits a countable dense sequence `q : ℕ → 𝒳` inside
`overlapSet π_b` (without assuming `SecondCountableTopology 𝒳`). -/
theorem exists_countable_dense_overlap {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {π_b : 𝒳 → ℝ}
    (hπb : Measurable π_b) (hov : (overlapSet π_b).Nonempty)
    (hdens : SatisfiesOverlapDensity P_X π_b) :
    ∃ q : ℕ → 𝒳, (∀ m, q m ∈ overlapSet π_b) ∧
      ∀ y ∈ overlapSet π_b, ∀ r > 0, ∃ m, dist y (q m) ≤ r := by
  have hnet (p : ℕ × ℕ) :
      let r := (1 : ℝ) / (p.1 + 1 : ℝ)
      let A := {y ∈ overlapSet π_b |
        (1 : ℝ) / (p.2 + 1 : ℝ) ≤ P_X.real {z : 𝒳 | dist z y ≤ r / 3 ∧ 0 < π_b z}}
      ∃ F : Finset 𝒳, (F : Set 𝒳) ⊆ A ∧ ∀ y ∈ A, ∃ u ∈ F, dist y u ≤ r :=
    exists_finset_net_on_level hπb (by positivity) p.2
  choose F hF_sub hF_cov using hnet
  rcases hov with ⟨y₀, hy₀⟩
  let U : Set 𝒳 := insert y₀ (⋃ p : ℕ × ℕ, (F p : Set 𝒳))
  have hU_cnt : U.Countable :=
    (Set.countable_iUnion fun p ↦ (F p).countable_toSet).insert y₀
  have hU_ne : U.Nonempty := ⟨y₀, Set.mem_insert _ _⟩
  have hU_ov : U ⊆ overlapSet π_b := by
    refine Set.insert_subset hy₀ (Set.iUnion_subset fun p u hu ↦ ?_)
    exact (hF_sub p hu).1
  rcases hU_cnt.exists_eq_range hU_ne with ⟨q, hq_eq⟩
  refine ⟨q, fun m ↦ hU_ov (hq_eq ▸ ⟨m, rfl⟩), fun y hy r hr ↦ ?_⟩
  rcases exists_nat_one_div_lt hr with ⟨k, hk⟩
  have hrk_pos : 0 < (1 : ℝ) / (k + 1 : ℝ) / 3 := by positivity
  have hmass_pos := overlap_ball_real_pos hdens hy hrk_pos
  rcases exists_nat_one_div_lt hmass_pos with ⟨m, hm⟩
  have hy_mem : y ∈ {y' ∈ overlapSet π_b |
      (1 : ℝ) / (m + 1 : ℝ) ≤
        P_X.real {z : 𝒳 | dist z y' ≤ (1 : ℝ) / (k + 1 : ℝ) / 3 ∧ 0 < π_b z}} :=
    ⟨hy, hm.le⟩
  rcases hF_cov (k, m) y hy_mem with ⟨u, huF, hdu⟩
  have huU : u ∈ Set.range q :=
    hq_eq ▸ Set.mem_insert_of_mem y₀ (Set.mem_iUnion.mpr ⟨(k, m), huF⟩)
  rcases huU with ⟨idx, rfl⟩
  exact ⟨idx, hdu.trans hk.le⟩

/-- Finite-prefix lower McShane approximation $\max_{0 \le m \le M} (\mu_0(q_m) - L d(x, q_m))$
along a dense overlap sequence `q : ℕ → 𝒳`. -/
noncomputable def finMcShaneLower {𝒳 : Type*} [PseudoMetricSpace 𝒳] (q : ℕ → 𝒳)
    (μ₀ : 𝒳 → ℝ) (L : ℝ) (M : ℕ) (x : 𝒳) : ℝ :=
  (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun m ↦ μ₀ (q m) - L * dist x (q m)

/-- Definitional unfolding of `finMcShaneLower`. -/
theorem finMcShaneLower_def {𝒳 : Type*} [PseudoMetricSpace 𝒳] (q : ℕ → 𝒳)
    (μ₀ : 𝒳 → ℝ) (L : ℝ) (M : ℕ) (x : 𝒳) :
    finMcShaneLower q μ₀ L M x =
      (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        fun m ↦ μ₀ (q m) - L * dist x (q m) := by rfl

/-- Measurability of `finMcShaneLower q μ₀ L M` on any Borel pseudometric space. -/
theorem measurable_finMcShaneLower {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] (q : ℕ → 𝒳) (μ₀ : 𝒳 → ℝ) (L : ℝ) (M : ℕ) :
    Measurable (finMcShaneLower q μ₀ L M) := by
  unfold finMcShaneLower
  induction M with
  | zero =>
    have heq : (fun x : 𝒳 ↦ (Finset.range 1).sup' Finset.nonempty_range_add_one
        (fun m ↦ μ₀ (q m) - L * dist x (q m))) = fun x ↦ μ₀ (q 0) - L * dist x (q 0) := by
      ext x; simp
    rw [heq]
    exact measurable_const.sub
      (measurable_const.mul (continuous_id.dist continuous_const).measurable)
  | succ M ih =>
    have heq : (fun x : 𝒳 ↦ (Finset.range (M + 1 + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ μ₀ (q m) - L * dist x (q m))) = fun x ↦
        max (μ₀ (q (M + 1)) - L * dist x (q (M + 1)))
          ((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ μ₀ (q m) - L * dist x (q m))) := by
      ext x
      refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) (max_le ?_ ?_)
      · rw [Finset.mem_range_succ_iff] at hm
        rcases hm.eq_or_lt with rfl | hlt
        · exact le_max_left _ _
        · exact le_max_of_le_right (Finset.le_sup' (f := fun k ↦ μ₀ (q k) - L * dist x (q k))
            (Finset.mem_range.mpr hlt))
      · exact Finset.le_sup' (f := fun k ↦ μ₀ (q k) - L * dist x (q k))
          (Finset.mem_range.mpr (Nat.lt_succ_self (M + 1)))
      · exact Finset.sup'_le _ _ fun m hm ↦
          Finset.le_sup' (f := fun k ↦ μ₀ (q k) - L * dist x (q k))
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
    rw [heq]
    exact (measurable_const.sub
      (measurable_const.mul (continuous_id.dist continuous_const).measurable)).max ih

/-- Lower bound on `finMcShaneLower q μ₀ L M x` from any index `m ≤ M`. -/
theorem le_finMcShaneLower {𝒳 : Type*} [PseudoMetricSpace 𝒳] {q : ℕ → 𝒳} {μ₀ : 𝒳 → ℝ}
    {L : ℝ} {M m : ℕ} (hm : m ≤ M) (x : 𝒳) :
    μ₀ (q m) - L * dist x (q m) ≤ finMcShaneLower q μ₀ L M x :=
  Finset.le_sup' (fun k ↦ μ₀ (q k) - L * dist x (q k)) (Finset.mem_range.mpr (by omega))

/-- Upper bound `finMcShaneLower q μ₀ L M x ≤ mcShaneLower π_b μ₀ L x`. -/
theorem finMcShaneLower_le_mcShaneLower {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {π_b μ₀ : 𝒳 → ℝ} {L : ℝ} {q : ℕ → 𝒳} (hq_ov : ∀ m, q m ∈ overlapSet π_b) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (M : ℕ) (x : 𝒳) :
    finMcShaneLower q μ₀ L M x ≤ mcShaneLower π_b μ₀ L x :=
  Finset.sup'_le _ _ fun m _ ↦ le_mcShaneLower ⟨q 0, hq_ov 0⟩ hL hLip (hq_ov m)

/-- Pointwise convergence of `finMcShaneLower q μ₀ L M x` to `mcShaneLower π_b μ₀ L x` as
$M \to \infty$ along a dense overlap sequence `q`. -/
theorem tendsto_finMcShaneLower {𝒳 : Type*} [PseudoMetricSpace 𝒳] {π_b μ₀ : 𝒳 → ℝ}
    {L : ℝ} {q : ℕ → 𝒳} (hq_ov : ∀ m, q m ∈ overlapSet π_b)
    (hq_dense : ∀ y ∈ overlapSet π_b, ∀ r > 0, ∃ m, dist y (q m) ≤ r)
    (hL : 0 ≤ L) (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (x : 𝒳) :
    Tendsto (fun M ↦ finMcShaneLower q μ₀ L M x) atTop (𝓝 (mcShaneLower π_b μ₀ L x)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hlt : mcShaneLower π_b μ₀ L x - ε / 2 <
      sSup ((fun y ↦ μ₀ y - L * dist x y) '' overlapSet π_b) := by
    rw [← mcShaneLower_def]; linarith
  have hne : ((fun y ↦ μ₀ y - L * dist x y) '' overlapSet π_b).Nonempty :=
    ⟨_, ⟨q 0, hq_ov 0, rfl⟩⟩
  rcases exists_lt_of_lt_csSup hne hlt with ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩
  dsimp only at hy_gt
  let r := ε / (4 * (L + 1))
  have hr : 0 < r := by positivity
  rcases hq_dense y hy r hr with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun M hM ↦ ?_⟩
  have hle := finMcShaneLower_le_mcShaneLower hq_ov hL hLip M x
  have hge := le_finMcShaneLower (q := q) (μ₀ := μ₀) (L := L) hM x
  have h1 := (abs_sub_le_iff.mp (hLip y hy (q m₀) (hq_ov m₀))).1
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle x y (q m₀)) hL
  have h2Lr : 2 * L * dist y (q m₀) ≤ ε / 2 := by
    calc 2 * L * dist y (q m₀) ≤ 2 * L * r := by gcongr
      _ = 2 * L * (ε / (4 * (L + 1))) := rfl
      _ ≤ 2 * (L + 1) * (ε / (4 * (L + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp; ring
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- Uniform sample lower bound on `lpPointwiseLower` whenever each of the first `M + 1` points of
`q` has an observed overlap point within radius `r`. -/
theorem finMcShaneLower_le_lpPointwiseLower_of_balls {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {π_b μ₀ : 𝒳 → ℝ} {L r : ℝ} {q : ℕ → 𝒳} (hq_ov : ∀ m, q m ∈ overlapSet π_b)
    (hL : 0 ≤ L) (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    {M n : ℕ} {X : Fin n → 𝒳}
    (hcov : ∀ m ∈ Finset.range (M + 1), ∃ j : Fin n, 0 < π_b (X j) ∧ dist (q m) (X j) ≤ r)
    (i : Fin n) :
    finMcShaneLower q μ₀ L M (X i) - 2 * L * r ≤ lpPointwiseLower π_b μ₀ L X i := by
  rcases Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun m ↦ μ₀ (q m) - L * dist (X i) (q m)) with ⟨m₀, hm₀, heq⟩
  rcases hcov m₀ hm₀ with ⟨j₀, hj₀_pos, hj₀_dist⟩
  have hstep := sub_two_mul_dist_le_lpPointwiseLower hLip hL (hq_ov m₀) hj₀_pos i
  have h2Lr : 2 * L * dist (q m₀) (X j₀) ≤ 2 * L * r := by gcongr
  change (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
    (fun m ↦ μ₀ (q m) - L * dist (X i) (q m)) - 2 * L * r ≤ _
  rw [heq]
  linarith

end SeparableOverlap

end

end Papers.arxiv_2305_11812
