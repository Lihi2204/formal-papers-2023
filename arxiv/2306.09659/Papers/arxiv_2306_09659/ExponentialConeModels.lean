module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.ExponentialCone
public import Papers.arxiv_2306_09659.ConicReformulations

/-!
# Explicit Exponential-Cone MIECP Formulations for Semi-Log and Log-Log Pricing

This module formalizes the explicit mixed-integer exponential cone programming (MIECP)
formulations of the semi-log and log-log nominal pricing separation problems from Section EC.3
(`sec:miecp_explicit_models`, lines 2136–2170 of `arXiv:2306.09659v2`), extending Sections 5.3–5.4:

1. **Exponential cone epigraph characterization**: `IsInPaperExpCone`, its exact coordinate
   identification `isInPaperExpCone_iff_expTriple_mem` with canonical `ProperCone.exponentialCone`
   and `ProperCone.expTriple`, and the full epigraph equivalence `expCone_epigraph_iff_mul_log_le`
   (`0 ≤ μ ∧ μ * Real.log μ ≤ q ↔ ProperCone.expTriple (-q) μ 1 ∈ ProperCone.exponentialCone`)
   covering both `0 < μ` and the boundary `μ = 0`.
2. **Explicit exponential-cone MIECP formulations**: `ExpConeLinearizationFeasible` coupling
   `SimplexLinearizationFeasible` with exponential cone constraints `(1, μ_s, -q_s) ∈ K_exp`,
   explicit objectives `semiLogExpConeObj` and `logLogExpConeObj`, `IsGreatest` characterizations,
   and exact log-domain supremum equivalences (`semiLogNominal_log_eq_expCone_miecP`,
   `logLogNominal_log_eq_expCone_miecP`) with optimal attainment and `Real.exp` recovery.
3. **Boundary and two-product witnesses**: explicit verification of
   `expCone_epigraph_iff_mul_log_le` at the `μ = 0` boundary and interior points
   (`expCone_epigraph_boundary_witness`), and concrete non-degenerate two-product witnesses for
   both the semi-log and log-log explicit MIECPs.

## Main declarations

- `IsInPaperExpCone`, `isInPaperExpCone_def`, `isInPaperExpCone_iff`,
  `isInPaperExpCone_iff_expTriple_mem`, `expCone_epigraph_iff_mul_log_le`,
  `expCone_epigraph_iff_isInPaperExpCone`: exponential cone membership and entropy epigraph
  characterizations.
- `ExpConeLinearizationFeasible`, `expConeLinearizationFeasible_def`,
  `expConeLinearizationFeasible_iff`, `expConeLinearizationFeasible_iff_isInPaperExpCone`,
  `expConeLinearizationFeasible_iff_mul_log_le`, `expConeLinearizationFeasible_of_mem`:
  linearized simplex-binary feasible region with exponential cone epigraph constraints.
- `semiLogExpConeObj`, `semiLogExpConeObj_def`, `semiLogExpConeObj_mul_log`,
  `semiLogExpConeObj_le_semiLogMIECPObj`, `semiLogExpConeObj_of_mem`,
  `logLogExpConeObj`, `logLogExpConeObj_def`, `logLogExpConeObj_mul_log`,
  `logLogExpConeObj_le_logLogMIECPObj`, `logLogExpConeObj_of_mem`: explicit exponential-cone MIECP
  objectives and comparison lemmas.
- `isGreatest_semiLogExpConeObj`, `semiLogNominal_log_eq_expCone_miecP`,
  `semiLogNominal_expCone_miecP_attained`, `isGreatest_logLogExpConeObj`,
  `logLogNominal_log_eq_expCone_miecP`, `logLogNominal_expCone_miecP_attained`: exact supremum
  equivalences and attainment for nominal semi-log and log-log explicit MIECPs.
- `expCone_epigraph_boundary_witness`, `semiLogNominal_log_eq_expCone_miecP_witness`,
  `logLogNominal_log_eq_expCone_miecP_witness`: boundary `μ = 0` and two-product non-degenerate
  witnesses.

## Source correspondence

Formalizes Section EC.3 (`sec:miecp_explicit_models`, lines 2136–2170 of `arXiv:2306.09659v2`),
rewriting `(prob:semilog_MIECP)` and `(prob:loglog_MIECP)` from Sections 5.3–5.4 as explicit
mixed-integer exponential cone programs over $\mathcal{K}_{\exp}$.

## Formalization notes

None. (The epigraph characterization `expCone_epigraph_iff_mul_log_le` applies uniformly for all
$\mu \ge 0$, including the boundary $\mu = 0$ via $0 \log 0 = 0 \le q \iff -q \le 0$.)
-/

public section

namespace Papers.arxiv_2306_09659

/-! ### Section EC.3 (`sec:miecp_explicit_models`): Exponential cone epigraph characterization -/

section ExponentialConeEpigraph

/-- The standard three-dimensional exponential cone in the coordinate order `(r, s, t)` used in
Section EC.3 (`sec:miecp_explicit_models`, line 2143) of `arXiv:2306.09659v2`:
`(s = 0 ∧ 0 ≤ r ∧ t ≤ 0) ∨ (0 < s ∧ s * exp (t / s) ≤ r)`. -/
@[expose]
def IsInPaperExpCone (r s t : ℝ) : Prop :=
  (s = 0 ∧ 0 ≤ r ∧ t ≤ 0) ∨ (0 < s ∧ s * Real.exp (t / s) ≤ r)

/-- Definitional expansion of `IsInPaperExpCone`. -/
lemma isInPaperExpCone_def (r s t : ℝ) :
    IsInPaperExpCone r s t =
      ((s = 0 ∧ 0 ≤ r ∧ t ≤ 0) ∨ (0 < s ∧ s * Real.exp (t / s) ≤ r)) := rfl

/-- Characterization of `IsInPaperExpCone`. -/
@[simp, grind =]
lemma isInPaperExpCone_iff {r s t : ℝ} :
    IsInPaperExpCone r s t ↔
      (s = 0 ∧ 0 ≤ r ∧ t ≤ 0) ∨ (0 < s ∧ s * Real.exp (t / s) ≤ r) := Iff.rfl

/-- Exact coordinate correspondence between the paper's exponential cone `IsInPaperExpCone r s t`
and the canonical `PaperLib` cone `ProperCone.exponentialCone`: `(r, s, t) ∈ K_exp` if and only
if `ProperCone.expTriple t s r ∈ ProperCone.exponentialCone`. -/
theorem isInPaperExpCone_iff_expTriple_mem {r s t : ℝ} :
    IsInPaperExpCone r s t ↔ ProperCone.expTriple t s r ∈ ProperCone.exponentialCone := by
  rw [isInPaperExpCone_iff, ProperCone.expTriple_mem_exponentialCone_iff]
  tauto

/-- Epigraph characterization of $\mu \log \mu \le q$ on $\mu \ge 0$ via membership of
`expTriple (-q) μ 1` in `ProperCone.exponentialCone`, covering both the interior $\mu > 0$ and the
perspective boundary $\mu = 0$ (where $0 \cdot \log 0 = 0 \le q$). -/
theorem expCone_epigraph_iff_mul_log_le (μ q : ℝ) :
    0 ≤ μ ∧ μ * Real.log μ ≤ q ↔
      ProperCone.expTriple (-q) μ 1 ∈ ProperCone.exponentialCone := by
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · constructor
    · rintro ⟨h0, _⟩; exact absurd h0 (not_le.mpr hμ_neg)
    · intro hmem
      have h0 := ProperCone.snd_nonneg_of_mem_exponentialCone hmem
      rw [ProperCone.expTriple_apply_one] at h0
      exact absurd h0 (not_le.mpr hμ_neg)
  · simp only [le_refl, zero_mul, true_and]
    exact ProperCone.zero_relEntropy_iff_expTriple_mem_exponentialCone zero_le_one
  · have h :=
      ProperCone.relEntropy_le_iff_expTriple_mem_exponentialCone hμ_pos zero_lt_one (t := q)
    rw [div_one] at h
    exact ⟨fun ⟨_, hle⟩ ↦ h.mp hle, fun hmem ↦ ⟨hμ_pos.le, h.mpr hmem⟩⟩

/-- Epigraph characterization of $\mu \log \mu \le q$ on $\mu \ge 0$ in the paper's coordinate
convention `(1, μ, -q) ∈ K_exp` (`IsInPaperExpCone 1 μ (-q)`). -/
theorem expCone_epigraph_iff_isInPaperExpCone (μ q : ℝ) :
    0 ≤ μ ∧ μ * Real.log μ ≤ q ↔ IsInPaperExpCone 1 μ (-q) :=
  (expCone_epigraph_iff_mul_log_le μ q).trans isInPaperExpCone_iff_expTriple_mem.symm

end ExponentialConeEpigraph

/-! ### Explicit exponential-cone MIECP feasible region and objectives -/

section ExplicitMIECPFormulations

/-- Feasible region of the explicit mixed-integer exponential cone formulations
(`eqs. 2155–2161` and `2164–2170`) extending `SimplexLinearizationFeasible` with epigraph variables
`q` constrained by `(1, μ_s, -q_s) ∈ K_exp` (`ProperCone.expTriple (-q s) (μ s) 1 ∈
ProperCone.exponentialCone`) for every `s ∈ S`. -/
@[expose]
def ExpConeLinearizationFeasible {ι : Type*} {I : ℕ} (S : Finset ι) (P : Fin I → Finset ℝ)
    (μ q : ι → ℝ) (x : Fin I → ℝ → ℝ) (w : ι → Fin I → ℝ → ℝ) : Prop :=
  SimplexLinearizationFeasible S P μ x w ∧
    ∀ s ∈ S, ProperCone.expTriple (-q s) (μ s) 1 ∈ ProperCone.exponentialCone

/-- Definitional expansion of `ExpConeLinearizationFeasible`. -/
lemma expConeLinearizationFeasible_def {ι : Type*} {I : ℕ} (S : Finset ι) (P : Fin I → Finset ℝ)
    (μ q : ι → ℝ) (x : Fin I → ℝ → ℝ) (w : ι → Fin I → ℝ → ℝ) :
    ExpConeLinearizationFeasible S P μ q x w =
      (SimplexLinearizationFeasible S P μ x w ∧
        ∀ s ∈ S, ProperCone.expTriple (-q s) (μ s) 1 ∈ ProperCone.exponentialCone) := rfl

/-- Characterization of `ExpConeLinearizationFeasible`. -/
@[simp, grind =]
lemma expConeLinearizationFeasible_iff {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ q : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ} :
    ExpConeLinearizationFeasible S P μ q x w ↔
      SimplexLinearizationFeasible S P μ x w ∧
        ∀ s ∈ S, ProperCone.expTriple (-q s) (μ s) 1 ∈ ProperCone.exponentialCone := Iff.rfl

/-- Equivalence between `ExpConeLinearizationFeasible` and the paper's `IsInPaperExpCone 1 (μ s)
(-q s)` cone constraint formulation. -/
theorem expConeLinearizationFeasible_iff_isInPaperExpCone {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ q : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ} :
    ExpConeLinearizationFeasible S P μ q x w ↔
      SimplexLinearizationFeasible S P μ x w ∧ ∀ s ∈ S, IsInPaperExpCone 1 (μ s) (-q s) := by
  simp only [expConeLinearizationFeasible_iff, isInPaperExpCone_iff_expTriple_mem]

/-- Equivalence between `ExpConeLinearizationFeasible` and the entropy epigraph inequality
`μ s * Real.log (μ s) ≤ q s` over `SimplexLinearizationFeasible`. -/
theorem expConeLinearizationFeasible_iff_mul_log_le {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ q : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ} :
    ExpConeLinearizationFeasible S P μ q x w ↔
      SimplexLinearizationFeasible S P μ x w ∧ ∀ s ∈ S, μ s * Real.log (μ s) ≤ q s := by
  rw [expConeLinearizationFeasible_iff]
  constructor
  · rintro ⟨hfeas, hcone⟩
    exact ⟨hfeas, fun s hs ↦ ((expCone_epigraph_iff_mul_log_le (μ s) (q s)).mpr (hcone s hs)).2⟩
  · rintro ⟨hfeas, hle⟩
    exact ⟨hfeas, fun s hs ↦
      (expCone_epigraph_iff_mul_log_le (μ s) (q s)).mp ⟨hfeas.1.1 s hs, hle s hs⟩⟩

/-- Any simplex weight `μ` on `S` and `p ∈ cartesianPriceSet P` together with
`q s = μ s * log (μ s)` yield a feasible point of `ExpConeLinearizationFeasible S P`. -/
theorem expConeLinearizationFeasible_of_mem {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ : ι → ℝ} (hμ : S.IsSimplexWeightOn μ)
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    ExpConeLinearizationFeasible S P μ (fun s ↦ μ s * Real.log (μ s))
      (priceIndicator p) (simplexLinVar μ p) :=
  expConeLinearizationFeasible_iff_mul_log_le.mpr
    ⟨simplexLinearizationFeasible_of_mem hμ hp, fun _ _ ↦ le_rfl⟩

/-- Explicit exponential-cone objective function for the semi-log demand MIECP (`eq. 2157`),
replacing $-\sum_i \mu_i \log \mu_i$ in `semiLogMIECPObj` by $-\sum_i q_i$. -/
@[expose]
noncomputable def semiLogExpConeObj {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ q : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, μ i * u.alpha i +
    ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
    ∑ i : Fin I, u.beta i * ∑ t ∈ P i, t * w i i t +
    ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, t * w i j t -
    ∑ i : Fin I, q i

/-- Definitional expansion of `semiLogExpConeObj`. -/
lemma semiLogExpConeObj_def {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ q : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    semiLogExpConeObj u P μ q w =
      ∑ i : Fin I, μ i * u.alpha i +
        ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
        ∑ i : Fin I, u.beta i * ∑ t ∈ P i, t * w i i t +
        ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, t * w i j t -
        ∑ i : Fin I, q i := rfl

/-- At `q i = μ i * Real.log (μ i)`, `semiLogExpConeObj` coincides with `semiLogMIECPObj`. -/
lemma semiLogExpConeObj_mul_log {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    semiLogExpConeObj u P μ (fun i ↦ μ i * Real.log (μ i)) w = semiLogMIECPObj u P μ w := rfl

/-- For every feasible tuple of `ExpConeLinearizationFeasible Finset.univ P`, the explicit
exponential-cone objective `semiLogExpConeObj` is bounded above by `semiLogMIECPObj`. -/
theorem semiLogExpConeObj_le_semiLogMIECPObj {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    {μ q : Fin I → ℝ} {x : Fin I → ℝ → ℝ} {w : Fin I → Fin I → ℝ → ℝ}
    (hfeas : ExpConeLinearizationFeasible Finset.univ P μ q x w) :
    semiLogExpConeObj u P μ q w ≤ semiLogMIECPObj u P μ w := by
  have hle := (expConeLinearizationFeasible_iff_mul_log_le.mp hfeas).2
  have hsum : ∑ i : Fin I, μ i * Real.log (μ i) ≤ ∑ i : Fin I, q i :=
    Finset.sum_le_sum fun i _ ↦ hle i (Finset.mem_univ i)
  rw [semiLogExpConeObj_def, semiLogMIECPObj_def]
  linarith

/-- Evaluation of `semiLogExpConeObj` at `(μ, fun i ↦ μ i * Real.log (μ i), simplexLinVar μ p)`
equals `semiLogBiconjugateKernel u μ p`. -/
theorem semiLogExpConeObj_of_mem {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    (μ : Fin I → ℝ) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    semiLogExpConeObj u P μ (fun i ↦ μ i * Real.log (μ i)) (simplexLinVar μ p) =
      semiLogBiconjugateKernel u μ p :=
  semiLogMIECPObj_of_mem u μ hp

/-- Explicit exponential-cone objective function for the log-log demand MIECP (`eq. 2166`),
replacing $-\sum_i \mu_i \log \mu_i$ in `logLogMIECPObj` by $-\sum_i q_i$. -/
@[expose]
noncomputable def logLogExpConeObj {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ q : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, μ i * u.alpha i +
    ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
    ∑ i : Fin I, u.beta i * ∑ t ∈ P i, Real.log t * w i i t +
    ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, Real.log t * w i j t -
    ∑ i : Fin I, q i

/-- Definitional expansion of `logLogExpConeObj`. -/
lemma logLogExpConeObj_def {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ q : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    logLogExpConeObj u P μ q w =
      ∑ i : Fin I, μ i * u.alpha i +
        ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
        ∑ i : Fin I, u.beta i * ∑ t ∈ P i, Real.log t * w i i t +
        ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, Real.log t * w i j t -
        ∑ i : Fin I, q i := rfl

/-- At `q i = μ i * Real.log (μ i)`, `logLogExpConeObj` coincides with `logLogMIECPObj`. -/
lemma logLogExpConeObj_mul_log {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    logLogExpConeObj u P μ (fun i ↦ μ i * Real.log (μ i)) w = logLogMIECPObj u P μ w := rfl

/-- For every feasible tuple of `ExpConeLinearizationFeasible Finset.univ P`, the explicit
exponential-cone objective `logLogExpConeObj` is bounded above by `logLogMIECPObj`. -/
theorem logLogExpConeObj_le_logLogMIECPObj {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    {μ q : Fin I → ℝ} {x : Fin I → ℝ → ℝ} {w : Fin I → Fin I → ℝ → ℝ}
    (hfeas : ExpConeLinearizationFeasible Finset.univ P μ q x w) :
    logLogExpConeObj u P μ q w ≤ logLogMIECPObj u P μ w := by
  have hle := (expConeLinearizationFeasible_iff_mul_log_le.mp hfeas).2
  have hsum : ∑ i : Fin I, μ i * Real.log (μ i) ≤ ∑ i : Fin I, q i :=
    Finset.sum_le_sum fun i _ ↦ hle i (Finset.mem_univ i)
  rw [logLogExpConeObj_def, logLogMIECPObj_def]
  linarith

/-- Evaluation of `logLogExpConeObj` at `(μ, fun i ↦ μ i * Real.log (μ i), simplexLinVar μ p)`
equals `logLogMaxMaxObj u μ p`. -/
theorem logLogExpConeObj_of_mem {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    (μ : Fin I → ℝ) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    logLogExpConeObj u P μ (fun i ↦ μ i * Real.log (μ i)) (simplexLinVar μ p) =
      logLogMaxMaxObj u μ p :=
  logLogMIECPObj_of_mem u μ hp

/-- `IsGreatest` characterization of the explicit semi-log exponential-cone MIECP objective set
over `ExpConeLinearizationFeasible Finset.univ P`. -/
theorem isGreatest_semiLogExpConeObj {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    IsGreatest
      {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        z = semiLogExpConeObj u P μ q w}
      (Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ))))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨p₀, hp₀⟩ := hC_ne
  have hsup_pos :
      0 < sSup ((fun p ↦ semiLogRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) :=
    lt_of_lt_of_le (semiLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp₀))
      (le_csSup ((cartesianPriceSet P).finite_toSet.image (semiLogRevenue u)).bddAbove
        ⟨p₀, hp₀, rfl⟩)
  obtain ⟨_, μStar, xStar, wStar, hfeasStar, hexpStar⟩ := semiLogNominal_log_eq_miecP hI u hP hPpos
  refine ⟨⟨μStar, fun i ↦ μStar i * Real.log (μStar i), xStar, wStar,
    expConeLinearizationFeasible_iff_mul_log_le.mpr ⟨hfeasStar, fun _ _ ↦ le_rfl⟩, ?_⟩, ?_⟩
  · rw [semiLogExpConeObj_mul_log, ← hexpStar, Real.log_exp]
  · rintro _ ⟨μ, q, x, w, hfeas, rfl⟩
    have h1 := semiLogExpConeObj_le_semiLogMIECPObj u hfeas
    obtain ⟨p, hp, heq⟩ := semiLogMIECPObj_eq_kernel_of_feasible hfeas.1
    have h2 : semiLogMIECPObj u P μ w ≤ Real.log (semiLogRevenue u p) := by
      rw [heq u, semiLogBiconjugateKernel_def]
      calc biconjugateObj Finset.univ
            (fun i ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
              ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) μ
          ≤ Finset.univ.logSumExp
              (fun i ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
                ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) :=
            biconjugateObj_le_logSumExp hfeas.1.1 _
        _ = Real.log (semiLogRevenue u p) := by
            rw [Finset.logSumExp_def,
              semiLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp)]
    have h3 : Real.log (semiLogRevenue u p) ≤
        Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin I → ℝ)))) :=
      Real.log_le_log (semiLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp))
        (le_csSup ((cartesianPriceSet P).finite_toSet.image (semiLogRevenue u)).bddAbove
          ⟨p, hp, rfl⟩)
    exact (h1.trans h2).trans h3

/-- Exact log-domain equivalence between $\max_{p \in \mathcal{P}} R(p, u)$ under semi-log
demand and the explicit exponential-cone MIECP (`eqs. 2155–2161`) over
`ExpConeLinearizationFeasible`. -/
theorem semiLogNominal_log_eq_expCone_miecP {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        z = semiLogExpConeObj u P μ q w} :=
  (isGreatest_semiLogExpConeObj hI u hP hPpos).csSup_eq.symm

/-- Attainment and `Real.exp` optimal value recovery for the explicit semi-log exponential-cone
MIECP over `ExpConeLinearizationFeasible`. -/
theorem semiLogNominal_expCone_miecP_attained {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
      Real.exp (semiLogExpConeObj u P μ q w) =
        sSup ((fun p ↦ semiLogRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  obtain ⟨_, μ, x, w, hfeas, hexp⟩ := semiLogNominal_log_eq_miecP hI u hP hPpos
  exact ⟨μ, fun i ↦ μ i * Real.log (μ i), x, w,
    expConeLinearizationFeasible_iff_mul_log_le.mpr ⟨hfeas, fun _ _ ↦ le_rfl⟩,
    by rw [semiLogExpConeObj_mul_log, hexp]⟩

/-- `IsGreatest` characterization of the explicit log-log exponential-cone MIECP objective set
over `ExpConeLinearizationFeasible Finset.univ P`. -/
theorem isGreatest_logLogExpConeObj {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    IsGreatest
      {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        z = logLogExpConeObj u P μ q w}
      (Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ))))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨p₀, hp₀⟩ := hC_ne
  obtain ⟨_, μStar, xStar, wStar, hfeasStar, hexpStar⟩ := logLogNominal_log_eq_miecP hI u hP hPpos
  refine ⟨⟨μStar, fun i ↦ μStar i * Real.log (μStar i), xStar, wStar,
    expConeLinearizationFeasible_iff_mul_log_le.mpr ⟨hfeasStar, fun _ _ ↦ le_rfl⟩, ?_⟩, ?_⟩
  · rw [logLogExpConeObj_mul_log, ← hexpStar, Real.log_exp]
  · rintro _ ⟨μ, q, x, w, hfeas, rfl⟩
    have h1 := logLogExpConeObj_le_logLogMIECPObj u hfeas
    obtain ⟨p, hp, heq⟩ := logLogMIECPObj_eq_kernel_of_feasible hfeas.1
    have h2 : logLogMIECPObj u P μ w ≤ Real.log (logLogRevenue u p) := by
      rw [heq u, logLogMaxMaxObj_def]
      calc biconjugateObj Finset.univ
            (fun i ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
              ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) μ
          ≤ Finset.univ.logSumExp
              (fun i ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
                ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) :=
            biconjugateObj_le_logSumExp hfeas.1.1 _
        _ = Real.log (logLogRevenue u p) := by
            rw [Finset.logSumExp_def,
              logLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp)]
            refine congrArg Real.log (Finset.sum_congr rfl fun i _ ↦ ?_)
            exact congrArg Real.exp (by ring)
    have h3 : Real.log (logLogRevenue u p) ≤
        Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin I → ℝ)))) :=
      Real.log_le_log (logLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp))
        (le_csSup ((cartesianPriceSet P).finite_toSet.image (logLogRevenue u)).bddAbove
          ⟨p, hp, rfl⟩)
    exact (h1.trans h2).trans h3

/-- Exact log-domain equivalence between $\max_{p \in \mathcal{P}} R(p, u)$ under log-log demand
and the explicit exponential-cone MIECP (`eqs. 2164–2170`) over
`ExpConeLinearizationFeasible`. -/
theorem logLogNominal_log_eq_expCone_miecP {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        z = logLogExpConeObj u P μ q w} :=
  (isGreatest_logLogExpConeObj hI u hP hPpos).csSup_eq.symm

/-- Attainment and `Real.exp` optimal value recovery for the explicit log-log exponential-cone
MIECP over `ExpConeLinearizationFeasible`. -/
theorem logLogNominal_expCone_miecP_attained {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
      Real.exp (logLogExpConeObj u P μ q w) =
        sSup ((fun p ↦ logLogRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  obtain ⟨_, μ, x, w, hfeas, hexp⟩ := logLogNominal_log_eq_miecP hI u hP hPpos
  exact ⟨μ, fun i ↦ μ i * Real.log (μ i), x, w,
    expConeLinearizationFeasible_iff_mul_log_le.mpr ⟨hfeas, fun _ _ ↦ le_rfl⟩,
    by rw [logLogExpConeObj_mul_log, hexp]⟩

end ExplicitMIECPFormulations

/-! ### Boundary and non-degenerate two-product witnesses -/

section ExponentialConeWitnesses

/-- Boundary and interior verification of `expCone_epigraph_iff_mul_log_le` and
`expCone_epigraph_iff_isInPaperExpCone`: checks both `μ = 0` (`q = 0` tight, `q = 1` strict, and
`q = -1` infeasible) and `0 < μ` (`μ = 1 / 2` and `μ = 2`). -/
theorem expCone_epigraph_boundary_witness :
    (0 ≤ (0 : ℝ) ∧ (0 : ℝ) * Real.log 0 ≤ 0) ∧
      ProperCone.expTriple (-0) 0 1 ∈ ProperCone.exponentialCone ∧
      IsInPaperExpCone 1 0 (-0) ∧
    (0 ≤ (0 : ℝ) ∧ (0 : ℝ) * Real.log 0 ≤ 1) ∧
      ProperCone.expTriple (-1) 0 1 ∈ ProperCone.exponentialCone ∧
      IsInPaperExpCone 1 0 (-1) ∧
    ProperCone.expTriple (-(-1 : ℝ)) 0 1 ∉ ProperCone.exponentialCone ∧
    ProperCone.expTriple (-(-(1 / 2 : ℝ) * Real.log 2)) (1 / 2) 1 ∈
      ProperCone.exponentialCone ∧
    ProperCone.expTriple (-(2 * Real.log 2)) 2 1 ∈ ProperCone.exponentialCone := by
  have h00 : ProperCone.expTriple (-0) 0 1 ∈ ProperCone.exponentialCone :=
    (expCone_epigraph_iff_mul_log_le 0 0).mp ⟨le_rfl, by simp⟩
  have h01 : ProperCone.expTriple (-1) 0 1 ∈ ProperCone.exponentialCone :=
    (expCone_epigraph_iff_mul_log_le 0 1).mp ⟨le_rfl, by norm_num⟩
  have h0neg : ProperCone.expTriple (-(-1 : ℝ)) 0 1 ∉ ProperCone.exponentialCone := by
    intro hmem
    have hle := ((expCone_epigraph_iff_mul_log_le 0 (-1)).mpr hmem).2
    norm_num at hle
  have hhalf :
      ProperCone.expTriple (-(-(1 / 2 : ℝ) * Real.log 2)) (1 / 2) 1 ∈
        ProperCone.exponentialCone := by
    refine (expCone_epigraph_iff_mul_log_le (1 / 2) (-(1 / 2) * Real.log 2)).mp
      ⟨by norm_num, ?_⟩
    rw [one_div, Real.log_inv]
    nlinarith
  have htwo : ProperCone.expTriple (-(2 * Real.log 2)) 2 1 ∈ ProperCone.exponentialCone :=
    (expCone_epigraph_iff_mul_log_le 2 (2 * Real.log 2)).mp ⟨by norm_num, le_rfl⟩
  exact ⟨⟨le_rfl, by simp⟩, h00, isInPaperExpCone_iff_expTriple_mem.mpr h00,
    ⟨le_rfl, by norm_num⟩, h01, isInPaperExpCone_iff_expTriple_mem.mpr h01,
    h0neg, hhalf, htwo⟩

/-- Concrete non-degenerate two-product witness for `semiLogNominal_log_eq_expCone_miecP` on
`P = ![{1, 2}, {1, 2}]`, together with optimal attainment and an explicit `μ_1 = 0` boundary
feasible point in `ExpConeLinearizationFeasible`. -/
theorem semiLogNominal_log_eq_expCone_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {1, 2}]
    let u : DemandParams 2 := ⟨![1, 2], ![1, 3 / 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    (∀ i, (P i).card = 2) ∧
      Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
        sSup {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
          z = semiLogExpConeObj u P μ q w} ∧
      (∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        Real.exp (semiLogExpConeObj u P μ q w) =
          sSup ((fun p ↦ semiLogRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ)))) ∧
      ExpConeLinearizationFeasible Finset.univ P ![1, 0] ![0, 1]
        (priceIndicator ![1, 2]) (simplexLinVar ![1, 0] ![1, 2]) := by
  intro P u
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i <;> simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by fin_cases i <;> exact ⟨1, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i <;> rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
  have hμ : (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn ![1, 0] :=
    ⟨fun i _ ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hp : ![1, 2] ∈ cartesianPriceSet P :=
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P]
  have hbd : ExpConeLinearizationFeasible Finset.univ P ![1, 0] ![0, 1]
      (priceIndicator ![1, 2]) (simplexLinVar ![1, 0] ![1, 2]) := by
    refine expConeLinearizationFeasible_iff_mul_log_le.mpr
      ⟨simplexLinearizationFeasible_of_mem hμ hp, fun i _ ↦ ?_⟩
    fin_cases i <;> simp
  exact ⟨hcard, semiLogNominal_log_eq_expCone_miecP (by omega) u hP hPpos,
    semiLogNominal_expCone_miecP_attained (by omega) u hP hPpos, hbd⟩

/-- Concrete non-degenerate two-product witness for `logLogNominal_log_eq_expCone_miecP` on
`P = ![{1, 2}, {2, 3}]`, together with optimal attainment and an explicit `μ_0 = 0` boundary
feasible point in `ExpConeLinearizationFeasible`. -/
theorem logLogNominal_log_eq_expCone_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u : DemandParams 2 := ⟨![1, 2], ![3 / 2, 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    (∀ i, (P i).card = 2) ∧
      Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
        sSup {z : ℝ | ∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
          z = logLogExpConeObj u P μ q w} ∧
      (∃ μ q x w, ExpConeLinearizationFeasible Finset.univ P μ q x w ∧
        Real.exp (logLogExpConeObj u P μ q w) =
          sSup ((fun p ↦ logLogRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ)))) ∧
      ExpConeLinearizationFeasible Finset.univ P ![0, 1] ![1, 0]
        (priceIndicator ![1, 3]) (simplexLinVar ![0, 1] ![1, 3]) := by
  intro P u
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i
    · simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
    · simp [P, Finset.card_pair (by norm_num : (2 : ℝ) ≠ 3)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num
  have hμ : (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn ![0, 1] :=
    ⟨fun i _ ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hp : ![1, 3] ∈ cartesianPriceSet P :=
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P]
  have hbd : ExpConeLinearizationFeasible Finset.univ P ![0, 1] ![1, 0]
      (priceIndicator ![1, 3]) (simplexLinVar ![0, 1] ![1, 3]) := by
    refine expConeLinearizationFeasible_iff_mul_log_le.mpr
      ⟨simplexLinearizationFeasible_of_mem hμ hp, fun i _ ↦ ?_⟩
    fin_cases i <;> simp
  exact ⟨hcard, logLogNominal_log_eq_expCone_miecP (by omega) u hP hPpos,
    logLogNominal_expCone_miecP_attained (by omega) u hP hPpos, hbd⟩

end ExponentialConeWitnesses

end Papers.arxiv_2306_09659
