module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Betül Durak, Kim Laine, Simon Langowski,
   Radames Cruz Moreno, Robert Sim, Shrey Jain, "Sandi: A System for Accountability and
   Applications in Direct Communication (Extended Abstract)", arXiv:2311.04861,
   https://arxiv.org/abs/2311.04861. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Papers.arxiv_2311_04861.ScoreUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differentially Private Score Updates for Report Privacy (Section 2 & Section 4)

Formalizes the differentially private score update mechanism from Section 2 (`Report Privacy`,
`main.tex:295-298`) and Section 4 (`main.tex:401-404`) of Durak et al. (`arXiv:2311.04861`),
using `Cslib.Privacy.DifferentiallyPrivate`, `Cslib.Privacy.addNoise`,
`Cslib.Privacy.discreteLaplace`, `Cslib.Privacy.twoSidedGeometric`, `Cslib.Privacy.Sensitivity`,
and `Cslib.Privacy.HammingAdjacent` from `CslibFrontier`.

At the end of an epoch with true report count $\mathsf{x}$, the accountability server samples
noise $\mathsf{N} \gets \mathcal{N}$ and updates the score via
$\mathsf{sc} \gets \mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}(\mathsf{sc},
\mathsf{x} + \mathsf{N})$ (`main.tex:403`). Because toggling a single receiver's report changes
$\mathsf{x}$ by at most $1$, adding discrete Laplace (or two-sided geometric) noise and
post-processing through $\mathsf{upd}$ and the reputation function $\mathsf{y}(\cdot)$ satisfies
pure $(\varepsilon, 0)$-differential privacy.

## Main definitions

* `Papers.arxiv_2311_04861.ReportCountAdj`: adjacency of epoch report counts differing by at
  most `1`.
* `Papers.arxiv_2311_04861.profileReportCount`: total report count of a Boolean receiver report
  profile `r : ι → Bool`.
* `Papers.arxiv_2311_04861.dpScoreUpdate`: noisy score update
  `sandiUpd M b k sc (x + N)` (`main.tex:403`).
* `Papers.arxiv_2311_04861.dpProfileScoreUpdate`: noisy score update as a mechanism on receiver
  report profiles `ι → Bool`.
* `Papers.arxiv_2311_04861.dpReputationUpdate`: noisy reputation update after coarsening by
  `rep : ℝ → Rep`.

## Main results

* `Papers.arxiv_2311_04861.sensitivity_profileReportCount`: `profileReportCount` has Hamming
  sensitivity `1`.
* `Papers.arxiv_2311_04861.differentiallyPrivate_dpScoreUpdate_discreteLaplace`:
  `(ε, 0)`-differential privacy of the noisy Sandi score update under `discreteLaplace (1 / ε)`.
* `Papers.arxiv_2311_04861.differentiallyPrivate_dpScoreUpdate_twoSidedGeometric`:
  `(Real.log α⁻¹, 0)`-differential privacy under `twoSidedGeometric α`.
* `Papers.arxiv_2311_04861.differentiallyPrivate_dpProfileScoreUpdate_discreteLaplace`:
  `(ε, 0)`-differential privacy with respect to `HammingAdjacent` on receiver report profiles.
* `Papers.arxiv_2311_04861.differentiallyPrivate_dpProfileScoreUpdate_groupPrivacy`:
  `(g * ε, 0)`-group privacy for up to `g` changed receiver reports.
* `Papers.arxiv_2311_04861.differentiallyPrivate_dpReputationUpdate_discreteLaplace`:
  `(ε, 0)`-differential privacy of the coarsened reputation output.
-/

public section

namespace Papers.arxiv_2311_04861

open Cslib.Privacy

/-- Two epoch report counts are adjacent when they differ by at most one receiver report. -/
def ReportCountAdj (x₁ x₂ : ℕ) : Prop :=
  |(x₁ : ℝ) - (x₂ : ℝ)| ≤ 1

/-- Total number of reports filed under a Boolean receiver report profile `r : ι → Bool`. -/
def profileReportCount {ι : Type*} [Fintype ι] (r : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ r i = true).card

/-- Differentially private Sandi score update (`main.tex:403`): adds integer noise `N ← noise` to
the true report count `x` and applies `sandiUpd M b k sc (x + N)`. -/
noncomputable def dpScoreUpdate (M b : ℝ) (k : ℕ) (sc : ℝ) (noise : PMF ℤ) (x : ℕ) : PMF ℝ :=
  (addNoise (fun n : ℕ ↦ (n : ℤ)) noise x).map
    (fun (noisyX : ℤ) ↦ sandiUpd M b k sc (noisyX : ℝ))

/-- Differentially private Sandi score update viewed directly as a mechanism on receiver report
profiles `r : ι → Bool`. -/
noncomputable def dpProfileScoreUpdate {ι : Type*} [Fintype ι]
    (M b : ℝ) (k : ℕ) (sc : ℝ) (noise : PMF ℤ) (r : ι → Bool) : PMF ℝ :=
  dpScoreUpdate M b k sc noise (profileReportCount r)

/-- Differentially private reputation update obtained by post-processing `dpScoreUpdate` with a
reputation map `rep : ℝ → Rep`. -/
noncomputable def dpReputationUpdate {Rep : Type*}
    (M b : ℝ) (k : ℕ) (rep : ℝ → Rep) (sc : ℝ) (noise : PMF ℤ) (x : ℕ) : PMF Rep :=
  (dpScoreUpdate M b k sc noise x).map rep

/-- The integer report-count query has sensitivity `1` under `ReportCountAdj`. -/
theorem sensitivity_natCast_reportCountAdj :
    Sensitivity ReportCountAdj (fun x : ℕ ↦ ((x : ℤ) : ℝ)) 1 := by
  intro x₁ x₂ h
  simpa only [ReportCountAdj, Int.cast_natCast] using h

/-- Changing a single receiver's report changes `profileReportCount` by at most `1`. -/
theorem reportCountAdj_profileReportCount {ι : Type*} [Fintype ι] {r₁ r₂ : ι → Bool}
    (h : HammingAdjacent r₁ r₂) :
    ReportCountAdj (profileReportCount r₁) (profileReportCount r₂) := by
  classical
  by_cases heq : r₁ = r₂
  · subst heq
    simp [ReportCountAdj]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hupd : r₂ = Function.update r₁ i (r₂ i) := h.eq_update hi
    have hsplit : ∀ r : ι → Bool,
        (Finset.univ.filter fun j ↦ r j = true).card =
          ((Finset.univ.erase i).filter fun j ↦ r j = true).card +
            if r i = true then 1 else 0 := by
      intro r
      have hunion : Finset.univ = insert i (Finset.univ.erase i) :=
        (Finset.insert_erase (Finset.mem_univ i)).symm
      conv_lhs => rw [hunion, Finset.filter_insert]
      have hnotmem : i ∉ (Finset.univ.erase i).filter fun j ↦ r j = true := by
        simp
      split_ifs with hri
      · rw [Finset.card_insert_of_notMem hnotmem]
      · simp
    have herase : ((Finset.univ.erase i).filter fun j ↦ r₁ j = true) =
        ((Finset.univ.erase i).filter fun j ↦ r₂ j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor <;> rintro ⟨⟨hji, hj⟩, hr⟩
      · refine ⟨⟨hji, hj⟩, ?_⟩
        rw [hupd, Function.update_of_ne hji]
        exact hr
      · refine ⟨⟨hji, hj⟩, ?_⟩
        rw [hupd, Function.update_of_ne hji] at hr
        exact hr
    simp only [ReportCountAdj, profileReportCount]
    rw [hsplit r₁, hsplit r₂, herase]
    set c : ℕ := ((Finset.univ.erase i).filter fun j ↦ r₂ j = true).card
    cases hr1 : r₁ i <;> cases hr2 : r₂ i <;> simp

/-- `profileReportCount` has sensitivity `1` under `HammingAdjacent`. -/
theorem sensitivity_profileReportCount {ι : Type*} [Fintype ι] :
    Sensitivity (HammingAdjacent (ι := ι) (X := Bool))
      (fun r ↦ ((profileReportCount r : ℤ) : ℝ)) 1 := by
  intro r₁ r₂ h
  simpa only [ReportCountAdj, Int.cast_natCast] using reportCountAdj_profileReportCount h

/-- **Report Privacy via Discrete Laplace noise (`main.tex:298, 403`)**: for every `ε > 0`,
`dpScoreUpdate M b k sc (discreteLaplace (1 / ε) _)` is `(ε, 0)`-differentially private under
single-report adjacency `ReportCountAdj`. -/
theorem differentiallyPrivate_dpScoreUpdate_discreteLaplace
    (M b : ℝ) (k : ℕ) (sc : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate ReportCountAdj
      (dpScoreUpdate M b k sc (discreteLaplace (1 / ε) (by positivity))) ε 0 := by
  have hadd :=
    differentiallyPrivate_addNoise_discreteLaplace (D := ℕ)
      (Adj := ReportCountAdj) (q := fun n : ℕ ↦ (n : ℤ)) (Δ := 1)
      zero_lt_one sensitivity_natCast_reportCountAdj hε
  unfold dpScoreUpdate
  exact hadd.map (fun (noisyX : ℤ) ↦ sandiUpd M b k sc (noisyX : ℝ))

/-- **Report Privacy via Two-Sided Geometric noise (`main.tex:298, 403`)**: for `0 < α < 1`,
`dpScoreUpdate M b k sc (twoSidedGeometric α _ _)` is `(Real.log α⁻¹, 0)`-differentially private
under `ReportCountAdj`. -/
theorem differentiallyPrivate_dpScoreUpdate_twoSidedGeometric
    (M b : ℝ) (k : ℕ) (sc : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    DifferentiallyPrivate ReportCountAdj
      (dpScoreUpdate M b k sc (twoSidedGeometric α h0.le h1)) (Real.log α⁻¹) 0 := by
  have hadd :=
    differentiallyPrivate_addNoise_twoSidedGeometric
      (Adj := ReportCountAdj) (q := fun n : ℕ ↦ (n : ℤ)) (Δ := 1)
      sensitivity_natCast_reportCountAdj h0 h1
  unfold dpScoreUpdate
  simpa only [one_mul] using hadd.map (fun (noisyX : ℤ) ↦ sandiUpd M b k sc (noisyX : ℝ))

/-- **Receiver-level Report Privacy (`main.tex:298, 403`)**: toggling a single receiver's report
decision in `r : ι → Bool` satisfies `(ε, 0)`-differential privacy under `HammingAdjacent`. -/
theorem differentiallyPrivate_dpProfileScoreUpdate_discreteLaplace {ι : Type*} [Fintype ι]
    (M b : ℝ) (k : ℕ) (sc : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate (HammingAdjacent (ι := ι) (X := Bool))
      (dpProfileScoreUpdate M b k sc (discreteLaplace (1 / ε) (by positivity))) ε 0 :=
  (differentiallyPrivate_dpScoreUpdate_discreteLaplace M b k sc hε).comp
    profileReportCount (fun _ _ h ↦ reportCountAdj_profileReportCount h)

/-- **Group Report Privacy**: changing up to `g` receivers' report decisions satisfies
`(g * ε, 0)`-differential privacy via `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le_of_pure`.
-/
theorem differentiallyPrivate_dpProfileScoreUpdate_groupPrivacy {ι : Type*} [Fintype ι]
    (M b : ℝ) (k : ℕ) (sc : ℝ) {ε : ℝ} (hε : 0 < ε) (g : ℕ) :
    DifferentiallyPrivate (fun r₁ r₂ : ι → Bool ↦ hammingDist r₁ r₂ ≤ g)
      (dpProfileScoreUpdate M b k sc (discreteLaplace (1 / ε) (by positivity))) (g * ε) 0 :=
  (differentiallyPrivate_dpProfileScoreUpdate_discreteLaplace M b k sc hε).hammingDist_le_of_pure g

/-- **Post-processing to coarsened reputation (`main.tex:316-319, 403`)**: applying any reputation
function `rep : ℝ → Rep` to the noisy score update preserves `(ε, 0)`-differential privacy. -/
theorem differentiallyPrivate_dpReputationUpdate_discreteLaplace {Rep : Type*}
    (M b : ℝ) (k : ℕ) (rep : ℝ → Rep) (sc : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate ReportCountAdj
      (dpReputationUpdate M b k rep sc (discreteLaplace (1 / ε) (by positivity))) ε 0 :=
  (differentiallyPrivate_dpScoreUpdate_discreteLaplace M b k sc hε).map rep

/-- Concrete non-vacuity witness: `(1, 0)`-differential privacy of `dpProfileScoreUpdate` on
`Fin 5` receivers with `exampleScoreParams` (`M = 10, b = 1/2, k = 3`) at score `sc = 5`. -/
theorem dpProfileScoreUpdate_nonvacuous :
    DifferentiallyPrivate (HammingAdjacent (ι := Fin 5) (X := Bool))
      (dpProfileScoreUpdate exampleScoreParams.upperBound exampleScoreParams.recoveryRate
        exampleScoreParams.tolerance 5 (discreteLaplace (1 / 1) (by positivity))) 1 0 :=
  differentiallyPrivate_dpProfileScoreUpdate_discreteLaplace
    exampleScoreParams.upperBound exampleScoreParams.recoveryRate
    exampleScoreParams.tolerance 5 zero_lt_one

end Papers.arxiv_2311_04861
