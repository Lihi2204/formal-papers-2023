module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_13414.Correctness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General Bound-Constrained Weighted Span Solver (Corollary 11)

Assembly of the complete polynomial-time algorithm `solveWeightedSpan` for general
bound-constrained minimum-cost inverse optimization under the weighted span objective
(Corollary 11), reducing `(S, ℱ, F*, c, w, ℓ, u)` to at most `(|S \ F*| + 1)(|F*| + 1) ≤ (n + 1)^2`
subproblems solved by `algoTrace`, together with concrete non-vacuity witnesses on non-unit
reciprocal-weight instances, from Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga,
*Newton-type algorithms for inverse optimization II: weighted span objective* (`arXiv:2302.13414`,
2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.solveSubproblem`: solves one `(loOut, hiOut), (loIn, hiIn)` interval
  subproblem via `algoTrace` for `algoIterBound w hw` iterations and reconstructs `liftDev`.
- `Papers.arxiv_2302_13414.solveWeightedSpan`: iterates over `subproblemPairs FStar w ℓ u` and
  returns the feasible reconstructed vector minimizing `weightedSpan w`, or `none` if infeasible.
- `Papers.arxiv_2302_13414.solveWeightedSpanOracleCalls`: total oracle-call count across all
  generated interval subproblems.
- `Papers.arxiv_2302_13414.solveWeightedSpan_spec`: complete Corollary 11 specification
  (`O((n + 1)^2 (‖w‖₋₁ + 1)^6)` oracle-call bound, feasibility equivalence, infeasibility
  equivalence, and optimality of any returned vector).
- `Papers.arxiv_2302_13414.example_solveWeightedSpan_feasible`,
  `Papers.arxiv_2302_13414.example_solveWeightedSpan_infeasible`,
  `Papers.arxiv_2302_13414.example_algoTrace_S0_nonempty`: concrete non-vacuity checks on
  non-unit weights `w = ![1, 1/2, 1/3]`.

## Source correspondence

- `main_part_2.tex`, Sections 3.1–3.2 and Section 3.4
  (Corollary 11 following , lines 1244–1246).

## Formalization Notes

- Section 3.1 interval guessing requires the outer half-line intervals and non-mutating `(S₀, c')`
  shift implemented via `subproblemPairs`, `subBounds`, `subCost`, and `liftDev` in
  `BoundsReduction.lean`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### General Solver Construction -/

section GeneralSolver

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Solves a single interval subproblem `p = ((loOut, hiOut), (loIn, hiIn))` via `algoTrace`
for `algoIterBound w hw` steps and lifts an `.optimal d D` solution via `liftDev`. -/
noncomputable def solveSubproblem (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (p : (WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)) : Option (S → ℝ) :=
  let bSub := subBounds FStar w ℓ u p.1.1 p.1.2 p.2.1 p.2.2
  let cSub := subCost FStar c w ℓ u p.2.1 p.1.2
  match algoTrace oracle bSub FStar cSub w (algoIterBound w hw) with
  | .optimal d D => some (liftDev FStar w ℓ u p.1.1 p.1.2 p.2.1 p.2.2 d D)
  | .infeasible => none
  | .running _ => none

/-- Oracle calls spent on a single interval subproblem `p`. -/
noncomputable def subproblemOracleCalls (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (p : (WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)) : ℕ :=
  let bSub := subBounds FStar w ℓ u p.1.1 p.1.2 p.2.1 p.2.2
  let cSub := subCost FStar c w ℓ u p.2.1 p.1.2
  algoOracleCalls oracle bSub FStar cSub w (algoIterBound w hw)

/-- Selects the candidate deviation vector with smaller `weightedSpan w`. -/
noncomputable def bestDev (w : S → ℝ) : Option (S → ℝ) → Option (S → ℝ) → Option (S → ℝ)
  | none, opt => opt
  | some p, none => some p
  | some p, some q => by
    classical
    exact if weightedSpan w p ≤ weightedSpan w q then some p else some q

/-- Recursively solves a list of interval subproblems, keeping a minimum-`weightedSpan` feasible
candidate. -/
noncomputable def solveWeightedSpanAux (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)) → Option (S → ℝ)
  | [] => none
  | p :: ps =>
    bestDev w (solveSubproblem oracle FStar c w hw ℓ u p)
      (solveWeightedSpanAux oracle FStar c w hw ℓ u ps)

/-- Accumulates oracle calls over a list of interval subproblems. -/
noncomputable def solveWeightedSpanOracleCallsAux (oracle : (S → ℝ) → Finset S)
    (FStar : Finset S) (c w : S → ℝ) (hw : HasIntReciprocalWeights w)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)) → ℕ
  | [] => 0
  | p :: ps =>
    subproblemOracleCalls oracle FStar c w hw ℓ u p +
      solveWeightedSpanOracleCallsAux oracle FStar c w hw ℓ u ps

/-- General bound-constrained weighted span inverse optimization solver across all interval
pairs in `subproblemPairs FStar w ℓ u`. -/
noncomputable def solveWeightedSpan (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    Option (S → ℝ) :=
  solveWeightedSpanAux oracle FStar c w hw ℓ u (subproblemPairs FStar w ℓ u)

/-- Total oracle calls used by `solveWeightedSpan`. -/
noncomputable def solveWeightedSpanOracleCalls (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    ℕ :=
  solveWeightedSpanOracleCallsAux oracle FStar c w hw ℓ u (subproblemPairs FStar w ℓ u)

omit [DecidableEq S] in
private lemma bestDev_some_spec (w : S → ℝ) (o1 o2 : Option (S → ℝ)) {q : S → ℝ}
    (hq : bestDev w o1 o2 = some q) :
    (o1 = some q ∨ o2 = some q) ∧
      (∀ q1, o1 = some q1 → weightedSpan w q ≤ weightedSpan w q1) ∧
      (∀ q2, o2 = some q2 → weightedSpan w q ≤ weightedSpan w q2) := by
  cases o1 with
  | none =>
    simp only [bestDev] at hq
    refine ⟨Or.inr hq, ?_, ?_⟩
    · intro _ h; cases h
    · intro q2 h2; rw [hq] at h2; cases h2; exact le_rfl
  | some q1 =>
    cases o2 with
    | none =>
      simp only [bestDev] at hq
      cases hq
      refine ⟨Or.inl rfl, ?_, ?_⟩
      · intro _ h; cases h; exact le_rfl
      · intro _ h; cases h
    | some q2 =>
      classical
      dsimp only [bestDev] at hq
      split_ifs at hq with hle
      · cases hq
        refine ⟨Or.inl rfl, ?_, ?_⟩
        · intro _ h; cases h; exact le_rfl
        · intro _ h; cases h; exact hle
      · cases hq
        refine ⟨Or.inr rfl, ?_, ?_⟩
        · intro _ h; cases h; exact (lt_of_not_ge hle).le
        · intro _ h; cases h; exact le_rfl

omit [DecidableEq S] in
private lemma bestDev_eq_some_of_left (w : S → ℝ) {o1 : Option (S → ℝ)} {q1 : S → ℝ}
    (ho1 : o1 = some q1) (o2 : Option (S → ℝ)) :
    ∃ q, bestDev w o1 o2 = some q ∧ weightedSpan w q ≤ weightedSpan w q1 := by
  subst ho1
  cases o2 with
  | none => exact ⟨q1, rfl, le_rfl⟩
  | some q2 =>
    classical
    dsimp only [bestDev]
    split_ifs with hle
    · exact ⟨q1, rfl, le_rfl⟩
    · exact ⟨q2, rfl, (lt_of_not_ge hle).le⟩

omit [DecidableEq S] in
private lemma bestDev_eq_some_of_right (w : S → ℝ) (o1 : Option (S → ℝ)) {o2 : Option (S → ℝ)}
    {q2 : S → ℝ} (ho2 : o2 = some q2) :
    ∃ q, bestDev w o1 o2 = some q ∧ weightedSpan w q ≤ weightedSpan w q2 := by
  subst ho2
  cases o1 with
  | none => exact ⟨q2, rfl, le_rfl⟩
  | some q1 =>
    classical
    dsimp only [bestDev]
    split_ifs with hle
    · exact ⟨q1, rfl, hle⟩
    · exact ⟨q2, rfl, le_rfl⟩

private lemma solveSubproblem_feasible_of_some {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {FStar : Finset S} {c w : S → ℝ}
    (hw : HasIntReciprocalWeights w) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ)
    {p : (WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)}
    (hp : p ∈ subproblemPairs FStar w ℓ u) {q : S → ℝ}
    (hq : solveSubproblem oracle FStar c w hw ℓ u p = some q) :
    IsFeasibleDeviation ℱ FStar c ℓ u q := by
  have hw_pos := pos_of_hasIntReciprocalWeights hw
  have hspec := (subproblemPairs_spec FStar w ℓ u hp).1
  dsimp only [solveSubproblem] at hq
  set bSub := subBounds FStar w ℓ u p.1.1 p.1.2 p.2.1 p.2.2
  set cSub := subCost FStar c w ℓ u p.2.1 p.1.2
  cases htr : algoTrace oracle bSub FStar cSub w (algoIterBound w hw) with
  | running _ => rw [htr] at hq; cases hq
  | infeasible => rw [htr] at hq; cases hq
  | optimal d D =>
    rw [htr] at hq
    dsimp only at hq
    rw [Option.some.injEq] at hq
    subst hq
    obtain ⟨hin, hout, _, hfeas⟩ :=
      (algoTrace_invariant hspec hw_pos hor (algoIterBound w hw)).2 d D htr
    exact (isFeasibleDeviation_liftDev_iff hw_pos hlu hp hin hout).mp (hfeas hFStar)

private lemma solveWeightedSpanAux_feasible_of_some {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {FStar : Finset S} {c w : S → ℝ}
    (hw : HasIntReciprocalWeights w) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ) :
    ∀ {ps : List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ))},
      (∀ p ∈ ps, p ∈ subproblemPairs FStar w ℓ u) →
      ∀ {q : S → ℝ}, solveWeightedSpanAux oracle FStar c w hw ℓ u ps = some q →
      IsFeasibleDeviation ℱ FStar c ℓ u q
  | [], _, _, h => by simp [solveWeightedSpanAux] at h
  | p :: ps, hps, q, h => by
    dsimp only [solveWeightedSpanAux] at h
    obtain ⟨hq | hq, _, _⟩ := bestDev_some_spec w _ _ h
    · exact solveSubproblem_feasible_of_some hw hlu hor hFStar (hps p (by simp)) hq
    · exact solveWeightedSpanAux_feasible_of_some hw hlu hor hFStar
        (fun x hx ↦ hps x (by simp [hx])) hq

private lemma solveWeightedSpanAux_le_of_mem {oracle : (S → ℝ) → Finset S} {FStar : Finset S}
    {c w : S → ℝ} (hw : HasIntReciprocalWeights w) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    ∀ (ps : List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)))
      {p : (WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)}, p ∈ ps →
      ∀ {qp : S → ℝ}, solveSubproblem oracle FStar c w hw ℓ u p = some qp →
      ∃ q : S → ℝ, solveWeightedSpanAux oracle FStar c w hw ℓ u ps = some q ∧
        weightedSpan w q ≤ weightedSpan w qp
  | [], _, hp, _, _ => by simp at hp
  | p₀ :: ps, p, hp, qp, hqp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · obtain ⟨q, hq, hle⟩ :=
        bestDev_eq_some_of_left w hqp (solveWeightedSpanAux oracle FStar c w hw ℓ u ps)
      exact ⟨q, hq, hle⟩
    · obtain ⟨q', hq', hle'⟩ := solveWeightedSpanAux_le_of_mem hw ps hp' hqp
      obtain ⟨q, hq, hle⟩ :=
        bestDev_eq_some_of_right w (solveSubproblem oracle FStar c w hw ℓ u p₀) hq'
      exact ⟨q, hq, hle.trans hle'⟩

private lemma exists_subproblem_optimal_of_feasible {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {FStar : Finset S} {c w : S → ℝ}
    (hw : HasIntReciprocalWeights w) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ)
    (hfeas : IsFeasibleProblem ℱ FStar c ℓ u) :
    ∃ p ∈ subproblemPairs FStar w ℓ u, ∃ q : S → ℝ,
      solveSubproblem oracle FStar c w hw ℓ u p = some q ∧
      IsOptimalDeviation ℱ FStar c w ℓ u q := by
  have hw_pos := pos_of_hasIntReciprocalWeights hw
  obtain ⟨δStar, ΔStar, hoptStar, hinfStar, hsupStar, hΔU, hLx⟩ :=
    cor_inv_min_cost_span_opt_dev_vector hw_pos hfeas
  have hspan_eq : weightedSpan w (canonDev FStar w ℓ u δStar ΔStar) = δStar := by
    rw [weightedSpan_def, hsupStar, hinfStar]; ring
  have hδ_nn : 0 ≤ δStar := hspan_eq ▸ weightedSpan_nonneg w _
  obtain ⟨pStar, hpStar_mem, hinStar, houtStar⟩ :=
    exists_subproblemPair_of_optimal FStar w ℓ u hδ_nn (by rwa [uMin_def]) (by rwa [lMax_def])
  set bSub := subBounds FStar w ℓ u pStar.1.1 pStar.1.2 pStar.2.1 pStar.2.2
  set cSub := subCost FStar c w ℓ u pStar.2.1 pStar.1.2
  have hcanon_eq := liftDev_eq_canonDev hw_pos hlu hpStar_mem hinStar houtStar
  have hfeas_sub : IsFeasibleDeviation ℱ FStar cSub (bSub.lower FStar w) (bSub.upper FStar w)
      (canonDev FStar w (bSub.lower FStar w) (bSub.upper FStar w) δStar ΔStar) :=
    (isFeasibleDeviation_liftDev_iff hw_pos hlu hpStar_mem hinStar houtStar).mpr
      (hcanon_eq ▸ hoptStar.1)
  have hspec := (subproblemPairs_spec FStar w ℓ u hpStar_mem).1
  have htr_feas := algoTrace_feasible_iff (oracle := oracle) (b := bSub) (FStar := FStar)
    (c := cSub) hspec hw hor hFStar
  obtain ⟨dStar, DStar, htrStar⟩ := htr_feas.2.2.1.mpr ⟨_, hfeas_sub⟩
  have hinv := (algoTrace_invariant hspec hw_pos hor (algoIterBound w hw)).2 dStar DStar htrStar
  obtain ⟨hin_d, hout_D, hd0, hfeas_d⟩ := hinv
  have hd_nn : 0 ≤ dStar := (initDelta_nonneg bSub).trans hd0
  have hd_le_δ : dStar ≤ δStar :=
    algoTrace_optimal_param hspec hw_pos hor htrStar hδ_nn hinStar houtStar hfeas_sub
  set qStar := liftDev FStar w ℓ u pStar.1.1 pStar.1.2 pStar.2.1 pStar.2.2 dStar DStar
  have hqStar_eq : solveSubproblem oracle FStar c w hw ℓ u pStar = some qStar := by
    dsimp only [solveSubproblem]
    change (match algoTrace oracle bSub FStar cSub w (algoIterBound w hw) with
      | .optimal d D => some (liftDev FStar w ℓ u pStar.1.1 pStar.1.2 pStar.2.1 pStar.2.2 d D)
      | .infeasible => none
      | .running _ => none) = some qStar
    rw [htrStar]
  have hqStar_feas : IsFeasibleDeviation ℱ FStar c ℓ u qStar :=
    (isFeasibleDeviation_liftDev_iff hw_pos hlu hpStar_mem hin_d hout_D).mp (hfeas_d hFStar)
  have hqStar_span : weightedSpan w qStar ≤ δStar :=
    (weightedSpan_liftDev_le hw_pos hpStar_mem hd_nn hin_d hout_D).trans hd_le_δ
  have hqStar_opt : IsOptimalDeviation ℱ FStar c w ℓ u qStar :=
    ⟨hqStar_feas, fun q' hq' ↦ hqStar_span.trans (hspan_eq ▸ hoptStar.2 q' hq')⟩
  exact ⟨pStar, hpStar_mem, qStar, hqStar_eq, hqStar_opt⟩

/-- Every vector returned by `solveWeightedSpan` is optimal for `(ℱ, F*, c, w, ℓ, u)`. -/
theorem solveWeightedSpan_isOptimalDeviation_of_some {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {FStar : Finset S} {c w : S → ℝ}
    (hw : HasIntReciprocalWeights w) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ)
    {q : S → ℝ} (hq : solveWeightedSpan oracle FStar c w hw ℓ u = some q) :
    IsOptimalDeviation ℱ FStar c w ℓ u q := by
  have hq_feas : IsFeasibleDeviation ℱ FStar c ℓ u q :=
    solveWeightedSpanAux_feasible_of_some hw hlu hor hFStar (fun _ h ↦ h) hq
  obtain ⟨pStar, hpStar_mem, qStar, hqStar_eq, hqStar_opt⟩ :=
    exists_subproblem_optimal_of_feasible hw hlu hor hFStar ⟨q, hq_feas⟩
  obtain ⟨q', hq', hle⟩ := solveWeightedSpanAux_le_of_mem hw _ hpStar_mem hqStar_eq
  change solveWeightedSpan oracle FStar c w hw ℓ u = some q' at hq'
  rw [hq, Option.some.injEq] at hq'
  subst hq'
  exact ⟨hq_feas, fun q0 hq0 ↦ hle.trans (hqStar_opt.2 q0 hq0)⟩

omit [Nonempty S] in
private lemma solveWeightedSpanOracleCallsAux_le (oracle : (S → ℝ) → Finset S)
    (FStar : Finset S) (c w : S → ℝ) (hw : HasIntReciprocalWeights w)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    ∀ ps : List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)),
      solveWeightedSpanOracleCallsAux oracle FStar c w hw ℓ u ps ≤
        ps.length * (algoIterBound w hw + 1)
  | [] => by simp [solveWeightedSpanOracleCallsAux]
  | p :: ps => by
    dsimp only [solveWeightedSpanOracleCallsAux, List.length_cons]
    have h1 : subproblemOracleCalls oracle FStar c w hw ℓ u p ≤ algoIterBound w hw + 1 :=
      algoOracleCalls_le _ _ _ _ _ _
    have h2 := solveWeightedSpanOracleCallsAux_le oracle FStar c w hw ℓ u ps
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add h2 h1

/-- Exact `O((|S \ F*| + 1)(|F*| + 1) ‖w‖₋₁^6) ≤ O((n + 1)^2 ‖w‖₋₁^6)` oracle-call upper
bound for `solveWeightedSpan`. -/
theorem solveWeightedSpanOracleCalls_le (oracle : (S → ℝ) → Finset S) (FStar : Finset S)
    (c w : S → ℝ) (hw : HasIntReciprocalWeights w) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
        ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) * (algoIterBound w hw + 1) ∧
      solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
        (Fintype.card S + 1) ^ 2 * (8 * (wNormInvNat w hw + 1) ^ 6 + 2) := by
  have haux := solveWeightedSpanOracleCallsAux_le oracle FStar c w hw ℓ u
    (subproblemPairs FStar w ℓ u)
  obtain ⟨hlen1, hlen2⟩ := subproblemPairs_length_le FStar w ℓ u
  have h1 : solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
      ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) * (algoIterBound w hw + 1) :=
    haux.trans (Nat.mul_le_mul_right _ hlen1)
  have h2 : solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
      (Fintype.card S + 1) ^ 2 * (8 * (wNormInvNat w hw + 1) ^ 6 + 2) := by
    have hbd : algoIterBound w hw + 1 = 8 * (wNormInvNat w hw + 1) ^ 6 + 2 := by
      rw [algoIterBound_def]
    rw [← hbd]
    exact haux.trans (Nat.mul_le_mul_right _ hlen2)
  exact ⟨h1, h2⟩

/-- For any general bound-constrained minimum-cost inverse optimization instance
`(S, ℱ, F*, c, w, ℓ, u)` with `ℓ ≤ u`, integer reciprocal weights `HasIntReciprocalWeights w`, and
a min-cost oracle for `ℱ`:
1. `solveWeightedSpan` makes at most `((|S \ F*| + 1)(|F*| + 1)) (algoIterBound w hw + 1)` and
   at most `(n + 1)^2 (8 (‖w‖₋₁ + 1)^6 + 2)` oracle calls;
2. `solveWeightedSpan` returns `some q` iff the problem is feasible;
3. any returned `q` satisfies `IsOptimalDeviation ℱ FStar c w ℓ u q`;
4. `solveWeightedSpan` returns `none` iff the problem is infeasible. -/
theorem solveWeightedSpan_spec {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {FStar : Finset S} {c w : S → ℝ} (hw : HasIntReciprocalWeights w)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ) :
    solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
        ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) * (algoIterBound w hw + 1) ∧
      solveWeightedSpanOracleCalls oracle FStar c w hw ℓ u ≤
        (Fintype.card S + 1) ^ 2 * (8 * (wNormInvNat w hw + 1) ^ 6 + 2) ∧
      ((∃ q, solveWeightedSpan oracle FStar c w hw ℓ u = some q) ↔
        IsFeasibleProblem ℱ FStar c ℓ u) ∧
      (∀ q, solveWeightedSpan oracle FStar c w hw ℓ u = some q →
        IsOptimalDeviation ℱ FStar c w ℓ u q) ∧
      (solveWeightedSpan oracle FStar c w hw ℓ u = none ↔
        ¬ IsFeasibleProblem ℱ FStar c ℓ u) := by
  obtain ⟨hc1, hc2⟩ := solveWeightedSpanOracleCalls_le oracle FStar c w hw ℓ u
  have hsome_iff : (∃ q, solveWeightedSpan oracle FStar c w hw ℓ u = some q) ↔
      IsFeasibleProblem ℱ FStar c ℓ u := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, solveWeightedSpanAux_feasible_of_some hw hlu hor hFStar (fun _ h ↦ h) hq⟩
    · intro hfeas
      obtain ⟨pStar, hpStar_mem, qStar, hqStar_eq, _⟩ :=
        exists_subproblem_optimal_of_feasible hw hlu hor hFStar hfeas
      obtain ⟨q, hq, _⟩ := solveWeightedSpanAux_le_of_mem hw _ hpStar_mem hqStar_eq
      exact ⟨q, hq⟩
  have hopt : ∀ q, solveWeightedSpan oracle FStar c w hw ℓ u = some q →
      IsOptimalDeviation ℱ FStar c w ℓ u q :=
    fun _ hq ↦ solveWeightedSpan_isOptimalDeviation_of_some hw hlu hor hFStar hq
  have hnone_iff : solveWeightedSpan oracle FStar c w hw ℓ u = none ↔
      ¬ IsFeasibleProblem ℱ FStar c ℓ u := by
    rw [← hsome_iff, not_exists]
    cases solveWeightedSpan oracle FStar c w hw ℓ u <;> simp
  exact ⟨hc1, hc2, hsome_iff, hopt, hnone_iff⟩

end GeneralSolver

/-! ### Intended-Domain Non-Vacuity Witnesses (`w = ![1, 1/2, 1/3]`) -/

section NonVacuity

/-- Non-unit integer-reciprocal weight vector `w = ![1, 1/2, 1/3]` on `Fin 3`. -/
lemma hasIntReciprocalWeights_w3 :
    HasIntReciprocalWeights (![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹] : Fin 3 → ℝ) := fun s ↦ by
  fin_cases s
  · exact ⟨1, Nat.one_pos, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩

private lemma wNormInvNat_w3 :
    wNormInvNat (![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹] : Fin 3 → ℝ) hasIntReciprocalWeights_w3 = 6 := by
  apply Nat.cast_injective (R := ℝ)
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [coe_wNormInvNat, wNormInv_def, invWeightSum_def, hu,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num

private lemma isMinOracle_pair {S : Type*} (A B : Finset S) :
    IsMinOracle ({A, B} : Set (Finset S))
      (fun cost ↦ if setCost cost A ≤ setCost cost B then A else B) := by
  intro cost
  dsimp only
  split_ifs with h
  · refine ⟨by simp, fun F hF ↦ ?_⟩
    rcases hF with rfl | rfl <;> [exact le_rfl; exact h]
  · refine ⟨by simp, fun F hF ↦ ?_⟩
    rcases hF with rfl | rfl <;> [exact (lt_of_not_ge h).le; exact le_rfl]

/-- Concrete feasible intended-domain instance on `Fin 3` with non-unit weights `w = ![1, 1/2, 1/3]`
and mixed finite/infinite bounds applying `solveWeightedSpan_spec`. -/
theorem example_solveWeightedSpan_feasible :
    let FStar : Finset (Fin 3) := {0, 1}
    let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {2}, {0, 2}}
    let w : Fin 3 → ℝ := ![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹]
    let c : Fin 3 → ℝ := ![2, 2, 1]
    let ℓ : Fin 3 → WithBot ℝ := ![((0 : ℝ) : WithBot ℝ), ⊥, ((-1 : ℝ) : WithBot ℝ)]
    let u : Fin 3 → WithTop ℝ := ![((2 : ℝ) : WithTop ℝ), ((4 : ℝ) : WithTop ℝ), ⊤]
    let oracle : (Fin 3 → ℝ) → Finset (Fin 3) := fun cost ↦
      if setCost cost {0, 1} ≤ setCost cost {2} ∧ setCost cost {0, 1} ≤ setCost cost {0, 2}
      then {0, 1}
      else if setCost cost {2} ≤ setCost cost {0, 2} then {2}
      else {0, 2}
    ∃ q,
      solveWeightedSpan oracle FStar c w hasIntReciprocalWeights_w3 ℓ u = some q ∧
        IsOptimalDeviation ℱ FStar c w ℓ u q ∧
        solveWeightedSpanOracleCalls oracle FStar c w hasIntReciprocalWeights_w3 ℓ u ≤
          16 * (8 * (6 + 1) ^ 6 + 2) := by
  intro FStar ℱ w c ℓ u oracle
  have hlu : ∀ s, botLeTop (ℓ s) (u s) := fun s ↦ by
    fin_cases s <;> [exact (botLeTop_coe_coe 0 2).mpr (by norm_num);
      exact botLeTop_bot _; exact botLeTop_top _]
  have hor : IsMinOracle ℱ oracle := by
    intro cost
    dsimp only [oracle]
    split_ifs with h1 h2
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl <;> [exact le_rfl; exact h1.1; exact h1.2]
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl
      · rw [not_and_or] at h1
        rcases h1 with h1a | h1b
        · exact (lt_of_not_ge h1a).le
        · exact h2.trans (lt_of_not_ge h1b).le
      · exact le_rfl
      · exact h2
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl
      · rw [not_and_or] at h1
        rcases h1 with h1a | h1b
        · exact (lt_of_not_ge h2).le.trans (lt_of_not_ge h1a).le
        · exact (lt_of_not_ge h1b).le
      · exact (lt_of_not_ge h2).le
      · exact le_rfl
  have hfeas : IsFeasibleProblem ℱ FStar c ℓ u := by
    refine ⟨![1, 2, -1], ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩⟩
    · rcases hF with rfl | rfl | rfl
      · exact le_rfl
      · simp [setCost_def, FStar, c]; norm_num
      · simp [setCost_def, FStar, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), c]
        norm_num
    · fin_cases s
      · change inBound ((0 : ℝ) : WithBot ℝ) ((2 : ℝ) : WithTop ℝ) 1
        rw [inBound_iff, botLe_coe, leTop_coe]; norm_num
      · change inBound ⊥ ((4 : ℝ) : WithTop ℝ) 2
        rw [inBound_iff, leTop_coe]; exact ⟨botLe_bot _, by norm_num⟩
      · change inBound ((-1 : ℝ) : WithBot ℝ) ⊤ (-1)
        rw [inBound_iff, botLe_coe]; exact ⟨by norm_num, leTop_top _⟩
  obtain ⟨_, hc2, hsome, hopt, _⟩ := solveWeightedSpan_spec (FStar := FStar) (c := c)
    hasIntReciprocalWeights_w3 hlu hor (by simp [ℱ, FStar])
  obtain ⟨q, hq⟩ := hsome.mpr hfeas
  rw [Fintype.card_fin, wNormInvNat_w3] at hc2
  exact ⟨q, hq, hopt q hq, hc2⟩

/-- Concrete infeasible intended-domain instance on `Fin 3` with non-unit weights
`w = ![1, 1/2, 1/3]` applying `solveWeightedSpan_spec`. -/
theorem example_solveWeightedSpan_infeasible :
    let FStar : Finset (Fin 3) := {0, 1}
    let w : Fin 3 → ℝ := ![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹]
    let c : Fin 3 → ℝ := ![10, 10, 0]
    let ℓ : Fin 3 → WithBot ℝ := ![((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0]
    let u : Fin 3 → WithTop ℝ := ![((1 : ℝ) : WithTop ℝ), ((1 : ℝ) : WithTop ℝ), 1]
    let oracle : (Fin 3 → ℝ) → Finset (Fin 3) :=
      fun cost ↦ if setCost cost {0, 1} ≤ setCost cost {2} then {0, 1} else {2}
    solveWeightedSpan oracle FStar c w hasIntReciprocalWeights_w3 ℓ u = none := by
  intro FStar w c ℓ u oracle
  let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {2}}
  have hlu : ∀ s, botLeTop (ℓ s) (u s) := fun s ↦ by
    fin_cases s <;> exact (botLeTop_coe_coe _ _).mpr (by norm_num)
  have hor : IsMinOracle ℱ oracle := isMinOracle_pair {0, 1} {2}
  have hnfeas : ¬ IsFeasibleProblem ℱ FStar c ℓ u := by
    rintro ⟨p, ⟨_, hopt⟩, hbd⟩
    have h0 : p 0 ≤ 1 := by
      have hb := (hbd 0).2
      change leTop (p 0) ((1 : ℝ) : WithTop ℝ) at hb
      exact (leTop_coe _ _).mp hb
    have h1 : p 1 ≤ 1 := by
      have hb := (hbd 1).2
      change leTop (p 1) ((1 : ℝ) : WithTop ℝ) at hb
      exact (leTop_coe _ _).mp hb
    have h2 : 0 ≤ p 2 := by
      have hb := (hbd 2).1
      change botLe ((0 : ℝ) : WithBot ℝ) (p 2) at hb
      exact (botLe_coe _ _).mp hb
    have hle := hopt {2} (by simp [ℱ])
    simp only [setCost_def, FStar, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_singleton, c] at hle
    norm_num at hle
    linarith
  exact (solveWeightedSpan_spec (FStar := FStar) (c := c) hasIntReciprocalWeights_w3 hlu hor
    (by simp [ℱ, FStar])).2.2.2.2.mpr hnfeas

/-- Concrete full-dimensional `algoTrace_iff` instance on `Fin 3` with non-unit weights
`w = ![1, 1/2, 1/3]`, nonempty `S₀ = {0}` satisfying `uout ≤ 0 ∧ 0 ≤ lin`, and both `F* \ S₀` and
`(S \ F*) \ S₀` nonempty. -/
theorem example_algoTrace_S0_nonempty :
    let FStar : Finset (Fin 3) := {0, 1}
    let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {2}}
    let w : Fin 3 → ℝ := ![1, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹]
    let c : Fin 3 → ℝ := ![0, 2, 1]
    let b : SpecLUBounds (Fin 3) :=
      ⟨{0}, ((0 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ),
        ((2 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ)⟩
    let oracle : (Fin 3 → ℝ) → Finset (Fin 3) :=
      fun cost ↦ if setCost cost {0, 1} ≤ setCost cost {2} then {0, 1} else {2}
    IsSpecLU b FStar ∧
      (b.S₀.Nonempty ∧ (FStar \ b.S₀).Nonempty ∧ ((Finset.univ \ FStar) \ b.S₀).Nonempty) ∧
      ∃ d D : ℝ,
        algoTrace oracle b FStar c w (algoIterBound w hasIntReciprocalWeights_w3) = .optimal d D ∧
        IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) := by
  intro FStar ℱ w c b oracle
  have hspec : IsSpecLU b FStar := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · exact (botLeTop_coe_coe 0 2).mpr (by norm_num)
    · exact (botLeTop_coe_coe (-2) 0).mpr (by norm_num)
    · exact WithBot.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithBot.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  have hor : IsMinOracle ℱ oracle := isMinOracle_pair {0, 1} {2}
  have hS₀ : b.S₀ = ∅ ∨ (b.uout ≤ (0 : WithTop ℝ) ∧ ((0 : ℝ) : WithBot ℝ) ≤ b.lin) :=
    Or.inr ⟨WithTop.coe_le_coe.mpr (by norm_num), WithBot.coe_le_coe.mpr (by norm_num)⟩
  have hfeas : IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
    refine ⟨![0, 2, 0], ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩⟩
    · rcases hF with rfl | rfl <;> simp [setCost_def, FStar, c]
    · fin_cases s
      · rw [SpecLUBounds.lower_of_mem_S₀ _ _ _ (by simp [b]),
          SpecLUBounds.upper_of_mem_S₀ _ _ _ (by simp [b])]
        exact ⟨(botLe_coe 0 0).mpr le_rfl, (leTop_coe 0 0).mpr le_rfl⟩
      · rw [SpecLUBounds.lower_of_mem_FStar _ _ _ (by decide) (by simp [FStar]),
          SpecLUBounds.upper_of_mem_FStar _ _ _ (by decide) (by simp [FStar])]
        simp only [b, w, scaleBot_coe, scaleTop_coe, inBound_iff, botLe_coe, leTop_coe]
        norm_num
      · rw [SpecLUBounds.lower_of_notMem _ _ _ (by decide) (by decide),
          SpecLUBounds.upper_of_notMem _ _ _ (by decide) (by decide)]
        simp only [b, w, scaleBot_coe, scaleTop_coe, inBound_iff, botLe_coe, leTop_coe]
        norm_num
  have hiff := algoTrace_iff (b := b) (FStar := FStar) (c := c) hspec hasIntReciprocalWeights_w3
    hor (by simp [ℱ, FStar]) hS₀
  obtain ⟨d, D, hopt⟩ := hiff.2.2.1.mpr hfeas
  exact ⟨hspec, ⟨⟨0, by simp [b]⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩,
    d, D, hopt, hiff.2.2.2.1 d D hopt⟩

end NonVacuity

end Papers.arxiv_2302_13414
