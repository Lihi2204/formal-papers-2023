module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v1), https://arxiv.org/abs/2308.02306v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02306.SwapCharacterization

/-!
# Robust Logic and Accuracy Testing: Exact Cutting-Plane Algorithm

Formalizes the exact cutting-plane algorithm for `(RO-Σ)` (Section 4.1) and the fixed-length
incremental search procedure `(RO-Σ̂-B)` (Section 4.2.1, including Remarks 3 and 4) from Crimmins,
Halderman, and Sturt (`arXiv:2308.02306v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.isFeasibleROSubset_anti`,
  `BallotStyle.optimalLength_mono_roSubset`, `BallotStyle.optimalLength_roSubset_le_roSwap`,
  and `BallotStyle.exists_isOptimalROSubset`: relaxation monotonicity, lower-bound property, and
  solvability of `(RO-Σ̂)` (`prob:robust-subset`).
- `Papers.arxiv_2308_02306.BallotStyle.isOptimalROSwap_of_isOptimalROSubset_of_not_exists_oracle`,
  `BallotStyle.notMem_of_isFeasibleROSubset_of_isFeasibleOracle`,
  `BallotStyle.cuttingPlane_terminates`, and `BallotStyle.cuttingPlane_terminates_factorial`:
  stopping criterion, strict cut progress, and finite convergence of the cutting-plane algorithm in
  at most `|Σ| = N! - 1` iterations (`appx:cutting`, `prob:oracle`).
- `Papers.arxiv_2308_02306.BallotStyle.IsFeasibleROSubsetB`,
  `BallotStyle.lt_optimalLength_of_not_exists_isFeasibleROSubsetB`,
  `BallotStyle.isOptimalROSubset_of_min_isFeasibleROSubsetB`, and
  `BallotStyle.exists_min_isFeasibleROSubsetB`: fixed-length feasibility problem `(RO-Σ̂-B)` and
  soundness of incremental search over `B` (`prob:robust-subset-B`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 563–638
  (`appx:cutting`, `prob:robust-subset`, `prob:oracle`, `prob:robust-subset-B`, and the two
  remarks at lines 632–637).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section CuttingPlane

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Narrowing the swap subset `Σ̂₁ ⊆ Σ̂₂` enlarges the feasible region of `(RO-Σ̂)`. -/
theorem isFeasibleROSubset_anti (S : BallotStyle Cand Contest)
    {Sigma₁ Sigma₂ : Finset (Equiv.Perm Cand)} (hsub : Sigma₁ ⊆ Sigma₂)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSubset Sigma₂ B β) :
    S.IsFeasibleROSubset Sigma₁ B β := by
  rw [S.isFeasibleROSubset_iff] at hfeas ⊢
  exact ⟨hfeas.1, hfeas.2.1, fun σ hσ ↦ hfeas.2.2 σ (hsub hσ)⟩

/-- Enlarging the swap subset `Σ̂₁ ⊆ Σ̂₂` cannot decrease the optimal deck length of `(RO-Σ̂)`. -/
theorem optimalLength_mono_roSubset (S : BallotStyle Cand Contest)
    {Sigma₁ Sigma₂ : Finset (Equiv.Perm Cand)} (hsub : Sigma₁ ⊆ Sigma₂)
    {B₁ B₂ : ℕ} {β₁ : Fin B₁ → Finset Cand} {β₂ : Fin B₂ → Finset Cand}
    (hopt₁ : S.IsOptimalROSubset Sigma₁ B₁ β₁) (hopt₂ : S.IsOptimalROSubset Sigma₂ B₂ β₂) :
    B₁ ≤ B₂ := by
  rw [S.isOptimalROSubset_iff] at hopt₁ hopt₂
  exact hopt₁.2 B₂ β₂ (S.isFeasibleROSubset_anti hsub hopt₂.1)

/-- For any subset `Σ̂ ⊆ Σ`, the optimal objective value of `(RO-Σ̂)` is a lower bound on the
optimal objective value of `(RO-Σ)` (`prob:robust-subset`). -/
theorem optimalLength_roSubset_le_roSwap (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} (hsub : SigmaHat ⊆ swapSet Cand)
    {B₁ B₂ : ℕ} {β₁ : Fin B₁ → Finset Cand} {β₂ : Fin B₂ → Finset Cand}
    (hopt₁ : S.IsOptimalROSubset SigmaHat B₁ β₁) (hopt₂ : S.IsOptimalROSwap B₂ β₂) :
    B₁ ≤ B₂ := by
  rw [S.isOptimalROSubset_iff] at hopt₁
  rw [S.isOptimalROSwap_iff] at hopt₂
  have hfeas₂ : S.IsFeasibleROSubset (swapSet Cand) B₂ β₂ :=
    (S.isFeasibleROSubset_swapSet_iff B₂ β₂).mpr hopt₂.1
  exact hopt₁.2 B₂ β₂ (S.isFeasibleROSubset_anti hsub hfeas₂)

/-- Every subset `Σ̂ ⊆ Σ` admits a feasible test deck for `(RO-Σ̂)`. -/
theorem exists_isFeasibleROSubset (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} (hsub : SigmaHat ⊆ swapSet Cand) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsFeasibleROSubset SigmaHat B β := by
  obtain ⟨B, β, hfeas⟩ := S.exists_isFeasibleROSwap
  exact ⟨B, β, S.isFeasibleROSubset_anti hsub ((S.isFeasibleROSubset_swapSet_iff B β).mpr hfeas)⟩

/-- Every subset `Σ̂ ⊆ Σ` admits an optimal test deck for `(RO-Σ̂)`. -/
theorem exists_isOptimalROSubset (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} (hsub : SigmaHat ⊆ swapSet Cand) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSubset SigmaHat B β := by
  classical
  have hex := S.exists_isFeasibleROSubset hsub
  let B_opt := Nat.find hex
  obtain ⟨β_opt, hβ_opt⟩ := Nat.find_spec hex
  refine ⟨B_opt, β_opt, ?_⟩
  rw [S.isOptimalROSubset_iff]
  exact ⟨hβ_opt, fun B' β' hB' ↦ Nat.find_min' hex ⟨β', hB'⟩⟩

/-- When `Σ̂ = ∅`, a single empty ballot `(1, ∅)` is optimal for `(RO-Σ̂)`. -/
theorem isOptimalROSubset_empty_const_empty (S : BallotStyle Cand Contest) :
    S.IsOptimalROSubset ∅ 1 (fun _ ↦ ∅) := by
  rw [S.isOptimalROSubset_iff, S.isFeasibleROSubset_iff]
  refine ⟨⟨Nat.succ_pos 0, fun _ ↦ S.empty_mem_validBallots, by simp⟩, fun B' β' hfeas' ↦ ?_⟩
  exact (S.isFeasibleROSubset_iff ∅ B' β').mp hfeas' |>.1

/-- When `Σ̂ = ∅`, the optimal objective value of `(RO-Σ̂)` equals `1`. -/
theorem optimalLength_roSubset_empty_eq_one (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hopt : S.IsOptimalROSubset ∅ B β) :
    B = 1 := by
  have hopt1 := S.isOptimalROSubset_empty_const_empty
  rw [S.isOptimalROSubset_iff] at hopt hopt1
  exact le_antisymm (hopt.2 1 (fun _ ↦ ∅) hopt1.1) (hopt1.2 B β hopt.1)

/-- If the separation problem `(CUT)` admits a feasible solution `σ`, then `(B, β)` is not
feasible for `(RO-Σ)` (`prob:oracle`). -/
theorem not_isFeasibleROSwap_of_isFeasibleOracle (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} {σ : Equiv.Perm Cand}
    (horacle : S.IsFeasibleOracle β σ) :
    ¬ S.IsFeasibleROSwap B β := by
  rw [S.isFeasibleOracle_iff] at horacle
  rw [S.isFeasibleROSwap_def]
  rintro ⟨_, _, hdet⟩
  exact hdet σ horacle.1 horacle.2

/-- If `(CUT)` has no feasible solution for a positive-length valid deck `(B, β)`, then `(B, β)`
is feasible for `(RO-Σ)` (`prob:oracle`). -/
theorem isFeasibleROSwap_of_not_exists_isFeasibleOracle (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hB : 0 < B) (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hno : ¬ ∃ σ : Equiv.Perm Cand, S.IsFeasibleOracle β σ) :
    S.IsFeasibleROSwap B β := by
  rw [S.isFeasibleROSwap_def]
  refine ⟨hB, hβ, fun σ hσ heq ↦ hno ⟨σ, ?_⟩⟩
  rw [S.isFeasibleOracle_iff]
  exact ⟨hσ, heq⟩

/-- Stopping criterion of the cutting-plane algorithm: if `(B, β)` is optimal for `(RO-Σ̂)` with
`Σ̂ ⊆ Σ` and `(CUT)` has no feasible solution, then `(B, β)` is optimal for `(RO-Σ)`. -/
theorem isOptimalROSwap_of_isOptimalROSubset_of_not_exists_oracle (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} (hsub : SigmaHat ⊆ swapSet Cand)
    {B : ℕ} {β : Fin B → Finset Cand} (hopt : S.IsOptimalROSubset SigmaHat B β)
    (hno : ¬ ∃ σ : Equiv.Perm Cand, S.IsFeasibleOracle β σ) :
    S.IsOptimalROSwap B β := by
  rw [S.isOptimalROSubset_iff] at hopt
  have hfeas_sub := (S.isFeasibleROSubset_iff SigmaHat B β).mp hopt.1
  have hfeas_swap :=
    S.isFeasibleROSwap_of_not_exists_isFeasibleOracle hfeas_sub.1 hfeas_sub.2.1 hno
  rw [S.isOptimalROSwap_iff]
  refine ⟨hfeas_swap, fun B' β' hB' ↦ hopt.2 B' β' ?_⟩
  exact S.isFeasibleROSubset_anti hsub ((S.isFeasibleROSubset_swapSet_iff B' β').mpr hB')

/-- Strict cut progress: any feasible solution `σ` of `(CUT)` on a deck `(B, β)` feasible for
`(RO-Σ̂)` cannot already belong to `Σ̂`. -/
theorem notMem_of_isFeasibleROSubset_of_isFeasibleOracle (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ} {β : Fin B → Finset Cand}
    {σ : Equiv.Perm Cand} (hfeas : S.IsFeasibleROSubset SigmaHat B β)
    (horacle : S.IsFeasibleOracle β σ) :
    σ ∉ SigmaHat := by
  rw [S.isFeasibleROSubset_iff] at hfeas
  rw [S.isFeasibleOracle_iff] at horacle
  intro hmem
  exact hfeas.2.2 σ hmem horacle.2

/-- Adding a violated swap `σ` returned by `(CUT)` strictly increases `|Σ̂|` by `1`. -/
theorem card_insert_of_isFeasibleROSubset_of_isFeasibleOracle (S : BallotStyle Cand Contest)
    [DecidableEq (Equiv.Perm Cand)] {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β : Fin B → Finset Cand} {σ : Equiv.Perm Cand}
    (hfeas : S.IsFeasibleROSubset SigmaHat B β) (horacle : S.IsFeasibleOracle β σ) :
    (insert σ SigmaHat).card = SigmaHat.card + 1 :=
  Finset.card_insert_of_notMem (S.notMem_of_isFeasibleROSubset_of_isFeasibleOracle hfeas horacle)

/-- Finite convergence of the cutting-plane algorithm: starting from any `Σ̂_0 ⊆ Σ`, any run that
either terminates (`done t`) or appends a violated swap from `(CUT)` terminates in at most
`|Σ|` iterations (`appx:cutting`). -/
theorem cuttingPlane_terminates (S : BallotStyle Cand Contest)
    [DecidableEq (Equiv.Perm Cand)] (SigmaSeq : ℕ → Finset (Equiv.Perm Cand))
    (done : ℕ → Prop) (h0 : SigmaSeq 0 ⊆ swapSet Cand)
    (hstep : ∀ t : ℕ, ¬ done t →
      ∃ (B : ℕ) (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand),
        S.IsFeasibleROSubset (SigmaSeq t) B β ∧ S.IsFeasibleOracle β σ ∧
          SigmaSeq (t + 1) = insert σ (SigmaSeq t)) :
    ∃ t ≤ (swapSet Cand).card, done t := by
  classical
  by_contra hnot
  push Not at hnot
  let M := (swapSet Cand).card
  have hind : ∀ t ≤ M + 1, SigmaSeq t ⊆ swapSet Cand ∧ t ≤ (SigmaSeq t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨h0, Nat.zero_le _⟩
    | succ t ih =>
      intro ht
      have htM : t ≤ M := Nat.le_of_succ_le_succ ht
      obtain ⟨ih_sub, ih_card⟩ := ih (Nat.le_succ_of_le htM)
      obtain ⟨B, β, σ, hfeas, horacle, hnext⟩ := hstep t (hnot t htM)
      have hcard : (SigmaSeq (t + 1)).card = (SigmaSeq t).card + 1 := by
        rw [hnext]
        exact S.card_insert_of_isFeasibleROSubset_of_isFeasibleOracle hfeas horacle
      have hσ_mem : σ ∈ swapSet Cand := ((S.isFeasibleOracle_iff β σ).mp horacle).1
      refine ⟨?_, by omega⟩
      rw [hnext]
      exact Finset.insert_subset_iff.mpr ⟨hσ_mem, ih_sub⟩
  obtain ⟨hsub_end, hcard_end⟩ := hind (M + 1) le_rfl
  have hle : (SigmaSeq (M + 1)).card ≤ M := Finset.card_le_card hsub_end
  omega

/-- Finite convergence bound in terms of candidate count: the cutting-plane algorithm terminates
within at most `N! - 1` iterations (`appx:cutting`). -/
theorem cuttingPlane_terminates_factorial (S : BallotStyle Cand Contest)
    [DecidableEq (Equiv.Perm Cand)] (SigmaSeq : ℕ → Finset (Equiv.Perm Cand))
    (done : ℕ → Prop) (h0 : SigmaSeq 0 ⊆ swapSet Cand)
    (hstep : ∀ t : ℕ, ¬ done t →
      ∃ (B : ℕ) (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand),
        S.IsFeasibleROSubset (SigmaSeq t) B β ∧ S.IsFeasibleOracle β σ ∧
          SigmaSeq (t + 1) = insert σ (SigmaSeq t)) :
    ∃ t ≤ (Fintype.card Cand).factorial - 1, done t := by
  rw [← card_swapSet Cand]
  exact S.cuttingPlane_terminates SigmaSeq done h0 hstep

/-- Feasibility of a length-`B` deck `β` for the fixed-length subproblem `(RO-Σ̂-B)`
(`prob:robust-subset-B`). -/
def IsFeasibleROSubsetB (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  (∀ b : Fin B, β b ∈ S.validBallots) ∧
    ∀ σ ∈ SigmaHat, S.swapTally σ β ≠ S.honestTally β

@[simp]
theorem isFeasibleROSubsetB_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSubsetB SigmaHat B β ↔
      (∀ b : Fin B, β b ∈ S.validBallots) ∧
        ∀ σ ∈ SigmaHat, S.swapTally σ β ≠ S.honestTally β := by
  rfl

theorem isFeasibleROSubset_iff_pos_and_isFeasibleROSubsetB (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSubset SigmaHat B β ↔ 0 < B ∧ S.IsFeasibleROSubsetB SigmaHat B β := by
  rw [S.isFeasibleROSubset_iff, S.isFeasibleROSubsetB_iff]

/-- If `(RO-Σ̂-B)` has no feasible solution for a candidate length `B` bounded above by the
optimal objective value `B_opt` of `(RO-Σ̂)`, then `B < B_opt` (`prob:robust-subset-B`). -/
theorem lt_optimalLength_of_not_exists_isFeasibleROSubsetB (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B B_opt : ℕ} {β_opt : Fin B_opt → Finset Cand}
    (hopt : S.IsOptimalROSubset SigmaHat B_opt β_opt) (hle : B ≤ B_opt)
    (hno : ¬ ∃ β : Fin B → Finset Cand, S.IsFeasibleROSubsetB SigmaHat B β) :
    B < B_opt := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hlt
  · exfalso
    rw [S.isOptimalROSubset_iff, S.isFeasibleROSubset_iff_pos_and_isFeasibleROSubsetB] at hopt
    exact hno ⟨β_opt, hopt.1.2⟩

/-- Incrementing `B` from any positive lower bound `1 ≤ B₀` on `(RO-Σ̂)` yields an optimal
solution of `(RO-Σ̂)` at the smallest `B ≥ B₀` for which `(RO-Σ̂-B)` is feasible
(`prob:robust-subset-B`). -/
theorem isOptimalROSubset_of_min_isFeasibleROSubsetB (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B₀ B : ℕ} {β : Fin B → Finset Cand}
    (hB₀_pos : 1 ≤ B₀)
    (hLB : ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSubset SigmaHat B' β' → B₀ ≤ B')
    (hB₀_le : B₀ ≤ B) (hfeas : S.IsFeasibleROSubsetB SigmaHat B β)
    (hmin : ∀ B' : ℕ, B₀ ≤ B' → B' < B →
      ¬ ∃ β' : Fin B' → Finset Cand, S.IsFeasibleROSubsetB SigmaHat B' β') :
    S.IsOptimalROSubset SigmaHat B β := by
  rw [S.isOptimalROSubset_iff]
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (hB₀_pos.trans hB₀_le)
  refine ⟨(S.isFeasibleROSubset_iff_pos_and_isFeasibleROSubsetB SigmaHat B β).mpr ⟨hB_pos, hfeas⟩,
    fun B' β' hfeas' ↦ ?_⟩
  have hB₀_le' : B₀ ≤ B' := hLB B' β' hfeas'
  by_contra hlt
  rw [not_le] at hlt
  have hfeasB' : S.IsFeasibleROSubsetB SigmaHat B' β' :=
    ((S.isFeasibleROSubset_iff_pos_and_isFeasibleROSubsetB SigmaHat B' β').mp hfeas').2
  exact hmin B' hB₀_le' hlt ⟨β', hfeasB'⟩

/-- Existence of the first feasible length `B ≥ B₀` in the incremental search for `(RO-Σ̂)`
whenever `Σ̂ ⊆ Σ` and `1 ≤ B₀` is a valid lower bound on `(RO-Σ̂)`. -/
theorem exists_min_isFeasibleROSubsetB (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} (hsub : SigmaHat ⊆ swapSet Cand) {B₀ : ℕ}
    (hB₀_pos : 1 ≤ B₀)
    (hLB : ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSubset SigmaHat B' β' → B₀ ≤ B') :
    ∃ (B : ℕ) (β : Fin B → Finset Cand),
      B₀ ≤ B ∧ S.IsFeasibleROSubsetB SigmaHat B β ∧
        (∀ B' : ℕ, B₀ ≤ B' → B' < B →
          ¬ ∃ β' : Fin B' → Finset Cand, S.IsFeasibleROSubsetB SigmaHat B' β') ∧
        S.IsOptimalROSubset SigmaHat B β := by
  classical
  obtain ⟨B₁, β₁, hfeas₁⟩ := S.exists_isFeasibleROSubset hsub
  have hex : ∃ B : ℕ, B₀ ≤ B ∧ ∃ β : Fin B → Finset Cand, S.IsFeasibleROSubsetB SigmaHat B β :=
    ⟨B₁, hLB B₁ β₁ hfeas₁, β₁,
      ((S.isFeasibleROSubset_iff_pos_and_isFeasibleROSubsetB SigmaHat B₁ β₁).mp hfeas₁).2⟩
  let B := Nat.find hex
  obtain ⟨hB₀_le, β, hfeas⟩ := Nat.find_spec hex
  have hmin : ∀ B' : ℕ, B₀ ≤ B' → B' < B →
      ¬ ∃ β' : Fin B' → Finset Cand, S.IsFeasibleROSubsetB SigmaHat B' β' := by
    intro B' hge hlt hB'
    exact Nat.find_min hex hlt ⟨hge, hB'⟩
  exact ⟨B, β, hB₀_le, hfeas, hmin,
    S.isOptimalROSubset_of_min_isFeasibleROSubsetB hB₀_pos hLB hB₀_le hfeas hmin⟩

end BallotStyle

end CuttingPlane

end Papers.arxiv_2308_02306
