module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.ConcaveDuality

/-!
# $\Gamma$-Counterparts for Uncertain Constraints: Model, LP Dualization, and Concave Fenchel Dual

Model, general LP-dualization reformulation, and concave Fenchel-dualized reformulation for
optimization problems with an uncertain additive constraint $\sum_{i \in \iota} g_i(x, u^i) \le 0$
under budgeted ($\Gamma$-)uncertainty:

1. **General $\Gamma$-constraint model**:
   `gammaConstraintFeasible`, `gammaConstraintCounterpart`, `gammaConstraintFeasible_zero`, and
   `gammaConstraintCounterpart_zero`.
2. **LP-dualized constraint reformulation**: `remodelConstraintFeasible`,
   `remodelConstraintCounterpart`, `fst_image_remodelConstraintFeasible_eq`,
   `gammaConstraintCounterpart_eq_remodel`, and `sInf_gammaConstraintCounterpart_eq_sInf_remodel`.
3. **Concave Fenchel-dualized constraint reformulation**: `concaveDualConstraintFeasible`,
   `concaveDualConstraintCounterpart`, `gammaConstraintCounterpart_eq_concaveDual*`, and
   `sInf_gammaConstraintCounterpart_eq_sInf_concaveDual*`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `UncertainConstraints_OR.tex` (`\label{Sec:UncConst}`,
lines 77--220).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

open TauCeti (piDotPairing)
open VariationalAnalysis (concaveConjugate supportFun)

/-! ### Private helpers -/

section Helpers

private lemma iInf_fst_image_ereal {α σ : Type*} (f : α → ℝ) (S : Set (α × σ)) :
    (⨅ x ∈ Prod.fst '' S, (f x : EReal)) = ⨅ y ∈ S, (f y.1 : EReal) :=
  le_antisymm
    (le_iInf₂ fun y hy ↦ iInf₂_le y.1 ⟨y, hy, rfl⟩)
    (le_iInf₂ fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ iInf₂_le y hy)

private lemma sInf_image_eq_sInf_of_fst_image_eq {α σ : Type*} (f : α → ℝ)
    {S : Set (α × σ)} {T : Set α} (hproj : Prod.fst '' S = T)
    (hT : T.Nonempty) (hbdd : BddBelow (f '' T)) :
    sInf (f '' T) = sInf ((fun y : α × σ ↦ f y.1) '' S) := by
  obtain ⟨x₀, hx₀⟩ := hT
  obtain ⟨y₀, hy₀, _⟩ := hproj ▸ hx₀
  have hbddS : BddBelow ((fun y : α × σ ↦ f y.1) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM ⟨y.1, hproj ▸ ⟨y, hy, rfl⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨f y₀.1, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact csInf_le hbdd ⟨y.1, hproj ▸ ⟨y, hy, rfl⟩, rfl⟩
  · refine le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hproj ▸ hx
    exact csInf_le hbddS ⟨y, hy, rfl⟩

private lemma discreteBudgetMax_eq_dual_attained {ι : Type*} [Fintype ι] (Γ : ℕ) (a : ι → ℝ) :
    (∀ θ : ℝ, ∀ p : ι → ℝ, Optimization.IsBertsimasSimDualFeasible a θ p →
      Optimization.discreteBudgetMax Γ a ≤ (Γ : ℝ) * θ + ∑ i : ι, p i) ∧
    ∃ θStar : ℝ, ∃ pStar : ι → ℝ,
      Optimization.IsBertsimasSimDualFeasible a θStar pStar ∧
        Optimization.discreteBudgetMax Γ a = (Γ : ℝ) * θStar + ∑ i : ι, pStar i := by
  obtain ⟨δStar, hδStar_ext, θStar, pStar, hdualStar, hEqStar⟩ :=
    Optimization.exists_extremePoint_and_bertsimasSimDual_eq (Nat.cast_nonneg Γ) a
  have hprimal : IsGreatest ((fun δ ↦ ∑ i, a i * δ i) '' Optimization.budgetPolytope ι (Γ : ℝ))
      (∑ i, a i * δStar i) :=
    ⟨⟨δStar, extremePoints_subset hδStar_ext, rfl⟩, by
      rintro _ ⟨δ, hδ, rfl⟩
      exact (Optimization.bertsimasSim_weak_duality hδ hdualStar).trans_eq hEqStar.symm⟩
  have hdMax : Optimization.discreteBudgetMax Γ a = ∑ i, a i * δStar i := by
    rw [Optimization.discreteBudgetMax_eq_sSup_budgetPolytope Γ a, hprimal.csSup_eq]
  refine ⟨fun θ p hdual ↦ ?_, θStar, pStar, hdualStar, hdMax.trans hEqStar⟩
  rw [hdMax]
  exact Optimization.bertsimasSim_weak_duality (extremePoints_subset hδStar_ext) hdual

end Helpers

/-! ### Section 1: Model -/

section Model

variable {ι α : Type*} {β : ι → Type*} [Fintype ι]

/-- Feasible set of the $\Gamma$-counterpart for an uncertain additive constraint
`\eqref{Prob:GammaCounterpartuncertainconstrains}`: points `x ∈ X` whose worst-case subset-sum
constraint value over all `S : Finset ι` with `S.card ≤ Γ` is at most `0` in `EReal`. -/
def gammaConstraintFeasible (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) : Set α :=
  {x ∈ X | ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
    gammaSubsetObj g U uBar S x ≤ 0}

lemma gammaConstraintFeasible_def (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) :
    gammaConstraintFeasible X g U uBar = fun (Γ : ℕ) ↦
      {x ∈ X | ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj g U uBar S x ≤ 0} := rfl

@[grind =]
lemma gammaConstraintFeasible_apply (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaConstraintFeasible X g U uBar Γ =
      {x ∈ X | ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj g U uBar S x ≤ 0} := rfl

@[simp, grind =]
lemma mem_gammaConstraintFeasible_iff {X : Set α} {g : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)}
    {uBar : ∀ i, β i} {Γ : ℕ} {x : α} :
    x ∈ gammaConstraintFeasible X g U uBar Γ ↔
      x ∈ X ∧ ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj g U uBar S x ≤ 0 := Iff.rfl

@[simp, grind =]
lemma gammaConstraintFeasible_empty (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaConstraintFeasible (∅ : Set α) g U uBar Γ = ∅ := by
  ext x; simp

@[simp, grind =]
lemma gammaConstraintFeasible_zero (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) :
    gammaConstraintFeasible X g U uBar 0 = {x ∈ X | ∑ i : ι, g i x (uBar i) ≤ 0} := by
  ext x
  rw [mem_gammaConstraintFeasible_iff]
  simp [← EReal.coe_zero]

/-- Optimal value in `EReal` of the $\Gamma$-counterpart with an uncertain additive constraint
`\eqref{Prob:GammaCounterpartuncertainconstrains}`:
$\inf_{x \in \mathrm{gammaConstraintFeasible}(X, g, U, \overline{u}, \Gamma)} f(x)$. -/
noncomputable def gammaConstraintCounterpart (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) : EReal :=
  ⨅ x ∈ gammaConstraintFeasible X g U uBar Γ, (f x : EReal)

lemma gammaConstraintCounterpart_def (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    gammaConstraintCounterpart X f g U uBar = fun (Γ : ℕ) ↦
      ⨅ x ∈ gammaConstraintFeasible X g U uBar Γ, (f x : EReal) := rfl

@[grind =]
lemma gammaConstraintCounterpart_apply (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaConstraintCounterpart X f g U uBar Γ =
      ⨅ x ∈ gammaConstraintFeasible X g U uBar Γ, (f x : EReal) := rfl

@[simp, grind =]
lemma gammaConstraintCounterpart_empty (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaConstraintCounterpart (∅ : Set α) f g U uBar Γ = ⊤ := by
  simp [gammaConstraintCounterpart_apply]

@[simp, grind =]
lemma gammaConstraintCounterpart_zero (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    gammaConstraintCounterpart X f g U uBar 0 =
      ⨅ x ∈ {x ∈ X | ∑ i : ι, g i x (uBar i) ≤ 0}, (f x : EReal) := by
  simp [gammaConstraintCounterpart_apply]

end Model

/-! ### Section 2: LP-dualized constraint reformulation -/

section RemodelDuality

variable {ι α : Type*} {β : ι → Type*} [Fintype ι]

/-- Feasible set of the LP-dualized constraint $\Gamma$-counterpart
`\eqref{Prob:uncertainconstrainsdual}`: triples `(x, p, θ)` with `x ∈ X`, `p ≥ 0`, `θ ≥ 0`,
$\sum_i (g_i(x, \overline{u}^i) + p_i) + \Gamma \theta \le 0$, and
`gammaDeviation (g i) (U i) (uBar i) x ≤ (p i + θ : EReal)` for every `i : ι`. -/
def remodelConstraintFeasible (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) : Set (α × (ι → ℝ) × ℝ) :=
  {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
    (∑ i : ι, (g i xpθ.1 (uBar i) + xpθ.2.1 i)) + (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
    ∀ i, gammaDeviation (g i) (U i) (uBar i) xpθ.1 ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)}

lemma remodelConstraintFeasible_def (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) :
    remodelConstraintFeasible X g U uBar = fun (Γ : ℕ) ↦
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (g i xpθ.1 (uBar i) + xpθ.2.1 i)) + (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, gammaDeviation (g i) (U i) (uBar i) xpθ.1 ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} :=
  rfl

@[grind =]
lemma remodelConstraintFeasible_apply (X : Set α) (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelConstraintFeasible X g U uBar Γ =
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (g i xpθ.1 (uBar i) + xpθ.2.1 i)) + (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, gammaDeviation (g i) (U i) (uBar i) xpθ.1 ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} :=
  rfl

@[simp, grind =]
lemma mem_remodelConstraintFeasible_iff {X : Set α} {g : ∀ i, α → β i → ℝ}
    {U : ∀ i, Set (β i)} {uBar : ∀ i, β i} {Γ : ℕ} {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ remodelConstraintFeasible X g U uBar Γ ↔
      xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (g i xpθ.1 (uBar i) + xpθ.2.1 i)) + (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, gammaDeviation (g i) (U i) (uBar i) xpθ.1 ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) :=
  Iff.rfl

@[simp, grind =]
lemma remodelConstraintFeasible_empty (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelConstraintFeasible (∅ : Set α) g U uBar Γ = ∅ := by
  ext xpθ; simp

/-- Real `sSup` characterization of `remodelConstraintFeasible` when `uBar i ∈ U i` and each
`g i x '' U i` is bounded above on `X`. -/
theorem mem_remodelConstraintFeasible_iff_sSup {X : Set α} {g : ∀ i, α → β i → ℝ}
    {U : ∀ i, Set (β i)} {uBar : ∀ i, β i} (huBar : ∀ i, uBar i ∈ U i)
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (g i x '' U i)) {Γ : ℕ} {x : α} {p : ι → ℝ} {θ : ℝ} :
    (x, p, θ) ∈ remodelConstraintFeasible X g U uBar Γ ↔
      x ∈ X ∧ (∀ i, 0 ≤ p i) ∧ 0 ≤ θ ∧
        (∑ i : ι, (g i x (uBar i) + p i)) + (Γ : ℝ) * θ ≤ 0 ∧
        ∀ i, sSup (g i x '' U i) - g i x (uBar i) ≤ p i + θ := by
  rw [mem_remodelConstraintFeasible_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [gammaDeviation_eq_coe_sSup_sub (g i) (huBar i) (hU_bdd x hx i), EReal.coe_le_coe_iff]

/-- LP-dualized constraint $\Gamma$-counterpart optimal value
`\eqref{Prob:uncertainconstrainsdual}` in `EReal`. -/
noncomputable def remodelConstraintCounterpart (X : Set α) (f : α → ℝ)
    (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) : EReal :=
  ⨅ xpθ ∈ remodelConstraintFeasible X g U uBar Γ, (f xpθ.1 : EReal)

lemma remodelConstraintCounterpart_def (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    remodelConstraintCounterpart X f g U uBar = fun (Γ : ℕ) ↦
      ⨅ xpθ ∈ remodelConstraintFeasible X g U uBar Γ, (f xpθ.1 : EReal) := rfl

@[grind =]
lemma remodelConstraintCounterpart_apply (X : Set α) (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelConstraintCounterpart X f g U uBar Γ =
      ⨅ xpθ ∈ remodelConstraintFeasible X g U uBar Γ, (f xpθ.1 : EReal) := rfl

@[simp, grind =]
lemma remodelConstraintCounterpart_empty (f : α → ℝ) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelConstraintCounterpart (∅ : Set α) f g U uBar Γ = ⊤ := by
  simp [remodelConstraintCounterpart_apply]

/-- **LP-dualized constraint projection equality**: for any
budget `1 ≤ Γ` and `∀ i, uBar i ∈ U i` (without requiring `Γ ≤ Fintype.card ι` or assumptions on
`g` or `U`), the first-coordinate projection of `remodelConstraintFeasible` equals
`gammaConstraintFeasible`. -/
theorem fst_image_remodelConstraintFeasible_eq (X : Set α) (g : ∀ i, α → β i → ℝ)
    (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (huBar : ∀ i, uBar i ∈ U i)
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Prod.fst '' remodelConstraintFeasible X g U uBar Γ =
      gammaConstraintFeasible X g U uBar Γ := by
  ext x
  simp only [Set.mem_image, mem_remodelConstraintFeasible_iff, mem_gammaConstraintFeasible_iff,
    Prod.exists]
  constructor
  · rintro ⟨x', p, θ, ⟨hx', hp, hθ, hsum, hdev⟩, rfl⟩
    refine ⟨hx', ?_⟩
    by_cases htop : ∃ i₀ : ι, gammaDeviation (g i₀) (U i₀) (uBar i₀) x' = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hbad := hdev i₀
      rw [hi₀, top_le_iff] at hbad
      exact absurd hbad (EReal.coe_ne_top _)
    · push Not at htop
      rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar Γ htop,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      let a : ι → ℝ := fun i ↦ (gammaDeviation (g i) (U i) (uBar i) x').toReal
      have ha_coe : ∀ i, ((a i : ℝ) : EReal) = gammaDeviation (g i) (U i) (uBar i) x' :=
        fun i ↦ EReal.coe_toReal (htop i) (gammaDeviation_ne_bot (g i) (huBar i) x')
      have hdual : Optimization.IsBertsimasSimDualFeasible a θ p := by
        rw [Optimization.isBertsimasSimDualFeasible_iff]
        refine ⟨hθ, hp, fun i ↦ ?_⟩
        have hi := hdev i
        rw [← ha_coe i, EReal.coe_le_coe_iff, add_comm] at hi
        exact hi
      have hweak := (discreteBudgetMax_eq_dual_attained Γ a).1 θ p hdual
      rw [Finset.sum_add_distrib] at hsum
      linarith
  · rintro ⟨hx, hsup⟩
    by_cases htop : ∃ i₀ : ι, gammaDeviation (g i₀) (U i₀) (uBar i₀) x = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      rw [gammaSubsetObj_sup_eq_top_of_exists_top hΓ hi₀, top_le_iff] at hsup
      exact absurd hsup EReal.zero_ne_top
    · push Not at htop
      rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar Γ htop,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsup
      let a : ι → ℝ := fun i ↦ (gammaDeviation (g i) (U i) (uBar i) x).toReal
      have ha_coe : ∀ i, ((a i : ℝ) : EReal) = gammaDeviation (g i) (U i) (uBar i) x :=
        fun i ↦ EReal.coe_toReal (htop i) (gammaDeviation_ne_bot (g i) (huBar i) x)
      obtain ⟨_, θStar, pStar, hdualStar, hEqStar⟩ := discreteBudgetMax_eq_dual_attained Γ a
      obtain ⟨hθStar, hpStar, hdomStar⟩ := Optimization.isBertsimasSimDualFeasible_iff.mp hdualStar
      refine ⟨x, pStar, θStar, ⟨hx, hpStar, hθStar, ?_, fun i ↦ ?_⟩, rfl⟩
      · rw [Finset.sum_add_distrib]
        linarith
      · rw [← ha_coe i, EReal.coe_le_coe_iff, add_comm]
        exact hdomStar i

/-- **LP-dualized constraint $\Gamma$-counterpart**: for `1 ≤ Γ` and `∀ i, uBar i ∈ U i`,
`gammaConstraintCounterpart` equals `remodelConstraintCounterpart` in `EReal`. -/
theorem gammaConstraintCounterpart_eq_remodel (X : Set α) (f : α → ℝ)
    (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (huBar : ∀ i, uBar i ∈ U i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaConstraintCounterpart X f g U uBar Γ =
      remodelConstraintCounterpart X f g U uBar Γ := by
  rw [gammaConstraintCounterpart_apply, remodelConstraintCounterpart_apply,
    ← fst_image_remodelConstraintFeasible_eq X g U uBar huBar hΓ, iInf_fst_image_ereal]

/-- Real-valued `sInf` corollary of `gammaConstraintCounterpart_eq_remodel` when the robust
constraint feasible set is nonempty and `f` is bounded below on it. -/
theorem sInf_gammaConstraintCounterpart_eq_sInf_remodel {X : Set α} (f : α → ℝ)
    (g : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (huBar : ∀ i, uBar i ∈ U i) {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (hfeas : (gammaConstraintFeasible X g U uBar Γ).Nonempty)
    (hbdd : BddBelow (f '' gammaConstraintFeasible X g U uBar Γ)) :
    sInf (f '' gammaConstraintFeasible X g U uBar Γ) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦ f xpθ.1) ''
        remodelConstraintFeasible X g U uBar Γ) :=
  sInf_image_eq_sInf_of_fst_image_eq f
    (fst_image_remodelConstraintFeasible_eq X g U uBar huBar hΓ) hfeas hbdd

end RemodelDuality

/-! ### Section 3: Concave Fenchel-dualized constraint reformulation
(`\label{Theo:FenchelConstraint}` part 1) -/

section ConcaveDual

variable {ι α : Type*} {β γ : ι → Type*} [Fintype ι] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

/-- Feasible set of the concave Fenchel-dualized constraint $\Gamma$-counterpart
`\eqref{Prob:FenchelConstraint}`: tuples `(x, p, θ, v)` with `x ∈ X`, `p ≥ 0`, `θ ≥ 0`,
$\sum_i (g_i(x, \overline{u}^i) + p_i) + \Gamma \theta \le 0$, and
`(uBar i)ᵀ (v i) + δ*((A i)ᵀ v i | Z i) - (g i x)_*(v i) - g i x (uBar i) ≤ p i + θ`
for every `i : ι`. -/
def concaveDualConstraintFeasible (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : Set (α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ)) :=
  {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
    (∑ i : ι, (g i xpθv.1 (uBar i) + xpθv.2.1 i)) + (Γ : ℝ) * xpθv.2.2.1 ≤ 0 ∧
    ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
      supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
      concaveConjugate (piDotPairing (β i)) (g i xpθv.1) (domA i) (xpθv.2.2.2 i) -
      (g i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal)}

lemma concaveDualConstraintFeasible_def (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) :
    concaveDualConstraintFeasible X g domA A Z uBar = fun (Γ : ℕ) ↦
      {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        (∑ i : ι, (g i xpθv.1 (uBar i) + xpθv.2.1 i)) + (Γ : ℝ) * xpθv.2.2.1 ≤ 0 ∧
        ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
          concaveConjugate (piDotPairing (β i)) (g i xpθv.1) (domA i) (xpθv.2.2.2 i) -
          (g i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal)} := rfl

@[grind =]
lemma concaveDualConstraintFeasible_apply (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) :
    concaveDualConstraintFeasible X g domA A Z uBar Γ =
      {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        (∑ i : ι, (g i xpθv.1 (uBar i) + xpθv.2.1 i)) + (Γ : ℝ) * xpθv.2.2.1 ≤ 0 ∧
        ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
          concaveConjugate (piDotPairing (β i)) (g i xpθv.1) (domA i) (xpθv.2.2.2 i) -
          (g i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal)} := rfl

@[simp, grind =]
lemma mem_concaveDualConstraintFeasible_iff {X : Set α} {g : ∀ i, α → (β i → ℝ) → ℝ}
    {domA : ∀ i, Set (β i → ℝ)} {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)}
    {uBar : ∀ i, β i → ℝ} {Γ : ℕ} {xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ)} :
    xpθv ∈ concaveDualConstraintFeasible X g domA A Z uBar Γ ↔
      xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        (∑ i : ι, (g i xpθv.1 (uBar i) + xpθv.2.1 i)) + (Γ : ℝ) * xpθv.2.2.1 ≤ 0 ∧
        ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
          concaveConjugate (piDotPairing (β i)) (g i xpθv.1) (domA i) (xpθv.2.2.2 i) -
          (g i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal) :=
  Iff.rfl

@[simp, grind =]
lemma concaveDualConstraintFeasible_empty (g : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) :
    concaveDualConstraintFeasible (∅ : Set α) g domA A Z uBar Γ = ∅ := by
  ext xpθv; simp

/-- Concave Fenchel-dualized constraint $\Gamma$-counterpart optimal value
`\eqref{Prob:FenchelConstraint}` in `EReal`. -/
noncomputable def concaveDualConstraintCounterpart (X : Set α) (f : α → ℝ)
    (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : EReal :=
  ⨅ xpθv ∈ concaveDualConstraintFeasible X g domA A Z uBar Γ, (f xpθv.1 : EReal)

lemma concaveDualConstraintCounterpart_def (X : Set α) (f : α → ℝ)
    (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    concaveDualConstraintCounterpart X f g domA A Z uBar = fun (Γ : ℕ) ↦
      ⨅ xpθv ∈ concaveDualConstraintFeasible X g domA A Z uBar Γ, (f xpθv.1 : EReal) := rfl

@[grind =]
lemma concaveDualConstraintCounterpart_apply (X : Set α) (f : α → ℝ)
    (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) :
    concaveDualConstraintCounterpart X f g domA A Z uBar Γ =
      ⨅ xpθv ∈ concaveDualConstraintFeasible X g domA A Z uBar Γ, (f xpθv.1 : EReal) := rfl

@[simp, grind =]
lemma concaveDualConstraintCounterpart_empty (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) :
    concaveDualConstraintCounterpart (∅ : Set α) f g domA A Z uBar Γ = ⊤ := by
  simp [concaveDualConstraintCounterpart_apply]

private lemma mem_remodelConstraintFeasible_iff_exists_mem_concaveDual {X : Set α}
    {g : ∀ i, α → (β i → ℝ) → ℝ} {domA : ∀ i, Set (β i → ℝ)}
    {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)} {uBar : ∀ i, β i → ℝ}
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (g i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty) {Γ : ℕ} {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ remodelConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ ↔
      ∃ v : ∀ i, β i → ℝ,
        (xpθ.1, xpθ.2.1, xpθ.2.2, v) ∈
          concaveDualConstraintFeasible X g domA A Z uBar Γ := by
  rw [mem_remodelConstraintFeasible_iff]
  simp only [mem_concaveDualConstraintFeasible_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hp, hθ, hsum, hdev⟩
    have hv_ex : ∀ i : ι, ∃ v_i : β i → ℝ,
        (piDotPairing (β i) (uBar i) v_i : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v_i) -
          concaveConjugate (piDotPairing (β i)) (g i xpθ.1) (domA i) v_i -
          (g i xpθ.1 (uBar i) : EReal) ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) :=
      fun i ↦ (gammaDeviation_le_iff_exists_concaveConjugate_le (g i) (A i) (uBar i)
        (hZ i) (hU_sub i) (hg xpθ.1 hx i) (hri i) (xpθ.2.1 i + xpθ.2.2)).mp (hdev i)
    choose v hv using hv_ex
    exact ⟨v, hx, hp, hθ, hsum, hv⟩
  · rintro ⟨v, hx, hp, hθ, hsum, hdual⟩
    exact ⟨hx, hp, hθ, hsum, fun i ↦ (gammaDeviation_le_iff_exists_concaveConjugate_le (g i) (A i)
      (uBar i) (hZ i) (hU_sub i) (hg xpθ.1 hx i) (hri i) (xpθ.2.1 i + xpθ.2.2)).mpr
      ⟨v i, hdual i⟩⟩

/-- **Concave Fenchel-dualized constraint projection equality (`\label{Theo:FenchelConstraint}`
part 1, `domA`-parametric form)**: for `1 ≤ Γ`, convex `Z i`, `U i ⊆ domA i`, `g i x` concave
on `domA i`, overlapping intrinsic interiors, and `uBar i ∈ U i`, the first-coordinate projection
of `concaveDualConstraintFeasible` equals `gammaConstraintFeasible`. -/
theorem fst_image_concaveDualConstraintFeasible_eq
    (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (g i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Prod.fst '' concaveDualConstraintFeasible X g domA A Z uBar Γ =
      gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ := by
  refine Eq.trans ?_ (fst_image_remodelConstraintFeasible_eq X g _ uBar huBar hΓ)
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x', p, θ, v⟩, hmem, rfl⟩
    exact ⟨(x', p, θ), (mem_remodelConstraintFeasible_iff_exists_mem_concaveDual hZ hU_sub hg
      hri).mpr ⟨v, hmem⟩, rfl⟩
  · rintro ⟨⟨x', p, θ⟩, hmem, rfl⟩
    obtain ⟨v, hv⟩ := (mem_remodelConstraintFeasible_iff_exists_mem_concaveDual hZ hU_sub hg
      hri).mp hmem
    exact ⟨(x', p, θ, v), hv, rfl⟩

/-- **Exact `\label{Ass:General}` specialization of `fst_image_concaveDualConstraintFeasible_eq`**
with `domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem fst_image_concaveDualConstraintFeasible_eq_of_mem_ri
    (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (g i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Prod.fst ''
        concaveDualConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
          A Z uBar Γ =
      gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ :=
  fst_image_concaveDualConstraintFeasible_eq X g _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hg
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩) (fun i ↦ intrinsicInterior_subset (huBar_int i))
    hΓ

/-- **Concave Fenchel-dualized constraint $\Gamma$-counterpart (`\label{Theo:FenchelConstraint}`
part 1, `domA`-parametric form)**: `gammaConstraintCounterpart` equals
`concaveDualConstraintCounterpart` in `EReal`. -/
theorem gammaConstraintCounterpart_eq_concaveDual
    (X : Set α) (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (g i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaConstraintCounterpart X f g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveDualConstraintCounterpart X f g domA A Z uBar Γ := by
  rw [gammaConstraintCounterpart_apply, concaveDualConstraintCounterpart_apply,
    ← fst_image_concaveDualConstraintFeasible_eq X g domA A Z uBar hZ hU_sub hg hri huBar hΓ,
    iInf_fst_image_ereal]

/-- **Exact `\label{Ass:General}` specialization of `gammaConstraintCounterpart_eq_concaveDual`**
with `domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem gammaConstraintCounterpart_eq_concaveDual_of_mem_ri
    (X : Set α) (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (g i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaConstraintCounterpart X f g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveDualConstraintCounterpart X f g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
        A Z uBar Γ :=
  gammaConstraintCounterpart_eq_concaveDual X f g _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hg
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩) (fun i ↦ intrinsicInterior_subset (huBar_int i))
    hΓ

/-- Real-valued `sInf` corollary of `gammaConstraintCounterpart_eq_concaveDual` (`domA`-parametric
form) when the robust constraint feasible set is nonempty and `f` is bounded below on it. -/
theorem sInf_gammaConstraintCounterpart_eq_sInf_concaveDual
    {X : Set α} (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (g i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (hfeas : (gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
      uBar Γ).Nonempty)
    (hbdd : BddBelow (f '' gammaConstraintFeasible X g
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ)) :
    sInf (f '' gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
        uBar Γ) =
      sInf ((fun xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ) ↦ f xpθv.1) ''
        concaveDualConstraintFeasible X g domA A Z uBar Γ) :=
  sInf_image_eq_sInf_of_fst_image_eq f
    (fst_image_concaveDualConstraintFeasible_eq X g domA A Z uBar hZ hU_sub hg hri huBar hΓ)
    hfeas hbdd

/-- Exact `\label{Ass:General}` specialization of
`sInf_gammaConstraintCounterpart_eq_sInf_concaveDual` with
`domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem sInf_gammaConstraintCounterpart_eq_sInf_concaveDual_of_mem_ri
    {X : Set α} (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hg : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (g i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (hfeas : (gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
      uBar Γ).Nonempty)
    (hbdd : BddBelow (f '' gammaConstraintFeasible X g
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ)) :
    sInf (f '' gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
        uBar Γ) =
      sInf ((fun xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ) ↦ f xpθv.1) ''
        concaveDualConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
          A Z uBar Γ) :=
  sInf_gammaConstraintCounterpart_eq_sInf_concaveDual f g _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hg
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩) (fun i ↦ intrinsicInterior_subset (huBar_int i))
    hΓ hfeas hbdd

end ConcaveDual

end Papers.arxiv_2304_01688
