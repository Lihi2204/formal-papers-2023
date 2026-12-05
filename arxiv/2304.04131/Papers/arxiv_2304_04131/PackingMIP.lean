module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jezdimir Milosevic, Mathieu Dahan, Saurabh
   Amin, Henrik Sandberg, "Strategic Monitoring of Networked Systems with Heterogeneous Security
   Levels", arXiv:2304.04131, https://arxiv.org/abs/2304.04131v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04131.StructuralBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Nonlinear Set Packing Mixed-Integer Program and Upper Bound Equivalence

This module formalizes the mixed-integer linear programming reformulation $(\mathcal{P})$ of the
nonlinear set packing problem, its reduced-variable formulation under upper bounds on the maximum
set packing cardinality, and the exact formula expressing the set-packing upper bound on the
optimal network monitoring value in terms of the optimal value of $(\mathcal{P})$ under standard
Lean axioms for Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`).

## Main declarations

- `Papers.arxiv_2304_04131.packingBigM`, `IsPackingMIPFeasible`, `packingMIPObj`,
  `IsPackingMIPOptimal`, `packingMIPValue`, `packingMIPExtendedValue`, `packingMIPSupport`.
- `Papers.arxiv_2304_04131.reducedPackingBigM`, `IsReducedPackingMIPFeasible`,
  `reducedPackingMIPObj`, `IsReducedPackingMIPOptimal`, `reducedPackingMIPValue`,
  `reducedPackingMIPExtendedValue`, `exists_isReducedPackingMIPOptimal`,
  `reducedPackingMIPValue_eq_packingMIPValue`,
  `reducedPackingMIPExtendedValue_eq_packingMIPExtendedValue`.
- `Papers.arxiv_2304_04131.largeSetPackings`, `exists_isPackingMIPFeasible_iff`,
  `exists_isPackingMIPOptimal`, `isPackingMIPOptimal_structure`,
  `packingMIPValue_eq_inf'_largeSetPackings`, `packingMIPValue_eq_sInf_isSetPacking`,
  `packingMIPValue_pos`.
- `Papers.arxiv_2304_04131.packingUpperBound_eq_one_sub_one_div_packingMIPValue`,
  `packingUpperBound_eq_one_of_maxSetPackingCard_le`, `packingUpperBound_eq_extended`,
  `packingUpperBound_eq_of_isPackingMIPOptimal`,
  `monitoringValue_le_one_sub_one_div_packingMIPValue`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 3.3 (`\eqref{eq:N}`, lines 625–675, 1636–1638).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_04131

section PackingMIPFormulation

variable {𝒰 𝒳 : Type*}

/-- Objective $\sum_{l = r + 1}^{\bar{m}} \frac{1}{l - r} t_l$ of the reduced-variable set packing
mixed-integer program. -/
noncomputable def reducedPackingMIPObj (mBar r : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc (r + 1) mBar, (1 / ((l : ℝ) - (r : ℝ))) * t l

/-- Objective $\sum_{l = r + 1}^{|\mathcal{U}|} \frac{1}{l - r} t_l$ of the set packing
mixed-integer program $(\mathcal{P})$. -/
noncomputable def packingMIPObj (𝒰 : Type*) [Fintype 𝒰] (r : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), (1 / ((l : ℝ) - (r : ℝ))) * t l

private lemma packingMIPObj_eq_reduced (𝒰 : Type*) [Fintype 𝒰] (r : ℕ) (t : ℕ → ℝ) :
    packingMIPObj 𝒰 r t = reducedPackingMIPObj (Fintype.card 𝒰) r t := by
  simp only [packingMIPObj, reducedPackingMIPObj]

variable [Fintype 𝒰]

/-- Big-$M$ constant $M_2 = |\mathcal{U}| (1 - \max_{u \in \mathcal{U}} \varphi_u)^{-1}$ for the
nonlinear set packing mixed-integer program, returning $0$ when $\mathcal{U}$ is empty. -/
noncomputable def packingBigM (φ : 𝒰 → ℝ) : ℝ :=
  if h : (Finset.univ : Finset 𝒰).Nonempty then
    (Fintype.card 𝒰 : ℝ) * (1 - (Finset.univ : Finset 𝒰).sup' h φ)⁻¹
  else 0

/-- Reduced big-$M$ constant $\bar{m} (1 - \max_{u \in \mathcal{U}} \varphi_u)^{-1}$ parameterized
by a cardinality bound $\bar{m} \in \mathbb{N}$, returning $0$ when $\mathcal{U}$ is empty. -/
noncomputable def reducedPackingBigM (mBar : ℕ) (φ : 𝒰 → ℝ) : ℝ :=
  if h : (Finset.univ : Finset 𝒰).Nonempty then
    (mBar : ℝ) * (1 - (Finset.univ : Finset 𝒰).sup' h φ)⁻¹
  else 0

private lemma packingBigM_eq_reduced (φ : 𝒰 → ℝ) :
    packingBigM φ = reducedPackingBigM (Fintype.card 𝒰) φ := by
  simp only [packingBigM, reducedPackingBigM]

/-- Feasibility predicate for the nonlinear set packing mixed-integer program $(\mathcal{P})$
under sensor budget $r$. -/
def IsPackingMIPFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (t : ℕ → ℝ) (y : 𝒰 → ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ x : 𝒳, ∑ u ∈ U x, y u ≤ 1) ∧
    (∑ u : 𝒰, y u = ∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), (l : ℝ) * z l) ∧
    (∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), z l = 1) ∧
    (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰),
      ∑ u : 𝒰, (1 - φ u)⁻¹ * y u - packingBigM φ * (1 - z l) ≤ t l) ∧
    (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), 0 ≤ t l) ∧
    (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), z l = 0 ∨ z l = 1) ∧
    (∀ u : 𝒰, y u = 0 ∨ y u = 1)

/-- Feasibility predicate for the reduced-variable set packing mixed-integer program indexed over
set packing sizes $l \in \llbracket r + 1, \bar{m} \rrbracket$. -/
def IsReducedPackingMIPFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (mBar r : ℕ)
    (t : ℕ → ℝ) (y : 𝒰 → ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ x : 𝒳, ∑ u ∈ U x, y u ≤ 1) ∧
    (∑ u : 𝒰, y u = ∑ l ∈ Finset.Icc (r + 1) mBar, (l : ℝ) * z l) ∧
    (∑ l ∈ Finset.Icc (r + 1) mBar, z l = 1) ∧
    (∀ l ∈ Finset.Icc (r + 1) mBar,
      ∑ u : 𝒰, (1 - φ u)⁻¹ * y u - reducedPackingBigM mBar φ * (1 - z l) ≤ t l) ∧
    (∀ l ∈ Finset.Icc (r + 1) mBar, 0 ≤ t l) ∧
    (∀ l ∈ Finset.Icc (r + 1) mBar, z l = 0 ∨ z l = 1) ∧
    (∀ u : 𝒰, y u = 0 ∨ y u = 1)

private lemma isPackingMIPFeasible_iff_reduced (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (t : ℕ → ℝ) (y : 𝒰 → ℝ) (z : ℕ → ℝ) :
    IsPackingMIPFeasible U φ r t y z ↔
      IsReducedPackingMIPFeasible U φ (Fintype.card 𝒰) r t y z := by
  simp only [IsPackingMIPFeasible, IsReducedPackingMIPFeasible, packingBigM_eq_reduced]

/-- Global optimality of $(t, y, z)$ for the set packing mixed-integer program $(\mathcal{P})$. -/
abbrev IsPackingMIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (t : ℕ → ℝ) (y : 𝒰 → ℝ) (z : ℕ → ℝ) : Prop :=
  IsPackingMIPFeasible U φ r t y z ∧
    ∀ (t' : ℕ → ℝ) (y' : 𝒰 → ℝ) (z' : ℕ → ℝ),
      IsPackingMIPFeasible U φ r t' y' z' → packingMIPObj 𝒰 r t ≤ packingMIPObj 𝒰 r t'

/-- Global optimality of $(t, y, z)$ for the reduced-variable set packing mixed-integer program. -/
abbrev IsReducedPackingMIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (mBar r : ℕ)
    (t : ℕ → ℝ) (y : 𝒰 → ℝ) (z : ℕ → ℝ) : Prop :=
  IsReducedPackingMIPFeasible U φ mBar r t y z ∧
    ∀ (t' : ℕ → ℝ) (y' : 𝒰 → ℝ) (z' : ℕ → ℝ),
      IsReducedPackingMIPFeasible U φ mBar r t' y' z' →
        reducedPackingMIPObj mBar r t ≤ reducedPackingMIPObj mBar r t'

/-- Optimal value $z^*_{(\mathcal{P})}$ of the set packing mixed-integer program $(\mathcal{P})$ as
the infimum of objective values over all feasible triples $(t, y, z)$. -/
noncomputable def packingMIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ t y z, IsPackingMIPFeasible U φ r t y z ∧ packingMIPObj 𝒰 r t = v}

/-- Optimal value of the reduced-variable set packing mixed-integer program over
$l \in \llbracket r + 1, \bar{m} \rrbracket$. -/
noncomputable def reducedPackingMIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (mBar r : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ t y z,
    IsReducedPackingMIPFeasible U φ mBar r t y z ∧ reducedPackingMIPObj mBar r t = v}

/-- Extended optimal value of $(\mathcal{P})$ in `WithTop ℝ`, equal to `packingMIPValue U φ r` when
$(\mathcal{P})$ is feasible and `⊤` ($+\infty$) when $(\mathcal{P})$ is infeasible. -/
noncomputable def packingMIPExtendedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : WithTop ℝ := by
  classical
  exact if ∃ t y z, IsPackingMIPFeasible U φ r t y z then (packingMIPValue U φ r : WithTop ℝ)
    else ⊤

/-- Extended optimal value of the reduced-variable set packing mixed-integer program in
`WithTop ℝ`, returning `⊤` when infeasible. -/
noncomputable def reducedPackingMIPExtendedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ)
    (mBar r : ℕ) : WithTop ℝ := by
  classical
  exact if ∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z then
    (reducedPackingMIPValue U φ mBar r : WithTop ℝ) else ⊤

/-- Support $\mathrm{supp}(y) = \{u \in \mathcal{U} \mid y_u \neq 0\}$ of a component selection
vector $y : \mathcal{U} \to \mathbb{R}$. -/
noncomputable def packingMIPSupport (y : 𝒰 → ℝ) : Finset 𝒰 := by
  classical exact Finset.univ.filter fun u ↦ y u ≠ 0

/-- A component belongs to `packingMIPSupport y` if and only if $y_u \neq 0$. -/
@[simp]
theorem mem_packingMIPSupport {y : 𝒰 → ℝ} {u : 𝒰} : u ∈ packingMIPSupport y ↔ y u ≠ 0 := by
  classical simp [packingMIPSupport]

/-- Definitional expansion of `reducedPackingMIPObj`. -/
lemma reducedPackingMIPObj_def (mBar r : ℕ) (t : ℕ → ℝ) :
    reducedPackingMIPObj mBar r t =
      ∑ l ∈ Finset.Icc (r + 1) mBar, (1 / ((l : ℝ) - (r : ℝ))) * t l := by rfl

/-- Definitional expansion of `packingMIPObj`. -/
lemma packingMIPObj_def (r : ℕ) (t : ℕ → ℝ) :
    packingMIPObj 𝒰 r t =
      ∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), (1 / ((l : ℝ) - (r : ℝ))) * t l := by rfl

/-- Definitional expansion of `packingBigM`. -/
lemma packingBigM_def (φ : 𝒰 → ℝ) :
    packingBigM φ = if h : (Finset.univ : Finset 𝒰).Nonempty then
      (Fintype.card 𝒰 : ℝ) * (1 - (Finset.univ : Finset 𝒰).sup' h φ)⁻¹ else 0 := by rfl

/-- Definitional expansion of `reducedPackingBigM`. -/
lemma reducedPackingBigM_def (mBar : ℕ) (φ : 𝒰 → ℝ) :
    reducedPackingBigM mBar φ = if h : (Finset.univ : Finset 𝒰).Nonempty then
      (mBar : ℝ) * (1 - (Finset.univ : Finset 𝒰).sup' h φ)⁻¹ else 0 := by rfl

/-- Unfolding equivalence for `IsPackingMIPFeasible`. -/
lemma isPackingMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ} :
    IsPackingMIPFeasible U φ r t y z ↔
      (∀ x : 𝒳, ∑ u ∈ U x, y u ≤ 1) ∧
      (∑ u : 𝒰, y u = ∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), (l : ℝ) * z l) ∧
      (∑ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), z l = 1) ∧
      (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰),
        ∑ u : 𝒰, (1 - φ u)⁻¹ * y u - packingBigM φ * (1 - z l) ≤ t l) ∧
      (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), 0 ≤ t l) ∧
      (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), z l = 0 ∨ z l = 1) ∧
      (∀ u : 𝒰, y u = 0 ∨ y u = 1) := by rfl

/-- Unfolding equivalence for `IsReducedPackingMIPFeasible`. -/
lemma isReducedPackingMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {mBar r : ℕ}
    {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ} :
    IsReducedPackingMIPFeasible U φ mBar r t y z ↔
      (∀ x : 𝒳, ∑ u ∈ U x, y u ≤ 1) ∧
      (∑ u : 𝒰, y u = ∑ l ∈ Finset.Icc (r + 1) mBar, (l : ℝ) * z l) ∧
      (∑ l ∈ Finset.Icc (r + 1) mBar, z l = 1) ∧
      (∀ l ∈ Finset.Icc (r + 1) mBar,
        ∑ u : 𝒰, (1 - φ u)⁻¹ * y u - reducedPackingBigM mBar φ * (1 - z l) ≤ t l) ∧
      (∀ l ∈ Finset.Icc (r + 1) mBar, 0 ≤ t l) ∧
      (∀ l ∈ Finset.Icc (r + 1) mBar, z l = 0 ∨ z l = 1) ∧
      (∀ u : 𝒰, y u = 0 ∨ y u = 1) := by rfl

/-- Definitional expansion of `packingMIPValue`. -/
lemma packingMIPValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    packingMIPValue U φ r =
      sInf {v : ℝ | ∃ t y z, IsPackingMIPFeasible U φ r t y z ∧ packingMIPObj 𝒰 r t = v} := by rfl

/-- Definitional expansion of `reducedPackingMIPValue`. -/
lemma reducedPackingMIPValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (mBar r : ℕ) :
    reducedPackingMIPValue U φ mBar r = sInf {v : ℝ | ∃ t y z,
      IsReducedPackingMIPFeasible U φ mBar r t y z ∧ reducedPackingMIPObj mBar r t = v} := by rfl

/-- Definitional expansion of `packingMIPExtendedValue`. -/
lemma packingMIPExtendedValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    packingMIPExtendedValue U φ r = by
      classical
      exact if ∃ t y z, IsPackingMIPFeasible U φ r t y z then (packingMIPValue U φ r : WithTop ℝ)
        else ⊤ := by rfl

/-- Definitional expansion of `reducedPackingMIPExtendedValue`. -/
lemma reducedPackingMIPExtendedValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (mBar r : ℕ) :
    reducedPackingMIPExtendedValue U φ mBar r = by
      classical
      exact if ∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z then
        (reducedPackingMIPValue U φ mBar r : WithTop ℝ) else ⊤ := by rfl

end PackingMIPFormulation

section FeasibilityAndNonlinearPackingEquivalence

private lemma exists_unique_one_of_sum_eq_one {I : Finset ℕ} {z : ℕ → ℝ}
    (hz01 : ∀ l ∈ I, z l = 0 ∨ z l = 1) (hsum : ∑ l ∈ I, z l = 1) :
    ∃ l₀ ∈ I, ∀ l ∈ I, z l = if l = l₀ then 1 else 0 := by
  have hex : ∃ l₀ ∈ I, z l₀ = 1 := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero fun l hl ↦ (hz01 l hl).resolve_right (hnone l hl)]
  obtain ⟨l₀, hl₀I, hl₀1⟩ := hex
  refine ⟨l₀, hl₀I, fun l hlI ↦ ?_⟩
  split_ifs with hll₀
  · exact hll₀ ▸ hl₀1
  · refine (hz01 l hlI).resolve_right fun h1 ↦ ?_
    have hsub : ({l₀, l} : Finset ℕ) ⊆ I := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hl₀I
      · exact (Finset.mem_singleton.mp hk') ▸ hlI
    have hpair : ∑ k ∈ ({l₀, l} : Finset ℕ), z k ≤ ∑ k ∈ I, z k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
        rcases hz01 k hk with h | h <;> simp [h]
    rw [Finset.sum_pair (Ne.symm hll₀), hl₀1, h1, hsum] at hpair; linarith

variable {𝒰 𝒳 : Type*} [Fintype 𝒰]

private lemma harmonicWeightSum_le_reducedPackingBigM {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1)
    {mBar : ℕ} {T : Finset 𝒰} (hTne : T.Nonempty) (hTcard : T.card ≤ mBar) :
    harmonicWeightSum φ T ≤ reducedPackingBigM mBar φ := by
  obtain ⟨u₀, _⟩ := hTne
  have hUniv : (Finset.univ : Finset 𝒰).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  simp only [reducedPackingBigM, hUniv, ↓reduceDIte]
  set φmax := (Finset.univ : Finset 𝒰).sup' hUniv φ
  have hδmax : 0 < 1 - φmax := sub_pos.mpr ((Finset.sup'_lt_iff hUniv).mpr fun u _ ↦ hφlt u)
  calc
    harmonicWeightSum φ T = ∑ u ∈ T, (1 - φ u)⁻¹ := harmonicWeightSum_def φ T
    _ ≤ ∑ _ ∈ T, (1 - φmax)⁻¹ := Finset.sum_le_sum fun u _ ↦
        inv_anti₀ hδmax (sub_le_sub_left (Finset.le_sup' φ (Finset.mem_univ u)) 1)
    _ = (T.card : ℝ) * (1 - φmax)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (mBar : ℝ) * (1 - φmax)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (inv_nonneg.mpr hδmax.le)

variable [DecidableEq 𝒰]

/-- Finite collection $\{T \subseteq \mathcal{U} \mid \mathrm{IsSetPacking}\,U\,T \wedge r < |T|\}$
of set packings strictly larger than sensor budget $r$. -/
noncomputable def largeSetPackings (U : 𝒳 → Finset 𝒰) (r : ℕ) : Finset (Finset 𝒰) := by
  classical exact Finset.univ.filter fun T ↦ IsSetPacking U T ∧ r < T.card

/-- Membership in `largeSetPackings U r` holds iff $T$ is a set packing of cardinality $> r$. -/
@[simp]
theorem mem_largeSetPackings {U : 𝒳 → Finset 𝒰} {r : ℕ} {T : Finset 𝒰} :
    T ∈ largeSetPackings U r ↔ IsSetPacking U T ∧ r < T.card := by
  classical simp [largeSetPackings]

/-- `largeSetPackings U r` is nonempty whenever $r < m^*$. -/
theorem largeSetPackings_nonempty {U : 𝒳 → Finset 𝒰} {r : ℕ} (hr : r < maxSetPackingCard U) :
    (largeSetPackings U r).Nonempty := by
  obtain ⟨T, hT, hcard⟩ := exists_isSetPacking_card_eq_maxSetPackingCard U
  exact ⟨T, mem_largeSetPackings.mpr ⟨hT, hcard.symm ▸ hr⟩⟩

private lemma maxSetPackingCard_le_card_univ (U : 𝒳 → Finset 𝒰) :
    maxSetPackingCard U ≤ Fintype.card 𝒰 := by
  obtain ⟨T, -, hcard⟩ := exists_isSetPacking_card_eq_maxSetPackingCard U
  exact hcard ▸ Finset.card_le_univ T

private lemma binary_indicator_on_support {y : 𝒰 → ℝ} (hy01 : ∀ u : 𝒰, y u = 0 ∨ y u = 1) (u : 𝒰) :
    y u = if u ∈ packingMIPSupport y then 1 else 0 := by
  rcases hy01 u with h | h <;> simp [h]

private lemma reducedFeasible_to_setPacking {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {mBar r : ℕ}
    {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ} (hfeas : IsReducedPackingMIPFeasible U φ mBar r t y z) :
    let T := packingMIPSupport y
    IsSetPacking U T ∧ r < T.card ∧ T.card ≤ mBar ∧
      (∀ l ∈ Finset.Icc (r + 1) mBar, z l = if l = T.card then 1 else 0) ∧
      harmonicWeightSum φ T ≤ t T.card ∧
      harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) ≤ reducedPackingMIPObj mBar r t := by
  rcases hfeas with ⟨hpack, hsize, hone, hprod, ht0, hz01, hy01⟩
  set T := packingMIPSupport y
  have hy_ind : ∀ u : 𝒰, y u = if u ∈ T then 1 else 0 := binary_indicator_on_support hy01
  have hTpack : IsSetPacking U T := by
    rw [isSetPacking_def]; intro x
    have hfilt : (U x).filter (· ∈ T) = T ∩ U x := by ext u; simp [Finset.mem_inter, and_comm]
    have hsum_x : ∑ u ∈ U x, y u = ((T ∩ U x).card : ℝ) := by
      simp_rw [hy_ind]; rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (hsum_x ▸ hpack x : ((T ∩ U x).card : ℝ) ≤ (1 : ℝ))
  have hsum_y : ∑ u : 𝒰, y u = (T.card : ℝ) := by
    simp_rw [hy_ind]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨l₀, hl₀I, hzl⟩ := exists_unique_one_of_sum_eq_one hz01 hone
  have hsum_lz : ∑ l ∈ Finset.Icc (r + 1) mBar, (l : ℝ) * z l = (l₀ : ℝ) := by
    rw [Finset.sum_eq_single l₀ (fun l hl hne ↦ by simp [hzl l hl, hne])
      (fun h ↦ absurd hl₀I h)]
    simp [hzl l₀ hl₀I]
  have hTcard_eq : T.card = l₀ := by exact_mod_cast hsum_y.symm.trans (hsize.trans hsum_lz)
  subst hTcard_eq
  have hrlt : r < T.card := Nat.lt_of_succ_le (Finset.mem_Icc.mp hl₀I).1
  have hTmBar : T.card ≤ mBar := (Finset.mem_Icc.mp hl₀I).2
  have hharm_eq : ∑ u : 𝒰, (1 - φ u)⁻¹ * y u = harmonicWeightSum φ T := by
    simp_rw [hy_ind, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, harmonicWeightSum_def]
  have hharm_le : harmonicWeightSum φ T ≤ t T.card := by
    simpa [hharm_eq, hzl T.card hl₀I] using hprod T.card hl₀I
  have hden_pos : 0 < (T.card : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (T.card : ℝ) := by exact_mod_cast hrlt
    linarith
  have hobj_le :
      harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) ≤ reducedPackingMIPObj mBar r t := by
    calc
      harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) =
          (1 / ((T.card : ℝ) - (r : ℝ))) * harmonicWeightSum φ T := (one_div_mul_eq_div _ _).symm
      _ ≤ (1 / ((T.card : ℝ) - (r : ℝ))) * t T.card :=
        mul_le_mul_of_nonneg_left hharm_le (one_div_nonneg.mpr hden_pos.le)
      _ ≤ ∑ l ∈ Finset.Icc (r + 1) mBar, (1 / ((l : ℝ) - (r : ℝ))) * t l := by
        refine Finset.single_le_sum (f := fun l : ℕ ↦ (1 / ((l : ℝ) - (r : ℝ))) * t l)
          (fun l hl ↦ ?_) hl₀I
        have hlr : (r : ℝ) < (l : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (Finset.mem_Icc.mp hl).1
        exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (ht0 l hl)
  exact ⟨hTpack, hrlt, hTmBar, hzl, hharm_le, hobj_le⟩

private lemma setPacking_to_reducedFeasible {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar r : ℕ} {T : Finset 𝒰} (hTpack : IsSetPacking U T)
    (hrlt : r < T.card) (hTmBar : T.card ≤ mBar) :
    ∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z ∧ packingMIPSupport y = T ∧
      reducedPackingMIPObj mBar r t = harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hrlt)
  have hTI : T.card ∈ Finset.Icc (r + 1) mBar := Finset.mem_Icc.mpr ⟨hrlt, hTmBar⟩
  let t : ℕ → ℝ := fun l ↦ if l = T.card then harmonicWeightSum φ T else 0
  let y : 𝒰 → ℝ := fun u ↦ if u ∈ T then 1 else 0
  let z : ℕ → ℝ := fun l ↦ if l = T.card then 1 else 0
  have hharm_eq : ∑ u : 𝒰, (1 - φ u)⁻¹ * y u = harmonicWeightSum φ T := by
    dsimp [y]; simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, harmonicWeightSum_def]
  refine ⟨t, y, z, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by ext u; simp [y], ?_⟩
  · intro x; dsimp [y]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (U x).filter (· ∈ T) = T ∩ U x := by ext u; simp [Finset.mem_inter, and_comm]
    rw [hfilt]; exact_mod_cast ((isSetPacking_def U T ▸ hTpack) x)
  · dsimp [y, z]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_eq_single T.card (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hTI h)]
    simp
  · dsimp [z]
    rw [Finset.sum_eq_single T.card (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hTI h)]; simp
  · intro l _; rw [hharm_eq]; dsimp [t, z]; split_ifs
    · simp
    · linarith [harmonicWeightSum_le_reducedPackingBigM hφlt hTne hTmBar]
  · intro l _; dsimp [t]; split_ifs; exacts [(harmonicWeightSum_pos hφlt hTne).le, le_rfl]
  · intro l _; dsimp [z]; split_ifs <;> simp
  · intro u; dsimp [y]; split_ifs <;> simp
  · rw [reducedPackingMIPObj,
      Finset.sum_eq_single T.card (fun _ _ hne ↦ by simp [t, hne]) (fun h ↦ absurd hTI h)]
    simp [t, inv_mul_eq_div]

/-- Every feasible solution $(t, y, z)$ of $(\mathcal{P})$ induces a set packing
$\mathrm{supp}(y) \subseteq \mathcal{U}$ of cardinality strictly greater than $r$ whose nonlinear
packing ratio lower-bounds the MIP objective value. -/
theorem isPackingMIPFeasible_support {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ} (hfeas : IsPackingMIPFeasible U φ r t y z) :
    IsSetPacking U (packingMIPSupport y) ∧ r < (packingMIPSupport y).card ∧
      harmonicWeightSum φ (packingMIPSupport y) /
          (((packingMIPSupport y).card : ℝ) - (r : ℝ)) ≤
        packingMIPObj 𝒰 r t := by
  obtain ⟨hT, hrlt, _, _, _, hobj⟩ := reducedFeasible_to_setPacking
    ((isPackingMIPFeasible_iff_reduced U φ r t y z).mp hfeas)
  exact ⟨hT, hrlt, (packingMIPObj_eq_reduced 𝒰 r t).symm ▸ hobj⟩

/-- When $\varphi_u < 1$ everywhere and $m^* \le \bar{m}$, the reduced-variable set packing MIP is
feasible if and only if $r < m^*$. -/
theorem exists_isReducedPackingMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) (r : ℕ) :
    (∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z) ↔ r < maxSetPackingCard U := by
  refine ⟨fun ⟨t, y, z, hfeas⟩ ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨hTpack, hrlt, _, _, _, _⟩ := reducedFeasible_to_setPacking hfeas
    exact lt_of_lt_of_le hrlt (card_le_maxSetPackingCard hTpack)
  · obtain ⟨T, hTpack, hTcard⟩ := exists_isSetPacking_card_eq_maxSetPackingCard U
    obtain ⟨t, y, z, hfeas, _, _⟩ :=
      setPacking_to_reducedFeasible hφlt hTpack (hTcard.symm ▸ hr) (hTcard ▸ hmBar)
    exact ⟨t, y, z, hfeas⟩

/-- When $\varphi_u < 1$ everywhere, the set packing MIP $(\mathcal{P})$ is feasible if and only
if the sensor budget satisfies $r < m^*$. -/
theorem exists_isPackingMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) (r : ℕ) :
    (∃ t y z, IsPackingMIPFeasible U φ r t y z) ↔ r < maxSetPackingCard U := by
  simp_rw [isPackingMIPFeasible_iff_reduced]
  exact exists_isReducedPackingMIPFeasible_iff hφlt (maxSetPackingCard_le_card_univ U) r

private lemma exists_isReducedPackingMIPOptimal_eq_inf' {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) {r : ℕ}
    (hr : r < maxSetPackingCard U) :
    ∃ t y z, IsReducedPackingMIPOptimal U φ mBar r t y z ∧
      reducedPackingMIPObj mBar r t =
        (largeSetPackings U r).inf' (largeSetPackings_nonempty hr)
          (fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ))) := by
  let ratio : Finset 𝒰 → ℝ := fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ))
  obtain ⟨T₀, hT₀mem, hT₀min⟩ := Finset.exists_mem_eq_inf' (largeSetPackings_nonempty hr) ratio
  rcases mem_largeSetPackings.mp hT₀mem with ⟨hT₀pack, hT₀r⟩
  obtain ⟨t, y, z, hfeas, _, hobj⟩ := setPacking_to_reducedFeasible hφlt hT₀pack hT₀r
    ((card_le_maxSetPackingCard hT₀pack).trans hmBar)
  refine ⟨t, y, z, ⟨hfeas, fun t' y' z' hfeas' ↦ ?_⟩, hobj.trans hT₀min.symm⟩
  obtain ⟨hT'pack, hT'r, _, _, _, hobj'⟩ := reducedFeasible_to_setPacking hfeas'
  exact (hobj.trans hT₀min.symm).le.trans
    ((Finset.inf'_le ratio (mem_largeSetPackings.mpr ⟨hT'pack, hT'r⟩)).trans hobj')

/-- When $r < m^* \le \bar{m}$ and $\varphi_u < 1$ everywhere, the reduced-variable set packing
MIP optimal value equals $\min_{T \in \mathcal{T},\, r < |T|} \frac{S_T}{|T| - r}$. -/
theorem reducedPackingMIPValue_eq_inf'_largeSetPackings {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) {r : ℕ}
    (hr : r < maxSetPackingCard U) :
    reducedPackingMIPValue U φ mBar r =
      (largeSetPackings U r).inf' (largeSetPackings_nonempty hr)
        (fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ))) := by
  obtain ⟨t, y, z, ⟨hfeas, hopt⟩, hobj⟩ := exists_isReducedPackingMIPOptimal_eq_inf' hφlt hmBar hr
  let S := {v : ℝ | ∃ t' y' z',
    IsReducedPackingMIPFeasible U φ mBar r t' y' z' ∧ reducedPackingMIPObj mBar r t' = v}
  have hmem : reducedPackingMIPObj mBar r t ∈ S := ⟨t, y, z, hfeas, rfl⟩
  have hlb : ∀ v ∈ S, reducedPackingMIPObj mBar r t ≤ v := by
    rintro _ ⟨t', y', z', hf', rfl⟩; exact hopt t' y' z' hf'
  exact (le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)).trans hobj

/-- Attainment of the optimal value of the reduced-variable set packing MIP when
$r < m^* \le \bar{m}$ and $\varphi_u < 1$. -/
theorem exists_isReducedPackingMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) {r : ℕ}
    (hr : r < maxSetPackingCard U) :
    ∃ t y z, IsReducedPackingMIPOptimal U φ mBar r t y z ∧
      reducedPackingMIPObj mBar r t = reducedPackingMIPValue U φ mBar r := by
  obtain ⟨t, y, z, hopt, hobj⟩ := exists_isReducedPackingMIPOptimal_eq_inf' hφlt hmBar hr
  exact ⟨t, y, z, hopt,
    hobj.trans (reducedPackingMIPValue_eq_inf'_largeSetPackings hφlt hmBar hr).symm⟩

/-- When $r < m^*$ and $\varphi_u < 1$ everywhere, the optimal value of $(\mathcal{P})$ equals
$\min_{T \in \mathcal{T},\, r < |T|} \frac{S_T}{|T| - r}$. -/
theorem packingMIPValue_eq_inf'_largeSetPackings {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < maxSetPackingCard U) :
    packingMIPValue U φ r =
      (largeSetPackings U r).inf' (largeSetPackings_nonempty hr)
        (fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ))) := by
  have heq : packingMIPValue U φ r = reducedPackingMIPValue U φ (Fintype.card 𝒰) r := by
    simp only [packingMIPValue, reducedPackingMIPValue, isPackingMIPFeasible_iff_reduced,
      packingMIPObj_eq_reduced]
  exact heq.trans
    (reducedPackingMIPValue_eq_inf'_largeSetPackings hφlt (maxSetPackingCard_le_card_univ U) hr)

/-- Set-infimum formulation of the nonlinear set packing equivalence: when $r < m^*$ and
$\varphi_u < 1$, `packingMIPValue U φ r` equals the infimum of $\frac{S_T}{|T| - r}$ over all set
packings $T \subseteq \mathcal{U}$ of cardinality strictly greater than $r$. -/
theorem packingMIPValue_eq_sInf_isSetPacking {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < maxSetPackingCard U) :
    packingMIPValue U φ r =
      sInf {v : ℝ | ∃ T : Finset 𝒰, IsSetPacking U T ∧ r < T.card ∧
        harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) = v} := by
  rw [packingMIPValue_eq_inf'_largeSetPackings hφlt hr]
  let ratio : Finset 𝒰 → ℝ := fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ))
  obtain ⟨T₀, hT₀mem, hT₀min⟩ := Finset.exists_mem_eq_inf' (largeSetPackings_nonempty hr) ratio
  rcases mem_largeSetPackings.mp hT₀mem with ⟨hT₀pack, hT₀r⟩
  let S := {v : ℝ | ∃ T : Finset 𝒰, IsSetPacking U T ∧ r < T.card ∧ ratio T = v}
  have hmem : ratio T₀ ∈ S := ⟨T₀, hT₀pack, hT₀r, rfl⟩
  have hlb : ∀ v ∈ S, (largeSetPackings U r).inf' (largeSetPackings_nonempty hr) ratio ≤ v := by
    rintro _ ⟨T, hTp, hTr, rfl⟩
    exact Finset.inf'_le ratio (mem_largeSetPackings.mpr ⟨hTp, hTr⟩)
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (hT₀min ▸ csInf_le ⟨_, hlb⟩ hmem)

/-- Attainment of the optimal value of $(\mathcal{P})$ when $r < m^*$ and $\varphi_u < 1$. -/
theorem exists_isPackingMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < maxSetPackingCard U) :
    ∃ t y z, IsPackingMIPOptimal U φ r t y z ∧ packingMIPObj 𝒰 r t = packingMIPValue U φ r := by
  obtain ⟨t, y, z, hopt, hobj⟩ :=
    exists_isReducedPackingMIPOptimal_eq_inf' hφlt (maxSetPackingCard_le_card_univ U) hr
  have hopt' : IsPackingMIPOptimal U φ r t y z := by
    simpa only [IsPackingMIPOptimal, IsReducedPackingMIPOptimal, isPackingMIPFeasible_iff_reduced,
      packingMIPObj_eq_reduced] using hopt
  refine ⟨t, y, z, hopt', ?_⟩
  rw [packingMIPObj_eq_reduced, hobj, packingMIPValue_eq_inf'_largeSetPackings hφlt hr]

/-- When $r < m^*$ and $\varphi_u < 1$ everywhere, the optimal value of $(\mathcal{P})$ is
strictly positive. -/
theorem packingMIPValue_pos {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) {r : ℕ}
    (hr : r < maxSetPackingCard U) : 0 < packingMIPValue U φ r := by
  rw [packingMIPValue_eq_inf'_largeSetPackings hφlt hr, Finset.lt_inf'_iff]
  intro T hT
  rcases mem_largeSetPackings.mp hT with ⟨_, hTr⟩
  have hden : 0 < (T.card : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (T.card : ℝ) := by exact_mod_cast hTr
    linarith
  exact div_pos (harmonicWeightSum_pos hφlt (Finset.card_pos.mp (Nat.zero_lt_of_lt hTr))) hden

/-- Structural characterization of every optimal solution $(t, y, z)$ of $(\mathcal{P})$ when
$\varphi_u < 1$: $T = \mathrm{supp}(y)$ is a set packing of size $> r$, $t_{|T|} = S_T$, every
other auxiliary variable $t_l$ on $\llbracket r + 1, |\mathcal{U}| \rrbracket$ vanishes, and the
objective value equals both $\frac{S_T}{|T| - r}$ and `packingMIPValue U φ r`. -/
theorem isPackingMIPOptimal_structure {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1)
    {r : ℕ} {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ} (hopt : IsPackingMIPOptimal U φ r t y z) :
    let T := packingMIPSupport y
    IsSetPacking U T ∧ r < T.card ∧ t T.card = harmonicWeightSum φ T ∧
      (∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), l ≠ T.card → t l = 0) ∧
      packingMIPObj 𝒰 r t = harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) ∧
      packingMIPObj 𝒰 r t = packingMIPValue U φ r := by
  rcases hopt with ⟨hfeas, hmin⟩
  obtain ⟨hTpack, hrlt, hTmBar, _, hharm_le, hobj_ge'⟩ := reducedFeasible_to_setPacking
    ((isPackingMIPFeasible_iff_reduced U φ r t y z).mp hfeas)
  have hobj_ge : harmonicWeightSum φ (packingMIPSupport y) /
      (((packingMIPSupport y).card : ℝ) - (r : ℝ)) ≤ packingMIPObj 𝒰 r t :=
    (packingMIPObj_eq_reduced 𝒰 r t).symm ▸ hobj_ge'
  set T := packingMIPSupport y
  obtain ⟨t', y', z', hfeas', _, hobj'⟩ := setPacking_to_reducedFeasible hφlt hTpack hrlt hTmBar
  have hfeasP' : IsPackingMIPFeasible U φ r t' y' z' :=
    (isPackingMIPFeasible_iff_reduced U φ r t' y' z').mpr hfeas'
  have hobj_eq : packingMIPObj 𝒰 r t = harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) :=
    le_antisymm ((hmin t' y' z' hfeasP').trans_eq
      ((packingMIPObj_eq_reduced 𝒰 r t').trans hobj')) hobj_ge
  have hr_max : r < maxSetPackingCard U := lt_of_lt_of_le hrlt (card_le_maxSetPackingCard hTpack)
  obtain ⟨t₀, y₀, z₀, ⟨hfeas₀, _⟩, hval₀⟩ := exists_isPackingMIPOptimal hφlt hr_max
  have hval_eq : packingMIPObj 𝒰 r t = packingMIPValue U φ r :=
    le_antisymm ((hmin t₀ y₀ z₀ hfeas₀).trans_eq hval₀) (by
      rw [packingMIPValue_eq_inf'_largeSetPackings hφlt hr_max]
      exact (Finset.inf'_le _ (mem_largeSetPackings.mpr ⟨hTpack, hrlt⟩)).trans hobj_ge)
  have hTI : T.card ∈ Finset.Icc (r + 1) (Fintype.card 𝒰) := Finset.mem_Icc.mpr ⟨hrlt, hTmBar⟩
  have hnonneg : ∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰),
      0 ≤ (1 / ((l : ℝ) - (r : ℝ))) * t l := fun l hl ↦ by
    have hlr : (r : ℝ) < (l : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (Finset.mem_Icc.mp hl).1
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (hfeas.2.2.2.2.1 l hl)
  have hsplit : packingMIPObj 𝒰 r t = (1 / ((T.card : ℝ) - (r : ℝ))) * t T.card +
      ∑ l ∈ (Finset.Icc (r + 1) (Fintype.card 𝒰)).erase T.card,
        (1 / ((l : ℝ) - (r : ℝ))) * t l := by
    rw [packingMIPObj, ← Finset.add_sum_erase _ _ hTI]
  have hcoeff_pos : 0 < 1 / ((T.card : ℝ) - (r : ℝ)) := by
    have : (r : ℝ) < (T.card : ℝ) := by exact_mod_cast hrlt
    exact one_div_pos.mpr (by linarith)
  have hrest_nonneg : 0 ≤ ∑ l ∈ (Finset.Icc (r + 1) (Fintype.card 𝒰)).erase T.card,
      (1 / ((l : ℝ) - (r : ℝ))) * t l :=
    Finset.sum_nonneg fun l hl ↦ hnonneg l (Finset.mem_of_mem_erase hl)
  have hmain_ge : harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) ≤
      (1 / ((T.card : ℝ) - (r : ℝ))) * t T.card := by
    rw [← one_div_mul_eq_div]; exact mul_le_mul_of_nonneg_left hharm_le hcoeff_pos.le
  have hrest_zero : ∑ l ∈ (Finset.Icc (r + 1) (Fintype.card 𝒰)).erase T.card,
      (1 / ((l : ℝ) - (r : ℝ))) * t l = 0 := by linarith
  have htT_eq : t T.card = harmonicWeightSum φ T := by
    refine mul_left_cancel₀ hcoeff_pos.ne' ?_
    rw [← one_div_mul_eq_div] at hobj_eq; linarith
  have htl_zero : ∀ l ∈ Finset.Icc (r + 1) (Fintype.card 𝒰), l ≠ T.card → t l = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦
      hnonneg l (Finset.mem_of_mem_erase hl)).mp hrest_zero
    intro l hl hne
    have hlr : (r : ℝ) < (l : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (Finset.mem_Icc.mp hl).1
    exact (mul_eq_zero.mp (hall l (Finset.mem_erase.mpr ⟨hne, hl⟩))).resolve_left
      (one_div_pos.mpr (by linarith)).ne'
  exact ⟨hTpack, hrlt, htT_eq, htl_zero, hobj_eq, hval_eq⟩

/-- For any upper bound $\bar{m} \ge m^*$ on the maximum set packing cardinality, the
reduced-variable set packing MIP has the same optimal value as $(\mathcal{P})$. -/
theorem reducedPackingMIPValue_eq_packingMIPValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) (r : ℕ) :
    reducedPackingMIPValue U φ mBar r = packingMIPValue U φ r := by
  by_cases hr : r < maxSetPackingCard U
  · rw [reducedPackingMIPValue_eq_inf'_largeSetPackings hφlt hmBar hr,
      packingMIPValue_eq_inf'_largeSetPackings hφlt hr]
  · have hno1 : ¬ ∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z := by
      rwa [exists_isReducedPackingMIPFeasible_iff hφlt hmBar r]
    have hno2 : ¬ ∃ t y z, IsPackingMIPFeasible U φ r t y z := by
      rwa [exists_isPackingMIPFeasible_iff hφlt r]
    have hempty1 : {v : ℝ | ∃ t y z,
        IsReducedPackingMIPFeasible U φ mBar r t y z ∧ reducedPackingMIPObj mBar r t = v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨t, y, z, hf, _⟩ ↦ hno1 ⟨t, y, z, hf⟩
    have hempty2 : {v : ℝ | ∃ t y z,
        IsPackingMIPFeasible U φ r t y z ∧ packingMIPObj 𝒰 r t = v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨t, y, z, hf, _⟩ ↦ hno2 ⟨t, y, z, hf⟩
    rw [reducedPackingMIPValue, packingMIPValue, hempty1, hempty2]

/-- For any upper bound $\bar{m} \ge m^*$ on the maximum set packing cardinality, the
reduced-variable set packing MIP has the same extended optimal value in `WithTop ℝ` as
$(\mathcal{P})$. -/
theorem reducedPackingMIPExtendedValue_eq_packingMIPExtendedValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {mBar : ℕ} (hmBar : maxSetPackingCard U ≤ mBar) (r : ℕ) :
    reducedPackingMIPExtendedValue U φ mBar r = packingMIPExtendedValue U φ r := by
  classical
  have hiff : (∃ t y z, IsReducedPackingMIPFeasible U φ mBar r t y z) ↔
      (∃ t y z, IsPackingMIPFeasible U φ r t y z) :=
    (exists_isReducedPackingMIPFeasible_iff hφlt hmBar r).trans
      (exists_isPackingMIPFeasible_iff hφlt r).symm
  simp only [reducedPackingMIPExtendedValue, packingMIPExtendedValue, hiff,
    reducedPackingMIPValue_eq_packingMIPValue hφlt hmBar r]

end FeasibilityAndNonlinearPackingEquivalence

section PackingUpperBoundEquivalence

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]

/-- When $m^* \le r$ and $\varphi_u < 1$ everywhere, every nonempty set packing has cardinality at
most $r$, so `packingUpperBound U φ r` equals $1$ and $(\mathcal{P})$ has extended optimal value
`⊤`. -/
theorem packingUpperBound_eq_one_of_maxSetPackingCard_le {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : maxSetPackingCard U ≤ r) :
    packingUpperBound U φ r = 1 ∧ packingMIPExtendedValue U φ r = ⊤ := by
  refine ⟨le_antisymm (packingUpperBound_le_one U φ r) ?_, ?_⟩
  · refine le_packingUpperBound_iff.mpr ⟨le_rfl, fun T hTne hTpack ↦ ?_⟩
    have hTle : (T.card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (card_le_maxSetPackingCard hTpack).trans hr
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : (T.card : ℝ) - (r : ℝ) ≤ 0)
      (harmonicWeightSum_pos hφlt hTne).le]
  · classical
    have hno : ¬ ∃ t y z, IsPackingMIPFeasible U φ r t y z := by
      rw [exists_isPackingMIPFeasible_iff hφlt r]; omega
    simp [packingMIPExtendedValue, hno]

/-- Exact formula for the set-packing upper bound via the optimal value of $(\mathcal{P})$ when
$r < m^*$ and $\varphi_u < 1$:
$\min\{1, \min_{T \in \mathcal{T}} (1 - \frac{|T| - r}{S_T})\} = 1 - \frac{1}{z^*_{(\mathcal{P})}}$.
-/
theorem packingUpperBound_eq_one_sub_one_div_packingMIPValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < maxSetPackingCard U) :
    packingUpperBound U φ r = 1 - 1 / packingMIPValue U φ r := by
  have hvpos : 0 < packingMIPValue U φ r := packingMIPValue_pos hφlt hr
  refine le_antisymm ?_ ?_
  · obtain ⟨T₀, hT₀mem, hT₀eq⟩ := Finset.exists_mem_eq_inf' (largeSetPackings_nonempty hr)
      (fun T ↦ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)))
    rcases mem_largeSetPackings.mp hT₀mem with ⟨hT₀pack, hT₀r⟩
    have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hT₀r)
    have hv_eq : packingMIPValue U φ r = harmonicWeightSum φ T₀ / ((T₀.card : ℝ) - (r : ℝ)) :=
      (packingMIPValue_eq_inf'_largeSetPackings hφlt hr).trans hT₀eq
    calc
      packingUpperBound U φ r ≤ 1 - ((T₀.card : ℝ) - (r : ℝ)) / harmonicWeightSum φ T₀ :=
        packingUpperBound_le_of_isSetPacking φ r hT₀ne hT₀pack
      _ = 1 - 1 / packingMIPValue U φ r := by rw [hv_eq, one_div_div]
  · refine le_packingUpperBound_iff.mpr ⟨sub_le_self 1 (one_div_pos.mpr hvpos).le, ?_⟩
    intro T hTne hTpack
    by_cases hTr : r < T.card
    · have hle : packingMIPValue U φ r ≤ harmonicWeightSum φ T / ((T.card : ℝ) - (r : ℝ)) := by
        rw [packingMIPValue_eq_inf'_largeSetPackings hφlt hr]
        exact Finset.inf'_le _ (mem_largeSetPackings.mpr ⟨hTpack, hTr⟩)
      have hdiv := one_div_le_one_div_of_le hvpos hle
      rw [one_div_div] at hdiv; linarith
    · have hTle : (T.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_not_lt hTr
      linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : (T.card : ℝ) - (r : ℝ) ≤ 0)
        (harmonicWeightSum_pos hφlt hTne).le, one_div_pos.mpr hvpos]

/-- Unconditional extended-value equality between the set-packing upper bound and
$1 - 1 / z^*_{(\mathcal{P})}$, interpreting $1 / z^*_{(\mathcal{P})} = 0$ when
$z^*_{(\mathcal{P})} = \top$ ($+\infty$). -/
theorem packingUpperBound_eq_extended {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1)
    (r : ℕ) :
    packingUpperBound U φ r =
      match packingMIPExtendedValue U φ r with
      | ⊤ => 1
      | (v : ℝ) => 1 - 1 / v := by
  classical
  by_cases hr : r < maxSetPackingCard U
  · have hfeas : ∃ t y z, IsPackingMIPFeasible U φ r t y z :=
      (exists_isPackingMIPFeasible_iff hφlt r).mpr hr
    simp [packingMIPExtendedValue, hfeas,
      packingUpperBound_eq_one_sub_one_div_packingMIPValue hφlt hr]
  · obtain ⟨hub, hext⟩ :=
      packingUpperBound_eq_one_of_maxSetPackingCard_le hφlt (Nat.le_of_not_lt hr)
    simp [hub, hext]

/-- Every optimal solution $(t, y, z)$ of $(\mathcal{P})$ recovers an optimal set packing
$T = \mathrm{supp}(y)$ attaining `packingUpperBound U φ r`. -/
theorem packingUpperBound_eq_of_isPackingMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφlt : ∀ u, φ u < 1) {r : ℕ} {t : ℕ → ℝ} {y : 𝒰 → ℝ} {z : ℕ → ℝ}
    (hopt : IsPackingMIPOptimal U φ r t y z) :
    packingUpperBound U φ r =
      1 - (((packingMIPSupport y).card : ℝ) - (r : ℝ)) /
        harmonicWeightSum φ (packingMIPSupport y) := by
  obtain ⟨hTpack, hrlt, _, _, hobj_eq, hval_eq⟩ := isPackingMIPOptimal_structure hφlt hopt
  have hr_max : r < maxSetPackingCard U := lt_of_lt_of_le hrlt (card_le_maxSetPackingCard hTpack)
  rw [packingUpperBound_eq_one_sub_one_div_packingMIPValue hφlt hr_max, ← hval_eq, hobj_eq,
    one_div_div]

/-- When $r < m^*$ and $\varphi_u < 1$ everywhere, the optimal network monitoring value is
upper-bounded by $1 - 1 / z^*_{(\mathcal{P})}$. -/
theorem monitoringValue_le_one_sub_one_div_packingMIPValue [Fintype 𝒳] {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < maxSetPackingCard U) :
    monitoringValue U φ r ≤ 1 - 1 / packingMIPValue U φ r :=
  (monitoringValue_le_packingUpperBound hφlt r).trans_eq
    (packingUpperBound_eq_one_sub_one_div_packingMIPValue hφlt hr)

end PackingUpperBoundEquivalence

end Papers.arxiv_2304_04131
