module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_01489.Zonification

import Mathlib.Tactic.Linarith

/-!
# Joint Zonification and Pricing Problem

Formalization of Section 4 and the epigraph reformulation in Section 5 of Jiali Deng and Giovanni
Pantuso, *Zonification and Pricing in Carsharing* (`arXiv:2312.01489v1`).

## Main declarations

- **Joint zonification and pricing feasibility (Problem (3))**:
  `Papers.arxiv_2312_01489.IsPricingFeasible`, `Papers.arxiv_2312_01489.isPricingFeasible_def`,
  `Papers.arxiv_2312_01489.isPricingFeasible_iff`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.isTessellationMatrix`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.zone_price_sum_eq_one_of_generators`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.zone_price_eq_zero_of_not_generator_left`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.zone_price_eq_zero_of_not_generator_right`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.exists_unique_zone_price`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.exists_unique_station_price`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.station_price_eq_zone_price`.
- **Epigraph reformulation (Eq. (4)) and relaxed master problem (RMP)**:
  `Papers.arxiv_2312_01489.IsMasterFeasible`, `Papers.arxiv_2312_01489.isMasterFeasible_def`,
  `Papers.arxiv_2312_01489.isMasterFeasible_iff`, `Papers.arxiv_2312_01489.IsRMPFeasible`,
  `Papers.arxiv_2312_01489.isRMPFeasible_def`, `Papers.arxiv_2312_01489.isRMPFeasible_iff`,
  `Papers.arxiv_2312_01489.pricingOptValue`, `Papers.arxiv_2312_01489.masterOptValue`,
  `Papers.arxiv_2312_01489.masterOptValue_eq_pricingOptValue`.
- **Non-vacuity witness**: `Papers.arxiv_2312_01489.exists_nontrivial_isPricingFeasible`.

## Source correspondence

- Problem (3) (constraints (3b)–(3h)):
  `Papers.arxiv_2312_01489.IsPricingFeasible`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.zone_price_sum_eq_one_of_generators`,
  `Papers.arxiv_2312_01489.IsPricingFeasible.station_price_eq_zone_price`.
- Eq. (4): `Papers.arxiv_2312_01489.IsMasterFeasible`,
  `Papers.arxiv_2312_01489.masterOptValue_eq_pricingOptValue`.
- (RMP): `Papers.arxiv_2312_01489.IsRMPFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01489

section PricingProblem

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- Feasibility predicate for the joint zonification and pricing problem
`\label{eq:pricing_problem}` (constraints `\label{zpc1}`–`\label{eq:pricing_problem:range}`):
1. `a ∈ T`: `IsTessellationMatrix d S a`;
2. `λ, α` are binary in `{0, 1}`;
3. `\label{zpc1}`: `∑ l, λ i j l ≥ a i i + a j j - 1` for all `i, j`;
4. `\label{zpc2}`: `∑ l, λ i j l ≤ a i i` for all `i, j`;
5. `\label{zpc3}`: `∑ l, λ i j l ≤ a j j` for all `i, j`;
6. `\label{spc1}`: `a i₁ j₁ + a i₂ j₂ + λ j₁ j₂ l ≤ α i₁ i₂ l + 2` for all `i₁, i₂, j₁, j₂, l`;
7. `\label{spc2}`: `∑ l, α i j l = 1` for all `i, j`. -/
def IsPricingFeasible (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) : Prop :=
  IsTessellationMatrix d S a ∧
    (∀ i j l, lam i j l = 0 ∨ lam i j l = 1) ∧
    (∀ i j l, alf i j l = 0 ∨ alf i j l = 1) ∧
    (∀ i j, a i i + a j j - 1 ≤ ∑ l : L, lam i j l) ∧
    (∀ i j, ∑ l : L, lam i j l ≤ a i i) ∧
    (∀ i j, ∑ l : L, lam i j l ≤ a j j) ∧
    (∀ i₁ i₂ j₁ j₂ l, a i₁ j₁ + a i₂ j₂ + lam j₁ j₂ l ≤ alf i₁ i₂ l + 2) ∧
    (∀ i j, ∑ l : L, alf i j l = 1)

lemma isPricingFeasible_def (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    IsPricingFeasible d S a lam alf =
      (IsTessellationMatrix d S a ∧
        (∀ i j l, lam i j l = 0 ∨ lam i j l = 1) ∧
        (∀ i j l, alf i j l = 0 ∨ alf i j l = 1) ∧
        (∀ i j, a i i + a j j - 1 ≤ ∑ l : L, lam i j l) ∧
        (∀ i j, ∑ l : L, lam i j l ≤ a i i) ∧
        (∀ i j, ∑ l : L, lam i j l ≤ a j j) ∧
        (∀ i₁ i₂ j₁ j₂ l, a i₁ j₁ + a i₂ j₂ + lam j₁ j₂ l ≤ alf i₁ i₂ l + 2) ∧
        (∀ i j, ∑ l : L, alf i j l = 1)) := rfl

@[simp, grind =]
lemma isPricingFeasible_iff (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    IsPricingFeasible d S a lam alf ↔
      IsTessellationMatrix d S a ∧
        (∀ i j l, lam i j l = 0 ∨ lam i j l = 1) ∧
        (∀ i j l, alf i j l = 0 ∨ alf i j l = 1) ∧
        (∀ i j, a i i + a j j - 1 ≤ ∑ l : L, lam i j l) ∧
        (∀ i j, ∑ l : L, lam i j l ≤ a i i) ∧
        (∀ i j, ∑ l : L, lam i j l ≤ a j j) ∧
        (∀ i₁ i₂ j₁ j₂ l, a i₁ j₁ + a i₂ j₂ + lam j₁ j₂ l ≤ alf i₁ i₂ l + 2) ∧
        (∀ i j, ∑ l : L, alf i j l = 1) := Iff.rfl

/-- Projection extracting the discrete tessellation feasibility of `a`. -/
lemma IsPricingFeasible.isTessellationMatrix {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) : IsTessellationMatrix d S a := h.1

/-- Constraints `\label{zpc1}`–`\label{zpc3}` force `∑ l, lam i j l = 1` whenever both `i` and `j`
are chosen generators (`a i i = 1` and `a j j = 1`). -/
theorem IsPricingFeasible.zone_price_sum_eq_one_of_generators {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) {i j : ι}
    (hi : a i i = 1) (hj : a j j = 1) :
    ∑ l : L, lam i j l = 1 := by
  have hGe := h.2.2.2.1 i j
  have hLe := h.2.2.2.2.1 i j
  linarith

/-- Constraint `\label{zpc2}` forces `lam i j l = 0` for all `l` whenever `i` is not a generator. -/
theorem IsPricingFeasible.zone_price_eq_zero_of_not_generator_left {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) {i j : ι} (hi : a i i = 0) (l : L) :
    lam i j l = 0 := by
  have hNonneg : ∀ l' : L, 0 ≤ lam i j l' := fun l' ↦ by
    rcases h.2.1 i j l' with h0 | h1 <;> linarith
  have hSingle : lam i j l ≤ ∑ l' : L, lam i j l' :=
    Finset.single_le_sum (fun l' _ ↦ hNonneg l') (Finset.mem_univ l)
  have hLe := h.2.2.2.2.1 i j
  linarith [hNonneg l]

/-- Constraint `\label{zpc3}` forces `lam i j l = 0` for all `l` whenever `j` is not a generator. -/
theorem IsPricingFeasible.zone_price_eq_zero_of_not_generator_right {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) {i j : ι} (hj : a j j = 0) (l : L) :
    lam i j l = 0 := by
  have hNonneg : ∀ l' : L, 0 ≤ lam i j l' := fun l' ↦ by
    rcases h.2.1 i j l' with h0 | h1 <;> linarith
  have hSingle : lam i j l ≤ ∑ l' : L, lam i j l' :=
    Finset.single_le_sum (fun l' _ ↦ hNonneg l') (Finset.mem_univ l)
  have hLe := h.2.2.2.2.2.1 i j
  linarith [hNonneg l]

private lemma exists_unique_one_of_binary_sum_one {β : Type*} [Fintype β] {f : β → ℝ}
    (hBin : ∀ b, f b = 0 ∨ f b = 1) (hSum : ∑ b : β, f b = 1) :
    ∃! b : β, f b = 1 := by
  have hNonneg : ∀ b, 0 ≤ f b := fun b ↦ by rcases hBin b with h0 | h1 <;> linarith
  have hEx : ∃ b, f b = 1 := by
    by_contra hNone
    push Not at hNone
    have hZ : ∑ b : β, f b = 0 := Finset.sum_eq_zero fun b _ ↦ by
      rcases hBin b with h0 | h1
      · exact h0
      · exact (hNone b h1).elim
    linarith
  rcases hEx with ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  by_contra hne
  classical
  have hPair : f b' + f b ≤ ∑ x : β, f x := by
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({b', b} : Finset β)) (Finset.subset_univ _) (fun x _ _ ↦ hNonneg x)
    rwa [Finset.sum_pair hne] at hLe
  linarith

/-- Between any two chosen generators `j₁` and `j₂`, a feasible pricing solution selects a unique
price level `l ∈ L` with `lam j₁ j₂ l = 1`. -/
theorem IsPricingFeasible.exists_unique_zone_price {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) {j₁ j₂ : ι}
    (hj₁ : a j₁ j₁ = 1) (hj₂ : a j₂ j₂ = 1) :
    ∃! l : L, lam j₁ j₂ l = 1 :=
  exists_unique_one_of_binary_sum_one (h.2.1 j₁ j₂)
    (h.zone_price_sum_eq_one_of_generators hj₁ hj₂)

/-- Between any two stations `i₁` and `i₂`, constraint `\label{spc2}` ensures a unique price level
`l ∈ L` with `alf i₁ i₂ l = 1`. -/
theorem IsPricingFeasible.exists_unique_station_price {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) (i₁ i₂ : ι) :
    ∃! l : L, alf i₁ i₂ l = 1 :=
  exists_unique_one_of_binary_sum_one (h.2.2.1 i₁ i₂) (h.2.2.2.2.2.2.2 i₁ i₂)

/-- **Zone-to-station price inheritance (`\label{spc1}` + `\label{spc2}`)**:
if station `i₁` belongs to zone `j₁` (`a i₁ j₁ = 1`) and station `i₂` belongs to zone `j₂`
(`a i₂ j₂ = 1`), then the station-to-station price vector `alf i₁ i₂` coincides identically with
the zone-to-zone price vector `lam j₁ j₂`. -/
theorem IsPricingFeasible.station_price_eq_zone_price {d : ι → ι → ℝ} {S : ℕ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (h : IsPricingFeasible d S a lam alf) {i₁ i₂ j₁ j₂ : ι}
    (h₁ : a i₁ j₁ = 1) (h₂ : a i₂ j₂ = 1) (l : L) :
    alf i₁ i₂ l = lam j₁ j₂ l := by
  have hj₁ : a j₁ j₁ = 1 := by
    have hLe := h.1.2.2.2.1 i₁ j₁
    rcases h.1.1 j₁ j₁ with h0 | h1 <;> linarith
  have hj₂ : a j₂ j₂ = 1 := by
    have hLe := h.1.2.2.2.1 i₂ j₂
    rcases h.1.1 j₂ j₂ with h0 | h1 <;> linarith
  rcases h.exists_unique_zone_price hj₁ hj₂ with ⟨l₀, hl₀, hUniqZ⟩
  rcases h.exists_unique_station_price i₁ i₂ with ⟨l₁, hl₁, hUniqS⟩
  have hAlf0 : alf i₁ i₂ l₀ = 1 := by
    have hIneq := h.2.2.2.2.2.2.1 i₁ i₂ j₁ j₂ l₀
    rcases h.2.2.1 i₁ i₂ l₀ with h0 | h1 <;> linarith
  have hEqL : l₀ = l₁ := hUniqS l₀ hAlf0
  subst hEqL
  by_cases hl : l = l₀
  · rw [hl, hAlf0, hl₀]
  · have hLam0 : lam j₁ j₂ l = 0 := by
      rcases h.2.1 j₁ j₂ l with h0 | h1
      · exact h0
      · exact (hl (hUniqZ l h1)).elim
    have hAlfZero : alf i₁ i₂ l = 0 := by
      rcases h.2.2.1 i₁ i₂ l with h0 | h1
      · exact h0
      · exact (hl (hUniqS l h1)).elim
    rw [hAlfZero, hLam0]

end PricingProblem

/-! ### Epigraph reformulation (`\label{eq:mp_formulation}`) and RMP (`\label{eq:RMP}`) -/

section EpigraphMaster

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- Feasibility for the epigraph master reformulation `\label{eq:mp_formulation}`:
`(a, λ, α)` satisfies `\label{zpc1}`–`\label{eq:pricing_problem:range}` and `φ ≤ Q a λ α`. -/
def IsMasterFeasible (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) : Prop :=
  IsPricingFeasible d S a lam alf ∧ phi ≤ Q a lam alf

lemma isMasterFeasible_def (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsMasterFeasible d S Q a lam alf phi =
      (IsPricingFeasible d S a lam alf ∧ phi ≤ Q a lam alf) := rfl

@[simp, grind =]
lemma isMasterFeasible_iff (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsMasterFeasible d S Q a lam alf phi ↔
      IsPricingFeasible d S a lam alf ∧ phi ≤ Q a lam alf := Iff.rfl

/-- Feasibility for the relaxed master problem `\label{eq:RMP}` (dropping `φ ≤ Q a λ α`). -/
def IsRMPFeasible (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (_phi : ℝ) : Prop :=
  IsPricingFeasible d S a lam alf

lemma isRMPFeasible_def (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsRMPFeasible d S a lam alf phi = IsPricingFeasible d S a lam alf := rfl

@[simp, grind =]
lemma isRMPFeasible_iff (d : ι → ι → ℝ) (S : ℕ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsRMPFeasible d S a lam alf phi ↔ IsPricingFeasible d S a lam alf := Iff.rfl

/-- Optimal objective value of `\label{eq:pricing_problem}`:
$\sup \{ Q(a, \lambda, \alpha) \mid (a, \lambda, \alpha) \text{ feasible} \}$. -/
noncomputable def pricingOptValue (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ a lam alf, IsPricingFeasible d S a lam alf ∧ z = Q a lam alf}

lemma pricingOptValue_def (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) :
    pricingOptValue d S Q =
      sSup {z : ℝ | ∃ a lam alf, IsPricingFeasible d S a lam alf ∧ z = Q a lam alf} := rfl

/-- Optimal objective value of the epigraph master problem `\label{eq:mp_formulation}`:
$\sup \{ \phi \mid (a, \lambda, \alpha, \phi) \text{ master-feasible} \}$. -/
noncomputable def masterOptValue (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) : ℝ :=
  sSup {phi : ℝ | ∃ a lam alf, IsMasterFeasible d S Q a lam alf phi}

lemma masterOptValue_def (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) :
    masterOptValue d S Q =
      sSup {phi : ℝ | ∃ a lam alf, IsMasterFeasible d S Q a lam alf phi} := rfl

/-- The set of feasible binary triples `(a, lam, alf)` is finite because `ι` and `L` are finite
types and all coordinates lie in `{0, 1}`. -/
theorem finite_isPricingFeasible (d : ι → ι → ℝ) (S : ℕ) :
    {p : (ι → ι → ℝ) × (ι → ι → L → ℝ) × (ι → ι → L → ℝ) |
      IsPricingFeasible d S p.1 p.2.1 p.2.2}.Finite := by
  have hA : {a : ι → ι → ℝ | ∀ i j, a i j = 0 ∨ a i j = 1}.Finite := by
    let S2 : Set (ι × ι → ℝ) := {a | ∀ p, a p ∈ ({0, 1} : Set ℝ)}
    have hS2 : S2.Finite :=
      Set.Finite.pi' (t := fun _ : ι × ι ↦ ({0, 1} : Set ℝ))
        fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
    have hImg : {a : ι → ι → ℝ | ∀ i j, a i j = 0 ∨ a i j = 1} =
        (fun f : ι × ι → ℝ ↦ fun i j ↦ f (i, j)) '' S2 := by
      ext a
      constructor
      · intro ha
        refine ⟨fun p ↦ a p.1 p.2, fun p ↦ ?_, rfl⟩
        simpa [or_comm] using ha p.1 p.2
      · rintro ⟨f, hf, rfl⟩ i j
        simpa [or_comm] using hf (i, j)
    rw [hImg]
    exact hS2.image _
  have hB : {x : ι → ι → L → ℝ | ∀ i j l, x i j l = 0 ∨ x i j l = 1}.Finite := by
    let S3 : Set (ι × ι × L → ℝ) := {x | ∀ p, x p ∈ ({0, 1} : Set ℝ)}
    have hS3 : S3.Finite :=
      Set.Finite.pi' (t := fun _ : ι × ι × L ↦ ({0, 1} : Set ℝ))
        fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
    have hImg : {x : ι → ι → L → ℝ | ∀ i j l, x i j l = 0 ∨ x i j l = 1} =
        (fun f : ι × ι × L → ℝ ↦ fun i j l ↦ f (i, j, l)) '' S3 := by
      ext x
      constructor
      · intro hx
        refine ⟨fun p ↦ x p.1 p.2.1 p.2.2, fun p ↦ ?_, rfl⟩
        simpa [or_comm] using hx p.1 p.2.1 p.2.2
      · rintro ⟨f, hf, rfl⟩ i j l
        simpa [or_comm] using hf (i, j, l)
    rw [hImg]
    exact hS3.image _
  refine (hA.prod (hB.prod hB)).subset ?_
  rintro ⟨a, lam, alf⟩ h
  exact ⟨h.1.1, h.2.1, h.2.2.1⟩

/-- **Equivalence of `\label{eq:pricing_problem}` and epigraph reformulation
`\label{eq:mp_formulation}`**: whenever `\label{eq:pricing_problem}` is feasible, the supremum of
`\phi` over `\label{eq:mp_formulation}` equals the supremum of `Q(a, \lambda, \alpha)` over
`\label{eq:pricing_problem}` (and is attained by some feasible `(a, \lambda, \alpha)`). -/
theorem masterOptValue_eq_pricingOptValue {d : ι → ι → ℝ} {S : ℕ}
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ)
    (hFeas : ∃ (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ), IsPricingFeasible d S a lam alf) :
    masterOptValue d S Q = pricingOptValue d S Q := by
  let S_p : Set ℝ := {z : ℝ | ∃ a lam alf, IsPricingFeasible d S a lam alf ∧ z = Q a lam alf}
  let S_m : Set ℝ := {phi : ℝ | ∃ a lam alf, IsMasterFeasible d S Q a lam alf phi}
  have hFinP : S_p.Finite := by
    refine ((finite_isPricingFeasible (ι := ι) (L := L) d S).image
      (fun p ↦ Q p.1 p.2.1 p.2.2)).subset ?_
    rintro z ⟨a, lam, alf, h, rfl⟩
    exact ⟨(a, lam, alf), h, rfl⟩
  have hNeP : S_p.Nonempty := by
    rcases hFeas with ⟨a, lam, alf, h⟩
    exact ⟨Q a lam alf, a, lam, alf, h, rfl⟩
  have hBddP : BddAbove S_p := hFinP.bddAbove
  have hBddM : BddAbove S_m := by
    rcases hBddP with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro phi ⟨a, lam, alf, hP, hLe⟩
    exact hLe.trans (hM ⟨a, lam, alf, hP, rfl⟩)
  have hNeM : S_m.Nonempty := by
    rcases hFeas with ⟨a, lam, alf, h⟩
    exact ⟨Q a lam alf, a, lam, alf, h, le_rfl⟩
  rw [masterOptValue_def, pricingOptValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hNeM ?_
    rintro phi ⟨a, lam, alf, hP, hLe⟩
    exact hLe.trans (le_csSup hBddP ⟨a, lam, alf, hP, rfl⟩)
  · refine csSup_le hNeP ?_
    rintro z ⟨a, lam, alf, hP, rfl⟩
    exact le_csSup hBddM ⟨a, lam, alf, hP, le_rfl⟩

end EpigraphMaster

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness for `IsPricingFeasible` on 3 collinear Euclidean stations (`0, 1, 4`),
`S = 2` zones (generators `0` and `2`), and `2` price levels (`Fin 2`), where zone-pair `(0, 2)`
receives price level `1` and all other generator pairs receive price level `0`. -/
theorem exists_nontrivial_isPricingFeasible :
    let pts : Fin 3 → ℝ := ![0, 1, 4]
    let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pts i - pts j|
    ∃ (a : Fin 3 → Fin 3 → ℝ) (lam alf : Fin 3 → Fin 3 → Fin 2 → ℝ),
      IsPricingFeasible d 2 a lam alf ∧
      a 1 0 = 1 ∧ a 2 2 = 1 ∧ lam 0 2 1 = 1 ∧ alf 1 2 1 = 1 := by
  intro pts d
  let a : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0
  let zone : Fin 3 → Fin 3 := fun i ↦ if i = 2 then 2 else 0
  let zprice : Fin 3 → Fin 3 → Fin 2 := fun g₁ g₂ ↦ if g₁ = 0 ∧ g₂ = 2 then 1 else 0
  let lam : Fin 3 → Fin 3 → Fin 2 → ℝ := fun i j l ↦
    if (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) ∧ l = zprice i j then 1 else 0
  let alf : Fin 3 → Fin 3 → Fin 2 → ℝ := fun i j l ↦
    if l = zprice (zone i) (zone j) then 1 else 0
  have haRef : IsRefinedTessellationMatrix d 2 a := by
    refine ⟨fun i j ↦ by dsimp [a]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [a]
    · intro i; fin_cases i <;> (rw [Fin.sum_univ_three]; norm_num [a])
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a]
    · intro i j₁ j₂ hlt
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        (simp only [d, pts] at hlt; norm_num at hlt)
      all_goals norm_num [a]
  have ha : IsTessellationMatrix d 2 a :=
    (isTessellationMatrix_iff_isRefinedTessellationMatrix (fun i j ↦ abs_nonneg _)).mpr haRef
  have hFeas : IsPricingFeasible d 2 a lam alf := by
    refine ⟨ha,
      fun i j l ↦ by dsimp [lam]; split_ifs <;> simp,
      fun i j l ↦ by dsimp [alf]; split_ifs <;> simp,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [a, lam, zprice])
    · intro i j
      fin_cases i <;> fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [a, lam, zprice])
    · intro i j
      fin_cases i <;> fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [a, lam, zprice])
    · intro i₁ i₂ j₁ j₂ l
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases l <;>
        norm_num [a, lam, alf, zone, zprice]
    · intro i j
      fin_cases i <;> fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [alf, zone, zprice])
  exact ⟨a, lam, alf, hFeas, by norm_num [a], by norm_num [a],
    by norm_num [lam, zprice], by norm_num [alf, zone, zprice]⟩

end Witnesses

end Papers.arxiv_2312_01489
