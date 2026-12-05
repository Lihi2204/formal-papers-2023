module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_01489.ProfitModel

import Mathlib.Tactic.Linarith

/-!
# Section 6.2 Profit Upper Bounds and LP Relaxation Benders Cuts

Formalization of Section 6.2 of Jiali Deng and Giovanni Pantuso,
*Zonification and Pricing in Carsharing* (`arXiv:2312.01489v1`):

- **Homogeneous-fleet global upper bound $U$**:
  `Papers.arxiv_2312_01489.homogeneousUpperBound`,
  `Papers.arxiv_2312_01489.allocationProfit_le_homogeneousUpperBound`.
- **Zone profit upper bound $\overline{P}_{\mathcal{G}}$**:
  `Papers.arxiv_2312_01489.zonePairProfitBoundAtLevel`,
  `Papers.arxiv_2312_01489.zonePairProfitUpperBound`,
  `Papers.arxiv_2312_01489.zoneProfitUpperBound`,
  `Papers.arxiv_2312_01489.allocationProfit_le_zoneProfitUpperBound`, and the counterexample
  `Papers.arxiv_2312_01489.exists_zoneProfitUpperBound_fails_negative_revenue` showing why guarding
  with $\max(R^N_{ijl}, 0)$ is necessary when net revenues can be negative.
- **LP relaxation duality-based Benders cut (Eq. (10))**:
  `Papers.arxiv_2312_01489.IsAllocationLPRelaxFeasible`,
  `Papers.arxiv_2312_01489.IsAllocationDualFeasible`,
  `Papers.arxiv_2312_01489.relaxationCutRHS`,
  `Papers.arxiv_2312_01489.allocationProfit_le_relaxationCutRHS`.

## Source correspondence

- Section 6.2 ($\overline{P}_{\mathcal{G}}$, Eq. (10), $U = \sum_r \max\{R^N_{r, l(r)}, 0\}$):
  `Papers.arxiv_2312_01489.homogeneousUpperBound`,
  `Papers.arxiv_2312_01489.allocationProfit_le_homogeneousUpperBound`,
  `Papers.arxiv_2312_01489.zoneProfitUpperBound`,
  `Papers.arxiv_2312_01489.allocationProfit_le_zoneProfitUpperBound`,
  `Papers.arxiv_2312_01489.relaxationCutRHS`,
  `Papers.arxiv_2312_01489.allocationProfit_le_relaxationCutRHS`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01489

/-! ### 1. Homogeneous-fleet global upper bound `U` -/

section HomogeneousBound

variable {ι L R V : Type*} [Fintype R]

/-- Global profit upper bound from Section 6.2 (`\label{sec:further_efficiency}`):
$U = \sum_{r \in \mathcal{R}} \max\{R^N_{r, l(r)}, 0\}$. -/
def homogeneousUpperBound (rev : R → L → ℝ) (maxLevel : R → L) : ℝ :=
  ∑ r : R, max (rev r (maxLevel r)) 0

lemma homogeneousUpperBound_def (rev : R → L → ℝ) (maxLevel : R → L) :
    homogeneousUpperBound rev maxLevel = ∑ r : R, max (rev r (maxLevel r)) 0 := rfl

@[simp, grind =]
lemma homogeneousUpperBound_apply (rev : R → L → ℝ) (maxLevel : R → L) :
    homogeneousUpperBound rev maxLevel = ∑ r : R, max (rev r (maxLevel r)) 0 := rfl

/-- **Validity of the homogeneous fleet upper bound $U$ (Section 6.2)**:
provided `rev r l ≤ rev r (maxLevel r)` for every `l ∈ accLevels r`, every feasible allocation
satisfies `allocationProfit rev accLevels y ≤ homogeneousUpperBound rev maxLevel`. -/
theorem allocationProfit_le_homogeneousUpperBound [Fintype V]
    {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {rev : R → L → ℝ} {maxLevel : R → L}
    {G : V → ι → ℝ} {alf : ι → ι → L → ℝ} {y : V → R → L → ℝ}
    (hRevLe : ∀ r, ∀ l ∈ accLevels r, rev r l ≤ rev r (maxLevel r))
    (hy : IsAllocationFeasible orig dest rank accLevels G alf y) :
    allocationProfit rev accLevels y ≤ homogeneousUpperBound rev maxLevel := by
  rw [allocationProfit_apply, homogeneousUpperBound_apply]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hNonneg : ∀ v l, 0 ≤ y v r l := fun v l ↦ by
    rcases hy.1 v r l with h0 | h1 <;> linarith
  have hStep : ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l ≤
      ∑ v : V, ∑ l ∈ accLevels r, max (rev r (maxLevel r)) 0 * y v r l := by
    refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun l hl ↦ ?_
    exact mul_le_mul_of_nonneg_right ((hRevLe r l hl).trans (le_max_left _ _)) (hNonneg v l)
  have hFactor : ∑ v : V, ∑ l ∈ accLevels r, max (rev r (maxLevel r)) 0 * y v r l =
      max (rev r (maxLevel r)) 0 * ∑ v : V, ∑ l ∈ accLevels r, y v r l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  have hOne : max (rev r (maxLevel r)) 0 * ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤
      max (rev r (maxLevel r)) 0 := by
    calc max (rev r (maxLevel r)) 0 * ∑ v : V, ∑ l ∈ accLevels r, y v r l
        ≤ max (rev r (maxLevel r)) 0 * 1 :=
          mul_le_mul_of_nonneg_left (hy.2.1 r) (le_max_right _ _)
      _ = max (rev r (maxLevel r)) 0 := mul_one _
  exact hStep.trans (hFactor.le.trans hOne)

end HomogeneousBound

/-! ### 2. Zone profit upper bound `\overline{P}_{\mathcal{G}}` -/

section ZoneProfitBound

variable {ι L R V : Type*} [Fintype R] [Fintype V]

/-- Zone-pair profit upper bound at price level `l` between zones `Z₁, Z₂ : Finset ι` (Section 6.2,
guarded with `max (revOD i j l) 0` so it remains valid even if some `revOD i j l < 0`):
$$\sum_{i \in Z_1} \sum_{j \in Z_2} \max(R^N_{ijl}, 0) \cdot
  \min\big(|\{r \in \mathcal{R} : i(r) = i, j(r) = j, l \in \mathcal{L}_r\}|,
    |\mathcal{V}_i|\big).$$ -/
noncomputable def zonePairProfitBoundAtLevel (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) (l : L) : ℝ :=
  let _ := Classical.decEq ι
  let _ := Classical.decEq L
  ∑ i ∈ Z₁, ∑ j ∈ Z₂,
    max (revOD i j l) 0 *
      ((min ((Finset.univ.filter fun r ↦ orig r = i ∧ dest r = j ∧ l ∈ accLevels r).card)
        (vehiclesAt G i).card : ℕ) : ℝ)

lemma zonePairProfitBoundAtLevel_def (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) (l : L) :
    zonePairProfitBoundAtLevel orig dest accLevels revOD G Z₁ Z₂ l =
      let _ := Classical.decEq ι
      let _ := Classical.decEq L
      ∑ i ∈ Z₁, ∑ j ∈ Z₂,
        max (revOD i j l) 0 *
          ((min ((Finset.univ.filter fun r ↦ orig r = i ∧ dest r = j ∧ l ∈ accLevels r).card)
            (vehiclesAt G i).card : ℕ) : ℝ) := rfl

@[simp, grind =]
lemma zonePairProfitBoundAtLevel_apply (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) (l : L) :
    zonePairProfitBoundAtLevel orig dest accLevels revOD G Z₁ Z₂ l =
      let _ := Classical.decEq ι
      let _ := Classical.decEq L
      ∑ i ∈ Z₁, ∑ j ∈ Z₂,
        max (revOD i j l) 0 *
          ((min ((Finset.univ.filter fun r ↦ orig r = i ∧ dest r = j ∧ l ∈ accLevels r).card)
            (vehiclesAt G i).card : ℕ) : ℝ) := rfl

section ZonePairUpperBoundFintype

variable [Fintype L]

/-- Best zone-pair profit upper bound over all price levels `l ∈ L` (Section 6.2). -/
noncomputable def zonePairProfitUpperBound [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun l : L ↦ zonePairProfitBoundAtLevel orig dest accLevels revOD G Z₁ Z₂ l)

lemma zonePairProfitUpperBound_def [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) :
    zonePairProfitUpperBound orig dest accLevels revOD G Z₁ Z₂ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : L ↦ zonePairProfitBoundAtLevel orig dest accLevels revOD G Z₁ Z₂ l) := rfl

@[simp, grind =]
lemma zonePairProfitUpperBound_apply [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (Z₁ Z₂ : Finset ι) :
    zonePairProfitUpperBound orig dest accLevels revOD G Z₁ Z₂ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : L ↦ zonePairProfitBoundAtLevel orig dest accLevels revOD G Z₁ Z₂ l) := rfl

section ZoneUpperBoundFintype

variable [Fintype ι]

/-- Total zone profit upper bound $\overline{P}_{\mathcal{G}}$ summed over all pairs of generators
`g₁, g₂ ∈ G_gen` (Section 6.2), where zone `Z g = {i : a i g = 1}`. -/
noncomputable def zoneProfitUpperBound [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) : ℝ :=
  ∑ g₁ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
    ∑ g₂ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
      zonePairProfitUpperBound orig dest accLevels revOD G
        (Finset.univ.filter fun i : ι ↦ a i g₁ = 1)
        (Finset.univ.filter fun j : ι ↦ a j g₂ = 1)

lemma zoneProfitUpperBound_def [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) :
    zoneProfitUpperBound orig dest accLevels revOD G a =
      ∑ g₁ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
        ∑ g₂ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
          zonePairProfitUpperBound orig dest accLevels revOD G
            (Finset.univ.filter fun i : ι ↦ a i g₁ = 1)
            (Finset.univ.filter fun j : ι ↦ a j g₂ = 1) := rfl

@[simp, grind =]
lemma zoneProfitUpperBound_apply [Nonempty L] (orig dest : R → ι)
    (accLevels : R → Finset L) (revOD : ι → ι → L → ℝ) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) :
    zoneProfitUpperBound orig dest accLevels revOD G a =
      ∑ g₁ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
        ∑ g₂ ∈ Finset.univ.filter (fun g : ι ↦ a g g = 1),
          zonePairProfitUpperBound orig dest accLevels revOD G
            (Finset.univ.filter fun i : ι ↦ a i g₁ = 1)
            (Finset.univ.filter fun j : ι ↦ a j g₂ = 1) := rfl

/-- **Validity of the zone profit upper bound $\overline{P}_{\mathcal{G}}$ (Section 6.2,
repaired with $\max(R^N_{ijl}, 0)$)**:
for any pricing-feasible `(a, lam, alf)` and any allocation-feasible `y` where `rev r l = revOD
(orig r) (dest r) l` and `G` is binary, the allocation profit is bounded above by
`zoneProfitUpperBound orig dest accLevels revOD G a`. -/
theorem allocationProfit_le_zoneProfitUpperBound [Nonempty L] {d : ι → ι → ℝ} {S : ℕ}
    {orig dest : R → ι} {rank : R → ℕ} {accLevels : R → Finset L}
    {rev : R → L → ℝ} {revOD : ι → ι → L → ℝ} {G : V → ι → ℝ}
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ} {y : V → R → L → ℝ}
    (hRev : ∀ r l, rev r l = revOD (orig r) (dest r) l)
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hPricing : IsPricingFeasible d S a lam alf)
    (hy : IsAllocationFeasible orig dest rank accLevels G alf y) :
    allocationProfit rev accLevels y ≤
      zoneProfitUpperBound orig dest accLevels revOD G a := by
  classical
  have hyNonneg : ∀ v r l, 0 ≤ y v r l := fun v r l ↦ by
    rcases hy.1 v r l with h0 | h1 <;> linarith
  have hPairBound : ∀ i j : ι, ∀ l₀ : L,
      (∀ l : L, l ≠ l₀ → alf i j l = 0) →
      ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
        ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l ≤
      max (revOD i j l₀) 0 *
        ((min ((Finset.univ.filter fun r ↦ orig r = i ∧ dest r = j ∧ l₀ ∈ accLevels r).card)
          (vehiclesAt G i).card : ℕ) : ℝ) := by
    intro i j l₀ hAlfOther
    let R_ij := Finset.univ.filter fun r : R ↦ orig r = i ∧ dest r = j
    let R_ijl := Finset.univ.filter fun r : R ↦ orig r = i ∧ dest r = j ∧ l₀ ∈ accLevels r
    have hyZeroOther : ∀ r ∈ R_ij, ∀ v : V, ∀ l ∈ accLevels r, l ≠ l₀ → y v r l = 0 := by
      intro r hr v l hl hne
      have hOD := (Finset.mem_filter.mp hr).2
      have hLe := hy.2.2.2.1 r l hl
      rw [hOD.1, hOD.2, hAlfOther l hne] at hLe
      have hSingle : y v r l ≤ ∑ v' : V, y v' r l :=
        Finset.single_le_sum (fun v' _ ↦ hyNonneg v' r l) (Finset.mem_univ v)
      linarith [hyNonneg v r l]
    have hEqSum :
        ∑ r ∈ R_ij, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l =
        revOD i j l₀ * ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ := by
      rw [Finset.mul_sum]
      have hFilt :
          ∑ r ∈ R_ij, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l =
          ∑ r ∈ R_ijl, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
        · intro r hr hNot
          have hOD := (Finset.mem_filter.mp hr).2
          have hl₀Not : l₀ ∉ accLevels r := fun hIn ↦
            hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hOD.1, hOD.2, hIn⟩)
          refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
          have hne : l ≠ l₀ := fun hEq ↦ hl₀Not (hEq ▸ hl)
          rw [hyZeroOther r hr v l hl hne, mul_zero]
      rw [hFilt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hMem := (Finset.mem_filter.mp hr).2
      have hrIJ : r ∈ R_ij := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hMem.1, hMem.2.1⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single l₀]
      · rw [hRev r l₀, hMem.1, hMem.2.1]
      · intro l hl hne
        rw [hyZeroOther r hrIJ v l hl hne, mul_zero]
      · intro h; exact (h hMem.2.2).elim
    rw [hEqSum]
    have hSumYNonneg : 0 ≤ ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hyNonneg _ _ _
    have hBound1 : ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ ≤ (R_ijl.card : ℝ) := by
      calc ∑ r ∈ R_ijl, ∑ v : V, y v r l₀
          ≤ ∑ _r ∈ R_ijl, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hl₀In : l₀ ∈ accLevels r := (Finset.mem_filter.mp hr).2.2.2
            calc ∑ v : V, y v r l₀
                ≤ ∑ v : V, ∑ l ∈ accLevels r, y v r l :=
                  Finset.sum_le_sum fun v _ ↦
                    Finset.single_le_sum (fun l _ ↦ hyNonneg v r l) hl₀In
              _ ≤ 1 := hy.2.1 r
        _ = (R_ijl.card : ℝ) := by simp
    have hBound2 : ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ ≤ ((vehiclesAt G i).card : ℝ) := by
      rw [Finset.sum_comm]
      have hZeroOff : ∀ v : V, v ∉ vehiclesAt G i → ∑ r ∈ R_ijl, y v r l₀ = 0 := by
        intro v hvNot
        have hG0 : G v i = 0 := by
          rcases hGBin v i with h0 | h1
          · exact h0
          · exact (hvNot ((mem_vehiclesAt_iff G i v).mpr h1)).elim
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hMem := (Finset.mem_filter.mp hr).2
        have hConZ := hy.2.2.2.2.1 r v
        rw [hMem.1, hG0] at hConZ
        have hS1 : y v r l₀ ≤ ∑ l ∈ accLevels r, y v r l :=
          Finset.single_le_sum (fun l _ ↦ hyNonneg v r l) hMem.2.2
        have hS2 : 0 ≤ ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hyNonneg _ _ _
        linarith [hyNonneg v r l₀]
      calc ∑ v : V, ∑ r ∈ R_ijl, y v r l₀
          = ∑ v ∈ vehiclesAt G i, ∑ r ∈ R_ijl, y v r l₀ :=
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hvNot ↦ hZeroOff v hvNot).symm
        _ ≤ ∑ _v ∈ vehiclesAt G i, (1 : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            calc ∑ r ∈ R_ijl, y v r l₀
                ≤ ∑ r ∈ R_ijl, ∑ l ∈ accLevels r, y v r l :=
                  Finset.sum_le_sum fun r hr ↦
                    Finset.single_le_sum (fun l _ ↦ hyNonneg v r l)
                      (Finset.mem_filter.mp hr).2.2.2
              _ ≤ ∑ r : R, ∑ l ∈ accLevels r, y v r l :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
                    Finset.sum_nonneg fun l _ ↦ hyNonneg v r l
              _ ≤ 1 := hy.2.2.1 v
        _ = ((vehiclesAt G i).card : ℝ) := by simp
    have hBoundMin : ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ ≤
        ((min R_ijl.card (vehiclesAt G i).card : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min hBound1 hBound2
    calc revOD i j l₀ * ∑ r ∈ R_ijl, ∑ v : V, y v r l₀
        ≤ max (revOD i j l₀) 0 * ∑ r ∈ R_ijl, ∑ v : V, y v r l₀ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hSumYNonneg
      _ ≤ max (revOD i j l₀) 0 * ((min R_ijl.card (vehiclesAt G i).card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hBoundMin (le_max_right _ _)
  let G_gen : Finset ι := Finset.univ.filter fun g : ι ↦ a g g = 1
  let Z : ι → Finset ι := fun g ↦ Finset.univ.filter fun i : ι ↦ a i g = 1
  have hPartI : ∀ f : ι → ℝ, ∑ i : ι, f i = ∑ g ∈ G_gen, ∑ i ∈ Z g, f i := by
    intro f
    have hDisj : (G_gen : Set ι).PairwiseDisjoint Z := by
      intro g₁ _ g₂ _ hne
      change Disjoint (Z g₁) (Z g₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 : a i g₁ = 1 := (Finset.mem_filter.mp hi₁).2
      have h2 : a i g₂ = 1 := (Finset.mem_filter.mp hi₂).2
      rcases hPricing.1.exists_unique_assigned i with ⟨g₀, _, huniq⟩
      exact hne ((huniq g₁ h1).trans (huniq g₂ h2).symm)
    have hCover : G_gen.biUnion Z = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        G_gen, Z]
      rcases hPricing.1.exists_unique_assigned i with ⟨g, hig, _⟩
      have hgg : a g g = 1 := by
        have hLe := hPricing.1.2.2.2.1 i g
        rcases hPricing.1.1 g g with h0 | h1 <;> linarith
      exact ⟨g, hgg, hig⟩
    rw [← Finset.sum_biUnion hDisj, hCover]
  have hGroup : allocationProfit rev accLevels y =
      ∑ i : ι, ∑ j : ι,
        ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
          ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l := by
    rw [allocationProfit_apply]
    have hFiber := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset R))
      (t := (Finset.univ : Finset (ι × ι)))
      (g := fun r ↦ (orig r, dest r))
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun r ↦ ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l)).symm
    rw [hFiber, ← Finset.univ_product_univ, Finset.sum_product]
    rfl
  rw [hGroup, zoneProfitUpperBound]
  rw [hPartI (fun i ↦ ∑ j : ι, _)]
  refine Finset.sum_le_sum fun g₁ hg₁ ↦ ?_
  have hg₁One : a g₁ g₁ = 1 := (Finset.mem_filter.mp hg₁).2
  have hSwap :
      ∑ i ∈ Z g₁, ∑ j : ι,
        ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
          ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l =
      ∑ g₂ ∈ G_gen, ∑ i ∈ Z g₁, ∑ j ∈ Z g₂,
        ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
          ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l := by
    trans ∑ i ∈ Z g₁, ∑ g₂ ∈ G_gen, ∑ j ∈ Z g₂,
        ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
          ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l
    · exact Finset.sum_congr rfl fun i _ ↦ hPartI _
    · exact Finset.sum_comm
  rw [hSwap]
  refine Finset.sum_le_sum fun g₂ hg₂ ↦ ?_
  have hg₂One : a g₂ g₂ = 1 := (Finset.mem_filter.mp hg₂).2
  rcases hPricing.exists_unique_zone_price hg₁One hg₂One with ⟨l₀, hl₀, hUniqL⟩
  have hZoneBound :
      ∑ i ∈ Z g₁, ∑ j ∈ Z g₂,
        ∑ r ∈ Finset.univ.filter (fun r ↦ orig r = i ∧ dest r = j),
          ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l ≤
      zonePairProfitBoundAtLevel orig dest accLevels revOD G (Z g₁) (Z g₂) l₀ := by
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hiOne : a i g₁ = 1 := (Finset.mem_filter.mp hi).2
    have hjOne : a j g₂ = 1 := (Finset.mem_filter.mp hj).2
    refine hPairBound i j l₀ fun l hne ↦ ?_
    rw [hPricing.station_price_eq_zone_price hiOne hjOne l]
    rcases hPricing.2.1 g₁ g₂ l with h0 | h1
    · exact h0
    · exact (hne (hUniqL l h1)).elim
  exact hZoneBound.trans (Finset.le_sup'
    (f := fun l : L ↦ zonePairProfitBoundAtLevel orig dest accLevels revOD G (Z g₁) (Z g₂) l)
    (Finset.mem_univ l₀))

end ZoneUpperBoundFintype

end ZonePairUpperBoundFintype

end ZoneProfitBound

/-! ### 3. LP relaxation duality-based Benders cut (`\label{Relax_Cut}`) -/

section RelaxationCuts

variable {ι L R V : Type*} [Fintype R] [Fintype V]

/-- Continuous LP relaxation feasibility of `\label{eq:allocation}` (`0 ≤ y v r l`, keeping all
five linear constraint families `\label{con_yr}`–`\label{con_l}`). -/
def IsAllocationLPRelaxFeasible (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) : Prop :=
  (∀ v r, ∀ l ∈ accLevels r, 0 ≤ y v r l) ∧
    (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
    (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
    (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
    (∀ r v, (∑ l ∈ accLevels r, y v r l) +
        (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
        G v (orig r)) ∧
    (∀ r v, ∀ l ∈ accLevels r,
      alf (orig r) (dest r) l + G v (orig r) - 1 ≤
        y v r l +
          (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
          (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l))

lemma isAllocationLPRelaxFeasible_def (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) :
    IsAllocationLPRelaxFeasible orig dest rank accLevels G alf y =
      ((∀ v r, ∀ l ∈ accLevels r, 0 ≤ y v r l) ∧
        (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
        (∀ r v, (∑ l ∈ accLevels r, y v r l) +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
            G v (orig r)) ∧
        (∀ r v, ∀ l ∈ accLevels r,
          alf (orig r) (dest r) l + G v (orig r) - 1 ≤
            y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l))) := rfl

@[simp, grind =]
lemma isAllocationLPRelaxFeasible_iff (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) :
    IsAllocationLPRelaxFeasible orig dest rank accLevels G alf y ↔
      (∀ v r, ∀ l ∈ accLevels r, 0 ≤ y v r l) ∧
        (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
        (∀ r v, (∑ l ∈ accLevels r, y v r l) +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
            G v (orig r)) ∧
        (∀ r v, ∀ l ∈ accLevels r,
          alf (orig r) (dest r) l + G v (orig r) - 1 ≤
            y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l)) := Iff.rfl

/-- Dual feasibility for the LP relaxation of `\label{eq:allocation}` with multipliers
`πA` (`\label{con_yr}`, `≥ 0`), `πB` (`\label{con_yv}`, `≥ 0`), `πC` (`\label{con_yl}`, `≥ 0`),
`πD` (`\label{con_z}`, `≥ 0`), and `πE` (`\label{con_l}`, `≤ 0` as in `\label{Relax_Cut}`). -/
def IsAllocationDualFeasible (orig : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (rev : R → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  (∀ r, 0 ≤ πA r) ∧
    (∀ v, 0 ≤ πB v) ∧
    (∀ r, ∀ l ∈ accLevels r, 0 ≤ πC r l) ∧
    (∀ v r, 0 ≤ πD v r) ∧
    (∀ v r, ∀ l ∈ accLevels r, πE v r l ≤ 0) ∧
    (∀ v r, ∀ l ∈ accLevels r,
      rev r l ≤
        πA r + πB v + πC r l + πD v r +
          (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
            πD v r₂) +
          πE v r l +
          (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
            ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) +
          (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l))

lemma isAllocationDualFeasible_def (orig : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (rev : R → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) :
    IsAllocationDualFeasible orig rank accLevels rev πA πB πC πD πE =
      (let _ := Classical.decEq V
       let _ := Classical.propDecidable
       (∀ r, 0 ≤ πA r) ∧
         (∀ v, 0 ≤ πB v) ∧
         (∀ r, ∀ l ∈ accLevels r, 0 ≤ πC r l) ∧
         (∀ v r, 0 ≤ πD v r) ∧
         (∀ v r, ∀ l ∈ accLevels r, πE v r l ≤ 0) ∧
         (∀ v r, ∀ l ∈ accLevels r,
           rev r l ≤
             πA r + πB v + πC r l + πD v r +
               (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                 πD v r₂) +
               πE v r l +
               (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                 ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) +
               (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l))) := rfl

@[simp, grind =]
lemma isAllocationDualFeasible_iff (orig : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (rev : R → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) :
    IsAllocationDualFeasible orig rank accLevels rev πA πB πC πD πE ↔
      (let _ := Classical.decEq V
       let _ := Classical.propDecidable
       (∀ r, 0 ≤ πA r) ∧
         (∀ v, 0 ≤ πB v) ∧
         (∀ r, ∀ l ∈ accLevels r, 0 ≤ πC r l) ∧
         (∀ v r, 0 ≤ πD v r) ∧
         (∀ v r, ∀ l ∈ accLevels r, πE v r l ≤ 0) ∧
         (∀ v r, ∀ l ∈ accLevels r,
           rev r l ≤
             πA r + πB v + πC r l + πD v r +
               (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                 πD v r₂) +
               πE v r l +
               (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                 ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) +
               (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l))) := Iff.rfl

/-- Right-hand side of the duality-based Benders relaxation cut `\label{Relax_Cut}` from
Section 6.2 (`\label{sec:further_efficiency}`):
$$\sum_{r \in \mathcal{R}} \pi^A_r + \sum_{v \in \mathcal{V}} \pi^B_v
  + \sum_{r \in \mathcal{R}} \sum_{l \in \mathcal{L}_r} \alpha_{i(r), j(r), l} \pi^C_{rl}
  + \sum_{r \in \mathcal{R}} \sum_{v \in \mathcal{V}} G_{v, i(r)} \pi^D_{vr}
  + \sum_{v \in \mathcal{V}} \sum_{r \in \mathcal{R}} \sum_{l \in \mathcal{L}_r}
      (\alpha_{i(r), j(r), l} + G_{v, i(r)} - 1) \pi^E_{vrl}.$$ -/
def relaxationCutRHS (orig dest : R → ι) (accLevels : R → Finset L)
    (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) : ℝ :=
  (∑ r : R, πA r) +
    (∑ v : V, πB v) +
    (∑ r : R, ∑ l ∈ accLevels r, alf (orig r) (dest r) l * πC r l) +
    (∑ r : R, ∑ v : V, G v (orig r) * πD v r) +
    (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
      (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l)

lemma relaxationCutRHS_def (orig dest : R → ι) (accLevels : R → Finset L)
    (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) :
    relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE =
      (∑ r : R, πA r) +
        (∑ v : V, πB v) +
        (∑ r : R, ∑ l ∈ accLevels r, alf (orig r) (dest r) l * πC r l) +
        (∑ r : R, ∑ v : V, G v (orig r) * πD v r) +
        (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
          (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l) := rfl

@[simp, grind =]
lemma relaxationCutRHS_apply (orig dest : R → ι) (accLevels : R → Finset L)
    (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ)
    (πD : V → R → ℝ) (πE : V → R → L → ℝ) :
    relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE =
      (∑ r : R, πA r) +
        (∑ v : V, πB v) +
        (∑ r : R, ∑ l ∈ accLevels r, alf (orig r) (dest r) l * πC r l) +
        (∑ r : R, ∑ v : V, G v (orig r) * πD v r) +
        (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
          (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l) := rfl

/-- **Global validity of the LP-duality relaxation cut `\label{Relax_Cut}` (Section 6.2)**:
for any dual-feasible multipliers `(πA, πB, πC, πD, πE)` and any pricing vector `alf` with
LP-relaxation-feasible `y`, `allocationProfit rev accLevels y ≤ relaxationCutRHS ...`. -/
theorem allocationProfit_le_relaxationCutRHS {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {rev : R → L → ℝ} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ}
    {y : V → R → L → ℝ} {πA : R → ℝ} {πB : V → ℝ} {πC : R → L → ℝ}
    {πD : V → R → ℝ} {πE : V → R → L → ℝ}
    (hDual : IsAllocationDualFeasible orig rank accLevels rev πA πB πC πD πE)
    (hy : IsAllocationLPRelaxFeasible orig dest rank accLevels G alf y) :
    allocationProfit rev accLevels y ≤
      relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE := by
  classical
  have hMain : allocationProfit rev accLevels y ≤
      (∑ r : R, πA r * ∑ v : V, ∑ l ∈ accLevels r, y v r l) +
      (∑ v : V, πB v * ∑ r : R, ∑ l ∈ accLevels r, y v r l) +
      (∑ r : R, ∑ l ∈ accLevels r, πC r l * ∑ v : V, y v r l) +
      (∑ r : R, ∑ v : V, πD v r *
        ((∑ l ∈ accLevels r, y v r l) +
          ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁)) +
      (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l *
        (y v r l +
          (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
          ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l)) := by
    have hA : ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, πA r * y v r l =
        ∑ r : R, πA r * ∑ v : V, ∑ l ∈ accLevels r, y v r l := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    have hB : ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, πB v * y v r l =
        ∑ v : V, πB v * ∑ r : R, ∑ l ∈ accLevels r, y v r l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    have hC : ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, πC r l * y v r l =
        ∑ r : R, ∑ l ∈ accLevels r, πC r l * ∑ v : V, y v r l := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    have hD1 : ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, πD v r * y v r l =
        ∑ r : R, ∑ v : V, πD v r * ∑ l ∈ accLevels r, y v r l := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦
        (Finset.mul_sum _ _ _).symm
    have hD2 :
        ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
          (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
            πD v r₂) * y v r l =
        ∑ r₂ : R, ∑ v : V, πD v r₂ *
          ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
      calc ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
              (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                πD v r₂) * y v r l
          = ∑ v : V, ∑ r : R,
              (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                πD v r₂) * ∑ l ∈ accLevels r, y v r l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦
              (Finset.mul_sum _ _ _).symm
        _ = ∑ v : V, ∑ r : R, ∑ r₂ : R,
              (if r ∈ priorityRequests orig rank r₂ then
                πD v r₂ * ∑ l ∈ accLevels r, y v r l else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ v : V, ∑ r₂ : R, ∑ r : R,
              (if r ∈ priorityRequests orig rank r₂ then
                πD v r₂ * ∑ l ∈ accLevels r, y v r l else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        _ = ∑ r₂ : R, ∑ v : V, πD v r₂ *
              ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.mul_sum]
    have hE1 : ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, πE v r l * y v r l =
        ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l * y v r l := Finset.sum_comm
    have hE2 :
        ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
          (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
            ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) * y v r l =
        ∑ v : V, ∑ r₂ : R, ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂ *
          ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
      calc ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
              (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) * y v r l
          = ∑ v : V, ∑ r : R,
              (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
                ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) * ∑ l ∈ accLevels r, y v r l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦
              (Finset.mul_sum _ _ _).symm
        _ = ∑ v : V, ∑ r : R, ∑ r₂ : R,
              (if r ∈ priorityRequests orig rank r₂ then
                (∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) * ∑ l ∈ accLevels r, y v r l else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ v : V, ∑ r₂ : R, ∑ r : R,
              (if r ∈ priorityRequests orig rank r₂ then
                (∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) * ∑ l ∈ accLevels r, y v r l else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        _ = ∑ v : V, ∑ r₂ : R, ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂ *
              ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.mul_sum, Finset.sum_mul]
    have hE3 :
        ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
          (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l) * y v r l =
        ∑ v₂ : V, ∑ r : R, ∑ l ∈ accLevels r, πE v₂ r l *
          ∑ v₁ ∈ Finset.univ.erase v₂, y v₁ r l := by
      calc ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
              (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l) * y v r l
          = ∑ r : R, ∑ l ∈ accLevels r, ∑ v : V,
              (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l) * y v r l := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ r : R, ∑ l ∈ accLevels r, ∑ v : V, ∑ v₂ : V,
              (if v₂ ≠ v then πE v₂ r l * y v r l else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            congr 1
            ext v₂
            simp [Finset.mem_erase]
        _ = ∑ r : R, ∑ l ∈ accLevels r, ∑ v₂ : V, ∑ v : V,
              (if v ≠ v₂ then πE v₂ r l * y v r l else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            simp [ne_comm]
        _ = ∑ r : R, ∑ l ∈ accLevels r, ∑ v₂ : V,
              πE v₂ r l * ∑ v₁ ∈ Finset.univ.erase v₂, y v₁ r l := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun v₂ _ ↦ ?_
            rw [← Finset.sum_filter,
              show Finset.univ.filter (fun v : V ↦ v ≠ v₂) = Finset.univ.erase v₂ by
                ext v; simp [Finset.mem_erase],
              Finset.mul_sum]
        _ = ∑ r : R, ∑ v₂ : V, ∑ l ∈ accLevels r,
              πE v₂ r l * ∑ v₁ ∈ Finset.univ.erase v₂, y v₁ r l := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ v₂ : V, ∑ r : R, ∑ l ∈ accLevels r,
              πE v₂ r l * ∑ v₁ ∈ Finset.univ.erase v₂, y v₁ r l := Finset.sum_comm
    have hPointwise :
        allocationProfit rev accLevels y ≤
        ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
          (πA r + πB v + πC r l + πD v r +
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
              πD v r₂) +
            πE v r l +
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
              ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) +
            (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l)) * y v r l := by
      rw [allocationProfit_apply]
      refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun v _ ↦
        Finset.sum_le_sum fun l hl ↦ ?_
      have hD := hDual.2.2.2.2.2 v r l hl
      have hMul := mul_le_mul_of_nonneg_right hD (hy.1 v r l hl)
      refine hMul.trans_eq (congrArg (· * y v r l) ?_)
      simp only [Finset.sum_filter]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_) ?_
      · exact congrArg (_ + ·) (Finset.sum_congr rfl fun r₂ _ ↦ by
          by_cases hr₂ : r ∈ priorityRequests orig rank r₂ <;> simp [hr₂])
      · exact Finset.sum_congr rfl fun r₂ _ ↦ by
          by_cases hr₂ : r ∈ priorityRequests orig rank r₂ <;> simp [hr₂]
      · refine Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ ↦ rfl
    have hExpand :
        (∑ r : R, ∑ v : V, ∑ l ∈ accLevels r,
          (πA r + πB v + πC r l + πD v r +
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
              πD v r₂) +
            πE v r l +
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ : R ↦ r ∈ priorityRequests orig rank r₂),
              ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) +
            (∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l)) * y v r l) =
        (∑ r : R, πA r * ∑ v : V, ∑ l ∈ accLevels r, y v r l) +
        (∑ v : V, πB v * ∑ r : R, ∑ l ∈ accLevels r, y v r l) +
        (∑ r : R, ∑ l ∈ accLevels r, πC r l * ∑ v : V, y v r l) +
        (∑ r : R, ∑ v : V, πD v r *
          ((∑ l ∈ accLevels r, y v r l) +
            ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁)) +
        (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l *
          (y v r l +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
            ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l)) := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [hA, hB, hC, hD1, hD2, hE1, hE2, hE3]
      have hDFold :
          (∑ r : R, ∑ v : V, πD v r * ∑ l ∈ accLevels r, y v r l) +
          (∑ r₂ : R, ∑ v : V, πD v r₂ *
            ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) =
          ∑ r : R, ∑ v : V, πD v r *
            ((∑ l ∈ accLevels r, y v r l) +
              ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) := by
        simp only [mul_add, Finset.sum_add_distrib]
      have hEFold :
          (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l * y v r l) +
          (∑ v : V, ∑ r₂ : R, ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂ *
            ∑ r₁ ∈ priorityRequests orig rank r₂, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
          (∑ v₂ : V, ∑ r : R, ∑ l ∈ accLevels r, πE v₂ r l *
            ∑ v₁ ∈ Finset.univ.erase v₂, y v₁ r l) =
          ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l *
            (y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l) := by
        simp only [mul_add, Finset.sum_add_distrib]
      linarith
    exact hPointwise.trans_eq hExpand
  have h1 : ∑ r : R, πA r * ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ ∑ r : R, πA r :=
    Finset.sum_le_sum fun r _ ↦ by
      calc πA r * ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ πA r * 1 :=
            mul_le_mul_of_nonneg_left (hy.2.1 r) (hDual.1 r)
        _ = πA r := mul_one _
  have h2 : ∑ v : V, πB v * ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ ∑ v : V, πB v :=
    Finset.sum_le_sum fun v _ ↦ by
      calc πB v * ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ πB v * 1 :=
            mul_le_mul_of_nonneg_left (hy.2.2.1 v) (hDual.2.1 v)
        _ = πB v := mul_one _
  have h3 : ∑ r : R, ∑ l ∈ accLevels r, πC r l * ∑ v : V, y v r l ≤
      ∑ r : R, ∑ l ∈ accLevels r, alf (orig r) (dest r) l * πC r l :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun l hl ↦ by
      rw [mul_comm (alf (orig r) (dest r) l) (πC r l)]
      exact mul_le_mul_of_nonneg_left (hy.2.2.2.1 r l hl) (hDual.2.2.1 r l hl)
  have h4 :
      ∑ r : R, ∑ v : V, πD v r *
        ((∑ l ∈ accLevels r, y v r l) +
          ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
      ∑ r : R, ∑ v : V, G v (orig r) * πD v r :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun v _ ↦ by
      rw [mul_comm (G v (orig r)) (πD v r)]
      exact mul_le_mul_of_nonneg_left (hy.2.2.2.2.1 r v) (hDual.2.2.2.1 v r)
  have h5 :
      ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, πE v r l *
        (y v r l +
          (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
          ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l) ≤
      ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
        (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l :=
    Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun l hl ↦ by
      rw [mul_comm _ (πE v r l)]
      exact mul_le_mul_of_nonpos_left (hy.2.2.2.2.2 r v l hl) (hDual.2.2.2.2.1 v r l hl)
  rw [relaxationCutRHS_apply]
  linarith

end RelaxationCuts

/-! ### 4. Negative-revenue counterexample for unguarded `\overline{P}_{\mathcal{G}}` -/

section ZoneBoundCounterexample

/-- **Counterexample for the unguarded Section 6.2 zone profit upper bound
$\overline{P}_{\mathcal{G}}$ when net revenue $R^N_{ijl} < 0$**:
with 2 stations (`Fin 2`) in 1 zone (`S = 1`), 1 price level (`Fin 1`),
`revOD 0 0 0 = 10` (positive) and `revOD 0 1 0 = -5` (negative, e.g. drop-off fee $-1$ Euro
below operating cost), 1 vehicle at station `0`, request `0` going `0 → 0` (priority 0) and
request `1` going `0 → 1` (priority 1), the FCFS allocation serves request `0` only, earning
profit `10`, while the unguarded Section 6.2 formula sums over both pairs `(0, 0)` and `(0, 1)`:
$10 \cdot \min(1, 1) + (-5) \cdot \min(1, 1) = 5 < 10$. -/
theorem exists_zoneProfitUpperBound_fails_negative_revenue :
    let d : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let orig : Fin 2 → Fin 2 := fun _ ↦ 0
    let dest : Fin 2 → Fin 2 := fun r ↦ r
    let rank : Fin 2 → ℕ := fun r ↦ r.1
    let accLevels : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    let revOD : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 10 else -5
    let rev : Fin 2 → Fin 1 → ℝ := fun r l ↦ revOD (orig r) (dest r) l
    let G : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let a : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    let lam : Fin 2 → Fin 2 → Fin 1 → ℝ := fun i j _ ↦ if i = 0 ∧ j = 0 then 1 else 0
    let alf : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let unguardedPBar : ℝ :=
      ∑ i : Fin 2, ∑ j : Fin 2,
        revOD i j 0 *
          ((min ((Finset.univ.filter fun r : Fin 2 ↦ orig r = i ∧ dest r = j).card)
            (vehiclesAt G i).card : ℕ) : ℝ)
    IsPricingFeasible d 1 a lam alf ∧
      unguardedPBar <
        allocationOptProfit orig dest rank accLevels rev G alf := by
  intro d orig dest rank accLevels revOD rev G a lam alf unguardedPBar
  have hTessRef : IsRefinedTessellationMatrix d 1 a := by
    refine ⟨fun i j ↦ by dsimp [a]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num [a]
    · intro i; fin_cases i <;> (rw [Fin.sum_univ_two]; norm_num [a])
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a]
    · intro i j₁ j₂ hlt
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        (simp only [d] at hlt; norm_num at hlt)
      all_goals norm_num [a]
  have hTess : IsTessellationMatrix d 1 a :=
    (isTessellationMatrix_iff_isRefinedTessellationMatrix
      (fun i j ↦ by dsimp [d]; split_ifs <;> norm_num)).mpr hTessRef
  have hPricing : IsPricingFeasible d 1 a lam alf := by
    refine ⟨hTess,
      fun i j l ↦ by dsimp [lam]; split_ifs <;> simp,
      fun i j l ↦ Or.inr rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a, lam]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a, lam]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a, lam]
    · intro i₁ i₂ j₁ j₂ l
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases l <;>
        norm_num [a, lam, alf]
    · intro i j; simp [alf]
  let y : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ r _ ↦ if r = 0 then 1 else 0
  have hP0 : priorityRequests orig rank (0 : Fin 2) = ∅ := by
    ext q; fin_cases q <;> simp [mem_priorityRequests_iff, orig, rank]
  have hP1 : priorityRequests orig rank (1 : Fin 2) = {0} := by
    ext q; fin_cases q <;> simp [mem_priorityRequests_iff, orig, rank]
  have hyFeas : IsAllocationFeasible orig dest rank accLevels G alf y := by
    refine ⟨fun v r l ↦ by dsimp [y]; split_ifs <;> simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [accLevels, y]
    · intro v; fin_cases v; simp [accLevels, y]
    · intro r l hl; fin_cases r <;> simp [y, alf]
    · intro r v
      fin_cases r <;> fin_cases v
      · change (∑ l ∈ accLevels 0, y 0 0 l) +
            (∑ r₁ ∈ priorityRequests orig rank 0, ∑ l₁ ∈ accLevels r₁, y 0 r₁ l₁) ≤
            G 0 (orig 0)
        rw [hP0]; simp [accLevels, y, G, orig]
      · change (∑ l ∈ accLevels 1, y 0 1 l) +
            (∑ r₁ ∈ priorityRequests orig rank 1, ∑ l₁ ∈ accLevels r₁, y 0 r₁ l₁) ≤
            G 0 (orig 1)
        rw [hP1]; simp [accLevels, y, G, orig]
    · intro r v l hl
      fin_cases r <;> fin_cases v <;> fin_cases l
      · change alf (orig 0) (dest 0) 0 + G 0 (orig 0) - 1 ≤
            y 0 0 0 +
              (∑ r₁ ∈ priorityRequests orig rank 0, ∑ l₁ ∈ accLevels r₁, y 0 r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq (Fin 1); Finset.univ.erase 0, y v₁ 0 0)
        rw [hP0]; simp [accLevels, y, G, orig, alf]
      · change alf (orig 1) (dest 1) 0 + G 0 (orig 1) - 1 ≤
            y 0 1 0 +
              (∑ r₁ ∈ priorityRequests orig rank 1, ∑ l₁ ∈ accLevels r₁, y 0 r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq (Fin 1); Finset.univ.erase 0, y v₁ 1 0)
        rw [hP1]; simp [accLevels, y, G, orig, alf]
  have hGBin : ∀ v i, G v i = 0 ∨ G v i = 1 := fun v i ↦ by dsimp [G]; split_ifs <;> simp
  have hGUniq : ∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂ := by
    intro v i₁ i₂ h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [G]
  have hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂ := by
    intro r₁ r₂ _ hR
    exact Fin.ext hR
  have hOptEq : allocationOptProfit orig dest rank accLevels rev G alf = 10 := by
    rw [allocationOptProfit_eq_greedyFCFSY hGBin hGUniq hPricing.2.2.1 hPricing.2.2.2.2.2.2.2
      hRankInj,
      ← allocationProfit_eq_greedyFCFSY hGBin hGUniq hPricing.2.2.1 hPricing.2.2.2.2.2.2.2
      hRankInj hyFeas]
    rw [allocationProfit_apply]
    simp [accLevels, y, rev, revOD, orig, dest]
  have hPBarEq : unguardedPBar = 5 := by
    have hV0 : (vehiclesAt G 0).card = 1 := by
      have hEq : vehiclesAt G 0 = {0} := by ext v; fin_cases v; simp [mem_vehiclesAt_iff, G]
      rw [hEq]; decide
    have hV1 : (vehiclesAt G 1).card = 0 := by
      have hEq : vehiclesAt G 1 = ∅ := by ext v; fin_cases v; simp [mem_vehiclesAt_iff, G]
      rw [hEq]; decide
    have hR00 : (Finset.univ.filter fun r : Fin 2 ↦ orig r = 0 ∧ dest r = 0).card = 1 := by
      have hEq : (Finset.univ.filter fun r : Fin 2 ↦ orig r = 0 ∧ dest r = 0) = {0} := by
        ext r; fin_cases r <;> simp [orig, dest]
      rw [hEq]; decide
    have hR01 : (Finset.univ.filter fun r : Fin 2 ↦ orig r = 0 ∧ dest r = 1).card = 1 := by
      have hEq : (Finset.univ.filter fun r : Fin 2 ↦ orig r = 0 ∧ dest r = 1) = {1} := by
        ext r; fin_cases r <;> simp [orig, dest]
      rw [hEq]; decide
    dsimp [unguardedPBar]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hV0, hV1, hR00, hR01]
    norm_num [revOD]
  exact ⟨hPricing, by linarith⟩

end ZoneBoundCounterexample

end Papers.arxiv_2312_01489
