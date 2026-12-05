module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2307_14663.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Serial parametric search and bifurcation (`arXiv:2307.14663`, §§2, 3.2–3.4)

This module formalizes:
1. Critical-value sets and 3D truncated conical shells for proximity graphs, additive scaling,
   multiplicative scaling, and unit disk graphs (`main.tex:355-393, 519-565`), together with exact
   existence and attainment of the minimum reverse shortest path threshold `r*`.
2. Comparison-based parametric decision programs (`ParamProg`) and a verified executable
   implementation of the DFS **bifurcation procedure** (`advanceRoot`, `expandTree`,
   `resolvePhaseCrits`, `bifurcateLoop`, `runBifurcation`) with exact correctness and the
   cost bound `O(D · (√(L log n) + log n))` (`main.tex:396-505`).

## Main definitions

* `Papers.arxiv_2307_14663.proximityCritValues`, `addScaleCritValues`, `mulScaleCritValues`,
  `unitDiskCritValues`: exact finite critical-value sets.
* `Papers.arxiv_2307_14663.addConicalShell`, `mulConicalShell`: 3D semi-algebraic conical shell
  ranges (`main.tex:368-370, 532-534`).
* `Papers.arxiv_2307_14663.ParamProg`: comparison-based parametric decision program with unit
  work steps (`done`, `tick`, `cmp`).
* `Papers.arxiv_2307_14663.BifTree`, `expandTree`, `bifurcateLoop`, `runBifurcation`: the
  executable bifurcation search procedure (`main.tex:401-463`).

## Main results

* `Papers.arxiv_2307_14663.exists_optThreshold`: exact existence of minimum feasible parameter
  `r* ∈ insert 0 Crit` for piecewise-constant decision predicates.
* `Papers.arxiv_2307_14663.runBifurcation_spec`: exact correctness and
  `O(D · (√(L log n) + log n))` cost bound of balanced bifurcation (`main.tex:466-505`).
-/

public section

namespace Papers.arxiv_2307_14663

open Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Critical values, 3D conical shells, and RSP optimum existence -/

/-- Critical threshold values `dist(D_i, D_j)` for the proximity graph `G_r` (`main.tex:550`). -/
noncomputable def proximityCritValues {n : ℕ} (D : Fin n → Disk) : Finset ℝ := by
  classical
  exact (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    |>.image (fun p => Disk.diskDist (D p.1) (D p.2))

/-- Critical values `(1 / 2) · (‖c_D - c_{D'}‖ - ρ_D - ρ_{D'})` for additive radius scaling
(`main.tex:359-362`). -/
noncomputable def addScaleCritValues {n : ℕ} (D : Fin n → Disk) : Finset ℝ := by
  classical
  exact (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    |>.image (fun p => (1 / 2 : ℝ) * Disk.diskDist (D p.1) (D p.2))

/-- Critical values `‖c_D - c_{D'}‖ / (ρ_D + ρ_{D'})` for multiplicative radius scaling
(`main.tex:524-527`), over pairs with `ρ_D + ρ_{D'} > 0`. -/
noncomputable def mulScaleCritValues {n : ℕ} (D : Fin n → Disk) : Finset ℝ := by
  classical
  exact (Finset.univ.product Finset.univ).filter
    (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (0 : ℝ) < (D p.1).radius + (D p.2).radius)
    |>.image (fun p => dist (D p.1).center (D p.2).center / ((D p.1).radius + (D p.2).radius))

/-- Critical inter-point distances `‖p_i - p_j‖` for unit disk graphs (`main.tex:238-241, 557`). -/
noncomputable def unitDiskCritValues {n : ℕ} (P : Fin n → Point2D) : Finset ℝ := by
  classical
  exact (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    |>.image (fun p => dist (P p.1) (P p.2))

/-- Membership characterization for `proximityCritValues`. -/
theorem mem_proximityCritValues_iff {n : ℕ} (D : Fin n → Disk) (c : ℝ) :
    c ∈ proximityCritValues D ↔ ∃ i j : Fin n, i ≠ j ∧ Disk.diskDist (D i) (D j) = c := by
  classical
  constructor
  · intro hc
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, j, (Finset.mem_filter.mp hij).2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Membership characterization for `unitDiskCritValues`. -/
theorem mem_unitDiskCritValues_iff {n : ℕ} (P : Fin n → Point2D) (c : ℝ) :
    c ∈ unitDiskCritValues P ↔ ∃ i j : Fin n, i ≠ j ∧ dist (P i) (P j) = c := by
  classical
  constructor
  · intro hc
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, j, (Finset.mem_filter.mp hij).2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

private theorem card_image_filter_pairs_le {n : ℕ} (pred : Fin n × Fin n → Prop)
    [DecidablePred pred] (f : Fin n × Fin n → ℝ) :
    (((Finset.univ.product Finset.univ).filter pred).image f).card ≤ n ^ 2 := by
  classical
  calc (((Finset.univ.product Finset.univ).filter pred).image f).card
      ≤ ((Finset.univ.product Finset.univ).filter pred).card := Finset.card_image_le
    _ ≤ (Finset.univ.product (Finset.univ : Finset (Fin n))).card := Finset.card_filter_le _ _
    _ = n ^ 2 := by simp [sq]

/-- Cardinality of `proximityCritValues D` is at most `n ^ 2`. -/
theorem card_proximityCritValues_le {n : ℕ} (D : Fin n → Disk) :
    (proximityCritValues D).card ≤ n ^ 2 := by
  classical
  exact card_image_filter_pairs_le (fun p : Fin n × Fin n => p.1 ≠ p.2)
    (fun p => Disk.diskDist (D p.1) (D p.2))

/-- Cardinality of `addScaleCritValues D` is at most `n ^ 2`. -/
theorem card_addScaleCritValues_le {n : ℕ} (D : Fin n → Disk) :
    (addScaleCritValues D).card ≤ n ^ 2 := by
  classical
  exact card_image_filter_pairs_le (fun p : Fin n × Fin n => p.1 ≠ p.2)
    (fun p => (1 / 2 : ℝ) * Disk.diskDist (D p.1) (D p.2))

/-- Cardinality of `mulScaleCritValues D` is at most `n ^ 2`. -/
theorem card_mulScaleCritValues_le {n : ℕ} (D : Fin n → Disk) :
    (mulScaleCritValues D).card ≤ n ^ 2 := by
  classical
  exact card_image_filter_pairs_le
    (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (0 : ℝ) < (D p.1).radius + (D p.2).radius)
    (fun p => dist (D p.1).center (D p.2).center / ((D p.1).radius + (D p.2).radius))

/-- Cardinality of `unitDiskCritValues P` is at most `n ^ 2`. -/
theorem card_unitDiskCritValues_le {n : ℕ} (P : Fin n → Point2D) :
    (unitDiskCritValues P).card ≤ n ^ 2 := by
  classical
  exact card_image_filter_pairs_le (fun p : Fin n × Fin n => p.1 ≠ p.2)
    (fun p => dist (P p.1) (P p.2))

/-- Membership of `dist(c_i, c_j) / (ρ_i + ρ_j)` in `mulScaleCritValues D` when `i ≠ j` and
`0 < ρ_i + ρ_j`. -/
theorem div_mem_mulScaleCritValues {n : ℕ} (D : Fin n → Disk) {i j : Fin n} (hij : i ≠ j)
    (hpos : (0 : ℝ) < (D i).radius + (D j).radius) :
    dist (D i).center (D j).center / ((D i).radius + (D j).radius) ∈ mulScaleCritValues D := by
  classical
  exact Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hpos⟩, rfl⟩

/-- Membership of `Disk.diskDist (D i) (D j)` in `proximityCritValues D` when `i ≠ j`. -/
theorem diskDist_mem_proximityCritValues {n : ℕ} (D : Fin n → Disk) {i j : Fin n} (hij : i ≠ j) :
    Disk.diskDist (D i) (D j) ∈ proximityCritValues D := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Membership of `(1/2) * Disk.diskDist (D i) (D j)` in `addScaleCritValues D` when `i ≠ j`. -/
theorem half_diskDist_mem_addScaleCritValues {n : ℕ} (D : Fin n → Disk) {i j : Fin n}
    (hij : i ≠ j) :
    (1 / 2 : ℝ) * Disk.diskDist (D i) (D j) ∈ addScaleCritValues D := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Membership of `dist (P i) (P j)` in `unitDiskCritValues P` when `i ≠ j`. -/
theorem dist_mem_unitDiskCritValues {n : ℕ} (P : Fin n → Point2D) {i j : Fin n} (hij : i ≠ j) :
    dist (P i) (P j) ∈ unitDiskCritValues P := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Zero-radius disk proximity critical values equal `unitDiskCritValues`. -/
theorem proximityCritValues_zero_radius {n : ℕ} (P : Fin n → Point2D) :
    proximityCritValues (fun i => ⟨P i, 0⟩) = unitDiskCritValues P := by
  classical
  simp [proximityCritValues, unitDiskCritValues, Disk.diskDist_eq_dist]

/-- The 3D lift `(c_D, ρ_D) ∈ ℝ² × ℝ` of a disk (`main.tex:366`). -/
def diskLift3D (D : Disk) : Point2D × ℝ := (D.center, D.radius)

/-- The truncated conical shell range `σ_D(α₁, α₂)` for additive scaling (`main.tex:368-370`):
`2α₁ ≤ ‖c_D - c_{D'}‖ - ρ_D - ρ_{D'} ≤ 2α₂`. -/
def addConicalShell (D : Disk) (α₁ α₂ : ℝ) : Set Disk :=
  { D' | 2 * α₁ ≤ Disk.diskDist D D' ∧ Disk.diskDist D D' ≤ 2 * α₂ }

/-- Equivalence between `addConicalShell` and critical values in `[α₁, α₂]`. -/
theorem mem_addConicalShell_iff (D D' : Disk) (α₁ α₂ : ℝ) :
    D' ∈ addConicalShell D α₁ α₂ ↔
      α₁ ≤ (1 / 2 : ℝ) * Disk.diskDist D D' ∧ (1 / 2 : ℝ) * Disk.diskDist D D' ≤ α₂ := by
  simp only [addConicalShell, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Symmetry of `addConicalShell` (`main.tex:373-375`). -/
theorem addConicalShell_symm (D D' : Disk) (α₁ α₂ : ℝ) :
    D' ∈ addConicalShell D α₁ α₂ ↔ D ∈ addConicalShell D' α₁ α₂ := by
  simp only [addConicalShell, Set.mem_ofPred_eq, Disk.diskDist_comm]

/-- The truncated conical shell range `σ_D(λ₁, λ₂)` for multiplicative scaling (`main.tex:531-534`):
`λ₁ (ρ_D + ρ_{D'}) ≤ ‖c_D - c_{D'}‖ ≤ λ₂ (ρ_D + ρ_{D'})`. -/
def mulConicalShell (D : Disk) (lam₁ lam₂ : ℝ) : Set Disk :=
  { D' | lam₁ * ((D.radius : ℝ) + (D'.radius : ℝ)) ≤ dist D.center D'.center ∧
      dist D.center D'.center ≤ lam₂ * ((D.radius : ℝ) + (D'.radius : ℝ)) }

/-- Equivalence between `mulConicalShell` and critical ratios in `[λ₁, λ₂]` when
`ρ_D + ρ_{D'} > 0`. -/
theorem mem_mulConicalShell_iff {D D' : Disk} (hpos : (0 : ℝ) < (D.radius : ℝ) + (D'.radius : ℝ))
    (lam₁ lam₂ : ℝ) :
    D' ∈ mulConicalShell D lam₁ lam₂ ↔
      lam₁ ≤ dist D.center D'.center / ((D.radius : ℝ) + (D'.radius : ℝ)) ∧
      dist D.center D'.center / ((D.radius : ℝ) + (D'.radius : ℝ)) ≤ lam₂ := by
  simp only [mulConicalShell, Set.mem_ofPred_eq, le_div_iff₀ hpos, div_le_iff₀ hpos]

/-- Symmetry of `mulConicalShell` (`main.tex:535`). -/
theorem mulConicalShell_symm (D D' : Disk) (lam₁ lam₂ : ℝ) :
    D' ∈ mulConicalShell D lam₁ lam₂ ↔ D ∈ mulConicalShell D' lam₁ lam₂ := by
  simp only [mulConicalShell, Set.mem_ofPred_eq, dist_comm, add_comm]

/-- Between consecutive critical values, `proximityGraph D r` is constant. -/
theorem proximityGraph_eq_of_no_crit {n : ℕ} (D : Fin n → Disk) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hno : ∀ c ∈ proximityCritValues D, ¬ (r₁ < c ∧ c ≤ r₂)) :
    proximityGraph D r₁ = proximityGraph D r₂ := by
  ext i j
  rw [proximityGraph_adj_iff, proximityGraph_adj_iff]
  constructor
  · rintro ⟨hne, hle⟩; exact ⟨hne, hle.trans h12⟩
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hno _ (diskDist_mem_proximityCritValues D hne) ⟨hgt, hle⟩

/-- Between consecutive critical values, `unitDiskGraph P r` is constant. -/
theorem unitDiskGraph_eq_of_no_crit {n : ℕ} (P : Fin n → Point2D) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hno : ∀ c ∈ unitDiskCritValues P, ¬ (r₁ < c ∧ c ≤ r₂)) :
    unitDiskGraph P r₁ = unitDiskGraph P r₂ := by
  ext i j
  rw [unitDiskGraph_adj_iff, unitDiskGraph_adj_iff]
  constructor
  · rintro ⟨hne, hle⟩; exact ⟨hne, hle.trans h12⟩
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hno _ (dist_mem_unitDiskCritValues P hne) ⟨hgt, hle⟩

/-- Between consecutive critical values, the additively scaled intersection graph is constant. -/
theorem intersectionGraph_addScale_eq_of_no_crit {n : ℕ} (D : Fin n → Disk) {α₁ α₂ : ℝ≥0}
    (h12 : α₁ ≤ α₂) (hno : ∀ c ∈ addScaleCritValues D, ¬ ((α₁ : ℝ) < c ∧ c ≤ (α₂ : ℝ))) :
    intersectionGraph (fun i => (D i).addScale α₁) =
      intersectionGraph (fun i => (D i).addScale α₂) := by
  ext i j
  rw [intersectionGraph_adj_iff, intersectionGraph_adj_iff]
  constructor
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    have hα : (α₁ : ℝ) ≤ (α₂ : ℝ) := h12
    simp only [Disk.addScale_center, Disk.addScale_radius, NNReal.coe_add] at hle ⊢
    linarith
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    by_contra hgt
    push Not at hgt
    simp only [Disk.addScale_center, Disk.addScale_radius, NNReal.coe_add] at hle hgt
    have hc := half_diskDist_mem_addScaleCritValues D hne
    refine hno _ hc ⟨?_, ?_⟩ <;> rw [Disk.diskDist_eq_dist] <;> linarith

/-- Between consecutive critical values (`lam₁ ≤ lam₂`), the multiplicatively scaled
intersection graph is constant. -/
theorem intersectionGraph_mulScale_eq_of_no_crit {n : ℕ} (D : Fin n → Disk) {lam₁ lam₂ : ℝ≥0}
    (h12 : lam₁ ≤ lam₂)
    (hno : ∀ c ∈ mulScaleCritValues D, ¬ ((lam₁ : ℝ) < c ∧ c ≤ (lam₂ : ℝ))) :
    intersectionGraph (fun i => (D i).mulScale lam₁) =
      intersectionGraph (fun i => (D i).mulScale lam₂) := by
  ext i j
  rw [intersectionGraph_adj_iff, intersectionGraph_adj_iff]
  constructor
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    have hl : (lam₁ : ℝ) ≤ (lam₂ : ℝ) := h12
    simp only [Disk.mulScale_center, Disk.mulScale_radius, NNReal.coe_mul] at hle ⊢
    nlinarith [(D i).radius.coe_nonneg, (D j).radius.coe_nonneg]
  · rintro ⟨hne, hle⟩
    refine ⟨hne, ?_⟩
    by_contra hgt
    push Not at hgt
    simp only [Disk.mulScale_center, Disk.mulScale_radius, NNReal.coe_mul] at hle hgt
    by_cases hsum : (0 : ℝ) < (D i).radius + (D j).radius
    · have hc : dist (D i).center (D j).center / ((D i).radius + (D j).radius) ∈
          mulScaleCritValues D := by
        classical
        exact Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hsum⟩, rfl⟩
      refine hno _ hc ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hsum]; linarith
      · rw [div_le_iff₀ hsum]; linarith
    · have hri : ((D i).radius : ℝ) = 0 := by
        linarith [(D i).radius.coe_nonneg, (D j).radius.coe_nonneg]
      have hrj : ((D j).radius : ℝ) = 0 := by
        linarith [(D i).radius.coe_nonneg, (D j).radius.coe_nonneg]
      rw [hri, hrj] at hle hgt
      linarith

/-- General exactness theorem for reverse shortest path thresholds: any predicate `P : ℝ → Prop`
that is constant between consecutive elements of a finite critical set `Crit` and feasible for
some `r ≥ 0` attains a unique minimum `r* ∈ insert 0 Crit` over `{r ≥ 0 | P r}`. -/
theorem exists_optThreshold (Crit : Finset ℝ) (P : ℝ → Prop)
    (hconst : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ →
      (∀ c ∈ Crit, ¬ (r₁ < c ∧ c ≤ r₂)) → (P r₁ ↔ P r₂))
    (hfeas : ∃ r : ℝ, 0 ≤ r ∧ P r) :
    ∃! rStar : ℝ, 0 ≤ rStar ∧ rStar ∈ insert (0 : ℝ) Crit ∧ P rStar ∧
      ∀ r : ℝ, 0 ≤ r → P r → rStar ≤ r := by
  classical
  let S : Finset ℝ := (insert (0 : ℝ) Crit).filter (fun c => 0 ≤ c ∧ P c)
  have hbelow_mem : ∀ r : ℝ, 0 ≤ r → P r → ∃ c₀ ∈ S, c₀ ≤ r := by
    intro r hr0 hrP
    let below : Finset ℝ := (insert (0 : ℝ) Crit).filter (fun c => c ≤ r)
    have h0_mem : (0 : ℝ) ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr0⟩
    let c₀ := below.max' ⟨0, h0_mem⟩
    have hc₀_mem : c₀ ∈ below := Finset.max'_mem below ⟨0, h0_mem⟩
    have hc₀_in : c₀ ∈ insert (0 : ℝ) Crit := (Finset.mem_filter.mp hc₀_mem).1
    have hc₀_le : c₀ ≤ r := (Finset.mem_filter.mp hc₀_mem).2
    have hc₀_nonneg : 0 ≤ c₀ := Finset.le_max' below 0 h0_mem
    have hno : ∀ c ∈ Crit, ¬ (c₀ < c ∧ c ≤ r) := by
      intro c hc ⟨hgt, hle⟩
      have hcb : c ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, hle⟩
      exact not_le_of_gt hgt (Finset.le_max' below c hcb)
    have hc₀_P : P c₀ := (hconst c₀ r hc₀_nonneg hc₀_le hno).mpr hrP
    exact ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_in, hc₀_nonneg, hc₀_P⟩, hc₀_le⟩
  have hSne : S.Nonempty := by
    obtain ⟨r, hr0, hrP⟩ := hfeas
    obtain ⟨c₀, hc₀, _⟩ := hbelow_mem r hr0 hrP
    exact ⟨c₀, hc₀⟩
  let rStar := S.min' hSne
  have hrStar_mem : rStar ∈ S := Finset.min'_mem S hSne
  obtain ⟨hrStar_in, hrStar_nonneg, hrStar_P⟩ := Finset.mem_filter.mp hrStar_mem
  have hmin : ∀ r : ℝ, 0 ≤ r → P r → rStar ≤ r := by
    intro r hr0 hrP
    obtain ⟨c₀, hc₀_S, hc₀_le⟩ := hbelow_mem r hr0 hrP
    exact (Finset.min'_le S c₀ hc₀_S).trans hc₀_le
  refine ⟨rStar, ⟨hrStar_nonneg, hrStar_in, hrStar_P, hmin⟩, ?_⟩
  rintro r' ⟨hr'0, _, hr'P, hr'min⟩
  exact le_antisymm (hr'min rStar hrStar_nonneg hrStar_P) (hmin r' hr'0 hr'P)

/-- Attainment of the optimal RSP threshold for unweighted proximity graphs. -/
theorem exists_optThreshold_unweighted_proximity {n : ℕ} (D : Fin n → Disk) (s t : Fin n)
    {k : ℕ} (hfeas : ∃ r : ℝ, 0 ≤ r ∧ (proximityGraph D r).edist s t ≤ (k : ℕ∞)) :
    ∃! rStar : ℝ, 0 ≤ rStar ∧ rStar ∈ insert (0 : ℝ) (proximityCritValues D) ∧
      (proximityGraph D rStar).edist s t ≤ (k : ℕ∞) ∧
      ∀ r : ℝ, 0 ≤ r → (proximityGraph D r).edist s t ≤ (k : ℕ∞) → rStar ≤ r :=
  exists_optThreshold (proximityCritValues D)
    (fun r => (proximityGraph D r).edist s t ≤ (k : ℕ∞))
    (fun r₁ r₂ _ h12 hno => by rw [proximityGraph_eq_of_no_crit D h12 hno]) hfeas

/-- Attainment of the optimal RSP threshold for unweighted unit disk graphs. -/
theorem exists_optThreshold_unweighted_unitDisk {n : ℕ} (P : Fin n → Point2D) (s t : Fin n)
    {k : ℕ} (hfeas : ∃ r : ℝ, 0 ≤ r ∧ (unitDiskGraph P r).edist s t ≤ (k : ℕ∞)) :
    ∃! rStar : ℝ, 0 ≤ rStar ∧ rStar ∈ insert (0 : ℝ) (unitDiskCritValues P) ∧
      (unitDiskGraph P rStar).edist s t ≤ (k : ℕ∞) ∧
      ∀ r : ℝ, 0 ≤ r → (unitDiskGraph P r).edist s t ≤ (k : ℕ∞) → rStar ≤ r :=
  exists_optThreshold (unitDiskCritValues P)
    (fun r => (unitDiskGraph P r).edist s t ≤ (k : ℕ∞))
    (fun r₁ r₂ _ h12 hno => by rw [unitDiskGraph_eq_of_no_crit P h12 hno]) hfeas

/-! ### Comparison-based parametric decision programs (`ParamProg`) -/

/-- A comparison-based parametric decision program with unit-cost steps
(`main.tex:188-193, 401-463`):
- `done res`: terminates with output `res` (cost 0);
- `tick next`: performs 1 unit of parameter-independent computation (undoable in DFS);
- `cmp crit lt eq gt`: compares the unknown parameter `r` against the concrete critical value
  `crit : ℝ` (cost 1) and branches on `r < crit`, `r = crit`, or `r > crit`. -/
inductive ParamProg (β : Type) where
  /-- Terminated computation returning `res`. -/
  | done (res : β)
  /-- One unit of parameter-independent work. -/
  | tick (next : ParamProg β)
  /-- Comparison of the unknown parameter `r` against a concrete critical value `crit`. -/
  | cmp (crit : ℝ) (ltBranch eqBranch gtBranch : ParamProg β)

namespace ParamProg

/-- Run `k` parameter-independent work ticks followed by `p`. -/
def ticks {β : Type} : ℕ → ParamProg β → ParamProg β
  | 0, p => p
  | k + 1, p => .tick (ticks k p)

/-- Evaluate a parametric program at a concrete real parameter `r`. -/
noncomputable def eval {β : Type} : ParamProg β → ℝ → β
  | .done res, _ => res
  | .tick next, r => next.eval r
  | .cmp crit lt eq gt, r =>
    @ite _ (r < crit) (Classical.propDecidable _) (lt.eval r)
      (@ite _ (r = crit) (Classical.propDecidable _) (eq.eval r) (gt.eval r))

/-- Evaluate a parametric program at the left limit `c⁻` (i.e. at `c - ε` for infinitesimally small
`ε > 0`): `c⁻ < crit ↔ c ≤ crit` and `c⁻ > crit ↔ crit < c`. -/
noncomputable def evalLeftLim {β : Type} : ParamProg β → ℝ → β
  | .done res, _ => res
  | .tick next, c => next.evalLeftLim c
  | .cmp crit lt _ gt, c =>
    @ite _ (c ≤ crit) (Classical.propDecidable _) (lt.evalLeftLim c) (gt.evalLeftLim c)

/-- Exact step cost of evaluating `p` at `r`. -/
noncomputable def runCost {β : Type} : ParamProg β → ℝ → ℕ
  | .done _, _ => 0
  | .tick next, r => next.runCost r + 1
  | .cmp crit lt eq gt, r =>
    (@ite _ (r < crit) (Classical.propDecidable _) (lt.runCost r)
      (@ite _ (r = crit) (Classical.propDecidable _) (eq.runCost r) (gt.runCost r))) + 1

/-- Worst-case step cost over all execution paths of `p`. -/
def maxCost {β : Type} : ParamProg β → ℕ
  | .done _ => 0
  | .tick next => next.maxCost + 1
  | .cmp _ lt eq gt => max lt.maxCost (max eq.maxCost gt.maxCost) + 1

/-- Every comparison node in `p` compares against a value in `Crit`. -/
def AllCritsIn {β : Type} (Crit : Finset ℝ) : ParamProg β → Prop
  | .done _ => True
  | .tick next => next.AllCritsIn Crit
  | .cmp crit lt eq gt =>
    crit ∈ Crit ∧ lt.AllCritsIn Crit ∧ eq.AllCritsIn Crit ∧ gt.AllCritsIn Crit

/-- Evaluation of a terminated `ParamProg.done`. -/
theorem eval_done {β : Type} (res : β) (r : ℝ) :
    (ParamProg.done res).eval r = res := by
  rfl

/-- Evaluation of `ParamProg.cmp` on the `<` branch. -/
theorem eval_cmp_lt {β : Type} {crit r : ℝ} (h : r < crit) (lt eq gt : ParamProg β) :
    (ParamProg.cmp crit lt eq gt).eval r = lt.eval r := by
  simp [eval, h]

/-- Evaluation of `ParamProg.cmp` on the `=` branch. -/
theorem eval_cmp_eq {β : Type} {crit : ℝ} (lt eq gt : ParamProg β) :
    (ParamProg.cmp crit lt eq gt).eval crit = eq.eval crit := by
  simp [eval]

/-- Evaluation of `ParamProg.cmp` on the `>` branch. -/
theorem eval_cmp_gt {β : Type} {crit r : ℝ} (h : crit < r) (lt eq gt : ParamProg β) :
    (ParamProg.cmp crit lt eq gt).eval r = gt.eval r := by
  have h1 : ¬ r < crit := not_lt.mpr h.le
  have h2 : r ≠ crit := ne_of_gt h
  simp [eval, h1, h2]

/-- `maxCost` of `ParamProg.done` is `0`. -/
theorem maxCost_done {β : Type} (res : β) :
    (ParamProg.done res).maxCost = 0 := by
  rfl

/-- `maxCost` of `ParamProg.cmp`. -/
theorem maxCost_cmp {β : Type} (crit : ℝ) (lt eq gt : ParamProg β) :
    (ParamProg.cmp crit lt eq gt).maxCost = max lt.maxCost (max eq.maxCost gt.maxCost) + 1 := by
  rfl

/-- `AllCritsIn` holds trivially for `ParamProg.done`. -/
theorem allCritsIn_done {β : Type} (Crit : Finset ℝ) (res : β) :
    (ParamProg.done res).AllCritsIn Crit := by
  trivial

/-- `AllCritsIn` characterization for `ParamProg.cmp`. -/
theorem allCritsIn_cmp {β : Type} (Crit : Finset ℝ) (crit : ℝ) (lt eq gt : ParamProg β) :
    (ParamProg.cmp crit lt eq gt).AllCritsIn Crit ↔
      crit ∈ Crit ∧ lt.AllCritsIn Crit ∧ eq.AllCritsIn Crit ∧ gt.AllCritsIn Crit := by
  rfl

/-- `ticks k p` evaluates identically to `p`. -/
theorem eval_ticks {β : Type} (k : ℕ) (p : ParamProg β) (r : ℝ) :
    (ticks k p).eval r = p.eval r := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- `maxCost (ticks k p) = p.maxCost + k`. -/
theorem maxCost_ticks {β : Type} (k : ℕ) (p : ParamProg β) :
    (ticks k p).maxCost = p.maxCost + k := by
  induction k with
  | zero => simp [ticks]
  | succ k ih => simp [ticks, maxCost, ih, Nat.add_assoc]

/-- `ticks k p` preserves `AllCritsIn`. -/
theorem allCritsIn_ticks {β : Type} (Crit : Finset ℝ) (k : ℕ) (p : ParamProg β) :
    (ticks k p).AllCritsIn Crit ↔ p.AllCritsIn Crit := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- `runCost p r ≤ maxCost p` for every `r`. -/
theorem runCost_le_maxCost {β : Type} (p : ParamProg β) (r : ℝ) :
    p.runCost r ≤ p.maxCost := by
  induction p with
  | done _ => simp [runCost, maxCost]
  | tick next ih =>
    simp only [runCost, maxCost]
    exact Nat.add_le_add_right ih 1
  | cmp crit lt eq gt ihl ihe ihg =>
    simp only [runCost, maxCost]
    split_ifs
    · exact Nat.add_le_add_right (ihl.trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_right (ihe.trans ((le_max_left _ _).trans (le_max_right _ _))) 1
    · exact Nat.add_le_add_right (ihg.trans ((le_max_right _ _).trans (le_max_right _ _))) 1

/-- If `p` only compares against values in `Crit` and `Crit` has no elements in `[r, c)`, then
`evalLeftLim p c = eval p r`. -/
theorem evalLeftLim_eq_eval_of_no_crit {β : Type} {Crit : Finset ℝ} {p : ParamProg β}
    (hp : p.AllCritsIn Crit) {r c : ℝ} (hrc : r < c)
    (hno : ∀ x ∈ Crit, ¬ (r ≤ x ∧ x < c)) :
    p.evalLeftLim c = p.eval r := by
  induction p with
  | done _ => rfl
  | tick next ih => exact ih hp
  | cmp crit lt eq gt ihl _ ihg =>
    rcases hp with ⟨hcrit, hlt, _, hgt⟩
    simp only [evalLeftLim, eval]
    by_cases hcle : c ≤ crit
    · have hrl : r < crit := lt_of_lt_of_le hrc hcle
      simp only [hcle, hrl, ↓reduceIte]
      exact ihl hlt
    · push Not at hcle
      have hlt_r : crit < r := by
        by_contra hle
        exact hno crit hcrit ⟨not_lt.mp hle, hcle⟩
      have hnotlt : ¬ (r < crit) := not_lt_of_gt hlt_r
      have hne : r ≠ crit := ne_of_gt hlt_r
      simp only [not_le.mpr hcle, hnotlt, hne, ↓reduceIte]
      exact ihg hgt

/-- For any finite set `Crit` and any `c : ℝ`, there exists `r < c` with no element of `Crit` in
`[r, c)`, so `evalLeftLim p c` agrees with `eval p r` just to the left of `c`. -/
theorem exists_left_witness {β : Type} {Crit : Finset ℝ} {p : ParamProg β}
    (hp : p.AllCritsIn Crit) (c : ℝ) :
    ∃ r : ℝ, r < c ∧ p.evalLeftLim c = p.eval r := by
  classical
  let below := Crit.filter (fun x => x < c)
  by_cases hne : below.Nonempty
  · let m := below.max' hne
    have hm_lt : m < c := (Finset.mem_filter.mp (Finset.max'_mem below hne)).2
    refine ⟨(m + c) / 2, by linarith, evalLeftLim_eq_eval_of_no_crit hp (by linarith) ?_⟩
    intro x hx ⟨hge, hlt⟩
    have hxb : x ∈ below := Finset.mem_filter.mpr ⟨hx, hlt⟩
    linarith [Finset.le_max' below x hxb]
  · refine ⟨c - 1, by linarith, evalLeftLim_eq_eval_of_no_crit hp (by linarith) ?_⟩
    intro x hx ⟨_, hlt⟩
    exact hne ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩

/-- If `p` decides a threshold predicate (`p.eval r = true ↔ rStar ≤ r`) with comparisons in
`Crit`, then `p.evalLeftLim c = true ↔ rStar < c`. -/
theorem evalLeftLim_eq_true_iff {Crit : Finset ℝ} {p : ParamProg Bool} {rStar : ℝ}
    (hp : p.AllCritsIn Crit) (hdec : ∀ r : ℝ, p.eval r = true ↔ rStar ≤ r) (c : ℝ) :
    p.evalLeftLim c = true ↔ rStar < c := by
  obtain ⟨r, hrc, hlim⟩ := exists_left_witness hp c
  constructor
  · intro ht
    rw [hlim, hdec] at ht
    exact lt_of_le_of_lt ht hrc
  · intro hlt
    classical
    let below := Crit.filter (fun x => x < c)
    let r' := if hne : below.Nonempty then max rStar (below.max' hne) else rStar
    have hr'_lt : r' < c := by
      simp only [r']
      split_ifs with hne
      · exact max_lt hlt (Finset.mem_filter.mp (Finset.max'_mem below hne)).2
      · exact hlt
    have hmid_lt : (r' + c) / 2 < c := by linarith
    have hmid_ge : rStar ≤ (r' + c) / 2 := by
      have : rStar ≤ r' := by
        simp only [r']
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      linarith
    have hno : ∀ x ∈ Crit, ¬ ((r' + c) / 2 ≤ x ∧ x < c) := by
      intro x hx ⟨hge, hxlt⟩
      have hne : below.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxlt⟩⟩
      have hxm : x ≤ below.max' hne := Finset.le_max' below x (Finset.mem_filter.mpr ⟨hx, hxlt⟩)
      have hmr' : below.max' hne ≤ r' := by
        simp only [r', hne, ↓reduceDIte]
        exact le_max_right _ _
      linarith
    rw [evalLeftLim_eq_eval_of_no_crit hp hmid_lt hno, hdec]
    exact hmid_ge

end ParamProg

/-! ### Executable DFS bifurcation procedure (`main.tex:396-505`) -/

/-- Advance the simulation at the root of a bifurcation tree through all `tick` steps and all
comparisons resolved outside `(lo, hi)`, returning `(p_root, C₀(T))` (`main.tex:415, 491-493`). -/
noncomputable def advanceRoot (lo hi : ℝ) : ParamProg Bool → ParamProg Bool × ℕ
  | .done b => (.done b, 0)
  | .tick next =>
    let res := advanceRoot lo hi next
    (res.1, res.2 + 1)
  | .cmp crit lt eq gt =>
    @ite _ (crit ≤ lo) (Classical.propDecidable _)
      (let res := advanceRoot lo hi gt; (res.1, res.2 + 1))
      (@ite _ (hi ≤ crit) (Classical.propDecidable _)
        (let res := advanceRoot lo hi lt; (res.1, res.2 + 1))
        (.cmp crit lt eq gt, 0))

/-- Specification of `advanceRoot`: for any `r ∈ (lo, hi)`, evaluation is preserved,
`p'.runCost r + C₀ = p.runCost r`, and `AllCritsIn` is preserved. -/
theorem advanceRoot_spec {Crit : Finset ℝ} {lo hi : ℝ} (p : ParamProg Bool)
    (hp : p.AllCritsIn Crit) :
    let res := advanceRoot lo hi p
    res.1.AllCritsIn Crit ∧
    (∀ r : ℝ, lo < r → r < hi →
      res.1.eval r = p.eval r ∧ res.1.runCost r + res.2 = p.runCost r) := by
  induction p with
  | done b =>
    exact ⟨trivial, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | tick next ih =>
    rcases ih hp with ⟨hc, hev⟩
    refine ⟨hc, fun r hlo hhi => ?_⟩
    rcases hev r hlo hhi with ⟨he, hcost⟩
    simp only [advanceRoot, ParamProg.eval, ParamProg.runCost]
    exact ⟨he, by omega⟩
  | cmp crit lt eq gt ihl _ ihg =>
    rcases hp with ⟨hcr, hlt, heq, hgt⟩
    by_cases h1 : crit ≤ lo
    · rcases ihg hgt with ⟨hc, hev⟩
      refine ⟨?_, fun r hlo hhi => ?_⟩
      · simp only [advanceRoot, h1, ↓reduceIte]; exact hc
      · rcases hev r hlo hhi with ⟨he, hcost⟩
        have hnotlt : ¬ (r < crit) := by linarith
        have hne : r ≠ crit := by linarith
        simp only [advanceRoot, h1, ↓reduceIte, ParamProg.eval, ParamProg.runCost, hnotlt, hne]
        exact ⟨he, by omega⟩
    · by_cases h2 : hi ≤ crit
      · rcases ihl hlt with ⟨hc, hev⟩
        refine ⟨?_, fun r hlo hhi => ?_⟩
        · simp only [advanceRoot, h1, h2, ↓reduceIte]; exact hc
        · rcases hev r hlo hhi with ⟨he, hcost⟩
          have hrlt : r < crit := by linarith
          simp only [advanceRoot, h1, h2, ↓reduceIte, ParamProg.eval, ParamProg.runCost, hrlt]
          exact ⟨he, by omega⟩
      · refine ⟨?_, fun r _ _ => ?_⟩
        · simp only [advanceRoot, h1, h2, ↓reduceIte]
          exact ⟨hcr, hlt, heq, hgt⟩
        · simp only [advanceRoot, h1, h2, ↓reduceIte, Nat.add_zero]
          exact ⟨trivial, trivial⟩

/-- Explicit bifurcation tree built during a single phase (`main.tex:401-433`). -/
inductive BifTree where
  /-- Simulation terminated with output `b` at path depth `depth`. -/
  | doneLeaf (b : Bool) (depth : ℕ)
  /-- Path work reached threshold `Y` (`incomplete leaf`, `main.tex:420`). -/
  | incompleteLeaf (p : ParamProg Bool) (depth : ℕ)
  /-- Tree expansion stopped because `X` bifurcations were collected (Condition (i)). -/
  | stoppedLeaf (p : ParamProg Bool) (depth : ℕ)
  /-- Bifurcation node on `crit ∈ (lo, hi)` splitting into `(lo, crit)` and `(crit, hi)`. -/
  | branch (crit : ℝ) (left right : BifTree) (depth : ℕ)

/-- Follow a subinterval `(lo', hi')` disjoint from all branch critical values down a `BifTree`
to its unique leaf (`main.tex:436`). -/
noncomputable def followTree (lo' hi' : ℝ) : BifTree → Option (ParamProg Bool × ℕ)
  | .doneLeaf b d => some (.done b, d)
  | .incompleteLeaf p d => some (p, d)
  | .stoppedLeaf p d => some (p, d)
  | .branch crit left right _ =>
    @ite _ (hi' ≤ crit) (Classical.propDecidable _)
      (followTree lo' hi' left) (followTree lo' hi' right)

/-- Depth-first expansion of a bifurcation tree (`main.tex:401-463`) starting at path depth `d ≤ Y`
with remaining bifurcation budget `remX`. Returns `(tree, remX', collectedCrits, treeWork)`. -/
noncomputable def expandTree (Y : ℕ) :
    ℕ → ℝ → ℝ → ParamProg Bool → ℕ → BifTree × ℕ × Finset ℝ × ℕ
  | remX, _, _, .done b, d => (.doneLeaf b d, remX, ∅, 0)
  | remX, lo, hi, .tick next, d =>
    if d < Y then
      let (t, rx, cs, w) := expandTree Y remX lo hi next (d + 1)
      (t, rx, cs, w + 1)
    else
      (.incompleteLeaf (.tick next) d, remX, ∅, 0)
  | remX, lo, hi, .cmp crit lt eq gt, d =>
    if d < Y then
      @ite _ (crit ≤ lo) (Classical.propDecidable _)
        (let (t, rx, cs, w) := expandTree Y remX lo hi gt (d + 1)
         (t, rx, cs, w + 1))
        (@ite _ (hi ≤ crit) (Classical.propDecidable _)
          (let (t, rx, cs, w) := expandTree Y remX lo hi lt (d + 1)
           (t, rx, cs, w + 1))
          (match remX with
           | 0 => (.stoppedLeaf (.cmp crit lt eq gt) d, 0, ∅, 0)
           | rx + 1 =>
             let (tL, rx₁, csL, wL) := expandTree Y rx lo crit lt (d + 1)
             let (tR, rx₂, csR, wR) := expandTree Y rx₁ crit hi gt (d + 1)
             (.branch crit tL tR d, rx₂,
               @insert _ _ Finset.instInsert crit (csL ∪ csR), wL + wR + 1)))
    else
      (.incompleteLeaf (.cmp crit lt eq gt) d, remX, ∅, 0)

/-- Full structural invariant of `expandTree`:
1. `remX' ≤ remX`;
2. Every collected critical value lies in `Crit ∩ (lo, hi)`;
3. Exactly `remX - remX'` distinct critical values are collected;
4. `treeWork + d ≤ (2 * (remX - remX') + 1) * Y`;
5. For every subinterval `(lo', hi') ⊆ (lo, hi)` disjoint from `collectedCrits`, `followTree`
   reaches a leaf `(p_leaf, d_leaf)` conserving evaluation and step cost, and when `remX' > 0`,
   either `d_leaf = Y` or `p.eval` is constant on `(lo', hi')`. -/
theorem expandTree_spec {Crit : Finset ℝ} (Y : ℕ) :
    ∀ (p : ParamProg Bool) (remX : ℕ) (lo hi : ℝ) (d : ℕ),
      p.AllCritsIn Crit → d ≤ Y →
      let (tree, rx, cs, w) := expandTree Y remX lo hi p d
      rx ≤ remX ∧
      (∀ c ∈ cs, c ∈ Crit ∧ lo < c ∧ c < hi) ∧
      cs.card = remX - rx ∧
      w + d ≤ (2 * (remX - rx) + 1) * Y ∧
      ∀ (lo' hi' : ℝ), lo ≤ lo' → hi' ≤ hi → lo' < hi' →
        (∀ c ∈ cs, c ≤ lo' ∨ hi' ≤ c) →
        ∃ p_leaf d_leaf, followTree lo' hi' tree = some (p_leaf, d_leaf) ∧
          p_leaf.AllCritsIn Crit ∧
          (∀ r, lo' < r → r < hi' →
            p_leaf.eval r = p.eval r ∧ p_leaf.runCost r + d_leaf = p.runCost r + d) ∧
          (0 < rx → d_leaf = Y ∨ ∃ b, ∀ r, lo' < r → r < hi' → p.eval r = b) := by
  intro p
  induction p with
  | done b =>
    intro remX lo hi d _ hd
    refine ⟨le_rfl, by simp, by simp, ?_, ?_⟩
    · simp only [Nat.sub_self, mul_zero, zero_add, one_mul]; omega
    · intro lo' hi' _ _ _ _
      refine ⟨.done b, d, rfl, trivial, fun _ _ _ => ⟨rfl, rfl⟩,
        fun _ => Or.inr ⟨b, fun _ _ _ => rfl⟩⟩
  | tick next ih =>
    intro remX lo hi d hp hd
    by_cases hlt : d < Y
    · have hih := ih remX lo hi (d + 1) hp hlt
      rcases hres : expandTree Y remX lo hi next (d + 1) with ⟨t, rx, cs, w⟩
      rw [hres] at hih
      rcases hih with ⟨hrx, hcs, hcard, hw, hfol⟩
      have hexp : expandTree Y remX lo hi (.tick next) d = (t, rx, cs, w + 1) := by
        simp only [expandTree, hlt, ↓reduceIte, hres]
      rw [hexp]
      refine ⟨hrx, hcs, hcard, by omega, fun lo' hi' hlo' hhi' hlt' hdisj => ?_⟩
      obtain ⟨pl, dl, hfl, hpc, hev, hrx_pos⟩ := hfol lo' hi' hlo' hhi' hlt' hdisj
      refine ⟨pl, dl, hfl, hpc, fun r hr1 hr2 => ?_, hrx_pos⟩
      rcases hev r hr1 hr2 with ⟨he, hc⟩
      simp only [ParamProg.eval, ParamProg.runCost]
      exact ⟨he, by omega⟩
    · have hdY : d = Y := by omega
      have hexp : expandTree Y remX lo hi (.tick next) d =
          (.incompleteLeaf (.tick next) d, remX, ∅, 0) := by
        simp only [expandTree, hlt, ↓reduceIte]
      rw [hexp]
      refine ⟨le_rfl, by simp, by simp, ?_, ?_⟩
      · simp only [Nat.sub_self, mul_zero, zero_add, one_mul]; omega
      · intro lo' hi' _ _ _ _
        exact ⟨.tick next, d, rfl, hp, fun _ _ _ => ⟨rfl, rfl⟩, fun _ => Or.inl hdY⟩
  | cmp crit lt eq gt ihl _ ihg =>
    intro remX lo hi d hp hd
    rcases hp with ⟨hcrit, hlt_c, heq_c, hgt_c⟩
    by_cases hltY : d < Y
    · by_cases h1 : crit ≤ lo
      · have hih := ihg remX lo hi (d + 1) hgt_c hltY
        rcases hres : expandTree Y remX lo hi gt (d + 1) with ⟨t, rx, cs, w⟩
        rw [hres] at hih
        rcases hih with ⟨hrx, hcs, hcard, hw, hfol⟩
        have hexp : expandTree Y remX lo hi (.cmp crit lt eq gt) d = (t, rx, cs, w + 1) := by
          simp only [expandTree, hltY, h1, ↓reduceIte, hres]
        rw [hexp]
        refine ⟨hrx, hcs, hcard, by omega, fun lo' hi' hlo' hhi' hlt' hdisj => ?_⟩
        obtain ⟨pl, dl, hfl, hpc, hev, hrx_pos⟩ := hfol lo' hi' hlo' hhi' hlt' hdisj
        have hstep : ∀ r, lo' < r → r < hi' →
            (ParamProg.cmp crit lt eq gt).eval r = gt.eval r ∧
            (ParamProg.cmp crit lt eq gt).runCost r = gt.runCost r + 1 := by
          intro r hr1 _
          have hnotlt : ¬ (r < crit) := by linarith
          have hne : r ≠ crit := by linarith
          simp only [ParamProg.eval, ParamProg.runCost, hnotlt, hne, ↓reduceIte]
          exact ⟨trivial, trivial⟩
        refine ⟨pl, dl, hfl, hpc, fun r hr1 hr2 => ?_, fun hpos => ?_⟩
        · rcases hev r hr1 hr2 with ⟨he, hc⟩
          rcases hstep r hr1 hr2 with ⟨he2, hc2⟩
          exact ⟨he.trans he2.symm, by omega⟩
        · rcases hrx_pos hpos with hdl | ⟨b, hb⟩
          · exact Or.inl hdl
          · exact Or.inr ⟨b, fun r hr1 hr2 => (hstep r hr1 hr2).1.trans (hb r hr1 hr2)⟩
      · by_cases h2 : hi ≤ crit
        · have hih := ihl remX lo hi (d + 1) hlt_c hltY
          rcases hres : expandTree Y remX lo hi lt (d + 1) with ⟨t, rx, cs, w⟩
          rw [hres] at hih
          rcases hih with ⟨hrx, hcs, hcard, hw, hfol⟩
          have hexp : expandTree Y remX lo hi (.cmp crit lt eq gt) d = (t, rx, cs, w + 1) := by
            simp only [expandTree, hltY, h1, h2, ↓reduceIte, hres]
          rw [hexp]
          refine ⟨hrx, hcs, hcard, by omega, fun lo' hi' hlo' hhi' hlt' hdisj => ?_⟩
          obtain ⟨pl, dl, hfl, hpc, hev, hrx_pos⟩ := hfol lo' hi' hlo' hhi' hlt' hdisj
          have hstep : ∀ r, lo' < r → r < hi' →
              (ParamProg.cmp crit lt eq gt).eval r = lt.eval r ∧
              (ParamProg.cmp crit lt eq gt).runCost r = lt.runCost r + 1 := by
            intro r _ hr2
            have hrlt : r < crit := by linarith
            simp only [ParamProg.eval, ParamProg.runCost, hrlt, ↓reduceIte]
            exact ⟨trivial, trivial⟩
          refine ⟨pl, dl, hfl, hpc, fun r hr1 hr2 => ?_, fun hpos => ?_⟩
          · rcases hev r hr1 hr2 with ⟨he, hc⟩
            rcases hstep r hr1 hr2 with ⟨he2, hc2⟩
            exact ⟨he.trans he2.symm, by omega⟩
          · rcases hrx_pos hpos with hdl | ⟨b, hb⟩
            · exact Or.inl hdl
            · exact Or.inr ⟨b, fun r hr1 hr2 => (hstep r hr1 hr2).1.trans (hb r hr1 hr2)⟩
        · have hlo_crit : lo < crit := not_le.mp h1
          have hcrit_hi : crit < hi := not_le.mp h2
          cases remX with
          | zero =>
            have hexp : expandTree Y 0 lo hi (.cmp crit lt eq gt) d =
                (.stoppedLeaf (.cmp crit lt eq gt) d, 0, ∅, 0) := by
              simp only [expandTree, hltY, h1, h2, ↓reduceIte]
            rw [hexp]
            refine ⟨le_rfl, by simp, by simp, ?_, ?_⟩
            · simp only [Nat.sub_self, mul_zero, zero_add, one_mul]; omega
            · intro lo' hi' _ _ _ _
              exact ⟨.cmp crit lt eq gt, d, rfl, ⟨hcrit, hlt_c, heq_c, hgt_c⟩,
                fun _ _ _ => ⟨rfl, rfl⟩, fun hpos => by omega⟩
          | succ rx =>
            have hihL := ihl rx lo crit (d + 1) hlt_c hltY
            rcases hresL : expandTree Y rx lo crit lt (d + 1) with ⟨tL, rx₁, csL, wL⟩
            rw [hresL] at hihL
            rcases hihL with ⟨hrxL, hcsL, hcardL, hwL, hfolL⟩
            have hihR := ihg rx₁ crit hi (d + 1) hgt_c hltY
            rcases hresR : expandTree Y rx₁ crit hi gt (d + 1) with ⟨tR, rx₂, csR, wR⟩
            rw [hresR] at hihR
            rcases hihR with ⟨hrxR, hcsR, hcardR, hwR, hfolR⟩
            have hexp : expandTree Y (rx + 1) lo hi (.cmp crit lt eq gt) d =
                (.branch crit tL tR d, rx₂,
                  @insert _ _ Finset.instInsert crit (csL ∪ csR), wL + wR + 1) := by
              simp only [expandTree, hltY, h1, h2, ↓reduceIte, hresL, hresR]
            rw [hexp]
            have hdisjLR : Disjoint csL csR := by
              refine Finset.disjoint_left.mpr fun c hcL hcR => ?_
              linarith [(hcsL c hcL).2.2, (hcsR c hcR).2.1]
            have hcrit_not_mem : crit ∉ csL ∪ csR := by
              intro hmem
              rcases Finset.mem_union.mp hmem with hcL | hcR
              · linarith [(hcsL crit hcL).2.2]
              · linarith [(hcsR crit hcR).2.1]
            have hcard_all : (insert crit (csL ∪ csR)).card = rx + 1 - rx₂ := by
              rw [Finset.card_insert_of_notMem hcrit_not_mem, Finset.card_union_of_disjoint hdisjLR,
                hcardL, hcardR]
              omega
            have hw_all : wL + wR + 1 + d ≤ (2 * (rx + 1 - rx₂) + 1) * Y := by
              have hcoeff : (2 * (rx - rx₁) + 1) + (2 * (rx₁ - rx₂) + 1) ≤
                  2 * (rx + 1 - rx₂) + 1 := by omega
              have hsum : (2 * (rx - rx₁) + 1) * Y + (2 * (rx₁ - rx₂) + 1) * Y ≤
                  (2 * (rx + 1 - rx₂) + 1) * Y := by
                calc (2 * (rx - rx₁) + 1) * Y + (2 * (rx₁ - rx₂) + 1) * Y
                    = ((2 * (rx - rx₁) + 1) + (2 * (rx₁ - rx₂) + 1)) * Y := by ring
                  _ ≤ (2 * (rx + 1 - rx₂) + 1) * Y := Nat.mul_le_mul_right Y hcoeff
              omega
            refine ⟨by omega, ?_, hcard_all, hw_all, fun lo' hi' hlo' hhi' hlt' hdisj => ?_⟩
            · intro c hc
              rcases Finset.mem_insert.mp hc with rfl | hcu
              · exact ⟨hcrit, hlo_crit, hcrit_hi⟩
              · rcases Finset.mem_union.mp hcu with hcL | hcR
                · rcases hcsL c hcL with ⟨hcC, hlo_c, hc_cr⟩
                  exact ⟨hcC, hlo_c, hc_cr.trans hcrit_hi⟩
                · rcases hcsR c hcR with ⟨hcC, hcr_c, hc_hi⟩
                  exact ⟨hcC, hlo_crit.trans hcr_c, hc_hi⟩
            · have hcrit_out : crit ≤ lo' ∨ hi' ≤ crit :=
                hdisj crit (Finset.mem_insert_self _ _)
              by_cases hhi'_le : hi' ≤ crit
              · have hdisjL : ∀ c ∈ csL, c ≤ lo' ∨ hi' ≤ c :=
                  fun c hc => hdisj c (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc))
                obtain ⟨pl, dl, hfl, hpc, hev, hrx_pos⟩ := hfolL lo' hi' hlo' hhi'_le hlt' hdisjL
                have hstep : ∀ r, lo' < r → r < hi' →
                    (ParamProg.cmp crit lt eq gt).eval r = lt.eval r ∧
                    (ParamProg.cmp crit lt eq gt).runCost r = lt.runCost r + 1 := by
                  intro r _ hr2
                  have hrlt : r < crit := by linarith
                  simp only [ParamProg.eval, ParamProg.runCost, hrlt, ↓reduceIte]
                  exact ⟨trivial, trivial⟩
                refine ⟨pl, dl, ?_, hpc, fun r hr1 hr2 => ?_, fun hpos => ?_⟩
                · simp only [followTree, hhi'_le, ↓reduceIte]; exact hfl
                · rcases hev r hr1 hr2 with ⟨he, hc⟩
                  rcases hstep r hr1 hr2 with ⟨he2, hc2⟩
                  exact ⟨he.trans he2.symm, by omega⟩
                · rcases hrx_pos (by omega) with hdl | ⟨b, hb⟩
                  · exact Or.inl hdl
                  · exact Or.inr ⟨b, fun r hr1 hr2 => (hstep r hr1 hr2).1.trans (hb r hr1 hr2)⟩
              · have hcrit_le : crit ≤ lo' := hcrit_out.resolve_right hhi'_le
                have hdisjR : ∀ c ∈ csR, c ≤ lo' ∨ hi' ≤ c :=
                  fun c hc => hdisj c (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc))
                obtain ⟨pl, dl, hfl, hpc, hev, hrx_pos⟩ := hfolR lo' hi' hcrit_le hhi' hlt' hdisjR
                have hstep : ∀ r, lo' < r → r < hi' →
                    (ParamProg.cmp crit lt eq gt).eval r = gt.eval r ∧
                    (ParamProg.cmp crit lt eq gt).runCost r = gt.runCost r + 1 := by
                  intro r hr1 _
                  have hnotlt : ¬ (r < crit) := by linarith
                  have hne : r ≠ crit := by linarith
                  simp only [ParamProg.eval, ParamProg.runCost, hnotlt, hne, ↓reduceIte]
                  exact ⟨trivial, trivial⟩
                refine ⟨pl, dl, ?_, hpc, fun r hr1 hr2 => ?_, fun hpos => ?_⟩
                · simp only [followTree, hhi'_le, ↓reduceIte]; exact hfl
                · rcases hev r hr1 hr2 with ⟨he, hc⟩
                  rcases hstep r hr1 hr2 with ⟨he2, hc2⟩
                  exact ⟨he.trans he2.symm, by omega⟩
                · rcases hrx_pos hpos with hdl | ⟨b, hb⟩
                  · exact Or.inl hdl
                  · exact Or.inr ⟨b, fun r hr1 hr2 => (hstep r hr1 hr2).1.trans (hb r hr1 hr2)⟩
    · have hdY : d = Y := by omega
      have hexp : expandTree Y remX lo hi (.cmp crit lt eq gt) d =
          (.incompleteLeaf (.cmp crit lt eq gt) d, remX, ∅, 0) := by
        simp only [expandTree, hltY, ↓reduceIte]
      rw [hexp]
      refine ⟨le_rfl, by simp, by simp, ?_, ?_⟩
      · simp only [Nat.sub_self, mul_zero, zero_add, one_mul]; omega
      · intro lo' hi' _ _ _ _
        exact ⟨.cmp crit lt eq gt, d, rfl, ⟨hcrit, hlt_c, heq_c, hgt_c⟩,
          fun _ _ _ => ⟨rfl, rfl⟩, fun _ => Or.inl hdY⟩

/-- Outcome of binary search over the sorted critical values collected in one bifurcation phase. -/
inductive PhaseOutcome where
  /-- Binary search + left-limit test identified `r* = c` exactly. -/
  | found (c : ℝ)
  /-- `r*` lies strictly inside the narrowed open interval `(lo', hi')`. -/
  | narrow (lo' hi' : ℝ)

/-- Binary search helper on an already-sorted list `sorted : List ℝ` using
`Cslib.Algorithms.Lean.lowerBound` (`main.tex:434-439`). -/
noncomputable def resolveSorted (p₀ : ParamProg Bool) (lo hi : ℝ)
    (sorted : List ℝ) : PhaseOutcome :=
  let t : ℕ → Bool := fun idx =>
    if h : idx < sorted.length then !(p₀.eval sorted[idx]) else false
  let j := Cslib.Algorithms.Lean.lowerBound t 0 sorted.length
  if hj : j < sorted.length then
    if !(p₀.evalLeftLim sorted[j]) then
      .found sorted[j]
    else
      let lo' := if hj0 : 0 < j then sorted[j - 1]'(by omega) else lo
      .narrow lo' sorted[j]
  else
    let lo' := if hj0 : 0 < j then sorted[j - 1]'(by
      have hle := (Cslib.Algorithms.Lean.lowerBound_bounds t 0 sorted.length).2
      simp only [Nat.zero_le, max_eq_right] at hle
      omega) else lo
    .narrow lo' hi

/-- Resolve all critical values `cs` collected in a phase by binary search guided by `p₀.eval` plus
one left-limit test `p₀.evalLeftLim`, returning `(outcome, binarySearchCost)`. -/
noncomputable def resolvePhaseCrits (p₀ : ParamProg Bool) (D : ℕ) (lo hi : ℝ)
    (cs : Finset ℝ) : PhaseOutcome × ℕ := by
  classical
  exact (resolveSorted p₀ lo hi (cs.sort (· ≤ ·)), (Nat.log 2 cs.card + 2) * D)

private theorem resolveSorted_spec {Crit : Finset ℝ} {p₀ : ParamProg Bool} {rStar : ℝ}
    (hp₀ : p₀.AllCritsIn Crit) (hdec : ∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r)
    {lo hi : ℝ} (hlo : lo < rStar) (hhi : rStar < hi)
    (sorted : List ℝ) (hpair : sorted.Pairwise (· ≤ ·))
    (hbounds : ∀ c ∈ sorted, lo < c ∧ c < hi) :
    match resolveSorted p₀ lo hi sorted with
    | .found c => c = rStar
    | .narrow lo' hi' =>
      lo ≤ lo' ∧ lo' < rStar ∧ rStar < hi' ∧ hi' ≤ hi ∧ ∀ c ∈ sorted, c ≤ lo' ∨ hi' ≤ c := by
  have hsorted_mono : ∀ i₁ i₂ (h₁ : i₁ < sorted.length) (h₂ : i₂ < sorted.length),
      i₁ ≤ i₂ → sorted[i₁] ≤ sorted[i₂] := by
    intro i₁ i₂ h₁ h₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i₁ i₂ h₁ h₂ hlt
  let t : ℕ → Bool := fun idx =>
    if h : idx < sorted.length then !(p₀.eval sorted[idx]) else false
  have ht_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < sorted.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < sorted.length := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', hm, ↓reduceDIte, Bool.not_eq_true'] at htm' ⊢
    have hnotle : ¬ (rStar ≤ sorted[m']) := fun h => by
      have := (hdec sorted[m']).mpr h; rw [htm'] at this; cases this
    have hle_s : sorted[m] ≤ sorted[m'] := hsorted_mono m m' hm hm' hmm'
    by_contra htrue
    have heq : p₀.eval sorted[m] = true := Bool.eq_true_of_not_eq_false htrue
    exact hnotle (((hdec sorted[m]).mp heq).trans hle_s)
  have hlb := Cslib.Algorithms.Lean.lowerBound_spec t ht_mono
  set j := Cslib.Algorithms.Lean.lowerBound t 0 sorted.length
  have hj_le : j ≤ sorted.length := by simpa using hlb.2.1
  have hj_lt : ∀ i (hi_lt : i < sorted.length), i < j → sorted[i] < rStar := by
    intro i hi_lt hij
    have hti := hlb.2.2.1 i (Nat.zero_le i) hij
    simp only [t, hi_lt, ↓reduceDIte, Bool.not_eq_true'] at hti
    by_contra hge
    have := (hdec sorted[i]).mpr (not_lt.mp hge)
    rw [hti] at this; cases this
  have hj_ge : ∀ (hj_lt' : j < sorted.length), rStar ≤ sorted[j] := by
    intro hj_lt'
    have htj := hlb.2.2.2 j le_rfl hj_lt'
    simp only [t, hj_lt', ↓reduceDIte, Bool.not_eq_false'] at htj
    exact (hdec sorted[j]).mp htj
  have hleft_iff : ∀ c, p₀.evalLeftLim c = true ↔ rStar < c :=
    ParamProg.evalLeftLim_eq_true_iff hp₀ hdec
  unfold resolveSorted
  change match (if hj : j < sorted.length then
      if !(p₀.evalLeftLim sorted[j]) then PhaseOutcome.found sorted[j]
      else PhaseOutcome.narrow (if hj0 : 0 < j then sorted[j - 1]'(by omega) else lo) sorted[j]
    else PhaseOutcome.narrow (if hj0 : 0 < j then sorted[j - 1]'(by omega) else lo) hi) with
    | .found c => c = rStar
    | .narrow lo' hi' =>
      lo ≤ lo' ∧ lo' < rStar ∧ rStar < hi' ∧ hi' ≤ hi ∧ ∀ c ∈ sorted, c ≤ lo' ∨ hi' ≤ c
  by_cases hj : j < sorted.length
  · simp only [hj, ↓reduceDIte]
    by_cases hlim : p₀.evalLeftLim sorted[j] = true
    · simp only [hlim, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrStar_lt_j : rStar < sorted[j] := (hleft_iff sorted[j]).mp hlim
      have hj_hi : sorted[j] ≤ hi := (hbounds _ (List.getElem_mem hj)).2.le
      by_cases hj0 : 0 < j
      · simp only [hj0, ↓reduceDIte]
        have hjm1_lt : j - 1 < sorted.length := by omega
        have hlo_le : lo ≤ sorted[j - 1] := (hbounds _ (List.getElem_mem hjm1_lt)).1.le
        have hjm1_rStar : sorted[j - 1] < rStar := hj_lt (j - 1) hjm1_lt (by omega)
        refine ⟨hlo_le, hjm1_rStar, hrStar_lt_j, hj_hi, fun c hc => ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
        by_cases hidx_lt : idx < j
        · exact Or.inl (hsorted_mono idx (j - 1) hidx hjm1_lt (by omega))
        · exact Or.inr (hsorted_mono j idx hj hidx (by omega))
      · simp only [hj0, ↓reduceDIte]
        refine ⟨le_rfl, hlo, hrStar_lt_j, hj_hi, fun c hc => ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
        exact Or.inr (hsorted_mono j idx hj hidx (by omega))
    · have hlimf : p₀.evalLeftLim sorted[j] = false := Bool.eq_false_iff.mpr hlim
      simp only [hlimf, Bool.not_false, ↓reduceIte]
      have h1 : rStar ≤ sorted[j] := hj_ge hj
      have h2 : ¬ (rStar < sorted[j]) := fun hlt => hlim ((hleft_iff sorted[j]).mpr hlt)
      linarith
  · simp only [hj, ↓reduceDIte]
    by_cases hj0 : 0 < j
    · simp only [hj0, ↓reduceDIte]
      have hjm1_lt : j - 1 < sorted.length := by omega
      have hlo_le : lo ≤ sorted[j - 1] := (hbounds _ (List.getElem_mem hjm1_lt)).1.le
      have hjm1_rStar : sorted[j - 1] < rStar := hj_lt (j - 1) hjm1_lt (by omega)
      refine ⟨hlo_le, hjm1_rStar, hhi, le_rfl, fun c hc => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      exact Or.inl (hsorted_mono idx (j - 1) hidx hjm1_lt (by omega))
    · simp only [hj0, ↓reduceDIte]
      refine ⟨le_rfl, hlo, hhi, le_rfl, fun c hc => ?_⟩
      have hlen0 : sorted.length = 0 := by omega
      rw [List.eq_nil_of_length_eq_zero hlen0] at hc
      cases hc

/-- Correctness of `resolvePhaseCrits`. -/
theorem resolvePhaseCrits_spec {Crit : Finset ℝ} {p₀ : ParamProg Bool} {rStar : ℝ} (D : ℕ)
    (hp₀ : p₀.AllCritsIn Crit) (hdec : ∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r)
    {lo hi : ℝ} (hlo : lo < rStar) (hhi : rStar < hi)
    (cs : Finset ℝ) (hcs : ∀ c ∈ cs, lo < c ∧ c < hi) :
    let res := resolvePhaseCrits p₀ D lo hi cs
    res.2 = (Nat.log 2 cs.card + 2) * D ∧
    match res.1 with
    | .found c => c = rStar
    | .narrow lo' hi' =>
      lo ≤ lo' ∧ lo' < rStar ∧ rStar < hi' ∧ hi' ≤ hi ∧ ∀ c ∈ cs, c ≤ lo' ∨ hi' ≤ c := by
  classical
  have hspec := resolveSorted_spec hp₀ hdec hlo hhi (cs.sort (· ≤ ·))
    (Finset.pairwise_sort cs (· ≤ ·))
    (fun c hc => hcs c ((Finset.mem_sort (· ≤ ·)).mp hc))
  refine ⟨rfl, ?_⟩
  simp only [resolvePhaseCrits]
  cases h : resolveSorted p₀ lo hi (cs.sort (· ≤ ·)) with
  | found c =>
    rw [h] at hspec; exact hspec
  | narrow lo' hi' =>
    rw [h] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      fun c hc => hspec.2.2.2.2 c ((Finset.mem_sort (· ≤ ·)).mpr hc)⟩

/-- Main phase loop of the bifurcation procedure (`main.tex:401-494`): executes up to `fuel` phases
with thresholds `(X, Y)` and decision-procedure cost `D`, returning `(r*, totalWork)`. -/
noncomputable def bifurcateLoop (p₀ : ParamProg Bool) (X Y D : ℕ) :
    ℕ → ℝ → ℝ → ParamProg Bool → ℝ × ℕ
  | 0, lo, _, _ => (lo, 0)
  | fuel + 1, lo, hi, p =>
    let (p_root, c₀) := advanceRoot lo hi p
    let (tree, _, cs, w) := expandTree Y X lo hi p_root 0
    let (outcome, bsCost) := resolvePhaseCrits p₀ D lo hi cs
    let phaseCost := 2 * (c₀ + w) + bsCost
    match outcome with
    | .found c => (c, phaseCost)
    | .narrow lo' hi' =>
      match followTree lo' hi' tree with
      | some (p_next, _) =>
        let (ans, restCost) := bifurcateLoop p₀ X Y D fuel lo' hi' p_next
        (ans, phaseCost + restCost)
      | none => (lo', phaseCost)

/-- Core phase-induction theorem for `bifurcateLoop`: returns the exact optimal threshold `rStar`,
with total cost bounded by
`2 * p.runCost rStar + (remCrit / X + p.runCost rStar / Y + 1) * unitPhase`. -/
theorem bifurcateLoop_spec {Crit : Finset ℝ} (p₀ : ParamProg Bool) {rStar : ℝ}
    (X Y D : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hp₀ : p₀.AllCritsIn Crit) (hdec : ∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r) :
    ∀ (fuel : ℕ) (lo hi : ℝ) (p : ParamProg Bool),
      p.AllCritsIn Crit →
      lo < rStar → rStar < hi →
      (∀ r, lo < r → r < hi → p.eval r = p₀.eval r) →
      (Crit.filter (fun c => lo < c ∧ c < hi)).card / X + p.runCost rStar / Y + 1 ≤ fuel →
      let res := bifurcateLoop p₀ X Y D fuel lo hi p
      res.1 = rStar ∧
      res.2 ≤ 2 * p.runCost rStar +
        ((Crit.filter (fun c => lo < c ∧ c < hi)).card / X + p.runCost rStar / Y + 1) *
          (2 * (2 * X + 1) * Y + (Nat.log 2 X + 2) * D) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ hfuel
    exact absurd hfuel (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro lo hi p hp hlo hhi hagree hfuel
    classical
    set unitPhase := 2 * (2 * X + 1) * Y + (Nat.log 2 X + 2) * D
    set remCrit := (Crit.filter (fun c => lo < c ∧ c < hi)).card
    have hadv := advanceRoot_spec (Crit := Crit) (lo := lo) (hi := hi) p hp
    rcases hadv_eq : advanceRoot lo hi p with ⟨p_root, c₀⟩
    simp only [hadv_eq] at hadv
    rcases hadv with ⟨hp_root, hadv_eval⟩
    rcases hadv_eval rStar hlo hhi with ⟨_, hroot_cost⟩
    have hexp := expandTree_spec (Crit := Crit) Y p_root X lo hi 0 hp_root (Nat.zero_le Y)
    rcases hexp_eq : expandTree Y X lo hi p_root 0 with ⟨tree, rx, cs, w⟩
    simp only [hexp_eq] at hexp
    rcases hexp with ⟨hrx_le, hcs_sub, hcs_card, hw_le, hfol⟩
    have hcs_bounds : ∀ c ∈ cs, lo < c ∧ c < hi := fun c hc => (hcs_sub c hc).2
    have hrres := resolvePhaseCrits_spec D hp₀ hdec hlo hhi cs hcs_bounds
    rcases hres_eq : resolvePhaseCrits p₀ D lo hi cs with ⟨outcome, bsCost⟩
    simp only [hres_eq] at hrres
    rcases hrres with ⟨hbs_cost, hout⟩
    have hcs_le_X : cs.card ≤ X := by omega
    have hlog_le : Nat.log 2 cs.card ≤ Nat.log 2 X := Nat.log_mono_right hcs_le_X
    have hw_bound : w ≤ (2 * X + 1) * Y := by
      have h1 : 2 * (X - rx) + 1 ≤ 2 * X + 1 := by omega
      exact (Nat.le_add_right w 0).trans (hw_le.trans (Nat.mul_le_mul_right Y h1))
    have hphase_bound : 2 * (c₀ + w) + bsCost ≤ 2 * c₀ + unitPhase := by
      have h1 : bsCost ≤ (Nat.log 2 X + 2) * D := by
        rw [hbs_cost]
        exact Nat.mul_le_mul_right D (Nat.add_le_add_right hlog_le 2)
      have h2 : 2 * w ≤ 2 * (2 * X + 1) * Y := by
        calc 2 * w ≤ 2 * ((2 * X + 1) * Y) := Nat.mul_le_mul_left 2 hw_bound
          _ = 2 * (2 * X + 1) * Y := by ring
      simp only [unitPhase]
      omega
    cases outcome with
    | found c =>
      have hloop : bifurcateLoop p₀ X Y D (fuel + 1) lo hi p = (c, 2 * (c₀ + w) + bsCost) := by
        simp only [bifurcateLoop, hadv_eq, hexp_eq, hres_eq]
      rw [hloop]
      refine ⟨hout, ?_⟩
      have hge1 : 1 ≤ remCrit / X + p.runCost rStar / Y + 1 := Nat.le_add_left _ _
      have hmul : unitPhase ≤ (remCrit / X + p.runCost rStar / Y + 1) * unitPhase :=
        Nat.le_mul_of_pos_left unitPhase hge1
      omega
    | narrow lo' hi' =>
      rcases hout with ⟨hlo_le, hlo'_r, hr_hi', hhi'_le, hdisj⟩
      obtain ⟨p_next, d_leaf, hfl, hp_next, hev_leaf, hrx_pos⟩ :=
        hfol lo' hi' hlo_le hhi'_le (lt_trans hlo'_r hr_hi') hdisj
      have hloop : bifurcateLoop p₀ X Y D (fuel + 1) lo hi p =
          ((bifurcateLoop p₀ X Y D fuel lo' hi' p_next).1,
           (2 * (c₀ + w) + bsCost) + (bifurcateLoop p₀ X Y D fuel lo' hi' p_next).2) := by
        simp only [bifurcateLoop, hadv_eq, hexp_eq, hres_eq, hfl]
      rw [hloop]
      have hagree' : ∀ r, lo' < r → r < hi' → p_next.eval r = p₀.eval r := by
        intro r hr1 hr2
        have hr_lo : lo < r := lt_of_le_of_lt hlo_le hr1
        have hr_hi : r < hi := lt_of_lt_of_le hr2 hhi'_le
        rw [(hev_leaf r hr1 hr2).1, (hadv_eval r hr_lo hr_hi).1, hagree r hr_lo hr_hi]
      rcases hev_leaf rStar hlo'_r hr_hi' with ⟨_, hleaf_cost⟩
      have hwork_eq : p_next.runCost rStar + d_leaf + c₀ = p.runCost rStar := by omega
      set remCrit' := (Crit.filter (fun c => lo' < c ∧ c < hi')).card
      have hsub_crit : Crit.filter (fun c => lo' < c ∧ c < hi') ⊆
          Crit.filter (fun c => lo < c ∧ c < hi) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcC, hc1, hc2⟩
        exact Finset.mem_filter.mpr ⟨hcC, lt_of_le_of_lt hlo_le hc1, lt_of_lt_of_le hc2 hhi'_le⟩
      have hcrit_le : remCrit' ≤ remCrit := Finset.card_le_card hsub_crit
      have hdrop : remCrit' / X + p_next.runCost rStar / Y + 1 ≤
          remCrit / X + p.runCost rStar / Y := by
        by_cases hrx0 : rx = 0
        · have hcs_in : cs ⊆ Crit.filter (fun c => lo < c ∧ c < hi) := by
            intro c hc
            rcases hcs_sub c hc with ⟨hcC, hc1, hc2⟩
            exact Finset.mem_filter.mpr ⟨hcC, hc1, hc2⟩
          have hcs_disj : Disjoint cs (Crit.filter (fun c => lo' < c ∧ c < hi')) := by
            refine Finset.disjoint_left.mpr fun c hc1 hc2 => ?_
            rcases Finset.mem_filter.mp hc2 with ⟨_, hlt1, hlt2⟩
            rcases hdisj c hc1 with hle1 | hle2 <;> linarith
          have hunion_sub : cs ∪ Crit.filter (fun c => lo' < c ∧ c < hi') ⊆
              Crit.filter (fun c => lo < c ∧ c < hi) :=
            Finset.union_subset hcs_in hsub_crit
          have hcard_drop : X + remCrit' ≤ remCrit := by
            have h1 := Finset.card_le_card hunion_sub
            rw [Finset.card_union_of_disjoint hcs_disj, hcs_card, hrx0, Nat.sub_zero] at h1
            exact h1
          have hdiv_crit : remCrit' / X + 1 ≤ remCrit / X := by
            have h1 : (remCrit' + X) / X ≤ remCrit / X := Nat.div_le_div_right (by omega)
            rwa [Nat.add_div_right _ (by omega : 0 < X)] at h1
          have hdiv_work : p_next.runCost rStar / Y ≤ p.runCost rStar / Y :=
            Nat.div_le_div_right (by omega)
          omega
        · have hrx_gt : 0 < rx := Nat.pos_of_ne_zero hrx0
          have hnot_const : ¬ ∃ b, ∀ r, lo' < r → r < hi' → p_root.eval r = b := by
            rintro ⟨b, hb⟩
            have h1 : p_root.eval ((lo' + rStar) / 2) = b := hb _ (by linarith) (by linarith)
            have h2 : p_root.eval ((rStar + hi') / 2) = b := hb _ (by linarith) (by linarith)
            have he1 : p_root.eval ((lo' + rStar) / 2) = false := by
              rw [(hadv_eval _ (by linarith) (by linarith)).1, hagree _ (by linarith) (by linarith)]
              cases hv : p₀.eval ((lo' + rStar) / 2)
              · rfl
              · linarith [(hdec _).mp hv]
            have he2 : p_root.eval ((rStar + hi') / 2) = true := by
              rw [(hadv_eval _ (by linarith) (by linarith)).1, hagree _ (by linarith) (by linarith)]
              exact (hdec _).mpr (by linarith)
            rw [he1] at h1; rw [he2] at h2
            rw [← h1] at h2; cases h2
          have hd_eq_Y : d_leaf = Y := (hrx_pos hrx_gt).resolve_right hnot_const
          have hdiv_work : p_next.runCost rStar / Y + 1 ≤ p.runCost rStar / Y := by
            have h1 : (p_next.runCost rStar + Y) / Y ≤ p.runCost rStar / Y :=
              Nat.div_le_div_right (by omega)
            rwa [Nat.add_div_right _ (by omega : 0 < Y)] at h1
          have hdiv_crit : remCrit' / X ≤ remCrit / X := Nat.div_le_div_right hcrit_le
          omega
      have hfuel' : remCrit' / X + p_next.runCost rStar / Y + 1 ≤ fuel := by omega
      have hih := ih lo' hi' p_next hp_next hlo'_r hr_hi' hagree' hfuel'
      rcases hih with ⟨hans, hrest_cost⟩
      refine ⟨hans, ?_⟩
      have hmul_drop : (remCrit' / X + p_next.runCost rStar / Y + 1) * unitPhase + unitPhase ≤
          (remCrit / X + p.runCost rStar / Y + 1) * unitPhase := by
        have h1 : (remCrit' / X + p_next.runCost rStar / Y + 1) + 1 ≤
            remCrit / X + p.runCost rStar / Y + 1 := by omega
        calc (remCrit' / X + p_next.runCost rStar / Y + 1) * unitPhase + unitPhase
            = ((remCrit' / X + p_next.runCost rStar / Y + 1) + 1) * unitPhase := by ring
          _ ≤ (remCrit / X + p.runCost rStar / Y + 1) * unitPhase :=
              Nat.mul_le_mul_right unitPhase h1
      change (2 * (c₀ + w) + bsCost) + (bifurcateLoop p₀ X Y D fuel lo' hi' p_next).2 ≤
        2 * p.runCost rStar + (remCrit / X + p.runCost rStar / Y + 1) * unitPhase
      change (bifurcateLoop p₀ X Y D fuel lo' hi' p_next).2 ≤
        2 * p_next.runCost rStar +
          (remCrit' / X + p_next.runCost rStar / Y + 1) * unitPhase at hrest_cost
      omega

/-- Balanced parameter selection `X(n, L)` for the bifurcation procedure (`main.tex:495-504`). -/
def bifParamX (n L : ℕ) : ℕ :=
  max 1 (Nat.sqrt (L * (Nat.log 2 n + 1)))

/-- Balanced path-work threshold `Y(n, L, D)` for the bifurcation procedure (`main.tex:495-504`). -/
def bifParamY (n L D : ℕ) : ℕ :=
  max 1 (D * (Nat.log 2 n + 1) / bifParamX n L)

/-- Full balanced bifurcation search (`main.tex:396-505`): given `n`, critical-value budget `L`,
decision cost bound `D`, bracket `(lo, hi)`, and parametric decision program `p₀`, runs
`bifurcateLoop` with the balanced parameters `(bifParamX n L, bifParamY n L D)`. -/
noncomputable def runBifurcation (n L D : ℕ) (lo hi : ℝ) (p₀ : ParamProg Bool) : ℝ × ℕ :=
  let X := bifParamX n L
  let Y := bifParamY n L D
  bifurcateLoop p₀ X Y D (L / X + D / Y + 2) lo hi p₀

/-- Exact correctness and `O(D · (√(L · (log₂ n + 1)) + log₂ n + 1))` cost bound for
`runBifurcation` (`main.tex:466-505`). -/
theorem runBifurcation_spec {Crit : Finset ℝ} {p₀ : ParamProg Bool} {rStar : ℝ}
    {n L D : ℕ} (hn : 2 ≤ n) (hL_le : L ≤ n ^ 2) (hn_le_D : n ≤ D)
    (hp₀ : p₀.AllCritsIn Crit) (hcost : p₀.maxCost ≤ D)
    (hdec : ∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r)
    {lo hi : ℝ} (hlo : lo < rStar) (hhi : rStar < hi)
    (hcrit_le : (Crit.filter (fun c => lo < c ∧ c < hi)).card ≤ L) :
    let res := runBifurcation n L D lo hi p₀
    res.1 = rStar ∧
    res.2 ≤ 200 * D * (Nat.sqrt (L * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) := by
  set S := Nat.log 2 n + 1
  set X := bifParamX n L
  set Y := bifParamY n L D
  have hX_pos : 1 ≤ X := le_max_left _ _
  have hY_pos : 1 ≤ Y := le_max_left _ _
  have hS_ge2 : 2 ≤ S := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    omega
  have hD_pos : 1 ≤ D := by omega
  have hrc : p₀.runCost rStar ≤ D := (ParamProg.runCost_le_maxCost p₀ rStar).trans hcost
  have hloop := bifurcateLoop_spec p₀ X Y D hX_pos hY_pos hp₀ hdec
    (L / X + D / Y + 2) lo hi p₀ hp₀ hlo hhi (fun _ _ _ => rfl)
    (by
      have h1 : (Crit.filter (fun c => lo < c ∧ c < hi)).card / X ≤ L / X :=
        Nat.div_le_div_right hcrit_le
      have h2 : p₀.runCost rStar / Y ≤ D / Y := Nat.div_le_div_right hrc
      omega)
  rcases hloop with ⟨hans, hbound⟩
  refine ⟨hans, ?_⟩
  have hX_le_DS : X ≤ D * S := by
    refine max_le (by nlinarith) ?_
    have hsq : L * S ≤ (D * S) * (D * S) := by
      have hLD : L ≤ D ^ 2 := hL_le.trans (Nat.pow_le_pow_left hn_le_D 2)
      have hS1 : S ≤ S * S := by nlinarith
      calc L * S ≤ D ^ 2 * S := Nat.mul_le_mul_right S hLD
        _ ≤ D ^ 2 * (S * S) := Nat.mul_le_mul_left _ hS1
        _ = (D * S) * (D * S) := by ring
    exact (Nat.sqrt_le_sqrt hsq).trans (by rw [Nat.sqrt_eq])
  have hlogX : Nat.log 2 X + 2 ≤ 4 * S := by
    have hS_le_n : S ≤ n := by
      have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      omega
    have hX_le_nsq : X ≤ n ^ 2 := by
      refine max_le (by nlinarith) ?_
      have h1 : L * S ≤ (n ^ 2) * (n ^ 2) := by
        calc L * S ≤ n ^ 2 * n := Nat.mul_le_mul hL_le hS_le_n
          _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) n)
      exact (Nat.sqrt_le_sqrt h1).trans (by rw [Nat.sqrt_eq])
    have hpow_n : n ^ 2 < 2 ^ (2 * S) := by
      have hn_lt : n < 2 ^ S := Nat.lt_pow_succ_log_self (by norm_num) n
      calc n ^ 2 < (2 ^ S) ^ 2 := Nat.pow_lt_pow_left hn_lt (by norm_num)
        _ = 2 ^ (2 * S) := by rw [← pow_mul, mul_comm]
    have hlog_lt : Nat.log 2 X < 2 * S :=
      Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hX_le_nsq hpow_n)
    omega
  have hXY_le : X * Y ≤ 2 * D * S := by
    have hdiv_le : X * (D * S / X) ≤ D * S := Nat.mul_div_le (D * S) X
    by_cases h1 : 1 ≤ D * S / X
    · have hY_eq : Y = D * S / X := max_eq_right h1
      rw [hY_eq]
      calc X * (D * S / X) ≤ D * S := hdiv_le
        _ ≤ 2 * D * S := by nlinarith
    · have hY_eq : Y = 1 := by
        change max 1 (D * S / X) = 1
        exact max_eq_left (by omega)
      rw [hY_eq, mul_one]
      nlinarith [hX_le_DS]
  have hunit_le : 2 * (2 * X + 1) * Y + (Nat.log 2 X + 2) * D ≤ 16 * D * S := by
    have h1 : (2 * X + 1) * Y ≤ 3 * (X * Y) := by
      have : 2 * X + 1 ≤ 3 * X := by omega
      calc (2 * X + 1) * Y ≤ (3 * X) * Y := Nat.mul_le_mul_right Y this
        _ = 3 * (X * Y) := by ring
    have h2 : (Nat.log 2 X + 2) * D ≤ 4 * S * D := Nat.mul_le_mul_right D hlogX
    nlinarith
  have hLX_S : (L / X) * S ≤ 4 * X := by
    have hLS : L * S ≤ (X + 1) ^ 2 := by
      have h1 : L * S < (Nat.sqrt (L * S) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (L * S)
      have h2 : Nat.sqrt (L * S) ≤ X := le_max_right _ _
      exact (Nat.le_of_lt h1).trans (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) 2)
    have h4X : (X + 1) ^ 2 ≤ 4 * X * X := by nlinarith
    have hmul : (L / X) * S * X ≤ (4 * X) * X := by
      calc (L / X) * S * X = (L / X * X) * S := by ring
        _ ≤ L * S := Nat.mul_le_mul_right S (Nat.div_mul_le_self L X)
        _ ≤ 4 * X * X := hLS.trans h4X
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < X)
  have hDY_S : (D / Y) * S ≤ 2 * X := by
    have hDS : D * S ≤ 2 * X * Y := by
      have h1 : D * S < X * (D * S / X + 1) := by
        have := Nat.lt_div_mul_add (a := D * S) (b := X) (by omega)
        linarith
      have h2 : D * S / X ≤ Y := le_max_right _ _
      have h3 : D * S / X + 1 ≤ 2 * Y := by omega
      calc D * S ≤ X * (D * S / X + 1) := Nat.le_of_lt h1
        _ ≤ X * (2 * Y) := Nat.mul_le_mul_left X h3
        _ = 2 * X * Y := by ring
    have hmul : (D / Y) * S * Y ≤ (2 * X) * Y := by
      calc (D / Y) * S * Y = (D / Y * Y) * S := by ring
        _ ≤ D * S := Nat.mul_le_mul_right S (Nat.div_mul_le_self D Y)
        _ ≤ (2 * X) * Y := hDS
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < Y)
  have hX_le_sum : X ≤ Nat.sqrt (L * S) + 1 := by
    simp only [X, bifParamX]
    exact max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hphases : (Crit.filter (fun c => lo < c ∧ c < hi)).card / X + p₀.runCost rStar / Y + 1 ≤
      L / X + D / Y + 1 := by
    have h1 := Nat.div_le_div_right (c := X) hcrit_le
    have h2 := Nat.div_le_div_right (c := Y) hrc
    omega
  have htotal_step : ((L / X + D / Y + 1) * (16 * D * S)) ≤
      16 * D * (6 * (Nat.sqrt (L * S) + 1) + S) := by
    calc (L / X + D / Y + 1) * (16 * D * S)
        = 16 * D * ((L / X) * S + (D / Y) * S + S) := by ring
      _ ≤ 16 * D * (4 * X + 2 * X + S) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 * D * (6 * (Nat.sqrt (L * S) + 1) + S) :=
          Nat.mul_le_mul_left _ (by omega)
  have hfinal_alg : 2 * p₀.runCost rStar +
      ((Crit.filter (fun c => lo < c ∧ c < hi)).card / X + p₀.runCost rStar / Y + 1) *
        (2 * (2 * X + 1) * Y + (Nat.log 2 X + 2) * D) ≤
      200 * D * (Nat.sqrt (L * S) + S) := by
    have hmid := Nat.mul_le_mul hphases hunit_le
    calc 2 * p₀.runCost rStar +
          ((Crit.filter (fun c => lo < c ∧ c < hi)).card / X + p₀.runCost rStar / Y + 1) *
            (2 * (2 * X + 1) * Y + (Nat.log 2 X + 2) * D)
        ≤ 2 * D + (L / X + D / Y + 1) * (16 * D * S) := by omega
      _ ≤ 2 * D + 16 * D * (6 * (Nat.sqrt (L * S) + 1) + S) := Nat.add_le_add_left htotal_step _
      _ ≤ 200 * D * (Nat.sqrt (L * S) + S) := by nlinarith
  exact hbound.trans hfinal_alg

end Papers.arxiv_2307_14663
