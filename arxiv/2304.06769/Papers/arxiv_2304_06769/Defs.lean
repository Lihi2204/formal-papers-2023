module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality

/-!
# EV Charging Dynamics and Virtual-Battery Flexibility Polytopes

This module formalizes Section II-A and the individual virtual-battery model of Section II-B
(`Model.tex`) from `arXiv:2304.06769v1`:

1. **EV charging dynamics (Section II-A)**:
   - Discrete-time cumulative energy recurrence $x_i(t + 1) = x_i(t) + u_i(t)\delta$ with
     $x_i(0) = 0$ (`cumulEnergyRec`, `cumulEnergyProfile`).
   - Lower-triangular integration matrix $L \in \mathbb{R}^{T \times T}$ with $L_{t, s} = \delta$
     for $s \le t$ (`cumulEnergyMatrix`), the matrix identity $x_i = L u_i$
     (`cumulEnergyProfile_eq_mulVec`), and the explicit bidiagonal inverse $L^{-1}$ for
     $\delta \ne 0$ (`cumulEnergyInvMatrix`, `cumulEnergyMatrix_mul_inv`, `inv_cumulEnergyMatrix`).
2. **Virtual-battery constraint model (Section II-A / II-B)**:
   - Stacked virtual-battery constraint matrix
     $H := (L, -L, I_T, -I_T) \in \mathbb{R}^{4T \times T}$ (`batteryMatrix`), trivial recession
     cone $H u \le 0 \iff u = 0$ (`batteryMatrix_mulVec_le_zero_iff`), and stacked right-hand side
     vector
     $h_i := (\overline{x}_i, -\underline{x}_i, \overline{u}_i, -\underline{u}_i) \in
     \mathbb{R}^{4T}$ (`batteryRhs`).
   - Individual flexibility H-polytope $\mathbb{U}_i := \{u \in \mathbb{R}^T \mid H u \le h_i\}$
     (`flexibilityPolytope`) via canonical `Matrix.matrixPolyhedron`, characterization
     (`mem_flexibilityPolytope_batteryRhs_iff`), convexity, closedness, compactness, and
     boundedness (`convex_flexibilityPolytope`, `isCompact_flexibilityPolytope`).
   - Remark 1: sparse cumulative-energy representation
     $\mathbb{X}_i := L \mathbb{U}_i = \{x \in \mathbb{R}^T \mid H L^{-1} x \le h_i\}$
     (`energyFlexibilitySet`, `energyFlexibilitySet_eq_matrixPolyhedron`), explicit block form of
     $H L^{-1} = (I_T, -I_T, L^{-1}, -L^{-1})$, and strict nonzero-entry sparsity improvement over
     $H$ for $T \ge 3$ (`card_nonzero_batteryMatrix_mul_inv_lt`).

Standard Mathlib/PaperLib primitives (`Set.indicator`, `Matrix.fromBlocks`,
`Matrix.blockDiagRepeat`) are used directly for Section I-B notation rather than local aliases.

## Main declarations

- `Papers.arxiv_2304_06769.mem_finset_sum_set_iff`
- `Papers.arxiv_2304_06769.cumulEnergyRec`, `Papers.arxiv_2304_06769.cumulEnergyProfile`,
  `Papers.arxiv_2304_06769.cumulEnergyMatrix`,
  `Papers.arxiv_2304_06769.cumulEnergyProfile_eq_mulVec`,
  `Papers.arxiv_2304_06769.cumulEnergyInvMatrix`,
  `Papers.arxiv_2304_06769.cumulEnergyMatrix_mul_inv`,
  `Papers.arxiv_2304_06769.inv_cumulEnergyMatrix`
- `Papers.arxiv_2304_06769.batteryMatrix`, `Papers.arxiv_2304_06769.batteryRhs`,
  `Papers.arxiv_2304_06769.flexibilityPolytope`,
  `Papers.arxiv_2304_06769.mem_flexibilityPolytope_batteryRhs_iff`,
  `Papers.arxiv_2304_06769.isCompact_flexibilityPolytope`
- `Papers.arxiv_2304_06769.energyFlexibilitySet`,
  `Papers.arxiv_2304_06769.energyFlexibilitySet_eq_matrixPolyhedron`,
  `Papers.arxiv_2304_06769.card_nonzero_batteryMatrix_mul_inv_lt`

## Source correspondence

- `Introduction.tex`: Section I-B (Notation, lines 25–33).
- `Model.tex`: Section II, Eq. (1)
  (lines 10–17), Eq., and Remark 1.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

/-! ### 1. Finite Minkowski Sum Helper -/

section SumSet

/-- Membership in a finite Minkowski sum of sets in an additive commutative monoid. -/
theorem mem_finset_sum_set_iff {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (S : ι → Set E) (u : E) :
    u ∈ ∑ i ∈ s, S i ↔ ∃ f : ι → E, (∀ i ∈ s, f i ∈ S i) ∧ ∑ i ∈ s, f i = u := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simp [eq_comm]
  | @insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases (ih b).mp hb with ⟨g, hg, rfl⟩
      refine ⟨Function.update g i₀ a, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using ha
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ his)
          simpa [Function.update_of_ne hne] using hg i his
      · rw [Finset.sum_insert hi₀, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ his)
        exact Function.update_of_ne hne a g
    · rintro ⟨f, hf, rfl⟩
      rw [Finset.sum_insert hi₀]
      refine ⟨f i₀, hf i₀ (Finset.mem_insert_self i₀ s), ∑ i ∈ s, f i, ?_, rfl⟩
      exact (ih _).mpr ⟨f, fun i his ↦ hf i (Finset.mem_insert_of_mem his), rfl⟩

end SumSet

/-! ### 2. Section II-A: EV Charging Dynamics -/

section Dynamics

/-- Cumulative energy $x_i(t)$ at discrete time step `t : ℕ` evolving according to the difference
equation $x_i(t + 1) = x_i(t) + u_i(t)\delta$ with initial condition $x_i(0) = 0$. -/
def cumulEnergyRec (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => cumulEnergyRec δ u t + if h : t < T then u ⟨t, h⟩ * δ else 0

/-- Initial cumulative energy condition $x_i(0) = 0$. -/
@[simp, grind =]
lemma cumulEnergyRec_zero (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) :
    cumulEnergyRec δ u 0 = 0 := by
  rfl

/-- Difference equation $x_i(t + 1) = x_i(t) + u_i(t)\delta$ for
$t \in \mathcal{T} = \{0, \dots, T-1\}$. -/
@[simp, grind =]
lemma cumulEnergyRec_succ (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    cumulEnergyRec δ u (t.val + 1) = cumulEnergyRec δ u t.val + u t * δ := by
  simp [cumulEnergyRec, t.isLt]

/-- Closed-form sum for `cumulEnergyRec δ u n` over `Finset.range n`. -/
lemma cumulEnergyRec_eq_sum_range (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) (n : ℕ) :
    cumulEnergyRec δ u n =
      ∑ s ∈ Finset.range n, (if h : s < T then u ⟨s, h⟩ * δ else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- The cumulative energy profile $x_i = (x_i(1), \dots, x_i(T)) \in \mathbb{R}^T$ associated with
a charging profile $u_i = (u_i(0), \dots, u_i(T-1)) \in \mathbb{R}^T$. -/
def cumulEnergyProfile (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) : Fin T → ℝ :=
  fun t ↦ cumulEnergyRec δ u (t.val + 1)

/-- Definitional equality for `cumulEnergyProfile`. -/
lemma cumulEnergyProfile_def (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) :
    cumulEnergyProfile δ u = fun t ↦ cumulEnergyRec δ u (t.val + 1) := by
  rfl

@[simp, grind =]
lemma cumulEnergyProfile_apply (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    cumulEnergyProfile δ u t = cumulEnergyRec δ u (t.val + 1) := by
  rfl

/-- The $T \times T$ lower-triangular integration matrix $L \in \mathbb{R}^{T \times T}$ defined
by $L_{t, s} = \delta$ for $s \le t$ and $0$ for $t < s$. -/
def cumulEnergyMatrix (T : ℕ) (δ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun t s ↦ if s ≤ t then δ else 0

/-- Definitional equality for `cumulEnergyMatrix`. -/
lemma cumulEnergyMatrix_def (T : ℕ) (δ : ℝ) :
    cumulEnergyMatrix T δ = Matrix.of fun t s ↦ if s ≤ t then δ else 0 := by
  rfl

@[simp, grind =]
lemma cumulEnergyMatrix_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    cumulEnergyMatrix T δ t s = if s ≤ t then δ else 0 := by
  rfl

lemma cumulEnergyMatrix_apply_of_le {T : ℕ} (δ : ℝ) {t s : Fin T} (h : s ≤ t) :
    cumulEnergyMatrix T δ t s = δ := by
  simp [h]

lemma cumulEnergyMatrix_apply_of_lt {T : ℕ} (δ : ℝ) {t s : Fin T} (h : t < s) :
    cumulEnergyMatrix T δ t s = 0 := by
  simp [not_le_of_gt h]

/-- The cumulative energy profile satisfies the linear matrix relation $x_i = L u_i$. -/
theorem cumulEnergyProfile_eq_mulVec (δ : ℝ) {T : ℕ} (u : Fin T → ℝ) :
    cumulEnergyProfile δ u = cumulEnergyMatrix T δ *ᵥ u := by
  ext t
  rw [cumulEnergyProfile_apply, cumulEnergyRec_eq_sum_range]
  simp only [mulVec, dotProduct, cumulEnergyMatrix_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (s : ℕ) (hs : s ∈ Finset.range (t.val + 1)) ↦
    (⟨s, by
      have h1 : s < t.val + 1 := Finset.mem_range.mp hs
      omega⟩ : Fin T)) ?_ ?_ ?_ ?_
  · intro s hs
    have h1 : s < t.val + 1 := Finset.mem_range.mp hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro s₁ _ s₂ _ h
    exact congrArg Fin.val h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hs
    refine ⟨s.val, Finset.mem_range.mpr (by omega), rfl⟩
  · intro s hs
    have h1 : s < t.val + 1 := Finset.mem_range.mp hs
    have hsT : s < T := by omega
    simp [hsT, mul_comm]

/-- The sparse bidiagonal inverse matrix $L^{-1} \in \mathbb{R}^{T \times T}$ of
`cumulEnergyMatrix T δ`, with $\delta^{-1}$ on the main diagonal, $-\delta^{-1}$ on the first
subdiagonal, and $0$ elsewhere. -/
noncomputable def cumulEnergyInvMatrix (T : ℕ) (δ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun t s ↦
    if t.val = s.val then δ⁻¹ else if t.val = s.val + 1 then -δ⁻¹ else 0

/-- Definitional equality for `cumulEnergyInvMatrix`. -/
lemma cumulEnergyInvMatrix_def (T : ℕ) (δ : ℝ) :
    cumulEnergyInvMatrix T δ =
      Matrix.of fun t s ↦
        if t.val = s.val then δ⁻¹ else if t.val = s.val + 1 then -δ⁻¹ else 0 := by
  rfl

@[simp, grind =]
lemma cumulEnergyInvMatrix_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    cumulEnergyInvMatrix T δ t s =
      if t.val = s.val then δ⁻¹ else if t.val = s.val + 1 then -δ⁻¹ else 0 := by
  rfl

/-- Right-inverse identity $L L^{-1} = I_T$ for $\delta \ne 0$. -/
theorem cumulEnergyMatrix_mul_inv (T : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    cumulEnergyMatrix T δ * cumulEnergyInvMatrix T δ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, cumulEnergyMatrix_apply, cumulEnergyInvMatrix_apply,
    Matrix.one_apply]
  by_cases hij : j ≤ i
  · obtain rfl | hlt := eq_or_lt_of_le hij
    · rw [Finset.sum_eq_single j]
      · simp [hδ]
      · intro k _ hkj
        have hne : k.val ≠ j.val := Fin.val_ne_of_ne hkj
        by_cases hkj_le : k ≤ j
        · have hlt' : k.val < j.val := lt_of_le_of_ne hkj_le hne
          have hns : k.val ≠ j.val + 1 := by omega
          simp [hne, hns]
        · simp [hkj_le]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · have hj1 : j.val + 1 < T := by omega
      let jSucc : Fin T := ⟨j.val + 1, hj1⟩
      have hne_jj : j ≠ jSucc := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [jSucc] at hval
        omega
      rw [← Finset.sum_subset (s₁ := {j, jSucc}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_jj]
        have hj_le : j ≤ i := le_of_lt hlt
        have hjSucc_le : jSucc ≤ i := by
          rw [Fin.le_def]
          dsimp [jSucc]
          omega
        have hne_fin : i ≠ j := ne_of_gt hlt
        simp [jSucc, hj_le, hjSucc_le, hne_fin]
      · intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ j.val := Fin.val_ne_of_ne hk.1
        have h2 : k.val ≠ j.val + 1 := by
          intro h
          apply hk.2
          ext
          exact h
        simp [h1, h2]
  · have hji : i < j := lt_of_not_ge hij
    have hne_ij : i ≠ j := ne_of_lt hji
    simp only [hne_ij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k ≤ i
    · have hkj1 : k.val ≠ j.val := by omega
      have hkj2 : k.val ≠ j.val + 1 := by omega
      simp [hki, hkj1, hkj2]
    · simp [hki]

/-- Left-inverse identity $L^{-1} L = I_T$ for $\delta \ne 0$. -/
theorem cumulEnergyInvMatrix_mul (T : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    cumulEnergyInvMatrix T δ * cumulEnergyMatrix T δ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, cumulEnergyInvMatrix_apply, cumulEnergyMatrix_apply,
    Matrix.one_apply]
  by_cases hij : j ≤ i
  · obtain rfl | hlt := eq_or_lt_of_le hij
    · rw [Finset.sum_eq_single j]
      · simp [hδ]
      · intro k _ hkj
        by_cases hjk : j ≤ k
        · have hlt' : j.val < k.val := lt_of_le_of_ne hjk (Fin.val_ne_of_ne (Ne.symm hkj))
          have h1 : j.val ≠ k.val := by omega
          have h2 : j.val ≠ k.val + 1 := by omega
          simp [h1, h2]
        · simp [hjk]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · have hi_pos : 0 < i.val := by omega
      let iPred : Fin T := ⟨i.val - 1, by omega⟩
      have hne_ii : i ≠ iPred := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [iPred] at hval
        omega
      rw [← Finset.sum_subset (s₁ := {i, iPred}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_ii]
        have hj_le_i : j ≤ i := le_of_lt hlt
        have hj_le_pred : j ≤ iPred := by
          rw [Fin.le_def]
          dsimp [iPred]
          omega
        have hpred_val : i.val = iPred.val + 1 := by
          dsimp [iPred]
          omega
        have hne_ij : i ≠ j := ne_of_gt hlt
        simp [hj_le_i, hj_le_pred, hpred_val, hne_ij]
      · intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : i.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hk.1)
        have h2 : i.val ≠ k.val + 1 := by
          intro h
          apply hk.2
          ext
          dsimp [iPred]
          omega
        simp [h1, h2]
  · have hji : i < j := lt_of_not_ge hij
    have hne_ij : i ≠ j := ne_of_lt hji
    simp only [hne_ij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j ≤ k
    · have h1 : i.val ≠ k.val := by omega
      have h2 : i.val ≠ k.val + 1 := by omega
      simp [hjk, h1, h2]
    · simp [hjk]

/-- For $\delta \ne 0$, the cumulative energy matrix $L$ is invertible (`IsUnit`). -/
theorem isUnit_cumulEnergyMatrix (T : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsUnit (cumulEnergyMatrix T δ) :=
  ⟨⟨cumulEnergyMatrix T δ, cumulEnergyInvMatrix T δ,
    cumulEnergyMatrix_mul_inv T hδ, cumulEnergyInvMatrix_mul T hδ⟩, rfl⟩

/-- For $\delta \ne 0$, the matrix inverse $L^{-1}$ equals `cumulEnergyInvMatrix T δ`. -/
theorem inv_cumulEnergyMatrix (T : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    (cumulEnergyMatrix T δ)⁻¹ = cumulEnergyInvMatrix T δ :=
  Matrix.inv_eq_right_inv (cumulEnergyMatrix_mul_inv T hδ)

end Dynamics

/-! ### 3. Section II-B: Virtual-Battery Constraint Matrix and Individual Polytopes -/

section BatteryPolytope

/-- The virtual-battery constraint matrix $H := (L, -L, I_T, -I_T) \in \mathbb{R}^{4T \times T}$,
indexed by `Fin 4 × Fin T` (the four $T$-row blocks $L, -L, I_T, -I_T$) and `Fin T`. -/
def batteryMatrix (T : ℕ) (δ : ℝ) : Matrix (Fin 4 × Fin T) (Fin T) ℝ :=
  Matrix.of fun p s ↦
    match p.1 with
    | 0 => cumulEnergyMatrix T δ p.2 s
    | 1 => -cumulEnergyMatrix T δ p.2 s
    | 2 => (1 : Matrix (Fin T) (Fin T) ℝ) p.2 s
    | 3 => -(1 : Matrix (Fin T) (Fin T) ℝ) p.2 s

/-- Definitional equality for `batteryMatrix`. -/
lemma batteryMatrix_def (T : ℕ) (δ : ℝ) :
    batteryMatrix T δ =
      Matrix.of fun p s ↦
        match p.1 with
        | 0 => cumulEnergyMatrix T δ p.2 s
        | 1 => -cumulEnergyMatrix T δ p.2 s
        | 2 => (1 : Matrix (Fin T) (Fin T) ℝ) p.2 s
        | 3 => -(1 : Matrix (Fin T) (Fin T) ℝ) p.2 s := by
  rfl

@[simp, grind =]
lemma batteryMatrix_zero_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    batteryMatrix T δ (0, t) s = cumulEnergyMatrix T δ t s := by
  rfl

@[simp, grind =]
lemma batteryMatrix_one_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    batteryMatrix T δ (1, t) s = -cumulEnergyMatrix T δ t s := by
  rfl

@[simp, grind =]
lemma batteryMatrix_two_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    batteryMatrix T δ (2, t) s = (1 : Matrix (Fin T) (Fin T) ℝ) t s := by
  rfl

@[simp, grind =]
lemma batteryMatrix_three_apply (T : ℕ) (δ : ℝ) (t s : Fin T) :
    batteryMatrix T δ (3, t) s = -(1 : Matrix (Fin T) (Fin T) ℝ) t s := by
  rfl

@[simp, grind =]
lemma batteryMatrix_mulVec_zero (T : ℕ) (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (0, t) = (cumulEnergyMatrix T δ *ᵥ u) t := by
  rfl

@[simp, grind =]
lemma batteryMatrix_mulVec_one (T : ℕ) (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (1, t) = -(cumulEnergyMatrix T δ *ᵥ u) t := by
  simp [mulVec, dotProduct]

@[simp, grind =]
lemma batteryMatrix_mulVec_two (T : ℕ) (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (2, t) = u t := by
  have h : (batteryMatrix T δ *ᵥ u) (2, t) = ((1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ u) t := rfl
  rw [h, one_mulVec]

@[simp, grind =]
lemma batteryMatrix_mulVec_three (T : ℕ) (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (3, t) = -u t := by
  have h : (batteryMatrix T δ *ᵥ u) (3, t) = (-(1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ u) t := rfl
  rw [h, neg_mulVec, one_mulVec, Pi.neg_apply]

/-- The recession cone of `batteryMatrix T δ` is trivial: $H u \le 0$ holds if and only if
$u = 0$. -/
@[simp]
theorem batteryMatrix_mulVec_le_zero_iff {T : ℕ} (δ : ℝ) {u : Fin T → ℝ} :
    batteryMatrix T δ *ᵥ u ≤ 0 ↔ u = 0 := by
  constructor
  · intro h
    ext t
    have h2 : (batteryMatrix T δ *ᵥ u) (2, t) ≤ (0 : Fin 4 × Fin T → ℝ) (2, t) := h (2, t)
    have h3 : (batteryMatrix T δ *ᵥ u) (3, t) ≤ (0 : Fin 4 × Fin T → ℝ) (3, t) := h (3, t)
    simp only [batteryMatrix_mulVec_two, batteryMatrix_mulVec_three, Pi.zero_apply] at h2 h3 ⊢
    linarith
  · rintro rfl
    simp

/-- The stacked right-hand side vector
$h_i := (\overline{x}_i, -\underline{x}_i, \overline{u}_i, -\underline{u}_i) \in \mathbb{R}^{4T}$
encoding upper and lower cumulative energy and charging power limits. -/
def batteryRhs {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) : Fin 4 × Fin T → ℝ :=
  fun p ↦
    match p.1 with
    | 0 => xBar p.2
    | 1 => -xUnder p.2
    | 2 => uBar p.2
    | 3 => -uUnder p.2

/-- Definitional equality for `batteryRhs`. -/
lemma batteryRhs_def {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) :
    batteryRhs xBar xUnder uBar uUnder =
      fun p ↦
        match p.1 with
        | 0 => xBar p.2
        | 1 => -xUnder p.2
        | 2 => uBar p.2
        | 3 => -uUnder p.2 := by
  rfl

@[simp, grind =]
lemma batteryRhs_zero {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) (t : Fin T) :
    batteryRhs xBar xUnder uBar uUnder (0, t) = xBar t := by
  rfl

@[simp, grind =]
lemma batteryRhs_one {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) (t : Fin T) :
    batteryRhs xBar xUnder uBar uUnder (1, t) = -xUnder t := by
  rfl

@[simp, grind =]
lemma batteryRhs_two {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) (t : Fin T) :
    batteryRhs xBar xUnder uBar uUnder (2, t) = uBar t := by
  rfl

@[simp, grind =]
lemma batteryRhs_three {T : ℕ} (xBar xUnder uBar uUnder : Fin T → ℝ) (t : Fin T) :
    batteryRhs xBar xUnder uBar uUnder (3, t) = -uUnder t := by
  rfl

/-- A virtual-battery flexibility H-polytope
$\{u \in \mathbb{R}^T \mid H u \le h\}$ (modeling both individual flexibility sets
$\mathbb{U}_i = \{u \in \mathbb{R}^T \mid H u \le h_i\}$ in Eq. (2) and base sets
$\mathbb{B}_k = \{u \in \mathbb{R}^T \mid H u \le b_k\}$ in Section II-C). -/
def flexibilityPolytope {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) : Set (Fin T → ℝ) :=
  Matrix.matrixPolyhedron (batteryMatrix T δ) h

/-- Definitional equality for `flexibilityPolytope`. -/
lemma flexibilityPolytope_def {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    flexibilityPolytope δ h = Matrix.matrixPolyhedron (batteryMatrix T δ) h := by
  rfl

@[simp, grind =]
lemma mem_flexibilityPolytope_iff {T : ℕ} {δ : ℝ} {h : Fin 4 × Fin T → ℝ} {u : Fin T → ℝ} :
    u ∈ flexibilityPolytope δ h ↔ batteryMatrix T δ *ᵥ u ≤ h := by
  rfl

/-- Membership in `flexibilityPolytope δ (batteryRhs xBar xUnder uBar uUnder)` holds if and only
if the cumulative energy $L u$ lies between $\underline{x}$ and $\overline{x}$ and the charging
profile $u$ lies between $\underline{u}$ and $\overline{u}$. -/
theorem mem_flexibilityPolytope_batteryRhs_iff {T : ℕ} {δ : ℝ}
    {xBar xUnder uBar uUnder u : Fin T → ℝ} :
    u ∈ flexibilityPolytope δ (batteryRhs xBar xUnder uBar uUnder) ↔
      xUnder ≤ cumulEnergyMatrix T δ *ᵥ u ∧
      cumulEnergyMatrix T δ *ᵥ u ≤ xBar ∧
      uUnder ≤ u ∧
      u ≤ uBar := by
  rw [mem_flexibilityPolytope_iff]
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ h (0, t), fun t ↦ ?_, fun t ↦ ?_⟩
    · have h1 := h (1, t)
      simp only [batteryMatrix_mulVec_one, batteryRhs_one, neg_le_neg_iff] at h1
      exact h1
    · have h3 := h (3, t)
      simp only [batteryMatrix_mulVec_three, batteryRhs_three, neg_le_neg_iff] at h3
      exact h3
    · have h2 := h (2, t)
      simpa only [batteryMatrix_mulVec_two, batteryRhs_two] using h2
  · rintro ⟨hx1, hx2, hu1, hu2⟩ ⟨b, t⟩
    fin_cases b
    · exact hx2 t
    · simp only [Fin.mk_one, batteryMatrix_mulVec_one, batteryRhs_one, neg_le_neg_iff]
      exact hx1 t
    · simpa only [Fin.reduceFinMk, batteryMatrix_mulVec_two, batteryRhs_two] using hu2 t
    · simp only [Fin.reduceFinMk, batteryMatrix_mulVec_three, batteryRhs_three, neg_le_neg_iff]
      exact hu1 t

/-- Every virtual-battery flexibility set `flexibilityPolytope δ h` is convex. -/
theorem convex_flexibilityPolytope {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    Convex ℝ (flexibilityPolytope δ h) :=
  Matrix.convex_matrixPolyhedron (batteryMatrix T δ) h

/-- Every virtual-battery flexibility set `flexibilityPolytope δ h` is closed. -/
theorem isClosed_flexibilityPolytope {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    IsClosed (flexibilityPolytope δ h) :=
  Matrix.isClosed_matrixPolyhedron (batteryMatrix T δ) h

/-- Every virtual-battery flexibility set `flexibilityPolytope δ h` is compact in $\mathbb{R}^T$
because it is closed and contained in the compact box
$[-h(3, \cdot), h(2, \cdot)] \subseteq \mathbb{R}^T$. -/
theorem isCompact_flexibilityPolytope {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    IsCompact (flexibilityPolytope δ h) := by
  have hsub : flexibilityPolytope δ h ⊆ Set.Icc (fun t ↦ -h (3, t)) (fun t ↦ h (2, t)) := by
    intro u hu
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have h3 := hu (3, t)
      simp only [batteryMatrix_mulVec_three] at h3
      linarith
    · have h2 := hu (2, t)
      simpa only [batteryMatrix_mulVec_two] using h2
  exact isCompact_Icc.of_isClosed_subset (isClosed_flexibilityPolytope δ h) hsub

/-- Every virtual-battery flexibility set `flexibilityPolytope δ h` is bounded in
$\mathbb{R}^T$. -/
theorem isBounded_flexibilityPolytope {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    Bornology.IsBounded (flexibilityPolytope δ h) :=
  (isCompact_flexibilityPolytope δ h).isBounded

/-- **Remark 1 (`\label{rem:sparse}`, Alternative representation).** The cumulative-energy
flexibility set $\mathbb{X}_i := L \mathbb{U}_i$ associated with `flexibilityPolytope δ h`,
represented via `Matrix.affineMatrixPolyhedron`. -/
def energyFlexibilitySet {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) : Set (Fin T → ℝ) :=
  Matrix.affineMatrixPolyhedron (batteryMatrix T δ) h (cumulEnergyMatrix T δ) 0

/-- Definitional equality for `energyFlexibilitySet`. -/
lemma energyFlexibilitySet_def {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    energyFlexibilitySet δ h =
      Matrix.affineMatrixPolyhedron (batteryMatrix T δ) h (cumulEnergyMatrix T δ) 0 := by
  rfl

/-- Image characterization of `energyFlexibilitySet`: $\mathbb{X}_i = L \mathbb{U}_i$. -/
theorem energyFlexibilitySet_eq_image {T : ℕ} (δ : ℝ) (h : Fin 4 × Fin T → ℝ) :
    energyFlexibilitySet δ h = (cumulEnergyMatrix T δ).mulVec '' flexibilityPolytope δ h := by
  simp [energyFlexibilitySet_def, Matrix.affineMatrixPolyhedron_def, flexibilityPolytope_def]

/-- **Remark 1.** For $\delta \ne 0$, the cumulative-energy flexibility set
$\mathbb{X}_i = L \mathbb{U}_i$ coincides with the sparse H-polytope
$\{x \in \mathbb{R}^T \mid H L^{-1} x \le h_i\}$. -/
theorem energyFlexibilitySet_eq_matrixPolyhedron {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (h : Fin 4 × Fin T → ℝ) :
    energyFlexibilitySet δ h =
      Matrix.matrixPolyhedron (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) h := by
  ext x
  rw [energyFlexibilitySet_eq_image]
  simp only [mem_image, mem_flexibilityPolytope_iff, mem_matrixPolyhedron_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← mulVec_mulVec, inv_cumulEnergyMatrix T hδ,
      mulVec_mulVec u (cumulEnergyInvMatrix T δ) (cumulEnergyMatrix T δ),
      cumulEnergyInvMatrix_mul T hδ, one_mulVec]
    exact hu
  · intro hx
    refine ⟨(cumulEnergyMatrix T δ)⁻¹ *ᵥ x, ?_, ?_⟩
    · rwa [mulVec_mulVec]
    · rw [mulVec_mulVec x (cumulEnergyMatrix T δ) (cumulEnergyMatrix T δ)⁻¹,
        inv_cumulEnergyMatrix T hδ, cumulEnergyMatrix_mul_inv T hδ, one_mulVec]

/-- Explicit block-row characterization of the transformed constraint matrix $H L^{-1}$ in
Remark 1: $H L^{-1} = (I_T, -I_T, L^{-1}, -L^{-1})$ for $\delta \ne 0$. -/
theorem batteryMatrix_mul_inv_apply {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (p : Fin 4) (t s : Fin T) :
    (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) (p, t) s =
      match p with
      | 0 => (1 : Matrix (Fin T) (Fin T) ℝ) t s
      | 1 => -(1 : Matrix (Fin T) (Fin T) ℝ) t s
      | 2 => cumulEnergyInvMatrix T δ t s
      | 3 => -cumulEnergyInvMatrix T δ t s := by
  rw [inv_cumulEnergyMatrix T hδ]
  fin_cases p
  · change (cumulEnergyMatrix T δ * cumulEnergyInvMatrix T δ) t s =
      (1 : Matrix (Fin T) (Fin T) ℝ) t s
    rw [cumulEnergyMatrix_mul_inv T hδ]
  · change (∑ x : Fin T, -cumulEnergyMatrix T δ t x * cumulEnergyInvMatrix T δ x s) =
      -(1 : Matrix (Fin T) (Fin T) ℝ) t s
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply, cumulEnergyMatrix_mul_inv T hδ]
  · change ((1 : Matrix (Fin T) (Fin T) ℝ) * cumulEnergyInvMatrix T δ) t s =
      cumulEnergyInvMatrix T δ t s
    rw [Matrix.one_mul]
  · change (∑ x : Fin T,
      -(1 : Matrix (Fin T) (Fin T) ℝ) t x * cumulEnergyInvMatrix T δ x s) =
        -cumulEnergyInvMatrix T δ t s
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply, Matrix.one_mul]

/-- Nonzero-entry sparsity upper bound for $H L^{-1}$ (`\label{rem:sparse}`, line 36): for
$T \ge 1$ and $\delta \ne 0$, the matrix $H L^{-1}$ has at most $6T - 2$ nonzero entries. -/
theorem card_nonzero_batteryMatrix_mul_inv_le (T : ℕ) (hT : 1 ≤ T) {δ : ℝ} (hδ : δ ≠ 0) :
    (Finset.univ.filter fun e : (Fin 4 × Fin T) × Fin T ↦
      (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) e.1 e.2 ≠ 0).card ≤ 6 * T - 2 := by
  classical
  let S₀ : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((0, t), t)
  let S₁ : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((1, t), t)
  let S₂d : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((2, t), t)
  let S₃d : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((3, t), t)
  let S₂s : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin (T - 1))).image fun k ↦
      ((2, (⟨k.val + 1, by omega⟩ : Fin T)), (⟨k.val, by omega⟩ : Fin T))
  let S₃s : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin (T - 1))).image fun k ↦
      ((3, (⟨k.val + 1, by omega⟩ : Fin T)), (⟨k.val, by omega⟩ : Fin T))
  have hsub :
      Finset.univ.filter (fun e : (Fin 4 × Fin T) × Fin T ↦
        (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) e.1 e.2 ≠ 0) ⊆
        S₀ ∪ (S₁ ∪ (S₂d ∪ (S₃d ∪ (S₂s ∪ S₃s)))) := by
    intro ⟨⟨p, t⟩, s⟩ he
    have hne : (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) (p, t) s ≠ 0 :=
      (Finset.mem_filter.mp he).2
    rw [batteryMatrix_mul_inv_apply hδ] at hne
    fin_cases p
    · have hts : t = s := by
        by_contra h
        simp [h] at hne
      subst hts
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    · have hts : t = s := by
        by_contra h
        simp [h] at hne
      subst hts
      exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩))
    · simp only [cumulEnergyInvMatrix_apply] at hne
      by_cases h0 : t.val = s.val
      · have hts : t = s := Fin.ext h0
        subst hts
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)))
      · simp only [h0, ↓reduceIte] at hne
        have h1 : t.val = s.val + 1 := by
          by_contra h
          simp [h] at hne
        let k : Fin (T - 1) := ⟨s.val, by omega⟩
        have hk_eq :
            (((2 : Fin 4), (⟨k.val + 1, by omega⟩ : Fin T)), (⟨k.val, by omega⟩ : Fin T)) =
              ((2, t), s) := by
          ext <;> simp [k, h1]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk_eq⟩)))))
    · simp only [cumulEnergyInvMatrix_apply] at hne
      by_cases h0 : t.val = s.val
      · have hts : t = s := Fin.ext h0
        subst hts
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩))))
      · simp only [h0, ↓reduceIte] at hne
        have h1 : t.val = s.val + 1 := by
          by_contra h
          simp [h] at hne
        let k : Fin (T - 1) := ⟨s.val, by omega⟩
        have hk_eq :
            (((3 : Fin 4), (⟨k.val + 1, by omega⟩ : Fin T)), (⟨k.val, by omega⟩ : Fin T)) =
              ((3, t), s) := by
          ext <;> simp [k, h1]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk_eq⟩)))))
  have hcard :
      (S₀ ∪ (S₁ ∪ (S₂d ∪ (S₃d ∪ (S₂s ∪ S₃s))))).card ≤
        S₀.card + S₁.card + S₂d.card + S₃d.card + S₂s.card + S₃s.card := by
    have h1 := Finset.card_union_le S₀ (S₁ ∪ (S₂d ∪ (S₃d ∪ (S₂s ∪ S₃s))))
    have h2 := Finset.card_union_le S₁ (S₂d ∪ (S₃d ∪ (S₂s ∪ S₃s)))
    have h3 := Finset.card_union_le S₂d (S₃d ∪ (S₂s ∪ S₃s))
    have h4 := Finset.card_union_le S₃d (S₂s ∪ S₃s)
    have h5 := Finset.card_union_le S₂s S₃s
    omega
  have hS0 : S₀.card ≤ T := (Finset.card_image_le).trans (by simp)
  have hS1 : S₁.card ≤ T := (Finset.card_image_le).trans (by simp)
  have hS2d : S₂d.card ≤ T := (Finset.card_image_le).trans (by simp)
  have hS3d : S₃d.card ≤ T := (Finset.card_image_le).trans (by simp)
  have hS2s : S₂s.card ≤ T - 1 := (Finset.card_image_le).trans (by simp)
  have hS3s : S₃s.card ≤ T - 1 := (Finset.card_image_le).trans (by simp)
  have hle := (Finset.card_le_card hsub).trans hcard
  omega

/-- Exact nonzero-entry count of the virtual-battery constraint matrix $H$ for $\delta \ne 0$:
`batteryMatrix T δ` has $T^2 + 3T$ nonzero entries. -/
theorem card_nonzero_batteryMatrix_eq (T : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    (Finset.univ.filter fun e : (Fin 4 × Fin T) × Fin T ↦
      batteryMatrix T δ e.1 e.2 ≠ 0).card = T ^ 2 + 3 * T := by
  classical
  let Lset := Finset.univ.filter fun p : Fin T × Fin T ↦ p.2 ≤ p.1
  let Uset := Finset.univ.filter fun p : Fin T × Fin T ↦ p.1 < p.2
  have hLU_disj : Disjoint Lset Uset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Lset, Uset, Finset.mem_filter] at h1 h2
    exact absurd h1.2 (not_le_of_gt h2.2)
  have hLU_union : Lset ∪ Uset = Finset.univ := by
    ext p
    simp only [Lset, Uset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt p.2 p.1
  have hLU_sum : Lset.card + Uset.card = T * T := by
    rw [← Finset.card_union_of_disjoint hLU_disj, hLU_union]
    simp
  have hU_lt : Uset.card + T = Lset.card := by
    let Ltset := Finset.univ.filter fun p : Fin T × Fin T ↦ p.2 < p.1
    let Eqset := Finset.univ.filter fun p : Fin T × Fin T ↦ p.2 = p.1
    have hU_eq_Lt : Uset.card = Ltset.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simpa [Uset, Ltset] using hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro q hq
        exact ⟨(q.2, q.1), by simpa [Uset, Ltset] using hq, rfl⟩
    have hEq_card_univ : Eqset.card = (Finset.univ : Finset (Fin T)).card := by
      refine Finset.card_bij (fun (p : Fin T × Fin T) _ ↦ p.1)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Eqset, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (by rw [hp₁, hp₂]; exact h)
      · intro t _
        exact ⟨(t, t), by simp [Eqset], rfl⟩
    have hEq_card : Eqset.card = T := hEq_card_univ.trans (Finset.card_fin T)
    have hLE_disj : Disjoint Ltset Eqset := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Ltset, Eqset, Finset.mem_filter] at h1 h2
      exact absurd h2.2 (ne_of_lt h1.2)
    have hLE_union : Ltset ∪ Eqset = Lset := by
      ext p
      simp only [Ltset, Eqset, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, le_iff_lt_or_eq]
    calc
      Uset.card + T = Ltset.card + Eqset.card := by rw [hU_eq_Lt, hEq_card]
      _ = (Ltset ∪ Eqset).card := (Finset.card_union_of_disjoint hLE_disj).symm
      _ = Lset.card := by rw [hLE_union]
  let P₀ : Finset ((Fin 4 × Fin T) × Fin T) :=
    Lset.image fun p : Fin T × Fin T ↦ ((0, p.1), p.2)
  let P₁ : Finset ((Fin 4 × Fin T) × Fin T) :=
    Lset.image fun p : Fin T × Fin T ↦ ((1, p.1), p.2)
  let P₂ : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((2, t), t)
  let P₃ : Finset ((Fin 4 × Fin T) × Fin T) :=
    (Finset.univ : Finset (Fin T)).image fun t ↦ ((3, t), t)
  have hfilter_eq :
      Finset.univ.filter (fun e : (Fin 4 × Fin T) × Fin T ↦ batteryMatrix T δ e.1 e.2 ≠ 0) =
        P₀ ∪ (P₁ ∪ (P₂ ∪ P₃)) := by
    ext ⟨⟨b, t⟩, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.exists, Lset, P₀, P₁, P₂, P₃]
    fin_cases b
    · constructor
      · intro h
        have hle : s ≤ t := by
          by_contra hnot
          simp [batteryMatrix, hnot] at h
        exact Or.inl ⟨t, s, hle, rfl⟩
      · rintro (⟨t', s', hle, h⟩ | ⟨t', s', _, h⟩ | ⟨t', h⟩ | ⟨t', h⟩)
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨_, rfl⟩, rfl⟩
          simpa [batteryMatrix, hle] using hδ
        · simp at h
        · simp at h
        · simp at h
    · constructor
      · intro h
        have hle : s ≤ t := by
          by_contra hnot
          simp [batteryMatrix, hnot] at h
        exact Or.inr (Or.inl ⟨t, s, hle, rfl⟩)
      · rintro (⟨t', s', _, h⟩ | ⟨t', s', hle, h⟩ | ⟨t', h⟩ | ⟨t', h⟩)
        · simp at h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨_, rfl⟩, rfl⟩
          simpa [batteryMatrix, hle] using neg_ne_zero.mpr hδ
        · simp at h
        · simp at h
    · constructor
      · intro h
        have hts : t = s := by
          by_contra hne
          simp [batteryMatrix, Matrix.one_apply, hne] at h
        subst hts
        exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
      · rintro (⟨t', s', _, h⟩ | ⟨t', s', _, h⟩ | ⟨t', h⟩ | ⟨t', h⟩)
        · simp at h
        · simp at h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨_, rfl⟩, rfl⟩
          simp [batteryMatrix, Matrix.one_apply]
        · simp at h
    · constructor
      · intro h
        have hts : t = s := by
          by_contra hne
          simp [batteryMatrix, Matrix.one_apply, hne] at h
        subst hts
        exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
      · rintro (⟨t', s', _, h⟩ | ⟨t', s', _, h⟩ | ⟨t', h⟩ | ⟨t', h⟩)
        · simp at h
        · simp at h
        · simp at h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨_, rfl⟩, rfl⟩
          simp [batteryMatrix, Matrix.one_apply]
  have hd0 : Disjoint P₀ (P₁ ∪ (P₂ ∪ P₃)) := by
    rw [Finset.disjoint_left]
    rintro e he0 he
    rcases Finset.mem_image.mp he0 with ⟨p, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, P₁, P₂, P₃] at he
    rcases he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
  have hd1 : Disjoint P₁ (P₂ ∪ P₃) := by
    rw [Finset.disjoint_left]
    rintro e he1 he
    rcases Finset.mem_image.mp he1 with ⟨p, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, P₂, P₃] at he
    rcases he with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
  have hd2 : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]
    rintro e he2 he3
    rcases Finset.mem_image.mp he2 with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp he3 with ⟨t', _, h⟩
    simp at h
  have hP0 : P₀.card = Lset.card :=
    Finset.card_image_of_injective Lset fun p q h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 h.2
  have hP1 : P₁.card = Lset.card :=
    Finset.card_image_of_injective Lset fun p q h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 h.2
  have hP2 : P₂.card = T := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact h.2), Finset.card_fin]
  have hP3 : P₃.card = T := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact h.2), Finset.card_fin]
  rw [hfilter_eq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, hP0, hP1, hP2, hP3]
  have hL : 2 * Lset.card = T * T + T := by omega
  nlinarith [sq T]

/-- **Strict sparsity improvement of $H L^{-1}$ over $H$ (`\label{rem:sparse}`, line 36).**
For every horizon $T \ge 3$ and nonzero step $\delta \ne 0$, the transformed constraint matrix
$H L^{-1}$ has strictly fewer nonzero entries than $H$. -/
theorem card_nonzero_batteryMatrix_mul_inv_lt {T : ℕ} (hT : 3 ≤ T) {δ : ℝ} (hδ : δ ≠ 0) :
    (Finset.univ.filter fun e : (Fin 4 × Fin T) × Fin T ↦
      (batteryMatrix T δ * (cumulEnergyMatrix T δ)⁻¹) e.1 e.2 ≠ 0).card <
      (Finset.univ.filter fun e : (Fin 4 × Fin T) × Fin T ↦
        batteryMatrix T δ e.1 e.2 ≠ 0).card := by
  have hle := card_nonzero_batteryMatrix_mul_inv_le T (by omega) hδ
  have heq := card_nonzero_batteryMatrix_eq T hδ
  have h6 : 6 * T - 2 + 2 = 6 * T := by omega
  have hT2 : 6 * T - 2 < T ^ 2 + 3 * T := by
    nlinarith [sq T]
  omega

end BatteryPolytope

end Papers.arxiv_2304_06769
