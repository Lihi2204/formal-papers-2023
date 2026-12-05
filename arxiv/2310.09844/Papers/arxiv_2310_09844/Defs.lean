module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Core Definitions for Risk-Adaptive Local Decision Rules

This module formalizes the foundational optimization and decision-rule definitions for
*Risk-Adaptive Local Decision Rules* (`arXiv:2310.09844`, Royset and Lejeune,
`RoysetLejeune_decisionrules_revision2a.tex`, submitted 2023-10-15): the multivariate Heaviside
map, binary decision vectors and margin sets $D_\epsilon(\delta)$, the parameterized actual
optimization problem $\mathrm{(AP)}(\xi)$ and $\tau$-argmin sets, and affine decision rules.

## Main declarations

- `Papers.arxiv_2310_09844.heaviside`, `Papers.arxiv_2310_09844.binaryVecSet`,
  `Papers.arxiv_2310_09844.marginSet`, `Papers.arxiv_2310_09844.heaviside_mem_marginSet_iff`:
  multivariate Heaviside map, $\{0, 1\}^m$, margin sets $D_\epsilon(\delta)$, and the
  interval-linearization equivalence.
- `Papers.arxiv_2310_09844.IsActualFeasible`, `Papers.arxiv_2310_09844.actualPhi`,
  `Papers.arxiv_2310_09844.actualMinVal`, `Papers.arxiv_2310_09844.IsActualTauMinimizer`:
  parameterized actual problem $\mathrm{(AP)}(\xi)$, its extended-real infimum, and
  $\tau$-minimizers.
- `Papers.arxiv_2310_09844.affineRule`, `Papers.arxiv_2310_09844.affineContRule`:
  affine decision rules on $\mathbb{R}^r$ and continuous affine rules on $\Xi$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2310_09844

/-! ### Heaviside map, binary vectors, and margin sets -/

section BinaryAndMargin

/-- Multivariate Heaviside map on `EuclideanSpace ℝ (Fin m)`: coordinate `i` equals `0` if
`v i ≤ 0` and `1` otherwise. -/
def heaviside {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if v i ≤ 0 then (0 : ℝ) else 1

/-- Unfolding formula for `heaviside`. -/
lemma heaviside_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    heaviside v = WithLp.toLp 2 fun i : Fin m ↦ if v i ≤ 0 then (0 : ℝ) else 1 :=
  rfl

/-- Coordinatewise evaluation of `heaviside`. -/
@[simp, grind =]
lemma heaviside_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    heaviside v i = if v i ≤ 0 then (0 : ℝ) else 1 :=
  rfl

/-- Coordinate `i` of `heaviside v` is `0` iff `v i ≤ 0`. -/
lemma heaviside_eq_zero_iff {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    heaviside v i = 0 ↔ v i ≤ 0 := by
  rw [heaviside_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- Coordinate `i` of `heaviside v` is `1` iff `0 < v i`. -/
lemma heaviside_eq_one_iff {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    heaviside v i = 1 ↔ 0 < v i := by
  rw [heaviside_apply]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_lt.mpr h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- Two vectors with the same coordinatewise sign pattern `(v₁ i ≤ 0 ↔ v₂ i ≤ 0)` have equal
Heaviside images. -/
lemma heaviside_congr_sign {m : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i, v₁ i ≤ 0 ↔ v₂ i ≤ 0) : heaviside v₁ = heaviside v₂ := by
  ext i
  simp only [heaviside_apply, h i]

/-- The set of binary vectors `{0, 1}^m` inside `EuclideanSpace ℝ (Fin m)`. -/
def binaryVecSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ i, y i = 0 ∨ y i = 1}

/-- Unfolding formula for `binaryVecSet`. -/
lemma binaryVecSet_def (m : ℕ) : binaryVecSet m = {y | ∀ i, y i = 0 ∨ y i = 1} :=
  rfl

/-- Membership characterization of `binaryVecSet`. -/
@[simp, grind =]
lemma mem_binaryVecSet_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ binaryVecSet m ↔ ∀ i, y i = 0 ∨ y i = 1 :=
  Iff.rfl

/-- Every output of `heaviside` lies in `binaryVecSet m`. -/
lemma heaviside_mem_binaryVecSet {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    heaviside v ∈ binaryVecSet m := fun i ↦ by
  rw [heaviside_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `binaryVecSet m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
lemma isClosed_binaryVecSet (m : ℕ) : IsClosed (binaryVecSet m) := by
  have heq : binaryVecSet m =
      ⋂ i : Fin m, ({y : EuclideanSpace ℝ (Fin m) | y i = 0} ∪
        {y : EuclideanSpace ℝ (Fin m) | y i = 1}) := by
    ext y
    simp only [mem_binaryVecSet_iff, mem_iInter, mem_union, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).union
      (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const)

/-- The margin set `D_ε(δ) = ([-δ, -ε] ∪ [ε, δ])^m` in `EuclideanSpace ℝ (Fin m)`, with
`δ : EReal` permitting `δ = ⊤`. -/
def marginSet (m : ℕ) (ε : ℝ) (δ : EReal) : Set (EuclideanSpace ℝ (Fin m)) :=
  {v | ∀ i, (v i : EReal) ∈ Set.Icc (-δ) (-(ε : EReal)) ∨
    (v i : EReal) ∈ Set.Icc (ε : EReal) δ}

/-- Unfolding formula for `marginSet`. -/
lemma marginSet_def (m : ℕ) (ε : ℝ) (δ : EReal) :
    marginSet m ε δ =
      {v | ∀ i, (v i : EReal) ∈ Set.Icc (-δ) (-(ε : EReal)) ∨
        (v i : EReal) ∈ Set.Icc (ε : EReal) δ} :=
  rfl

/-- Membership characterization of `marginSet`. -/
@[simp, grind =]
lemma mem_marginSet_iff {m : ℕ} {ε : ℝ} {δ : EReal} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ marginSet m ε δ ↔
      ∀ i, (v i : EReal) ∈ Set.Icc (-δ) (-(ε : EReal)) ∨
        (v i : EReal) ∈ Set.Icc (ε : EReal) δ :=
  Iff.rfl

/-- `marginSet m ε δ` is closed in `EuclideanSpace ℝ (Fin m)`. -/
lemma isClosed_marginSet (m : ℕ) (ε : ℝ) (δ : EReal) : IsClosed (marginSet m ε δ) := by
  have heq : marginSet m ε δ =
      ⋂ i : Fin m, ((fun v : EuclideanSpace ℝ (Fin m) ↦ (v i : EReal)) ⁻¹'
        (Set.Icc (-δ) (-(ε : EReal)) ∪ Set.Icc (ε : EReal) δ)) := by
    ext v
    simp only [mem_marginSet_iff, mem_iInter, mem_preimage, mem_union]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦ (v i : EReal)) :=
    continuous_coe_real_ereal.comp (EuclideanSpace.proj i).continuous
  exact (isClosed_Icc.union isClosed_Icc).preimage hcont

/-- Monotonicity of `marginSet` in `δ : EReal`. -/
lemma marginSet_mono {m : ℕ} {ε : ℝ} {δ₁ δ₂ : EReal} (hδ : δ₁ ≤ δ₂) :
    marginSet m ε δ₁ ⊆ marginSet m ε δ₂ := fun _ hv i ↦ by
  rcases hv i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(EReal.neg_le_neg_iff.mpr hδ).trans h1, h2⟩
  · exact Or.inr ⟨h1, h2.trans hδ⟩

/-- If `0 < ε`, `v ∈ marginSet m ε δ`, and `|w i - v i| < ε` for every coordinate `i`, then
`heaviside w = heaviside v`. -/
lemma heaviside_eq_of_mem_marginSet_of_abs_lt {m : ℕ} {ε : ℝ} (hε : 0 < ε) {δ : EReal}
    {v w : EuclideanSpace ℝ (Fin m)} (hv : v ∈ marginSet m ε δ)
    (hw : ∀ i, |w i - v i| < ε) : heaviside w = heaviside v := by
  refine heaviside_congr_sign fun i ↦ ?_
  have hlt := abs_sub_lt_iff.mp (hw i)
  rcases hv i with ⟨_, hve⟩ | ⟨hve, _⟩
  · have hvi : v i ≤ -ε := by exact_mod_cast hve
    have hwi : w i < 0 := by linarith
    exact ⟨fun _ ↦ hvi.trans (by linarith), fun _ ↦ hwi.le⟩
  · have hvi : ε ≤ v i := by exact_mod_cast hve
    have hwi : 0 < w i := by linarith
    exact ⟨fun hwle ↦ absurd hwle hwi.not_ge, fun hvle ↦ absurd hvle (hε.trans_le hvi).not_ge⟩

/-- If `v ∈ marginSet m ε δ` with `0 < ε` and `w → v` in `EuclideanSpace ℝ (Fin m)`, then
`heaviside w = heaviside v` eventually. -/
lemma eventually_heaviside_eq_of_tendsto_marginSet {m : ℕ} {ε : ℝ} (hε : 0 < ε) {δ : EReal}
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ marginSet m ε δ)
    {ι : Type*} {l : Filter ι} {w : ι → EuclideanSpace ℝ (Fin m)}
    (hw : Tendsto w l (𝓝 v)) : ∀ᶠ k in l, heaviside (w k) = heaviside v := by
  have hev : ∀ᶠ k in l, dist (w k) v < ε := hw.eventually (Metric.ball_mem_nhds v hε)
  refine hev.mono fun k hk ↦ heaviside_eq_of_mem_marginSet_of_abs_lt hε hv fun i ↦ ?_
  have hpi : dist (w k i) (v i) ≤ dist (w k) v := PiLp.dist_apply_le (w k) v i
  rw [Real.dist_eq] at hpi
  exact hpi.trans_lt hk

/-- Given any binary vector `y ∈ binaryVecSet m` and `0 < ε ≤ δ`, the vector with entries `±ε`
lies in `marginSet m ε δ` and has Heaviside image `y`. -/
lemma exists_mem_marginSet_heaviside_eq {m : ℕ} {ε : ℝ} (hε : 0 < ε) {δ : EReal}
    (hδ : (ε : EReal) ≤ δ) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ binaryVecSet m) :
    ∃ v ∈ marginSet m ε δ, heaviside v = y := by
  refine ⟨WithLp.toLp 2 fun i ↦ if y i = 1 then ε else -ε, fun i ↦ ?_, ?_⟩
  · dsimp only [PiLp.toLp_apply]
    split_ifs
    · exact Or.inr ⟨le_rfl, hδ⟩
    · refine Or.inl ⟨?_, le_rfl⟩
      rw [EReal.coe_neg, EReal.neg_le_neg_iff]
      exact hδ
  · ext i
    rw [heaviside_apply]
    dsimp only [PiLp.toLp_apply]
    split_ifs with hle hy1 hy1
    · linarith
    · exact hle.symm
    · rcases hy i with h | h
      · exact h.symm
      · exact absurd h hle
    · linarith

/-- **Heaviside-interval equivalence** (`\label{subsec:implement}`, line 214): for `0 < ε` and any
`δ : ℝ` (e.g., `δ ∈ (ε, ∞)`), `(heaviside v = y ∧ v ∈ D_ε(δ))` holds iff
`-δ + (δ + ε) y_i ≤ v_i ≤ -ε + (δ + ε) y_i` with `y_i ∈ {0, 1}` for all `i`. -/
theorem heaviside_mem_marginSet_iff {m : ℕ} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (v y : EuclideanSpace ℝ (Fin m)) :
    (heaviside v = y ∧ v ∈ marginSet m ε (δ : EReal)) ↔
      ∀ i, -δ + (δ + ε) * y i ≤ v i ∧ v i ≤ -ε + (δ + ε) * y i ∧
        (y i = 0 ∨ y i = 1) := by
  constructor
  · rintro ⟨rfl, hv⟩ i
    rcases hv i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 : -δ ≤ v i := by exact_mod_cast h1
      have hv2 : v i ≤ -ε := by exact_mod_cast h2
      have hy0 : heaviside v i = 0 := (heaviside_eq_zero_iff v i).mpr (by linarith)
      rw [hy0]
      refine ⟨by linarith, by linarith, Or.inl rfl⟩
    · have hv1 : ε ≤ v i := by exact_mod_cast h1
      have hv2 : v i ≤ δ := by exact_mod_cast h2
      have hy1 : heaviside v i = 1 := (heaviside_eq_one_iff v i).mpr (by linarith)
      rw [hy1]
      refine ⟨by linarith, by linarith, Or.inr rfl⟩
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i
      obtain ⟨hl, hu, h01⟩ := h i
      rcases h01 with hy0 | hy1
      · rw [hy0] at hl hu ⊢
        exact (heaviside_eq_zero_iff v i).mpr (by linarith)
      · rw [hy1] at hl hu ⊢
        exact (heaviside_eq_one_iff v i).mpr (by linarith)
    · obtain ⟨hl, hu, h01⟩ := h i
      rcases h01 with hy0 | hy1
      · rw [hy0] at hl hu
        refine Or.inl ⟨?_, ?_⟩
        · exact_mod_cast (by linarith : -δ ≤ v i)
        · exact_mod_cast (by linarith : v i ≤ -ε)
      · rw [hy1] at hl hu
        refine Or.inr ⟨?_, ?_⟩
        · exact_mod_cast (by linarith : ε ≤ v i)
        · exact_mod_cast (by linarith : v i ≤ δ)

end BinaryAndMargin

/-! ### Parameterized actual problem `(AP)(ξ)` -/

section ActualProblem

variable {r n m q : ℕ}

/-- Feasibility in the parameterized actual problem `(AP)(ξ)`: `(x, y) ∈ C` and
`ψ k (ξ, x, y) ≤ 0` for every constraint index `k : Fin q`. -/
def IsActualFeasible
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  (x, y) ∈ C ∧ ∀ k : Fin q, ψ k (ξ, x, y) ≤ 0

/-- Unfolding formula for `IsActualFeasible`. -/
lemma isActualFeasible_def
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsActualFeasible C ψ ξ x y = ((x, y) ∈ C ∧ ∀ k : Fin q, ψ k (ξ, x, y) ≤ 0) :=
  rfl

/-- Logical characterization of `IsActualFeasible`. -/
@[simp, grind =]
lemma isActualFeasible_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsActualFeasible C ψ ξ x y ↔ (x, y) ∈ C ∧ ∀ k : Fin q, ψ k (ξ, x, y) ≤ 0 :=
  Iff.rfl

/-- When `q = 0`, `IsActualFeasible` reduces to membership in `C`. -/
lemma isActualFeasible_finZero_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ξ : EuclideanSpace ℝ (Fin r)} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    IsActualFeasible C (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin r) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) ξ x y ↔ (x, y) ∈ C := by
  simp only [isActualFeasible_iff, Fin.forall_fin_zero, and_true]

/-- Extended-real objective functional of `(AP)(ξ)` taking value `ψ₀ (ξ, x, y)` on feasible
points and `⊤` outside the feasible region. -/
def actualPhi
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r))
    (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : EReal := by
  classical
  exact if IsActualFeasible C ψ ξ xy.1 xy.2 then (ψ₀ (ξ, xy.1, xy.2) : EReal) else ⊤

/-- Evaluation of `actualPhi` on a feasible point. -/
lemma actualPhi_of_feasible
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)} {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (h : IsActualFeasible C ψ ξ xy.1 xy.2) :
    actualPhi C ψ₀ ψ ξ xy = (ψ₀ (ξ, xy.1, xy.2) : EReal) := by
  classical
  simp only [actualPhi, h, ↓reduceIte]

/-- Evaluation of `actualPhi` on an infeasible point. -/
lemma actualPhi_of_not_feasible
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)} {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (h : ¬ IsActualFeasible C ψ ξ xy.1 xy.2) :
    actualPhi C ψ₀ ψ ξ xy = ⊤ := by
  classical
  simp only [actualPhi, h, ↓reduceIte]

/-- Finiteness characterization of `actualPhi`. -/
lemma actualPhi_lt_top_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)} {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    actualPhi C ψ₀ ψ ξ xy < ⊤ ↔ IsActualFeasible C ψ ξ xy.1 xy.2 := by
  by_cases h : IsActualFeasible C ψ ξ xy.1 xy.2
  · rw [actualPhi_of_feasible h]
    exact iff_of_true (EReal.coe_lt_top _) h
  · rw [actualPhi_of_not_feasible h]
    exact iff_of_false (lt_irrefl ⊤) h

/-- Minimum value `m(ξ)` of `(AP)(ξ)` in `EReal`. -/
def actualMinVal
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) : EReal :=
  ⨅ xy, actualPhi C ψ₀ ψ ξ xy

/-- Unfolding formula for `actualMinVal`. -/
lemma actualMinVal_def
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) :
    actualMinVal C ψ₀ ψ ξ = ⨅ xy, actualPhi C ψ₀ ψ ξ xy :=
  rfl

/-- Any feasible point of `(AP)(ξ)` gives an upper bound on `actualMinVal`. -/
lemma actualMinVal_le_of_feasible
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : IsActualFeasible C ψ ξ x y) :
    actualMinVal C ψ₀ ψ ξ ≤ (ψ₀ (ξ, x, y) : EReal) :=
  (iInf_le _ (x, y)).trans_eq (actualPhi_of_feasible h)

/-- Lower bound characterization for `actualMinVal`. -/
lemma le_actualMinVal_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)} {a : EReal} :
    a ≤ actualMinVal C ψ₀ ψ ξ ↔
      ∀ x y, IsActualFeasible C ψ ξ x y → a ≤ (ψ₀ (ξ, x, y) : EReal) := by
  rw [actualMinVal_def, le_iInf_iff]
  constructor
  · intro h x y hxy
    have h1 := h (x, y)
    rwa [actualPhi_of_feasible (xy := (x, y)) hxy] at h1
  · intro h xy
    by_cases hxy : IsActualFeasible C ψ ξ xy.1 xy.2
    · rw [actualPhi_of_feasible hxy]
      exact h xy.1 xy.2 hxy
    · rw [actualPhi_of_not_feasible hxy]
      exact le_top

/-- `τ`-argmin membership for `(AP)(ξ)` (`τ = 0` corresponds to exact minimizers). -/
def IsActualTauMinimizer
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsActualFeasible C ψ ξ x y ∧
    (ψ₀ (ξ, x, y) : EReal) ≤ actualMinVal C ψ₀ ψ ξ + (τ : EReal)

/-- Unfolding formula for `IsActualTauMinimizer`. -/
lemma isActualTauMinimizer_def
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsActualTauMinimizer C ψ₀ ψ ξ τ x y =
      (IsActualFeasible C ψ ξ x y ∧
        (ψ₀ (ξ, x, y) : EReal) ≤ actualMinVal C ψ₀ ψ ξ + (τ : EReal)) :=
  rfl

/-- Equivalence characterization of `IsActualTauMinimizer`. -/
@[simp, grind =]
lemma isActualTauMinimizer_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsActualTauMinimizer C ψ₀ ψ ξ τ x y ↔
      IsActualFeasible C ψ ξ x y ∧
        (ψ₀ (ξ, x, y) : EReal) ≤ actualMinVal C ψ₀ ψ ξ + (τ : EReal) :=
  Iff.rfl

/-- Exact minimizers (`τ = 0`) of `(AP)(ξ)` are feasible points whose objective is at most that
of every feasible point. -/
lemma isActualTauMinimizer_zero_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsActualTauMinimizer C ψ₀ ψ ξ 0 x y ↔
      IsActualFeasible C ψ ξ x y ∧
        ∀ x' y', IsActualFeasible C ψ ξ x' y' → ψ₀ (ξ, x, y) ≤ ψ₀ (ξ, x', y') := by
  rw [isActualTauMinimizer_iff, EReal.coe_zero, add_zero]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x' y' hxy'
    exact EReal.coe_le_coe_iff.mp (h.trans (actualMinVal_le_of_feasible hxy'))
  · intro h
    refine le_actualMinVal_iff.mpr fun x' y' hxy' ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (h x' y' hxy')

end ActualProblem

/-! ### Affine decision rules -/

section AffineRules

variable {r n m : ℕ}

/-- Affine decision rule `ξ ↦ A *ᵥ ξ + a` on `EuclideanSpace ℝ (Fin r)`. -/
def affineRule (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec ξ.ofLp) + a

/-- Unfolding formula for `affineRule`. -/
lemma affineRule_def (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin r)) :
    affineRule A a ξ = WithLp.toLp 2 (A.mulVec ξ.ofLp) + a :=
  rfl

/-- Coordinatewise evaluation of `affineRule`. -/
@[simp, grind =]
lemma affineRule_apply (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    affineRule A a ξ i = (∑ j : Fin r, A i j * ξ j) + a i := by
  simp [affineRule, Matrix.mulVec, dotProduct]

/-- Coordinatewise inner-product evaluation `⟨B_i, ξ⟩ + b_i` of `affineRule B b ξ`. -/
lemma affineRule_apply_eq_inner (B : Matrix (Fin m) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    affineRule B b ξ i = inner ℝ (WithLp.toLp 2 (B i)) ξ + b i := by
  rw [affineRule_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Continuity of an affine decision rule on `EuclideanSpace ℝ (Fin r)`. -/
lemma continuous_affineRule (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    Continuous (affineRule A a) := by
  refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin r, |A i j|
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨ε / M, div_pos hε hM, fun ξ' hξ' ↦ ?_⟩
  have hpi : dist (affineRule A a ξ') (affineRule A a ξ) ≤
      ∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| := by
    rw [PiLp.dist_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    have hsq : ∑ i : Fin n, dist (affineRule A a ξ' i) (affineRule A a ξ i) ^ 2 =
        ∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| ^ 2 := by
      simp_rw [Real.dist_eq]
    rw [hsq]
    calc ∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| ^ 2
        = ∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| *
            |affineRule A a ξ' i - affineRule A a ξ i| := by simp_rw [sq]
      _ ≤ ∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| *
            ∑ k : Fin n, |affineRule A a ξ' k - affineRule A a ξ k| := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum
            (fun k _ ↦ abs_nonneg (affineRule A a ξ' k - affineRule A a ξ k)) (Finset.mem_univ i)
      _ = (∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i|) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hcoord : ∀ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i| ≤
      (∑ j : Fin r, |A i j|) * dist ξ' ξ := fun i ↦ by
    rw [affineRule_apply, affineRule_apply]
    have hsub : (∑ j : Fin r, A i j * ξ' j) + a i - ((∑ j : Fin r, A i j * ξ j) + a i) =
        ∑ j : Fin r, A i j * (ξ' j - ξ j) := by
      calc (∑ j : Fin r, A i j * ξ' j) + a i - ((∑ j : Fin r, A i j * ξ j) + a i)
          = (∑ j : Fin r, A i j * ξ' j) - ∑ j : Fin r, A i j * ξ j := by ring
        _ = ∑ j : Fin r, (A i j * ξ' j - A i j * ξ j) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : Fin r, A i j * (ξ' j - ξ j) := Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub]
    calc |∑ j : Fin r, A i j * (ξ' j - ξ j)|
        ≤ ∑ j : Fin r, |A i j * (ξ' j - ξ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r, |A i j| * |ξ' j - ξ j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin r, |A i j| * dist ξ' ξ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.dist_eq] using PiLp.dist_apply_le ξ' ξ j
      _ = (∑ j : Fin r, |A i j|) * dist ξ' ξ := by rw [← Finset.sum_mul]
  have hsum : (∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i|) ≤
      (∑ i : Fin n, ∑ j : Fin r, |A i j|) * dist ξ' ξ := by
    calc (∑ i : Fin n, |affineRule A a ξ' i - affineRule A a ξ i|)
        ≤ ∑ i : Fin n, (∑ j : Fin r, |A i j|) * dist ξ' ξ :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin n, ∑ j : Fin r, |A i j|) * dist ξ' ξ := by rw [← Finset.sum_mul]
  have hle_M : (∑ i : Fin n, ∑ j : Fin r, |A i j|) * dist ξ' ξ ≤ M * dist ξ' ξ :=
    mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 from zero_le_one]) dist_nonneg
  have hM_bound : M * dist ξ' ξ < ε := by
    calc M * dist ξ' ξ < M * (ε / M) := mul_lt_mul_of_pos_left hξ' hM
      _ = ε := mul_div_cancel₀ _ hM.ne'
  exact (hpi.trans (hsum.trans hle_M)).trans_lt hM_bound

/-- Continuous affine decision rule `A *ᵥ ξ + a` restricted to a subset `Ξ ⊆ ℝ^r`. -/
def affineContRule (Ξ : Set (EuclideanSpace ℝ (Fin r)))
    (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    C(↥Ξ, EuclideanSpace ℝ (Fin n)) where
  toFun ξ := affineRule A a ξ
  continuous_toFun := (continuous_affineRule A a).comp continuous_subtype_val

/-- Unfolding formula for `affineContRule`. -/
lemma affineContRule_def (Ξ : Set (EuclideanSpace ℝ (Fin r)))
    (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    (affineContRule Ξ A a : ↥Ξ → EuclideanSpace ℝ (Fin n)) =
      fun (ξ : ↥Ξ) ↦ affineRule A a ξ :=
  rfl

/-- Evaluation formula for `affineContRule`. -/
@[simp, grind =]
lemma affineContRule_apply (Ξ : Set (EuclideanSpace ℝ (Fin r)))
    (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n)) (ξ : ↥Ξ) :
    affineContRule Ξ A a ξ = affineRule A a ξ :=
  rfl

end AffineRules

end Papers.arxiv_2310_09844

end
