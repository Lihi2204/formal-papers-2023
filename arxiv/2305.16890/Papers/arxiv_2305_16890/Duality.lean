module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Kantorovich Duality and Truncated Cost Approximation

This module proves finite-dimensional strong Kantorovich / LP duality for constrained clustering
costs and establishes the truncated-cost approximation used in the assignment-preserving coreset
construction (`main.tex:414-424`).

## Main definitions

* `Papers.arxiv_2305_16890.genAssignCost`, `genConstrainedCost`: constrained assignment cost
  for an arbitrary real cost matrix `c : 𝒳 → Fin k → ℝ`.
* `Papers.arxiv_2305_16890.dualObj`: Kantorovich dual objective
  `∑ x ∈ X, w(x) · min_i (c(x, i) - λ_i) + ∑ i, λ_i · Γ_i`.
* `Papers.arxiv_2305_16890.truncCost`, `truncBoundConst`: truncated `z`-th power distance cost
  whose deviation from `dist(a(x), c_i)^z` is uniformly bounded by `O(dist(x, a(x))^z / ε^{z-1})`.

## Main results

* `Papers.arxiv_2305_16890.genConstrainedCost_eq_iSup_dualObj`: strong Kantorovich duality on
  finite transportation polytopes via Hahn-Banach separation.
* `Papers.arxiv_2305_16890.abs_genConstrainedCost_sub_le`: uniform dual-objective discrepancy
  transfers directly to `|cost(X, w, c, Γ) - cost(T, v, c, Γ)|` for all valid `Γ`.
* `Papers.arxiv_2305_16890.truncCost_approx` and `abs_truncCost_sub_ref_le`: pointwise
  `(1 ± ε/3)` equivalence and uniform deviation bound for `truncCost`.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal

/-- Assignment cost for a general real cost function `c : 𝒳 → Fin k → ℝ`. -/
def genAssignCost {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (c : 𝒳 → Fin k → ℝ)
    (σ : 𝒳 → Fin k → ℝ≥0) : ℝ :=
  ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * c x i

/-- Constrained minimum assignment cost for a general cost function `c : 𝒳 → Fin k → ℝ`. -/
noncomputable def genConstrainedCost {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (c : 𝒳 → Fin k → ℝ) (Γ : Fin k → ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0, IsConsistentWith X w Γ σ ∧ r = genAssignCost X c σ }

theorem genAssignCost_dist_eq {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳) (z : ℕ)
    (C : Fin k → 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) :
    genAssignCost X (fun x i ↦ dist x (C i) ^ z) σ = assignCost X z C σ := by
  rw [assignCost_eq_sum]
  rfl

theorem genConstrainedCost_dist_eq {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → ℝ≥0) :
    genConstrainedCost X w (fun x i ↦ dist x (C i) ^ z) Γ = constrainedCost X w z C Γ := by
  rw [constrainedCost_eq_sInf]
  unfold genConstrainedCost
  simp_rw [genAssignCost_dist_eq]

theorem genAssignCost_nonneg {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) {c : 𝒳 → Fin k → ℝ}
    (hc : ∀ x ∈ X, ∀ i, 0 ≤ c x i) (σ : 𝒳 → Fin k → ℝ≥0) :
    0 ≤ genAssignCost X c σ :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x hx ↦
    mul_nonneg (NNReal.coe_nonneg _) (hc x hx i)

theorem bddBelow_genAssignCost {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (c : 𝒳 → Fin k → ℝ) (Γ : Fin k → ℝ≥0) :
    BddBelow { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0,
      IsConsistentWith X w Γ σ ∧ r = genAssignCost X c σ } := by
  refine ⟨-(∑ i : Fin k, ∑ x ∈ X, (w x : ℝ) * |c x i|), ?_⟩
  rintro r ⟨σ, hσ, rfl⟩
  unfold genAssignCost
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hle : (σ x i : ℝ) ≤ (w x : ℝ) := by
    have h1 : σ x i ≤ ∑ j : Fin k, σ x j :=
      Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)
    rw [isAssignment_iff.mp hσ.isAssignment x hx] at h1
    exact NNReal.coe_le_coe.mpr h1
  have hneg : -|c x i| ≤ c x i := neg_abs_le (c x i)
  calc
    -((w x : ℝ) * |c x i|) = (w x : ℝ) * (-|c x i|) := by ring
    _ ≤ (σ x i : ℝ) * (-|c x i|) := by nlinarith [abs_nonneg (c x i)]
    _ ≤ (σ x i : ℝ) * c x i := mul_le_mul_of_nonneg_left hneg (NNReal.coe_nonneg _)

theorem genConstrainedCost_le_genAssignCost {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsConsistentWith X w Γ σ) :
    genConstrainedCost X w c Γ ≤ genAssignCost X c σ :=
  csInf_le (bddBelow_genAssignCost X w c Γ) ⟨σ, hσ, rfl⟩

theorem genConstrainedCost_mono {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c₁ c₂ : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    (h : ∀ x ∈ X, ∀ i, c₁ x i ≤ c₂ x i) :
    genConstrainedCost X w c₁ Γ ≤ genConstrainedCost X w c₂ Γ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  refine le_csInf ⟨genAssignCost X c₂ σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro r ⟨σ, hσ, rfl⟩
  refine (genConstrainedCost_le_genAssignCost hσ).trans ?_
  unfold genAssignCost
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (h x hx i) (NNReal.coe_nonneg _)

theorem genConstrainedCost_nonneg {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    (hc : ∀ x ∈ X, ∀ i, 0 ≤ c x i) :
    0 ≤ genConstrainedCost X w c Γ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  refine le_csInf ⟨genAssignCost X c σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro r ⟨σ, _, rfl⟩
  exact genAssignCost_nonneg X hc σ

theorem genConstrainedCost_mul_le {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c₁ c₂ : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ X, ∀ i, a * c₁ x i ≤ c₂ x i) :
    a * genConstrainedCost X w c₁ Γ ≤ genConstrainedCost X w c₂ Γ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  refine le_csInf ⟨genAssignCost X c₂ σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro r ⟨σ, hσ, rfl⟩
  have h1 : a * genConstrainedCost X w c₁ Γ ≤ a * genAssignCost X c₁ σ :=
    mul_le_mul_of_nonneg_left (genConstrainedCost_le_genAssignCost hσ) ha
  refine h1.trans ?_
  unfold genAssignCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h2 := mul_le_mul_of_nonneg_left (h x hx i) (NNReal.coe_nonneg (σ x i))
  linarith

theorem genConstrainedCost_le_mul {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c₁ c₂ : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    {a : ℝ} (ha : 0 < a) (h : ∀ x ∈ X, ∀ i, c₁ x i ≤ a * c₂ x i) :
    genConstrainedCost X w c₁ Γ ≤ a * genConstrainedCost X w c₂ Γ := by
  have h1 := genConstrainedCost_mul_le hΓ (a := a⁻¹) (inv_nonneg.mpr ha.le)
    fun x hx i ↦
      (mul_le_mul_of_nonneg_left (h x hx i) (inv_nonneg.mpr ha.le)).trans_eq
        (inv_mul_cancel_left₀ ha.ne' _)
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  rw [mul_inv_cancel_left₀ ha.ne'] at h2
  exact h2

/-- Pointwise dual potential `min_{i : Fin k} (c x i - lam i)`. -/
def dualMin {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (c : 𝒳 → Fin k → ℝ) (lam : Fin k → ℝ) (x : 𝒳) :
    ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ c x i - lam i

theorem dualMin_le {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (c : 𝒳 → Fin k → ℝ) (lam : Fin k → ℝ)
    (x : 𝒳) (i : Fin k) :
    dualMin hk c lam x ≤ c x i - lam i :=
  Finset.inf'_le (fun j ↦ c x j - lam j) (Finset.mem_univ i)

theorem exists_dualMin_eq {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (c : 𝒳 → Fin k → ℝ) (lam : Fin k → ℝ)
    (x : 𝒳) :
    ∃ i : Fin k, c x i - lam i = dualMin hk c lam x := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ c x j - lam j) hne
  refine ⟨i, le_antisymm ?_ (dualMin_le hk c lam x i)⟩
  exact Finset.le_inf' hne _ hmin

theorem abs_dualMin_sub_le {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (c₁ c₂ : 𝒳 → Fin k → ℝ)
    (lam : Fin k → ℝ) (x : 𝒳) {B : ℝ} (hB : ∀ i : Fin k, |c₁ x i - c₂ x i| ≤ B) :
    |dualMin hk c₁ lam x - dualMin hk c₂ lam x| ≤ B := by
  obtain ⟨i₂, hi₂⟩ := exists_dualMin_eq hk c₂ lam x
  obtain ⟨i₁, hi₁⟩ := exists_dualMin_eq hk c₁ lam x
  rw [abs_le]
  have h1 : dualMin hk c₁ lam x - dualMin hk c₂ lam x ≤ B := by
    have hle := dualMin_le hk c₁ lam x i₂
    have habs := (abs_le.mp (hB i₂)).2
    linarith
  have h2 : -B ≤ dualMin hk c₁ lam x - dualMin hk c₂ lam x := by
    have hle := dualMin_le hk c₂ lam x i₁
    have habs := (abs_le.mp (hB i₁)).1
    linarith
  exact ⟨h2, h1⟩

/-- The Kantorovich dual objective `∑ x ∈ X, w(x) · min_i (c(x, i) - λ_i) + ∑ i, λ_i · Γ_i`. -/
def dualObj {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (c : 𝒳 → Fin k → ℝ) (Γ : Fin k → ℝ≥0) (lam : Fin k → ℝ) : ℝ :=
  (∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x) + ∑ i : Fin k, lam i * (Γ i : ℝ)

/-- Weak Kantorovich duality: every dual potential `lam` lower-bounds `genConstrainedCost`. -/
theorem dualObj_le_genConstrainedCost {𝒳 : Type*} {k : ℕ} (hk : 0 < k) {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {c : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ)
    (lam : Fin k → ℝ) :
    dualObj hk X w c Γ lam ≤ genConstrainedCost X w c Γ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  refine le_csInf ⟨genAssignCost X c σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro r ⟨σ, hσ, rfl⟩
  unfold dualObj genAssignCost
  have hrow : ∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x ≤
      ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * (c x i - lam i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hw : (w x : ℝ) = ∑ i : Fin k, (σ x i : ℝ) := by
      rw [← isAssignment_iff.mp hσ.isAssignment x hx, NNReal.coe_sum]
    rw [hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (dualMin_le hk c lam x i) (NNReal.coe_nonneg _)
  have hcol : ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * (c x i - lam i) =
      (∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * c x i) - ∑ i : Fin k, lam i * (Γ i : ℝ) := by
    have hsplit : ∀ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * (c x i - lam i) =
        (∑ x ∈ X, (σ x i : ℝ) * c x i) - lam i * (Γ i : ℝ) := by
      intro i
      have hsum : ∑ x ∈ X, (σ x i : ℝ) * (c x i - lam i) =
          (∑ x ∈ X, (σ x i : ℝ) * c x i) - ∑ x ∈ X, (σ x i : ℝ) * lam i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, ← Finset.sum_mul]
      have hΓi : ∑ x ∈ X, (σ x i : ℝ) = (Γ i : ℝ) := by
        rw [← NNReal.coe_sum, hσ.sum_cluster i]
      rw [hΓi, mul_comm]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
  linarith

theorem bddAbove_dualObj {𝒳 : Type*} {k : ℕ} (hk : 0 < k) {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {c : 𝒳 → Fin k → ℝ} {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ) :
    BddAbove (Set.range (dualObj hk X w c Γ)) := by
  refine ⟨genConstrainedCost X w c Γ, ?_⟩
  rintro r ⟨lam, rfl⟩
  exact dualObj_le_genConstrainedCost hk hΓ lam

/-- **Strong Kantorovich / LP duality** for finite constrained clustering costs via Hahn-Banach
separation on the compact convex epigraph of the transportation polytope. -/
theorem genConstrainedCost_eq_iSup_dualObj {𝒳 : Type*} {k : ℕ} (hk : 0 < k) {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} (c : 𝒳 → Fin k → ℝ) {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ) :
    genConstrainedCost X w c Γ = ⨆ lam : Fin k → ℝ, dualObj hk X w c Γ lam := by
  classical
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set D : ℝ := ⨆ lam : Fin k → ℝ, dualObj hk X w c Γ lam
    let a : ℝ := (D + genConstrainedCost X w c Γ) / 2
    have hDa : D < a := by dsimp only [a]; linarith
    have haOpt : a < genConstrainedCost X w c Γ := by dsimp only [a]; linarith
    -- Compact convex set of feasible real assignments on `X × Fin k`
    let P : Set (X → Fin k → ℝ) :=
      { τ | (∀ x i, 0 ≤ τ x i) ∧ (∀ x, ∑ i : Fin k, τ x i = (w x.1 : ℝ)) }
    have hP_sub : P ⊆ Set.pi Set.univ fun x : X ↦ Set.pi Set.univ fun _ : Fin k ↦
        Set.Icc (0 : ℝ) (w x.1 : ℝ) := by
      intro τ hτ x _ i _
      refine ⟨hτ.1 x i, ?_⟩
      rw [← hτ.2 x]
      exact Finset.single_le_sum (fun j _ ↦ hτ.1 x j) (Finset.mem_univ i)
    have hP_closed : IsClosed P := by
      have h1 : IsClosed { τ : X → Fin k → ℝ | ∀ x i, 0 ≤ τ x i } := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦
          isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply x))
      have h2 : IsClosed { τ : X → Fin k → ℝ | ∀ x, ∑ i : Fin k, τ x i = (w x.1 : ℝ) } := by
        rw [Set.ofPred_forall]
        refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
        fun_prop
      exact h1.inter h2
    have hP_compact : IsCompact P :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        hP_closed hP_sub
    have hP_convex : Convex ℝ P := by
      intro τ₁ hτ₁ τ₂ hτ₂ s t hs ht hst
      refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩
      · exact add_nonneg (mul_nonneg hs (hτ₁.1 x i)) (mul_nonneg ht (hτ₂.1 x i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hτ₁.2 x, hτ₂.2 x]
        rw [← add_mul, hst, one_mul]
    -- Continuous linear map sending `τ` to `(clusterWeights τ, assignCost τ)` in `(Fin k → ℝ) × ℝ`
    let Φ : (X → Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) × ℝ :=
      { toFun := fun τ ↦ (fun i ↦ ∑ x : X, τ x i, ∑ i : Fin k, ∑ x : X, τ x i * c x.1 i)
        map_add' := fun τ₁ τ₂ ↦ by
          ext i
          · simp [Finset.sum_add_distrib]
          · simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r τ ↦ by
          ext i
          · simp [Finset.mul_sum]
          · simp [mul_assoc, Finset.mul_sum] }
    have hΦ_cont : Continuous Φ := by fun_prop
    let K : Set ((Fin k → ℝ) × ℝ) := Φ '' P
    have hK_compact : IsCompact K := hP_compact.image hΦ_cont
    have hK_convex : Convex ℝ K := hP_convex.linear_image Φ
    -- Epigraph `S = { (v, r) | ∃ (v', r') ∈ K, v = v' ∧ r' ≤ r }`
    let S : Set ((Fin k → ℝ) × ℝ) := { p | ∃ q ∈ K, p.1 = q.1 ∧ q.2 ≤ p.2 }
    have hS_closed : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u x hu hux
      choose q hqK hq1 hq2 using hu
      obtain ⟨q₀, hq₀K, φ, hφ_mono, hφ_lim⟩ := hK_compact.isSeqCompact hqK
      have huφ : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) := hux.comp hφ_mono.tendsto_atTop
      have h1 : x.1 = q₀.1 := by
        have hlim1 : Filter.Tendsto (fun n ↦ (q (φ n)).1) Filter.atTop (nhds q₀.1) :=
          (continuous_fst.tendsto q₀).comp hφ_lim
        have hlim2 : Filter.Tendsto (fun n ↦ (u (φ n)).1) Filter.atTop (nhds x.1) :=
          (continuous_fst.tendsto x).comp huφ
        have heq : (fun n ↦ (u (φ n)).1) = (fun n ↦ (q (φ n)).1) := funext fun n ↦ hq1 (φ n)
        rw [heq] at hlim2
        exact tendsto_nhds_unique hlim2 hlim1
      have h2 : q₀.2 ≤ x.2 := by
        have hlim1 : Filter.Tendsto (fun n ↦ (q (φ n)).2) Filter.atTop (nhds q₀.2) :=
          (continuous_snd.tendsto q₀).comp hφ_lim
        have hlim2 : Filter.Tendsto (fun n ↦ (u (φ n)).2) Filter.atTop (nhds x.2) :=
          (continuous_snd.tendsto x).comp huφ
        exact le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall fun n ↦ hq2 (φ n))
      exact ⟨q₀, hq₀K, h1, h2⟩
    have hS_convex : Convex ℝ S := by
      rintro p₁ ⟨q₁, hq₁K, hp₁1, hp₁2⟩ p₂ ⟨q₂, hq₂K, hp₂1, hp₂2⟩ s t hs ht hst
      refine ⟨s • q₁ + t • q₂, hK_convex hq₁K hq₂K hs ht hst, ?_, ?_⟩
      · simp [hp₁1, hp₂1]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp₁2 hs) (mul_le_mul_of_nonneg_left hp₂2 ht)
    let x₀ : (Fin k → ℝ) × ℝ := (fun i ↦ (Γ i : ℝ), a)
    have hx₀_notMem : x₀ ∉ S := by
      rintro ⟨_, ⟨τ, hτP, rfl⟩, hfst, hsnd⟩
      let σ : 𝒳 → Fin k → ℝ≥0 := fun x i ↦
        if hx : x ∈ X then ⟨τ ⟨x, hx⟩ i, hτP.1 ⟨x, hx⟩ i⟩ else 0
      have hσ_cons : IsConsistentWith X w Γ σ := by
        rw [isConsistentWith_iff, isAssignment_iff]
        refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
        · apply NNReal.coe_injective
          rw [NNReal.coe_sum]
          convert hτP.2 ⟨x, hx⟩ using 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [σ, hx, ↓reduceDIte]
          rfl
        · apply NNReal.coe_injective
          rw [NNReal.coe_sum, ← Finset.sum_attach (s := X), ← Finset.univ_eq_attach]
          have hhi := congrFun hfst i
          convert hhi.symm using 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [σ, x.2, ↓reduceDIte]
          rfl
      have hcost : genAssignCost X c σ = ∑ i : Fin k, ∑ x : X, τ x i * c x.1 i := by
        unfold genAssignCost
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_attach (s := X), ← Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [σ, x.2, ↓reduceDIte]
        rfl
      have hle : genConstrainedCost X w c Γ ≤ a := by
        calc
          genConstrainedCost X w c Γ ≤ genAssignCost X c σ :=
            genConstrainedCost_le_genAssignCost hσ_cons
          _ = ∑ i : Fin k, ∑ x : X, τ x i * c x.1 i := hcost
          _ ≤ a := hsnd
      linarith
    obtain ⟨f, u, hfx₀, hfS⟩ :=
      geometric_hahn_banach_point_closed hS_convex hS_closed hx₀_notMem
    -- Decompose continuous linear functional `f` into `μ : Fin k → ℝ` and `β : ℝ`
    let μ : Fin k → ℝ := fun i ↦ f (Pi.single i 1, 0)
    let β : ℝ := f (0, 1)
    have hf_eval : ∀ (v : Fin k → ℝ) (r : ℝ), f (v, r) = (∑ i : Fin k, μ i * v i) + β * r := by
      intro v r
      have hv : (v, r) = (∑ i : Fin k, v i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
          r • ((0 : Fin k → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · ext j
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hv]
      rw [map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (μ i)
      · exact mul_comm r β
    -- Inhabit `K` using a consistent assignment `σ₀`
    obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
    let τ₀ : X → Fin k → ℝ := fun x i ↦ (σ₀ x.1 i : ℝ)
    have hτ₀P : τ₀ ∈ P := by
      refine ⟨fun x i ↦ NNReal.coe_nonneg _, fun x ↦ ?_⟩
      rw [← NNReal.coe_sum, isAssignment_iff.mp hσ₀.isAssignment x.1 x.2]
    have hΦτ₀_mem : Φ τ₀ ∈ K := ⟨τ₀, hτ₀P, rfl⟩
    have hΦτ₀_fst : (Φ τ₀).1 = fun i ↦ (Γ i : ℝ) := by
      ext i
      change ∑ x : X, (σ₀ x.1 i : ℝ) = (Γ i : ℝ)
      rw [← NNReal.coe_sum, ← hσ₀.sum_cluster i, Finset.univ_eq_attach]
      exact congrArg NNReal.toReal (Finset.sum_attach X fun x ↦ σ₀ x i)
    -- Show `β ≥ 0` using vertical rays in the epigraph `S`
    have hβ_nonneg : 0 ≤ β := by
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|f (Φ τ₀)| + |u| + 1) / (-β)
      have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have hmem : ((Φ τ₀).1, (Φ τ₀).2 + t) ∈ S := ⟨Φ τ₀, hΦτ₀_mem, rfl, by linarith⟩
      have hgt := hfS _ hmem
      have hadd : ((Φ τ₀).1, (Φ τ₀).2 + t) = Φ τ₀ + (0, t) := by
        apply Prod.ext
        · exact (add_zero (Φ τ₀).1).symm
        · rfl
      rw [hadd, map_add, hf_eval 0 t] at hgt
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hgt
      have hβt : β * t = -(|f (Φ τ₀)| + |u| + 1) := by
        dsimp only [t]
        have hne : β ≠ 0 := hneg.ne
        field_simp [hne]
      have habs1 : f (Φ τ₀) ≤ |f (Φ τ₀)| := le_abs_self _
      have habs2 : -|u| ≤ u := neg_abs_le _
      linarith
    -- Show `β > 0` because `Φ τ₀` shares the first coordinate of `x₀`
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβpos
      · exfalso
        have hmem : Φ τ₀ ∈ S := ⟨Φ τ₀, hΦτ₀_mem, rfl, le_rfl⟩
        have hgt := hfS _ hmem
        have h1 : f (Φ τ₀) = ∑ i : Fin k, μ i * (Γ i : ℝ) := by
          have := hf_eval (Φ τ₀).1 (Φ τ₀).2
          rw [Prod.mk.eta, hΦτ₀_fst, ← hβ0] at this
          simpa using this
        have h2 : f x₀ = ∑ i : Fin k, μ i * (Γ i : ℝ) := by
          have := hf_eval (fun i ↦ (Γ i : ℝ)) a
          rw [← hβ0] at this
          simpa [x₀] using this
        linarith
      · exact hβpos
    -- Construct dual variable `lam i = -(μ i / β)` and witness `dualObj > a`
    let lam : Fin k → ℝ := fun i ↦ -(μ i / β)
    have hex_i : ∀ x : X, ∃ i : Fin k, c x.1 i - lam i = dualMin hk c lam x.1 :=
      fun x ↦ exists_dualMin_eq hk c lam x.1
    choose idx hidx using hex_i
    let τ_min : X → Fin k → ℝ := fun x i ↦ if i = idx x then (w x.1 : ℝ) else 0
    have hτ_min_P : τ_min ∈ P := by
      refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [τ_min]
        split_ifs
        · exact NNReal.coe_nonneg _
        · exact le_rfl
      · simp [τ_min]
    have hΦ_min_mem : Φ τ_min ∈ S := ⟨Φ τ_min, ⟨τ_min, hτ_min_P, rfl⟩, rfl, le_rfl⟩
    have hgt : f x₀ < f (Φ τ_min) := hfx₀.trans (hfS _ hΦ_min_mem)
    rw [show f (Φ τ_min) = (∑ i : Fin k, μ i * (Φ τ_min).1 i) + β * (Φ τ_min).2 from by
      simpa using hf_eval (Φ τ_min).1 (Φ τ_min).2] at hgt
    rw [hf_eval (fun i ↦ (Γ i : ℝ)) a] at hgt
    have hval_min : (∑ i : Fin k, μ i * (Φ τ_min).1 i) + β * (Φ τ_min).2 =
        β * ∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x := by
      have h1 : ∑ i : Fin k, μ i * (Φ τ_min).1 i =
          ∑ x : X, (w x.1 : ℝ) * μ (idx x) := by
        change (∑ i : Fin k, μ i * ∑ x : X, τ_min x i) = _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [τ_min, mul_comm]
      have h2 : (Φ τ_min).2 = ∑ x : X, (w x.1 : ℝ) * c x.1 (idx x) := by
        change (∑ i : Fin k, ∑ x : X, τ_min x i * c x.1 i) = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [τ_min]
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_attach (s := X),
        ← Finset.univ_eq_attach, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← hidx x]
      dsimp only [lam]
      have hβne : β ≠ 0 := hβ_pos.ne'
      field_simp [hβne]
      ring
    rw [hval_min] at hgt
    have hval_x₀ : (∑ i : Fin k, μ i * (Γ i : ℝ)) + β * a =
        β * (a - ∑ i : Fin k, lam i * (Γ i : ℝ)) := by
      rw [mul_sub, Finset.mul_sum]
      have hsum : ∑ i : Fin k, μ i * (Γ i : ℝ) = -(∑ i : Fin k, β * (lam i * (Γ i : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [lam]
        have hβne : β ≠ 0 := hβ_pos.ne'
        field_simp [hβne]
      linarith
    rw [hval_x₀] at hgt
    have ha_lt_dual : a < dualObj hk X w c Γ lam := by
      unfold dualObj
      have hdiv : a - ∑ i : Fin k, lam i * (Γ i : ℝ) <
          ∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x :=
        lt_of_mul_lt_mul_left hgt hβ_pos.le
      linarith
    have hdual_le_D : dualObj hk X w c Γ lam ≤ D :=
      le_ciSup (bddAbove_dualObj hk hΓ) lam
    linarith
  · exact ciSup_le fun lam ↦ dualObj_le_genConstrainedCost hk hΓ lam

/-- Strong Kantorovich duality specialized to `constrainedCost`. -/
theorem constrainedCost_eq_iSup_dualObj {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (hk : 0 < k)
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} (z : ℕ) (C : Fin k → 𝒳) {Γ : Fin k → ℝ≥0}
    (hΓ : IsValidTarget X w Γ) :
    constrainedCost X w z C Γ =
      ⨆ lam : Fin k → ℝ, dualObj hk X w (fun x i ↦ dist x (C i) ^ z) Γ lam := by
  rw [← genConstrainedCost_dist_eq]
  exact genConstrainedCost_eq_iSup_dualObj hk (fun x i ↦ dist x (C i) ^ z) hΓ

/-- If two equal-total-weight sets `(X, w)` and `(T, v)` have dual-potential sums within `E` for
every `lam : Fin k → ℝ`, then their constrained clustering costs are within `E` for EVERY valid
target `Γ`. -/
theorem abs_genConstrainedCost_sub_le {𝒳 : Type*} {k : ℕ} (hk : 0 < k)
    {X T : Finset 𝒳} {w v : 𝒳 → ℝ≥0} {c : 𝒳 → Fin k → ℝ}
    (hW : totalWeight T v = totalWeight X w)
    {E : ℝ} (hE : ∀ lam : Fin k → ℝ,
      |(∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x) -
        (∑ s ∈ T, (v s : ℝ) * dualMin hk c lam s)| ≤ E)
    {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ) :
    |genConstrainedCost X w c Γ - genConstrainedCost T v c Γ| ≤ E := by
  have hΓT : IsValidTarget T v Γ := by
    rw [isValidTarget_iff] at hΓ ⊢
    exact hΓ.trans hW.symm
  rw [genConstrainedCost_eq_iSup_dualObj hk c hΓ, genConstrainedCost_eq_iSup_dualObj hk c hΓT]
  have hbddX := bddAbove_dualObj hk (c := c) hΓ
  have hbddT := bddAbove_dualObj hk (c := c) hΓT
  have hdiff : ∀ lam : Fin k → ℝ, |dualObj hk X w c Γ lam - dualObj hk T v c Γ lam| ≤ E := by
    intro lam
    have hsub : dualObj hk X w c Γ lam - dualObj hk T v c Γ lam =
        (∑ x ∈ X, (w x : ℝ) * dualMin hk c lam x) -
          (∑ s ∈ T, (v s : ℝ) * dualMin hk c lam s) := by
      unfold dualObj
      ring
    rw [hsub]
    exact hE lam
  have h1 : (⨆ lam, dualObj hk X w c Γ lam) ≤ (⨆ lam, dualObj hk T v c Γ lam) + E := by
    refine ciSup_le fun lam ↦ ?_
    have hle := (abs_le.mp (hdiff lam)).2
    have hsup := le_ciSup hbddT lam
    linarith
  have h2 : (⨆ lam, dualObj hk T v c Γ lam) ≤ (⨆ lam, dualObj hk X w c Γ lam) + E := by
    refine ciSup_le fun lam ↦ ?_
    have hle := (abs_le.mp (hdiff lam)).1
    have hsup := le_ciSup hbddX lam
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Truncated cost relative to an approximate center map `a : 𝒳 → 𝒳`: snaps `dist x (C i)^z` to
`dist (a x) (C i)^z` whenever `dist (a x) (C i) ≥ (4z / ε) · dist x (a x)`. -/
noncomputable def truncCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (a : 𝒳 → 𝒳) (z : ℕ) (ε : ℝ)
    (C : Fin k → 𝒳) (x : 𝒳) (i : Fin k) : ℝ :=
  if (4 * (z : ℝ) / ε) * dist x (a x) ≤ dist (a x) (C i) then
    dist (a x) (C i) ^ z
  else
    dist x (C i) ^ z

/-- Uniform deviation constant `K_{z, ε}` bounding `|truncCost - dist(a x, C i)^z|` in terms of
`dist(x, a x)^z`. -/
noncomputable def truncBoundConst (z : ℕ) (ε : ℝ) : ℝ :=
  if z = 1 then 1 else 16 / ε + 1

theorem truncBoundConst_pos {z : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < truncBoundConst z ε := by
  unfold truncBoundConst
  split_ifs <;> positivity

theorem one_le_truncBoundConst {z : ℕ} {ε : ℝ} (hε : 0 < ε) : 1 ≤ truncBoundConst z ε := by
  unfold truncBoundConst
  split_ifs
  · exact le_rfl
  · have : 0 ≤ 16 / ε := by positivity
    linarith

theorem truncCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (a : 𝒳 → 𝒳) (z : ℕ) (ε : ℝ)
    (C : Fin k → 𝒳) (x : 𝒳) (i : Fin k) :
    0 ≤ truncCost a z ε C x i := by
  unfold truncCost
  split_ifs <;> positivity

/-- Pointwise `(1 ± ε / 3)` multiplicative equivalence between `truncCost` and `dist x (C i)^z`
for `z ∈ {1, 2}` and `0 < ε ≤ 1 / 2`. -/
theorem truncCost_approx {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (a : 𝒳 → 𝒳) {z : ℕ}
    (hz : z = 1 ∨ z = 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : Fin k → 𝒳) (x : 𝒳) (i : Fin k) :
    (1 - ε / 3) * truncCost a z ε C x i ≤ dist x (C i) ^ z ∧
    dist x (C i) ^ z ≤ (1 + ε / 3) * truncCost a z ε C x i := by
  unfold truncCost
  split_ifs with hfar
  · have htri1 : dist x (C i) ≤ dist x (a x) + dist (a x) (C i) := dist_triangle x (a x) (C i)
    have htri2 : dist (a x) (C i) ≤ dist (a x) x + dist x (C i) := dist_triangle (a x) x (C i)
    rw [dist_comm (a x) x] at htri2
    have hd_nn : 0 ≤ dist (a x) (C i) := dist_nonneg
    rcases hz with rfl | rfl
    · have h4 : (4 / ε) * dist x (a x) ≤ dist (a x) (C i) := by
        simpa only [Nat.cast_one, mul_one] using hfar
      have hsmall : dist x (a x) ≤ (ε / 4) * dist (a x) (C i) := by
        have hmul := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ ε / 4 by positivity)
        have hcancel : (ε / 4) * ((4 / ε) * dist x (a x)) = dist x (a x) := by
          field_simp [hε0.ne']
        linarith
      simp only [pow_one]
      constructor <;> nlinarith
    · have h8 : (8 / ε) * dist x (a x) ≤ dist (a x) (C i) := by
        have hcast : (4 * ((2 : ℕ) : ℝ) / ε) * dist x (a x) = (8 / ε) * dist x (a x) := by
          push_cast; ring
        linarith
      have hsmall : dist x (a x) ≤ (ε / 8) * dist (a x) (C i) := by
        have hmul := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ ε / 8 by positivity)
        have hcancel : (ε / 8) * ((8 / ε) * dist x (a x)) = dist x (a x) := by
          field_simp [hε0.ne']
        linarith
      have hlo : (1 - ε / 8) * dist (a x) (C i) ≤ dist x (C i) := by linarith
      have hhi : dist x (C i) ≤ (1 + ε / 8) * dist (a x) (C i) := by linarith
      have hlo_nn : 0 ≤ (1 - ε / 8) * dist (a x) (C i) := mul_nonneg (by linarith) hd_nn
      have hsq1 : ((1 - ε / 8) * dist (a x) (C i)) ^ 2 ≤ dist x (C i) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := C i)]
      have hsq2 : dist x (C i) ^ 2 ≤ ((1 + ε / 8) * dist (a x) (C i)) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := C i)]
      have hc1 : 1 - ε / 3 ≤ (1 - ε / 8) ^ 2 := by nlinarith
      have hc2 : (1 + ε / 8) ^ 2 ≤ 1 + ε / 3 := by nlinarith
      constructor
      · calc
          (1 - ε / 3) * dist (a x) (C i) ^ 2 ≤ (1 - ε / 8) ^ 2 * dist (a x) (C i) ^ 2 :=
            mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
          _ = ((1 - ε / 8) * dist (a x) (C i)) ^ 2 := by ring
          _ ≤ dist x (C i) ^ 2 := hsq1
      · calc
          dist x (C i) ^ 2 ≤ ((1 + ε / 8) * dist (a x) (C i)) ^ 2 := hsq2
          _ = (1 + ε / 8) ^ 2 * dist (a x) (C i) ^ 2 := by ring
          _ ≤ (1 + ε / 3) * dist (a x) (C i) ^ 2 :=
            mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  · constructor <;> nlinarith [pow_nonneg (dist_nonneg (x := x) (y := C i)) z]

/-- Uniform deviation bound: `|truncCost - dist(a x, C i)^z| ≤ K_{z, ε} · dist(x, a x)^z` for all
centers `C i` regardless of how far `C i` lies from `a x`. -/
theorem abs_truncCost_sub_ref_le {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (a : 𝒳 → 𝒳) {z : ℕ}
    (hz : z = 1 ∨ z = 2) {ε : ℝ} (hε0 : 0 < ε) (C : Fin k → 𝒳) (x : 𝒳) (i : Fin k) :
    |truncCost a z ε C x i - dist (a x) (C i) ^ z| ≤
      truncBoundConst z ε * dist x (a x) ^ z := by
  unfold truncCost
  by_cases hfar : (4 * (z : ℝ) / ε) * dist x (a x) ≤ dist (a x) (C i)
  · simp only [hfar, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (truncBoundConst_pos hε0).le (pow_nonneg dist_nonneg z)
  · simp only [hfar, ↓reduceIte]
    have hlt : dist (a x) (C i) < (4 * (z : ℝ) / ε) * dist x (a x) := lt_of_not_ge hfar
    have htri1 : dist x (C i) ≤ dist x (a x) + dist (a x) (C i) := dist_triangle x (a x) (C i)
    have htri2 : dist (a x) (C i) ≤ dist (a x) x + dist x (C i) := dist_triangle (a x) x (C i)
    rw [dist_comm (a x) x] at htri2
    rcases hz with rfl | rfl
    · unfold truncBoundConst
      simp only [↓reduceIte, pow_one, one_mul, abs_le]
      exact ⟨by linarith, by linarith⟩
    · unfold truncBoundConst
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      have hbd : dist (a x) (C i) ≤ (8 / ε) * dist x (a x) := by
        have hcast : (4 * ((2 : ℕ) : ℝ) / ε) * dist x (a x) = (8 / ε) * dist x (a x) := by
          push_cast; ring
        linarith
      have hdiff : |dist x (C i) - dist (a x) (C i)| ≤ dist x (a x) := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hsum : dist x (C i) + dist (a x) (C i) ≤ (16 / ε + 1) * dist x (a x) := by
        have hring : (16 / ε + 1) * dist x (a x) =
            2 * (8 / ε * dist x (a x)) + dist x (a x) := by ring
        linarith
      have hfac : |dist x (C i) ^ 2 - dist (a x) (C i) ^ 2| =
          |dist x (C i) - dist (a x) (C i)| * (dist x (C i) + dist (a x) (C i)) := by
        have hnn : 0 ≤ dist x (C i) + dist (a x) (C i) := add_nonneg dist_nonneg dist_nonneg
        rw [show dist x (C i) ^ 2 - dist (a x) (C i) ^ 2 =
          (dist x (C i) - dist (a x) (C i)) * (dist x (C i) + dist (a x) (C i)) by ring,
          abs_mul, abs_of_nonneg hnn]
      rw [hfac]
      calc
        |dist x (C i) - dist (a x) (C i)| * (dist x (C i) + dist (a x) (C i))
            ≤ dist x (a x) * ((16 / ε + 1) * dist x (a x)) :=
          mul_le_mul hdiff hsum (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
        _ = (16 / ε + 1) * dist x (a x) ^ 2 := by ring

theorem truncCost_congr {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {a₁ a₂ : 𝒳 → 𝒳} {z : ℕ} {ε : ℝ}
    (C : Fin k → 𝒳) {x : 𝒳} (h : a₁ x = a₂ x) (i : Fin k) :
    truncCost a₁ z ε C x i = truncCost a₂ z ε C x i := by
  unfold truncCost
  rw [h]

theorem dualMin_congr {𝒳 : Type*} {k : ℕ} (hk : 0 < k) {c₁ c₂ : 𝒳 → Fin k → ℝ}
    (lam : Fin k → ℝ) {x₁ x₂ : 𝒳} (h : ∀ i : Fin k, c₁ x₁ i = c₂ x₂ i) :
    dualMin hk c₁ lam x₁ = dualMin hk c₂ lam x₂ := by
  unfold dualMin
  exact Finset.inf'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) rfl fun i _ ↦ by rw [h i]

/-- Uniform bound on `|dualMin(truncCost) - dualMin(refCost)|` for all dual potentials `lam`. -/
theorem abs_dualMin_truncCost_sub_ref_le {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (hk : 0 < k)
    (a : 𝒳 → 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) {ε : ℝ} (hε0 : 0 < ε)
    (C : Fin k → 𝒳) (lam : Fin k → ℝ) (x : 𝒳) :
    |dualMin hk (truncCost a z ε C) lam x -
      dualMin hk (fun y i ↦ dist (a y) (C i) ^ z) lam x| ≤
      truncBoundConst z ε * dist x (a x) ^ z :=
  abs_dualMin_sub_le hk _ _ lam x fun i ↦ abs_truncCost_sub_ref_le a hz hε0 C x i

end Papers.arxiv_2305_16890
