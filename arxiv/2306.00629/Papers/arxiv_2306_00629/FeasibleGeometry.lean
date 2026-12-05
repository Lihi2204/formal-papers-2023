module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2306_00629.CMDP
public import Papers.arxiv_2306_00629.ConvexAnalysis

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Polyhedral Feasible Geometry, Normal Cones, and Strict Slater Condition

Formalization of the polyhedral normal cone decomposition
$N_{\mathcal{F}}(\boldsymbol{\mu}) = \mathcal{U} + \mathcal{C}(\boldsymbol{\mu}) +
\mathcal{E}(\boldsymbol{\mu})$ (for arbitrary $\boldsymbol{\mu} \in \mathcal{F}$), the
polyhedral Moreau–Rockafellar sum rule (`\label{app:thm:moreau-rockafeller}`, second part, and
Section 3.2 Footnote 1), and the strict Slater condition characterizing $\mathbf{relint}\,
\mathcal{M}$ and $\mathbf{relint}\,\mathcal{F}$ in Schlaginhaufen and Kamgarpour, *"Identifiability
and Generalizability in Constrained Inverse Reinforcement Learning"* (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.negBasisVec`, `Papers.arxiv_2306_00629.activeSafetyIdx`,
  `Papers.arxiv_2306_00629.activeNonnegIdx`, `Papers.arxiv_2306_00629.activeCostCone`,
  `Papers.arxiv_2306_00629.activeNonnegCone`: active safety and nonnegativity constraint index
  sets and conic hulls $\mathcal{C}(\boldsymbol{\mu}), \mathcal{E}(\boldsymbol{\mu})$.
- `Papers.arxiv_2306_00629.normalCone_feasibleSet_eq`: exact normal cone decomposition
  $N_{\mathcal{F}}(\boldsymbol{\mu}) = \mathcal{U} + \mathcal{C}(\boldsymbol{\mu}) +
  \mathcal{E}(\boldsymbol{\mu})$.
- `Papers.arxiv_2306_00629.subdifferential_add_erealIndicator_feasibleSet_eq`,
  `Papers.arxiv_2306_00629.subdiffOn_add_normalCone_eq_subdiffOn`: polyhedral Moreau–Rockafellar
  sum rule on $\mathcal{F}$ under $\mathcal{F} \cap \mathbf{relint}(\mathbf{dom}\,h) \neq
  \emptyset$.
- `Papers.arxiv_2306_00629.HasStrictSlater`,
  `Papers.arxiv_2306_00629.mem_relint_feasibleSet_iff`,
  `Papers.arxiv_2306_00629.mem_relint_bellmanFlowSet_iff_pos`,
  `Papers.arxiv_2306_00629.mem_relbd_bellmanFlowSet_iff_exists_zero`: strict Slater condition
  and exact relative interior/boundary characterizations of $\mathcal{F}$ and $\mathcal{M}$.

## Source correspondence

- Section 3.2 (`\label{ass:slater}` and Footnote 1): `HasStrictSlater`,
  `subdifferential_add_erealIndicator_feasibleSet_eq`,
  `exists_relint_nonempty_not_hasStrictSlater`.
- Section 4.2 and Appendix C.1: `activeSafetyIdx`, `activeNonnegIdx`, `activeCostCone`,
  `activeNonnegCone`, `normalCone_feasibleSet_eq`,
  `subdifferential_add_erealIndicator_feasibleSet_eq`, `subdiffOn_add_normalCone_eq_subdiffOn`.
- Appendix B.1:
  `mem_relint_bellmanFlowSet_iff_pos`, `mem_relbd_bellmanFlowSet_iff_exists_zero`.

## Formalization Notes

- Assumption 3.2: literally assumes $\mathbf{relint}\,\mathcal{F} \neq
  \emptyset$, which is equivalent to $\mathcal{F} \neq \emptyset$ (`relint_nonempty_iff_nonempty`)
  and does not imply strict positivity of $\boldsymbol{\mu}$ or strict slackness of constraints
  (`exists_relint_nonempty_not_hasStrictSlater`); `HasStrictSlater` supplies the intended strict
  feasibility condition.
- Appendix C.1 / Theorem 4.5 / Footnote 1: `normalCone_feasibleSet_eq` holds unconditionally on
  $\mathcal{F}$ without Slater's condition, and the polyhedral Moreau–Rockafellar sum rule holds
  under $\mathcal{F} \cap \mathbf{relint}(\mathbf{dom}\,f) \neq \emptyset$.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric Set TauCeti
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Active Constraint Cones and Polyhedral Normal Cone of `feasibleSet` -/

section PolyhedralNormalCone

variable {S A K : Type*}

/-- Negated standard basis vector $-\mathbf{e}_{s,a} \in \mathbb{R}^{\mathcal{S} \times
\mathcal{A}}$, defined classically without requiring decidable equality in callers. -/
def negBasisVec (sa : S × A) : EuclideanSpace ℝ (S × A) :=
  toEuclid (fun sa' : S × A ↦ -kronDelta sa' sa)

/-- Definitional unfolding of `negBasisVec`. -/
lemma negBasisVec_def (sa : S × A) :
    negBasisVec sa = toEuclid (fun sa' : S × A ↦ -kronDelta sa' sa) := rfl

/-- Coordinate evaluation of `negBasisVec` using decidable equality. -/
@[simp, grind =] lemma negBasisVec_apply [DecidableEq S] [DecidableEq A] (sa sa' : S × A) :
    negBasisVec sa sa' = if sa' = sa then (-1 : ℝ) else 0 := by
  simp only [negBasisVec_def, toEuclid_apply, kronDelta_eq]
  split_ifs <;> simp

/-- Relation `negBasisVec sa = -basisVec sa` when `[DecidableEq]` is available. -/
lemma negBasisVec_eq_neg_basisVec [DecidableEq S] [DecidableEq A] (sa : S × A) :
    negBasisVec sa = -basisVec sa := by
  ext sa'
  simp [negBasisVec_apply, basisVec_apply]
  split_ifs <;> ring

/-- Inner product with `negBasisVec sa` on the left extracts `-x sa`. -/
@[simp, grind =] lemma inner_negBasisVec_left [Fintype S] [Fintype A] (sa : S × A)
    (x : EuclideanSpace ℝ (S × A)) : ⟪negBasisVec sa, x⟫_ℝ = -x sa := by
  classical
  rw [negBasisVec_eq_neg_basisVec, inner_neg_left, inner_basisVec_left]

/-- Inner product with `negBasisVec sa` on the right extracts `-x sa`. -/
@[simp, grind =] lemma inner_negBasisVec_right [Fintype S] [Fintype A]
    (x : EuclideanSpace ℝ (S × A)) (sa : S × A) : ⟪x, negBasisVec sa⟫_ℝ = -x sa := by
  rw [real_inner_comm, inner_negBasisVec_left]

/-- Active safety constraint index set $\mathcal{I}(\boldsymbol{\mu}) = \{k : \langle
\mathbf{\Psi}_k, \boldsymbol{\mu} \rangle = b_k\}$. -/
def activeSafetyIdx [Fintype S] [Fintype A] (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : Set K :=
  {k : K | ⟪Ψ k, μ⟫_ℝ = b k}

/-- Definitional unfolding of `activeSafetyIdx`. -/
lemma activeSafetyIdx_def [Fintype S] [Fintype A] (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    activeSafetyIdx Ψ b μ = {k : K | ⟪Ψ k, μ⟫_ℝ = b k} := rfl

/-- Membership characterization of `activeSafetyIdx`. -/
@[simp, grind =] lemma mem_activeSafetyIdx_iff [Fintype S] [Fintype A]
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b : K → ℝ} {μ : EuclideanSpace ℝ (S × A)} {k : K} :
    k ∈ activeSafetyIdx Ψ b μ ↔ ⟪Ψ k, μ⟫_ℝ = b k := Iff.rfl

/-- Active nonnegativity index set $\mathcal{J}(\boldsymbol{\mu}) = \{(s, a) :
\boldsymbol{\mu}(s, a) = 0\}$. -/
def activeNonnegIdx (μ : EuclideanSpace ℝ (S × A)) : Set (S × A) :=
  {sa : S × A | μ sa = 0}

/-- Definitional unfolding of `activeNonnegIdx`. -/
lemma activeNonnegIdx_def (μ : EuclideanSpace ℝ (S × A)) :
    activeNonnegIdx μ = {sa : S × A | μ sa = 0} := rfl

/-- Membership characterization of `activeNonnegIdx`. -/
@[simp, grind =] lemma mem_activeNonnegIdx_iff {μ : EuclideanSpace ℝ (S × A)} {sa : S × A} :
    sa ∈ activeNonnegIdx μ ↔ μ sa = 0 := Iff.rfl

/-- Conic hull $\mathcal{C}(\boldsymbol{\mu}) = \mathrm{cone}(\{\mathbf{\Psi}_k\}_{k \in
\mathcal{I}(\boldsymbol{\mu})})$. -/
def activeCostCone [Fintype S] [Fintype A] (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  (PointedCone.hull ℝ (Ψ '' activeSafetyIdx Ψ b μ) : Set (EuclideanSpace ℝ (S × A)))

/-- Definitional unfolding of `activeCostCone`. -/
lemma activeCostCone_def [Fintype S] [Fintype A] (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    activeCostCone Ψ b μ =
      (PointedCone.hull ℝ (Ψ '' activeSafetyIdx Ψ b μ) : Set (EuclideanSpace ℝ (S × A))) := rfl

/-- Conic hull $\mathcal{E}(\boldsymbol{\mu}) = \mathrm{cone}(\{-\mathbf{e}_{s,a}\}_{(s,a) \in
\mathcal{J}(\boldsymbol{\mu})})$. -/
def activeNonnegCone (μ : EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  (PointedCone.hull ℝ (negBasisVec '' activeNonnegIdx μ) : Set (EuclideanSpace ℝ (S × A)))

/-- Definitional unfolding of `activeNonnegCone`. -/
lemma activeNonnegCone_def (μ : EuclideanSpace ℝ (S × A)) :
    activeNonnegCone μ =
      (PointedCone.hull ℝ (negBasisVec '' activeNonnegIdx μ) :
        Set (EuclideanSpace ℝ (S × A))) := rfl

/-- When no safety constraints are active, `activeCostCone Ψ b μ = {0}`. -/
lemma activeCostCone_eq_singleton_zero [Fintype S] [Fintype A]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {μ : EuclideanSpace ℝ (S × A)}
    (hact : activeSafetyIdx Ψ b μ = ∅) :
    activeCostCone Ψ b μ = {0} := by
  simp [activeCostCone, hact]

/-- When all coordinates are strictly positive, `activeNonnegCone μ = {0}`. -/
lemma activeNonnegCone_eq_singleton_zero {μ : EuclideanSpace ℝ (S × A)} (hpos : ∀ sa, 0 < μ sa) :
    activeNonnegCone μ = {0} := by
  have hact : activeNonnegIdx μ = ∅ := Set.eq_empty_of_forall_notMem fun sa h ↦ (hpos sa).ne' h
  simp [activeNonnegCone, hact]

private lemma set_coe_sup_pointedCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C₁ C₂ : PointedCone ℝ E) :
    ((C₁ ⊔ C₂ : PointedCone ℝ E) : Set E) = (C₁ : Set E) + (C₂ : Set E) := by
  ext x
  rw [SetLike.mem_coe, Submodule.mem_sup, Set.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩

private def tangentNormalCone [Fintype S] [Fintype A] (P : S → A → PMF S)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (γ : ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : PointedCone ℝ (EuclideanSpace ℝ (S × A)) :=
  ((potentialShapingSubspace P γ : PointedCone ℝ (EuclideanSpace ℝ (S × A))) ⊔
    PointedCone.hull ℝ (Ψ '' activeSafetyIdx Ψ b μ)) ⊔
    PointedCone.hull ℝ (negBasisVec '' activeNonnegIdx μ)

private lemma tangentNormalCone_coe [Fintype S] [Fintype A] (P : S → A → PMF S)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (γ : ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    (tangentNormalCone P Ψ b γ μ : Set (EuclideanSpace ℝ (S × A))) =
      (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
        activeCostCone Ψ b μ + activeNonnegCone μ := by
  unfold tangentNormalCone activeCostCone activeNonnegCone
  rw [set_coe_sup_pointedCone, set_coe_sup_pointedCone]
  rfl

private lemma potentialShapingPointedCone_eq_hull [Finite S] (P : S → A → PMF S) (γ : ℝ) :
    (potentialShapingSubspace P γ : PointedCone ℝ (EuclideanSpace ℝ (S × A))) =
      PointedCone.hull ℝ (Set.range (flowCol P γ) ∪ Set.range (fun s' ↦ -flowCol P γ s')) := by
  cases nonempty_fintype S
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [PointedCone.mem_ofSubmodule_iff, mem_potentialShapingSubspace_iff] at hu
    obtain ⟨η, rfl⟩ := hu
    refine Submodule.sum_mem _ fun s' _ ↦ ?_
    by_cases hη : 0 ≤ η s'
    · exact PointedCone.smul_mem _ hη (PointedCone.subset_hull (Or.inl ⟨s', rfl⟩))
    · have hη_pos : 0 ≤ -η s' := neg_nonneg.2 (le_of_not_ge hη)
      have heq : η s' • flowCol P γ s' = (-η s') • (-flowCol P γ s') := by simp
      rw [heq]
      exact PointedCone.smul_mem _ hη_pos (PointedCone.subset_hull (Or.inr ⟨s', rfl⟩))
  · refine Submodule.span_le.2 ?_
    rintro _ (⟨s', rfl⟩ | ⟨s', rfl⟩)
    · exact PointedCone.mem_ofSubmodule_iff.2 (Submodule.subset_span ⟨s', rfl⟩)
    · exact PointedCone.mem_ofSubmodule_iff.2 (neg_mem (Submodule.subset_span ⟨s', rfl⟩))

private lemma tangentNormalCone_fg [Fintype S] [Fintype A] [Finite K] (P : S → A → PMF S)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (γ : ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : (tangentNormalCone P Ψ b γ μ).FG := by
  have hU : (potentialShapingSubspace P γ : PointedCone ℝ (EuclideanSpace ℝ (S × A))).FG := by
    rw [potentialShapingPointedCone_eq_hull]
    have hfin : (Set.range (flowCol P γ) ∪ Set.range (fun s' ↦ -flowCol P γ s')).Finite :=
      (Set.finite_range _).union (Set.finite_range _)
    exact ⟨hfin.toFinset, by simp⟩
  have hC : (PointedCone.hull ℝ (Ψ '' activeSafetyIdx Ψ b μ)).FG := by
    have hfin : (Ψ '' activeSafetyIdx Ψ b μ).Finite := (Set.toFinite _).image Ψ
    exact ⟨hfin.toFinset, by simp⟩
  have hE : (PointedCone.hull ℝ (negBasisVec '' activeNonnegIdx μ)).FG := by
    have hfin : (negBasisVec '' activeNonnegIdx μ).Finite := (Set.toFinite _).image negBasisVec
    exact ⟨hfin.toFinset, by simp⟩
  exact (hU.sup hC).sup hE

/-- Small feasible step lemma: at any $\boldsymbol{\mu} \in \mathcal{F}$, any direction `v`
preserving Bellman flow and satisfying $\langle \mathbf{\Psi}_k, v \rangle \le 0$ for active
$k$ and $v(s, a) \ge 0$ for active $(s, a)$ admits $t > 0$ with $\boldsymbol{\mu} + t v \in
\mathcal{F}$. -/
theorem exists_pos_smul_add_mem_feasibleSet [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    {v : EuclideanSpace ℝ (S × A)}
    (hflow : ∀ s' : S, ⟪flowCol P γ s', v⟫_ℝ = 0)
    (hactK : ∀ k ∈ activeSafetyIdx Ψ b μ, ⟪Ψ k, v⟫_ℝ ≤ 0)
    (hactSA : ∀ sa ∈ activeNonnegIdx μ, 0 ≤ v sa) :
    ∃ t : ℝ, 0 < t ∧ μ + t • v ∈ feasibleSet P ν₀ γ Ψ b := by
  classical
  cases nonempty_fintype K
  have h_pos_sa : ∀ sa : S × A, ∃ t : ℝ, 0 < t ∧ ∀ r ∈ Set.Icc (0 : ℝ) t, 0 ≤ (μ + r • v) sa :=
    fun sa ↦ by
      by_cases hsa : sa ∈ activeNonnegIdx μ
      · refine ⟨1, one_pos, fun r hr ↦ ?_⟩
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_activeNonnegIdx_iff.1 hsa, zero_add]
        exact mul_nonneg hr.1 (hactSA sa hsa)
      · have hμ_pos : 0 < μ sa := lt_of_le_of_ne (hμ.1.1 sa) (Ne.symm hsa)
        by_cases hv : 0 ≤ v sa
        · refine ⟨1, one_pos, fun r hr ↦ ?_⟩
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact add_nonneg hμ_pos.le (mul_nonneg hr.1 hv)
        · have hv_neg : v sa < 0 := lt_of_not_ge hv
          have ht : 0 < μ sa / (-v sa) := div_pos hμ_pos (neg_pos.2 hv_neg)
          refine ⟨μ sa / (-v sa), ht, fun r hr ↦ ?_⟩
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hmul : r * (-v sa) ≤ μ sa := (le_div_iff₀ (neg_pos.2 hv_neg)).1 hr.2
          linarith
  have h_pos_K : ∀ k : K, ∃ t : ℝ, 0 < t ∧ ∀ r ∈ Set.Icc (0 : ℝ) t, ⟪Ψ k, μ + r • v⟫_ℝ ≤ b k :=
    fun k ↦ by
      by_cases hk : k ∈ activeSafetyIdx Ψ b μ
      · refine ⟨1, one_pos, fun r hr ↦ ?_⟩
        rw [inner_add_right, real_inner_smul_right, mem_activeSafetyIdx_iff.1 hk]
        nlinarith [hr.1, hactK k hk]
      · have hk_ne : ⟪Ψ k, μ⟫_ℝ ≠ b k := hk
        have hslack : 0 < b k - ⟪Ψ k, μ⟫_ℝ :=
          sub_pos.2 (lt_of_le_of_ne (hμ.2 k) hk_ne)
        by_cases hkv : ⟪Ψ k, v⟫_ℝ ≤ 0
        · refine ⟨1, one_pos, fun r hr ↦ ?_⟩
          rw [inner_add_right, real_inner_smul_right]
          nlinarith [hr.1, hkv, hslack]
        · have hkv_pos : 0 < ⟪Ψ k, v⟫_ℝ := lt_of_not_ge hkv
          have ht : 0 < (b k - ⟪Ψ k, μ⟫_ℝ) / ⟪Ψ k, v⟫_ℝ := div_pos hslack hkv_pos
          refine ⟨(b k - ⟪Ψ k, μ⟫_ℝ) / ⟪Ψ k, v⟫_ℝ, ht, fun r hr ↦ ?_⟩
          rw [inner_add_right, real_inner_smul_right]
          have hmul : r * ⟪Ψ k, v⟫_ℝ ≤ b k - ⟪Ψ k, μ⟫_ℝ := (le_div_iff₀ hkv_pos).1 hr.2
          linarith
  choose tSA htSA hstepSA using h_pos_sa
  choose tK htK hstepK using h_pos_K
  let Sset : Finset ℝ :=
    insert 1 ((Finset.univ.image tSA) ∪ (Finset.univ.image tK))
  have hS_ne : Sset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let t : ℝ := Sset.min' hS_ne
  have ht_pos : 0 < t := by
    refine (Finset.lt_min'_iff Sset hS_ne).2 fun x hx ↦ ?_
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact one_pos
    · rcases Finset.mem_union.1 hx' with hxSA | hxK
      · rcases Finset.mem_image.1 hxSA with ⟨sa, _, rfl⟩
        exact htSA sa
      · rcases Finset.mem_image.1 hxK with ⟨k, _, rfl⟩
        exact htK k
  refine ⟨t, ht_pos, ⟨⟨fun sa ↦ hstepSA sa t ⟨ht_pos.le, ?_⟩, fun s' ↦ ?_⟩, fun k ↦ ?_⟩⟩
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ sa))))
  · rw [inner_add_right, real_inner_smul_right, hflow s', mul_zero, add_zero]
    exact hμ.1.2 s'
  · exact hstepK k t ⟨ht_pos.le, Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))⟩

/-- Normal cone of a polyhedral feasible set `feasibleSet P ν₀ γ Ψ b` decomposes unconditionally
as $N_{\mathcal{F}}(\boldsymbol{\mu}) = \mathcal{U} + \mathcal{C}(\boldsymbol{\mu}) +
\mathcal{E}(\boldsymbol{\mu})$ at every $\boldsymbol{\mu} \in \mathcal{F}$. -/
theorem normalCone_feasibleSet_eq [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b) :
    normalCone (feasibleSet P ν₀ γ Ψ b) μ =
      (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
        activeCostCone Ψ b μ + activeNonnegCone μ := by
  rw [← tangentNormalCone_coe]
  let E := EuclideanSpace ℝ (S × A)
  let F := feasibleSet P ν₀ γ Ψ b
  let Ncone := tangentNormalCone P Ψ b γ μ
  let NC : PointedCone ℝ E :=
    { carrier := normalCone F μ
      add_mem' := fun {a b} hx hy ν hν ↦ by
        have h1 : ⟪a, ν - μ⟫_ℝ ≤ 0 := hx ν hν
        have h2 : ⟪b, ν - μ⟫_ℝ ≤ 0 := hy ν hν
        change ⟪a + b, ν - μ⟫_ℝ ≤ 0
        rw [inner_add_left]
        exact add_nonpos h1 h2
      zero_mem' := fun ν _ ↦ by
        change ⟪(0 : E), ν - μ⟫_ℝ ≤ 0
        simp
      smul_mem' := fun c {a} hx ν hν ↦ by
        have h1 : ⟪a, ν - μ⟫_ℝ ≤ 0 := hx ν hν
        change ⟪(c : ℝ) • a, ν - μ⟫_ℝ ≤ 0
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos c.2 h1 }
  have hsub_le : (Ncone : Set E) ⊆ normalCone F μ := by
    change Ncone ≤ NC
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [potentialShapingPointedCone_eq_hull, Submodule.span_le]
      rintro _ (⟨s', rfl⟩ | ⟨s', rfl⟩) ν hν
      · change ⟪flowCol P γ s', ν - μ⟫_ℝ ≤ 0
        rw [inner_sub_right, hν.1.2 s', hμ.1.2 s', sub_self]
      · change ⟪-flowCol P γ s', ν - μ⟫_ℝ ≤ 0
        rw [inner_neg_left, inner_sub_right, hν.1.2 s', hμ.1.2 s', sub_self, neg_zero]
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩ ν hν
      change ⟪Ψ k, ν - μ⟫_ℝ ≤ 0
      rw [inner_sub_right, mem_activeSafetyIdx_iff.1 hk]
      exact sub_nonpos.2 (hν.2 k)
    · rw [Submodule.span_le]
      rintro _ ⟨sa, hsa, rfl⟩ ν hν
      change ⟪negBasisVec sa, ν - μ⟫_ℝ ≤ 0
      rw [inner_negBasisVec_left, PiLp.sub_apply, mem_activeNonnegIdx_iff.1 hsa, sub_zero]
      exact neg_nonpos.2 (hν.1.1 sa)
  refine Subset.antisymm (fun h hh ↦ ?_) hsub_le
  by_contra hnot
  obtain ⟨φ, hφ_nonneg, hφ_lt⟩ :=
    (tangentNormalCone_fg P Ψ b γ μ).exists_cone_dual_nonneg_and_lt_zero hnot
  let φc : StrongDual ℝ E := ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
  let d : E := (InnerProductSpace.toDual ℝ E).symm φc
  have hd_apply : ∀ y : E, ⟪d, y⟫_ℝ = φ y := fun y ↦ by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  let v : E := -d
  have hflow_v : ∀ s' : S, ⟪flowCol P γ s', v⟫_ℝ = 0 := fun s' ↦ by
    have h1 : flowCol P γ s' ∈ Ncone :=
      Submodule.mem_sup_left (Submodule.mem_sup_left ((PointedCone.mem_ofSubmodule_iff).2
        (Submodule.subset_span ⟨s', rfl⟩)))
    have h2 : -flowCol P γ s' ∈ Ncone :=
      Submodule.mem_sup_left (Submodule.mem_sup_left ((PointedCone.mem_ofSubmodule_iff).2
        (neg_mem (Submodule.subset_span ⟨s', rfl⟩))))
    have hp1 : 0 ≤ ⟪d, flowCol P γ s'⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ h1
    have hp2 : 0 ≤ ⟪d, -flowCol P γ s'⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ h2
    rw [inner_neg_right] at hp2
    rw [inner_neg_right, real_inner_comm]
    linarith
  have hactK_v : ∀ k ∈ activeSafetyIdx Ψ b μ, ⟪Ψ k, v⟫_ℝ ≤ 0 := fun k hk ↦ by
    have hk_mem : Ψ k ∈ Ncone :=
      Submodule.mem_sup_left (Submodule.mem_sup_right (PointedCone.subset_hull ⟨k, hk, rfl⟩))
    have hnonneg : 0 ≤ ⟪d, Ψ k⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ hk_mem
    rw [inner_neg_right, real_inner_comm]
    linarith
  have hactSA_v : ∀ sa ∈ activeNonnegIdx μ, 0 ≤ v sa := fun sa hsa ↦ by
    have hsa_mem : negBasisVec sa ∈ Ncone :=
      Submodule.mem_sup_right (PointedCone.subset_hull ⟨sa, hsa, rfl⟩)
    have hnonneg : 0 ≤ ⟪d, negBasisVec sa⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ hsa_mem
    rw [inner_negBasisVec_right] at hnonneg
    dsimp only [v]
    rw [PiLp.neg_apply]
    exact hnonneg
  obtain ⟨t, ht_pos, ht_mem⟩ :=
    exists_pos_smul_add_mem_feasibleSet P ν₀ γ Ψ b hμ hflow_v hactK_v hactSA_v
  have hnorm : ⟪h, (μ + t • v) - μ⟫_ℝ ≤ 0 := hh (μ + t • v) ht_mem
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm v h, inner_neg_left, hd_apply h]
    at hnorm
  nlinarith

private lemma submodule_pointedCone_fg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) : (W : PointedCone ℝ E).FG := by
  let b := Module.finBasis ℝ W
  let gen : Set E :=
    Set.range (fun i ↦ (b i : E)) ∪ Set.range (fun i ↦ -(b i : E))
  have hgen : (W : PointedCone ℝ E) = PointedCone.hull ℝ gen := by
    refine le_antisymm ?_ ?_
    · intro w hw
      have hwW : (⟨w, hw⟩ : W) = ∑ i, b.repr ⟨w, hw⟩ i • b i := (b.sum_repr ⟨w, hw⟩).symm
      have hwE : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : E) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg (fun x : W ↦ (x : E)) hwW
      rw [hwE]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hc : 0 ≤ b.repr ⟨w, hw⟩ i
      · exact PointedCone.smul_mem _ hc (PointedCone.subset_hull (Or.inl ⟨i, rfl⟩))
      · have hcp : 0 ≤ -b.repr ⟨w, hw⟩ i := neg_nonneg.2 (le_of_not_ge hc)
        have heq : b.repr ⟨w, hw⟩ i • (b i : E) = (-b.repr ⟨w, hw⟩ i) • (-(b i : E)) := by simp
        rw [heq]
        exact PointedCone.smul_mem _ hcp (PointedCone.subset_hull (Or.inr ⟨i, rfl⟩))
    · refine Submodule.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (b i).2
      · exact PointedCone.mem_ofSubmodule_iff.2 (neg_mem (b i).2)
  rw [hgen]
  have hfin : gen.Finite := (Set.finite_range _).union (Set.finite_range _)
  exact ⟨hfin.toFinset, by simp⟩

/-- Polyhedral Moreau–Rockafellar sum rule: for a convex proper function
$h : E \to (-\infty, \infty]$ and the polyhedral feasible set $\mathcal{F}$, if
$\mathcal{F} \cap \mathbf{relint}(\mathbf{dom}\,h) \neq \emptyset$, then
$\partial(h + \delta_{\mathcal{F}})(\mathbf{x}) = \partial h(\mathbf{x}) +
\partial \delta_{\mathcal{F}}(\mathbf{x})$ for every $\mathbf{x}$. -/
theorem subdifferential_add_erealIndicator_feasibleSet_eq [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {h : EuclideanSpace ℝ (S × A) → EReal}
    (hc : Convex ℝ {p : EuclideanSpace ℝ (S × A) × ℝ | h p.1 ≤ p.2})
    (hb : ∀ z, h z ≠ ⊥)
    (hqual : ((feasibleSet P ν₀ γ Ψ b) ∩ (relint {z | h z ≠ ⊤})).Nonempty)
    (x : EuclideanSpace ℝ (S × A)) :
    subdifferential (innerₗ (EuclideanSpace ℝ (S × A)))
        (h + erealIndicator (feasibleSet P ν₀ γ Ψ b)) x =
      subdifferential (innerₗ (EuclideanSpace ℝ (S × A))) h x +
        subdifferential (innerₗ (EuclideanSpace ℝ (S × A)))
          (erealIndicator (feasibleSet P ν₀ γ Ψ b)) x := by
  let E := EuclideanSpace ℝ (S × A)
  let F := feasibleSet P ν₀ γ Ψ b
  refine Subset.antisymm (fun g hg ↦ ?_)
    (subdifferential_add_subset (innerₗ E) h (erealIndicator F) x)
  obtain ⟨x₀, hx₀F, hx₀_rel⟩ := hqual
  have hsum_top : (h + erealIndicator F) x ≠ ⊤ :=
    ne_top_of_mem_subdifferential (innerₗ E) (f := h + erealIndicator F) hg
  have hx_top : h x ≠ ⊤ := fun ht ↦ hsum_top (by simp [Pi.add_apply, ht])
  have hxF : x ∈ F := by
    by_contra hnot
    have hind : erealIndicator F x = ⊤ := erealIndicator_of_notMem hnot
    exact hsum_top (by simp [Pi.add_apply, hind, EReal.add_top_of_ne_bot (hb x)])
  let h' : E → EReal := fun z ↦ h (z + x) - ((h x).toReal : EReal) - (⟪g, z⟫_ℝ : EReal)
  have hb'_bot : ∀ z, h' z ≠ ⊥ := fun z ↦ by
    dsimp only [h']
    rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg,
      EReal.add_ne_bot_iff, EReal.add_ne_bot_iff]
    exact ⟨⟨hb (z + x), EReal.coe_ne_bot _⟩, EReal.coe_ne_bot _⟩
  have hxR : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx_top (hb x)).symm
  have h'_zero : h' 0 = 0 := by
    dsimp only [h']
    rw [zero_add, inner_zero_right, EReal.coe_zero, sub_zero]
    conv_lhs => lhs; rw [hxR]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  let D : Set E := {z | h' z ≠ ⊤}
  have hD_dom : D = (Homeomorph.subRight x) '' {z | h z ≠ ⊤} := by
    ext z
    simp only [D, h', mem_ofPred_eq, mem_image, ne_eq, Homeomorph.subRight_apply]
    constructor
    · intro hz
      refine ⟨z + x, ?_, by abel⟩
      intro ht
      exact hz (by simp [ht])
    · rintro ⟨w, hw, rfl⟩
      rw [sub_add_cancel w x, sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top (EReal.add_ne_top hw (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
  have h0_D : (0 : E) ∈ D := by simp [D, h'_zero]
  let z₀ : E := x₀ - x
  have hz₀ : z₀ ∈ relint D := by
    rw [relint_def, hD_dom]
    have himg : (Homeomorph.subRight x) '' intrinsicInterior ℝ {z | h z ≠ ⊤} =
        intrinsicInterior ℝ ((Homeomorph.subRight x) '' {z | h z ≠ ⊤}) := by
      have hadj := AffineEquiv.intrinsicInterior_image (AffineEquiv.vaddConst ℝ (-x))
        {z | h z ≠ ⊤}
      simpa [sub_eq_add_neg, add_comm] using hadj.symm
    rw [← himg]
    exact ⟨x₀, hx₀_rel, rfl⟩
  have hconv_epi : Convex ℝ {p : E × ℝ | h' p.1 ≤ p.2} :=
    shifted_epigraph_convex hc hb x g
  obtain ⟨δ, M, hδ, hball⟩ := exists_ball_lt_of_mem_relint hconv_epi hb'_bot rfl h0_D hz₀
  let V : Submodule ℝ E := (affineSpan ℝ D).direction
  have hD_sub_V : D ⊆ (V : Set E) := fun u hu ↦ SetLike.mem_coe.2 (by
    simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hu) (subset_affineSpan ℝ D h0_D))
  have hz₀_V_mem : z₀ ∈ V := hD_sub_V (relint_subset hz₀)
  let z₀_V : V := ⟨z₀, hz₀_V_mem⟩
  let F' : Set E := {v | x + v ∈ F}
  have hF'_conv : Convex ℝ F' := fun u hu v hv a bcoef ha hb_nn hab ↦ by
    change x + (a • u + bcoef • v) ∈ F
    have heq : x + (a • u + bcoef • v) = a • (x + u) + bcoef • (x + v) := by
      calc
        x + (a • u + bcoef • v) = (a + bcoef) • x + (a • u + bcoef • v) := by rw [hab, one_smul]
        _ = a • (x + u) + bcoef • (x + v) := by module
    rw [heq]
    exact (convex_feasibleSet P ν₀ γ Ψ b) hu hv ha hb_nn hab
  have h0_F' : (0 : E) ∈ F' := by simpa [F'] using hxF
  have hz₀_F' : z₀ ∈ F' := by
    change x + (x₀ - x) ∈ F
    simpa only [add_sub_cancel] using hx₀F
  have h0_ge : ∀ z ∈ F', z ∈ D → 0 ≤ (h' z).toReal := fun z hzF hzD ↦ by
    have hz_add_top : h (z + x) ≠ ⊤ := fun ht ↦ hzD (by simp [h', ht])
    have hsub := add_le_of_mem_subdifferential (innerₗ E) hg (z + x)
    have hzxF : z + x ∈ F := by simpa [F', add_comm] using hzF
    simp only [Pi.add_apply, innerₗ_apply_apply, add_sub_cancel_right] at hsub
    rw [erealIndicator_of_mem hxF, erealIndicator_of_mem hzxF, add_zero, add_zero] at hsub
    rw [← EReal.coe_toReal hx_top (hb x), ← EReal.coe_toReal hz_add_top (hb _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hzR : h (z + x) = ((h (z + x)).toReal : EReal) :=
      (EReal.coe_toReal hz_add_top (hb _)).symm
    have htoReal : (h' z).toReal = (h (z + x)).toReal - (h x).toReal - ⟪g, z⟫_ℝ := by
      dsimp [h']
      conv_lhs => rw [hzR, hxR, ← EReal.coe_sub, ← EReal.coe_sub]
      exact EReal.toReal_coe _
    rw [htoReal, real_inner_comm]
    linarith
  let D_V : Set V := (↑) ⁻¹' D
  let F'_V : Set V := (↑) ⁻¹' F'
  let K₁ : Set (V × ℝ) := {q | q.1 ∈ D_V ∧ (h' (q.1 : E)).toReal < q.2}
  let K₂ : Set (V × ℝ) := {q | q.1 ∈ F'_V ∧ q.2 = 0}
  have hK₁_conv : Convex ℝ K₁ := by
    rintro ⟨u₁, t₁⟩ ⟨hu₁, hlt₁⟩ ⟨u₂, t₂⟩ ⟨hu₂, hlt₂⟩ a bcoef ha hb_nn hab
    dsimp only at hu₁ hlt₁ hu₂ hlt₂
    have hu_comb : a • u₁ + bcoef • u₂ ∈ D_V :=
      (TauCeti.convex_setOf_ne_top hconv_epi) hu₁ hu₂ ha hb_nn hab
    have h_comb : (h' ((a • u₁ + bcoef • u₂ : V) : E)).toReal ≤
        a * (h' (u₁ : E)).toReal + bcoef * (h' (u₂ : E)).toReal :=
      (TauCeti.convexOn_toReal hconv_epi hb'_bot).2 hu₁ hu₂ ha hb_nn hab
    refine ⟨hu_comb, ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : bcoef = 1 := by linarith
      simpa [hb1] using hlt₂
    · have hlt_ab := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt₁ ha_pos)
        (mul_le_mul_of_nonneg_left hlt₂.le hb_nn)
      have h_fst : ((a • (u₁, t₁) + bcoef • (u₂, t₂)).1 : E) = ((a • u₁ + bcoef • u₂ : V) : E) :=
        rfl
      change (h' ((a • (u₁, t₁) + bcoef • (u₂, t₂)).1 : E)).toReal <
        a * t₁ + bcoef * t₂
      rw [h_fst]
      linarith
  have hK₂_conv : Convex ℝ K₂ := by
    rintro ⟨u₁, t₁⟩ ⟨hu₁, ht₁⟩ ⟨u₂, t₂⟩ ⟨hu₂, ht₂⟩ a bcoef ha hb_nn hab
    dsimp only at hu₁ ht₁ hu₂ ht₂
    subst ht₁
    subst ht₂
    exact ⟨hF'_conv hu₁ hu₂ ha hb_nn hab, by simp⟩
  let T : ℝ := max (M + 1) 1
  have hT_gt : M < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  let B_V : Set V := {v : V | dist (v : E) z₀ < δ}
  have hB_open : IsOpen B_V := isOpen_lt
    ((continuous_subtype_val : Continuous (fun v : V ↦ (v : E))).dist continuous_const)
    continuous_const
  have hsub_K₁ : B_V ×ˢ Ioi M ⊆ K₁ := by
    rintro ⟨v, t⟩ ⟨hvB, ht⟩
    obtain ⟨hvD, hvM⟩ := hball ⟨v.1, v.2⟩ hvB
    exact ⟨hvD, hvM.trans ht⟩
  have hp0_int : (z₀_V, T) ∈ interior K₁ :=
    interior_maximal hsub_K₁ (hB_open.prod isOpen_Ioi) ⟨by simpa [B_V, z₀_V] using hδ, hT_gt⟩
  have hdisj : Disjoint (interior K₁) K₂ := Set.disjoint_left.2 fun ⟨v, t⟩ h1 ⟨hvF, ht0⟩ ↦ by
    obtain ⟨hvD, hlt⟩ := interior_subset h1
    dsimp only at hvD hlt hvF ht0
    subst ht0
    exact (h0_ge (v : E) hvF hvD).not_gt hlt
  obtain ⟨f, α, hf₁, hf₂⟩ :=
    geometric_hahn_banach_open hK₁_conv.interior isOpen_interior hK₂_conv hdisj
  have hfK₁ : ∀ q ∈ K₁, f q ≤ α :=
    closure_minimal (fun q hq ↦ (hf₁ q hq).le) (isClosed_Iic.preimage f.continuous)
      |>.trans' (by
        simpa [hK₁_conv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hp0_int⟩] using
          subset_closure)
  have hα_nonneg : 0 ≤ α := by
    have hseq : ∀ k : ℕ, ((0 : V), (1 : ℝ) / ((k : ℝ) + 1)) ∈ K₁ := fun k ↦
      ⟨h0_D, by
        change (h' (0 : E)).toReal < 1 / ((k : ℝ) + 1)
        rw [h'_zero, EReal.toReal_zero]
        positivity⟩
    have htend : Tendsto (fun k : ℕ ↦ f ((0 : V), (1 : ℝ) / ((k : ℝ) + 1))) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((0 : V), (1 : ℝ) / ((k : ℝ) + 1))) atTop
          (nhds ((0 : V), (0 : ℝ))) := by
        rw [nhds_prod_eq]
        exact (tendsto_const_nhds (x := (0 : V))).prodMk
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      simpa only [Function.comp_def, Prod.mk_zero_zero, map_zero] using
        (f.continuous.tendsto ((0 : V), (0 : ℝ))).comp h0
    exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hfK₁ _ (hseq k))
  have hα_nonpos : α ≤ 0 := by
    have h00 : ((0 : V), (0 : ℝ)) ∈ K₂ := ⟨h0_F', rfl⟩
    have hle := hf₂ _ h00
    simpa only [Prod.mk_zero_zero, map_zero] using hle
  have hα0 : α = 0 := le_antisymm hα_nonpos hα_nonneg
  subst hα0
  have hfz0_ge : 0 ≤ f (z₀_V, 0) := hf₂ _ ⟨hz₀_F', rfl⟩
  have hfp0_lt : f (z₀_V, T) < 0 := hf₁ _ hp0_int
  have hmk_T : (z₀_V, T) = (z₀_V, (0 : ℝ)) + T • ((0 : V), (1 : ℝ)) := by ext <;> simp
  rw [hmk_T, f.map_add, f.map_smul, smul_eq_mul] at hfp0_lt
  have hf01_neg : f ((0 : V), (1 : ℝ)) < 0 := by nlinarith
  let c : ℝ := -f ((0 : V), (1 : ℝ))
  have hc_pos : 0 < c := neg_pos.2 hf01_neg
  let ℓ_V : V →L[ℝ] ℝ :=
    { toFun := fun u ↦ f (u, 0) / c
      map_add' := fun u₁ u₂ ↦ by
        have hmk : (u₁ + u₂, (0 : ℝ)) = (u₁, (0 : ℝ)) + (u₂, (0 : ℝ)) := by ext <;> simp
        rw [hmk, f.map_add, add_div]
      map_smul' := fun r u ↦ by
        have hmk : (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) := by ext <;> simp
        rw [hmk, f.map_smul]
        simp only [smul_eq_mul, RingHom.id_apply, mul_div_assoc]
      cont := by fun_prop }
  let y_V : V := (InnerProductSpace.toDual ℝ V).symm ℓ_V
  have hyV_D : ∀ u ∈ D, ⟪(y_V : E), u⟫_ℝ ≤ (h' u).toReal := fun u hu ↦ by
    let u_V : V := ⟨u, hD_sub_V hu⟩
    have hval : ⟪(y_V : E), u⟫_ℝ = f (u_V, 0) / c := by
      change ⟪y_V, u_V⟫_ℝ = f (u_V, 0) / c
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hq_K₁ : (u_V, (h' u).toReal + ε) ∈ K₁ := ⟨hu, by linarith⟩
    have hfq := hfK₁ _ hq_K₁
    have hmk : (u_V, (h' u).toReal + ε) =
        (u_V, (0 : ℝ)) + ((h' u).toReal + ε) • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [hmk, f.map_add, f.map_smul, smul_eq_mul] at hfq
    rw [hval]
    exact (div_le_iff₀ hc_pos).2 (by dsimp [c] at *; linarith)
  have hyV_F' : ∀ v ∈ F' ∩ (V : Set E), 0 ≤ ⟪(y_V : E), v⟫_ℝ := fun v ⟨hvF, hvV⟩ ↦ by
    let v_V : V := ⟨v, hvV⟩
    have hval : ⟪(y_V : E), v⟫_ℝ = f (v_V, 0) / c := by
      change ⟪y_V, v_V⟫_ℝ = f (v_V, 0) / c
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    have hfv : 0 ≤ f (v_V, 0) := hf₂ _ ⟨hvF, rfl⟩
    rw [hval]
    exact div_nonneg hfv hc_pos.le
  let Ncone := tangentNormalCone P Ψ b γ x
  let VorthCone : PointedCone ℝ E := (Vᗮ : PointedCone ℝ E)
  have hNV_fg : (Ncone ⊔ VorthCone).FG :=
    (tangentNormalCone_fg P Ψ b γ x).sup (submodule_pointedCone_fg Vᗮ)
  have hmem_NV : -(y_V : E) ∈ Ncone ⊔ VorthCone := by
    by_contra hnot
    obtain ⟨φ, hφ_nonneg, hφ_lt⟩ := hNV_fg.exists_cone_dual_nonneg_and_lt_zero hnot
    let φc : StrongDual ℝ E := ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
    let d : E := (InnerProductSpace.toDual ℝ E).symm φc
    have hd_apply : ∀ z : E, ⟪d, z⟫_ℝ = φ z := fun z ↦ by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    have hd_V : d ∈ V := by
      have hd_orth : d ∈ (Vᗮ)ᗮ := fun w hw ↦ by
        have hw1 : 0 ≤ ⟪d, w⟫_ℝ :=
          hd_apply _ ▸ hφ_nonneg _ (Submodule.mem_sup_right
            ((PointedCone.mem_ofSubmodule_iff).2 hw))
        have hw2 : 0 ≤ ⟪d, -w⟫_ℝ :=
          hd_apply _ ▸ hφ_nonneg _ (Submodule.mem_sup_right
            ((PointedCone.mem_ofSubmodule_iff).2 (neg_mem hw)))
        rw [inner_neg_right] at hw2
        rw [real_inner_comm]
        linarith
      rwa [V.orthogonal_orthogonal] at hd_orth
    let v : E := -d
    have hv_V : v ∈ V := neg_mem hd_V
    have hflow_v : ∀ s' : S, ⟪flowCol P γ s', v⟫_ℝ = 0 := fun s' ↦ by
      have h1 : flowCol P γ s' ∈ Ncone ⊔ VorthCone :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          ((PointedCone.mem_ofSubmodule_iff).2 (Submodule.subset_span ⟨s', rfl⟩))))
      have h2 : -flowCol P γ s' ∈ Ncone ⊔ VorthCone :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          ((PointedCone.mem_ofSubmodule_iff).2 (neg_mem (Submodule.subset_span ⟨s', rfl⟩)))))
      have hp1 : 0 ≤ ⟪d, flowCol P γ s'⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ h1
      have hp2 : 0 ≤ ⟪d, -flowCol P γ s'⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ h2
      rw [inner_neg_right] at hp2
      rw [inner_neg_right, real_inner_comm]
      linarith
    have hactK_v : ∀ k ∈ activeSafetyIdx Ψ b x, ⟪Ψ k, v⟫_ℝ ≤ 0 := fun k hk ↦ by
      have hk_mem : Ψ k ∈ Ncone ⊔ VorthCone :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (PointedCone.subset_hull ⟨k, hk, rfl⟩)))
      have hnonneg : 0 ≤ ⟪d, Ψ k⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ hk_mem
      rw [inner_neg_right, real_inner_comm]
      linarith
    have hactSA_v : ∀ sa ∈ activeNonnegIdx x, 0 ≤ v sa := fun sa hsa ↦ by
      have hsa_mem : negBasisVec sa ∈ Ncone ⊔ VorthCone :=
        Submodule.mem_sup_left (Submodule.mem_sup_right (PointedCone.subset_hull ⟨sa, hsa, rfl⟩))
      have hnonneg : 0 ≤ ⟪d, negBasisVec sa⟫_ℝ := hd_apply _ ▸ hφ_nonneg _ hsa_mem
      rw [inner_negBasisVec_right] at hnonneg
      dsimp only [v]
      rw [PiLp.neg_apply]
      exact hnonneg
    obtain ⟨t, ht_pos, ht_mem⟩ :=
      exists_pos_smul_add_mem_feasibleSet P ν₀ γ Ψ b hxF hflow_v hactK_v hactSA_v
    have htv_F' : t • v ∈ F' := by
      change x + t • v ∈ F
      exact ht_mem
    have htv_V : t • v ∈ (V : Set E) := V.smul_mem t hv_V
    have hy_nonneg := hyV_F' (t • v) ⟨htv_F', htv_V⟩
    have hy_calc : ⟪(y_V : E), t • v⟫_ℝ = t * φ (-(y_V : E)) := by
      calc
        ⟪(y_V : E), t • v⟫_ℝ = t * ⟪(y_V : E), -d⟫_ℝ := real_inner_smul_right _ _ _
        _ = t * (-⟪(y_V : E), d⟫_ℝ) := by rw [inner_neg_right]
        _ = t * (-⟪d, (y_V : E)⟫_ℝ) := by rw [real_inner_comm (y_V : E) d]
        _ = t * ⟪d, -(y_V : E)⟫_ℝ := by rw [inner_neg_right]
        _ = t * φ (-(y_V : E)) := by rw [hd_apply]
    rw [hy_calc] at hy_nonneg
    nlinarith
  obtain ⟨n, hn, w, hw, hnw⟩ := Submodule.mem_sup.1 hmem_NV
  have hn_norm : n ∈ normalCone F x := by
    rw [normalCone_feasibleSet_eq P ν₀ γ Ψ b hxF, ← tangentNormalCone_coe]
    exact hn
  have hn_ind : n ∈ subdifferential (innerₗ E) (erealIndicator F) x :=
    normalCone_eq_subdifferential_erealIndicator hxF ▸ hn_norm
  let y_E : E := (y_V : E) + w
  have hyE_neg : -y_E = n := by
    have hsum : y_E + n = 0 := by
      dsimp only [y_E]
      rw [add_assoc, add_comm w n, hnw, add_neg_cancel]
    exact neg_eq_iff_add_eq_zero.2 hsum
  refine ⟨g + y_E, ?_, -y_E, hyE_neg ▸ hn_ind, add_neg_cancel_right g y_E⟩
  rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hb hx_top]
  intro x' hx'
  have hx'D : x' - x ∈ D := by
    rw [mem_ofPred_eq]
    dsimp only [h']
    rw [sub_add_cancel, sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top (EReal.add_ne_top hx' (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
  have hw_orth : ⟪w, x' - x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hw (x' - x) (hD_sub_V hx'D)
  have hy_ineq : ⟪y_E, x' - x⟫_ℝ ≤ (h' (x' - x)).toReal := by
    dsimp only [y_E]
    rw [inner_add_left, hw_orth, add_zero]
    exact hyV_D (x' - x) hx'D
  have hx'R : h x' = ((h x').toReal : EReal) := (EReal.coe_toReal hx' (hb x')).symm
  have htoReal : (h' (x' - x)).toReal = (h x').toReal - (h x).toReal - ⟪g, x' - x⟫_ℝ := by
    dsimp [h']
    rw [sub_add_cancel]
    conv_lhs => rw [hx'R, hxR, ← EReal.coe_sub, ← EReal.coe_sub]
    exact EReal.toReal_coe _
  rw [htoReal, real_inner_comm (x' - x) y_E, real_inner_comm (x' - x) g] at hy_ineq
  simp only [innerₗ_apply_apply, inner_add_right]
  linarith

/-- Subdifferential sum formula on $\mathcal{F} \subseteq \mathcal{X}$: whenever
$\mathcal{F} \cap \mathbf{relint}\,\mathcal{X} \neq \emptyset$, for any convex $f : \mathcal{X}
\to \mathbb{R}$ and $\boldsymbol{\mu} \in \mathcal{F}$, $\partial_{\mathcal{F}} f
(\boldsymbol{\mu}) = \partial_{\mathcal{X}} f(\boldsymbol{\mu}) +
N_{\mathcal{F}}(\boldsymbol{\mu})$. -/
theorem subdiffOn_add_normalCone_eq_subdiffOn [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ X f) (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b) :
    subdiffOn (feasibleSet P ν₀ γ Ψ b) f μ =
      subdiffOn X f μ + normalCone (feasibleSet P ν₀ γ Ψ b) μ := by
  let F := feasibleSet P ν₀ γ Ψ b
  have heq : erealExt F f = erealExt X f + erealIndicator F := by
    ext z
    by_cases hz : z ∈ F
    · simp [hz, hFX hz]
    · simp [Pi.add_apply, hz, EReal.add_top_of_ne_bot (erealExt_ne_bot X f z)]
  rw [subdiffOn_eq_subdifferential_erealExt, heq,
    subdiffOn_eq_subdifferential_erealExt, normalCone_eq_subdifferential_erealIndicator hμ]
  exact subdifferential_add_erealIndicator_feasibleSet_eq P ν₀ γ Ψ b
    (convex_epigraph_erealExt_iff.2 hf) (erealExt_ne_bot X f)
    (by simpa only [setOf_erealExt_ne_top] using hqual) μ

end PolyhedralNormalCone

/-! ### Strict Slater Condition and Relative Interior/Boundary of Polytopes -/

section StrictSlater

variable {S A K : Type*}

/-- Strict Slater condition: there exists a feasible occupancy measure
$\bar{\boldsymbol{\mu}} \in \mathcal{F}$ with strictly positive coordinates
$\bar{\boldsymbol{\mu}}(s, a) > 0$ and strictly slack safety constraints
$\langle \mathbf{\Psi}_k, \bar{\boldsymbol{\mu}} \rangle < b_k$ for all $k \in K$. -/
def HasStrictSlater [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) : Prop :=
  ∃ μ ∈ feasibleSet P ν₀ γ Ψ b, (∀ sa, 0 < μ sa) ∧ ∀ k, ⟪Ψ k, μ⟫_ℝ < b k

/-- Definitional unfolding of `HasStrictSlater`. -/
lemma hasStrictSlater_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    HasStrictSlater P ν₀ γ Ψ b =
      (∃ μ ∈ feasibleSet P ν₀ γ Ψ b, (∀ sa, 0 < μ sa) ∧ ∀ k, ⟪Ψ k, μ⟫_ℝ < b k) := rfl

/-- Characterization of `HasStrictSlater`. -/
@[simp, grind =] lemma hasStrictSlater_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    HasStrictSlater P ν₀ γ Ψ b ↔
      ∃ μ ∈ feasibleSet P ν₀ γ Ψ b, (∀ sa, 0 < μ sa) ∧ ∀ k, ⟪Ψ k, μ⟫_ℝ < b k := Iff.rfl

/-- Strict Slater implies existence of a strictly positive occupancy measure in
$\mathcal{M}$. -/
lemma HasStrictSlater.exists_pos_bellmanFlowSet [Fintype S] [Fintype A]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} {Ψ : K → EuclideanSpace ℝ (S × A)} {b : K → ℝ}
    (hs : HasStrictSlater P ν₀ γ Ψ b) :
    ∃ μ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ sa := by
  obtain ⟨μ, hμ, hpos, _⟩ := hs
  exact ⟨μ, hμ.1, hpos⟩

/-- Strict Slater implies nonemptiness of $\mathcal{F}$. -/
lemma HasStrictSlater.nonempty [Fintype S] [Fintype A]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} {Ψ : K → EuclideanSpace ℝ (S × A)} {b : K → ℝ}
    (hs : HasStrictSlater P ν₀ γ Ψ b) : (feasibleSet P ν₀ γ Ψ b).Nonempty := by
  obtain ⟨μ, hμ, _⟩ := hs
  exact ⟨μ, hμ⟩

/-- Any $\boldsymbol{\mu} \in \mathcal{F}$ with strictly positive entries and strictly slack
safety constraints lies in $\mathbf{relint}\,\mathcal{F}$. -/
theorem mem_relint_feasibleSet_of_pos_lt [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    (hpos : ∀ sa, 0 < μ sa) (hslack : ∀ k, ⟪Ψ k, μ⟫_ℝ < b k) :
    μ ∈ relint (feasibleSet P ν₀ γ Ψ b) := by
  classical
  cases nonempty_fintype K
  let F := feasibleSet P ν₀ γ Ψ b
  rw [mem_relint_iff_ball]
  refine ⟨hμ, ?_⟩
  have hr_sa : ∀ sa : S × A, 0 < μ sa := hpos
  have hr_K : ∀ k : K, 0 < (b k - ⟪Ψ k, μ⟫_ℝ) / (‖Ψ k‖ + 1) := fun k ↦
    div_pos (sub_pos.2 (hslack k)) (by positivity)
  let rset : Finset ℝ :=
    insert 1 ((Finset.univ.image (fun sa : S × A ↦ μ sa)) ∪
      (Finset.univ.image (fun k : K ↦ (b k - ⟪Ψ k, μ⟫_ℝ) / (‖Ψ k‖ + 1))))
  have hr_ne : rset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let r : ℝ := rset.min' hr_ne
  have hr_pos : 0 < r := by
    refine (Finset.lt_min'_iff rset hr_ne).2 fun x hx ↦ ?_
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact one_pos
    · rcases Finset.mem_union.1 hx' with hsa | hk
      · rcases Finset.mem_image.1 hsa with ⟨sa, _, rfl⟩
        exact hr_sa sa
      · rcases Finset.mem_image.1 hk with ⟨k, _, rfl⟩
        exact hr_K k
  refine ⟨r, hr_pos, fun ν ⟨hball, haff⟩ ↦ ⟨⟨fun sa ↦ ?_, fun s' ↦ ?_⟩, fun k ↦ ?_⟩⟩
  · have hnorm : |ν sa - μ sa| < r := by
      calc
        |ν sa - μ sa| = ‖(ν - μ) sa‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ν - μ‖ := PiLp.norm_apply_le _ _
        _ = dist ν μ := (dist_eq_norm ν μ).symm
        _ < r := hball
    have hr_le : r ≤ μ sa := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ sa))))
    linarith [(abs_lt.1 hnorm).1]
  · let Aflow : AffineSubspace ℝ (EuclideanSpace ℝ (S × A)) :=
      { carrier := {x | ∀ s'', ⟪flowCol P γ s'', x⟫_ℝ = (1 - γ) * (ν₀ s'').toReal}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ s'' ↦ by
          dsimp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
          rw [vadd_eq_add, vsub_eq_sub, inner_add_right, real_inner_smul_right,
            inner_sub_right, hp₁ s'', hp₂ s'', hp₃ s'', sub_self, mul_zero, zero_add] }
    have hF_sub : F ⊆ (Aflow : Set (EuclideanSpace ℝ (S × A))) := fun x hx ↦ hx.1.2
    exact (affineSpan_le.2 hF_sub haff) s'
  · have hcs : ⟪Ψ k, ν - μ⟫_ℝ ≤ ‖Ψ k‖ * dist ν μ := by
      calc
        ⟪Ψ k, ν - μ⟫_ℝ ≤ |⟪Ψ k, ν - μ⟫_ℝ| := le_abs_self _
        _ ≤ ‖Ψ k‖ * ‖ν - μ‖ := abs_real_inner_le_norm _ _
        _ = ‖Ψ k‖ * dist ν μ := by rw [dist_eq_norm]
    have hr_le : r ≤ (b k - ⟪Ψ k, μ⟫_ℝ) / (‖Ψ k‖ + 1) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    have hnorm : ‖Ψ k‖ * dist ν μ ≤ ‖Ψ k‖ * r :=
      mul_le_mul_of_nonneg_left hball.le (norm_nonneg _)
    have hmul : (‖Ψ k‖ + 1) * r ≤ b k - ⟪Ψ k, μ⟫_ℝ := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < ‖Ψ k‖ + 1)).1 hr_le
    rw [← add_sub_cancel μ ν, inner_add_right]
    nlinarith [hr_pos]

/-- Under `HasStrictSlater`, $\mathbf{relint}\,\mathcal{F}$ consists precisely of the feasible
occupancy measures with strictly positive coordinates and strictly slack safety constraints. -/
theorem mem_relint_feasibleSet_iff [Fintype S] [Fintype A] [Finite K]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} {Ψ : K → EuclideanSpace ℝ (S × A)} {b : K → ℝ}
    (hs : HasStrictSlater P ν₀ γ Ψ b) (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ relint (feasibleSet P ν₀ γ Ψ b) ↔
      μ ∈ feasibleSet P ν₀ γ Ψ b ∧ (∀ sa, 0 < μ sa) ∧ ∀ k, ⟪Ψ k, μ⟫_ℝ < b k := by
  refine ⟨fun hrel ↦ ?_, fun ⟨hμ, hpos, hslack⟩ ↦
    mem_relint_feasibleSet_of_pos_lt P ν₀ γ Ψ b hμ hpos hslack⟩
  obtain ⟨μ₀, hμ₀, hpos₀, hslack₀⟩ := hs
  have hμ : μ ∈ feasibleSet P ν₀ γ Ψ b := relint_subset hrel
  refine ⟨hμ, fun sa ↦ ?_, fun k ↦ ?_⟩
  · rcases eq_or_ne μ μ₀ with rfl | hne
    · exact hpos₀ sa
    obtain ⟨_, r, hr, hball⟩ := (mem_relint_iff_ball (feasibleSet P ν₀ γ Ψ b) μ).1 hrel
    have hnorm : 0 < ‖μ - μ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let ε : ℝ := r / (2 * ‖μ - μ₀‖)
    have hε : 0 < ε := by positivity
    let y : EuclideanSpace ℝ (S × A) := (1 + ε) • μ - ε • μ₀
    have hy_ball : y ∈ Metric.ball μ r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - μ = ε • (μ - μ₀) by dsimp [y]; module,
        norm_smul, Real.norm_of_nonneg hε.le,
        show ε * ‖μ - μ₀‖ = r / 2 by dsimp [ε]; field_simp [hnorm.ne']]
      linarith
    have hy_aff : y ∈ (affineSpan ℝ (feasibleSet P ν₀ γ Ψ b) :
        Set (EuclideanSpace ℝ (S × A))) := by
      have heq : y = AffineMap.lineMap μ₀ μ (1 + ε) := by
        rw [AffineMap.lineMap_apply_module]
        dsimp [y]
        module
      rw [heq]
      exact AffineMap.lineMap_mem (1 + ε) (subset_affineSpan ℝ _ hμ₀) (subset_affineSpan ℝ _ hμ)
    have hyF : y ∈ feasibleSet P ν₀ γ Ψ b := hball ⟨hy_ball, hy_aff⟩
    have hμ_comb : μ = (1 / (1 + ε)) • y + (ε / (1 + ε)) • μ₀ := by
      dsimp [y]
      rw [smul_sub, smul_smul, smul_smul]
      have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
      rw [one_div_mul_cancel h1ε, one_smul,
        show (1 / (1 + ε)) * ε = ε / (1 + ε) by ring, sub_add_cancel]
    have hcomb_sa : μ sa = (1 / (1 + ε)) * y sa + (ε / (1 + ε)) * μ₀ sa := by
      conv_lhs => rw [hμ_comb]
      simp
    rw [hcomb_sa]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (hyF.1.1 sa))
      (mul_pos (by positivity) (hpos₀ sa))
  · rcases eq_or_ne μ μ₀ with rfl | hne
    · exact hslack₀ k
    obtain ⟨_, r, hr, hball⟩ := (mem_relint_iff_ball (feasibleSet P ν₀ γ Ψ b) μ).1 hrel
    have hnorm : 0 < ‖μ - μ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let ε : ℝ := r / (2 * ‖μ - μ₀‖)
    have hε : 0 < ε := by positivity
    let y : EuclideanSpace ℝ (S × A) := (1 + ε) • μ - ε • μ₀
    have hy_ball : y ∈ Metric.ball μ r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - μ = ε • (μ - μ₀) by dsimp [y]; module,
        norm_smul, Real.norm_of_nonneg hε.le,
        show ε * ‖μ - μ₀‖ = r / 2 by dsimp [ε]; field_simp [hnorm.ne']]
      linarith
    have hy_aff : y ∈ (affineSpan ℝ (feasibleSet P ν₀ γ Ψ b) :
        Set (EuclideanSpace ℝ (S × A))) := by
      have heq : y = AffineMap.lineMap μ₀ μ (1 + ε) := by
        rw [AffineMap.lineMap_apply_module]
        dsimp [y]
        module
      rw [heq]
      exact AffineMap.lineMap_mem (1 + ε) (subset_affineSpan ℝ _ hμ₀) (subset_affineSpan ℝ _ hμ)
    have hyF : y ∈ feasibleSet P ν₀ γ Ψ b := hball ⟨hy_ball, hy_aff⟩
    have hμ_comb : μ = (1 / (1 + ε)) • y + (ε / (1 + ε)) • μ₀ := by
      dsimp [y]
      rw [smul_sub, smul_smul, smul_smul]
      have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
      rw [one_div_mul_cancel h1ε, one_smul,
        show (1 / (1 + ε)) * ε = ε / (1 + ε) by ring, sub_add_cancel]
    have hcomb_ip : ⟪Ψ k, μ⟫_ℝ = (1 / (1 + ε)) * ⟪Ψ k, y⟫_ℝ + (ε / (1 + ε)) * ⟪Ψ k, μ₀⟫_ℝ := by
      conv_lhs => rw [hμ_comb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlt_comb : (1 / (1 + ε)) * ⟪Ψ k, y⟫_ℝ + (ε / (1 + ε)) * ⟪Ψ k, μ₀⟫_ℝ <
        (1 / (1 + ε)) * b k + (ε / (1 + ε)) * b k :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hyF.2 k) (by positivity))
        (mul_lt_mul_of_pos_left (hslack₀ k) (by positivity))
    have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
    have hsum_b : (1 / (1 + ε)) * b k + (ε / (1 + ε)) * b k = b k := by
      field_simp [h1ε]
    linarith

/-- Strict Slater implies `(relint (feasibleSet P ν₀ γ Ψ b)).Nonempty`. -/
lemma HasStrictSlater.relint_nonempty [Fintype S] [Fintype A] [Finite K]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} {Ψ : K → EuclideanSpace ℝ (S × A)} {b : K → ℝ}
    (hs : HasStrictSlater P ν₀ γ Ψ b) : (relint (feasibleSet P ν₀ γ Ψ b)).Nonempty := by
  obtain ⟨μ, hμ, hpos, hslack⟩ := hs
  exact ⟨μ, mem_relint_feasibleSet_of_pos_lt P ν₀ γ Ψ b hμ hpos hslack⟩

/-- When $\mathcal{M}$ contains a strictly positive occupancy measure $\boldsymbol{\mu}_0$,
$\mathbf{relint}\,\mathcal{M} = \{\boldsymbol{\mu} \in \mathcal{M} : \forall (s, a),\; 0 <
\boldsymbol{\mu}(s, a)\}$. -/
theorem mem_relint_bellmanFlowSet_iff_pos [Fintype S] [Fintype A]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ}
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa)
    (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ relint (bellmanFlowSet P ν₀ γ) ↔ μ ∈ bellmanFlowSet P ν₀ γ ∧ ∀ sa, 0 < μ sa := by
  obtain ⟨μ₀, hμ₀, h0⟩ := hpos0
  have hs : HasStrictSlater P ν₀ γ
      (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim :=
    ⟨μ₀, by simp [hμ₀], h0, fun k ↦ k.elim⟩
  have hiff := mem_relint_feasibleSet_iff hs μ
  simpa using hiff

/-- When $\mathcal{M}$ contains a strictly positive occupancy measure $\boldsymbol{\mu}_0$,
$\mathbf{relbd}\,\mathcal{M} = \{\boldsymbol{\mu} \in \mathcal{M} : \exists (s, a),\;
\boldsymbol{\mu}(s, a) = 0\}$. -/
theorem mem_relbd_bellmanFlowSet_iff_exists_zero [Fintype S] [Fintype A]
    {P : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ}
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa)
    (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ relbd (bellmanFlowSet P ν₀ γ) ↔ μ ∈ bellmanFlowSet P ν₀ γ ∧ ∃ sa, μ sa = 0 := by
  rw [relbd_eq_sdiff_relint (isClosed_bellmanFlowSet P ν₀ γ), Set.mem_sdiff,
    mem_relint_bellmanFlowSet_iff_pos hpos0]
  constructor
  · rintro ⟨hμ, hnot⟩
    refine ⟨hμ, ?_⟩
    by_contra! hne
    exact hnot ⟨hμ, fun sa ↦ lt_of_le_of_ne (hμ.1 sa) (hne sa).symm⟩
  · rintro ⟨hμ, sa, hsa0⟩
    exact ⟨hμ, fun ⟨_, hpos⟩ ↦ (hpos sa).ne' hsa0⟩

/-- Boundary-only feasibility counterexample showing `(relint F).Nonempty` is strictly weaker than
`HasStrictSlater`: on a 1-state, 2-action CMDP with constraint $\boldsymbol{\mu}((), a_1) \le 0$,
$\mathcal{F}$ is a singleton $\{(((), a_0) \mapsto 1, ((), a_1) \mapsto 0)\}$, so
$\mathbf{relint}\,\mathcal{F} \neq \emptyset$ holds, whereas `HasStrictSlater` fails. -/
theorem exists_relint_nonempty_not_hasStrictSlater :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2)) (b : Unit → ℝ),
      0 < γ ∧ γ < 1 ∧ (relint (feasibleSet P ν₀ γ Ψ b)).Nonempty ∧
        ¬ HasStrictSlater P ν₀ γ Ψ b := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
  let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2
  let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
  let b : Unit → ℝ := fun _ ↦ 0
  have hmem : basisVec ((), (0 : Fin 2)) ∈ feasibleSet P ν₀ γ Ψ b := by
    refine ⟨⟨fun sa ↦ ?_, fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
    · simp only [basisVec_apply]
      split_ifs <;> norm_num
    · rw [inner_flowCol_eq]
      simp [P, ν₀, γ, basisVec_apply]
    · simp [Ψ, b, basisVec_apply]
  refine ⟨P, ν₀, γ, Ψ, b, by norm_num, by norm_num, ?_, ?_⟩
  · exact (relint_nonempty_iff_nonempty (convex_feasibleSet P ν₀ γ Ψ b)).2 ⟨_, hmem⟩
  · rintro ⟨μ, hμ, hpos, hslack⟩
    have hk := hslack ()
    simp only [Ψ, b, inner_basisVec_left] at hk
    linarith [hμ.1.1 ((), (1 : Fin 2))]

end StrictSlater

end Papers.arxiv_2306_00629
end
