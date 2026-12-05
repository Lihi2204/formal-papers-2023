module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.FactorGraph
public import PaperLib.Probability.GraphicalModel.HilbertContraction

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Section VI: Factor-Strength Convergence of Discounted Belief Propagation

Formalizes Section VI (`Sections/convergence.tex`) of Khan, Mu, Moharrami, and Subramanian
(`arXiv:2310.19138v1`) under standard Lean axioms on `ClusterFactorGraph`, `discountedBPStep`,
`TauCeti.hilbertProjectiveDist`, `birkhoffCoeff`, and `Matrix.perronRoot`:

1. **Definition 1 (`dfn:factor_strength_matrix`, `eq:mfvu`)**: `FactorEdge`, `factorStrength`, and
   `factorStrengthMatrix`, with `0 ≤ factorStrength ≤ 1`.
2. **Symmetry of `M(f; v, u)` (Erratum 1)**: `asymStrengthFG`/`asymStrengthPotential` give a
   `Fin 3` disjoint-neighbor counterexample (`HasPosFactorSlices`, `M(f; 0, 1) = 1 ≠ 0`);
   `factorStrength_symm` proves symmetry for disjoint `S_u, S_v` and subsingleton remainder scope.
3. **Overlapping scopes (Erratum 2)**: `oscillatingOverlapFG` (`K_{2,2}`, `η = 1`) and
   `k23OverlapFG` (`K_{2,3}`, `η = 1/2`) have `factorStrengthMatrix = 0` (`perronRoot = 0 < 1/η`),
   yet admit multiple positive normalized fixed points (and a period-2 orbit at `η = 1`).
4. **Sharp repaired Proposition 1**: under `HasPosFactorSlices G φ`, global convergence and unique
   positive fixed point hold when `G.HasDisjointFactorNeighbors` and
   `η * perronRoot (factorStrengthMatrix G φ) < 1`, and in full generality (allowing overlaps)
   when `η * perronRoot (overlapFactorStrengthMatrix G φ) < 1`, giving `ηStar ∈ (0, 1]`.

## Source correspondence

* Definition 1 (`dfn:factor_strength_matrix`, `eq:mfvu`): `FactorEdge`, `factorCrossRatio`,
  `factorStrength`, `factorStrengthMatrix`.
* Symmetry (`Sections/convergence.tex:39`): `asymStrengthFG`, `asymStrengthPotential`,
  `factorStrength_asymStrengthFG_ne`, `factorStrength_symm`.
* Proposition 1 (`prop:factor_strength`, `Sections/convergence.tex:14,51-59`):
  `oscillatingOverlapFG`, `k23OverlapFG`, `HasPosFactorSlices`, `overlapFactorStrengthMatrix`,
  `existsUnique_fixedPoint_and_tendsto_of_hasDisjointFactorNeighbors`,
  `existsUnique_fixedPoint_and_tendsto_discountedBPStep`, `exists_pos_discount_threshold`.
-/

namespace Papers.arxiv_2310_19138

open Filter ProbabilityTheory TauCeti
open scoped BigOperators Topology

public section

/-! ### 1. Definition 1: Factor-Strength Matrix and Slice Positivity -/

section FactorStrengthDefs

variable {I V F : Type*} {α : I → Type*}

/-- Directed factor-to-variable edge `(f, v)` with `G.adj f v` in a clustered factor graph. -/
abbrev FactorEdge (G : ClusterFactorGraph I V F) : Type _ :=
  {p : F × V // G.adj p.1 p.2}

/-- Cross-ratio kernel `(m₁ - m₂) / (m₁ + m₂)` returning `0` when `m₁ + m₂ = 0`. -/
noncomputable def factorCrossRatio (m₁ m₂ : ℝ) : ℝ :=
  if m₁ + m₂ = 0 then 0 else (m₁ - m₂) / (m₁ + m₂)

/-- Definitional equation for `factorCrossRatio`. -/
theorem factorCrossRatio_def (m₁ m₂ : ℝ) :
    factorCrossRatio m₁ m₂ = if m₁ + m₂ = 0 then 0 else (m₁ - m₂) / (m₁ + m₂) := by
  dsimp only [factorCrossRatio]

/-- Evaluation formula for `factorCrossRatio`. -/
@[simp] theorem factorCrossRatio_apply (m₁ m₂ : ℝ) :
    factorCrossRatio m₁ m₂ = if m₁ + m₂ = 0 then 0 else (m₁ - m₂) / (m₁ + m₂) := by
  dsimp only [factorCrossRatio]

/-- Any cross-ratio of nonnegative quantities is at most `1`. -/
theorem factorCrossRatio_le_one {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    factorCrossRatio m₁ m₂ ≤ 1 := by
  rw [factorCrossRatio_apply]; split_ifs with h0
  · exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg hm₁ hm₂) (Ne.symm h0))]; linarith

/-- Swapping the two arguments negates `factorCrossRatio`. -/
theorem factorCrossRatio_swap (m₁ m₂ : ℝ) :
    factorCrossRatio m₂ m₁ = -factorCrossRatio m₁ m₂ := by
  rw [factorCrossRatio_apply, factorCrossRatio_apply, add_comm m₂ m₁]; split_ifs <;> ring

/-- Glues configurations on `Sv`, `Su \ Sv`, and `Rf \ (Su ∪ Sv)` into a configuration on `Rf`. -/
noncomputable def tripleCfg {Sv Su Rf : Set I}
    (zv : ScopedCfg α Sv) (zu : ScopedCfg α (Su \ Sv))
    (zw : ScopedCfg α (Rf \ (Su ∪ Sv))) : ScopedCfg α Rf := by
  classical
  exact fun i ↦ if hiv : i.1 ∈ Sv then zv ⟨i.1, hiv⟩
    else if hiu : i.1 ∈ Su then zu ⟨i.1, hiu, hiv⟩
    else zw ⟨i.1, i.2, fun h ↦ h.elim hiu hiv⟩

@[simp] theorem tripleCfg_mem_left {Sv Su Rf : Set I} (zv : ScopedCfg α Sv)
    (zu : ScopedCfg α (Su \ Sv)) (zw : ScopedCfg α (Rf \ (Su ∪ Sv))) {i : Rf} (hi : i.1 ∈ Sv) :
    tripleCfg zv zu zw i = zv ⟨i.1, hi⟩ := by dsimp only [tripleCfg]; split_ifs; rfl

@[simp] theorem tripleCfg_mem_mid {Sv Su Rf : Set I} (zv : ScopedCfg α Sv)
    (zu : ScopedCfg α (Su \ Sv)) (zw : ScopedCfg α (Rf \ (Su ∪ Sv))) {i : Rf}
    (hiu : i.1 ∈ Su) (hiv : i.1 ∉ Sv) :
    tripleCfg zv zu zw i = zu ⟨i.1, hiu, hiv⟩ := by dsimp only [tripleCfg]; split_ifs; rfl

@[simp] theorem tripleCfg_mem_right {Sv Su Rf : Set I} (zv : ScopedCfg α Sv)
    (zu : ScopedCfg α (Su \ Sv)) (zw : ScopedCfg α (Rf \ (Su ∪ Sv))) {i : Rf}
    (hiu : i.1 ∉ Su) (hiv : i.1 ∉ Sv) :
    tripleCfg zv zu zw i = zw ⟨i.1, i.2, fun h ↦ h.elim hiu hiv⟩ := by
  dsimp only [tripleCfg]; split_ifs; rfl

/-- Factor-strength maximization index domain for `(f, v, u)`. -/
private abbrev StrengthIdx {I V F : Type*} (α : I → Type*)
    (G : ClusterFactorGraph I V F) (f : F) (v u : V) : Type _ :=
  ({p : ScopedCfg α (G.varScope v) × ScopedCfg α (G.varScope v) // p.1 ≠ p.2} ×
   {p : ScopedCfg α (G.varScope u \ G.varScope v) ×
     ScopedCfg α (G.varScope u \ G.varScope v) // p.1 ≠ p.2}) ×
  (ScopedCfg α (G.factorScope f \ (G.varScope u ∪ G.varScope v)) ×
   ScopedCfg α (G.factorScope f \ (G.varScope u ∪ G.varScope v)))

/-- Pairwise factor strength `M(f; v, u)` (`dfn:factor_strength_matrix`, `eq:mfvu`): maximum of
`factorCrossRatio` comparing `φ_f(zv, zu, zw) φ_f(zv', zu', zw')` against
`φ_f(zv', zu, zw) φ_f(zv, zu', zw')` over `zv ≠ zv'`, `zu ≠ zu'`, and `zw, zw'`, returning `0` if
either edge is absent or any maximization set is empty. -/
noncomputable def factorStrength [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v u : V) : ℝ := by
  classical
  exact if h : G.adj f v ∧ G.adj f u ∧ Nonempty (StrengthIdx α G f v u) then
    (have := h.2.2
     Finset.univ.sup' Finset.univ_nonempty fun q : StrengthIdx α G f v u ↦
       factorCrossRatio
         (Real.sqrt (φ f (tripleCfg q.1.1.1.1 q.1.2.1.1 q.2.1) *
           φ f (tripleCfg q.1.1.1.2 q.1.2.1.2 q.2.2)))
         (Real.sqrt (φ f (tripleCfg q.1.1.1.2 q.1.2.1.1 q.2.1) *
           φ f (tripleCfg q.1.1.1.1 q.1.2.1.2 q.2.2))))
  else 0

/-- Lower bound on `factorStrength` from any valid off-diagonal tuple. -/
theorem le_factorStrength [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) {f : F} {v u : V}
    (hfv : G.adj f v) (hfu : G.adj f u)
    {zv zv' : ScopedCfg α (G.varScope v)} (hzv : zv ≠ zv')
    {zu zu' : ScopedCfg α (G.varScope u \ G.varScope v)} (hzu : zu ≠ zu')
    (zw zw' : ScopedCfg α (G.factorScope f \ (G.varScope u ∪ G.varScope v))) :
    let m₁ := Real.sqrt (φ f (tripleCfg zv zu zw) * φ f (tripleCfg zv' zu' zw'))
    let m₂ := Real.sqrt (φ f (tripleCfg zv' zu zw) * φ f (tripleCfg zv zu' zw'))
    factorCrossRatio m₁ m₂ ≤ factorStrength G φ f v u := by
  classical
  let q₀ : StrengthIdx α G f v u := ((⟨(zv, zv'), hzv⟩, ⟨(zu, zu'), hzu⟩), (zw, zw'))
  dsimp only [factorStrength]; split_ifs with h
  · exact Finset.le_sup' (f := fun q : StrengthIdx α G f v u ↦ factorCrossRatio
      (Real.sqrt (φ f (tripleCfg q.1.1.1.1 q.1.2.1.1 q.2.1) *
        φ f (tripleCfg q.1.1.1.2 q.1.2.1.2 q.2.2)))
      (Real.sqrt (φ f (tripleCfg q.1.1.1.2 q.1.2.1.1 q.2.1) *
        φ f (tripleCfg q.1.1.1.1 q.1.2.1.2 q.2.2)))) (Finset.mem_univ q₀)
  · exact (h ⟨hfv, hfu, ⟨q₀⟩⟩).elim

/-- Upper-bound characterization of `factorStrength` for `M ≥ 0`. -/
theorem factorStrength_le_iff [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v u : V)
    {M : ℝ} (hM : 0 ≤ M) :
    factorStrength G φ f v u ≤ M ↔
      ∀ (_hfv : G.adj f v) (_hfu : G.adj f u)
        (zv zv' : ScopedCfg α (G.varScope v)) (_ : zv ≠ zv')
        (zu zu' : ScopedCfg α (G.varScope u \ G.varScope v)) (_ : zu ≠ zu')
        (zw zw' : ScopedCfg α (G.factorScope f \ (G.varScope u ∪ G.varScope v))),
        factorCrossRatio
          (Real.sqrt (φ f (tripleCfg zv zu zw) * φ f (tripleCfg zv' zu' zw')))
          (Real.sqrt (φ f (tripleCfg zv' zu zw) * φ f (tripleCfg zv zu' zw'))) ≤ M := by
  classical
  refine ⟨fun hle hfv hfu zv zv' hzv zu zu' hzu zw zw' ↦
      (le_factorStrength G φ hfv hfu hzv hzu zw zw').trans hle, fun hbound ↦ ?_⟩
  dsimp only [factorStrength]; split_ifs with hcond
  · exact Finset.sup'_le _ _ fun q _ ↦
      hbound hcond.1 hcond.2.1 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2.1 q.2.2
  · exact hM

/-- Factor strength is always nonnegative. -/
theorem factorStrength_nonneg [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v u : V) :
    0 ≤ factorStrength G φ f v u := by
  classical
  by_cases hcond : G.adj f v ∧ G.adj f u ∧ Nonempty (StrengthIdx α G f v u)
  · obtain ⟨hfv, hfu, ⟨⟨⟨⟨zv, zv'⟩, hzv⟩, ⟨⟨zu, zu'⟩, hzu⟩⟩, ⟨zw, zw'⟩⟩⟩ := hcond
    have h1 := le_factorStrength G φ hfv hfu hzv hzu zw zw'
    have h2 := le_factorStrength G φ hfv hfu hzv.symm hzu zw zw'
    dsimp only at h1 h2; rw [factorCrossRatio_swap] at h2; linarith
  · rw [factorStrength, dite_eq_right_iff.mpr fun h ↦ absurd h hcond]

/-- Factor strength is always at most `1`. -/
theorem factorStrength_le_one [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v u : V) :
    factorStrength G φ f v u ≤ 1 :=
  (factorStrength_le_iff G φ f v u zero_le_one).mpr fun _ _ _ _ _ _ _ _ _ _ ↦
    factorCrossRatio_le_one (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Factor-strength matrix `M` (`dfn:factor_strength_matrix`) indexed by directed
factor-to-variable edges `FactorEdge G`. -/
noncomputable def factorStrengthMatrix [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) :
    Matrix (FactorEdge G) (FactorEdge G) ℝ := by
  classical
  exact fun e₁ e₂ ↦ if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
    factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 0

theorem factorStrengthMatrix_def [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) [DecidableRel G.adj]
    [DecidableEq V] [DecidableEq F] :
    factorStrengthMatrix G φ = fun e₁ e₂ ↦
      if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
        factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 0 := by
  ext e₁ e₂; dsimp only [factorStrengthMatrix]; split_ifs <;> rfl

theorem factorStrengthMatrix_apply [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) [DecidableRel G.adj]
    [DecidableEq V] [DecidableEq F] (e₁ e₂ : FactorEdge G) :
    factorStrengthMatrix G φ e₁ e₂ =
      if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
        factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 0 :=
  congrFun (congrFun (factorStrengthMatrix_def G φ) e₁) e₂

theorem factorStrengthMatrix_nonneg [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (e₁ e₂ : FactorEdge G) :
    0 ≤ factorStrengthMatrix G φ e₁ e₂ := by
  classical
  rw [factorStrengthMatrix_apply]; split_ifs
  · exact factorStrength_nonneg G φ _ _ _
  · exact le_rfl

/-- Positive factor-slice marginal condition (`Sections/convergence.tex:56`): for every factor-to-
variable edge `(f, v)` and every cluster assignment `zv`, the slice sum of `φ_f` over
`r(f) \ S_v` is strictly positive. -/
def HasPosFactorSlices [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) : Prop := by
  classical
  exact ∀ f v, G.adj f v → ∀ zv : ScopedCfg α (G.varScope v),
    0 < ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v), φ f (glueCfg zv zRest)

theorem hasPosFactorSlices_def [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    [iZ : ∀ f v, Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))] :
    HasPosFactorSlices G φ = ∀ f v, G.adj f v → ∀ zv : ScopedCfg α (G.varScope v),
      0 < ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v), φ f (glueCfg zv zRest) := by
  dsimp only [HasPosFactorSlices]
  exact propext (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun zv ↦ by rw [Subsingleton.elim (iZ _ _) _])

theorem hasPosFactorSlices_iff [Fintype I] [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    [∀ f v, Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))] :
    HasPosFactorSlices G φ ↔ ∀ f v, G.adj f v → ∀ zv : ScopedCfg α (G.varScope v),
      0 < ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v), φ f (glueCfg zv zRest) := by
  rw [hasPosFactorSlices_def G φ]

theorem hasPosFactorSlices_of_pos [Fintype I] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α} (hφ : ∀ f z, 0 < φ f z) :
    HasPosFactorSlices G φ := by
  classical
  rw [hasPosFactorSlices_iff]
  exact fun f _ _ zv ↦ Finset.sum_pos (fun zRest _ ↦ hφ f (glueCfg zv zRest)) Finset.univ_nonempty

end FactorStrengthDefs

/-! ### 2. Asymmetry Counterexample and Exact Pairwise Symmetry Criterion -/

section SymmetryAnalysis

/-- Three-variable, single-factor graph with disjoint singleton variable scopes
`varScope k = {k}` demonstrating that `factorStrength G φ f v u` need not be symmetric in
`(v, u)` when `|N(f)| ≥ 3`. -/
def asymStrengthFG : ClusterFactorGraph (Fin 3) (Fin 3) Unit where
  adj _ _ := True
  varScope k := {k}

@[simp] private lemma asymStrengthFG_adj (f : Unit) (v : Fin 3) :
    asymStrengthFG.adj f v := trivial

@[simp] private lemma asymStrengthFG_varScope (k : Fin 3) : asymStrengthFG.varScope k = {k} := rfl

private lemma asymStrengthFG_factorScope (f : Unit) :
    asymStrengthFG.factorScope f = Set.univ := by
  ext i; simp only [ClusterFactorGraph.mem_factorScope_iff, Set.mem_univ, iff_true]
  exact ⟨i, trivial, rfl⟩

/-- `asymStrengthFG` has pairwise disjoint neighbor scopes around its factor node. -/
theorem hasDisjointFactorNeighbors_asymStrengthFG :
    asymStrengthFG.HasDisjointFactorNeighbors := by
  rw [ClusterFactorGraph.hasDisjointFactorNeighbors_iff]
  exact fun _ _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv

/-- Nonnegative potential on `asymStrengthFG` taking value `0` iff `z 0 = true ∧ z 2 = false`, and
`1` otherwise (independent of variable `1`). -/
noncomputable def asymStrengthPotential :
    FactorPotential asymStrengthFG (fun _ : Fin 3 ↦ Bool) :=
  fun _ z ↦
    if z ⟨0, by simp [asymStrengthFG_factorScope]⟩ = true ∧
        z ⟨2, by simp [asymStrengthFG_factorScope]⟩ = false then
      0
    else 1

/-- `asymStrengthPotential` is everywhere nonnegative. -/
theorem asymStrengthPotential_nonneg (f : Unit)
    (z : ScopedCfg (fun _ : Fin 3 ↦ Bool) (asymStrengthFG.factorScope f)) :
    0 ≤ asymStrengthPotential f z := by
  dsimp only [asymStrengthPotential]; split_ifs <;> norm_num

/-- `asymStrengthPotential` satisfies `HasPosFactorSlices` on every factor-variable incidence. -/
theorem hasPosFactorSlices_asymStrengthFG :
    HasPosFactorSlices asymStrengthFG asymStrengthPotential := by
  classical
  rw [hasPosFactorSlices_iff]; intro f v _ zv
  let zRest : ScopedCfg (fun _ : Fin 3 ↦ Bool)
      (asymStrengthFG.factorScope f \ asymStrengthFG.varScope v) :=
    fun i ↦ if i.1 = 2 then true else false
  refine Finset.sum_pos' (fun z _ ↦ asymStrengthPotential_nonneg f (glueCfg zv z))
    ⟨zRest, Finset.mem_univ zRest, ?_⟩
  dsimp only [asymStrengthPotential]; rw [ite_eq_right_iff.mpr fun h ↦ ?_]; · exact zero_lt_one
  have hv0 : v = 0 := by
    by_contra hv0
    have h0_not : (0 : Fin 3) ∉ asymStrengthFG.varScope v := by simp [Ne.symm hv0]
    have hz0 := h.1; rw [glueCfg_notMem zv zRest h0_not] at hz0; simp [zRest] at hz0
  have hz2 := h.2
  rw [glueCfg_notMem zv zRest (by simp [hv0] : (2 : Fin 3) ∉ asymStrengthFG.varScope v)] at hz2
  simp [zRest] at hz2

/-- Counterexample refuting the symmetry assertion `M(f; v, u) = M(f; u, v)`
(`Sections/convergence.tex:39`): on `asymStrengthFG`, `M((); 0, 1) = 1` whereas
`M((); 1, 0) = 0`, even under `HasDisjointFactorNeighbors` and `HasPosFactorSlices`. -/
theorem factorStrength_asymStrengthFG_ne :
    factorStrength asymStrengthFG asymStrengthPotential () 0 1 = 1 ∧
      factorStrength asymStrengthFG asymStrengthPotential () 1 0 = 0 ∧
      factorStrength asymStrengthFG asymStrengthPotential () 0 1 ≠
        factorStrength asymStrengthFG asymStrengthPotential () 1 0 := by
  have h0_mem : (0 : Fin 3) ∈ asymStrengthFG.varScope 0 := by simp
  have h0_not1 : (0 : Fin 3) ∉ asymStrengthFG.varScope 1 := by simp
  have h2_not0 : (2 : Fin 3) ∉ asymStrengthFG.varScope 0 := by simp
  have h2_not1 : (2 : Fin 3) ∉ asymStrengthFG.varScope 1 := by simp
  have h01 : factorStrength asymStrengthFG asymStrengthPotential () 0 1 = 1 := by
    refine le_antisymm (factorStrength_le_one _ _ _ _ _) ?_
    let zv : ScopedCfg (fun _ : Fin 3 ↦ Bool) (asymStrengthFG.varScope 0) := fun _ ↦ false
    let zv' : ScopedCfg (fun _ : Fin 3 ↦ Bool) (asymStrengthFG.varScope 0) := fun _ ↦ true
    let zu : ScopedCfg (fun _ : Fin 3 ↦ Bool)
        (asymStrengthFG.varScope 1 \ asymStrengthFG.varScope 0) := fun _ ↦ false
    let zu' : ScopedCfg (fun _ : Fin 3 ↦ Bool)
        (asymStrengthFG.varScope 1 \ asymStrengthFG.varScope 0) := fun _ ↦ true
    let zw : ScopedCfg (fun _ : Fin 3 ↦ Bool) (asymStrengthFG.factorScope () \
        (asymStrengthFG.varScope 1 ∪ asymStrengthFG.varScope 0)) := fun _ ↦ false
    let zw' : ScopedCfg (fun _ : Fin 3 ↦ Bool) (asymStrengthFG.factorScope () \
        (asymStrengthFG.varScope 1 ∪ asymStrengthFG.varScope 0)) := fun _ ↦ true
    have hzv : zv ≠ zv' := fun h ↦ by
      have hc := congrFun h ⟨0, h0_mem⟩; simp [zv, zv'] at hc
    have hzu : zu ≠ zu' := fun h ↦ by
      have hc := congrFun h ⟨1, by simp⟩; simp [zu, zu'] at hc
    have hle := le_factorStrength asymStrengthFG asymStrengthPotential
      (asymStrengthFG_adj () 0) (asymStrengthFG_adj () 1) hzv hzu zw zw'
    have hf1 : asymStrengthPotential () (tripleCfg zv zu zw) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by
        have := h.1; rw [tripleCfg_mem_left zv zu zw h0_mem] at this; simp [zv] at this
    have hf2 : asymStrengthPotential () (tripleCfg zv' zu' zw') = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by
        have := h.2; rw [tripleCfg_mem_right zv' zu' zw' h2_not1 h2_not0] at this
        simp [zw'] at this
    have hf3 : asymStrengthPotential () (tripleCfg zv' zu zw) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by rw [tripleCfg_mem_left zv' zu zw h0_mem],
        by rw [tripleCfg_mem_right zv' zu zw h2_not1 h2_not0]⟩ h
    have hf4 : asymStrengthPotential () (tripleCfg zv zu' zw') = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by
        have := h.1; rw [tripleCfg_mem_left zv zu' zw' h0_mem] at this; simp [zv] at this
    rw [hf1, hf2, hf3, hf4] at hle; norm_num [factorCrossRatio_apply] at hle; exact hle
  have h10 : factorStrength asymStrengthFG asymStrengthPotential () 1 0 = 0 := by
    refine le_antisymm ((factorStrength_le_iff _ _ _ _ _ le_rfl).mpr
      fun _ _ zv zv' _ zu zu' _ zw zw' ↦ ?_) (factorStrength_nonneg _ _ _ _ _)
    have heq : ∀ a a' b c, asymStrengthPotential () (tripleCfg a b c) =
        asymStrengthPotential () (tripleCfg a' b c) := fun a a' b c ↦ by
      dsimp only [asymStrengthPotential]
      rw [tripleCfg_mem_mid a b c h0_mem h0_not1, tripleCfg_mem_mid a' b c h0_mem h0_not1,
        tripleCfg_mem_right a b c h2_not0 h2_not1, tripleCfg_mem_right a' b c h2_not0 h2_not1]
    rw [heq zv' zv zu zw, heq zv zv' zu' zw',
      mul_comm (asymStrengthPotential () (tripleCfg zv zu zw)),
      factorCrossRatio_apply, sub_self, zero_div]; split_ifs <;> exact le_rfl
  exact ⟨h01, h10, by rw [h01, h10]; exact one_ne_zero⟩

/-- **Sharp symmetry theorem for factor strengths**: `M(f; v, u) = M(f; u, v)` whenever the
scopes `S_u` and `S_v` are disjoint and the remaining factor domain `r(f) \ (S_u ∪ S_v)` has a
subsingleton configuration space (for example, any pairwise factor with `N(f) = {u, v}`). -/
theorem factorStrength_symm {I V F : Type*} {α : I → Type*} [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (u v : V)
    (hdisj : Disjoint (G.varScope u) (G.varScope v))
    [hsub : Subsingleton (ScopedCfg α (G.factorScope f \ (G.varScope u ∪ G.varScope v)))] :
    factorStrength G φ f v u = factorStrength G φ f u v := by
  have hle : ∀ x y : V, Disjoint (G.varScope y) (G.varScope x) →
      Subsingleton (ScopedCfg α (G.factorScope f \ (G.varScope y ∪ G.varScope x))) →
      factorStrength G φ f x y ≤ factorStrength G φ f y x := by
    intro x y hxy _
    rw [factorStrength_le_iff G φ f x y (factorStrength_nonneg G φ f y x)]
    intro hfx hfy zx zx' hzx zy zy' hzy zw zw'
    have hzw : zw' = zw := Subsingleton.elim zw' zw; subst zw'
    let zy0 : ScopedCfg α (G.varScope y) := fun i ↦
      zy ⟨i.1, i.2, fun hix ↦ Set.disjoint_left.mp hxy i.2 hix⟩
    let zy0' : ScopedCfg α (G.varScope y) := fun i ↦
      zy' ⟨i.1, i.2, fun hix ↦ Set.disjoint_left.mp hxy i.2 hix⟩
    let zx0 : ScopedCfg α (G.varScope x \ G.varScope y) := fun i ↦ zx ⟨i.1, i.2.1⟩
    let zx0' : ScopedCfg α (G.varScope x \ G.varScope y) := fun i ↦ zx' ⟨i.1, i.2.1⟩
    let zw0 : ScopedCfg α (G.factorScope f \ (G.varScope x ∪ G.varScope y)) :=
      fun i ↦ zw ⟨i.1, i.2.1, fun h ↦ i.2.2 h.symm⟩
    have hcfg : ∀ (a : ScopedCfg α (G.varScope x))
        (b : ScopedCfg α (G.varScope y \ G.varScope x)),
        tripleCfg (Rf := G.factorScope f) a b zw = tripleCfg (Rf := G.factorScope f)
          (fun i ↦ b ⟨i.1, i.2, fun hix ↦ Set.disjoint_left.mp hxy i.2 hix⟩)
          (fun i ↦ a ⟨i.1, i.2.1⟩) zw0 := by
      intro a b; ext ⟨i, hi⟩
      by_cases hix : i ∈ G.varScope x
      · rw [tripleCfg_mem_left a b zw hix,
          tripleCfg_mem_mid _ _ zw0 hix (fun hiy ↦ Set.disjoint_left.mp hxy hiy hix)]
      · by_cases hiy : i ∈ G.varScope y
        · rw [tripleCfg_mem_mid a b zw hiy hix, tripleCfg_mem_left _ _ zw0 hiy]
        · rw [tripleCfg_mem_right a b zw hiy hix, tripleCfg_mem_right _ _ zw0 hix hiy]
    have hbound := le_factorStrength G φ hfy hfx
      (zv := zy0) (zv' := zy0') (fun h ↦ hzy <| by ext ⟨i, hiy, _⟩; exact congrFun h ⟨i, hiy⟩)
      (zu := zx0) (zu' := zx0') (fun h ↦ hzx <| by
        ext ⟨i, hix⟩; exact congrFun h ⟨i, hix, fun hiy ↦ Set.disjoint_left.mp hxy hiy hix⟩)
      zw0 zw0
    dsimp only at hbound ⊢; rw [mul_comm (φ f (tripleCfg zy0' zx0 zw0))] at hbound
    dsimp only [zy0, zy0', zx0, zx0'] at hbound ⊢
    rw [hcfg zx zy, hcfg zx' zy', hcfg zx' zy, hcfg zx zy']; exact hbound
  exact le_antisymm (hle v u hdisj hsub) (hle u v hdisj.symm (by rwa [Set.union_comm]))

end SymmetryAnalysis

/-! ### 3. Overlapping-Scope Counterexamples Refuting Verbatim Proposition 1 -/

section OverlapCounterexamples

/-- Four-cycle overlapping inflated factor graph `K_{2,2}` (`I = Unit`, `V = Fin 2`, `F = Fin 2`,
complete bipartite adjacency, `varScope _ = Set.univ`). -/
def oscillatingOverlapFG : ClusterFactorGraph Unit (Fin 2) (Fin 2) where
  adj _ _ := True
  varScope _ := Set.univ

@[simp] private lemma oscillatingOverlapFG_adj (f v : Fin 2) :
    oscillatingOverlapFG.adj f v := trivial

@[simp] private lemma oscillatingOverlapFG_varScope (v : Fin 2) :
    oscillatingOverlapFG.varScope v = Set.univ := rfl

/-- The overlapping 4-cycle factor graph `oscillatingOverlapFG` has a connected underlying
bipartite simple graph. -/
theorem connected_oscillatingOverlapFG : oscillatingOverlapFG.toSimpleGraph.Connected := by
  refine ⟨fun x y ↦ ?_⟩
  rcases x with v | f <;> rcases y with v' | f'
  · exact (SimpleGraph.Adj.reachable (by simp : oscillatingOverlapFG.toSimpleGraph.Adj
      (Sum.inl v) (Sum.inr 0))).trans (SimpleGraph.Adj.reachable (by simp))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (by simp : oscillatingOverlapFG.toSimpleGraph.Adj
      (Sum.inr f) (Sum.inl 0))).trans (SimpleGraph.Adj.reachable (by simp))

private noncomputable def ovCfgEquiv {S : Set Unit} (hS : S = Set.univ) :
    ScopedCfg (fun _ : Unit ↦ Bool) S ≃ Bool where
  toFun z := z ⟨(), hS ▸ Set.mem_univ ()⟩
  invFun b _ := b
  left_inv z := by ext ⟨u, _⟩; cases u; rfl
  right_inv _ := rfl

private lemma ov_sum_diff_empty {S T : Set Unit} (hS : S = Set.univ) (hT : T = Set.univ)
    (g : ScopedCfg (fun _ : Unit ↦ Bool) (T \ S) → ℝ)
    [iT : Fintype (ScopedCfg (fun _ : Unit ↦ Bool) (T \ S))] :
    (@Finset.sum _ ℝ _ (@Finset.univ _ iT) g) =
      g (fun i ↦ False.elim (by rw [hS, hT, Set.sdiff_self] at i; exact i.2)) := by
  let z₀ : ScopedCfg (fun _ : Unit ↦ Bool) (T \ S) :=
    fun i ↦ False.elim (by rw [hS, hT, Set.sdiff_self] at i; exact i.2)
  exact Finset.sum_eq_single z₀ (fun z _ hz ↦ absurd
      (by ext i; exact False.elim (by rw [hS, hT, Set.sdiff_self] at i; exact i.2)) hz)
    (fun h ↦ absurd (Finset.mem_univ z₀) h)

private lemma ov_factorStrengthMatrix_zero {F' : Type*}
    (G : ClusterFactorGraph Unit (Fin 2) F') (hS : ∀ v, G.varScope v = Set.univ)
    (φ : FactorPotential G (fun _ : Unit ↦ Bool)) :
    factorStrengthMatrix G φ = 0 ∧
      ∀ [Fintype (FactorEdge G)], Matrix.perronRoot (factorStrengthMatrix G φ) = 0 := by
  classical
  have hM : factorStrengthMatrix G φ = 0 := by
    ext e₁ e₂; rw [Matrix.zero_apply, factorStrengthMatrix_apply]; split_ifs
    · rw [factorStrength]; refine dite_eq_right_iff.mpr fun h ↦ False.elim ?_
      obtain ⟨_, _, ⟨⟨⟨_, ⟨⟨zu, _⟩, hzu⟩⟩, _⟩⟩⟩ := h
      exact hzu (by ext ⟨i, hi⟩; simp [hS] at hi)
    · rfl
  exact ⟨hM, fun [_] ↦ by rw [hM, Matrix.perronRoot_def]; simp⟩

private lemma ov_rawStep_fin2 {F' : Type*} [Fintype F'] [DecidableEq F']
    (G : ClusterFactorGraph Unit (Fin 2) F') (hadj : ∀ f v, G.adj f v)
    (hS : ∀ v, G.varScope v = Set.univ)
    (m : FactorMessage G (fun _ : Unit ↦ Bool)) (η : ℝ) (f : F') (v : Fin 2)
    (zv : ScopedCfg (fun _ : Unit ↦ Bool) (G.varScope v)) :
    rawDiscountedBPStep G (fun _ _ ↦ 1) η m f v zv =
      ∏ g ∈ Finset.univ.erase f, (m g (1 - v) (fun _ ↦ zv ⟨(), by simp [hS]⟩)) ^ η := by
  classical
  have hRf : G.factorScope f = Set.univ := by
    ext i; simp only [ClusterFactorGraph.mem_factorScope_iff, Set.mem_univ, iff_true]
    exact ⟨0, hadj f 0, by simp [hS]⟩
  rw [rawDiscountedBPStep_def, ov_sum_diff_empty (hS v) hRf]
  simp only [one_mul]
  let uV : Unique {x : Fin 2 // G.adj f x ∧ x ≠ v} :=
    { default := ⟨1 - v, hadj f (1 - v), by fin_cases v <;> decide⟩
      uniq := fun ⟨x, _, hx⟩ ↦ Subtype.ext <| by
        fin_cases v <;> fin_cases x <;> first | exact absurd rfl hx | rfl }
  rw [@Fintype.prod_unique _ _ _ _ uV]
  have hfilt : (Finset.univ.filter fun g : F' ↦ G.adj g (uV.default).1 ∧ g ≠ f) =
      Finset.univ.erase f := by
    ext g; simp [Finset.mem_erase, hadj]
  rw [hfilt]; refine Finset.prod_congr rfl fun g _ ↦ ?_
  have harg : subRestrictCfg (G.varScope_subset_factorScope uV.default.2.1)
      (glueCfg zv fun i ↦ False.elim (by rw [hS v, hRf, Set.sdiff_self] at i; exact i.2)) =
      fun _ ↦ zv ⟨(), by simp [hS]⟩ := by
    ext ⟨u, _⟩; cases u; rw [subRestrictCfg_apply, glueCfg_mem _ _ (by simp [hS])]
  change (m g (uV.default).1 _) ^ η = (m g (1 - v) (fun _ ↦ zv ⟨(), by simp [hS]⟩)) ^ η
  rw [harg]; rfl

/-- Every factor potential `φ ≡ 1` on `oscillatingOverlapFG` has `factorStrengthMatrix = 0`, hence
`perronRoot = 0 < 1`. -/
theorem factorStrengthMatrix_oscillatingOverlapFG :
    let φ : FactorPotential oscillatingOverlapFG (fun _ : Unit ↦ Bool) := fun _ _ ↦ 1
    factorStrengthMatrix oscillatingOverlapFG φ = 0 ∧
      ∀ [Fintype (FactorEdge oscillatingOverlapFG)],
        Matrix.perronRoot (factorStrengthMatrix oscillatingOverlapFG φ) = 0 :=
  ov_factorStrengthMatrix_zero oscillatingOverlapFG oscillatingOverlapFG_varScope (fun _ _ ↦ 1)

/-- Concrete counterexample on `oscillatingOverlapFG` (`K_{2,2}`): although connected with
`φ ≡ 1 > 0` and `perronRoot (factorStrengthMatrix) = 0 < 1`, discounted BP at `η = 1` has two
distinct strictly positive fixed points `p₁, p₂` and oscillates with period `2` from a strictly
positive message. -/
theorem oscillatingOverlapFG_counterexample :
    let φ : FactorPotential oscillatingOverlapFG (fun _ : Unit ↦ Bool) := fun _ _ ↦ 1
    let p₁ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
      fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 3 / 4 else 1 / 4
    let p₂ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
      fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 1 / 4 else 3 / 4
    let m₀ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
      fun f _ z ↦
        if f = 0 then (if z ⟨(), by simp⟩ = true then 3 / 4 else 1 / 4)
        else (if z ⟨(), by simp⟩ = true then 1 / 4 else 3 / 4)
    (∀ [Fintype (FactorEdge oscillatingOverlapFG)],
        Matrix.perronRoot (factorStrengthMatrix oscillatingOverlapFG φ) < 1) ∧
      (∀ f v z, 0 < p₁ f v z) ∧ (∀ f v z, 0 < p₂ f v z) ∧ p₁ ≠ p₂ ∧
      discountedBPStep oscillatingOverlapFG φ 1 p₁ = p₁ ∧
      discountedBPStep oscillatingOverlapFG φ 1 p₂ = p₂ ∧
      (∀ f v z, 0 < m₀ f v z) ∧
      discountedBPStep oscillatingOverlapFG φ 1 m₀ ≠ m₀ ∧
      (discountedBPStep oscillatingOverlapFG φ 1)^[2] m₀ = m₀ := by
  classical
  dsimp only
  set φ : FactorPotential oscillatingOverlapFG (fun _ : Unit ↦ Bool) := fun _ _ ↦ 1
  set p₁ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
    fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 3 / 4 else 1 / 4
  set p₂ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
    fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 1 / 4 else 3 / 4
  set m₀ : FactorMessage oscillatingOverlapFG (fun _ : Unit ↦ Bool) :=
    fun f _ z ↦ if f = 0 then (if z ⟨(), by simp⟩ = true then 3 / 4 else 1 / 4)
      else (if z ⟨(), by simp⟩ = true then 1 / 4 else 3 / 4)
  have hstep : ∀ m (f v : Fin 2) zv, rawDiscountedBPStep oscillatingOverlapFG φ 1 m f v zv =
      m (1 - f) (1 - v) (fun _ ↦ zv ⟨(), by simp⟩) := fun m f v zv ↦ by
    rw [show φ = fun _ _ ↦ 1 from rfl, ov_rawStep_fin2 oscillatingOverlapFG
      oscillatingOverlapFG_adj oscillatingOverlapFG_varScope m 1 f v zv]
    have her : (Finset.univ : Finset (Fin 2)).erase f = {1 - f} := by
      ext g; fin_cases f <;> fin_cases g <;> simp
    rw [her, Finset.prod_singleton, Real.rpow_one]
  have hnorm : ∀ m (f v : Fin 2) zv, discountedBPStep oscillatingOverlapFG φ 1 m f v zv =
      m (1 - f) (1 - v) (fun _ ↦ zv ⟨(), by simp⟩) /
        (m (1 - f) (1 - v) (fun _ ↦ true) + m (1 - f) (1 - v) (fun _ ↦ false)) :=
    fun m f v zv ↦ by
      rw [discountedBPStep_apply, normalizeTable_apply, hstep,
        ← (ovCfgEquiv (oscillatingOverlapFG_varScope v)).symm.sum_comp, Fintype.sum_bool]
      simp_rw [hstep]; rfl
  have hm₀_flip : ∀ f v zv, discountedBPStep oscillatingOverlapFG φ 1 m₀ f v zv =
      m₀ (1 - f) (1 - v) (fun _ ↦ zv ⟨(), by simp⟩) := fun f v zv ↦ by
    rw [hnorm]; have hd : m₀ (1 - f) (1 - v) (fun _ ↦ true) +
        m₀ (1 - f) (1 - v) (fun _ ↦ false) = 1 := by fin_cases f <;> simp [m₀] <;> norm_num
    rw [hd, div_one]
  refine ⟨fun [_] ↦ by rw [factorStrengthMatrix_oscillatingOverlapFG.2]; exact zero_lt_one,
    fun _ _ z ↦ by change 0 < if z ⟨(), _⟩ = true then (3/4 : ℝ) else 1/4; split_ifs <;> norm_num,
    fun _ _ z ↦ by change 0 < if z ⟨(), _⟩ = true then (1/4 : ℝ) else 3/4; split_ifs <;> norm_num,
    fun h ↦ by
      have h0 := congrFun (congrFun (congrFun h 0) 0) (fun _ ↦ true)
      norm_num [p₁, p₂] at h0,
    by ext f v zv; rw [hnorm]; dsimp only [p₁]; by_cases hz : zv ⟨(), by simp⟩ = true <;>
        [simp only [hz, ↓reduceIte]; simp only [hz, Bool.false_eq_true, ↓reduceIte]] <;> norm_num,
    by ext f v zv; rw [hnorm]; dsimp only [p₂]; by_cases hz : zv ⟨(), by simp⟩ = true <;>
        [simp only [hz, ↓reduceIte]; simp only [hz, Bool.false_eq_true, ↓reduceIte]] <;> norm_num,
    fun f _ z ↦ by
      change 0 < if f = 0 then (if z ⟨(), _⟩ = true then (3/4 : ℝ) else 1/4) else _
      split_ifs <;> norm_num,
    fun h ↦ by
      have h0 := congrFun (congrFun (congrFun h 0) 0) (fun _ ↦ true)
      rw [hm₀_flip] at h0; norm_num [m₀] at h0,
    ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]; ext f v zv
  have hden : discountedBPStep oscillatingOverlapFG φ 1 m₀ (1 - f) (1 - v) (fun _ ↦ true) +
      discountedBPStep oscillatingOverlapFG φ 1 m₀ (1 - f) (1 - v) (fun _ ↦ false) = 1 := by
    rw [hm₀_flip, hm₀_flip]; fin_cases f <;> simp [m₀] <;> norm_num
  rw [hnorm, hden, div_one, hm₀_flip, show 1 - (1 - f) = f by fin_cases f <;> decide,
    show 1 - (1 - v) = v by fin_cases v <;> decide]

/-- `K_{2,3}` overlapping factor graph (`I = Unit`, `V = Fin 2`, `F = Fin 3`, complete bipartite
adjacency, `varScope _ = Set.univ`), showing that even with strict discounting `η = 1/2 ∈ (0, 1)`
verbatim `perronRoot (factorStrengthMatrix) = 0 < 2 = 1/η` does not suffice when neighbor scopes
overlap. -/
def k23OverlapFG : ClusterFactorGraph Unit (Fin 2) (Fin 3) where
  adj _ _ := True
  varScope _ := Set.univ

@[simp] private lemma k23OverlapFG_adj (f : Fin 3) (v : Fin 2) : k23OverlapFG.adj f v := trivial

@[simp] private lemma k23OverlapFG_varScope (v : Fin 2) :
    k23OverlapFG.varScope v = Set.univ := rfl

/-- On `k23OverlapFG` with `φ ≡ 1` and `η = 1/2 ∈ (0, 1)`, `perronRoot (factorStrengthMatrix) = 0`
yet every constant probability table is a fixed point of `BP(1/2)`, giving at least two distinct
strictly positive fixed points. -/
theorem k23OverlapFG_half_discount_counterexample :
    let φ : FactorPotential k23OverlapFG (fun _ : Unit ↦ Bool) := fun _ _ ↦ 1
    let q₁ : FactorMessage k23OverlapFG (fun _ : Unit ↦ Bool) :=
      fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 4 / 5 else 1 / 5
    let q₂ : FactorMessage k23OverlapFG (fun _ : Unit ↦ Bool) :=
      fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 1 / 5 else 4 / 5
    (∀ [Fintype (FactorEdge k23OverlapFG)],
        Matrix.perronRoot (factorStrengthMatrix k23OverlapFG φ) = 0) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ f v z, 0 < q₁ f v z) ∧ (∀ f v z, 0 < q₂ f v z) ∧ q₁ ≠ q₂ ∧
      discountedBPStep k23OverlapFG φ (1 / 2) q₁ = q₁ ∧
      discountedBPStep k23OverlapFG φ (1 / 2) q₂ = q₂ := by
  classical
  dsimp only
  set φ : FactorPotential k23OverlapFG (fun _ : Unit ↦ Bool) := fun _ _ ↦ 1
  set q₁ : FactorMessage k23OverlapFG (fun _ : Unit ↦ Bool) :=
    fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 4 / 5 else 1 / 5
  set q₂ : FactorMessage k23OverlapFG (fun _ : Unit ↦ Bool) :=
    fun _ _ z ↦ if z ⟨(), by simp⟩ = true then 1 / 5 else 4 / 5
  have hfixed : ∀ (p : Bool → ℝ), (∀ b, 0 < p b) → p true + p false = 1 →
      discountedBPStep k23OverlapFG φ (1 / 2) (fun _ _ z ↦ p (z ⟨(), by simp⟩)) =
        fun _ _ z ↦ p (z ⟨(), by simp⟩) := fun p hp hsum ↦ by
    have hraw : ∀ f v (z : ScopedCfg (fun _ : Unit ↦ Bool) (k23OverlapFG.varScope v)),
        rawDiscountedBPStep k23OverlapFG φ (1 / 2) (fun _ _ w ↦ p (w ⟨(), by simp⟩)) f v z =
          p (z ⟨(), by simp⟩) := fun f v z ↦ by
      rw [show φ = fun _ _ ↦ 1 from rfl, ov_rawStep_fin2 k23OverlapFG k23OverlapFG_adj
        k23OverlapFG_varScope (fun _ _ w ↦ p (w ⟨(), by simp⟩)) (1 / 2) f v z]
      have hcard : ((Finset.univ : Finset (Fin 3)).erase f).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, hcard, sq, ← Real.rpow_add (hp _),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    ext f v zv
    rw [discountedBPStep_apply, normalizeTable_apply, hraw f v zv,
      ← (ovCfgEquiv (k23OverlapFG_varScope v)).symm.sum_comp, Fintype.sum_bool]
    have hsum_raw : ∑ b : Bool, rawDiscountedBPStep k23OverlapFG φ (1 / 2)
        (fun _ _ w ↦ p (w ⟨(), by simp⟩)) f v ((ovCfgEquiv (k23OverlapFG_varScope v)).symm b) =
        p true + p false := by rw [Fintype.sum_bool]; simp_rw [hraw]; rfl
    have hden : rawDiscountedBPStep k23OverlapFG φ (1 / 2) (fun _ _ w ↦ p (w ⟨(), by simp⟩))
          f v ((ovCfgEquiv (k23OverlapFG_varScope v)).symm true) +
        rawDiscountedBPStep k23OverlapFG φ (1 / 2) (fun _ _ w ↦ p (w ⟨(), by simp⟩))
          f v ((ovCfgEquiv (k23OverlapFG_varScope v)).symm false) = p true + p false := by
      rw [← hsum_raw, Fintype.sum_bool]
    rw [hden, hsum, div_one]
  refine ⟨(ov_factorStrengthMatrix_zero k23OverlapFG k23OverlapFG_varScope φ).2,
    by norm_num, by norm_num,
    fun _ _ z ↦ by change 0 < if z ⟨(), _⟩ = true then (4/5 : ℝ) else 1/5; split_ifs <;> norm_num,
    fun _ _ z ↦ by change 0 < if z ⟨(), _⟩ = true then (1/5 : ℝ) else 4/5; split_ifs <;> norm_num,
    fun h ↦ by
      have h0 := congrFun (congrFun (congrFun h 0) 0) (fun _ ↦ true)
      norm_num [q₁, q₂] at h0,
    hfixed (fun b ↦ if b = true then 4 / 5 else 1 / 5) (fun b ↦ by cases b <;> norm_num)
      (by norm_num),
    hfixed (fun b ↦ if b = true then 1 / 5 else 4 / 5) (fun b ↦ by cases b <;> norm_num)
      (by norm_num)⟩

end OverlapCounterexamples

/-! ### 4. Repaired Proposition 1: Disjoint-Neighbor and General Overlap-Aware Convergence -/

section RepairedProposition1

section OverlapDefinitions

variable {I V F : Type*} {α : I → Type*}

/-- Factor-wise disjointness predicate at factor `f`: distinct neighbors `u ≠ v` of `f` have
disjoint variable cluster scopes `S_u` and `S_v`. -/
def HasDisjointNeighborsAt (G : ClusterFactorGraph I V F) (f : F) : Prop :=
  ∀ u v : V, G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v)

theorem hasDisjointNeighborsAt_def (G : ClusterFactorGraph I V F) (f : F) :
    HasDisjointNeighborsAt G f =
      ∀ u v : V, G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v) := by
  dsimp only [HasDisjointNeighborsAt]

@[simp] theorem hasDisjointNeighborsAt_iff (G : ClusterFactorGraph I V F) (f : F) :
    HasDisjointNeighborsAt G f ↔
      ∀ u v : V, G.adj f u → G.adj f v → u ≠ v → Disjoint (G.varScope u) (G.varScope v) :=
  Iff.rfl

theorem hasDisjointFactorNeighbors_iff_forall_hasDisjointNeighborsAt
    (G : ClusterFactorGraph I V F) :
    G.HasDisjointFactorNeighbors ↔ ∀ f : F, HasDisjointNeighborsAt G f := by
  rw [ClusterFactorGraph.hasDisjointFactorNeighbors_iff]; rfl

/-- Overlap-aware factor-strength matrix `M^ov`: for each edge pair `(e₁, e₂)` with
`e₂ = (g, u)`, `u ∈ N(f) \ {v}`, `g ∈ N(u) \ {f}`, its entry equals `factorStrength G φ f v u`
when `HasDisjointNeighborsAt G f` holds, and `1` otherwise. -/
noncomputable def overlapFactorStrengthMatrix [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) :
    Matrix (FactorEdge G) (FactorEdge G) ℝ := by
  classical
  exact fun e₁ e₂ ↦ if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
    if HasDisjointNeighborsAt G e₁.1.1 then factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 1 else 0

theorem overlapFactorStrengthMatrix_def [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) [DecidableRel G.adj]
    [DecidableEq V] [DecidableEq F] [∀ f, Decidable (HasDisjointNeighborsAt G f)] :
    overlapFactorStrengthMatrix G φ = fun e₁ e₂ ↦
      if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
        if HasDisjointNeighborsAt G e₁.1.1 then
          factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 1 else 0 := by
  ext e₁ e₂; dsimp only [overlapFactorStrengthMatrix]; split_ifs <;> rfl

theorem overlapFactorStrengthMatrix_apply [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) [DecidableRel G.adj]
    [DecidableEq V] [DecidableEq F] [∀ f, Decidable (HasDisjointNeighborsAt G f)]
    (e₁ e₂ : FactorEdge G) :
    overlapFactorStrengthMatrix G φ e₁ e₂ =
      if G.adj e₁.1.1 e₂.1.2 ∧ e₂.1.2 ≠ e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 then
        if HasDisjointNeighborsAt G e₁.1.1 then
          factorStrength G φ e₁.1.1 e₁.1.2 e₂.1.2 else 1 else 0 :=
  congrFun (congrFun (overlapFactorStrengthMatrix_def G φ) e₁) e₂

theorem overlapFactorStrengthMatrix_nonneg [Fintype I] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (e₁ e₂ : FactorEdge G) :
    0 ≤ overlapFactorStrengthMatrix G φ e₁ e₂ := by
  classical
  rw [overlapFactorStrengthMatrix_apply]; split_ifs
  · exact factorStrength_nonneg G φ _ _ _
  · exact zero_le_one
  · exact le_rfl

theorem overlapFactorStrengthMatrix_eq_of_hasDisjointFactorNeighbors
    [Fintype I] [∀ i, Fintype (α i)] {G : ClusterFactorGraph I V F} (φ : FactorPotential G α)
    (hdisj : G.HasDisjointFactorNeighbors) :
    overlapFactorStrengthMatrix G φ = factorStrengthMatrix G φ := by
  classical
  rw [hasDisjointFactorNeighbors_iff_forall_hasDisjointNeighborsAt] at hdisj
  ext e₁ e₂; rw [overlapFactorStrengthMatrix_apply, factorStrengthMatrix_apply]
  split_ifs with hcond hAt
  · rfl
  · exact (hAt (hdisj e₁.1.1)).elim
  · rfl

end OverlapDefinitions

section EdgeReduction

variable {I V F : Type*} {α : I → Type*}

private theorem exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {g : ι → ℝ}
    (hsum : 0 < ∑ x : ι, g x) : ∃ x : ι, 0 < g x := by
  by_contra! hle; linarith [Finset.sum_nonpos (s := Finset.univ) (fun x _ ↦ hle x)]

private theorem rawDiscountedBPStep_pos_of_pos
    [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ)
    (η : ℝ) {m : FactorMessage G α} (hm : ∀ f v z, G.adj f v → 0 < m f v z)
    {f : F} {v : V} (hfv : G.adj f v) (zv : ScopedCfg α (G.varScope v)) :
    0 < rawDiscountedBPStep G φ η m f v zv := by
  classical
  obtain ⟨zRest₀, hz₀⟩ := exists_pos_of_sum_pos ((hasPosFactorSlices_iff.mp hslice) f v hfv zv)
  have hterm : ∀ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
      0 < ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v}, ∏ g ∈ Finset.univ with G.adj g v'.1 ∧ g ≠ f,
        (m g v'.1 (subRestrictCfg (G.varScope_subset_factorScope v'.2.1)
          (glueCfg zv zRest))) ^ η := fun _ ↦
    Finset.prod_pos fun v' _ ↦ Finset.prod_pos fun g hg ↦
      Real.rpow_pos_of_pos (hm g v'.1 _ (Finset.mem_filter.mp hg).2.1) η
  rw [rawDiscountedBPStep_def]
  exact Finset.sum_pos' (fun zRest _ ↦ mul_nonneg (hφ f _) (hterm zRest).le)
    ⟨zRest₀, Finset.mem_univ zRest₀, mul_pos hz₀ (hterm zRest₀)⟩

private theorem discountedBPStep_pos_of_pos
    [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ)
    (η : ℝ) {m : FactorMessage G α} (hm : ∀ f v z, G.adj f v → 0 < m f v z)
    {f : F} {v : V} (hfv : G.adj f v) (zv : ScopedCfg α (G.varScope v)) :
    0 < discountedBPStep G φ η m f v zv := by
  classical
  rw [discountedBPStep_apply, normalizeTable_apply]
  exact div_pos (rawDiscountedBPStep_pos_of_pos hφ hslice η hm hfv zv)
    (Finset.sum_pos (fun z _ ↦ rawDiscountedBPStep_pos_of_pos hφ hslice η hm hfv z) ⟨zv, by simp⟩)

private theorem discountedBPStep_isPosProbDist
    [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ)
    (η : ℝ) {m : FactorMessage G α} (hm : ∀ f v z, G.adj f v → 0 < m f v z)
    {f : F} {v : V} (hfv : G.adj f v) [Fintype (ScopedCfg α (G.varScope v))] :
    IsPosProbDist (discountedBPStep G φ η m f v) := by
  classical
  rw [isPosProbDist_iff]
  refine ⟨?_, fun zv ↦ discountedBPStep_pos_of_pos hφ hslice η hm hfv zv⟩
  rw [discountedBPStep_def]
  exact isProbDist_normalizeTable
    (fun zv ↦ (rawDiscountedBPStep_pos_of_pos hφ hslice η hm hfv zv).le)
    (Finset.sum_pos' (fun zv _ ↦ (rawDiscountedBPStep_pos_of_pos hφ hslice η hm hfv zv).le)
      ⟨fun i ↦ Classical.arbitrary (α i.1), Finset.mem_univ _,
        rawDiscountedBPStep_pos_of_pos hφ hslice η hm hfv _⟩)

private theorem discountedBPStep_congr_adj
    [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    {m₁ m₂ : FactorMessage G α} (heq : ∀ g v', G.adj g v' → m₁ g v' = m₂ g v') (f : F) (v : V) :
    discountedBPStep G φ η m₁ f v = discountedBPStep G φ η m₂ f v := by
  classical
  have hraw : rawDiscountedBPStep G φ η m₁ f v = rawDiscountedBPStep G φ η m₂ f v := by
    ext zv; rw [rawDiscountedBPStep_def, rawDiscountedBPStep_def]
    refine Finset.sum_congr rfl fun zRest _ ↦ congrArg (φ f (glueCfg zv zRest) * ·)
      (Finset.prod_congr rfl fun v' _ ↦ Finset.prod_congr rfl fun g hg ↦ ?_)
    rw [heq g v'.1 (Finset.mem_filter.mp hg).2.1]
  rw [discountedBPStep_def, discountedBPStep_def, hraw]

private noncomputable def liftEdgeMsg (G : ClusterFactorGraph I V F)
    (x : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ) : FactorMessage G α := by
  classical
  exact fun f v zv ↦ if h : G.adj f v then x ⟨(f, v), h⟩ zv else 1

private theorem liftEdgeMsg_apply (G : ClusterFactorGraph I V F)
    (x : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ)
    {f : F} {v : V} (hfv : G.adj f v) : liftEdgeMsg G x f v = x ⟨(f, v), hfv⟩ := by
  classical
  ext zv; dsimp only [liftEdgeMsg]; split_ifs; rfl

private noncomputable def edgeBPStep [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    (x : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ)
    (e : FactorEdge G) : ScopedCfg α (G.varScope e.1.2) → ℝ :=
  discountedBPStep G φ η (liftEdgeMsg G x) e.1.1 e.1.2

private theorem edgeBPStep_apply [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    (x : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ) (e : FactorEdge G) :
    edgeBPStep G φ η x e = discountedBPStep G φ η (liftEdgeMsg G x) e.1.1 e.1.2 := rfl

private theorem edgeBPStep_restrict_eq [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ) (m : FactorMessage G α)
    (e : FactorEdge G) :
    edgeBPStep G φ η (fun e' ↦ m e'.1.1 e'.1.2) e = discountedBPStep G φ η m e.1.1 e.1.2 :=
  discountedBPStep_congr_adj G φ η
    (fun _ _ hgv ↦ liftEdgeMsg_apply G (fun e' ↦ m e'.1.1 e'.1.2) hgv) e.1.1 e.1.2

private theorem edgeBPStep_iterate_restrict [Fintype I] [Fintype V] [Fintype F]
    [∀ i, Fintype (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (η : ℝ)
    (m : FactorMessage G α) (k : ℕ) (e : FactorEdge G) :
    (edgeBPStep G φ η)^[k] (fun e' ↦ m e'.1.1 e'.1.2) e =
      (discountedBPStep G φ η)^[k] m e.1.1 e.1.2 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : (fun e' : FactorEdge G ↦ discountedBPStep G φ η m e'.1.1 e'.1.2) =
        edgeBPStep G φ η (fun e' ↦ m e'.1.1 e'.1.2) :=
      funext fun e' ↦ (edgeBPStep_restrict_eq G φ η m e').symm
    rw [← h1]; exact ih (discountedBPStep G φ η m)

end EdgeReduction

section ContractionStep

variable {I V F : Type*} {α : I → Type*}

private lemma choose_neighbor_eq {G : ClusterFactorGraph I V F} {f : F} {v : V}
    (hdisj : HasDisjointNeighborsAt G f) {i : I}
    (hex : ∃ u : {v' : V // G.adj f v' ∧ v' ≠ v}, i ∈ G.varScope u.1)
    {u : {v' : V // G.adj f v' ∧ v' ≠ v}} (hiu : i ∈ G.varScope u.1) :
    Classical.choose hex = u := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj (Classical.choose hex).1 u.1
      (Classical.choose hex).2.1 u.2.1 (fun hval ↦ hne (Subtype.ext hval)))
    (Classical.choose_spec hex) hiu

private noncomputable def splitDisjointDiff (G : ClusterFactorGraph I V F)
    (f : F) (v : V) (hfv : G.adj f v) (hdisj : HasDisjointNeighborsAt G f) :
    ScopedCfg α (G.factorScope f \ G.varScope v) ≃
      (∀ u : {v' : V // G.adj f v' ∧ v' ≠ v}, ScopedCfg α (G.varScope u.1)) ×
        ScopedCfg α (G.factorScope f \ (G.varScope v ∪
          ⋃ u : {v' : V // G.adj f v' ∧ v' ≠ v}, G.varScope u.1)) := by
  classical
  let U := {v' : V // G.adj f v' ∧ v' ≠ v}
  exact
    { toFun := fun zRest ↦
        (fun u i ↦ zRest ⟨i.1, G.varScope_subset_factorScope u.2.1 i.2,
            fun hiv ↦ Set.disjoint_left.mp (hdisj u.1 v u.2.1 hfv u.2.2) i.2 hiv⟩,
          fun i ↦ zRest ⟨i.1, i.2.1, fun hiv ↦ i.2.2 (Or.inl hiv)⟩)
      invFun := fun ⟨zU, zw⟩ i ↦
        if h : ∃ u : U, i.1 ∈ G.varScope u.1 then
          zU (Classical.choose h) ⟨i.1, Classical.choose_spec h⟩
        else zw ⟨i.1, i.2.1, fun hu ↦ hu.elim i.2.2 fun hiu ↦ h (Set.mem_iUnion.mp hiu)⟩
      left_inv := fun zRest ↦ by ext ⟨i, hif, hiv⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨zU, zw⟩ ↦ Prod.ext
        (by ext u ⟨i, hiu⟩; dsimp only; split_ifs with hex
            · cases choose_neighbor_eq hdisj hex hiu; rfl
            · exact (hex ⟨u, hiu⟩).elim)
        (by ext ⟨i, hif, hiS⟩; dsimp only; split_ifs with hex
            · exact (hiS (Or.inr (Set.mem_iUnion.mpr hex))).elim
            · rfl) }

private theorem splitDisjointDiff_symm_apply_of_mem
    (G : ClusterFactorGraph I V F) (f : F) (v : V) (hfv : G.adj f v)
    (hdisj : HasDisjointNeighborsAt G f)
    (zU : ∀ u : {v' : V // G.adj f v' ∧ v' ≠ v}, ScopedCfg α (G.varScope u.1))
    (zw : ScopedCfg α (G.factorScope f \ (G.varScope v ∪
      ⋃ u : {v' : V // G.adj f v' ∧ v' ≠ v}, G.varScope u.1)))
    (u : {v' : V // G.adj f v' ∧ v' ≠ v}) {i : ↥(G.factorScope f \ G.varScope v)}
    (hiu : i.1 ∈ G.varScope u.1) :
    (splitDisjointDiff G f v hfv hdisj).symm (zU, zw) i = zU u ⟨i.1, hiu⟩ := by
  classical
  change (if h : ∃ u' : {v' : V // G.adj f v' ∧ v' ≠ v}, i.1 ∈ G.varScope u'.1 then
    zU (Classical.choose h) ⟨i.1, Classical.choose_spec h⟩ else _) = zU u ⟨i.1, hiu⟩
  split_ifs with hex
  · cases choose_neighbor_eq hdisj hex hiu; rfl
  · exact (hex ⟨u, hiu⟩).elim

private theorem subRestrictCfg_glueCfg_splitDisjointDiff_symm
    (G : ClusterFactorGraph I V F) (f : F) (v : V) (hfv : G.adj f v)
    (hdisj : HasDisjointNeighborsAt G f) (zv : ScopedCfg α (G.varScope v))
    (zU : ∀ u : {v' : V // G.adj f v' ∧ v' ≠ v}, ScopedCfg α (G.varScope u.1))
    (zw : ScopedCfg α (G.factorScope f \ (G.varScope v ∪
      ⋃ u : {v' : V // G.adj f v' ∧ v' ≠ v}, G.varScope u.1)))
    (u : {v' : V // G.adj f v' ∧ v' ≠ v}) :
    subRestrictCfg (G.varScope_subset_factorScope u.2.1)
      (glueCfg zv ((splitDisjointDiff G f v hfv hdisj).symm (zU, zw))) = zU u := by
  ext ⟨i, hiu⟩
  rw [subRestrictCfg_apply, glueCfg_notMem zv _
    (fun hiv ↦ Set.disjoint_left.mp (hdisj u.1 v u.2.1 hfv u.2.2) hiu hiv)]
  exact splitDisjointDiff_symm_apply_of_mem G f v hfv hdisj zU zw u hiu

private theorem tripleCfg_glueCfg_splitDisjointDiff_eq
    (G : ClusterFactorGraph I V F) (f : F) (v : V) (hfv : G.adj f v)
    (hdisj : HasDisjointNeighborsAt G f) (u₀ : {v' : V // G.adj f v' ∧ v' ≠ v})
    (a a' : ScopedCfg α (G.varScope v)) (b : ScopedCfg α (G.varScope u₀.1 \ G.varScope v))
    (Z : ∀ u : {v' : V // G.adj f v' ∧ v' ≠ v}, ScopedCfg α (G.varScope u.1))
    (w : ScopedCfg α (G.factorScope f \ (G.varScope v ∪
      ⋃ u : {v' : V // G.adj f v' ∧ v' ≠ v}, G.varScope u.1)))
    (hb : ∀ i : ↥(G.varScope u₀.1 \ G.varScope v), b i = Z u₀ ⟨i.1, i.2.1⟩) :
    tripleCfg a' b
        (fun i ↦ glueCfg a ((splitDisjointDiff G f v hfv hdisj).symm (Z, w)) ⟨i.1, i.2.1⟩) =
      glueCfg a' ((splitDisjointDiff G f v hfv hdisj).symm (Z, w)) := by
  ext ⟨i, hif⟩; by_cases hiv : i ∈ G.varScope v
  · rw [tripleCfg_mem_left a' b _ hiv, glueCfg_mem a' _ hiv]
  · by_cases hiu₀ : i ∈ G.varScope u₀.1
    · rw [tripleCfg_mem_mid a' b _ hiu₀ hiv, hb ⟨i, hiu₀, hiv⟩, glueCfg_notMem a' _ hiv]
      exact (splitDisjointDiff_symm_apply_of_mem G f v hfv hdisj Z w u₀
        (i := ⟨i, hif, hiv⟩) hiu₀).symm
    · rw [tripleCfg_mem_right a' b _ hiu₀ hiv, glueCfg_notMem a' _ hiv, glueCfg_notMem a _ hiv]

variable [Fintype I] [∀ i, Fintype (α i)]

private theorem sum_inEdges_le_univ
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α} {η : ℝ} (hη : 0 ≤ η)
    [Fintype (FactorEdge G)]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ} (e₁ : FactorEdge G) :
    let U := {v' : V // G.adj e₁.1.1 v' ∧ v' ≠ e₁.1.2}
    let InU (u : U) := {g : F // G.adj g u.1 ∧ g ≠ e₁.1.1}
    ∀ [Fintype (Σ u : U, InU u)],
    (∑ p : Σ u : U, InU u,
      (η • overlapFactorStrengthMatrix G φ) e₁ ⟨(p.2.1, p.1.1), p.2.2.1⟩ *
        hilbertProjectiveDist (x ⟨(p.2.1, p.1.1), p.2.2.1⟩) (y ⟨(p.2.1, p.1.1), p.2.2.1⟩)) ≤
      ∑ e₂ : FactorEdge G,
        (η • overlapFactorStrengthMatrix G φ) e₁ e₂ * hilbertProjectiveDist (x e₂) (y e₂) := by
  classical
  intro U InU instS
  let inToEdge (p : Σ u : U, InU u) : FactorEdge G := ⟨(p.2.1, p.1.1), p.2.2.1⟩
  have hinj : Function.Injective inToEdge := fun ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ hp ↦ by
    obtain rfl : u₁ = u₂ := Subtype.ext (congrArg (fun e : FactorEdge G ↦ e.1.2) hp)
    obtain rfl : g₁ = g₂ := Subtype.ext (congrArg (fun e : FactorEdge G ↦ e.1.1) hp); rfl
  let Fterm (e₂ : FactorEdge G) : ℝ :=
    (η • overlapFactorStrengthMatrix G φ) e₁ e₂ * hilbertProjectiveDist (x e₂) (y e₂)
  rw [show (@Finset.sum _ ℝ _ (@Finset.univ _ instS) (fun p ↦ Fterm (inToEdge p))) =
      ∑ e₂ ∈ Finset.univ.image inToEdge, Fterm e₂ from
    (Finset.sum_image (f := Fterm) (g := inToEdge) (s := @Finset.univ _ instS)
      (fun p _ p' _ h ↦ hinj h)).symm]
  exact Finset.sum_le_univ_sum_of_nonneg fun e₂ ↦ mul_nonneg
    (mul_nonneg hη (overlapFactorStrengthMatrix_nonneg G φ e₁ e₂))
    (hilbertProjectiveDist_nonneg (x e₂) (y e₂))

private theorem hilbertProjectiveDist_overlap_step
    {I V F : Type*} {α : I → Type*} {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) {η : ℝ} (hη : 0 ≤ η)
    [∀ e : FactorEdge G, Fintype (ScopedCfg α (G.varScope e.1.2))]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ}
    (hx : IsPosProbFamily x) (hy : IsPosProbFamily y) {f : F} {v : V}
    {E_in : Type*} [Fintype E_in] (inToEdge : E_in → FactorEdge G)
    (p₀ : E_in) (hp₀_adj : G.adj f (inToEdge p₀).1.2)
    {Z Z' : E_in → ScopedCfg α (G.varScope v) ×
      ScopedCfg α (G.factorScope f \ G.varScope v) → ℝ}
    (hZ_pos : ∀ p q, 0 < Z p q) (h_other : ∀ p, p ≠ p₀ → Z' p = Z p)
    (hZ'_p₀ : ∀ q, Z' p₀ q = (x (inToEdge p₀)
      (subRestrictCfg (G.varScope_subset_factorScope hp₀_adj) (glueCfg q.1 q.2))) ^ η)
    (hZ_p₀ : ∀ q, Z p₀ q = (y (inToEdge p₀)
      (subRestrictCfg (G.varScope_subset_factorScope hp₀_adj) (glueCfg q.1 q.2))) ^ η)
    [Finite (ScopedCfg α (G.varScope v))]
    [iRest : Fintype (ScopedCfg α (G.factorScope f \ G.varScope v))]
    (hslice_fv : ∀ zv : ScopedCfg α (G.varScope v),
      0 < ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v), φ f (glueCfg zv zRest)) :
    hilbertProjectiveDist
      (fun zv ↦ ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
        φ f (glueCfg zv zRest) * ∏ p : E_in, Z' p (zv, zRest))
      (fun zv ↦ ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
        φ f (glueCfg zv zRest) * ∏ p : E_in, Z p (zv, zRest)) ≤
      η * hilbertProjectiveDist (x (inToEdge p₀)) (y (inToEdge p₀)) := by
  classical
  have _ : Fintype (ScopedCfg α (G.varScope v)) := Fintype.ofFinite _
  let e₀ : FactorEdge G := inToEdge p₀
  let proj : ScopedCfg α (G.varScope v) × ScopedCfg α (G.factorScope f \ G.varScope v) →
      ScopedCfg α (G.varScope e₀.1.2) :=
    fun q ↦ subRestrictCfg (G.varScope_subset_factorScope hp₀_adj) (glueCfg q.1 q.2)
  let K : ScopedCfg α (G.varScope v) → ScopedCfg α (G.varScope e₀.1.2) → ℝ := fun zv c ↦
    ∑ zRest ∈ (@Finset.univ _ iRest).filter (fun zRest ↦ proj (zv, zRest) = c),
      φ f (glueCfg zv zRest) * ∏ p ∈ Finset.univ.erase p₀, Z p (zv, zRest)
  have hK_nn : ∀ zv c, 0 ≤ K zv c := fun zv c ↦ Finset.sum_nonneg fun zRest _ ↦
    mul_nonneg (hφ f _) (Finset.prod_nonneg fun p _ ↦ (hZ_pos p _).le)
  have hK_row : ∀ zv, ∃ c, 0 < K zv c := fun zv ↦ by
    obtain ⟨zRest₀, hz₀⟩ := exists_pos_of_sum_pos (hslice_fv zv)
    exact ⟨proj (zv, zRest₀), Finset.sum_pos'
      (fun zRest _ ↦ mul_nonneg (hφ f _) (Finset.prod_nonneg fun p _ ↦ (hZ_pos p _).le))
      ⟨zRest₀, Finset.mem_filter.mpr ⟨Finset.mem_univ zRest₀, rfl⟩,
        mul_pos hz₀ (Finset.prod_pos fun p _ ↦ hZ_pos p _)⟩⟩
  have hfactor : ∀ (W_in : E_in → _ → ℝ), (∀ p, p ≠ p₀ → W_in p = Z p) →
      ∀ (vec : ScopedCfg α (G.varScope e₀.1.2) → ℝ), (∀ q, W_in p₀ q = vec (proj q)) →
      (fun zv ↦ ∑ zRest ∈ @Finset.univ _ iRest,
        φ f (glueCfg zv zRest) * ∏ p : E_in, W_in p (zv, zRest)) =
        fun zv ↦ ∑ c : ScopedCfg α (G.varScope e₀.1.2), K zv c * vec c :=
    fun W_in hWo vec hWp₀ ↦ by
      ext zv; dsimp only [K]
      have hfib : ∀ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
          φ f (glueCfg zv zRest) * ∏ p : E_in, W_in p (zv, zRest) =
            (φ f (glueCfg zv zRest) * ∏ p ∈ Finset.univ.erase p₀, Z p (zv, zRest)) *
              vec (proj (zv, zRest)) := fun zRest ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun p ↦ W_in p (zv, zRest)) (Finset.mem_univ p₀),
          hWp₀ (zv, zRest), Finset.prod_congr rfl fun p hp ↦
            congrFun (hWo p (Finset.mem_erase.mp hp).1) (zv, zRest)]
        ring
      simp_rw [hfib, Finset.sum_mul]
      rw [← Finset.sum_fiberwise (@Finset.univ _ iRest) (fun zRest ↦ proj (zv, zRest))
        (fun zRest ↦ (φ f (glueCfg zv zRest) * ∏ p ∈ Finset.univ.erase p₀, Z p (zv, zRest)) *
          vec (proj (zv, zRest)))]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun zR hz ↦ by
        rw [(Finset.mem_filter.mp hz).2]
  rw [hfactor Z' h_other (fun c ↦ (x e₀ c) ^ η) hZ'_p₀,
    hfactor Z (fun _ _ ↦ rfl) (fun c ↦ (y e₀ c) ^ η) hZ_p₀]
  have hcontr := hilbertProjectiveDist_mulVec_le_birkhoffCoeff hK_nn hK_row
    (fun c ↦ Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hx e₀).pos c) η)
    (fun c ↦ Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hy e₀).pos c) η)
  rw [hilbertProjectiveDist_rpow ((isPosProbFamily_iff.mp hx e₀).pos)
    ((isPosProbFamily_iff.mp hy e₀).pos) hη] at hcontr
  exact hcontr.trans (mul_le_of_le_one_left
    (mul_nonneg hη (hilbertProjectiveDist_nonneg _ _)) (birkhoffCoeff_le_one K))

section ContractionStepBody

variable [Fintype V] [Fintype F]

private theorem raw_norm_edgeBPStep_eq
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) (η : ℝ)
    [∀ e : FactorEdge G, Fintype (ScopedCfg α (G.varScope e.1.2))]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ}
    (hx : IsPosProbFamily x) (hy : IsPosProbFamily y) (e₁ : FactorEdge G) :
    hilbertProjectiveDist (edgeBPStep G φ η x e₁) (edgeBPStep G φ η y e₁) =
      hilbertProjectiveDist (rawDiscountedBPStep G φ η (liftEdgeMsg G x) e₁.1.1 e₁.1.2)
        (rawDiscountedBPStep G φ η (liftEdgeMsg G y) e₁.1.1 e₁.1.2) := by
  have hpos : ∀ (zmsg : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ),
      IsPosProbFamily zmsg → ∀ g v' z, G.adj g v' → 0 < liftEdgeMsg G zmsg g v' z :=
    fun zmsg hz g v' z hgv ↦ by
      rw [liftEdgeMsg_apply G zmsg hgv]; exact (isPosProbFamily_iff.mp hz ⟨(g, v'), hgv⟩).pos z
  rw [edgeBPStep_apply, edgeBPStep_apply, discountedBPStep_def, discountedBPStep_def]
  simp_rw [normalizeTable_def]
  exact hilbertProjectiveDist_normalize
    (rawDiscountedBPStep_pos_of_pos hφ hslice η (hpos x hx) e₁.2)
    (rawDiscountedBPStep_pos_of_pos hφ hslice η (hpos y hy) e₁.2)

private theorem hilbertProjectiveDist_edgeBPStep_disjoint
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 ≤ η)
    [Fintype (FactorEdge G)] [∀ e : FactorEdge G, Fintype (ScopedCfg α (G.varScope e.1.2))]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ}
    (hx : IsPosProbFamily x) (hy : IsPosProbFamily y)
    (e₁ : FactorEdge G) (hdisj : HasDisjointNeighborsAt G e₁.1.1) :
    hilbertProjectiveDist (edgeBPStep G φ η x e₁) (edgeBPStep G φ η y e₁) ≤
      ∑ e₂ : FactorEdge G,
        (η • overlapFactorStrengthMatrix G φ) e₁ e₂ * hilbertProjectiveDist (x e₂) (y e₂) := by
  classical
  set f := e₁.1.1; set v := e₁.1.2; have hfv : G.adj f v := e₁.2
  rw [raw_norm_edgeBPStep_eq hφ hslice η hx hy e₁]
  let U := {v' : V // G.adj f v' ∧ v' ≠ v}; let InU (u : U) := {g : F // G.adj g u.1 ∧ g ≠ f}
  let InEdge (u : U) (g : InU u) : FactorEdge G := ⟨(g.1, u.1), g.2.1⟩
  let agg (zmsg : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ)
      (u : U) (zu : ScopedCfg α (G.varScope u.1)) : ℝ :=
    ∏ g : InU u, (zmsg (InEdge u g) zu) ^ η
  have hagg_pos : ∀ zmsg, IsPosProbFamily zmsg → ∀ u zu, 0 < agg zmsg u zu := fun _ hz u zu ↦
    Finset.prod_pos fun g _ ↦
      Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hz (InEdge u g)).pos zu) η
  have hagg_dist : ∀ u : U, hilbertProjectiveDist (agg x u) (agg y u) ≤
      ∑ g : InU u, η * hilbertProjectiveDist (x (InEdge u g)) (y (InEdge u g)) := fun u ↦
    (hilbertProjectiveDist_prod_le (D := ScopedCfg α (G.varScope u.1)) (Finset.univ : Finset _)
      (fun g _ zu ↦ Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hx (InEdge u g)).pos zu) η)
      (fun g _ zu ↦ Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hy (InEdge u g)).pos zu) η)
    ).trans_eq (Finset.sum_congr rfl fun g _ ↦ hilbertProjectiveDist_rpow
      ((isPosProbFamily_iff.mp hx (InEdge u g)).pos)
      ((isPosProbFamily_iff.mp hy (InEdge u g)).pos) hη)
  let sEquiv := splitDisjointDiff (α := α) G f v hfv hdisj
  let β (u : U) := ScopedCfg α (G.varScope u.1)
  let W := ScopedCfg α (G.factorScope f \ (G.varScope v ∪ ⋃ u : U, G.varScope u.1))
  let kern (zv : ScopedCfg α (G.varScope v)) (zU : ∀ u : U, β u) (zw : W) : ℝ :=
    φ f (glueCfg zv (sEquiv.symm (zU, zw)))
  have hkern_row : ∀ zv, ∃ zU zw, 0 < kern zv zU zw := fun zv ↦ by
    obtain ⟨zRest₀, hz₀⟩ := exists_pos_of_sum_pos ((hasPosFactorSlices_iff.mp hslice) f v hfv zv)
    exact ⟨(sEquiv zRest₀).1, (sEquiv zRest₀).2, by
      dsimp only [kern]; rw [sEquiv.symm_apply_apply]; exact hz₀⟩
  have hraw_multi : ∀ zmsg, rawDiscountedBPStep G φ η (liftEdgeMsg G zmsg) f v =
      fun zv ↦ ∑ zU : (∀ u : U, β u), ∑ zw : W, kern zv zU zw * ∏ u : U, agg zmsg u (zU u) :=
    fun zmsg ↦ by
      ext zv; rw [rawDiscountedBPStep_def, ← sEquiv.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zU _ ↦ Finset.sum_congr rfl fun zw _ ↦ congrArg _
        (Finset.prod_congr rfl fun u _ ↦ ?_)
      dsimp only [agg]
      rw [subRestrictCfg_glueCfg_splitDisjointDiff_symm G f v hfv hdisj zv zU zw u,
        Finset.prod_subtype (p := fun g : F ↦ G.adj g u.1 ∧ g ≠ f)
          (Finset.univ.filter fun g : F ↦ G.adj g u.1 ∧ g ≠ f) (fun g ↦ by simp)]
      exact Finset.prod_congr rfl fun g _ ↦ by rw [liftEdgeMsg_apply G zmsg g.2.1]
  have hM_slice : ∀ (u₀ : U) (zv zv' : ScopedCfg α (G.varScope v))
      (zU zU' : ∀ u : U, β u) (zw zw' : W), zv ≠ zv' → zU u₀ ≠ zU' u₀ →
      let m₁ := Real.sqrt (kern zv zU zw * kern zv' zU' zw')
      let m₂ := Real.sqrt (kern zv' zU zw * kern zv zU' zw')
      m₁ + m₂ = 0 ∨ (m₁ - m₂) / (m₁ + m₂) ≤ factorStrength G φ f v u₀.1 := by
    intro u₀ zv zv' zU zU' zw zw' hzv hzU
    let zu : ScopedCfg α (G.varScope u₀.1 \ G.varScope v) := fun i ↦ zU u₀ ⟨i.1, i.2.1⟩
    let zu' : ScopedCfg α (G.varScope u₀.1 \ G.varScope v) := fun i ↦ zU' u₀ ⟨i.1, i.2.1⟩
    have hzu_ne : zu ≠ zu' := fun h ↦ hzU <| by
      ext ⟨i, hi⟩
      exact congrFun h ⟨i, hi, fun hiv ↦ Set.disjoint_left.mp (hdisj u₀.1 v u₀.2.1 hfv u₀.2.2)
        hi hiv⟩
    have hle := le_factorStrength G φ hfv u₀.2.1 hzv hzu_ne
      (fun i ↦ glueCfg zv (sEquiv.symm (zU, zw)) ⟨i.1, i.2.1⟩)
      (fun i ↦ glueCfg zv' (sEquiv.symm (zU', zw')) ⟨i.1, i.2.1⟩)
    dsimp only [kern] at *
    rw [tripleCfg_glueCfg_splitDisjointDiff_eq G f v hfv hdisj u₀ zv zv zu zU zw (fun _ ↦ rfl),
      tripleCfg_glueCfg_splitDisjointDiff_eq G f v hfv hdisj u₀ zv' zv' zu' zU' zw' (fun _ ↦ rfl),
      tripleCfg_glueCfg_splitDisjointDiff_eq G f v hfv hdisj u₀ zv zv' zu zU zw (fun _ ↦ rfl),
      tripleCfg_glueCfg_splitDisjointDiff_eq G f v hfv hdisj u₀ zv' zv zu' zU' zw'
        (fun _ ↦ rfl)] at hle
    by_cases h0 : Real.sqrt (kern zv zU zw * kern zv' zU' zw') +
        Real.sqrt (kern zv' zU zw * kern zv zU' zw') = 0
    · exact Or.inl h0
    · right; rw [factorCrossRatio_apply] at hle; split_ifs at hle with h0'
      · exact absurd h0' h0
      · exact hle
  have hmulti := hilbertProjectiveDist_multilinear_le_rowSwap (fun _ _ _ ↦ hφ f _) hkern_row
    (fun u ↦ factorStrength_nonneg G φ f v u.1) (fun u ↦ factorStrength_le_one G φ f v u.1)
    hM_slice (fun u ↦ hagg_pos x hx u) (fun u ↦ hagg_pos y hy u)
  rw [← hraw_multi x, ← hraw_multi y] at hmulti
  refine hmulti.trans ?_
  have hstep1 : ∑ u : U, factorStrength G φ f v u.1 * hilbertProjectiveDist (agg x u) (agg y u) ≤
      ∑ u : U, ∑ g : InU u, (η • overlapFactorStrengthMatrix G φ) e₁ (InEdge u g) *
        hilbertProjectiveDist (x (InEdge u g)) (y (InEdge u g)) := by
    refine Finset.sum_le_sum fun u _ ↦
      (mul_le_mul_of_nonneg_left (hagg_dist u) (factorStrength_nonneg G φ f v u.1)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, overlapFactorStrengthMatrix_apply]
    have hcond : G.adj f u.1 ∧ u.1 ≠ v ∧ g.1 ≠ f := ⟨u.2.1, u.2.2, g.2.2⟩
    simp only [f, v, InEdge]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim]
    ring
  refine hstep1.trans ?_
  rw [← Fintype.sum_sigma' (fun u g ↦ (η • overlapFactorStrengthMatrix G φ) e₁ (InEdge u g) *
      hilbertProjectiveDist (x (InEdge u g)) (y (InEdge u g)))]
  exact sum_inEdges_le_univ hη e₁

private theorem hilbertProjectiveDist_edgeBPStep_overlap
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 ≤ η)
    [Fintype (FactorEdge G)] [∀ e : FactorEdge G, Fintype (ScopedCfg α (G.varScope e.1.2))]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ}
    (hx : IsPosProbFamily x) (hy : IsPosProbFamily y)
    (e₁ : FactorEdge G) (hdisj : ¬ HasDisjointNeighborsAt G e₁.1.1) :
    hilbertProjectiveDist (edgeBPStep G φ η x e₁) (edgeBPStep G φ η y e₁) ≤
      ∑ e₂ : FactorEdge G,
        (η • overlapFactorStrengthMatrix G φ) e₁ e₂ * hilbertProjectiveDist (x e₂) (y e₂) := by
  classical
  set f := e₁.1.1; set v := e₁.1.2; have hfv : G.adj f v := e₁.2
  rw [raw_norm_edgeBPStep_eq hφ hslice η hx hy e₁]
  let U := {v' : V // G.adj f v' ∧ v' ≠ v}; let InU (u : U) := {g : F // G.adj g u.1 ∧ g ≠ f}
  let E_in := Σ u : U, InU u; let inToEdge (p : E_in) : FactorEdge G := ⟨(p.2.1, p.1.1), p.2.2.1⟩
  let Q := ScopedCfg α (G.varScope v) × ScopedCfg α (G.factorScope f \ G.varScope v)
  let eval (W_in : E_in → Q → ℝ) (zv : ScopedCfg α (G.varScope v)) : ℝ :=
    ∑ zRest : ScopedCfg α (G.factorScope f \ G.varScope v),
      φ f (glueCfg zv zRest) * ∏ p : E_in, W_in p (zv, zRest)
  let mkW (zmsg : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ) (p : E_in) (q : Q) :
      ℝ := (zmsg (inToEdge p)
        (subRestrictCfg (G.varScope_subset_factorScope p.1.2.1) (glueCfg q.1 q.2))) ^ η
  let WX := mkW x; let WY := mkW y
  have heval_eq : ∀ zmsg, rawDiscountedBPStep G φ η (liftEdgeMsg G zmsg) f v = eval (mkW zmsg) :=
    fun zmsg ↦ by
      ext zv; rw [rawDiscountedBPStep_def]
      refine Finset.sum_congr rfl fun zRest _ ↦ congrArg (φ f (glueCfg zv zRest) * ·) ?_
      rw [Fintype.prod_sigma (fun p : E_in ↦ mkW zmsg p (zv, zRest))]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_subtype (p := fun g : F ↦ G.adj g u.1 ∧ g ≠ f)
        (Finset.univ.filter fun g : F ↦ G.adj g u.1 ∧ g ≠ f) (fun g ↦ by simp)]
      exact Finset.prod_congr rfl fun g _ ↦ by rw [liftEdgeMsg_apply G zmsg g.2.1]
  let hyb (s : Finset E_in) (p : E_in) : Q → ℝ := if p ∈ s then WX p else WY p
  have hhyb_pos : ∀ s p q, 0 < hyb s p q := fun s p q ↦ by
    dsimp only [hyb]; split_ifs
    · exact Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hx (inToEdge p)).pos _) η
    · exact Real.rpow_pos_of_pos ((isPosProbFamily_iff.mp hy (inToEdge p)).pos _) η
  have heval_pos : ∀ s zv, 0 < eval (hyb s) zv := fun s zv ↦ by
    obtain ⟨zRest₀, hz₀⟩ := exists_pos_of_sum_pos ((hasPosFactorSlices_iff.mp hslice) f v hfv zv)
    exact Finset.sum_pos'
      (fun zRest _ ↦ mul_nonneg (hφ f _) (Finset.prod_nonneg fun p _ ↦ (hhyb_pos s p _).le))
      ⟨zRest₀, Finset.mem_univ zRest₀, mul_pos hz₀ (Finset.prod_pos fun p _ ↦ hhyb_pos s p _)⟩
  have hstep_tele : ∀ s : Finset E_in, hilbertProjectiveDist (eval (hyb s)) (eval WY) ≤
      ∑ p ∈ s, η * hilbertProjectiveDist (x (inToEdge p)) (y (inToEdge p)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [show hyb ∅ = WY from
        funext fun p ↦ funext fun q ↦ congrFun (ite_eq_right_iff.mpr (by simp)) q]
      simp [hilbertProjectiveDist_self]
    | @insert p₀ t hp₀ ih =>
      rw [Finset.sum_insert hp₀]
      refine (hilbertProjectiveDist_triangle (eval (hyb (insert p₀ t))) (eval WY)
        (y := eval (hyb t)) (fun zv ↦ (heval_pos t zv).ne')).trans (add_le_add ?_ ih)
      exact hilbertProjectiveDist_overlap_step hφ hη hx hy inToEdge p₀ p₀.1.2.1 (hhyb_pos t)
        (fun p hp ↦ by
          ext q; dsimp only [hyb]; by_cases hpt : p ∈ t
          · simp only [Finset.mem_insert, hpt, or_true, ↓reduceIte]
          · simp only [Finset.mem_insert, hp, hpt, or_self, ↓reduceIte])
        (fun _ ↦ by
          dsimp only [hyb]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self p₀ t) h])
        (fun _ ↦ by dsimp only [hyb]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp₀])
        (fun zv ↦ (hasPosFactorSlices_iff.mp hslice) f v hfv zv)
  have hfull := hstep_tele Finset.univ
  rw [show hyb Finset.univ = WX from
      funext fun p ↦ funext fun q ↦ congrFun (ite_eq_left_iff.mpr (by simp)) q,
    ← heval_eq x, ← heval_eq y] at hfull
  refine hfull.trans (Eq.trans_le (Finset.sum_congr rfl fun p _ ↦ ?_) (sum_inEdges_le_univ hη e₁))
  rw [Matrix.smul_apply, smul_eq_mul, overlapFactorStrengthMatrix_apply]
  have hcond : G.adj f p.1.1 ∧ p.1.1 ≠ v ∧ p.2.1 ≠ f := ⟨p.1.2.1, p.1.2.2, p.2.2.2⟩
  simp only [f, v, inToEdge]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
    ite_eq_right_iff.mpr fun h ↦ (hdisj h).elim, mul_one]

private theorem hilbertProjectiveDist_edgeBPStep_le
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 ≤ η)
    [Fintype (FactorEdge G)] [∀ e : FactorEdge G, Fintype (ScopedCfg α (G.varScope e.1.2))]
    {x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ}
    (hx : IsPosProbFamily x) (hy : IsPosProbFamily y) (e₁ : FactorEdge G) :
    hilbertProjectiveDist (edgeBPStep G φ η x e₁) (edgeBPStep G φ η y e₁) ≤
      ∑ e₂ : FactorEdge G,
        (η • overlapFactorStrengthMatrix G φ) e₁ e₂ * hilbertProjectiveDist (x e₂) (y e₂) := by
  by_cases hdisj : HasDisjointNeighborsAt G e₁.1.1
  · exact hilbertProjectiveDist_edgeBPStep_disjoint hφ hslice hη hx hy e₁ hdisj
  · exact hilbertProjectiveDist_edgeBPStep_overlap hφ hslice hη hx hy e₁ hdisj

end ContractionStepBody

end ContractionStep

section MainConvergenceTheorems

variable {I V F : Type*} {α : I → Type*}
variable [Fintype I] [Fintype F] [∀ i, Fintype (α i)]

private theorem perronRoot_smul_nonneg {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius,
    show (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal by ext i j; simp,
    gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem tendsto_clusterBelief_of_tendsto
    (G : ClusterFactorGraph I V F)
    {mSeq : ℕ → FactorMessage G α} {mStar : FactorMessage G α}
    (hmStar : ∀ f v z, G.adj f v → 0 < mStar f v z)
    (htend : ∀ f v z, G.adj f v → Tendsto (fun k ↦ mSeq k f v z) atTop (𝓝 (mStar f v z)))
    (v : V) (zv : ScopedCfg α (G.varScope v)) :
    Tendsto (fun k ↦ clusterBelief G (mSeq k) v zv) atTop (𝓝 (clusterBelief G mStar v zv)) := by
  classical
  have hraw : ∀ z : ScopedCfg α (G.varScope v), Tendsto (fun k ↦ rawClusterBelief G (mSeq k) v z)
      atTop (𝓝 (rawClusterBelief G mStar v z)) := fun z ↦ by
    simp_rw [rawClusterBelief_apply]
    exact tendsto_finsetProd _ fun f hf ↦ htend f v z (Finset.mem_filter.mp hf).2
  have hden_pos : 0 < ∑ z : ScopedCfg α (G.varScope v), rawClusterBelief G mStar v z :=
    Finset.sum_pos (fun z _ ↦ by
      rw [rawClusterBelief_apply]
      exact Finset.prod_pos fun f hf ↦ hmStar f v z (Finset.mem_filter.mp hf).2)
      ⟨zv, Finset.mem_univ zv⟩
  simp_rw [clusterBelief_apply, normalizeTable_apply]
  exact (hraw zv).div (tendsto_finsetSum Finset.univ fun z _ ↦ hraw z) hden_pos.ne'

variable [Fintype V]

/-- **General Repaired Proposition 1 (`prop:factor_strength`)**: for any finite clustered factor
graph `G` (including overlapping neighbor scopes), nonnegative `φ` with `HasPosFactorSlices G φ`,
and `η ≥ 0` with `η * Matrix.perronRoot (overlapFactorStrengthMatrix G φ) < 1`,
`discountedBPStep G φ η` has a unique positive probability fixed point `mStar` and converges
globally from every positive initialization. -/
theorem existsUnique_fixedPoint_and_tendsto_discountedBPStep
    [∀ i, Nonempty (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ [Fintype (FactorEdge G)],
      η * Matrix.perronRoot (overlapFactorStrengthMatrix G φ) < 1) :
    ∃ mStar : FactorMessage G α,
      (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (mStar f v)) ∧
      discountedBPStep G φ η mStar = mStar ∧
      (∀ m' : FactorMessage G α,
        (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (m' f v)) →
        (∀ f v, G.adj f v → discountedBPStep G φ η m' f v = m' f v) →
        ∀ f v, G.adj f v → m' f v = mStar f v) ∧
      (∀ m₀ : FactorMessage G α, (∀ f v z, 0 < m₀ f v z) →
        (∀ f v z, G.adj f v →
          Tendsto (fun k ↦ (discountedBPStep G φ η)^[k] m₀ f v z) atTop (𝓝 (mStar f v z))) ∧
        (∀ v z, Tendsto (fun k ↦ clusterBelief G ((discountedBPStep G φ η)^[k] m₀) v z)
          atTop (𝓝 (clusterBelief G mStar v z)))) := by
  classical
  let B : Matrix (FactorEdge G) (FactorEdge G) ℝ := η • overlapFactorStrengthMatrix G φ
  have hB_nn : ∀ e₁ e₂ : FactorEdge G, 0 ≤ B e₁ e₂ := fun e₁ e₂ ↦
    mul_nonneg hη (overlapFactorStrengthMatrix_nonneg G φ e₁ e₂)
  have hρ : Matrix.perronRoot B < 1 := by
    rw [show B = η • overlapFactorStrengthMatrix G φ from rfl, perronRoot_smul_nonneg hη]
    exact @hsub _
  have hT_pos_prob : ∀ x : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ,
      (∀ e a, 0 < x e a) → IsPosProbFamily (edgeBPStep G φ η x) := fun x hx ↦
    isPosProbFamily_iff.mpr fun e ↦ discountedBPStep_isPosProbDist hφ hslice η
      (fun g v' z hgv ↦ by rw [liftEdgeMsg_apply G x hgv]; exact hx ⟨(g, v'), hgv⟩ z) e.2
  have hT_lip : ∀ x y : ∀ e : FactorEdge G, ScopedCfg α (G.varScope e.1.2) → ℝ,
      IsPosProbFamily x → IsPosProbFamily y → ∀ e : FactorEdge G,
        hilbertProjectiveDist (edgeBPStep G φ η x e) (edgeBPStep G φ η y e) ≤
          ∑ e₂ : FactorEdge G, B e e₂ * hilbertProjectiveDist (x e₂) (y e₂) :=
    fun x y hx hy e ↦ hilbertProjectiveDist_edgeBPStep_le hφ hslice hη hx hy e
  obtain ⟨xStar, ⟨hxStar_fam, hxStar_fix⟩, hxStar_uniq⟩ := existsUnique_isPosProbFamily_fixedPoint
    hB_nn hρ (fun x hx ↦ hT_pos_prob x fun e a ↦ (isPosProbFamily_iff.mp hx e).pos a) hT_lip
  let mStar : FactorMessage G α := discountedBPStep G φ η (liftEdgeMsg G xStar)
  have hmStar_edge : ∀ {f : F} {v : V} (hfv : G.adj f v), mStar f v = xStar ⟨(f, v), hfv⟩ :=
    fun hfv ↦ by dsimp only [mStar]; rw [← edgeBPStep_apply G φ η xStar ⟨(_, _), hfv⟩,
      congrFun hxStar_fix ⟨(_, _), hfv⟩]
  have hmStar_pos : ∀ f v [Fintype (ScopedCfg α (G.varScope v))],
      G.adj f v → IsPosProbDist (mStar f v) := fun f v instF hfv ↦ by
    rw [hmStar_edge hfv,
      Subsingleton.elim instF (Pi.instFintype : Fintype (ScopedCfg α (G.varScope v)))]
    exact isPosProbFamily_iff.mp hxStar_fam ⟨(f, v), hfv⟩
  refine ⟨mStar, hmStar_pos, by
      ext f v zv; refine congrFun (discountedBPStep_congr_adj G φ η (fun g v' hgv ↦ ?_) f v) zv
      rw [hmStar_edge hgv, liftEdgeMsg_apply G xStar hgv],
    fun m' hm'_pos hm'_fix f v hfv ↦ by
      rw [hmStar_edge hfv]
      exact congrFun (hxStar_uniq (fun e ↦ m' e.1.1 e.1.2)
        ⟨isPosProbFamily_iff.mpr fun e ↦ by simpa using hm'_pos e.1.1 e.1.2 e.2, by
          ext e zv; rw [edgeBPStep_restrict_eq G φ η m' e]
          exact congrFun (hm'_fix e.1.1 e.1.2 e.2) zv⟩) ⟨(f, v), hfv⟩,
    fun m₀ hm₀ ↦ ?_⟩
  have hconv := (tendsto_iterate_of_pos hB_nn hρ hT_pos_prob hT_lip hxStar_fam hxStar_fix
    (fun e a ↦ hm₀ e.1.1 e.1.2 a)).2
  have hmsg_tend : ∀ f v z, G.adj f v →
      Tendsto (fun k ↦ (discountedBPStep G φ η)^[k] m₀ f v z) atTop (𝓝 (mStar f v z)) :=
    fun f v z hfv ↦ by
      rw [hmStar_edge hfv]
      exact (hconv ⟨(f, v), hfv⟩ z).congr fun k ↦
        congrFun (edgeBPStep_iterate_restrict G φ η m₀ k ⟨(f, v), hfv⟩) z
  exact ⟨hmsg_tend, fun v zv ↦ tendsto_clusterBelief_of_tendsto G
    (fun f v z hfv ↦ (hmStar_pos f v hfv).pos z) hmsg_tend v zv⟩

/-- **Disjoint-Neighbor Repaired Proposition 1 (`prop:factor_strength`)**: under
`G.HasDisjointFactorNeighbors`, nonnegative `φ` with `HasPosFactorSlices G φ`, and `η ≥ 0`
satisfying `η * Matrix.perronRoot (factorStrengthMatrix G φ) < 1`, `discountedBPStep G φ η`
converges globally to a unique strictly positive fixed point `mStar`. -/
theorem existsUnique_fixedPoint_and_tendsto_of_hasDisjointFactorNeighbors
    [∀ i, Nonempty (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (hdisj : G.HasDisjointFactorNeighbors) (hφ : ∀ f z, 0 ≤ φ f z)
    (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ [Fintype (FactorEdge G)],
      η * Matrix.perronRoot (factorStrengthMatrix G φ) < 1) :
    ∃ mStar : FactorMessage G α,
      (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (mStar f v)) ∧
      discountedBPStep G φ η mStar = mStar ∧
      (∀ m' : FactorMessage G α,
        (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (m' f v)) →
        (∀ f v, G.adj f v → discountedBPStep G φ η m' f v = m' f v) →
        ∀ f v, G.adj f v → m' f v = mStar f v) ∧
      (∀ m₀ : FactorMessage G α, (∀ f v z, 0 < m₀ f v z) →
        (∀ f v z, G.adj f v →
          Tendsto (fun k ↦ (discountedBPStep G φ η)^[k] m₀ f v z) atTop (𝓝 (mStar f v z))) ∧
        (∀ v z, Tendsto (fun k ↦ clusterBelief G ((discountedBPStep G φ η)^[k] m₀) v z)
          atTop (𝓝 (clusterBelief G mStar v z)))) :=
  existsUnique_fixedPoint_and_tendsto_discountedBPStep G φ hφ hslice hη fun [_] ↦ by
    rw [overlapFactorStrengthMatrix_eq_of_hasDisjointFactorNeighbors φ hdisj]; exact hsub

/-- Exact paper-form spectral-radius corollary (`prop:factor_strength`) for `η > 0`:
`Matrix.perronRoot (factorStrengthMatrix G φ) < 1 / η` implies global convergence of `BP(η)` on
disjoint-neighbor factor graphs with `HasPosFactorSlices`. -/
theorem existsUnique_fixedPoint_and_tendsto_of_perronRoot_lt_inv
    [∀ i, Nonempty (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (hdisj : G.HasDisjointFactorNeighbors) (hφ : ∀ f z, 0 ≤ φ f z)
    (hslice : HasPosFactorSlices G φ) {η : ℝ} (hη : 0 < η)
    (hsub : ∀ [Fintype (FactorEdge G)],
      Matrix.perronRoot (factorStrengthMatrix G φ) < 1 / η) :
    ∃ mStar : FactorMessage G α,
      (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (mStar f v)) ∧
      discountedBPStep G φ η mStar = mStar ∧
      (∀ m' : FactorMessage G α,
        (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (m' f v)) →
        (∀ f v, G.adj f v → discountedBPStep G φ η m' f v = m' f v) →
        ∀ f v, G.adj f v → m' f v = mStar f v) ∧
      (∀ m₀ : FactorMessage G α, (∀ f v z, 0 < m₀ f v z) →
        (∀ f v z, G.adj f v →
          Tendsto (fun k ↦ (discountedBPStep G φ η)^[k] m₀ f v z) atTop (𝓝 (mStar f v z))) ∧
        (∀ v z, Tendsto (fun k ↦ clusterBelief G ((discountedBPStep G φ η)^[k] m₀) v z)
          atTop (𝓝 (clusterBelief G mStar v z)))) :=
  existsUnique_fixedPoint_and_tendsto_of_hasDisjointFactorNeighbors G φ hdisj hφ hslice hη.le
    fun [_] ↦ by rw [mul_comm, ← lt_div_iff₀ hη]; exact hsub

/-- **Existence of an explicit positive convergence threshold**
(`Sections/convergence.tex:14,59`): for any finite clustered factor graph `G` and nonnegative `φ`
with `HasPosFactorSlices G φ` (including overlapping neighbor scopes),
`ηStar := 1 / (Matrix.perronRoot (overlapFactorStrengthMatrix G φ) + 1) ∈ (0, 1]` guarantees
convergence for all `η ∈ [0, ηStar)`. -/
theorem exists_pos_discount_threshold
    [∀ i, Nonempty (α i)] (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    (hφ : ∀ f z, 0 ≤ φ f z) (hslice : HasPosFactorSlices G φ) :
    ∃ ηStar ∈ Set.Ioc (0 : ℝ) 1,
      ∀ η ∈ Set.Ico (0 : ℝ) ηStar,
        ∃ mStar : FactorMessage G α,
          (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (mStar f v)) ∧
          discountedBPStep G φ η mStar = mStar ∧
          (∀ m' : FactorMessage G α,
            (∀ f v [Fintype (ScopedCfg α (G.varScope v))], G.adj f v → IsPosProbDist (m' f v)) →
            (∀ f v, G.adj f v → discountedBPStep G φ η m' f v = m' f v) →
            ∀ f v, G.adj f v → m' f v = mStar f v) ∧
          (∀ m₀ : FactorMessage G α, (∀ f v z, 0 < m₀ f v z) →
            (∀ f v z, G.adj f v →
              Tendsto (fun k ↦ (discountedBPStep G φ η)^[k] m₀ f v z) atTop (𝓝 (mStar f v z))) ∧
            (∀ v z, Tendsto (fun k ↦ clusterBelief G ((discountedBPStep G φ η)^[k] m₀) v z)
              atTop (𝓝 (clusterBelief G mStar v z)))) := by
  classical
  let ρ := Matrix.perronRoot (overlapFactorStrengthMatrix G φ)
  have hρ : 0 ≤ ρ := Matrix.perronRoot_nonneg _
  refine ⟨1 / (ρ + 1), ⟨div_pos zero_lt_one (by linarith), div_le_one_of_le₀ (by linarith)
    (by linarith)⟩, fun η ⟨hη0, hηlt⟩ ↦ existsUnique_fixedPoint_and_tendsto_discountedBPStep G φ
      hφ hslice hη0 fun [_] ↦ ?_⟩
  have hlt1 : η * (ρ + 1) < 1 := (lt_div_iff₀ (by linarith : 0 < ρ + 1)).mp hηlt
  rw [congrArg (fun i ↦ @Matrix.perronRoot _ i (overlapFactorStrengthMatrix G φ))
    (Subsingleton.elim _ _)]
  nlinarith

end MainConvergenceTheorems
end RepairedProposition1
end
end Papers.arxiv_2310_19138
