module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.CausalSpace
public import Papers.arxiv_2305_17139.CausalEffect

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Acyclic Structural Causal Models and Galles–Pearl Counterfactual Axioms

This module formalizes Section 3.1 (`\label{SSscms}`, Definition 3.1 & lines 231–248) and
Remark 3.2(iii) (`\label{Rscm}`, lines 257–269) of Park, Buchholz, Schölkopf, and Muandet,
*A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), built directly on
`ProbabilityTheory.CausalSpace` (`PaperLib.Statistics.Causal.CausalSpace`),
`Papers.arxiv_2305_17139.AcyclicSCM`, and `buildExogenousCausalSpace`, under standard Lean axioms:

1. **Acyclic Structural Causal Models (`AcyclicSCM`, Definition 3.1 & Section 3.1)**:
   - Well-foundedness of the parent relation (`AcyclicSCM.wellFounded_adj`), unique observational
     solution map `AcyclicSCM.solveObs`, measurability (`AcyclicSCM.measurable_solveObs`), and
     topological prefix dependence (`AcyclicSCM.solveObs_congr_of_topological`).
   - Interventional solution maps `AcyclicSCM.solve`, clamping coordinates in $S$ to $\omega$ and
     propagating exogenous noise through $f_j$ for $j \notin S$, with uniqueness
     (`AcyclicSCM.eq_solve_of_equations`) and joint measurability (`AcyclicSCM.measurable_solve`).
   - The canonically induced causal space `AcyclicSCM.toCausalSpace`, observational and
     interventional product-box evaluation formulas (`AcyclicSCM.toCausalSpace_obs_pi`,
     `AcyclicSCM.toCausalSpace_obs_prefix_pi`, `AcyclicSCM.toCausalSpace_kernel_pi`), and
     uniqueness on product boxes (`AcyclicSCM.eq_toCausalSpace_of_pi`).
2. **Galles–Pearl Counterfactual Axioms in Causal Spaces (Remark 3.2(iii))**:
   - `SatisfiesComposition`, `SatisfiesEffectiveness`, and `SatisfiesReversibility`.
   - Failure of Composition witnessed on an explicit three-variable acyclic SCM
     (`exists_acyclicSCM_not_satisfiesComposition`).
   - Universal validity of Effectiveness in every causal space (`satisfiesEffectiveness`).
   - Failure of Reversibility at $S = \emptyset$ witnessed on an explicit cyclic two-coordinate
     causal space (`exists_causalSpace_not_satisfiesReversibility`).

## Main declarations

- `Papers.arxiv_2305_17139.AcyclicSCM.wellFounded_adj`
- `Papers.arxiv_2305_17139.AcyclicSCM.solveObs`
- `Papers.arxiv_2305_17139.AcyclicSCM.solveObs_apply`
- `Papers.arxiv_2305_17139.AcyclicSCM.eq_solveObs_of_equations`
- `Papers.arxiv_2305_17139.AcyclicSCM.measurable_solveObs`
- `Papers.arxiv_2305_17139.AcyclicSCM.solveObs_congr_of_topological`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve_of_mem`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve_of_notMem`
- `Papers.arxiv_2305_17139.AcyclicSCM.eq_solve_of_equations`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve_empty`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve_univ`
- `Papers.arxiv_2305_17139.AcyclicSCM.solve_congr_coord`
- `Papers.arxiv_2305_17139.AcyclicSCM.measurable_solve`
- `Papers.arxiv_2305_17139.AcyclicSCM.measurable_solve_right`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace_obs`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace_kernel_eq_map`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace_obs_pi`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace_obs_prefix_pi`
- `Papers.arxiv_2305_17139.AcyclicSCM.toCausalSpace_kernel_pi`
- `Papers.arxiv_2305_17139.AcyclicSCM.eq_toCausalSpace_of_pi`
- `Papers.arxiv_2305_17139.SatisfiesComposition`
- `Papers.arxiv_2305_17139.SatisfiesEffectiveness`
- `Papers.arxiv_2305_17139.interveneObs_apply_of_subset`
- `Papers.arxiv_2305_17139.satisfiesEffectiveness`
- `Papers.arxiv_2305_17139.SatisfiesReversibility`
- `Papers.arxiv_2305_17139.exists_acyclicSCM_not_satisfiesComposition`
- `Papers.arxiv_2305_17139.exists_causalSpace_not_satisfiesReversibility`

## Source correspondence

- `neurips2023_final.tex`, `\label{Dscmpeters}` & Section 3.1 (lines 231–248):
  `AcyclicSCM.solveObs`, `AcyclicSCM.solve`, `AcyclicSCM.toCausalSpace`,
  `AcyclicSCM.toCausalSpace_obs_pi`, `AcyclicSCM.toCausalSpace_obs_prefix_pi`,
  `AcyclicSCM.toCausalSpace_kernel_pi`, `AcyclicSCM.eq_toCausalSpace_of_pi`.
- `neurips2023_final.tex`, `\label{Rscm}`(iii) (lines 257–269):
  `SatisfiesComposition`, `exists_acyclicSCM_not_satisfiesComposition`,
  `SatisfiesEffectiveness`, `satisfiesEffectiveness`,
  `SatisfiesReversibility`, `exists_causalSpace_not_satisfiesReversibility`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Acyclic Structural Causal Models (Section 3.1) -/

namespace AcyclicSCM

variable {d : ℕ} {E N : Fin d → Type*} [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (N j)]

/-- Acyclicity on `Fin d` makes the parent relation `M.G.Adj` well-founded. -/
theorem wellFounded_adj (M : AcyclicSCM d E N) : WellFounded M.G.Adj := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp M.isAcyclic_G
  exact Subrelation.wf (fun {u v} huv ↦ hσ huv) (InvImage.wf σ wellFounded_lt)

/-- Observational structural solution map propagating exogenous noise `n` through the acyclic
assignments $X_j = f_j(\mathbf{PA}_j, N_j)$. -/
noncomputable def solveObs (M : AcyclicSCM d E N) (n : ∀ j, N j) (j : Fin d) : E j :=
  M.wellFounded_adj.fix (fun k rec ↦ M.f k (fun i ↦ rec i.1 i.2) (n k)) j

/-- Fixed-point equation $X_j(n) = f_j((X_i(n))_{i \in \mathbf{PA}_j}, n_j)$ for `solveObs`. -/
theorem solveObs_apply (M : AcyclicSCM d E N) (n : ∀ j, N j) (j : Fin d) :
    M.solveObs n j = M.f j (fun i ↦ M.solveObs n i.1) (n j) :=
  M.wellFounded_adj.fix_eq (fun k rec ↦ M.f k (fun i ↦ rec i.1 i.2) (n k)) j

/-- Unique solvability of the observational structural equations for every noise vector `n`. -/
theorem eq_solveObs_of_equations (M : AcyclicSCM d E N) {n : ∀ j, N j} {x : ∀ j, E j}
    (hx : ∀ j, x j = M.f j (fun i ↦ x i.1) (n j)) : x = M.solveObs n := by
  funext j
  refine M.wellFounded_adj.induction (C := fun k ↦ x k = M.solveObs n k) j fun k ih ↦ ?_
  rw [hx k, M.solveObs_apply n k]
  congr 1
  ext i
  exact ih i.1 i.2

/-- Measurability of the observational solution map `M.solveObs`. -/
theorem measurable_solveObs (M : AcyclicSCM d E N) : Measurable M.solveObs := by
  refine measurable_pi_iff.mpr fun j ↦
    M.wellFounded_adj.induction (C := fun k ↦ Measurable fun n ↦ M.solveObs n k) j fun k ih ↦ ?_
  have heq : (fun n : ∀ i, N i ↦ M.solveObs n k) =
      fun n ↦ M.f k (fun i ↦ M.solveObs n i.1) (n k) :=
    funext fun n ↦ M.solveObs_apply n k
  rw [heq]
  exact (M.measurable_f k).comp
    ((measurable_pi_iff.mpr fun i ↦ ih i.1 i.2).prodMk (measurable_pi_apply k))

/-- Under a topological ordering (`M.G.Adj i j → i < j`), coordinate `j` of `M.solveObs n`
depends only on the noise prefix `(n i)_{i \le j}`. -/
theorem solveObs_congr_of_topological (M : AcyclicSCM d E N)
    (htop : ∀ ⦃i j : Fin d⦄, M.G.Adj i j → i < j) {n₁ n₂ : ∀ i, N i} {j : Fin d}
    (hn : ∀ i ≤ j, n₁ i = n₂ i) : M.solveObs n₁ j = M.solveObs n₂ j := by
  revert hn
  refine M.wellFounded_adj.induction
    (C := fun k ↦ (∀ i ≤ k, n₁ i = n₂ i) → M.solveObs n₁ k = M.solveObs n₂ k) j fun k ih hk ↦ ?_
  rw [M.solveObs_apply n₁ k, M.solveObs_apply n₂ k, hk k le_rfl]
  congr 1
  ext i
  exact ih i.1 i.2 fun m hm ↦ hk m (hm.trans (htop i.2).le)

/-- Interventional structural solution map $f^{S, \omega}$, clamping coordinates $j \in S$ to
$\omega_j$ and propagating exogenous noise `n` through $f_j$ for $j \notin S$. -/
noncomputable def solve (M : AcyclicSCM d E N) (S : Set (Fin d)) (ω : ∀ j, E j) (n : ∀ j, N j)
    (j : Fin d) : E j := by
  classical
  exact M.wellFounded_adj.fix
    (fun k rec ↦ if k ∈ S then ω k else M.f k (fun i ↦ rec i.1 i.2) (n k)) j

/-- On any intervened coordinate `j ∈ S`, `M.solve S ω n j` equals `ω j`. -/
@[simp, grind =]
theorem solve_of_mem (M : AcyclicSCM d E N) {S : Set (Fin d)} (ω : ∀ j, E j) (n : ∀ j, N j)
    {j : Fin d} (hj : j ∈ S) : M.solve S ω n j = ω j := by
  classical
  change M.wellFounded_adj.fix
    (fun k rec ↦ if k ∈ S then ω k else M.f k (fun i ↦ rec i.1 i.2) (n k)) j = ω j
  rw [M.wellFounded_adj.fix_eq]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hj).elim

/-- On any non-intervened coordinate `j ∉ S`, `M.solve S ω n j` satisfies the structural equation
$f_j((X_i)_{i \in \mathbf{PA}_j}, n_j)$. -/
theorem solve_of_notMem (M : AcyclicSCM d E N) {S : Set (Fin d)} (ω : ∀ j, E j) (n : ∀ j, N j)
    {j : Fin d} (hj : j ∉ S) :
    M.solve S ω n j = M.f j (fun i ↦ M.solve S ω n i.1) (n j) := by
  classical
  change M.wellFounded_adj.fix
    (fun k rec ↦ if k ∈ S then ω k else M.f k (fun i ↦ rec i.1 i.2) (n k)) j = _
  rw [M.wellFounded_adj.fix_eq]
  exact ite_eq_right_iff.mpr fun hmem ↦ (hj hmem).elim

/-- Unique solvability of the intervened structural equations $f^{S, \omega}$ for every `S`, `ω`,
and `n`. -/
theorem eq_solve_of_equations (M : AcyclicSCM d E N) {S : Set (Fin d)} {ω : ∀ j, E j}
    {n : ∀ j, N j} {x : ∀ j, E j} (hmem : ∀ j ∈ S, x j = ω j)
    (hnotMem : ∀ j ∉ S, x j = M.f j (fun i ↦ x i.1) (n j)) : x = M.solve S ω n := by
  funext j
  refine M.wellFounded_adj.induction (C := fun k ↦ x k = M.solve S ω n k) j fun k ih ↦ ?_
  by_cases hk : k ∈ S
  · rw [hmem k hk, M.solve_of_mem ω n hk]
  · rw [hnotMem k hk, M.solve_of_notMem ω n hk]
    congr 1
    ext i
    exact ih i.1 i.2

@[simp]
theorem solve_empty (M : AcyclicSCM d E N) (ω : ∀ j, E j) (n : ∀ j, N j) :
    M.solve ∅ ω n = M.solveObs n :=
  (M.eq_solve_of_equations (fun _ hj ↦ (notMem_empty _ hj).elim)
    (fun j _ ↦ M.solveObs_apply n j)).symm

@[simp]
theorem solve_univ (M : AcyclicSCM d E N) (ω : ∀ j, E j) (n : ∀ j, N j) :
    M.solve univ ω n = ω :=
  funext fun j ↦ M.solve_of_mem ω n (mem_univ j)

/-- `M.solve S ω n` depends on `ω` only through its coordinates in `S`. -/
theorem solve_congr_coord (M : AcyclicSCM d E N) {S : Set (Fin d)} {ω₁ ω₂ : ∀ j, E j}
    (hω : ∀ j ∈ S, ω₁ j = ω₂ j) (n : ∀ j, N j) : M.solve S ω₁ n = M.solve S ω₂ n :=
  M.eq_solve_of_equations (fun j hj ↦ (M.solve_of_mem ω₁ n hj).trans (hω j hj))
    (fun _ hj ↦ M.solve_of_notMem ω₁ n hj)

/-- Joint measurability of `(ω, n) ↦ M.solve S ω n` from
`(cylinderEvents S).prod MeasurableSpace.pi` into `MeasurableSpace.pi`. -/
theorem measurable_solve (M : AcyclicSCM d E N) (S : Set (Fin d)) :
    @Measurable ((∀ j, E j) × (∀ j, N j)) (∀ j, E j)
      ((cylinderEvents (X := E) S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ M.solve S p.1 p.2) := by
  let _ : MeasurableSpace ((∀ j, E j) × (∀ j, N j)) :=
    (cylinderEvents (X := E) S).prod MeasurableSpace.pi
  refine measurable_pi_iff.mpr fun j ↦
    M.wellFounded_adj.induction
      (C := fun k ↦ Measurable fun p : (∀ i, E i) × (∀ i, N i) ↦ M.solve S p.1 p.2 k)
      j fun k ih ↦ ?_
  by_cases hk : k ∈ S
  · have heq : (fun p : (∀ i, E i) × (∀ i, N i) ↦ M.solve S p.1 p.2 k) = fun p ↦ p.1 k :=
      funext fun p ↦ M.solve_of_mem p.1 p.2 hk
    rw [heq]
    exact (measurable_cylinderEvent_apply hk).comp measurable_fst
  · have heq : (fun p : (∀ i, E i) × (∀ i, N i) ↦ M.solve S p.1 p.2 k) =
        fun p ↦ M.f k (fun i ↦ M.solve S p.1 p.2 i.1) (p.2 k) :=
      funext fun p ↦ M.solve_of_notMem p.1 p.2 hk
    rw [heq]
    exact (M.measurable_f k).comp
      ((measurable_pi_iff.mpr fun i ↦ ih i.1 i.2).prodMk
        ((measurable_pi_apply k).comp measurable_snd))

/-- Measurability of `n ↦ M.solve S ω n` for fixed `S` and `ω`. -/
theorem measurable_solve_right (M : AcyclicSCM d E N) (S : Set (Fin d)) (ω : ∀ j, E j) :
    Measurable (M.solve S ω) :=
  measurable_sol_right M.measurable_solve S ω

/-- The causal space canonically induced by an acyclic structural causal model `M`. -/
noncomputable def toCausalSpace (M : AcyclicSCM d E N) : CausalSpace E :=
  buildExogenousCausalSpace M.noiseMeasure M.solveObs M.solve
    M.measurable_solve M.solve_empty (fun _ ω n _ hj ↦ M.solve_of_mem ω n hj)

@[simp]
theorem toCausalSpace_obs (M : AcyclicSCM d E N) :
    M.toCausalSpace.obs = M.noiseMeasure.map M.solveObs :=
  buildExogenousCausalSpace_obs M.noiseMeasure M.solveObs M.solve
    M.measurable_solve M.solve_empty (fun _ ω n _ hj ↦ M.solve_of_mem ω n hj)

/-- Each causal kernel `M.toCausalSpace.kernel S ω` equals the pushforward of `M.noiseMeasure`
along `M.solve S ω`. -/
theorem toCausalSpace_kernel_eq_map (M : AcyclicSCM d E N) (S : Set (Fin d)) (ω : ∀ j, E j) :
    M.toCausalSpace.kernel S ω = M.noiseMeasure.map (M.solve S ω) :=
  buildExogenousCausalSpace_kernel_apply M.noiseMeasure M.solveObs M.solve
    M.measurable_solve M.solve_empty (fun _ ω n _ hj ↦ M.solve_of_mem ω n hj) S ω

/-- Product-box evaluation formula for the observational distribution `M.toCausalSpace.obs`. -/
theorem toCausalSpace_obs_pi (M : AcyclicSCM d E N) {A : ∀ j, Set (E j)}
    (hA : ∀ j, MeasurableSet (A j)) :
    M.toCausalSpace.obs (univ.pi A) = M.noiseMeasure {n | ∀ j, M.solveObs n j ∈ A j} := by
  rw [M.toCausalSpace_obs, Measure.map_apply M.measurable_solveObs (.univ_pi hA)]
  congr 1
  ext n
  simp

/-- Prefix-box evaluation formula when trailing factors `A j` (`m ≤ j.1`) equal `univ`. -/
theorem toCausalSpace_obs_prefix_pi (M : AcyclicSCM d E N) (m : ℕ) {A : ∀ j, Set (E j)}
    (hAm : ∀ j : Fin d, j.1 < m → MeasurableSet (A j))
    (hAu : ∀ j : Fin d, m ≤ j.1 → A j = univ) :
    M.toCausalSpace.obs (univ.pi A) =
      M.noiseMeasure {n | ∀ j : Fin d, j.1 < m → M.solveObs n j ∈ A j} := by
  have hA : ∀ j : Fin d, MeasurableSet (A j) := fun j ↦ by
    rcases lt_or_ge j.1 m with hlt | hge
    · exact hAm j hlt
    · rw [hAu j hge]; exact .univ
  rw [M.toCausalSpace_obs_pi hA]
  congr 1
  ext n
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  rcases lt_or_ge j.1 m with hlt | hge
  · exact h j hlt
  · rw [hAu j hge]; exact trivial

/-- Product-box evaluation formula for the interventional causal kernel
`M.toCausalSpace.kernel S ω`. -/
theorem toCausalSpace_kernel_pi (M : AcyclicSCM d E N) (S : Set (Fin d)) (ω : ∀ j, E j)
    {A : ∀ j, Set (E j)} (hA : ∀ j, MeasurableSet (A j)) :
    M.toCausalSpace.kernel S ω (univ.pi A) = M.noiseMeasure {n | ∀ j, M.solve S ω n j ∈ A j} := by
  rw [M.toCausalSpace_kernel_eq_map, Measure.map_apply (M.measurable_solve_right S ω) (.univ_pi hA)]
  congr 1
  ext n
  simp

/-- Uniqueness of the causal space associated with `M`: any causal space agreeing with `M` on all
measurable product boxes equals `M.toCausalSpace`. -/
theorem eq_toCausalSpace_of_pi (M : AcyclicSCM d E N) {C : CausalSpace E}
    (hobs : ∀ A : ∀ j, Set (E j), (∀ j, MeasurableSet (A j)) →
      C.obs (univ.pi A) = M.noiseMeasure {n | ∀ j, M.solveObs n j ∈ A j})
    (hkernel : ∀ (S : Set (Fin d)) (ω : ∀ j, E j) (A : ∀ j, Set (E j)),
      (∀ j, MeasurableSet (A j)) →
      C.kernel S ω (univ.pi A) = M.noiseMeasure {n | ∀ j, M.solve S ω n j ∈ A j}) :
    C = M.toCausalSpace := by
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ j, E j)) =
      MeasurableSpace.generateFrom {R | ∃ A : ∀ j, Set (E j),
        (∀ j, MeasurableSet (A j)) ∧ R = univ.pi A} := by
    rw [← cylinderEvents_univ, cylinderEvents_eq_generateFrom_cylinders]
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro R hR
      rw [mem_ofPred_eq, isFiniteCylinderOn_def] at hR
      rcases hR with ⟨I, A, -, hAm, hAu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨A, fun j ↦ ?_, rfl⟩
      by_cases hj : j ∈ I
      · exact hAm j hj
      · rw [hAu j hj]; exact .univ
    · rintro R ⟨A, hAm, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      rw [mem_ofPred_eq, isFiniteCylinderOn_def]
      exact ⟨Finset.univ, A, subset_univ _, fun j _ ↦ hAm j,
        fun j hj ↦ (hj (Finset.mem_univ j)).elim, rfl⟩
  have hpi : IsPiSystem {R : Set (∀ j, E j) | ∃ A : ∀ j, Set (E j),
      (∀ j, MeasurableSet (A j)) ∧ R = univ.pi A} := by
    rintro _ ⟨A, hAm, rfl⟩ _ ⟨B, hBm, rfl⟩ _
    exact ⟨fun j ↦ A j ∩ B j, fun j ↦ (hAm j).inter (hBm j), (pi_inter_distrib (s := univ)).symm⟩
  ext1
  · refine ext_of_generate_finite _ hgen hpi ?_ (by rw [measure_univ, measure_univ])
    rintro _ ⟨A, hAm, rfl⟩
    rw [hobs A hAm, M.toCausalSpace_obs_pi hAm]
  · ext S ω D hD
    have heq : C.kernel S ω = M.toCausalSpace.kernel S ω := by
      refine ext_of_generate_finite _ hgen hpi ?_ (by rw [measure_univ, measure_univ])
      rintro _ ⟨A, hAm, rfl⟩
      rw [hkernel S ω A hAm, M.toCausalSpace_kernel_pi S ω hAm]
    rw [heq]

end AcyclicSCM

/-! ### 2. Galles–Pearl Counterfactual Axioms in Causal Spaces (Remark 3.2(iii)) -/

section CounterfactualAxioms

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- **Composition** in a causal space: for all $S, R \subseteq T$ and every probability measure
$\mathbb{Q}$ on $\mathscr{H}_S$, intervening on $\mathscr{H}_S$ via $\mathbb{Q}$ produces the same
distribution as intervening on $\mathscr{H}_{S \cup R}$ via the restriction $\mathbb{Q}'$ of
$\mathbb{P}^{\mathrm{do}(S, \mathbb{Q})}$ to $\mathscr{H}_{S \cup R}$. -/
def SatisfiesComposition (C : CausalSpace E) : Prop :=
  ∀ (S R : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents S)),
    @IsProbabilityMeasure _ (cylinderEvents S) Q →
    C.interveneObs S Q =
      C.interveneObs (S ∪ R) ((C.interveneObs S Q).trim cylinderEvents_le_pi)

theorem satisfiesComposition_def (C : CausalSpace E) :
    SatisfiesComposition C =
      (∀ (S R : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents S)),
        @IsProbabilityMeasure _ (cylinderEvents S) Q →
        C.interveneObs S Q =
          C.interveneObs (S ∪ R) ((C.interveneObs S Q).trim cylinderEvents_le_pi)) := by rfl

@[simp, grind =]
theorem satisfiesComposition_iff (C : CausalSpace E) :
    SatisfiesComposition C ↔
      ∀ (S R : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents S)),
        @IsProbabilityMeasure _ (cylinderEvents S) Q →
        C.interveneObs S Q =
          C.interveneObs (S ∪ R) ((C.interveneObs S Q).trim cylinderEvents_le_pi) := by rfl

/-- **Effectiveness** in a causal space: for all $S \subseteq R \subseteq T$ and every measure
$\mathbb{Q}$ on $\mathscr{H}_R$, restricting $\mathbb{P}^{\mathrm{do}(R, \mathbb{Q})}$ to
$\mathscr{H}_S$ recovers the restriction of $\mathbb{Q}$ to $\mathscr{H}_S$. -/
def SatisfiesEffectiveness (C : CausalSpace E) : Prop :=
  ∀ ⦃S R : Set T⦄ (hSR : S ⊆ R) (Q : @Measure (∀ t, E t) (cylinderEvents R)),
    (C.interveneObs R Q).trim cylinderEvents_le_pi = Q.trim (cylinderEvents_mono hSR)

theorem satisfiesEffectiveness_def (C : CausalSpace E) :
    SatisfiesEffectiveness C =
      (∀ ⦃S R : Set T⦄ (hSR : S ⊆ R) (Q : @Measure (∀ t, E t) (cylinderEvents R)),
        (C.interveneObs R Q).trim cylinderEvents_le_pi = Q.trim (cylinderEvents_mono hSR)) := by rfl

@[simp, grind =]
theorem satisfiesEffectiveness_iff (C : CausalSpace E) :
    SatisfiesEffectiveness C ↔
      ∀ ⦃S R : Set T⦄ (hSR : S ⊆ R) (Q : @Measure (∀ t, E t) (cylinderEvents R)),
        (C.interveneObs R Q).trim cylinderEvents_le_pi = Q.trim (cylinderEvents_mono hSR) := by rfl

/-- Eventwise effectiveness: for $S \subseteq R$ and $A \in \mathscr{H}_S$,
$\mathbb{P}^{\mathrm{do}(R, \mathbb{Q})}(A) = \mathbb{Q}(A)$. -/
theorem interveneObs_apply_of_subset (C : CausalSpace E) {S R : Set T} (hSR : S ⊆ R)
    (Q : @Measure (∀ t, E t) (cylinderEvents R)) {A : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents S] A) :
    C.interveneObs R Q A = Q A :=
  interveneObs_apply_of_measurableSet C R Q (cylinderEvents_mono hSR A hA)

/-- Every causal space satisfies Effectiveness as a consequence of interventional determinism. -/
theorem satisfiesEffectiveness (C : CausalSpace E) : SatisfiesEffectiveness C := by
  rw [satisfiesEffectiveness_iff]
  intro S R hSR Q
  refine @Measure.ext _ (cylinderEvents S) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq cylinderEvents_le_pi hA,
    trim_measurableSet_eq (cylinderEvents_mono hSR) hA,
    interveneObs_apply_of_subset C hSR Q hA]

/-- **Reversibility** in a causal space: if $\mathbb{Q}_1$ on $\mathscr{H}_{S \cup R}$ and
$\mathbb{Q}_2$ on $\mathscr{H}_{S \cup U}$ both restrict to $\mathbb{Q}$ on $\mathscr{H}_S$,
$\mathbb{P}^{\mathrm{do}(S \cup R, \mathbb{Q}_1)}$ agrees with $\mathbb{Q}_2$ on $\mathscr{H}_U$,
and $\mathbb{P}^{\mathrm{do}(S \cup U, \mathbb{Q}_2)}$ agrees with $\mathbb{Q}_1$ on
$\mathscr{H}_R$, then $\mathbb{P}^{\mathrm{do}(S, \mathbb{Q})}$ agrees with $\mathbb{Q}_1$ on
$\mathscr{H}_R$. -/
def SatisfiesReversibility (C : CausalSpace E) : Prop :=
  ∀ (S R U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents S))
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents (S ∪ R)))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents (S ∪ U))),
    @IsProbabilityMeasure _ (cylinderEvents S) Q →
    @IsProbabilityMeasure _ (cylinderEvents (S ∪ R)) Q₁ →
    @IsProbabilityMeasure _ (cylinderEvents (S ∪ U)) Q₂ →
    Q₁.trim (cylinderEvents_mono subset_union_left) = Q →
    Q₂.trim (cylinderEvents_mono subset_union_left) = Q →
    (∀ B, MeasurableSet[cylinderEvents U] B → C.interveneObs (S ∪ R) Q₁ B = Q₂ B) →
    (∀ D, MeasurableSet[cylinderEvents R] D → C.interveneObs (S ∪ U) Q₂ D = Q₁ D) →
    ∀ A, MeasurableSet[cylinderEvents R] A → C.interveneObs S Q A = Q₁ A

theorem satisfiesReversibility_def (C : CausalSpace E) :
    SatisfiesReversibility C =
      (∀ (S R U : Set T)
        (Q : @Measure (∀ t, E t) (cylinderEvents S))
        (Q₁ : @Measure (∀ t, E t) (cylinderEvents (S ∪ R)))
        (Q₂ : @Measure (∀ t, E t) (cylinderEvents (S ∪ U))),
        @IsProbabilityMeasure _ (cylinderEvents S) Q →
        @IsProbabilityMeasure _ (cylinderEvents (S ∪ R)) Q₁ →
        @IsProbabilityMeasure _ (cylinderEvents (S ∪ U)) Q₂ →
        Q₁.trim (cylinderEvents_mono subset_union_left) = Q →
        Q₂.trim (cylinderEvents_mono subset_union_left) = Q →
        (∀ B, MeasurableSet[cylinderEvents U] B → C.interveneObs (S ∪ R) Q₁ B = Q₂ B) →
        (∀ D, MeasurableSet[cylinderEvents R] D → C.interveneObs (S ∪ U) Q₂ D = Q₁ D) →
        ∀ A, MeasurableSet[cylinderEvents R] A → C.interveneObs S Q A = Q₁ A) := by rfl

@[simp, grind =]
theorem satisfiesReversibility_iff (C : CausalSpace E) :
    SatisfiesReversibility C ↔
      ∀ (S R U : Set T)
        (Q : @Measure (∀ t, E t) (cylinderEvents S))
        (Q₁ : @Measure (∀ t, E t) (cylinderEvents (S ∪ R)))
        (Q₂ : @Measure (∀ t, E t) (cylinderEvents (S ∪ U))),
        @IsProbabilityMeasure _ (cylinderEvents S) Q →
        @IsProbabilityMeasure _ (cylinderEvents (S ∪ R)) Q₁ →
        @IsProbabilityMeasure _ (cylinderEvents (S ∪ U)) Q₂ →
        Q₁.trim (cylinderEvents_mono subset_union_left) = Q →
        Q₂.trim (cylinderEvents_mono subset_union_left) = Q →
        (∀ B, MeasurableSet[cylinderEvents U] B → C.interveneObs (S ∪ R) Q₁ B = Q₂ B) →
        (∀ D, MeasurableSet[cylinderEvents R] D → C.interveneObs (S ∪ U) Q₂ D = Q₁ D) →
        ∀ A, MeasurableSet[cylinderEvents R] A → C.interveneObs S Q A = Q₁ A := by rfl

end CounterfactualAxioms

private noncomputable def bernHalf : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private lemma bernHalf_apply_singleton (b : Bool) : bernHalf {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [bernHalf]

private instance instIsProbabilityMeasureBernHalf : IsProbabilityMeasure bernHalf := by
  refine ⟨?_⟩
  have huniv : (univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [huniv, measure_union (by simp) (measurableSet_singleton false), bernHalf_apply_singleton,
    bernHalf_apply_singleton, ENNReal.inv_two_add_inv_two]

/-- Failure of Composition in causal spaces: there exists an explicit three-variable acyclic SCM
whose induced causal space violates `SatisfiesComposition`. -/
theorem exists_acyclicSCM_not_satisfiesComposition :
    ∃ M : AcyclicSCM 3 (fun _ ↦ Bool) (fun _ ↦ Bool),
      ¬ SatisfiesComposition M.toCausalSpace := by
  let G : Digraph (Fin 3) := { Adj := fun i j ↦ i = 1 ∧ j = 2 }
  have hacyc : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩; decide⟩
  let Pnoise : Measure (Fin 3 → Bool) := Measure.infinitePi fun _ : Fin 3 ↦ bernHalf
  let fAssign : ∀ j : Fin 3, (∀ i : {i : Fin 3 // G.Adj i j}, Bool) → Bool → Bool
    | ⟨0, _⟩ => fun _ _ ↦ false
    | ⟨1, _⟩ => fun _ n₁ ↦ n₁
    | ⟨2, _⟩ => fun pa _ ↦ pa ⟨1, ⟨rfl, rfl⟩⟩
  have hmeas_f : ∀ j : Fin 3,
      Measurable (fun p : (∀ i : {i : Fin 3 // G.Adj i j}, Bool) × Bool ↦ fAssign j p.1 p.2) := by
    rintro ⟨_ | _ | _ | n, hn⟩
    · exact measurable_const
    · exact measurable_snd
    · exact (measurable_pi_apply (⟨1, ⟨rfl, rfl⟩⟩ : {i : Fin 3 // G.Adj i ⟨2, hn⟩})).comp
        measurable_fst
    · omega
  let M : AcyclicSCM 3 (fun _ ↦ Bool) (fun _ ↦ Bool) :=
    { G := G
      isAcyclic_G := hacyc
      noiseMeasure := Pnoise
      indep_noise := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 3 ↦ bernHalf)
      f := fAssign
      measurable_f := hmeas_f }
  refine ⟨M, fun hcomp ↦ ?_⟩
  let ω₀ : Fin 3 → Bool := fun _ ↦ false
  let Q : @Measure (Fin 3 → Bool) (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}) :=
    @Measure.dirac _ (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}) ω₀
  have hQ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}) Q := by
    let _ : MeasurableSpace (Fin 3 → Bool) := cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}
    exact Measure.dirac.isProbabilityMeasure
  have heq := (satisfiesComposition_iff M.toCausalSpace).mp hcomp {0} {2} Q hQ
  let D : Set (Fin 3 → Bool) := {x | x 1 = x 2}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 2)
  have hLHS : M.toCausalSpace.interveneObs {0} Q D = 1 := by
    rw [M.toCausalSpace.interveneObs_apply {0} Q hD]
    let _ : MeasurableSpace (Fin 3 → Bool) := cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}
    rw [lintegral_dirac' _ ((M.toCausalSpace.kernel {0}).measurable_coe hD),
      M.toCausalSpace_kernel_eq_map, Measure.map_apply (M.measurable_solve_right {0} ω₀) hD]
    have hpre : M.solve {0} ω₀ ⁻¹' D = univ := by
      ext n
      simp only [mem_preimage, mem_univ, iff_true, D, mem_ofPred_eq]
      exact (M.solve_of_notMem ω₀ n (j := 2) (by decide)).symm
    rw [hpre, measure_univ]
  let Q' : @Measure (Fin 3 → Bool) (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) ({0} ∪ {2})) :=
    (M.toCausalSpace.interveneObs {0} Q).trim cylinderEvents_le_pi
  have hQ'_univ : Q' univ = 1 := by
    have _ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {0}) Q := hQ
    rw [trim_measurableSet_eq cylinderEvents_le_pi
      (@MeasurableSet.univ _ (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) ({0} ∪ {2}))),
      measure_univ]
  have hK_half : ∀ x : Fin 3 → Bool, M.toCausalSpace.kernel ({0} ∪ {2}) x D = (2 : ℝ≥0∞)⁻¹ := by
    intro x
    rw [M.toCausalSpace_kernel_eq_map,
      Measure.map_apply (M.measurable_solve_right ({0} ∪ {2}) x) hD]
    have hpre : M.solve ({0} ∪ {2}) x ⁻¹' D = (fun n : Fin 3 → Bool ↦ n 1) ⁻¹' {x 2} := by
      ext n
      simp only [mem_preimage, mem_singleton_iff, D, mem_ofPred_eq]
      have h1 : M.solve ({0} ∪ {2}) x n 1 = n 1 :=
        M.solve_of_notMem x n (j := 1) (by simp)
      have h2 : M.solve ({0} ∪ {2}) x n 2 = x 2 := M.solve_of_mem x n (by simp)
      rw [h1, h2]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton (x 2))]
    change (Pnoise.map (fun n : Fin 3 → Bool ↦ n 1)) {x 2} = (2 : ℝ≥0∞)⁻¹
    rw [Measure.infinitePi_map_eval, bernHalf_apply_singleton]
  have hRHS : M.toCausalSpace.interveneObs ({0} ∪ {2}) Q' D = (2 : ℝ≥0∞)⁻¹ := by
    rw [M.toCausalSpace.interveneObs_apply ({0} ∪ {2}) Q' hD]
    simp_rw [hK_half]
    let _ : MeasurableSpace (Fin 3 → Bool) := cylinderEvents (X := fun _ : Fin 3 ↦ Bool) ({0} ∪ {2})
    rw [lintegral_const, hQ'_univ, mul_one]
  have h12 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hLHS, ← hRHS, heq]
  have hmul := congrArg ((2 : ℝ≥0∞) * ·) h12
  simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul

/-- Failure of Reversibility in causal spaces at $S = \emptyset$: there exists a cyclic
two-coordinate causal space on `Fin 2 → Bool` violating `SatisfiesReversibility`. -/
theorem exists_causalSpace_not_satisfiesReversibility :
    ∃ C : CausalSpace (fun _ : Fin 2 ↦ Bool), ¬ SatisfiesReversibility C := by
  classical
  let revSol : Set (Fin 2) → (Fin 2 → Bool) → Unit → Fin 2 → Bool := fun S ω _ i ↦
    if i ∈ S then ω i
    else if (0 : Fin 2) ∈ S then ω 0
    else if (1 : Fin 2) ∈ S then ω 1
    else false
  have hmeas : ExogenousJointMeas revSol := by
    intro S
    let _ : MeasurableSpace ((Fin 2 → Bool) × Unit) :=
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) S).prod inferInstance
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp [revSol]
    split_ifs with hi h0 h1
    · exact (measurable_cylinderEvent_apply hi).comp measurable_fst
    · exact (measurable_cylinderEvent_apply h0).comp measurable_fst
    · exact (measurable_cylinderEvent_apply h1).comp measurable_fst
    · exact measurable_const
  let C : CausalSpace (fun _ : Fin 2 ↦ Bool) :=
    buildExogenousCausalSpace (Measure.dirac ()) (fun _ _ ↦ false) revSol hmeas
      (fun _ _ ↦ by ext i; simp [revSol]) (fun S ω _ i hi ↦ by simp [revSol, hi])
  refine ⟨C, fun hrev ↦ ?_⟩
  let ωF : Fin 2 → Bool := fun _ ↦ false
  let ωT : Fin 2 → Bool := fun _ ↦ true
  let Q : @Measure (Fin 2 → Bool) (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) :=
    @Measure.dirac _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) ωF
  let Q₁ : @Measure (Fin 2 → Bool) (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})) :=
    @Measure.dirac _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})) ωT
  let Q₂ : @Measure (Fin 2 → Bool) (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})) :=
    @Measure.dirac _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})) ωT
  have hQ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) Q := by
    let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅
    exact Measure.dirac.isProbabilityMeasure
  have hQ₁ : @IsProbabilityMeasure _
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})) Q₁ := by
    let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})
    exact Measure.dirac.isProbabilityMeasure
  have hQ₂ : @IsProbabilityMeasure _
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})) Q₂ := by
    let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})
    exact Measure.dirac.isProbabilityMeasure
  have htrim₁ : Q₁.trim (cylinderEvents_mono subset_union_left) = Q := by
    refine @Measure.ext _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq (cylinderEvents_mono subset_union_left) hA]
    rw [cylinderEvents_empty] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · exact (@measure_univ _ _ Q₁ hQ₁).trans (@measure_univ _ _ Q hQ).symm
  have htrim₂ : Q₂.trim (cylinderEvents_mono subset_union_left) = Q := by
    refine @Measure.ext _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq (cylinderEvents_mono subset_union_left) hA]
    rw [cylinderEvents_empty] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · exact (@measure_univ _ _ Q₂ hQ₂).trans (@measure_univ _ _ Q hQ).symm
  have hdo₁ : C.interveneObs (∅ ∪ {0}) Q₁ = Measure.dirac ωT := by
    ext B hB
    rw [C.interveneObs_apply (∅ ∪ {0}) Q₁ hB,
      @lintegral_dirac' _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})) ωT _
        ((C.kernel (∅ ∪ {0})).measurable_coe hB)]
    dsimp only [C]
    rw [buildExogenousCausalSpace_kernel_apply,
      Measure.map_dirac' (measurable_sol_right hmeas _ ωT)]
    have hsol : revSol (∅ ∪ {0}) ωT () = ωT := by ext i; fin_cases i <;> simp [revSol, ωT]
    rw [hsol]
  have hdo₂ : C.interveneObs (∅ ∪ {1}) Q₂ = Measure.dirac ωT := by
    ext B hB
    rw [C.interveneObs_apply (∅ ∪ {1}) Q₂ hB,
      @lintegral_dirac' _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})) ωT _
        ((C.kernel (∅ ∪ {1})).measurable_coe hB)]
    dsimp only [C]
    rw [buildExogenousCausalSpace_kernel_apply,
      Measure.map_dirac' (measurable_sol_right hmeas _ ωT)]
    have hsol : revSol (∅ ∪ {1}) ωT () = ωT := by ext i; fin_cases i <;> simp [revSol, ωT]
    rw [hsol]
  have hB : ∀ B, MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}] B →
      C.interveneObs (∅ ∪ {0}) Q₁ B = Q₂ B := by
    intro B hBm
    have hQ₂B : Q₂ B = B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ωT := by
      let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {1})
      exact Measure.dirac_apply' ωT (cylinderEvents_mono subset_union_right B hBm)
    rw [hdo₁, Measure.dirac_apply' ωT (cylinderEvents_le_pi B hBm), hQ₂B]
    rfl
  have hD : ∀ D, MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}] D →
      C.interveneObs (∅ ∪ {1}) Q₂ D = Q₁ D := by
    intro D hDm
    have hQ₁D : Q₁ D = D.indicator (fun _ ↦ (1 : ℝ≥0∞)) ωT := by
      let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})
      exact Measure.dirac_apply' ωT (cylinderEvents_mono subset_union_right D hDm)
    rw [hdo₂, Measure.dirac_apply' ωT (cylinderEvents_le_pi D hDm), hQ₁D]
    rfl
  let A : Set (Fin 2 → Bool) := (Function.eval (0 : Fin 2)) ⁻¹' {true}
  have hA₀ : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}] A :=
    measurable_cylinderEvent_apply (mem_singleton (0 : Fin 2)) (measurableSet_singleton true)
  have hconcl := (satisfiesReversibility_iff C).mp hrev ∅ {0} {1} Q Q₁ Q₂ hQ hQ₁ hQ₂
    htrim₁ htrim₂ hB hD A hA₀
  have hL : C.interveneObs ∅ Q A = 0 := by
    have _ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) ∅) Q := hQ
    rw [interveneObs_empty C Q]
    dsimp only [C]
    rw [buildExogenousCausalSpace_obs, Measure.map_dirac' measurable_const,
      Measure.dirac_apply' ωF (cylinderEvents_le_pi A hA₀), indicator_of_notMem (by simp [A, ωF])]
  have hR : Q₁ A = 1 := by
    have hQ₁A : Q₁ A = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ωT := by
      let _ : MeasurableSpace (Fin 2 → Bool) := cylinderEvents (X := fun _ : Fin 2 ↦ Bool) (∅ ∪ {0})
      exact Measure.dirac_apply' ωT (cylinderEvents_mono subset_union_right A hA₀)
    rw [hQ₁A, indicator_of_mem (by simp [A, ωT])]
  rw [hL, hR] at hconcl
  exact zero_ne_one hconcl

end Papers.arxiv_2305_17139
