module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.DefsBase

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Induced Graphs, ISS Algorithm, and Distributional Classes for Isotonic Subgroup Selection

This module builds on `Papers.«arxiv-2305.04852».DefsBase` to formalize the induced covariate
DAG and polyforest, the fixed-sequence and leaf-budget ISS testing procedures (`rFS`, `rISS`,
`issSelectionSet`), covariate-response laws (`CovariateResponseLaw`), distributional classes
(`classMon`, `classUpp`, `classMar`, `classReg`), and Type I error control selection families
(`typeIControlSets`, `upperHullControlSets`) from Müller, Reeve, Cannings, and Samworth
(`arXiv:2305.04852`).

## Main declarations

* `Papers.«arxiv-2305.04852».covLexLt`, `Papers.«arxiv-2305.04852».inducedDAG`,
  `Papers.«arxiv-2305.04852».inducedPolyforest`, `Papers.«arxiv-2305.04852».inducedWeightedDAG`:
  Hasse covering DAG of strict lexicographic covariate dominance, nearest-parent polyforest,
  and induced polyforest-weighted DAG.
* `Papers.«arxiv-2305.04852».DAGTestingProcedure`, `Papers.«arxiv-2305.04852».rFS`,
  `Papers.«arxiv-2305.04852».rISS`, `Papers.«arxiv-2305.04852».issSelectionSet`:
  univariate fixed-sequence rejection set `\mathcal{R}^{\mathrm{FS}}_\alpha`, iterative leaf-budget
  DAG testing procedure `\mathcal{R}^{\mathrm{ISS}}_\alpha`, and selection set
  `\hat{A}^{\mathrm{ISS}}_{\sigma,\tau,\alpha,m}`.
* `Papers.«arxiv-2305.04852».CovariateResponseLaw`, `Papers.«arxiv-2305.04852».classMon`,
  `Papers.«arxiv-2305.04852».classUpp`, `Papers.«arxiv-2305.04852».classMar`,
  `Papers.«arxiv-2305.04852».classReg`, `Papers.«arxiv-2305.04852».typeIControlSets`,
  `Papers.«arxiv-2305.04852».upperHullControlSets`:
  marginal-kernel joint laws on `(Fin d → ℝ) × ℝ`, disintegration, distributional classes, and
  Type I error control selection families.

## Source correspondence

* Section 2 Methodology (`ISS.tex` lines 374–546):
  `rFS` (line 398), Definition 2 (`\label{def:induced_graph}`, `inducedDAG`, `inducedPolyforest`,
  `inducedWeightedDAG`), Definition 3 (`\label{def:graphMultipilictyProcedure}`,
  `DAGTestingProcedure`), Algorithm 1 (`\label{algo:R_ISS}`, `rISSStep`, `rISS`), Algorithm 2
  (`\label{Alg:ISS}`, `issSelectionSet`).
* Section 3.1 (`ISS.tex` lines 552–618): Definition 4 (`classMon`), Equation 2
  (`typeIControlSets`), and `classUpp`.
* Section 3.2 (`ISS.tex` lines 632–674): Definition 7 (`classMar`) and Definition 8 (`classReg`).
* Appendix C.2 (`ISS.tex` line 2692): `upperHullControlSets`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

/-! ### Section 4: Induced DAG, Induced Polyforest & Literal Tie Discrepancy -/

/-- Strict lexicographic dominance relation on covariate indices `Fin m`. -/
def covLexLt {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (a b : Fin m) : Prop :=
  (z a ≤ z b ∧ z a ≠ z b) ∨ (z a = z b ∧ a < b)

lemma covLexLt_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (a b : Fin m) :
    covLexLt z a b ↔ (z a ≤ z b ∧ z a ≠ z b) ∨ (z a = z b ∧ a < b) := by rfl

noncomputable instance instDecidableRelCovLexLt {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    DecidableRel (covLexLt z) := fun _ _ ↦ Classical.propDecidable _

lemma covLexLt_irrefl {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (a : Fin m) : ¬covLexLt z a a := by
  rintro (⟨_, hne⟩ | ⟨_, hlt⟩)
  · exact hne rfl
  · exact lt_irrefl a hlt

lemma covLexLt_le {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {a b : Fin m}
    (h : covLexLt z a b) : z a ≤ z b := by
  rcases h with ⟨hle, _⟩ | ⟨heq, _⟩
  · exact hle
  · exact heq.le

lemma covLexLt_ne {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {a b : Fin m}
    (h : covLexLt z a b) : a ≠ b := fun h' ↦ by subst h'; exact covLexLt_irrefl z a h

lemma covLexLt_trans {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {a b c : Fin m}
    (hab : covLexLt z a b) (hbc : covLexLt z b c) : covLexLt z a c := by
  rcases hab with ⟨hab_le, hab_ne⟩ | ⟨hab_eq, hab_lt⟩ <;>
    rcases hbc with ⟨hbc_le, hbc_ne⟩ | ⟨hbc_eq, hbc_lt⟩
  · exact Or.inl ⟨hab_le.trans hbc_le, fun hac ↦ hab_ne (le_antisymm hab_le (hac ▸ hbc_le))⟩
  · exact Or.inl ⟨hab_le.trans_eq hbc_eq, fun hac ↦ hab_ne (hac.trans hbc_eq.symm)⟩
  · exact Or.inl ⟨hab_eq.trans_le hbc_le, fun hac ↦ hbc_ne (hab_eq.symm.trans hac)⟩
  · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_lt.trans hbc_lt⟩

/-- Hasse covering edge set `\mathcal{E}(\bm{z})` of `covLexLt z`. -/
noncomputable def inducedEdges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e ↦
    covLexLt z e.2 e.1 ∧ ∀ i₂ : Fin m, ¬(covLexLt z e.2 i₂ ∧ covLexLt z i₂ e.1)

lemma inducedEdges_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedEdges z = Finset.univ.filter (fun e ↦
      covLexLt z e.2 e.1 ∧ ∀ i₂ : Fin m, ¬(covLexLt z e.2 i₂ ∧ covLexLt z i₂ e.1)) := by rfl

@[simp]
lemma mem_inducedEdges_iff {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₀ i₁ : Fin m} :
    (i₀, i₁) ∈ inducedEdges z ↔
      covLexLt z i₁ i₀ ∧ ∀ i₂ : Fin m, ¬(covLexLt z i₁ i₂ ∧ covLexLt z i₂ i₀) := by
  simp [inducedEdges]

/-- On distinct covariates `z i₁ ≠ z i₀`, `inducedEdges z` agrees with the index-coordinate
Hasse covering relation without tie-breaking. -/
theorem mem_inducedEdges_iff_literal_of_ne {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₀ i₁ : Fin m}
    (hne : z i₁ ≠ z i₀) :
    (i₀, i₁) ∈ inducedEdges z ↔
      i₀ ≠ i₁ ∧ z i₁ ≤ z i₀ ∧
        ∀ i₂ : Fin m, z i₁ ≤ z i₂ → z i₂ ≤ z i₀ →
          (z i₂ = z i₀ ∧ i₀ ≤ i₂) ∨ (z i₂ = z i₁ ∧ i₂ ≤ i₁) := by
  rw [mem_inducedEdges_iff]
  constructor
  · rintro ⟨hlex, hcov⟩
    refine ⟨(covLexLt_ne hlex).symm, covLexLt_le hlex, fun i₂ h12 h20 ↦ ?_⟩
    by_cases h21 : z i₂ = z i₁
    · refine Or.inr ⟨h21, ?_⟩; by_contra hlt; push Not at hlt
      exact hcov i₂ ⟨Or.inr ⟨h21.symm, hlt⟩, Or.inl ⟨h20, h21.trans_ne hne⟩⟩
    · by_cases h20_eq : z i₂ = z i₀
      · refine Or.inl ⟨h20_eq, ?_⟩; by_contra hlt; push Not at hlt
        exact hcov i₂ ⟨Or.inl ⟨h12, Ne.symm h21⟩, Or.inr ⟨h20_eq, hlt⟩⟩
      · exact False.elim (hcov i₂ ⟨Or.inl ⟨h12, Ne.symm h21⟩, Or.inl ⟨h20, h20_eq⟩⟩)
  · rintro ⟨_, hle, hlit⟩
    refine ⟨Or.inl ⟨hle, hne⟩, fun i₂ ⟨h12, h20⟩ ↦ ?_⟩
    rcases hlit i₂ (covLexLt_le h12) (covLexLt_le h20) with ⟨heq0, hle0⟩ | ⟨heq1, hle1⟩
    · rcases h20 with ⟨_, hne0⟩ | ⟨_, hlt0⟩
      · exact hne0 heq0
      · exact not_lt_of_ge hle0 hlt0
    · rcases h12 with ⟨_, hne1⟩ | ⟨_, hlt1⟩
      · exact hne1 heq1.symm
      · exact not_lt_of_ge hle1 hlt1

/-- Induced DAG `\mathcal{G}(\bm{z}) = ([m], \mathcal{E}(\bm{z}))` of Hasse covering edges. -/
noncomputable def inducedDAG {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : WeightedDigraph m where
  edges := inducedEdges z
  weight := fun _ ↦ 1

lemma inducedDAG_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedDAG z = ⟨inducedEdges z, fun _ ↦ 1⟩ := by rfl

@[simp]
lemma inducedDAG_edges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedDAG z).edges = inducedEdges z := by rfl

@[simp]
lemma inducedDAG_weight {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (e : Fin m × Fin m) :
    (inducedDAG z).weight e = 1 := by rfl

/-- Exact reachability in `inducedDAG z`:
`i₀ ∈ (inducedDAG z).ancestors i₁ ↔ covLexLt z i₁ i₀`. -/
theorem ancestors_inducedDAG_iff_covLexLt {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₀ i₁ : Fin m} :
    i₀ ∈ (inducedDAG z).ancestors i₁ ↔ covLexLt z i₁ i₀ := by
  classical
  constructor
  · intro hanc
    suffices ∀ k : ℕ, ∀ v : Fin m, v ∈ (inducedDAG z).ancestorsStep k i₁ → covLexLt z i₁ v by
      obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hanc
      exact this k i₀ hk
    intro k; induction k with
    | zero => intro v hv; exact (mem_inducedEdges_iff.mp (by simpa [inducedDAG] using hv)).1
    | succ k ih =>
      intro v hv
      obtain ⟨u, hu, hvu⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hv
      exact covLexLt_trans (ih u hu)
        (mem_inducedEdges_iff.mp (by simpa [inducedDAG] using hvu)).1
  · intro hlt
    let betweenCount (a b : Fin m) : ℕ :=
      (Finset.univ.filter fun w : Fin m ↦ covLexLt z a w ∧ covLexLt z w b).card
    suffices ∀ n : ℕ, ∀ a b : Fin m, covLexLt z a b → betweenCount a b = n →
        b ∈ (inducedDAG z).ancestors a by exact this (betweenCount i₁ i₀) i₁ i₀ hlt rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hcard
      by_cases hcov : ∀ w : Fin m, ¬(covLexLt z a w ∧ covLexLt z w b)
      · refine (inducedDAG z).parents_subset_ancestors a ?_
        simp [inducedDAG, mem_inducedEdges_iff, hab, hcov]
      · push Not at hcov
        obtain ⟨w, haw, hwb⟩ := hcov
        have hlt_aw : betweenCount a w < n := by
          rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact ⟨hu.1, covLexLt_trans hu.2 hwb⟩
          · exact ⟨w, by simp [haw, hwb], by simp [covLexLt_irrefl z w]⟩
        have hlt_wb : betweenCount w b < n := by
          rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact ⟨covLexLt_trans haw hu.1, hu.2⟩
          · exact ⟨w, by simp [haw, hwb], by simp [covLexLt_irrefl z w]⟩
        exact WeightedDigraph.ancestors_trans
          (ih _ hlt_aw a w haw rfl) (ih _ hlt_wb w b hwb rfl)

lemma le_of_mem_ancestors_inducedDAG {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₀ i₁ : Fin m}
    (h : i₀ ∈ (inducedDAG z).ancestors i₁) : z i₁ ≤ z i₀ :=
  covLexLt_le (ancestors_inducedDAG_iff_covLexLt.mp h)

theorem isDAG_inducedDAG {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : IsDAG (inducedDAG z) :=
  (isDAG_def _).mpr fun i hi ↦ covLexLt_irrefl z i (ancestors_inducedDAG_iff_covLexLt.mp hi)

/-- Literal Hasse edge set over `z e.2 ≤ z e.1` without breaking ties between equal
covariate points. -/
noncomputable def literalInducedEdges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e ↦
    e.1 ≠ e.2 ∧ z e.2 ≤ z e.1 ∧
      ∀ i₂ : Fin m, z e.2 ≤ z i₂ → z i₂ ≤ z e.1 →
        (z i₂ = z e.1 ∧ e.1 ≤ i₂) ∨ (z i₂ = z e.2 ∧ i₂ ≤ e.2)

lemma literalInducedEdges_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    literalInducedEdges z = Finset.univ.filter (fun e ↦
      e.1 ≠ e.2 ∧ z e.2 ≤ z e.1 ∧
        ∀ i₂ : Fin m, z e.2 ≤ z i₂ → z i₂ ≤ z e.1 →
          (z i₂ = z e.1 ∧ e.1 ≤ i₂) ∨ (z i₂ = z e.2 ∧ i₂ ≤ e.2)) := by rfl

/-- Graph formed from `literalInducedEdges z`. -/
noncomputable def literalInducedDAG {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : WeightedDigraph m where
  edges := literalInducedEdges z
  weight := fun _ ↦ 1

lemma literalInducedDAG_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    literalInducedDAG z = ⟨literalInducedEdges z, fun _ ↦ 1⟩ := by rfl

/-- Counterexample witnessing that `literalInducedEdges` forms a directed 2-cycle when two
distinct sample covariates coincide. -/
theorem not_isDAG_literalInducedEdges_tie :
    let z : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    ((0 : Fin 2), (1 : Fin 2)) ∈ literalInducedEdges z ∧
      ((1 : Fin 2), (0 : Fin 2)) ∈ literalInducedEdges z ∧
      ¬IsDAG (literalInducedDAG z) ∧
      (literalInducedDAG z).leaves = ∅ := by
  intro z
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ literalInducedEdges z := by
    simp only [literalInducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, z]
    refine ⟨by decide, le_rfl, fun i₂ _ _ ↦ Or.inl ?_⟩
    fin_cases i₂ <;> decide
  have h10 : ((1 : Fin 2), (0 : Fin 2)) ∈ literalInducedEdges z := by
    simp only [literalInducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, z]
    refine ⟨by decide, le_rfl, fun i₂ _ _ ↦ ?_⟩
    fin_cases i₂
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  refine ⟨h01, h10, ?_, ?_⟩
  · intro hdag
    have hstep : (0 : Fin 2) ∈ (literalInducedDAG z).ancestorsStep 1 0 := by
      rw [WeightedDigraph.mem_ancestorsStep_succ_iff]
      exact ⟨1, by simp [literalInducedDAG, h10], by simp [literalInducedDAG, h01]⟩
    exact (isDAG_def _).mp hdag 0 (WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨1, hstep⟩)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [WeightedDigraph.mem_leaves_iff, Finset.eq_empty_iff_forall_notMem] at hi
    fin_cases i
    · exact hi 1 (by simp [literalInducedDAG, h01])
    · exact hi 0 (by simp [literalInducedDAG, h10])

/-- Induced polyforest edge set `\mathcal{E}_{\mathrm{F}}(\bm{z})` selecting the nearest parent
of each vertex. -/
noncomputable def inducedPolyforestEdges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    Finset (Fin m × Fin m) :=
  (inducedEdges z).filter fun e ↦
    ∀ i ∈ (inducedDAG z).parents e.2, nnDistOrder (z e.2) z e.1 i

lemma inducedPolyforestEdges_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedPolyforestEdges z = (inducedEdges z).filter (fun e ↦
      ∀ i ∈ (inducedDAG z).parents e.2, nnDistOrder (z e.2) z e.1 i) := by rfl

@[simp]
lemma mem_inducedPolyforestEdges_iff {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₀ i₁ : Fin m} :
    (i₀, i₁) ∈ inducedPolyforestEdges z ↔
      (i₀, i₁) ∈ inducedEdges z ∧
        ∀ i ∈ (inducedDAG z).parents i₁, nnDistOrder (z i₁) z i₀ i := by
  simp [inducedPolyforestEdges]

lemma inducedPolyforestEdges_subset_inducedEdges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedPolyforestEdges z ⊆ inducedEdges z := Finset.filter_subset _ _

/-- Induced polyforest `\mathcal{G}_{\mathrm{F}}(\bm{z})` on `Fin m`. -/
noncomputable def inducedPolyforest {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : WeightedDigraph m where
  edges := inducedPolyforestEdges z
  weight := fun _ ↦ 1

lemma inducedPolyforest_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedPolyforest z = ⟨inducedPolyforestEdges z, fun _ ↦ 1⟩ := by rfl

@[simp]
lemma inducedPolyforest_edges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedPolyforest z).edges = inducedPolyforestEdges z := by rfl

@[simp]
lemma inducedPolyforest_weight {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (e : Fin m × Fin m) :
    (inducedPolyforest z).weight e = 1 := by rfl

/-- Induced polyforest-weighted DAG `\mathcal{G}_{\mathrm{W}}(\bm{z})` assigning weight `1` to
polyforest edges and `0` to remaining Hasse edges. -/
noncomputable def inducedWeightedDAG {d m : ℕ} (z : Fin m → (Fin d → ℝ)) : WeightedDigraph m where
  edges := inducedEdges z
  weight := fun e ↦ if e ∈ inducedPolyforestEdges z then 1 else 0

lemma inducedWeightedDAG_def {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    inducedWeightedDAG z =
      ⟨inducedEdges z, fun e ↦ if e ∈ inducedPolyforestEdges z then 1 else 0⟩ := by rfl

@[simp]
lemma inducedWeightedDAG_edges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedWeightedDAG z).edges = inducedEdges z := by rfl

@[simp]
lemma inducedWeightedDAG_weight {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (e : Fin m × Fin m) :
    (inducedWeightedDAG z).weight e = if e ∈ inducedPolyforestEdges z then 1 else 0 := by rfl

@[simp]
lemma inducedWeightedDAG_ancestors {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (i : Fin m) :
    (inducedWeightedDAG z).ancestors i = (inducedDAG z).ancestors i := by
  have hpar : ∀ u, (inducedWeightedDAG z).parents u = (inducedDAG z).parents u := fun u ↦ by
    ext v; simp [inducedWeightedDAG, inducedDAG]
  have hstep : ∀ s u,
      (inducedWeightedDAG z).ancestorsStep s u = (inducedDAG z).ancestorsStep s u := by
    intro s; induction s with
    | zero => intro u; simpa only [WeightedDigraph.ancestorsStep_zero] using hpar u
    | succ s ih =>
      intro u; ext v; simp only [WeightedDigraph.ancestorsStep_succ, Finset.mem_biUnion]
      simp_rw [ih, hpar]
  ext v; simp only [WeightedDigraph.ancestors_def, Finset.mem_biUnion, hstep]

@[simp]
lemma inducedWeightedDAG_descendants {d m : ℕ} (z : Fin m → (Fin d → ℝ)) (i : Fin m) :
    (inducedWeightedDAG z).descendants i = (inducedDAG z).descendants i := by ext j; simp

lemma unitSubgraph_inducedWeightedDAG_edges {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedWeightedDAG z).unitSubgraph.edges = inducedPolyforestEdges z := by
  ext e
  simp only [WeightedDigraph.mem_unitSubgraph_edges_iff, inducedWeightedDAG_edges,
    inducedWeightedDAG_weight]
  constructor
  · rintro ⟨_, hw⟩; by_contra hnot; simp [hnot] at hw
  · intro he; exact ⟨inducedPolyforestEdges_subset_inducedEdges z he, by simp [he]⟩

lemma positiveSubgraph_inducedWeightedDAG_eq_unitSubgraph {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedWeightedDAG z).positiveSubgraph = (inducedWeightedDAG z).unitSubgraph := by
  ext e
  · simp only [WeightedDigraph.mem_positiveSubgraph_edges_iff,
      WeightedDigraph.mem_unitSubgraph_edges_iff, inducedWeightedDAG_weight]
    split_ifs <;> norm_num
  · simp

lemma card_parents_inducedPolyforest_of_nonempty {d m : ℕ} {z : Fin m → (Fin d → ℝ)} {i₁ : Fin m}
    (h : ((inducedDAG z).parents i₁).Nonempty) : ((inducedPolyforest z).parents i₁).card = 1 := by
  let P := (inducedDAG z).parents i₁
  let L := P.sort (nnDistOrder (z i₁) z)
  have hlen : 0 < L.length := by rw [Finset.length_sort]; exact Finset.card_pos.mpr h
  let p₀ := L[0]'hlen
  have hp₀P : p₀ ∈ P := (Finset.mem_sort (nnDistOrder (z i₁) z)).mp (List.getElem_mem hlen)
  have hp₀_min : ∀ q ∈ P, nnDistOrder (z i₁) z p₀ q := by
    intro q hq
    obtain ⟨idx, hidx_lt, rfl⟩ :=
      List.getElem_of_mem ((Finset.mem_sort (nnDistOrder (z i₁) z)).mpr hq)
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact (nnDistOrder_def _ _ _ _).mpr (Or.inr ⟨rfl, le_rfl⟩)
    · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort P (nnDistOrder (z i₁) z))
        0 idx hlen hidx_lt hpos
  have heq : (inducedPolyforest z).parents i₁ = {p₀} := by
    ext q
    simp only [WeightedDigraph.mem_parents_iff, inducedPolyforest_edges,
      mem_inducedPolyforestEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hqe, hqmin⟩
      exact Std.Antisymm.antisymm _ _
        (hqmin p₀ (by simpa [P, inducedDAG] using hp₀P))
        (hp₀_min q (by simpa [P, inducedDAG] using hqe))
    · rintro rfl
      exact ⟨by simpa [P, inducedDAG] using hp₀P,
        fun i hi ↦ hp₀_min i (by simpa [P, inducedDAG] using hi)⟩
  rw [heq, Finset.card_singleton]

lemma roots_inducedPolyforest_eq {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedPolyforest z).roots = (inducedDAG z).roots := by
  ext i; simp only [WeightedDigraph.mem_roots_iff]
  constructor
  · intro hemp; by_contra hne
    have hc := card_parents_inducedPolyforest_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [hemp] at hc
  · intro hemp
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      Finset.eq_empty_iff_forall_notMem.mp hemp p ?_
    simp only [WeightedDigraph.mem_parents_iff, inducedPolyforest_edges, inducedDAG_edges] at hp ⊢
    exact inducedPolyforestEdges_subset_inducedEdges z hp

lemma leaves_inducedDAG_subset_leaves_inducedPolyforest {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    (inducedDAG z).leaves ⊆ (inducedPolyforest z).leaves := by
  intro i hi; rw [WeightedDigraph.mem_leaves_iff, Finset.eq_empty_iff_forall_notMem] at hi ⊢
  intro c hc; apply hi c
  simp only [WeightedDigraph.mem_children_iff, inducedPolyforest_edges, inducedDAG_edges] at hc ⊢
  exact inducedPolyforestEdges_subset_inducedEdges z hc

/-- In dimension `d = 1`, `inducedPolyforest z = inducedDAG z`. -/
lemma inducedPolyforest_eq_inducedDAG_dim_one {m : ℕ} (z : Fin m → (Fin 1 → ℝ)) :
    inducedPolyforest z = inducedDAG z := by
  have htri : ∀ a b : Fin m, a = b ∨ covLexLt z a b ∨ covLexLt z b a := fun a b ↦ by
    rcases lt_trichotomy (z a 0) (z b 0) with hlt | heq | hgt
    · exact Or.inr (Or.inl (Or.inl ⟨fun j ↦ by fin_cases j; exact hlt.le,
        fun h ↦ hlt.ne (congrFun h 0)⟩))
    · have hz_eq : z a = z b := by ext j; fin_cases j; exact heq
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inr (Or.inl (Or.inr ⟨hz_eq, hab⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hz_eq.symm, hba⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨fun j ↦ by fin_cases j; exact hgt.le,
        fun h ↦ hgt.ne (congrFun h 0)⟩))
  ext e
  · simp only [inducedPolyforest_edges, inducedDAG_edges]
    constructor
    · intro h; exact (mem_inducedPolyforestEdges_iff.mp h).1
    · intro he
      refine mem_inducedPolyforestEdges_iff.mpr ⟨he, fun p hp ↦ ?_⟩
      have hp_edge : (p, e.2) ∈ inducedEdges z := by simpa [inducedDAG] using hp
      rcases htri e.1 p with rfl | hlt | hgt
      · exact (nnDistOrder_def _ _ _ _).mpr (Or.inr ⟨rfl, le_rfl⟩)
      · exact False.elim ((mem_inducedEdges_iff.mp hp_edge).2 e.1
          ⟨(mem_inducedEdges_iff.mp he).1, hlt⟩)
      · exact False.elim ((mem_inducedEdges_iff.mp he).2 p
          ⟨(mem_inducedEdges_iff.mp hp_edge).1, hgt⟩)
  · rfl

theorem isPolyforest_inducedPolyforest {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    IsPolyforest (inducedPolyforest z) := by
  rw [isPolyforest_def]
  refine ⟨(isDAG_inducedDAG z).mono_edges (inducedPolyforestEdges_subset_inducedEdges z),
    fun i₁ ↦ ?_⟩
  by_cases h : ((inducedDAG z).parents i₁).Nonempty
  · exact (card_parents_inducedPolyforest_of_nonempty h).le
  · have hemp : (inducedPolyforest z).parents i₁ = ∅ := Finset.subset_empty.mp fun p hp ↦ by
      rw [Finset.not_nonempty_iff_eq_empty] at h; rw [← h]
      simp only [WeightedDigraph.mem_parents_iff, inducedPolyforest_edges,
        inducedDAG_edges] at hp ⊢
      exact inducedPolyforestEdges_subset_inducedEdges z hp
    rw [hemp, Finset.card_empty]; exact Nat.zero_le 1

theorem isPolyforestWeightedDAG_inducedWeightedDAG {d m : ℕ} (z : Fin m → (Fin d → ℝ)) :
    IsPolyforestWeightedDAG (inducedWeightedDAG z) := by
  rw [isPolyforestWeightedDAG_def]
  refine ⟨(isDAG_def _).mpr fun i hi ↦ (isDAG_def _).mp (isDAG_inducedDAG z) i (by simpa using hi),
    fun e _ ↦ ?_, ?_⟩
  · simp only [inducedWeightedDAG_weight]; split_ifs <;> norm_num
  · rw [positiveSubgraph_inducedWeightedDAG_eq_unitSubgraph, isPolyforest_def]
    have h_edges : (inducedWeightedDAG z).unitSubgraph.edges = (inducedPolyforest z).edges :=
      unitSubgraph_inducedWeightedDAG_edges z
    have hdag : IsDAG (inducedWeightedDAG z).unitSubgraph :=
      ((isPolyforest_def _).mp (isPolyforest_inducedPolyforest z)).1.mono_edges h_edges.le
    refine ⟨hdag, fun i ↦ ?_⟩
    have hp : (inducedWeightedDAG z).unitSubgraph.parents i = (inducedPolyforest z).parents i := by
      ext j; simp [h_edges]
    rw [hp]; exact ((isPolyforest_def _).mp (isPolyforest_inducedPolyforest z)).2 i

/-! ### Section 5: DAG Testing Procedures, `rFS`, Algorithm 1 (`rISS`) & Algorithm 2 -/

/-- Type of a DAG multiple-testing procedure. -/
abbrev DAGTestingProcedure (m : ℕ) : Type :=
  ℝ → WeightedDigraph m → (Fin m → ℝ) → Finset (Fin m)

/-- Univariate fixed-sequence procedure `\mathcal{R}^{\mathrm{FS}}_\alpha`. -/
noncomputable def rFS {n : ℕ} (α : ℝ) (X : Fin n → ℝ) (p : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ∀ k : Fin n, (X j < X k ∨ (X k = X j ∧ k ≤ j)) → p k ≤ α

lemma rFS_def {n : ℕ} (α : ℝ) (X : Fin n → ℝ) (p : Fin n → ℝ) :
    rFS α X p = @Finset.filter (Fin n)
      (fun j ↦ ∀ k : Fin n, (X j < X k ∨ (X k = X j ∧ k ≤ j)) → p k ≤ α)
      (Classical.decPred _) Finset.univ := by
  classical ext i; simp [rFS]

@[simp]
lemma mem_rFS_iff {n : ℕ} {α : ℝ} {X : Fin n → ℝ} {p : Fin n → ℝ} {j : Fin n} :
    j ∈ rFS α X p ↔ ∀ k : Fin n, (X j < X k ∨ (X k = X j ∧ k ≤ j)) → p k ≤ α := by
  classical simp [rFS]

/-- Per-node `\alpha`-budget `\alpha(i, R)` allocated at a step of `rISS`. -/
noncomputable def rISSBudget {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (R : Finset (Fin m))
    (i : Fin m) : ℝ :=
  let F := G.unitSubgraph
  let S_L := F.leaves \ R
  let S_C := Finset.univ.filter fun j ↦ j ∉ R ∧ F.parents j ⊆ R
  if i ∈ S_C ∧ S_L.Nonempty then
    (((insert i (F.descendants i)) ∩ S_L).card : ℝ) * α / (S_L.card : ℝ)
  else 0

lemma rISSBudget_def {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (R : Finset (Fin m)) (i : Fin m) :
    rISSBudget α G R i =
      let F := G.unitSubgraph
      let S_L := F.leaves \ R
      let S_C := Finset.univ.filter fun j ↦ j ∉ R ∧ F.parents j ⊆ R
      if i ∈ S_C ∧ S_L.Nonempty then
        (((insert i (F.descendants i)) ∩ S_L).card : ℝ) * α / (S_L.card : ℝ)
      else 0 := by rfl

/-- Single iteration of the iterative DAG testing procedure `rISS`. -/
noncomputable def rISSStep {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ)
    (R : Finset (Fin m)) : Finset (Fin m) := by
  classical
  let I_step := Finset.univ.filter fun i ↦ p i ≤ rISSBudget α G R i
  exact if I_step = ∅ then R else R ∪ I_step ∪ I_step.biUnion G.ancestors

lemma rISSStep_def {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ)
    (R : Finset (Fin m)) :
    rISSStep α G p R =
      let I_step := @Finset.filter (Fin m) (fun i ↦ p i ≤ rISSBudget α G R i)
        (Classical.decPred _) Finset.univ
      if I_step = ∅ then R else R ∪ I_step ∪ I_step.biUnion G.ancestors := by rfl

lemma rISSStep_eq_union {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ)
    (R : Finset (Fin m)) :
    rISSStep α G p R =
      let I_step := @Finset.filter (Fin m) (fun i ↦ p i ≤ rISSBudget α G R i)
        (Classical.decPred _) Finset.univ
      R ∪ I_step ∪ I_step.biUnion G.ancestors := by
  classical rw [rISSStep]; dsimp only; split_ifs with h
  · simp [h]
  · rfl

lemma subset_rISSStep {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ)
    (R : Finset (Fin m)) : R ⊆ rISSStep α G p R := by
  rw [rISSStep_eq_union]; exact Finset.subset_union_left.trans Finset.subset_union_left

lemma isGUpper_rISSStep {m : ℕ} {α : ℝ} {G : WeightedDigraph m} {p : Fin m → ℝ}
    {R : Finset (Fin m)} (hR : IsGUpper G R) : IsGUpper G (rISSStep α G p R) := by
  rw [isGUpper_iff] at hR ⊢; rw [rISSStep_eq_union]; dsimp only
  intro i hi j hji
  rcases Finset.mem_union.mp hi with hi1 | hi2
  · rcases Finset.mem_union.mp hi1 with hiR | hiI
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hR i hiR hji))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiI, hji⟩)
  · obtain ⟨u, huI, hiu⟩ := Finset.mem_biUnion.mp hi2
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨u, huI, WeightedDigraph.ancestors_trans hiu hji⟩)

/-- Iterative DAG testing procedure `\mathcal{R}^{\mathrm{ISS}}_\alpha`. -/
noncomputable def rISS {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ) :
    Finset (Fin m) := (rISSStep α G p)^[m] ∅

lemma rISS_def {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ) :
    rISS α G p = (rISSStep α G p)^[m] ∅ := by rfl

lemma isGUpper_rISS {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ) :
    IsGUpper G (rISS α G p) := by
  rw [rISS]
  suffices ∀ k : ℕ, IsGUpper G ((rISSStep α G p)^[k] ∅) from this m
  intro k; induction k with
  | zero => simp [isGUpper_iff]
  | succ k ih => rw [Function.iterate_succ_apply']; exact isGUpper_rISSStep ih

/-- Subsample covariate vector `\mathcal{D}_{X, m} = (X_1, \dots, X_m)` for `m ≤ n`. -/
def subsampleCovariates {d n m : ℕ} (hm : m ≤ n) (𝒟 : Sample d n) : Fin m → (Fin d → ℝ) :=
  fun j ↦ (𝒟 (Fin.castLE hm j)).1

lemma subsampleCovariates_def {d n m : ℕ} (hm : m ≤ n) (𝒟 : Sample d n) :
    subsampleCovariates hm 𝒟 = fun j ↦ (𝒟 (Fin.castLE hm j)).1 := by rfl

@[simp]
lemma subsampleCovariates_apply {d n m : ℕ} (hm : m ≤ n) (𝒟 : Sample d n) (j : Fin m) :
    subsampleCovariates hm 𝒟 j = (𝒟 (Fin.castLE hm j)).1 := by rfl

/-- Isotonic subgroup selection set `\hat{A}^{\mathrm{ISS}}_{\sigma, \tau, \alpha, m}` generated
by the upper hull of the covariates selected by `rISS`. -/
noncomputable def issSelectionSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n)
    (𝒟 : Sample d n) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    ∃ i ∈ rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
      (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
      (𝒟 (Fin.castLE hm i)).1 ≤ x}

lemma issSelectionSet_def {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    issSelectionSet σ τ α hm 𝒟 =
      {x : Fin d → ℝ |
        ∃ i ∈ rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
          (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
          (𝒟 (Fin.castLE hm i)).1 ≤ x} := by rfl

@[simp]
lemma mem_issSelectionSet_iff {d n m : ℕ} {σ τ α : ℝ} {hm : m ≤ n} {𝒟 : Sample d n}
    {x : Fin d → ℝ} :
    x ∈ issSelectionSet σ τ α hm 𝒟 ↔
      ∃ i ∈ rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
        (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
        (𝒟 (Fin.castLE hm i)).1 ≤ x := by rfl

lemma isUpperSet_issSelectionSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    IsUpperSet (issSelectionSet σ τ α hm 𝒟) := fun _ _ hxy ⟨i, hi, hix⟩ ↦ ⟨i, hi, hix.trans hxy⟩

lemma measurableSet_issSelectionSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    MeasurableSet (issSelectionSet σ τ α hm 𝒟) := by
  classical
  let R := rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
    (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟)
  have heq : issSelectionSet σ τ α hm 𝒟 =
      {x : Fin d → ℝ | ∃ z ∈ R.image (fun i : Fin m ↦ (𝒟 (Fin.castLE hm i)).1), z ≤ x} := by
    ext x; simp [issSelectionSet, R]
  rw [heq]; exact measurableSet_upperClosure_finite _

private lemma measurableSet_covLexLt {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fz : Ω → Fin m → (Fin d → ℝ)} (hfz : Measurable fz) (a b : Fin m) :
    MeasurableSet {ω : Ω | covLexLt (fz ω) a b} := by
  have hle : MeasurableSet {ω : Ω | fz ω a ≤ fz ω b} := by
    have hp : {ω : Ω | fz ω a ≤ fz ω b} = ⋂ j : Fin d, {ω : Ω | fz ω a j ≤ fz ω b j} := by
      ext ω; simp [Pi.le_def]
    rw [hp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp hfz))
      ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp hfz))
  have heq : MeasurableSet {ω : Ω | fz ω a = fz ω b} :=
    measurableSet_eq_fun ((measurable_pi_apply a).comp hfz) ((measurable_pi_apply b).comp hfz)
  have hdef : {ω : Ω | covLexLt (fz ω) a b} =
      ({ω : Ω | fz ω a ≤ fz ω b} \ {ω : Ω | fz ω a = fz ω b}) ∪
      ({ω : Ω | fz ω a = fz ω b} ∩ {ω : Ω | a < b}) := by ext ω; simp [covLexLt]
  rw [hdef]; exact (hle.diff heq).union (heq.inter (MeasurableSet.const (a < b)))

private lemma measurableSet_inducedWeightedDAG_eq {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fz : Ω → Fin m → (Fin d → ℝ)} (hfz : Measurable fz)
    (E E_F : Finset (Fin m × Fin m)) :
    MeasurableSet {ω : Ω | inducedEdges (fz ω) = E ∧ inducedPolyforestEdges (fz ω) = E_F} := by
  have hmem_E : ∀ e : Fin m × Fin m, MeasurableSet {ω : Ω | e ∈ inducedEdges (fz ω)} := fun e ↦ by
    have h1 : {ω : Ω | e ∈ inducedEdges (fz ω)} =
        {ω : Ω | covLexLt (fz ω) e.2 e.1} ∩
        ⋂ i₂ : Fin m, ({ω : Ω | covLexLt (fz ω) e.2 i₂} ∩
          {ω : Ω | covLexLt (fz ω) i₂ e.1})ᶜ := by
      ext ω; simp [inducedEdges, not_and]
      grind
    rw [h1]
    exact (measurableSet_covLexLt hfz e.2 e.1).inter (MeasurableSet.iInter fun i₂ ↦
      ((measurableSet_covLexLt hfz e.2 i₂).inter (measurableSet_covLexLt hfz i₂ e.1)).compl)
  have hmem_EF : ∀ e : Fin m × Fin m,
      MeasurableSet {ω : Ω | e ∈ inducedPolyforestEdges (fz ω)} := fun e ↦ by
    have h1 : {ω : Ω | e ∈ inducedPolyforestEdges (fz ω)} =
        {ω : Ω | e ∈ inducedEdges (fz ω)} ∩
        ⋂ i : Fin m, ({ω : Ω | (i, e.2) ∈ inducedEdges (fz ω)}ᶜ ∪
          {ω : Ω | nnDistOrder (fz ω e.2) (fz ω) e.1 i}) := by
      ext ω; simp [inducedPolyforestEdges, inducedDAG, imp_iff_not_or]
    rw [h1]
    refine (hmem_E e).inter (MeasurableSet.iInter fun i ↦ (hmem_E (i, e.2)).compl.union ?_)
    have hna : Measurable fun ω : Ω ↦ ‖fz ω e.1 - fz ω e.2‖ := continuous_norm.measurable.comp
      (((measurable_pi_apply e.1).comp hfz).sub ((measurable_pi_apply e.2).comp hfz))
    have hnb : Measurable fun ω : Ω ↦ ‖fz ω i - fz ω e.2‖ := continuous_norm.measurable.comp
      (((measurable_pi_apply i).comp hfz).sub ((measurable_pi_apply e.2).comp hfz))
    have hnn : {ω : Ω | nnDistOrder (fz ω e.2) (fz ω) e.1 i} =
        {ω : Ω | ‖fz ω e.1 - fz ω e.2‖ < ‖fz ω i - fz ω e.2‖} ∪
        ({ω : Ω | ‖fz ω e.1 - fz ω e.2‖ = ‖fz ω i - fz ω e.2‖} ∩ {ω : Ω | e.1 ≤ i}) := by
      ext ω; simp [nnDistOrder_def]
    rw [hnn]
    exact (measurableSet_lt hna hnb).union
      ((measurableSet_eq_fun hna hnb).inter (MeasurableSet.const (e.1 ≤ i)))
  have h_all : {ω : Ω | inducedEdges (fz ω) = E ∧ inducedPolyforestEdges (fz ω) = E_F} =
      (⋂ e : Fin m × Fin m, {ω : Ω | e ∈ inducedEdges (fz ω) ↔ e ∈ E}) ∩
      (⋂ e : Fin m × Fin m, {ω : Ω | e ∈ inducedPolyforestEdges (fz ω) ↔ e ∈ E_F}) := by
    ext ω; simp [Finset.ext_iff]
  rw [h_all]
  refine (MeasurableSet.iInter fun e ↦ ?_).inter (MeasurableSet.iInter fun e ↦ ?_)
  · by_cases he : e ∈ E
    · simpa only [he, iff_true] using hmem_E e
    · have hset : {ω : Ω | e ∈ inducedEdges (fz ω) ↔ e ∈ E} =
          ({ω : Ω | e ∈ inducedEdges (fz ω)})ᶜ := by ext ω; simp [he]
      rw [hset]; exact (hmem_E e).compl
  · by_cases he : e ∈ E_F
    · simpa only [he, iff_true] using hmem_EF e
    · have hset : {ω : Ω | e ∈ inducedPolyforestEdges (fz ω) ↔ e ∈ E_F} =
          ({ω : Ω | e ∈ inducedPolyforestEdges (fz ω)})ᶜ := by ext ω; simp [he]
      rw [hset]; exact (hmem_EF e).compl

private lemma measurableSet_rISS_fixedGraph_eq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (G : WeightedDigraph m) {fp : Ω → Fin m → ℝ} (hfp : Measurable fp)
    (S : Finset (Fin m)) : MeasurableSet {ω : Ω | rISS α G (fp ω) = S} := by
  simp_rw [rISS_def]
  suffices ∀ (k : ℕ) (T : Finset (Fin m)),
      MeasurableSet {ω : Ω | (rISSStep α G (fp ω))^[k] ∅ = T} from this m S
  intro k; induction k with
  | zero => intro T; exact MeasurableSet.const (∅ = T)
  | succ k ih =>
    intro T
    have hstep : ∀ R_prev : Finset (Fin m),
        MeasurableSet {ω : Ω | rISSStep α G (fp ω) R_prev = T} := fun R_prev ↦ by
      have heq : {ω : Ω | rISSStep α G (fp ω) R_prev = T} =
          ⋃ I₀ : Finset (Fin m),
            {ω : Ω | (∀ i : Fin m, i ∈ I₀ ↔ fp ω i ≤ rISSBudget α G R_prev i) ∧
              (if I₀ = ∅ then R_prev else R_prev ∪ I₀ ∪ I₀.biUnion G.ancestors) = T} := by
        classical
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rISSStep_def]
        constructor
        · intro h
          refine ⟨Finset.univ.filter (fun i ↦ fp ω i ≤ rISSBudget α G R_prev i), fun i ↦ ?_, h⟩
          simp
        · rintro ⟨I₀, hI₀, hT⟩
          have hfilt : (Finset.univ.filter fun i ↦ fp ω i ≤ rISSBudget α G R_prev i) = I₀ := by
            ext i; simp [hI₀ i]
          simpa [hfilt] using hT
      rw [heq]; refine MeasurableSet.iUnion fun I₀ ↦ ?_
      have hconj : {ω : Ω | (∀ i : Fin m, i ∈ I₀ ↔ fp ω i ≤ rISSBudget α G R_prev i) ∧
            (if I₀ = ∅ then R_prev else R_prev ∪ I₀ ∪ I₀.biUnion G.ancestors) = T} =
          (⋂ i : Fin m, {ω : Ω | i ∈ I₀ ↔ fp ω i ≤ rISSBudget α G R_prev i}) ∩
          {ω : Ω | (if I₀ = ∅ then R_prev else R_prev ∪ I₀ ∪ I₀.biUnion G.ancestors) = T} := by
        ext ω; simp
      rw [hconj]; refine (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.const _)
      have hle : MeasurableSet {ω : Ω | fp ω i ≤ rISSBudget α G R_prev i} :=
        measurableSet_le ((measurable_pi_apply i).comp hfp) measurable_const
      by_cases hi : i ∈ I₀
      · simpa only [hi, true_iff] using hle
      · have hset : {ω : Ω | i ∈ I₀ ↔ fp ω i ≤ rISSBudget α G R_prev i} =
            ({ω : Ω | fp ω i ≤ rISSBudget α G R_prev i})ᶜ := by ext ω; simp [hi]
        rw [hset]; exact hle.compl
    have hunion : {ω : Ω | (rISSStep α G (fp ω))^[k + 1] ∅ = T} =
        ⋃ R_prev : Finset (Fin m), ({ω : Ω | (rISSStep α G (fp ω))^[k] ∅ = R_prev} ∩
          {ω : Ω | rISSStep α G (fp ω) R_prev = T}) := by
      ext ω; simp [Function.iterate_succ_apply']
    rw [hunion]; exact MeasurableSet.iUnion fun R_prev ↦ (ih R_prev).inter (hstep R_prev)

lemma measurableSet_rISS_subsample_eq {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n)
    (S : Finset (Fin m)) :
    MeasurableSet {𝒟 : Sample d n |
      rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
        (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} := by
  classical
  let fz : Sample d n → Fin m → (Fin d → ℝ) := fun 𝒟 j ↦ (𝒟 (Fin.castLE hm j)).1
  let fp : Sample d n → Fin m → ℝ := fun 𝒟 j ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟
  have hfz : Measurable fz :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply (Fin.castLE hm j))
  have hfp : Measurable fp :=
    measurable_pi_iff.mpr fun j ↦ measurable_pHat_samplePoint (Fin.castLE hm j) σ τ
  have hpart : {𝒟 : Sample d n | rISS α (inducedWeightedDAG (fz 𝒟)) (fp 𝒟) = S} =
      ⋃ p : Finset (Fin m × Fin m) × Finset (Fin m × Fin m),
        ({𝒟 : Sample d n | inducedEdges (fz 𝒟) = p.1 ∧ inducedPolyforestEdges (fz 𝒟) = p.2} ∩
          {𝒟 : Sample d n | rISS α ⟨p.1, fun e ↦ if e ∈ p.2 then 1 else 0⟩ (fp 𝒟) = S}) := by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Prod.exists]
    constructor
    · intro h
      exact ⟨inducedEdges (fz 𝒟), inducedPolyforestEdges (fz 𝒟), ⟨rfl, rfl⟩,
        by simpa [inducedWeightedDAG] using h⟩
    · rintro ⟨E, E_F, ⟨rfl, rfl⟩, h⟩; simpa [inducedWeightedDAG] using h
  exact hpart ▸ MeasurableSet.iUnion fun p ↦
    (measurableSet_inducedWeightedDAG_eq hfz p.1 p.2).inter
      (measurableSet_rISS_fixedGraph_eq α _ hfp S)

theorem measurableSet_mem_issSelectionSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n) :
    MeasurableSet {q : Sample d n × (Fin d → ℝ) | q.2 ∈ issSelectionSet σ τ α hm q.1} := by
  have heq : {q : Sample d n × (Fin d → ℝ) | q.2 ∈ issSelectionSet σ τ α hm q.1} =
      ⋃ S : Finset (Fin m),
        ((Prod.fst ⁻¹' {𝒟 : Sample d n |
          rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
            (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S}) ∩
          ⋃ i ∈ S, {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 ≤ q.2}) := by
    ext ⟨𝒟, x⟩; simp [issSelectionSet]
  rw [heq]
  refine MeasurableSet.iUnion fun S ↦
    ((measurableSet_rISS_subsample_eq σ τ α hm S).preimage measurable_fst).inter
      (Finset.measurableSet_biUnion S fun i _ ↦ ?_)
  have hp : {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 ≤ q.2} =
      ⋂ c : Fin d, {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 c ≤ q.2 c} := by
    ext q; simp [Pi.le_def]
  rw [hp]
  exact MeasurableSet.iInter fun c ↦ measurableSet_le
    ((measurable_pi_apply c).comp (measurable_fst.comp
      ((measurable_pi_apply (Fin.castLE hm i)).comp measurable_fst)))
    ((measurable_pi_apply c).comp measurable_snd)

theorem measurableSet_inter_issSelectionSet_nonempty {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    MeasurableSet {𝒟 : Sample d n | (issSelectionSet σ τ α hm 𝒟 ∩ K).Nonempty} := by
  let shadow := {z : Fin d → ℝ | ∃ x ∈ K, z ≤ x}
  have hshadow : MeasurableSet shadow := (isClosed_lowerShadow_of_isCompact hK).measurableSet
  have heq : {𝒟 : Sample d n | (issSelectionSet σ τ α hm 𝒟 ∩ K).Nonempty} =
      ⋃ S : Finset (Fin m),
        ({𝒟 : Sample d n |
          rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
            (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} ∩
          ⋃ i ∈ S, {𝒟 : Sample d n | (𝒟 (Fin.castLE hm i)).1 ∈ shadow}) := by
    ext 𝒟; simp only [Set.Nonempty, Set.mem_inter_iff, mem_issSelectionSet_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, shadow]
    constructor
    · rintro ⟨x, ⟨i, hi, hix⟩, hxK⟩; exact ⟨_, rfl, i, hi, x, hxK, hix⟩
    · rintro ⟨S, rfl, i, hi, x, hxK, hix⟩; exact ⟨x, ⟨i, hi, hix⟩, hxK⟩
  rw [heq]
  exact MeasurableSet.iUnion fun S ↦ (measurableSet_rISS_subsample_eq σ τ α hm S).inter
    (Finset.measurableSet_biUnion S fun i _ ↦
      hshadow.preimage (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i))))

/-! ### Section 6: Covariate-Response Laws, Distributional Classes & Selection Rule Families -/

/-- Joint covariate-response distribution representation on `ℝ^d × ℝ` via a marginal measure `μ`
and a regular conditional distribution kernel `P_{Y | X}`. -/
@[ext]
structure CovariateResponseLaw (d : ℕ) where
  /-- Marginal covariate measure `μ` on `ℝ^d`. -/
  marginal : Measure (Fin d → ℝ)
  /-- Regular conditional distribution kernel `P_{Y | X}` from `ℝ^d` to `ℝ`. -/
  cond : Kernel (Fin d → ℝ) ℝ

noncomputable instance {d : ℕ} : Inhabited (CovariateResponseLaw d) :=
  ⟨⟨Measure.dirac 0, Kernel.const (Fin d → ℝ) (Measure.dirac 0)⟩⟩

@[simp]
lemma CovariateResponseLaw.default_marginal {d : ℕ} :
    (default : CovariateResponseLaw d).marginal = Measure.dirac 0 := by rfl

@[simp]
lemma CovariateResponseLaw.default_cond {d : ℕ} :
    (default : CovariateResponseLaw d).cond = Kernel.const (Fin d → ℝ) (Measure.dirac 0) := by rfl

/-- Predicate stating that `P` is a genuine probability distribution on `ℝ^d × ℝ`. -/
def IsJointProbLaw {d : ℕ} (P : CovariateResponseLaw d) : Prop :=
  IsProbabilityMeasure P.marginal ∧ IsMarkovKernel P.cond

lemma isJointProbLaw_def {d : ℕ} (P : CovariateResponseLaw d) :
    IsJointProbLaw P ↔ IsProbabilityMeasure P.marginal ∧ IsMarkovKernel P.cond := by rfl

lemma isJointProbLaw_default {d : ℕ} : IsJointProbLaw (default : CovariateResponseLaw d) :=
  ⟨by rw [CovariateResponseLaw.default_marginal]; infer_instance,
    by rw [CovariateResponseLaw.default_cond]; infer_instance⟩

/-- Joint distribution `P = μ ⊗ₘ P_{Y | X}` on `(Fin d → ℝ) × ℝ`. -/
noncomputable def CovariateResponseLaw.jointMeasure {d : ℕ} (P : CovariateResponseLaw d) :
    Measure ((Fin d → ℝ) × ℝ) := P.marginal ⊗ₘ P.cond

lemma CovariateResponseLaw.jointMeasure_def {d : ℕ} (P : CovariateResponseLaw d) :
    P.jointMeasure = P.marginal ⊗ₘ P.cond := by rfl

/-- Conditional regression function `\eta(x) = \int y \, dP_{Y | X = x}(y)`. -/
noncomputable def CovariateResponseLaw.regFun {d : ℕ} (P : CovariateResponseLaw d)
    (x : Fin d → ℝ) : ℝ := ∫ y, y ∂(P.cond x)

lemma CovariateResponseLaw.regFun_def {d : ℕ} (P : CovariateResponseLaw d) (x : Fin d → ℝ) :
    P.regFun x = ∫ y, y ∂(P.cond x) := by rfl

/-- Product sample measure `P^n` on `Sample d n`. -/
noncomputable def CovariateResponseLaw.sampleMeasure {d : ℕ} (P : CovariateResponseLaw d)
    (n : ℕ) : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P.jointMeasure

lemma CovariateResponseLaw.sampleMeasure_def {d : ℕ} (P : CovariateResponseLaw d) (n : ℕ) :
    P.sampleMeasure n = Measure.pi (fun _ : Fin n ↦ P.jointMeasure) := by rfl

/-- Regular conditional sample distribution of `\mathcal{D}` given `\mathcal{D}_X = x`. -/
noncomputable def CovariateResponseLaw.condSampleMeasure {d : ℕ} (P : CovariateResponseLaw d)
    {n : ℕ} (x : Fin n → (Fin d → ℝ)) : Measure (Sample d n) :=
  (Measure.pi fun i : Fin n ↦ P.cond (x i)).map (fun y i ↦ (x i, y i))

lemma CovariateResponseLaw.condSampleMeasure_def {d : ℕ} (P : CovariateResponseLaw d)
    {n : ℕ} (x : Fin n → (Fin d → ℝ)) :
    P.condSampleMeasure x =
      (Measure.pi fun i : Fin n ↦ P.cond (x i)).map (fun y i ↦ (x i, y i)) := by rfl

lemma CovariateResponseLaw.condSampleMeasure_apply {d n : ℕ} (P : CovariateResponseLaw d)
    (x : Fin n → (Fin d → ℝ)) {E : Set (Sample d n)} (hE : MeasurableSet E) :
    P.condSampleMeasure x E =
      (Measure.pi fun i : Fin n ↦ P.cond (x i)) {y : Fin n → ℝ | (fun i ↦ (x i, y i)) ∈ E} := by
  rw [CovariateResponseLaw.condSampleMeasure]
  exact Measure.map_apply
    (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)) hE

lemma CovariateResponseLaw.condSampleMeasure_real_apply {d n : ℕ} (P : CovariateResponseLaw d)
    (x : Fin n → (Fin d → ℝ)) {E : Set (Sample d n)} (hE : MeasurableSet E) :
    (P.condSampleMeasure x).real E =
      (Measure.pi fun i : Fin n ↦ P.cond (x i)).real
        {y : Fin n → ℝ | (fun i ↦ (x i, y i)) ∈ E} := by
  simp only [Measure.real, P.condSampleMeasure_apply x hE]

lemma IsJointProbLaw.isProbabilityMeasure_cond {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (x : Fin d → ℝ) : IsProbabilityMeasure (P.cond x) := by
  let _ := hP.2; infer_instance

lemma IsJointProbLaw.isProbabilityMeasure_jointMeasure {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) : IsProbabilityMeasure P.jointMeasure := by
  let _ := hP.1; let _ := hP.2; rw [CovariateResponseLaw.jointMeasure]; infer_instance

lemma IsJointProbLaw.isProbabilityMeasure_sampleMeasure {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (n : ℕ) : IsProbabilityMeasure (P.sampleMeasure n) := by
  let _ := hP.isProbabilityMeasure_jointMeasure; rw [CovariateResponseLaw.sampleMeasure]
  infer_instance

lemma IsJointProbLaw.isProbabilityMeasure_condSampleMeasure {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (x : Fin n → (Fin d → ℝ)) :
    IsProbabilityMeasure (P.condSampleMeasure x) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (x i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (x i)
  rw [CovariateResponseLaw.condSampleMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr
      fun i ↦ measurable_const.prodMk (measurable_pi_apply i)).aemeasurable).mpr
    inferInstance

lemma IsJointProbLaw.sampleMeasure_map_sampleCovariates {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (n : ℕ) :
    (P.sampleMeasure n).map sampleCovariates = Measure.pi fun _ : Fin n ↦ P.marginal := by
  let _ := hP.1; let _ := hP.2; let _ := hP.isProbabilityMeasure_jointMeasure
  have hfst : P.jointMeasure.map Prod.fst = P.marginal := by
    rw [CovariateResponseLaw.jointMeasure]; exact Measure.fst_compProd P.marginal P.cond
  have _ : ∀ _ : Fin n, SigmaFinite (P.jointMeasure.map Prod.fst) :=
    fun _ ↦ by rw [hfst]; infer_instance
  rw [CovariateResponseLaw.sampleMeasure]
  have hcov : sampleCovariates (d := d) (n := n) = fun x i ↦ Prod.fst (x i) := by
    ext x i; simp [sampleCovariates_apply]
  rw [hcov, Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]; simp_rw [hfst]

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : Fin n → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → α, (∏ i : Fin n, g i (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∏ i : Fin n, ∫⁻ a, g i a ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    have hf_meas : Measurable (fun x : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), g i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp hf_meas]
    have hfun : (fun x : α × (Fin n → α) ↦ ∏ i : Fin (n + 1),
          g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm x i)) =
        fun x ↦ g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i) := by
      ext ⟨x0, xs⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    rw [hfun]
    have hprod := lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n ↦ μ)
      (hg 0).aemeasurable (Finset.measurable_prod Finset.univ fun (i : Fin n) _ ↦
        (hg i.succ).comp (measurable_pi_apply i)).aemeasurable
    have hprod' : ∫⁻ x : α × (Fin n → α), g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i)
        ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) =
        (∫⁻ a, g 0 a ∂μ) * ∫⁻ y : Fin n → α, ∏ i : Fin n, g i.succ (y i)
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      simpa only [Function.comp_def] using hprod
    rw [hprod', ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ), Fin.prod_univ_succ]

lemma IsJointProbLaw.measurable_condSampleMeasure {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (n : ℕ) : Measurable (P.condSampleMeasure (n := n)) := by
  let _ := hP.2
  let _ : ∀ x : Fin n → (Fin d → ℝ), IsProbabilityMeasure (P.condSampleMeasure x) :=
    fun x ↦ hP.isProbabilityMeasure_condSampleMeasure x
  let C : Fin n → Set (Set ((Fin d → ℝ) × ℝ)) := fun _ ↦ {s | MeasurableSet s}
  have hcount : ∀ i : Fin n, IsCountablySpanning (C i) := fun _ ↦
    ⟨fun _ ↦ Set.univ, fun _ ↦ Set.mem_ofPred_eq.mpr MeasurableSet.univ, Set.iUnion_const _⟩
  have hgen : (MeasurableSpace.pi : MeasurableSpace (Sample d n)) =
      MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ C) :=
    (generateFrom_eq_pi (fun _ ↦ MeasurableSpace.generateFrom_measurableSet) hcount).symm
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen
    (IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) ?_
  rintro _ ⟨s, hs, rfl⟩; rw [Set.mem_univ_pi] at hs
  have heval : (fun x : Fin n → (Fin d → ℝ) ↦ P.condSampleMeasure x (Set.pi Set.univ s)) =
      fun x ↦ ∏ i : Fin n, P.cond (x i) (Prod.mk (x i) ⁻¹' s i) := by
    ext x
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (x i)) :=
      fun i ↦ hP.isProbabilityMeasure_cond (x i)
    rw [P.condSampleMeasure_apply x (MeasurableSet.univ_pi hs)]
    have hpre : {y : Fin n → ℝ | (fun i ↦ (x i, y i)) ∈ Set.pi Set.univ s} =
        Set.pi Set.univ (fun i ↦ Prod.mk (x i) ⁻¹' s i) := by ext y; simp
    rw [hpre, Measure.pi_pi]
  rw [heval]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (Kernel.measurable_kernel_prodMk_left (hs i)).comp (measurable_pi_apply i)

theorem IsJointProbLaw.sampleMeasure_eq_bind_condSampleMeasure {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (n : ℕ) :
    P.sampleMeasure n =
      (Measure.pi fun _ : Fin n ↦ P.marginal).bind (P.condSampleMeasure (n := n)) := by
  let _ := hP.1; let _ := hP.2; let _ := hP.isProbabilityMeasure_jointMeasure
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs)
    (hP.measurable_condSampleMeasure n).aemeasurable]
  have heval : (fun x : Fin n → (Fin d → ℝ) ↦ P.condSampleMeasure x (Set.pi Set.univ s)) =
      fun x ↦ ∏ i : Fin n, P.cond (x i) (Prod.mk (x i) ⁻¹' s i) := by
    ext x
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (x i)) :=
      fun i ↦ hP.isProbabilityMeasure_cond (x i)
    rw [P.condSampleMeasure_apply x (MeasurableSet.univ_pi hs)]
    have hpre : {y : Fin n → ℝ | (fun i ↦ (x i, y i)) ∈ Set.pi Set.univ s} =
        Set.pi Set.univ (fun i ↦ Prod.mk (x i) ⁻¹' s i) := by ext y; simp
    rw [hpre, Measure.pi_pi]
  rw [heval, lintegral_fin_prod_eq_prod P.marginal _
    (fun i ↦ Kernel.measurable_kernel_prodMk_left (hs i))]
  congr 1 with i; rw [CovariateResponseLaw.jointMeasure, Measure.compProd_apply (hs i)]

theorem IsJointProbLaw.sampleMeasure_apply_eq_lintegral {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) {E : Set (Sample d n)} (hE : MeasurableSet E) :
    P.sampleMeasure n E =
      ∫⁻ x, P.condSampleMeasure x E ∂(Measure.pi fun _ : Fin n ↦ P.marginal) := by
  rw [hP.sampleMeasure_eq_bind_condSampleMeasure n,
    Measure.bind_apply hE (hP.measurable_condSampleMeasure n).aemeasurable]

theorem IsJointProbLaw.sampleMeasure_real_apply_eq_integral {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) {E : Set (Sample d n)} (hE : MeasurableSet E) :
    (P.sampleMeasure n).real E =
      ∫ x, (P.condSampleMeasure x).real E ∂(Measure.pi fun _ : Fin n ↦ P.marginal) := by
  let _ := hP.1
  have hmeas_E : Measurable fun x : Fin n → (Fin d → ℝ) ↦ P.condSampleMeasure x E :=
    (Measure.measurable_coe hE).comp (hP.measurable_condSampleMeasure n)
  have hlt_top : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P.marginal), P.condSampleMeasure x E < ∞ :=
    Filter.Eventually.of_forall fun x ↦ by
      let _ := hP.isProbabilityMeasure_condSampleMeasure x; exact measure_lt_top _ _
  simp only [Measure.real]
  rw [hP.sampleMeasure_apply_eq_lintegral hE, integral_toReal hmeas_E.aemeasurable hlt_top]

lemma IsJointProbLaw.sampleMeasure_real_le_of_condSampleMeasure_le {d n : ℕ}
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P) {E : Set (Sample d n)}
    (hE : MeasurableSet E) {c : ℝ}
    (hc : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P.marginal), (P.condSampleMeasure x).real E ≤ c) :
    (P.sampleMeasure n).real E ≤ c := by
  let _ := hP.1
  rw [hP.sampleMeasure_real_apply_eq_integral hE]
  have hmeas : Measurable fun x : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure x).real E :=
    ((Measure.measurable_coe hE).comp (hP.measurable_condSampleMeasure n)).ennreal_toReal
  have hint : Integrable (fun x : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure x).real E)
      (Measure.pi fun _ : Fin n ↦ P.marginal) :=
    Integrable.of_mem_Icc 0 1 hmeas.aemeasurable (Filter.Eventually.of_forall fun x ↦ by
      let _ := hP.isProbabilityMeasure_condSampleMeasure x
      exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq (by simp)⟩)
  exact (integral_mono_ae hint (integrable_const c) hc).trans_eq (by simp)

lemma IsJointProbLaw.sampleMeasure_real_ge_of_condSampleMeasure_ge {d n : ℕ}
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P) {E : Set (Sample d n)}
    (hE : MeasurableSet E) {c : ℝ}
    (hc : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P.marginal), c ≤ (P.condSampleMeasure x).real E) :
    c ≤ (P.sampleMeasure n).real E := by
  let _ := hP.1
  rw [hP.sampleMeasure_real_apply_eq_integral hE]
  have hmeas : Measurable fun x : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure x).real E :=
    ((Measure.measurable_coe hE).comp (hP.measurable_condSampleMeasure n)).ennreal_toReal
  have hint : Integrable (fun x : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure x).real E)
      (Measure.pi fun _ : Fin n ↦ P.marginal) :=
    Integrable.of_mem_Icc 0 1 hmeas.aemeasurable (Filter.Eventually.of_forall fun x ↦ by
      let _ := hP.isProbabilityMeasure_condSampleMeasure x
      exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq (by simp)⟩)
  exact (by simp : c = ∫ _, c ∂(Measure.pi fun _ : Fin n ↦ P.marginal)).trans_le
    (integral_mono_ae (integrable_const c) hint hc)

/-- Distributional class `\mathcal{P}_{\mathrm{Mon}, d}(\sigma)` of monotone `\sigma`-subgaussian
regression laws. -/
def classMon (d : ℕ) (σ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ Monotone P.regFun ∧
    ∀ x : Fin d → ℝ,
      HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x)}

lemma classMon_def (d : ℕ) (σ : ℝ) :
    classMon d σ = {P | IsJointProbLaw P ∧ Monotone P.regFun ∧
      ∀ x : Fin d → ℝ,
        HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x)} := by rfl

@[simp]
lemma mem_classMon_iff {d : ℕ} {σ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classMon d σ ↔ IsJointProbLaw P ∧ Monotone P.regFun ∧
      ∀ x : Fin d → ℝ,
        HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x) := by rfl

/-- Distributional class `\mathcal{P}_{\mathrm{Upp}, d}(\tau, \sigma)` of `\sigma`-subgaussian laws
with upper `\tau`-superlevel set. -/
def classUpp (d : ℕ) (τ σ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
    ∀ x : Fin d → ℝ,
      HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x)}

lemma classUpp_def (d : ℕ) (τ σ : ℝ) :
    classUpp d τ σ = {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
      ∀ x : Fin d → ℝ,
        HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x)} := by rfl

@[simp]
lemma mem_classUpp_iff {d : ℕ} {τ σ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classUpp d τ σ ↔ IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
      ∀ x : Fin d → ℝ,
        HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond x) := by rfl

theorem classMon_eq_iInter_classUpp (d : ℕ) (σ : ℝ) :
    classMon d σ = ⋂ τ : ℝ, classUpp d τ σ := by
  ext P; simp only [mem_classMon_iff, Set.mem_iInter, mem_classUpp_iff,
    monotone_iff_forall_isUpperSet_superLevelSet]
  exact ⟨fun ⟨h1, h2, h3⟩ τ ↦ ⟨h1, h2 τ, h3⟩, fun h ↦ ⟨(h 0).1, fun τ ↦ (h τ).2.1, (h 0).2.2⟩⟩

/-- Margin distributional class `\mathcal{P}_{\mathrm{Mar}, d}(\tau, \kappa, c)`. -/
def classMar (d : ℕ) (τ κ C_mar : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧
    ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      P.marginal.real (P.regFun ⁻¹' Set.Icc τ (τ + C_mar * u ^ κ)) ≤ u}

lemma classMar_def (d : ℕ) (τ κ C_mar : ℝ) :
    classMar d τ κ C_mar = {P | IsJointProbLaw P ∧
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        P.marginal.real (P.regFun ⁻¹' Set.Icc τ (τ + C_mar * u ^ κ)) ≤ u} := by rfl

@[simp]
lemma mem_classMar_iff {d : ℕ} {τ κ C_mar : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classMar d τ κ C_mar ↔ IsJointProbLaw P ∧
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        P.marginal.real (P.regFun ⁻¹' Set.Icc τ (τ + C_mar * u ^ κ)) ≤ u := by rfl

/-- Multivariate regularity class `\mathcal{P}_{\mathrm{Reg}, d}(\tau, \gamma, \lambda, \theta)`. -/
def classReg (d : ℕ) (τ γ lam θ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧
    (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      θ⁻¹ * r ^ d ≤ P.marginal.real (Metric.closedBall x r) ∧
        P.marginal.real (Metric.closedBall x r) ≤ θ * (2 * r) ^ d) ∧
    (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (Metric.closedBall x r ∩ superLevelSet (τ + lam * r ^ γ) P.regFun).Nonempty)}

lemma classReg_def (d : ℕ) (τ γ lam θ : ℝ) :
    classReg d τ γ lam θ = {P | IsJointProbLaw P ∧
      (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        θ⁻¹ * r ^ d ≤ P.marginal.real (Metric.closedBall x r) ∧
          P.marginal.real (Metric.closedBall x r) ≤ θ * (2 * r) ^ d) ∧
      (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (Metric.closedBall x r ∩ superLevelSet (τ + lam * r ^ γ) P.regFun).Nonempty)} := by rfl

@[simp]
lemma mem_classReg_iff {d : ℕ} {τ γ lam θ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classReg d τ γ lam θ ↔ IsJointProbLaw P ∧
      (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        θ⁻¹ * r ^ d ≤ P.marginal.real (Metric.closedBall x r) ∧
          P.marginal.real (Metric.closedBall x r) ≤ θ * (2 * r) ^ d) ∧
      (∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (Metric.closedBall x r ∩ superLevelSet (τ + lam * r ^ γ) P.regFun).Nonempty) := by rfl

/-- Borel measurability predicate for a data-dependent selection set. -/
def IsBorelSelectionRule {d n : ℕ} (Â : Sample d n → Set (Fin d → ℝ)) : Prop :=
  (∀ 𝒟, MeasurableSet (Â 𝒟)) ∧
    MeasurableSet {q : Sample d n × (Fin d → ℝ) | q.2 ∈ Â q.1} ∧
    ∀ K : Set (Fin d → ℝ), IsCompact K → MeasurableSet {𝒟 : Sample d n | (Â 𝒟 ∩ K).Nonempty}

lemma isBorelSelectionRule_def {d n : ℕ} (Â : Sample d n → Set (Fin d → ℝ)) :
    IsBorelSelectionRule Â ↔
      (∀ 𝒟, MeasurableSet (Â 𝒟)) ∧
        MeasurableSet {q : Sample d n × (Fin d → ℝ) | q.2 ∈ Â q.1} ∧
        ∀ K : Set (Fin d → ℝ), IsCompact K →
          MeasurableSet {𝒟 : Sample d n | (Â 𝒟 ∩ K).Nonempty} := by rfl

theorem isBorelSelectionRule_issSelectionSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n) :
    IsBorelSelectionRule (issSelectionSet (d := d) (n := n) (m := m) σ τ α hm) :=
  ⟨measurableSet_issSelectionSet σ τ α hm,
    measurableSet_mem_issSelectionSet σ τ α hm,
    fun _ hK ↦ measurableSet_inter_issSelectionSet_nonempty σ τ α hm hK⟩

lemma measurable_regret_of_isBorelSelectionRule {d n : ℕ} {Â : Sample d n → Set (Fin d → ℝ)}
    (hÂ : IsBorelSelectionRule Â) {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    Measurable (fun 𝒟 : Sample d n ↦ P.marginal.real (S \ Â 𝒟)) ∧
      Integrable (fun 𝒟 : Sample d n ↦ P.marginal.real (S \ Â 𝒟)) (P.sampleMeasure n) := by
  let _ := hP.1; let _ := hP.isProbabilityMeasure_sampleMeasure n
  have hE : MeasurableSet {q : Sample d n × (Fin d → ℝ) | q.2 ∈ S \ Â q.1} :=
    (hS.preimage measurable_snd).diff hÂ.2.1
  have hmeas_enn : Measurable fun 𝒟 : Sample d n ↦ P.marginal (S \ Â 𝒟) :=
    measurable_measure_prodMk_left hE
  have hmeas : Measurable fun 𝒟 : Sample d n ↦ P.marginal.real (S \ Â 𝒟) :=
    hmeas_enn.ennreal_toReal
  refine ⟨hmeas, Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)⟩)⟩

lemma measurableSet_inter_halfOpenBox_nonempty_of_isBorelSelectionRule {d n : ℕ}
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â) (a b : Fin d → ℝ) :
    MeasurableSet {𝒟 : Sample d n | (Â 𝒟 ∩ Set.Ico a b).Nonempty} := by
  classical
  have h_ico : Set.Ico a b =
      ⋃ (j : Fin d) (k : ℕ), Set.Icc a (Function.update b j (b j - 1 / ((k : ℝ) + 1))) := by
    ext x; simp only [Set.mem_Ico, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨hax, hxb⟩
      obtain ⟨hxb_le, j, hlt_j⟩ := Pi.lt_def.mp hxb
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_j)
      refine ⟨j, k, hax, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hij]; exact hxb_le i
    · rintro ⟨j, k, hax, hxb⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine ⟨hax, Pi.lt_def.mpr ⟨fun i ↦ ?_, j, ?_⟩⟩
      · by_cases hij : i = j
        · subst hij; have hj := hxb i; rw [Function.update_self] at hj; linarith
        · have hi := hxb i; rwa [Function.update_of_ne hij] at hi
      · have hj := hxb j; rw [Function.update_self] at hj; linarith
  have heq : {𝒟 : Sample d n | (Â 𝒟 ∩ Set.Ico a b).Nonempty} =
      ⋃ (j : Fin d) (k : ℕ),
        {𝒟 : Sample d n |
          (Â 𝒟 ∩ Set.Icc a (Function.update b j (b j - 1 / ((k : ℝ) + 1)))).Nonempty} := by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion, h_ico]
    exact ⟨fun ⟨x, hxA, j, k, hxI⟩ ↦ ⟨j, k, x, hxA, hxI⟩,
      fun ⟨j, k, x, hxA, hxI⟩ ↦ ⟨x, hxA, j, k, hxI⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ hÂ.2.2 _ isCompact_Icc

lemma measurableSet_inter_pi_Ico_nonempty_of_isBorelSelectionRule {d n : ℕ}
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â) (a b : Fin d → ℝ) :
    MeasurableSet {𝒟 : Sample d n |
      (Â 𝒟 ∩ Set.pi Set.univ (fun j : Fin d ↦ Set.Ico (a j) (b j))).Nonempty} := by
  have h_box : Set.pi Set.univ (fun j : Fin d ↦ Set.Ico (a j) (b j)) =
      ⋃ k : ℕ, Set.Icc a (fun j : Fin d ↦ b j - 1 / ((k : ℝ) + 1)) := by
    ext x; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left, Set.mem_iUnion,
      Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      choose k hk using fun j : Fin d ↦ exists_nat_one_div_lt (sub_pos.mpr (hx j).2)
      let K := Finset.univ.sup k
      refine ⟨K, fun j ↦ (hx j).1, fun j ↦ ?_⟩
      have hK : (k j : ℝ) + 1 ≤ (K : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 1
      have hdiv : 1 / ((K : ℝ) + 1) ≤ 1 / ((k j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hK
      linarith [hk j]
    · rintro ⟨k, hax, hxb⟩ j
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨hax j, by linarith [hxb j]⟩
  have heq : {𝒟 : Sample d n |
      (Â 𝒟 ∩ Set.pi Set.univ (fun j : Fin d ↦ Set.Ico (a j) (b j))).Nonempty} =
      ⋃ k : ℕ,
        {𝒟 : Sample d n | (Â 𝒟 ∩ Set.Icc a (fun j ↦ b j - 1 / ((k : ℝ) + 1))).Nonempty} := by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion, h_box]
    exact ⟨fun ⟨x, hxA, k, hxI⟩ ↦ ⟨k, x, hxA, hxI⟩,
      fun ⟨k, x, hxA, hxI⟩ ↦ ⟨x, hxA, k, hxI⟩⟩
  rw [heq]; exact MeasurableSet.iUnion fun k ↦ hÂ.2.2 _ isCompact_Icc

/-- Family `\hat{\mathcal{A}}_n(\tau, \alpha, \mathcal{P})` of Borel selection rules with
uniform Type I error at most `\alpha` across `\mathcal{P}`. -/
def typeIControlSets {d : ℕ} (n : ℕ) (τ α : ℝ) (Fam : Set (CovariateResponseLaw d)) :
    Set (Sample d n → Set (Fin d → ℝ)) :=
  {Â | IsBorelSelectionRule Â ∧
    ∀ P ∈ Fam, 1 - α ≤ (P.sampleMeasure n).real {𝒟 | Â 𝒟 ⊆ superLevelSet τ P.regFun}}

lemma typeIControlSets_def {d : ℕ} (n : ℕ) (τ α : ℝ) (Fam : Set (CovariateResponseLaw d)) :
    typeIControlSets n τ α Fam =
      {Â | IsBorelSelectionRule Â ∧
        ∀ P ∈ Fam, 1 - α ≤ (P.sampleMeasure n).real {𝒟 | Â 𝒟 ⊆ superLevelSet τ P.regFun}} := by
  rfl

@[simp]
lemma mem_typeIControlSets_iff {d n : ℕ} {τ α : ℝ} {Fam : Set (CovariateResponseLaw d)}
    {Â : Sample d n → Set (Fin d → ℝ)} :
    Â ∈ typeIControlSets n τ α Fam ↔
      IsBorelSelectionRule Â ∧
        ∀ P ∈ Fam, 1 - α ≤ (P.sampleMeasure n).real {𝒟 | Â 𝒟 ⊆ superLevelSet τ P.regFun} := by
  rfl

lemma typeIControlSets_antitone {d n : ℕ} (τ α : ℝ) {Fam₁ Fam₂ : Set (CovariateResponseLaw d)}
    (hsub : Fam₁ ⊆ Fam₂) : typeIControlSets n τ α Fam₂ ⊆ typeIControlSets n τ α Fam₁ :=
  fun _ ⟨hB, hP⟩ ↦ ⟨hB, fun P hP₁ ↦ hP P (hsub hP₁)⟩

/-- Subfamily `\hat{\mathcal{A}}^{\mathrm{U}}_{n, m}(\tau, \alpha, \mathcal{P})` of Type-I
controlled selection rules generated almost surely as upper hulls of `m`-subsamples. -/
def upperHullControlSets {d : ℕ} (n m : ℕ) (hm : m ≤ n) (τ α : ℝ)
    (Fam : Set (CovariateResponseLaw d)) : Set (Sample d n → Set (Fin d → ℝ)) :=
  {Â ∈ typeIControlSets n τ α Fam |
    ∀ P ∈ Fam, ∀ᵐ 𝒟 ∂(P.sampleMeasure n),
      ∃ S : Finset (Fin m), Â 𝒟 = {x : Fin d → ℝ | ∃ i ∈ S, (𝒟 (Fin.castLE hm i)).1 ≤ x}}

lemma upperHullControlSets_def {d : ℕ} (n m : ℕ) (hm : m ≤ n) (τ α : ℝ)
    (Fam : Set (CovariateResponseLaw d)) :
    upperHullControlSets n m hm τ α Fam =
      {Â ∈ typeIControlSets n τ α Fam |
        ∀ P ∈ Fam, ∀ᵐ 𝒟 ∂(P.sampleMeasure n),
          ∃ S : Finset (Fin m),
            Â 𝒟 = {x : Fin d → ℝ | ∃ i ∈ S, (𝒟 (Fin.castLE hm i)).1 ≤ x}} := by rfl

@[simp]
lemma mem_upperHullControlSets_iff {d n m : ℕ} {hm : m ≤ n} {τ α : ℝ}
    {Fam : Set (CovariateResponseLaw d)} {Â : Sample d n → Set (Fin d → ℝ)} :
    Â ∈ upperHullControlSets n m hm τ α Fam ↔
      Â ∈ typeIControlSets n τ α Fam ∧
        ∀ P ∈ Fam, ∀ᵐ 𝒟 ∂(P.sampleMeasure n),
          ∃ S : Finset (Fin m),
            Â 𝒟 = {x : Fin d → ℝ | ∃ i ∈ S, (𝒟 (Fin.castLE hm i)).1 ≤ x} := by rfl

lemma upperHullControlSets_subset_typeIControlSets {d n m : ℕ} (hm : m ≤ n) (τ α : ℝ)
    (Fam : Set (CovariateResponseLaw d)) :
    upperHullControlSets n m hm τ α Fam ⊆ typeIControlSets n τ α Fam := fun _ h ↦ h.1

end Papers.arxiv_2305_04852
