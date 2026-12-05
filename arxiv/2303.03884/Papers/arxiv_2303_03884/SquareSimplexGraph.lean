module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/


public import Papers.arxiv_2303_03884.GibbsGraph

/-!
# Section 3 Graph Realization, Heredity Tensors, and Erratum 2

This module formalizes the two-vertex edgeless graph construction of Section 3 of Z. S. Boxonov,
*On dynamical systems of quadratic stochastic operators constructed for bisexual populations*
(`arXiv:2303.03884`), the heredity tensors `sec3Pf` and `sec3Pm`, their positive Gibbs measure
realization on the three generic parent pairs, the induced QSOBP `sec3V : S¹ × S¹ → S¹ × S¹`,
and Erratum 2 documenting the discrepancy at `(σ₁, σ₄)`.

## Main declarations

- **Graph, cells, and recombination**: `Papers.«arxiv-2303.03884».sec3Graph`,
  `Papers.«arxiv-2303.03884».sec3CellsF`, `Papers.«arxiv-2303.03884».sec3Cell1`,
  `Papers.«arxiv-2303.03884».sec3Cell2`, `Papers.«arxiv-2303.03884».sec3Cell3`,
  `Papers.«arxiv-2303.03884».sec3Cell4`, `Papers.«arxiv-2303.03884».sec3CellsFEquiv`,
  `Papers.«arxiv-2303.03884».sec3CellsMEquiv`, `Papers.«arxiv-2303.03884».sec3CellsF_eq_pair`,
  `Papers.«arxiv-2303.03884».sec3CellsM_eq_pair`,
  `Papers.«arxiv-2303.03884».mem_recombCellsF_sec3Graph_iff`,
  `Papers.«arxiv-2303.03884».mem_recombCellsM_sec3Graph_iff`
- **Erratum 2 witnesses**: `Papers.«arxiv-2303.03884».recombCellsF_sec3Cell1_sec3Cell4`,
  `Papers.«arxiv-2303.03884».recombCellsM_sec3Cell1_sec3Cell4`,
  `Papers.«arxiv-2303.03884».erratum2_recombCells_sec3Cell1_sec3Cell4`,
  `Papers.«arxiv-2303.03884».erratum2_gibbsCoeff_sec3Cell1_sec3Cell4`,
  `Papers.«arxiv-2303.03884».erratum2_gibbsQSOBP_ne_sec3V`
- **Section 3 heredity tensors and operator**: `Papers.«arxiv-2303.03884».sec3Pf`,
  `Papers.«arxiv-2303.03884».sec3Pm`, `Papers.«arxiv-2303.03884».isBisexualCubic_sec3`,
  `Papers.«arxiv-2303.03884».sec3GibbsParamF_mem_Ioo`,
  `Papers.«arxiv-2303.03884».sec3GibbsParamM_mem_Ioo`,
  `Papers.«arxiv-2303.03884».gibbsCoeffF_sec3Graph_eq_sec3Pf_of_ne`,
  `Papers.«arxiv-2303.03884».gibbsCoeffM_sec3Graph_eq_sec3Pm_of_ne`,
  `Papers.«arxiv-2303.03884».exists_gibbsMeasure_sec3`,
  `Papers.«arxiv-2303.03884».sec3V`, `Papers.«arxiv-2303.03884».isBisexualQSO_sec3V`

## Source correspondence

- `main.tex` (`arXiv:2303.03884`, lines 265–332):
  `\ref{exam}`, `\ref{ehc}`, `sec3V`.

## Formalization notes

1. **Erratum 2 (Section 3, `\ref{exam}` and `\ref{ehc}`)**: on `⊥ : SimpleGraph (Fin 2)` with
   female cells `σ₁ = ![0, 0]`, `σ₂ = ![0, 1]` and male cells `σ₃ = ![1, 0]`, `σ₄ = ![1, 1]`,
   the pair `(σ₁, σ₄)` differs at both vertices, so `recombCellsF` and `recombCellsM` at
   `(σ₁, σ₄)` equal `{σ₁, σ₂}` and `{σ₃, σ₄}` (cardinality `2`) rather than singletons
   (`erratum2_recombCells_sec3Cell1_sec3Cell4`), and `gibbsCoeffF`/`gibbsCoeffM` take
   weights `(a, 1 - a)` and `(b, 1 - b)` rather than `(1, 0)` and `(0, 1)` from `\ref{ehc}`
   (`erratum2_gibbsCoeff_sec3Cell1_sec3Cell4`, `erratum2_gibbsQSOBP_ne_sec3V`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Convexity Dynamics Function Set SimpleGraph

/-! ### Section 3 Graph, Cells, Recombination, and Erratum 2 -/

section Sec3GraphAndErratum2

/-- The edgeless two-vertex interaction graph on `Fin 2`. -/
def sec3Graph : SimpleGraph (Fin 2) :=
  ⊥

/-- Definitional unfolding of `Dynamics.sec3Graph`. -/
theorem sec3Graph_def : sec3Graph = (⊥ : SimpleGraph (Fin 2)) :=
  rfl

/-- The female cell set `F = {![0, 0], ![0, 1]}` inside `Fin 2 → Fin 2`. -/
def sec3CellsF : Finset (Fin 2 → Fin 2) :=
  Finset.univ.filter fun σ ↦ σ 0 = 0

/-- Definitional unfolding of `Dynamics.sec3CellsF`. -/
theorem sec3CellsF_def :
    sec3CellsF = Finset.univ.filter fun σ : Fin 2 → Fin 2 ↦ σ 0 = 0 :=
  rfl

/-- Membership characterization for `Dynamics.sec3CellsF`. -/
@[simp, grind =]
theorem mem_sec3CellsF_iff (σ : Fin 2 → Fin 2) : σ ∈ sec3CellsF ↔ σ 0 = 0 := by
  simp [sec3CellsF]

/-- Membership characterization for the male complement `Dynamics.sec3CellsFᶜ`. -/
@[grind =]
theorem mem_sec3CellsF_compl_iff (σ : Fin 2 → Fin 2) : σ ∈ sec3CellsFᶜ ↔ σ 0 = 1 := by
  rw [Finset.mem_compl, mem_sec3CellsF_iff]
  have h : (σ 0).val < 2 := (σ 0).isLt
  constructor
  · intro hne
    exact Fin.ext (by
      have h0 : (σ 0).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      omega)
  · intro h1 h0
    rw [h1] at h0
    exact absurd h0 (by decide)

/-- The first female cell `σ₁ = ![0, 0]` in `↥sec3CellsF`. -/
def sec3Cell1 : ↥sec3CellsF :=
  ⟨![0, 0], (mem_sec3CellsF_iff _).mpr rfl⟩

/-- The second female cell `σ₂ = ![0, 1]` in `↥sec3CellsF`. -/
def sec3Cell2 : ↥sec3CellsF :=
  ⟨![0, 1], (mem_sec3CellsF_iff _).mpr rfl⟩

/-- The first male cell `σ₃ = ![1, 0]` in `↥sec3CellsFᶜ`. -/
def sec3Cell3 : ↥sec3CellsFᶜ :=
  ⟨![1, 0], (mem_sec3CellsF_compl_iff _).mpr rfl⟩

/-- The second male cell `σ₄ = ![1, 1]` in `↥sec3CellsFᶜ`. -/
def sec3Cell4 : ↥sec3CellsFᶜ :=
  ⟨![1, 1], (mem_sec3CellsF_compl_iff _).mpr rfl⟩

/-- Underlying configuration of `Dynamics.sec3Cell1`. -/
@[simp]
theorem sec3Cell1_val : sec3Cell1.1 = ![0, 0] :=
  rfl

/-- Underlying configuration of `Dynamics.sec3Cell2`. -/
@[simp]
theorem sec3Cell2_val : sec3Cell2.1 = ![0, 1] :=
  rfl

/-- Underlying configuration of `Dynamics.sec3Cell3`. -/
@[simp]
theorem sec3Cell3_val : sec3Cell3.1 = ![1, 0] :=
  rfl

/-- Underlying configuration of `Dynamics.sec3Cell4`. -/
@[simp]
theorem sec3Cell4_val : sec3Cell4.1 = ![1, 1] :=
  rfl

/-- `Dynamics.sec3Cell1` and `Dynamics.sec3Cell2` are distinct. -/
theorem sec3Cell1_ne_sec3Cell2 : sec3Cell1 ≠ sec3Cell2 := by
  intro h
  have h1 := congr_arg (fun σ : ↥sec3CellsF ↦ σ.1 1) h
  norm_num [sec3Cell1, sec3Cell2] at h1

/-- `Dynamics.sec3Cell3` and `Dynamics.sec3Cell4` are distinct. -/
theorem sec3Cell3_ne_sec3Cell4 : sec3Cell3 ≠ sec3Cell4 := by
  intro h
  have h1 := congr_arg (fun σ : ↥sec3CellsFᶜ ↦ σ.1 1) h
  norm_num [sec3Cell3, sec3Cell4] at h1

private lemma finTwo_fun_eq_of_vals {σ : Fin 2 → Fin 2} (a b : Fin 2)
    (h0 : σ 0 = a) (h1 : σ 1 = b) : σ = ![a, b] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma finTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Equivalence between `↥sec3CellsF` and `Fin 2`, sending `σ₁` to `0` and `σ₂` to `1`. -/
def sec3CellsFEquiv : ↥sec3CellsF ≃ Fin 2 where
  toFun σ := σ.1 1
  invFun i := ⟨![0, i], (mem_sec3CellsF_iff _).mpr rfl⟩
  left_inv σ := by
    apply Subtype.ext
    exact (finTwo_fun_eq_of_vals 0 (σ.1 1) ((mem_sec3CellsF_iff _).mp σ.2) rfl).symm
  right_inv i := rfl

/-- Forward evaluation of `Dynamics.sec3CellsFEquiv`. -/
@[simp]
theorem sec3CellsFEquiv_apply (σ : ↥sec3CellsF) : sec3CellsFEquiv σ = σ.1 1 :=
  rfl

/-- Inverse evaluation of `Dynamics.sec3CellsFEquiv`. -/
@[simp]
theorem sec3CellsFEquiv_symm_apply_val (i : Fin 2) : (sec3CellsFEquiv.symm i).1 = ![0, i] :=
  rfl

/-- `sec3CellsFEquiv.symm 0` equals `sec3Cell1`. -/
theorem sec3CellsFEquiv_symm_zero : sec3CellsFEquiv.symm 0 = sec3Cell1 :=
  rfl

/-- `sec3CellsFEquiv.symm 1` equals `sec3Cell2`. -/
theorem sec3CellsFEquiv_symm_one : sec3CellsFEquiv.symm 1 = sec3Cell2 :=
  rfl

/-- Equivalence between `↥sec3CellsFᶜ` and `Fin 2`, sending `σ₃` to `0` and `σ₄` to `1`. -/
def sec3CellsMEquiv : ↥sec3CellsFᶜ ≃ Fin 2 where
  toFun σ := σ.1 1
  invFun i := ⟨![1, i], (mem_sec3CellsF_compl_iff _).mpr rfl⟩
  left_inv σ := by
    apply Subtype.ext
    exact (finTwo_fun_eq_of_vals 1 (σ.1 1) ((mem_sec3CellsF_compl_iff _).mp σ.2) rfl).symm
  right_inv i := rfl

/-- Forward evaluation of `Dynamics.sec3CellsMEquiv`. -/
@[simp]
theorem sec3CellsMEquiv_apply (σ : ↥sec3CellsFᶜ) : sec3CellsMEquiv σ = σ.1 1 :=
  rfl

/-- Inverse evaluation of `Dynamics.sec3CellsMEquiv`. -/
@[simp]
theorem sec3CellsMEquiv_symm_apply_val (i : Fin 2) : (sec3CellsMEquiv.symm i).1 = ![1, i] :=
  rfl

/-- `sec3CellsMEquiv.symm 0` equals `sec3Cell3`. -/
theorem sec3CellsMEquiv_symm_zero : sec3CellsMEquiv.symm 0 = sec3Cell3 :=
  rfl

/-- `sec3CellsMEquiv.symm 1` equals `sec3Cell4`. -/
theorem sec3CellsMEquiv_symm_one : sec3CellsMEquiv.symm 1 = sec3Cell4 :=
  rfl

/-- Every element of `↥sec3CellsF` is either `sec3Cell1` or `sec3Cell2`. -/
theorem sec3CellsF_eq_pair (σ : ↥sec3CellsF) : σ = sec3Cell1 ∨ σ = sec3Cell2 := by
  have h : (σ.1 1).val < 2 := (σ.1 1).isLt
  have h0 : σ.1 0 = 0 := (mem_sec3CellsF_iff _).mp σ.2
  by_cases h1 : σ.1 1 = 0
  · left; exact Subtype.ext (finTwo_fun_eq_of_vals 0 0 h0 h1)
  · right
    have hv : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    exact Subtype.ext (finTwo_fun_eq_of_vals 0 1 h0 (Fin.ext (by omega)))

/-- Every element of `↥sec3CellsFᶜ` is either `sec3Cell3` or `sec3Cell4`. -/
theorem sec3CellsM_eq_pair (σ : ↥sec3CellsFᶜ) : σ = sec3Cell3 ∨ σ = sec3Cell4 := by
  have h : (σ.1 1).val < 2 := (σ.1 1).isLt
  have h0 : σ.1 0 = 1 := (mem_sec3CellsF_compl_iff _).mp σ.2
  by_cases h1 : σ.1 1 = 0
  · left; exact Subtype.ext (finTwo_fun_eq_of_vals 1 0 h0 h1)
  · right
    have hv : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    exact Subtype.ext (finTwo_fun_eq_of_vals 1 1 h0 (Fin.ext (by omega)))

private lemma sec3Graph_connectedComponentMk_eq_iff (v w : Fin 2) :
    sec3Graph.connectedComponentMk v = sec3Graph.connectedComponentMk w ↔ v = w := by
  rw [SimpleGraph.ConnectedComponent.eq, sec3Graph_def]
  exact SimpleGraph.reachable_bot

/-- On the edgeless graph `sec3Graph`, a female cell `σ` lies in `recombCellsF` iff at each
vertex `v : Fin 2` it matches either `σ₁` or `σ₂`. -/
theorem mem_recombCellsF_sec3Graph_iff (σ₁ σ : ↥sec3CellsF) (σ₂ : ↥sec3CellsFᶜ) :
    σ ∈ recombCellsF sec3Graph sec3CellsF σ₁ σ₂ ↔
      ∀ v : Fin 2, σ.1 v = σ₁.1 v ∨ σ.1 v = σ₂.1 v := by
  rw [mem_recombCellsF, SimpleGraph.ConnectedComponent.forall]
  constructor
  · intro h v
    rcases h v with h1 | h2
    · left; exact h1 v rfl
    · right; exact h2 v rfl
  · intro h w
    rcases h w with h1 | h2
    · left; intro v hv
      have hvw : v = w := (sec3Graph_connectedComponentMk_eq_iff v w).mp hv
      simpa [hvw] using h1
    · right; intro v hv
      have hvw : v = w := (sec3Graph_connectedComponentMk_eq_iff v w).mp hv
      simpa [hvw] using h2

/-- On the edgeless graph `sec3Graph`, a male cell `σ` lies in `recombCellsM` iff at each
vertex `v : Fin 2` it matches either `σ₁` or `σ₂`. -/
theorem mem_recombCellsM_sec3Graph_iff (σ₁ : ↥sec3CellsF) (σ₂ σ : ↥sec3CellsFᶜ) :
    σ ∈ recombCellsM sec3Graph sec3CellsF σ₁ σ₂ ↔
      ∀ v : Fin 2, σ.1 v = σ₁.1 v ∨ σ.1 v = σ₂.1 v := by
  rw [mem_recombCellsM, SimpleGraph.ConnectedComponent.forall]
  constructor
  · intro h v
    rcases h v with h1 | h2
    · left; exact h1 v rfl
    · right; exact h2 v rfl
  · intro h w
    rcases h w with h1 | h2
    · left; intro v hv
      have hvw : v = w := (sec3Graph_connectedComponentMk_eq_iff v w).mp hv
      simpa [hvw] using h1
    · right; intro v hv
      have hvw : v = w := (sec3Graph_connectedComponentMk_eq_iff v w).mp hv
      simpa [hvw] using h2

/-- At `(σ₁, σ₃)`, the female recombination set on `sec3Graph` is `{σ₁}`. -/
theorem recombCellsF_sec3Cell1_sec3Cell3 :
    recombCellsF sec3Graph sec3CellsF sec3Cell1 sec3Cell3 = {sec3Cell1} := by
  ext σ
  rw [mem_recombCellsF_sec3Graph_iff, Finset.mem_singleton]
  constructor
  · intro h
    rcases sec3CellsF_eq_pair σ with rfl | rfl
    · rfl
    · have h1 := h 1
      norm_num [sec3Cell1, sec3Cell2, sec3Cell3] at h1
  · rintro rfl v
    left; rfl

/-- At `(σ₁, σ₃)`, the male recombination set on `sec3Graph` is `{σ₃}`. -/
theorem recombCellsM_sec3Cell1_sec3Cell3 :
    recombCellsM sec3Graph sec3CellsF sec3Cell1 sec3Cell3 = {sec3Cell3} := by
  ext σ
  rw [mem_recombCellsM_sec3Graph_iff, Finset.mem_singleton]
  constructor
  · intro h
    rcases sec3CellsM_eq_pair σ with rfl | rfl
    · rfl
    · have h1 := h 1
      norm_num [sec3Cell1, sec3Cell3, sec3Cell4] at h1
  · rintro rfl v
    right; rfl

/-- At `(σ₂, σ₃)`, the female recombination set on `sec3Graph` is `{σ₁, σ₂}`. -/
theorem recombCellsF_sec3Cell2_sec3Cell3 :
    recombCellsF sec3Graph sec3CellsF sec3Cell2 sec3Cell3 = {sec3Cell1, sec3Cell2} := by
  ext σ
  rw [mem_recombCellsF_sec3Graph_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    exact sec3CellsF_eq_pair σ
  · intro h v
    rcases h with rfl | rfl
    · fin_cases v <;> simp [sec3Cell1, sec3Cell2, sec3Cell3]
    · left; rfl

/-- At `(σ₂, σ₃)`, the male recombination set on `sec3Graph` is `{σ₃, σ₄}`. -/
theorem recombCellsM_sec3Cell2_sec3Cell3 :
    recombCellsM sec3Graph sec3CellsF sec3Cell2 sec3Cell3 = {sec3Cell3, sec3Cell4} := by
  ext σ
  rw [mem_recombCellsM_sec3Graph_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    exact sec3CellsM_eq_pair σ
  · intro h v
    rcases h with rfl | rfl
    · right; rfl
    · fin_cases v <;> simp [sec3Cell2, sec3Cell3, sec3Cell4]

/-- At `(σ₂, σ₄)`, the female recombination set on `sec3Graph` is `{σ₂}`. -/
theorem recombCellsF_sec3Cell2_sec3Cell4 :
    recombCellsF sec3Graph sec3CellsF sec3Cell2 sec3Cell4 = {sec3Cell2} := by
  ext σ
  rw [mem_recombCellsF_sec3Graph_iff, Finset.mem_singleton]
  constructor
  · intro h
    rcases sec3CellsF_eq_pair σ with rfl | rfl
    · have h1 := h 1
      norm_num [sec3Cell1, sec3Cell2, sec3Cell4] at h1
    · rfl
  · rintro rfl v
    left; rfl

/-- At `(σ₂, σ₄)`, the male recombination set on `sec3Graph` is `{σ₄}`. -/
theorem recombCellsM_sec3Cell2_sec3Cell4 :
    recombCellsM sec3Graph sec3CellsF sec3Cell2 sec3Cell4 = {sec3Cell4} := by
  ext σ
  rw [mem_recombCellsM_sec3Graph_iff, Finset.mem_singleton]
  constructor
  · intro h
    rcases sec3CellsM_eq_pair σ with rfl | rfl
    · have h1 := h 1
      norm_num [sec3Cell2, sec3Cell3, sec3Cell4] at h1
    · rfl
  · rintro rfl v
    right; rfl

/-- At `(σ₁, σ₄)`, the female recombination set on `sec3Graph` is `{σ₁, σ₂}` (not `{σ₁}`). -/
theorem recombCellsF_sec3Cell1_sec3Cell4 :
    recombCellsF sec3Graph sec3CellsF sec3Cell1 sec3Cell4 = {sec3Cell1, sec3Cell2} := by
  ext σ
  rw [mem_recombCellsF_sec3Graph_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    exact sec3CellsF_eq_pair σ
  · intro h v
    rcases h with rfl | rfl
    · left; rfl
    · fin_cases v <;> simp [sec3Cell1, sec3Cell2, sec3Cell4]

/-- At `(σ₁, σ₄)`, the male recombination set on `sec3Graph` is `{σ₃, σ₄}` (not `{σ₄}`). -/
theorem recombCellsM_sec3Cell1_sec3Cell4 :
    recombCellsM sec3Graph sec3CellsF sec3Cell1 sec3Cell4 = {sec3Cell3, sec3Cell4} := by
  ext σ
  rw [mem_recombCellsM_sec3Graph_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    exact sec3CellsM_eq_pair σ
  · intro h v
    rcases h with rfl | rfl
    · fin_cases v <;> simp [sec3Cell1, sec3Cell3, sec3Cell4]
    · right; rfl

/-- **Erratum 2 witness (recombination sets)**: at `(σ₁, σ₄) = (![0, 0], ![1, 1])`, both
vertices of `sec3Graph = ⊥` differ, so `recombCellsF sec3Graph sec3CellsF sec3Cell1 sec3Cell4`
has cardinality `2` and contains `sec3Cell2`, and `recombCellsM` has cardinality `2` and contains
`sec3Cell3`. -/
theorem erratum2_recombCells_sec3Cell1_sec3Cell4 :
    (recombCellsF sec3Graph sec3CellsF sec3Cell1 sec3Cell4).card = 2 ∧
      sec3Cell2 ∈ recombCellsF sec3Graph sec3CellsF sec3Cell1 sec3Cell4 ∧
      (recombCellsM sec3Graph sec3CellsF sec3Cell1 sec3Cell4).card = 2 ∧
      sec3Cell3 ∈ recombCellsM sec3Graph sec3CellsF sec3Cell1 sec3Cell4 := by
  rw [recombCellsF_sec3Cell1_sec3Cell4, recombCellsM_sec3Cell1_sec3Cell4]
  refine ⟨?_, by simp, ?_, by simp⟩
  · exact Finset.card_pair sec3Cell1_ne_sec3Cell2
  · exact Finset.card_pair sec3Cell3_ne_sec3Cell4

end Sec3GraphAndErratum2

/-! ### Explicit Section 3 Heredity Tensors, Gibbs Realization, `V`, and `W` -/

section Sec3Operators

/-- Explicit female heredity coefficients `p^f_{ij, k}` on `Fin 2`. -/
def sec3Pf (a : ℝ) (i j k : Fin 2) : ℝ :=
  if i = 1 ∧ j = 0 then (if k = 0 then a else 1 - a)
  else if k = i then 1 else 0

/-- Definitional unfolding of `Dynamics.sec3Pf`. -/
theorem sec3Pf_def (a : ℝ) (i j k : Fin 2) :
    sec3Pf a i j k =
      if i = 1 ∧ j = 0 then (if k = 0 then a else 1 - a) else if k = i then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Dynamics.sec3Pf`. -/
@[simp, grind =]
theorem sec3Pf_apply (a : ℝ) (i j k : Fin 2) :
    sec3Pf a i j k =
      if i = 1 ∧ j = 0 then (if k = 0 then a else 1 - a) else if k = i then 1 else 0 :=
  rfl

/-- Explicit male heredity coefficients `p^m_{ij, l}` on `Fin 2`. -/
def sec3Pm (b : ℝ) (i j l : Fin 2) : ℝ :=
  if i = 1 ∧ j = 0 then (if l = 0 then b else 1 - b)
  else if l = j then 1 else 0

/-- Definitional unfolding of `Dynamics.sec3Pm`. -/
theorem sec3Pm_def (b : ℝ) (i j l : Fin 2) :
    sec3Pm b i j l =
      if i = 1 ∧ j = 0 then (if l = 0 then b else 1 - b) else if l = j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Dynamics.sec3Pm`. -/
@[simp, grind =]
theorem sec3Pm_apply (b : ℝ) (i j l : Fin 2) :
    sec3Pm b i j l =
      if i = 1 ∧ j = 0 then (if l = 0 then b else 1 - b) else if l = j then 1 else 0 :=
  rfl

/-- `(sec3Pf a, sec3Pm b)` is bisexual cubic stochastic iff `a ∈ [0, 1]` and `b ∈ [0, 1]`. -/
theorem isBisexualCubic_sec3_iff {a b : ℝ} :
    IsBisexualCubic (sec3Pf a) (sec3Pm b) ↔ a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 := by
  rw [isBisexualCubic_iff]
  constructor
  · rintro ⟨⟨hpf, _⟩, ⟨hpm, _⟩⟩
    have ha0 : 0 ≤ a := by simpa [sec3Pf] using hpf 1 0 0
    have ha1 : a ≤ 1 := by
      have h := hpf 1 0 1
      simp only [sec3Pf] at h
      norm_num at h
      linarith
    have hb0 : 0 ≤ b := by simpa [sec3Pm] using hpm 1 0 0
    have hb1 : b ≤ 1 := by
      have h := hpm 1 0 1
      simp only [sec3Pm] at h
      norm_num at h
      linarith
    exact ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    refine ⟨⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩, ⟨fun i j l ↦ ?_, fun i j ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sec3Pf] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, sec3Pf]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [sec3Pm] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, sec3Pm]

/-- `(sec3Pf a, sec3Pm b)` is bisexual cubic stochastic whenever `a, b ∈ [0, 1]`. -/
theorem isBisexualCubic_sec3 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsBisexualCubic (sec3Pf a) (sec3Pm b) :=
  isBisexualCubic_sec3_iff.mpr ⟨ha, hb⟩

/-- For any positive Gibbs measure `μF` on `↥sec3CellsF`, `a = μF σ₁ / (μF σ₁ + μF σ₂)` lies in
`(0, 1)`. -/
theorem sec3GibbsParamF_mem_Ioo (μF : StdSimplex ℝ ↥sec3CellsF) (hμF : ∀ σ, 0 < μF.weights σ) :
    μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 < μF.weights sec3Cell1 := hμF sec3Cell1
  have h2 : 0 < μF.weights sec3Cell2 := hμF sec3Cell2
  exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).mpr (lt_add_of_pos_right _ h2)⟩

/-- For any positive Gibbs measure `μM` on `↥sec3CellsFᶜ`, `b = μM σ₃ / (μM σ₃ + μM σ₄)` lies in
`(0, 1)`. -/
theorem sec3GibbsParamM_mem_Ioo (μM : StdSimplex ℝ ↥sec3CellsFᶜ) (hμM : ∀ σ, 0 < μM.weights σ) :
    μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4) ∈ Ioo (0 : ℝ) 1 := by
  have h3 : 0 < μM.weights sec3Cell3 := hμM sec3Cell3
  have h4 : 0 < μM.weights sec3Cell4 := hμM sec3Cell4
  exact ⟨div_pos h3 (add_pos h3 h4), (div_lt_one (add_pos h3 h4)).mpr (lt_add_of_pos_right _ h4)⟩

/-- On the three parent pairs other than `(σ₁, σ₄)`, `gibbsCoeffF` for `sec3Graph` agrees with
`sec3Pf a` where `a = μF σ₁ / (μF σ₁ + μF σ₂)`. -/
theorem gibbsCoeffF_sec3Graph_eq_sec3Pf_of_ne (μF : StdSimplex ℝ ↥sec3CellsF)
    (hμF : ∀ σ, 0 < μF.weights σ) {i j : Fin 2} (hij : ¬ (i = 0 ∧ j = 1)) (k : Fin 2) :
    gibbsCoeffF sec3Graph sec3CellsF μF (sec3CellsFEquiv.symm i) (sec3CellsMEquiv.symm j)
        (sec3CellsFEquiv.symm k) =
      sec3Pf (μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2)) i j k := by
  have h1pos : 0 < μF.weights sec3Cell1 := hμF sec3Cell1
  have h2pos : 0 < μF.weights sec3Cell2 := hμF sec3Cell2
  have hsum_pos : μF.weights sec3Cell1 + μF.weights sec3Cell2 ≠ 0 := (add_pos h1pos h2pos).ne'
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · have hrc := recombCellsF_sec3Cell1_sec3Cell3
    have hwt : recombWeightF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell3 =
        μF.weights sec3Cell1 := by
      rw [recombWeightF_def, hrc, Finset.sum_singleton]
    rw [sec3CellsFEquiv_symm_zero, sec3CellsMEquiv_symm_zero]
    rcases finTwo_cases k with rfl | rfl
    · rw [sec3CellsFEquiv_symm_zero,
        gibbsCoeffF_of_mem (mem_recombCellsF_self ..), hwt, div_self h1pos.ne']
      simp [sec3Pf]
    · rw [sec3CellsFEquiv_symm_one,
        gibbsCoeffF_of_notMem (by
          rw [hrc, Finset.mem_singleton]
          exact sec3Cell1_ne_sec3Cell2.symm)]
      simp [sec3Pf]
  · exact (hij ⟨rfl, rfl⟩).elim
  · have hrc := recombCellsF_sec3Cell2_sec3Cell3
    have hwt : recombWeightF sec3Graph sec3CellsF μF sec3Cell2 sec3Cell3 =
        μF.weights sec3Cell1 + μF.weights sec3Cell2 := by
      rw [recombWeightF_def, hrc, Finset.sum_pair sec3Cell1_ne_sec3Cell2]
    rw [sec3CellsFEquiv_symm_one, sec3CellsMEquiv_symm_zero]
    rcases finTwo_cases k with rfl | rfl
    · rw [sec3CellsFEquiv_symm_zero,
        gibbsCoeffF_of_mem (by rw [hrc]; simp), hwt]
      simp [sec3Pf]
    · rw [sec3CellsFEquiv_symm_one,
        gibbsCoeffF_of_mem (mem_recombCellsF_self ..), hwt]
      simp only [sec3Pf, and_self, ↓reduceIte, Fin.isValue, one_ne_zero]
      field_simp [hsum_pos]
      ring
  · have hrc := recombCellsF_sec3Cell2_sec3Cell4
    have hwt : recombWeightF sec3Graph sec3CellsF μF sec3Cell2 sec3Cell4 =
        μF.weights sec3Cell2 := by
      rw [recombWeightF_def, hrc, Finset.sum_singleton]
    rw [sec3CellsFEquiv_symm_one, sec3CellsMEquiv_symm_one]
    rcases finTwo_cases k with rfl | rfl
    · rw [sec3CellsFEquiv_symm_zero,
        gibbsCoeffF_of_notMem (by rw [hrc, Finset.mem_singleton]; exact sec3Cell1_ne_sec3Cell2)]
      simp [sec3Pf]
    · rw [sec3CellsFEquiv_symm_one,
        gibbsCoeffF_of_mem (mem_recombCellsF_self ..), hwt, div_self h2pos.ne']
      simp [sec3Pf]

/-- On the three parent pairs other than `(σ₁, σ₄)`, `gibbsCoeffM` for `sec3Graph` agrees with
`sec3Pm b` where `b = μM σ₃ / (μM σ₃ + μM σ₄)`. -/
theorem gibbsCoeffM_sec3Graph_eq_sec3Pm_of_ne (μM : StdSimplex ℝ ↥sec3CellsFᶜ)
    (hμM : ∀ σ, 0 < μM.weights σ) {i j : Fin 2} (hij : ¬ (i = 0 ∧ j = 1)) (l : Fin 2) :
    gibbsCoeffM sec3Graph sec3CellsF μM (sec3CellsFEquiv.symm i) (sec3CellsMEquiv.symm j)
        (sec3CellsMEquiv.symm l) =
      sec3Pm (μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4)) i j l := by
  have h3pos : 0 < μM.weights sec3Cell3 := hμM sec3Cell3
  have h4pos : 0 < μM.weights sec3Cell4 := hμM sec3Cell4
  have hsum_pos : μM.weights sec3Cell3 + μM.weights sec3Cell4 ≠ 0 := (add_pos h3pos h4pos).ne'
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · have hrc := recombCellsM_sec3Cell1_sec3Cell3
    have hwt : recombWeightM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell3 =
        μM.weights sec3Cell3 := by
      rw [recombWeightM_def, hrc, Finset.sum_singleton]
    rw [sec3CellsFEquiv_symm_zero, sec3CellsMEquiv_symm_zero]
    rcases finTwo_cases l with rfl | rfl
    · rw [sec3CellsMEquiv_symm_zero,
        gibbsCoeffM_of_mem (mem_recombCellsM_self ..), hwt, div_self h3pos.ne']
      simp [sec3Pm]
    · rw [sec3CellsMEquiv_symm_one,
        gibbsCoeffM_of_notMem (by
          rw [hrc, Finset.mem_singleton]
          exact sec3Cell3_ne_sec3Cell4.symm)]
      simp [sec3Pm]
  · exact (hij ⟨rfl, rfl⟩).elim
  · have hrc := recombCellsM_sec3Cell2_sec3Cell3
    have hwt : recombWeightM sec3Graph sec3CellsF μM sec3Cell2 sec3Cell3 =
        μM.weights sec3Cell3 + μM.weights sec3Cell4 := by
      rw [recombWeightM_def, hrc, Finset.sum_pair sec3Cell3_ne_sec3Cell4]
    rw [sec3CellsFEquiv_symm_one, sec3CellsMEquiv_symm_zero]
    rcases finTwo_cases l with rfl | rfl
    · rw [sec3CellsMEquiv_symm_zero,
        gibbsCoeffM_of_mem (mem_recombCellsM_self ..), hwt]
      simp [sec3Pm]
    · rw [sec3CellsMEquiv_symm_one,
        gibbsCoeffM_of_mem (by rw [hrc]; simp), hwt]
      simp only [sec3Pm, and_self, ↓reduceIte, Fin.isValue, one_ne_zero]
      field_simp [hsum_pos]
      ring
  · have hrc := recombCellsM_sec3Cell2_sec3Cell4
    have hwt : recombWeightM sec3Graph sec3CellsF μM sec3Cell2 sec3Cell4 =
        μM.weights sec3Cell4 := by
      rw [recombWeightM_def, hrc, Finset.sum_singleton]
    rw [sec3CellsFEquiv_symm_one, sec3CellsMEquiv_symm_one]
    rcases finTwo_cases l with rfl | rfl
    · rw [sec3CellsMEquiv_symm_zero,
        gibbsCoeffM_of_notMem (by rw [hrc, Finset.mem_singleton]; exact sec3Cell3_ne_sec3Cell4)]
      simp [sec3Pm]
    · rw [sec3CellsMEquiv_symm_one,
        gibbsCoeffM_of_mem (mem_recombCellsM_self ..), hwt, div_self h4pos.ne']
      simp [sec3Pm]

/-- **Erratum 2 witness (heredity coefficients)**: for any positive Gibbs measures `μF`, `μM` with
parameters `a = μF σ₁ / (μF σ₁ + μF σ₂)` and `b = μM σ₃ / (μM σ₃ + μM σ₄)`, the true Gibbs
coefficients at `(σ₁, σ₄)` equal `(a, 1 - a)` and `(b, 1 - b)`, so `gibbsCoeffF` and
`gibbsCoeffM` differ from `sec3Pf a` and `sec3Pm b`. -/
theorem erratum2_gibbsCoeff_sec3Cell1_sec3Cell4 (μF : StdSimplex ℝ ↥sec3CellsF)
    (μM : StdSimplex ℝ ↥sec3CellsFᶜ) (hμF : ∀ σ, 0 < μF.weights σ)
    (hμM : ∀ σ, 0 < μM.weights σ) :
    let a := μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2)
    let b := μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4)
    gibbsCoeffF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 sec3Cell1 = a ∧
      gibbsCoeffF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 sec3Cell1 ≠ sec3Pf a 0 1 0 ∧
      gibbsCoeffF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 sec3Cell2 = 1 - a ∧
      gibbsCoeffM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 sec3Cell3 = b ∧
      gibbsCoeffM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 sec3Cell3 ≠ sec3Pm b 0 1 0 ∧
      gibbsCoeffM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 sec3Cell4 = 1 - b := by
  intro a b
  have ha := sec3GibbsParamF_mem_Ioo μF hμF
  have hb := sec3GibbsParamM_mem_Ioo μM hμM
  have hsumF : μF.weights sec3Cell1 + μF.weights sec3Cell2 ≠ 0 :=
    (add_pos (hμF sec3Cell1) (hμF sec3Cell2)).ne'
  have hsumM : μM.weights sec3Cell3 + μM.weights sec3Cell4 ≠ 0 :=
    (add_pos (hμM sec3Cell3) (hμM sec3Cell4)).ne'
  have hwtF : recombWeightF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 =
      μF.weights sec3Cell1 + μF.weights sec3Cell2 := by
    rw [recombWeightF_def, recombCellsF_sec3Cell1_sec3Cell4, Finset.sum_pair sec3Cell1_ne_sec3Cell2]
  have hwtM : recombWeightM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 =
      μM.weights sec3Cell3 + μM.weights sec3Cell4 := by
    rw [recombWeightM_def, recombCellsM_sec3Cell1_sec3Cell4, Finset.sum_pair sec3Cell3_ne_sec3Cell4]
  have hF1 : gibbsCoeffF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 sec3Cell1 = a := by
    rw [gibbsCoeffF_of_mem (mem_recombCellsF_self ..), hwtF]
  have hF2 : gibbsCoeffF sec3Graph sec3CellsF μF sec3Cell1 sec3Cell4 sec3Cell2 = 1 - a := by
    rw [gibbsCoeffF_of_mem (by rw [recombCellsF_sec3Cell1_sec3Cell4]; simp), hwtF]
    dsimp [a]
    field_simp [hsumF]
    ring
  have hM3 : gibbsCoeffM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 sec3Cell3 = b := by
    rw [gibbsCoeffM_of_mem (by rw [recombCellsM_sec3Cell1_sec3Cell4]; simp), hwtM]
  have hM4 : gibbsCoeffM sec3Graph sec3CellsF μM sec3Cell1 sec3Cell4 sec3Cell4 = 1 - b := by
    rw [gibbsCoeffM_of_mem (mem_recombCellsM_self ..), hwtM]
    dsimp [b]
    field_simp [hsumM]
    ring
  refine ⟨hF1, ?_, hF2, hM3, ?_, hM4⟩
  · rw [hF1]
    simp only [Fin.isValue, sec3Pf_apply, zero_ne_one, one_ne_zero, and_self,
      ↓reduceIte, ne_eq]
    exact ha.2.ne
  · rw [hM3]
    simp only [Fin.isValue, sec3Pm_apply, zero_ne_one, one_ne_zero, and_self,
      ↓reduceIte, ne_eq]
    exact hb.1.ne'

/-- **Positive Gibbs measure realization**: for any parameters `a, b ∈ (0, 1)`, there exist
strictly positive probability measures `μF` on `↥sec3CellsF` and `μM` on `↥sec3CellsFᶜ` realizing
`a = μF σ₁ / (μF σ₁ + μF σ₂)` and `b = μM σ₃ / (μM σ₃ + μM σ₄)`, and matching `(sec3Pf a,
sec3Pm b)` on the three parent pairs other than `(σ₁, σ₄)`. -/
theorem exists_gibbsMeasure_sec3 {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ (μF : StdSimplex ℝ ↥sec3CellsF) (μM : StdSimplex ℝ ↥sec3CellsFᶜ),
      (∀ σ, 0 < μF.weights σ) ∧ (∀ σ, 0 < μM.weights σ) ∧
        a = μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2) ∧
        b = μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4) ∧
        ∀ {i j : Fin 2}, ¬ (i = 0 ∧ j = 1) →
          (∀ k, gibbsCoeffF sec3Graph sec3CellsF μF (sec3CellsFEquiv.symm i)
              (sec3CellsMEquiv.symm j) (sec3CellsFEquiv.symm k) = sec3Pf a i j k) ∧
          (∀ l, gibbsCoeffM sec3Graph sec3CellsF μM (sec3CellsFEquiv.symm i)
              (sec3CellsMEquiv.symm j) (sec3CellsMEquiv.symm l) = sec3Pm b i j l) := by
  let μF : StdSimplex ℝ ↥sec3CellsF :=
    StdSimplex.duple sec3Cell1 sec3Cell2 ha.1.le (sub_nonneg.mpr ha.2.le) (add_sub_cancel _ _)
  let μM : StdSimplex ℝ ↥sec3CellsFᶜ :=
    StdSimplex.duple sec3Cell3 sec3Cell4 hb.1.le (sub_nonneg.mpr hb.2.le) (add_sub_cancel _ _)
  have hμF1 : μF.weights sec3Cell1 = a := by
    simp [μF, sec3Cell1_ne_sec3Cell2]
  have hμF2 : μF.weights sec3Cell2 = 1 - a := by
    simp [μF, sec3Cell1_ne_sec3Cell2.symm]
  have hμM3 : μM.weights sec3Cell3 = b := by
    simp [μM, sec3Cell3_ne_sec3Cell4]
  have hμM4 : μM.weights sec3Cell4 = 1 - b := by
    simp [μM, sec3Cell3_ne_sec3Cell4.symm]
  have hμFpos : ∀ σ, 0 < μF.weights σ := fun σ ↦ by
    rcases sec3CellsF_eq_pair σ with rfl | rfl
    · rw [hμF1]; exact ha.1
    · rw [hμF2]; exact sub_pos.mpr ha.2
  have hμMpos : ∀ σ, 0 < μM.weights σ := fun σ ↦ by
    rcases sec3CellsM_eq_pair σ with rfl | rfl
    · rw [hμM3]; exact hb.1
    · rw [hμM4]; exact sub_pos.mpr hb.2
  have ha_eq : a = μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2) := by
    rw [hμF1, hμF2]
    ring
  have hb_eq : b = μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4) := by
    rw [hμM3, hμM4]
    ring
  refine ⟨μF, μM, hμFpos, hμMpos, ha_eq, hb_eq, fun hij ↦ ⟨fun k ↦ ?_, fun l ↦ ?_⟩⟩
  · rw [gibbsCoeffF_sec3Graph_eq_sec3Pf_of_ne μF hμFpos hij k, ← ha_eq]
  · rw [gibbsCoeffM_sec3Graph_eq_sec3Pm_of_ne μM hμMpos hij l, ← hb_eq]

/-- The explicit bisexual quadratic stochastic operator `V : S¹ × S¹ → S¹ × S¹` defined from the
heredity tensors `(sec3Pf a, sec3Pm b)`. -/
noncomputable def sec3V (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) →
      StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
  (isBisexualCubic_sec3 ha hb).bisexualQuadraticSimplexOp

/-- Definitional unfolding of `Dynamics.sec3V`. -/
theorem sec3V_def (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    sec3V a b ha hb = (isBisexualCubic_sec3 ha hb).bisexualQuadraticSimplexOp :=
  rfl

/-- `Dynamics.sec3V` satisfies `Dynamics.IsBisexualQSO`. -/
theorem isBisexualQSO_sec3V (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsBisexualQSO (sec3V a b ha hb) :=
  (isBisexualCubic_sec3 ha hb).isBisexualQSO

/-- **Erratum 2 witness (operator level)**: on the pure parent pair `(σ₁, σ₄)`, `gibbsQSOBP`
differs from `sec3V` (transferred to `(↥sec3CellsF, ↥sec3CellsFᶜ)`). -/
theorem erratum2_gibbsQSOBP_ne_sec3V (μF : StdSimplex ℝ ↥sec3CellsF)
    (μM : StdSimplex ℝ ↥sec3CellsFᶜ) (hμF : ∀ σ, 0 < μF.weights σ)
    (hμM : ∀ σ, 0 < μM.weights σ) :
    let a := μF.weights sec3Cell1 / (μF.weights sec3Cell1 + μF.weights sec3Cell2)
    let b := μM.weights sec3Cell3 / (μM.weights sec3Cell3 + μM.weights sec3Cell4)
    let ha := Ioo_subset_Icc_self (sec3GibbsParamF_mem_Ioo μF hμF)
    let hb := Ioo_subset_Icc_self (sec3GibbsParamM_mem_Ioo μM hμM)
    (gibbsQSOBP sec3Graph sec3CellsF μF μM hμF hμM
        (StdSimplex.single sec3Cell1, StdSimplex.single sec3Cell4)).1.weights sec3Cell2 ≠
      (sec3V a b ha hb (StdSimplex.single 0, StdSimplex.single 1)).1.weights 1 := by
  intro a b ha hb
  have hP := isBisexualCubic_gibbsCoeff sec3Graph sec3CellsF μF μM hμF hμM
  have hL :
      (gibbsQSOBP sec3Graph sec3CellsF μF μM hμF hμM
          (StdSimplex.single sec3Cell1, StdSimplex.single sec3Cell4)).1.weights sec3Cell2 =
        1 - a := by
    change (hP.bisexualQuadraticSimplexOp
      (StdSimplex.single sec3Cell1, StdSimplex.single sec3Cell4)).1.weights sec3Cell2 = 1 - a
    rw [weights_bisexualQuadraticSimplexOp_single_fst hP]
    exact (erratum2_gibbsCoeff_sec3Cell1_sec3Cell4 μF μM hμF hμM).2.2.1
  have hR :
      (sec3V a b ha hb (StdSimplex.single 0, StdSimplex.single 1)).1.weights 1 = 0 := by
    rw [sec3V, weights_bisexualQuadraticSimplexOp_single_fst]
    simp [sec3Pf]
  rw [hL, hR]
  exact (sub_pos.mpr (sec3GibbsParamF_mem_Ioo μF hμF).2).ne'


end Sec3Operators

end Papers.arxiv_2303_03884
