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
# Section 4: 3-Vertex 1-Edge Graph QSOBP on $S^3 \times S^3$ and Invariant Slices

This module formalizes the three-vertex one-edge graph construction of Section 4 of Z. S. Boxonov,
*On dynamical systems of quadratic stochastic operators constructed for bisexual populations*
(`arXiv:2303.03884`), the heredity tensors `sec4Pf` and `sec4Pm`, their positive Gibbs measure
realization across all parent pairs, the induced bisexual QSOBP `sec4V : S³ × S³ → S³ × S³`,
the invariant slices `sec4InvSlice a₀ c₀` (`Lemma \ref{lemmaI}`), and Erratum 3 documenting the
slice-parameter discrepancy in part (1) of `Lemma \ref{lemmaI}`.

## Main declarations

- **Graph, cells, and recombination**: `Papers.«arxiv-2303.03884».sec4Graph`,
  `Papers.«arxiv-2303.03884».sec4Graph_adj_iff`,
  `Papers.«arxiv-2303.03884».sec4Graph_connectedComponentMk_eq_iff`,
  `Papers.«arxiv-2303.03884».sec4CellsF`, `Papers.«arxiv-2303.03884».sec4Cell1`,
  `Papers.«arxiv-2303.03884».sec4Cell2`, `Papers.«arxiv-2303.03884».sec4Cell3`,
  `Papers.«arxiv-2303.03884».sec4Cell4`, `Papers.«arxiv-2303.03884».sec4Cell5`,
  `Papers.«arxiv-2303.03884».sec4Cell6`, `Papers.«arxiv-2303.03884».sec4Cell7`,
  `Papers.«arxiv-2303.03884».sec4Cell8`, `Papers.«arxiv-2303.03884».sec4CellsFEquiv`,
  `Papers.«arxiv-2303.03884».sec4CellsMEquiv`,
  `Papers.«arxiv-2303.03884».recombCellsF_sec4Graph_eq`,
  `Papers.«arxiv-2303.03884».recombCellsM_sec4Graph_eq`
- **Heredity tensors and Gibbs realization**: `Papers.«arxiv-2303.03884».sec4Pf`,
  `Papers.«arxiv-2303.03884».sec4Pm`, `Papers.«arxiv-2303.03884».isBisexualCubic_sec4_iff`,
  `Papers.«arxiv-2303.03884».isBisexualCubic_sec4`,
  `Papers.«arxiv-2303.03884».gibbsCoeffF_sec4Graph_eq_sec4Pf`,
  `Papers.«arxiv-2303.03884».gibbsCoeffM_sec4Graph_eq_sec4Pm`,
  `Papers.«arxiv-2303.03884».exists_gibbsMeasure_sec4`
- **Operator `V`, invariant slices, Lemma 2, and Erratum 3**:
  `Papers.«arxiv-2303.03884».sec4V`, `Papers.«arxiv-2303.03884».isBisexualQSO_sec4V`,
  `Papers.«arxiv-2303.03884».weights_sec4V_fst_0`, `Papers.«arxiv-2303.03884».weights_sec4V_fst_1`,
  `Papers.«arxiv-2303.03884».weights_sec4V_fst_2`, `Papers.«arxiv-2303.03884».weights_sec4V_fst_3`,
  `Papers.«arxiv-2303.03884».weights_sec4V_snd_0`, `Papers.«arxiv-2303.03884».weights_sec4V_snd_1`,
  `Papers.«arxiv-2303.03884».weights_sec4V_snd_2`, `Papers.«arxiv-2303.03884».weights_sec4V_snd_3`,
  `Papers.«arxiv-2303.03884».sec4InvSlice`, `Papers.«arxiv-2303.03884».sec4V_mem_sec4InvSlice_self`,
  `Papers.«arxiv-2303.03884».mapsTo_sec4V_sec4InvSlice`,
  `Papers.«arxiv-2303.03884».erratum3_sec4V_notMem_invSlice`

## Source correspondence

- `main.tex` (`arXiv:2303.03884`, lines 471–555):
  `\ref{exam2}`, `\ref{ehc2}`, `\ref{exam2.kso}`, `\ref{a0c0}`, `\ref{lemmaI}`.

## Formalization notes

1. **Erratum 3 (Section 4, `\ref{lemmaI}` part (1))**: for fixed `a₀, c₀ ∈ (0, 1)`, part (1) of
   `\ref{lemmaI}` asserts `V(S³ × S³) ⊂ I_{a₀ c₀}`. Because `sec4V` preserves the initial
   pairwise sums `x₀ + x₁` and `y₀ + y₁` (`sec4V_mem_sec4InvSlice_self`), `sec4V z` belongs to
   `sec4InvSlice (z.1.weights 0 + z.1.weights 1) (z.2.weights 0 + z.2.weights 1)` rather than
   `sec4InvSlice a₀ c₀` for arbitrary `z ∈ S³ × S³` (`erratum3_sec4V_notMem_invSlice`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Convexity Dynamics Filter Function Set SimpleGraph

/-! ### Section 4 Graph, Cells, and Recombination Sets -/

section Sec4GraphAndCells

/-- The three-vertex interaction graph on `Fin 3` with a single edge between `0` and `1` and an
isolated vertex `2`. -/
def sec4Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 1)}

/-- Definitional unfolding of `sec4Graph`. -/
theorem sec4Graph_def : sec4Graph = SimpleGraph.fromEdgeSet {s(0, 1)} :=
  rfl

/-- Adjacency characterization for `sec4Graph`: only `0` and `1` are adjacent. -/
theorem sec4Graph_adj_iff (v w : Fin 3) :
    sec4Graph.Adj v w ↔ (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) := by
  fin_cases v <;> fin_cases w <;> simp [sec4Graph]

private lemma sec4Graph_walk_eq_two {v w : Fin 3} (p : sec4Graph.Walk v w) :
    v = 2 ↔ w = 2 := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab _ ih =>
    have hab2 : a = 2 ↔ b = 2 := by
      rw [sec4Graph_adj_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact hab2.trans ih

/-- Connected-component characterization for `sec4Graph`: `{0, 1}` and `{2}` are the two
connected components. -/
theorem sec4Graph_connectedComponentMk_eq_iff (v w : Fin 3) :
    sec4Graph.connectedComponentMk v = sec4Graph.connectedComponentMk w ↔ (v = 2 ↔ w = 2) := by
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩
    exact sec4Graph_walk_eq_two p
  · intro h
    fin_cases v <;> fin_cases w <;> simp at h
    · exact Reachable.refl 0
    · exact ((sec4Graph_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    · exact ((sec4Graph_adj_iff 1 0).mpr (Or.inr ⟨rfl, rfl⟩)).reachable
    · exact Reachable.refl 1
    · exact Reachable.refl 2

/-- The female cell set `F = {σ : Fin 3 → Fin 2 | σ 0 = σ 2}`. -/
def sec4CellsF : Finset (Fin 3 → Fin 2) :=
  Finset.univ.filter fun σ ↦ σ 0 = σ 2

/-- Definitional unfolding of `sec4CellsF`. -/
theorem sec4CellsF_def :
    sec4CellsF = Finset.univ.filter fun σ : Fin 3 → Fin 2 ↦ σ 0 = σ 2 :=
  rfl

/-- Membership characterization for `sec4CellsF`. -/
@[simp, grind =]
theorem mem_sec4CellsF_iff (σ : Fin 3 → Fin 2) : σ ∈ sec4CellsF ↔ σ 0 = σ 2 := by
  simp [sec4CellsF]

/-- Membership characterization for the male complement `sec4CellsFᶜ`. -/
@[grind =]
theorem mem_sec4CellsF_compl_iff (σ : Fin 3 → Fin 2) : σ ∈ sec4CellsFᶜ ↔ σ 0 ≠ σ 2 := by
  rw [Finset.mem_compl, mem_sec4CellsF_iff]

/-- First female cell `σ₁ = ![0, 0, 0]`. -/
def sec4Cell1 : ↥sec4CellsF :=
  ⟨![0, 0, 0], (mem_sec4CellsF_iff _).mpr rfl⟩

/-- Second female cell `σ₂ = ![0, 1, 0]`. -/
def sec4Cell2 : ↥sec4CellsF :=
  ⟨![0, 1, 0], (mem_sec4CellsF_iff _).mpr rfl⟩

/-- Third female cell `σ₃ = ![1, 0, 1]`. -/
def sec4Cell3 : ↥sec4CellsF :=
  ⟨![1, 0, 1], (mem_sec4CellsF_iff _).mpr rfl⟩

/-- Fourth female cell `σ₄ = ![1, 1, 1]`. -/
def sec4Cell4 : ↥sec4CellsF :=
  ⟨![1, 1, 1], (mem_sec4CellsF_iff _).mpr rfl⟩

/-- First male cell `σ₅ = ![0, 0, 1]`. -/
def sec4Cell5 : ↥sec4CellsFᶜ :=
  ⟨![0, 0, 1], (mem_sec4CellsF_compl_iff _).mpr (by decide)⟩

/-- Second male cell `σ₆ = ![0, 1, 1]`. -/
def sec4Cell6 : ↥sec4CellsFᶜ :=
  ⟨![0, 1, 1], (mem_sec4CellsF_compl_iff _).mpr (by decide)⟩

/-- Third male cell `σ₇ = ![1, 0, 0]`. -/
def sec4Cell7 : ↥sec4CellsFᶜ :=
  ⟨![1, 0, 0], (mem_sec4CellsF_compl_iff _).mpr (by decide)⟩

/-- Fourth male cell `σ₈ = ![1, 1, 0]`. -/
def sec4Cell8 : ↥sec4CellsFᶜ :=
  ⟨![1, 1, 0], (mem_sec4CellsF_compl_iff _).mpr (by decide)⟩

/-- Underlying configuration of `sec4Cell1`. -/
@[simp]
theorem sec4Cell1_val : sec4Cell1.1 = ![0, 0, 0] :=
  rfl

/-- Underlying configuration of `sec4Cell2`. -/
@[simp]
theorem sec4Cell2_val : sec4Cell2.1 = ![0, 1, 0] :=
  rfl

/-- Underlying configuration of `sec4Cell3`. -/
@[simp]
theorem sec4Cell3_val : sec4Cell3.1 = ![1, 0, 1] :=
  rfl

/-- Underlying configuration of `sec4Cell4`. -/
@[simp]
theorem sec4Cell4_val : sec4Cell4.1 = ![1, 1, 1] :=
  rfl

/-- Underlying configuration of `sec4Cell5`. -/
@[simp]
theorem sec4Cell5_val : sec4Cell5.1 = ![0, 0, 1] :=
  rfl

/-- Underlying configuration of `sec4Cell6`. -/
@[simp]
theorem sec4Cell6_val : sec4Cell6.1 = ![0, 1, 1] :=
  rfl

/-- Underlying configuration of `sec4Cell7`. -/
@[simp]
theorem sec4Cell7_val : sec4Cell7.1 = ![1, 0, 0] :=
  rfl

/-- Underlying configuration of `sec4Cell8`. -/
@[simp]
theorem sec4Cell8_val : sec4Cell8.1 = ![1, 1, 0] :=
  rfl

private lemma finThree_fun_eq_of_vals {σ : Fin 3 → Fin 2} (a b c : Fin 2)
    (h0 : σ 0 = a) (h1 : σ 1 = b) (h2 : σ 2 = c) : σ = ![a, b, c] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma sec4CellsF_cases (σ : ↥sec4CellsF) :
    σ = sec4Cell1 ∨ σ = sec4Cell2 ∨ σ = sec4Cell3 ∨ σ = sec4Cell4 := by
  have h02 : σ.1 0 = σ.1 2 := (mem_sec4CellsF_iff _).mp σ.2
  have h0lt : (σ.1 0).val < 2 := (σ.1 0).isLt
  have h1lt : (σ.1 1).val < 2 := (σ.1 1).isLt
  by_cases h0 : σ.1 0 = 0 <;> by_cases h1 : σ.1 1 = 0
  · left; exact Subtype.ext (finThree_fun_eq_of_vals 0 0 0 h0 h1 (h02.symm.trans h0))
  · right; left
    have hv1 : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    exact Subtype.ext
      (finThree_fun_eq_of_vals 0 1 0 h0 (Fin.ext (by omega)) (h02.symm.trans h0))
  · right; right; left
    have hv0 : (σ.1 0).val ≠ 0 := fun he ↦ h0 (Fin.ext he)
    have h0' : σ.1 0 = 1 := Fin.ext (by omega)
    exact Subtype.ext (finThree_fun_eq_of_vals 1 0 1 h0' h1 (h02.symm.trans h0'))
  · right; right; right
    have hv0 : (σ.1 0).val ≠ 0 := fun he ↦ h0 (Fin.ext he)
    have hv1 : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    have h0' : σ.1 0 = 1 := Fin.ext (by omega)
    exact Subtype.ext
      (finThree_fun_eq_of_vals 1 1 1 h0' (Fin.ext (by omega)) (h02.symm.trans h0'))

private lemma sec4CellsM_cases (σ : ↥sec4CellsFᶜ) :
    σ = sec4Cell5 ∨ σ = sec4Cell6 ∨ σ = sec4Cell7 ∨ σ = sec4Cell8 := by
  have h02 : σ.1 0 ≠ σ.1 2 := (mem_sec4CellsF_compl_iff _).mp σ.2
  have h0lt : (σ.1 0).val < 2 := (σ.1 0).isLt
  have h1lt : (σ.1 1).val < 2 := (σ.1 1).isLt
  have h2lt : (σ.1 2).val < 2 := (σ.1 2).isLt
  by_cases h0 : σ.1 0 = 0 <;> by_cases h1 : σ.1 1 = 0
  · left
    have hv2 : (σ.1 2).val ≠ 0 := fun he ↦ h02 (h0.trans (Fin.ext he).symm)
    exact Subtype.ext (finThree_fun_eq_of_vals 0 0 1 h0 h1 (Fin.ext (by omega)))
  · right; left
    have hv1 : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    have hv2 : (σ.1 2).val ≠ 0 := fun he ↦ h02 (h0.trans (Fin.ext he).symm)
    exact Subtype.ext
      (finThree_fun_eq_of_vals 0 1 1 h0 (Fin.ext (by omega)) (Fin.ext (by omega)))
  · right; right; left
    have hv0 : (σ.1 0).val ≠ 0 := fun he ↦ h0 (Fin.ext he)
    have h0' : σ.1 0 = 1 := Fin.ext (by omega)
    have hv2 : (σ.1 2).val ≠ 1 := fun he ↦ h02 (h0'.trans (Fin.ext he).symm)
    exact Subtype.ext (finThree_fun_eq_of_vals 1 0 0 h0' h1 (Fin.ext (by omega)))
  · right; right; right
    have hv0 : (σ.1 0).val ≠ 0 := fun he ↦ h0 (Fin.ext he)
    have hv1 : (σ.1 1).val ≠ 0 := fun he ↦ h1 (Fin.ext he)
    have h0' : σ.1 0 = 1 := Fin.ext (by omega)
    have hv2 : (σ.1 2).val ≠ 1 := fun he ↦ h02 (h0'.trans (Fin.ext he).symm)
    exact Subtype.ext
      (finThree_fun_eq_of_vals 1 1 0 h0' (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Equivalence between `↥sec4CellsF` and `Fin 4`, sending `σ₁, σ₂, σ₃, σ₄` to `0, 1, 2, 3`. -/
def sec4CellsFEquiv : ↥sec4CellsF ≃ Fin 4 where
  toFun σ := ⟨2 * (σ.1 0).val + (σ.1 1).val, by
    have := (σ.1 0).isLt
    have := (σ.1 1).isLt
    omega⟩
  invFun
    | 0 => sec4Cell1
    | 1 => sec4Cell2
    | 2 => sec4Cell3
    | 3 => sec4Cell4
  left_inv σ := by
    rcases sec4CellsF_cases σ with rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Equivalence between `↥sec4CellsFᶜ` and `Fin 4`, sending `σ₅, σ₆, σ₇, σ₈` to `0, 1, 2, 3`. -/
def sec4CellsMEquiv : ↥sec4CellsFᶜ ≃ Fin 4 where
  toFun σ := ⟨2 * (σ.1 0).val + (σ.1 1).val, by
    have := (σ.1 0).isLt
    have := (σ.1 1).isLt
    omega⟩
  invFun
    | 0 => sec4Cell5
    | 1 => sec4Cell6
    | 2 => sec4Cell7
    | 3 => sec4Cell8
  left_inv σ := by
    rcases sec4CellsM_cases σ with rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Explicit values of `sec4CellsFEquiv.symm`. -/
@[simp]
theorem sec4CellsFEquiv_symm_zero : sec4CellsFEquiv.symm 0 = sec4Cell1 := rfl

/-- Explicit values of `sec4CellsFEquiv.symm`. -/
@[simp]
theorem sec4CellsFEquiv_symm_one : sec4CellsFEquiv.symm 1 = sec4Cell2 := rfl

/-- Explicit values of `sec4CellsFEquiv.symm`. -/
@[simp]
theorem sec4CellsFEquiv_symm_two : sec4CellsFEquiv.symm 2 = sec4Cell3 := rfl

/-- Explicit values of `sec4CellsFEquiv.symm`. -/
@[simp]
theorem sec4CellsFEquiv_symm_three : sec4CellsFEquiv.symm 3 = sec4Cell4 := rfl

/-- Explicit values of `sec4CellsMEquiv.symm`. -/
@[simp]
theorem sec4CellsMEquiv_symm_zero : sec4CellsMEquiv.symm 0 = sec4Cell5 := rfl

/-- Explicit values of `sec4CellsMEquiv.symm`. -/
@[simp]
theorem sec4CellsMEquiv_symm_one : sec4CellsMEquiv.symm 1 = sec4Cell6 := rfl

/-- Explicit values of `sec4CellsMEquiv.symm`. -/
@[simp]
theorem sec4CellsMEquiv_symm_two : sec4CellsMEquiv.symm 2 = sec4Cell7 := rfl

/-- Explicit values of `sec4CellsMEquiv.symm`. -/
@[simp]
theorem sec4CellsMEquiv_symm_three : sec4CellsMEquiv.symm 3 = sec4Cell8 := rfl

private lemma mem_recombCellsF_sec4Graph_iff (σ₁ σ : ↥sec4CellsF) (σ₂ : ↥sec4CellsFᶜ) :
    σ ∈ recombCellsF sec4Graph sec4CellsF σ₁ σ₂ ↔
      ((σ.1 0 = σ₁.1 0 ∧ σ.1 1 = σ₁.1 1) ∨ (σ.1 0 = σ₂.1 0 ∧ σ.1 1 = σ₂.1 1)) ∧
        (σ.1 2 = σ₁.1 2 ∨ σ.1 2 = σ₂.1 2) := by
  rw [mem_recombCellsF, SimpleGraph.ConnectedComponent.forall]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h 0 with h1 | h2
      · left; exact ⟨h1 0 rfl, h1 1 ((sec4Graph_connectedComponentMk_eq_iff 1 0).mpr (by decide))⟩
      · right; exact ⟨h2 0 rfl, h2 1 ((sec4Graph_connectedComponentMk_eq_iff 1 0).mpr (by decide))⟩
    · rcases h 2 with h1 | h2
      · left; exact h1 2 rfl
      · right; exact h2 2 rfl
  · rintro ⟨hedge, hiso⟩ w
    fin_cases w
    · rcases hedge with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 0).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
      · right; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 0).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
    · rcases hedge with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 1).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
      · right; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 1).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
    · rcases hiso with h2 | h2
      · left; intro v hv
        have hv2 : v = 2 := ((sec4Graph_connectedComponentMk_eq_iff v 2).mp hv).mpr rfl
        simpa [hv2] using h2
      · right; intro v hv
        have hv2 : v = 2 := ((sec4Graph_connectedComponentMk_eq_iff v 2).mp hv).mpr rfl
        simpa [hv2] using h2

private lemma mem_recombCellsM_sec4Graph_iff (σ₁ : ↥sec4CellsF) (σ₂ σ : ↥sec4CellsFᶜ) :
    σ ∈ recombCellsM sec4Graph sec4CellsF σ₁ σ₂ ↔
      ((σ.1 0 = σ₁.1 0 ∧ σ.1 1 = σ₁.1 1) ∨ (σ.1 0 = σ₂.1 0 ∧ σ.1 1 = σ₂.1 1)) ∧
        (σ.1 2 = σ₁.1 2 ∨ σ.1 2 = σ₂.1 2) := by
  rw [mem_recombCellsM, SimpleGraph.ConnectedComponent.forall]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h 0 with h1 | h2
      · left; exact ⟨h1 0 rfl, h1 1 ((sec4Graph_connectedComponentMk_eq_iff 1 0).mpr (by decide))⟩
      · right; exact ⟨h2 0 rfl, h2 1 ((sec4Graph_connectedComponentMk_eq_iff 1 0).mpr (by decide))⟩
    · rcases h 2 with h1 | h2
      · left; exact h1 2 rfl
      · right; exact h2 2 rfl
  · rintro ⟨hedge, hiso⟩ w
    fin_cases w
    · rcases hedge with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 0).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
      · right; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 0).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
    · rcases hedge with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 1).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
      · right; intro v hv
        have hv2 : v ≠ 2 := by
          have := (sec4Graph_connectedComponentMk_eq_iff v 1).mp hv
          omega
        fin_cases v
        · exact h0
        · exact h1
        · exact (hv2 rfl).elim
    · rcases hiso with h2 | h2
      · left; intro v hv
        have hv2 : v = 2 := ((sec4Graph_connectedComponentMk_eq_iff v 2).mp hv).mpr rfl
        simpa [hv2] using h2
      · right; intro v hv
        have hv2 : v = 2 := ((sec4Graph_connectedComponentMk_eq_iff v 2).mp hv).mpr rfl
        simpa [hv2] using h2

private lemma finFour_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Exact characterization of female recombination sets `recombCellsF` on `sec4Graph` matching
`\ref{exam2}` across all 16 parent pairs. -/
theorem recombCellsF_sec4Graph_eq (i j : Fin 4) :
    recombCellsF sec4Graph sec4CellsF (sec4CellsFEquiv.symm i) (sec4CellsMEquiv.symm j) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then {sec4Cell1, sec4Cell2}
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then {sec4Cell3, sec4Cell4}
      else {sec4CellsFEquiv.symm i} := by
  ext σ
  rw [mem_recombCellsF_sec4Graph_iff]
  rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases j with rfl | rfl | rfl | rfl <;>
    rcases sec4CellsF_cases σ with rfl | rfl | rfl | rfl <;>
    simp [sec4Cell1, sec4Cell2, sec4Cell3, sec4Cell4,
      sec4Cell5, sec4Cell6, sec4Cell7, sec4Cell8]

/-- Exact characterization of male recombination sets `recombCellsM` on `sec4Graph` matching
`\ref{exam2}` across all 16 parent pairs. -/
theorem recombCellsM_sec4Graph_eq (i j : Fin 4) :
    recombCellsM sec4Graph sec4CellsF (sec4CellsFEquiv.symm i) (sec4CellsMEquiv.symm j) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then {sec4Cell5, sec4Cell6}
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then {sec4Cell7, sec4Cell8}
      else {sec4CellsMEquiv.symm j} := by
  ext σ
  rw [mem_recombCellsM_sec4Graph_iff]
  rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases j with rfl | rfl | rfl | rfl <;>
    rcases sec4CellsM_cases σ with rfl | rfl | rfl | rfl <;>
    simp [sec4Cell1, sec4Cell2, sec4Cell3, sec4Cell4,
      sec4Cell5, sec4Cell6, sec4Cell7, sec4Cell8]

end Sec4GraphAndCells

/-! ### Explicit Section 4 Heredity Tensors, Gibbs Realization, Operator `V`, and Slices -/

section Sec4Operators

/-- Explicit female heredity coefficients `p^f_{ij, k}` on `Fin 4` matching `\ref{ehc2}`. -/
def sec4Pf (a b : ℝ) (i j k : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
    if k = 0 then a else if k = 1 then 1 - a else 0
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    if k = 2 then b else if k = 3 then 1 - b else 0
  else if k = i then 1 else 0

/-- Definitional unfolding of `sec4Pf`. -/
theorem sec4Pf_def (a b : ℝ) (i j k : Fin 4) :
    sec4Pf a b i j k =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
        if k = 0 then a else if k = 1 then 1 - a else 0
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        if k = 2 then b else if k = 3 then 1 - b else 0
      else if k = i then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `sec4Pf`. -/
@[simp, grind =]
theorem sec4Pf_apply (a b : ℝ) (i j k : Fin 4) :
    sec4Pf a b i j k =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
        if k = 0 then a else if k = 1 then 1 - a else 0
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        if k = 2 then b else if k = 3 then 1 - b else 0
      else if k = i then 1 else 0 :=
  rfl

/-- Explicit male heredity coefficients `p^m_{ij, l}` on `Fin 4` matching `\ref{ehc2}`. -/
def sec4Pm (c d : ℝ) (i j l : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
    if l = 0 then c else if l = 1 then 1 - c else 0
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    if l = 2 then d else if l = 3 then 1 - d else 0
  else if l = j then 1 else 0

/-- Definitional unfolding of `sec4Pm`. -/
theorem sec4Pm_def (c d : ℝ) (i j l : Fin 4) :
    sec4Pm c d i j l =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
        if l = 0 then c else if l = 1 then 1 - c else 0
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        if l = 2 then d else if l = 3 then 1 - d else 0
      else if l = j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `sec4Pm`. -/
@[simp, grind =]
theorem sec4Pm_apply (c d : ℝ) (i j l : Fin 4) :
    sec4Pm c d i j l =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
        if l = 0 then c else if l = 1 then 1 - c else 0
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        if l = 2 then d else if l = 3 then 1 - d else 0
      else if l = j then 1 else 0 :=
  rfl

/-- `(sec4Pf a b, sec4Pm c d)` is bisexual cubic stochastic iff `a, b, c, d ∈ [0, 1]`. -/
theorem isBisexualCubic_sec4_iff {a b c d : ℝ} :
    IsBisexualCubic (sec4Pf a b) (sec4Pm c d) ↔
      a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ c ∈ Icc 0 1 ∧ d ∈ Icc 0 1 := by
  rw [isBisexualCubic_iff]
  constructor
  · rintro ⟨⟨hpf, _⟩, ⟨hpm, _⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [sec4Pf] using hpf 0 1 0
    · have h := hpf 0 1 1; simp only [sec4Pf] at h; norm_num at h; linarith
    · simpa [sec4Pf] using hpf 2 3 2
    · have h := hpf 2 3 3; simp only [sec4Pf] at h; norm_num at h; linarith
    · simpa [sec4Pm] using hpm 0 1 0
    · have h := hpm 0 1 1; simp only [sec4Pm] at h; norm_num at h; linarith
    · simpa [sec4Pm] using hpm 2 3 2
    · have h := hpm 2 3 3; simp only [sec4Pm] at h; norm_num at h; linarith
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩, ⟨hd0, hd1⟩⟩
    refine ⟨⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩, ⟨fun i j l ↦ ?_, fun i j ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sec4Pf] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, sec4Pf]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [sec4Pm] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, sec4Pm]

/-- `(sec4Pf a b, sec4Pm c d)` is bisexual cubic stochastic whenever `a, b, c, d ∈ [0, 1]`. -/
theorem isBisexualCubic_sec4 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    IsBisexualCubic (sec4Pf a b) (sec4Pm c d) :=
  isBisexualCubic_sec4_iff.mpr ⟨ha, hb, hc, hd⟩

private lemma sec4Cell1_ne_sec4Cell2 : sec4Cell1 ≠ sec4Cell2 := by decide
private lemma sec4Cell3_ne_sec4Cell4 : sec4Cell3 ≠ sec4Cell4 := by decide
private lemma sec4Cell5_ne_sec4Cell6 : sec4Cell5 ≠ sec4Cell6 := by decide
private lemma sec4Cell7_ne_sec4Cell8 : sec4Cell7 ≠ sec4Cell8 := by decide

private lemma div_add_self_right_eq_one_sub {x y : ℝ} (hxy : x + y ≠ 0) :
    y / (x + y) = 1 - x / (x + y) := by
  field_simp [hxy]
  ring

/-- Exact agreement of `gibbsCoeffF` on `sec4Graph` with `sec4Pf` across all `(i, j, k)`. -/
theorem gibbsCoeffF_sec4Graph_eq_sec4Pf (μF : StdSimplex ℝ ↥sec4CellsF)
    (hμF : ∀ σ, 0 < μF.weights σ) (i j k : Fin 4) :
    gibbsCoeffF sec4Graph sec4CellsF μF (sec4CellsFEquiv.symm i) (sec4CellsMEquiv.symm j)
        (sec4CellsFEquiv.symm k) =
      sec4Pf (μF.weights sec4Cell1 / (μF.weights sec4Cell1 + μF.weights sec4Cell2))
        (μF.weights sec4Cell3 / (μF.weights sec4Cell3 + μF.weights sec4Cell4)) i j k := by
  have h1 : μF.weights sec4Cell1 ≠ 0 := (hμF sec4Cell1).ne'
  have h2 : μF.weights sec4Cell2 ≠ 0 := (hμF sec4Cell2).ne'
  have h3 : μF.weights sec4Cell3 ≠ 0 := (hμF sec4Cell3).ne'
  have h4 : μF.weights sec4Cell4 ≠ 0 := (hμF sec4Cell4).ne'
  have h12 : μF.weights sec4Cell1 + μF.weights sec4Cell2 ≠ 0 :=
    (add_pos (hμF sec4Cell1) (hμF sec4Cell2)).ne'
  have h34 : μF.weights sec4Cell3 + μF.weights sec4Cell4 ≠ 0 :=
    (add_pos (hμF sec4Cell3) (hμF sec4Cell4)).ne'
  rw [gibbsCoeffF_def, recombWeightF_def, recombCellsF_sec4Graph_eq]
  rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases j with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases k with rfl | rfl | rfl | rfl <;>
    simp [Subtype.ext_iff, sec4Cell1_val, sec4Cell2_val, sec4Cell3_val, sec4Cell4_val,
      h1, h2, h3, h4, div_add_self_right_eq_one_sub h12, div_add_self_right_eq_one_sub h34]

/-- Exact agreement of `gibbsCoeffM` on `sec4Graph` with `sec4Pm` across all `(i, j, l)`. -/
theorem gibbsCoeffM_sec4Graph_eq_sec4Pm (μM : StdSimplex ℝ ↥sec4CellsFᶜ)
    (hμM : ∀ σ, 0 < μM.weights σ) (i j l : Fin 4) :
    gibbsCoeffM sec4Graph sec4CellsF μM (sec4CellsFEquiv.symm i) (sec4CellsMEquiv.symm j)
        (sec4CellsMEquiv.symm l) =
      sec4Pm (μM.weights sec4Cell5 / (μM.weights sec4Cell5 + μM.weights sec4Cell6))
        (μM.weights sec4Cell7 / (μM.weights sec4Cell7 + μM.weights sec4Cell8)) i j l := by
  have h5 : μM.weights sec4Cell5 ≠ 0 := (hμM sec4Cell5).ne'
  have h6 : μM.weights sec4Cell6 ≠ 0 := (hμM sec4Cell6).ne'
  have h7 : μM.weights sec4Cell7 ≠ 0 := (hμM sec4Cell7).ne'
  have h8 : μM.weights sec4Cell8 ≠ 0 := (hμM sec4Cell8).ne'
  have h56 : μM.weights sec4Cell5 + μM.weights sec4Cell6 ≠ 0 :=
    (add_pos (hμM sec4Cell5) (hμM sec4Cell6)).ne'
  have h78 : μM.weights sec4Cell7 + μM.weights sec4Cell8 ≠ 0 :=
    (add_pos (hμM sec4Cell7) (hμM sec4Cell8)).ne'
  rw [gibbsCoeffM_def, recombWeightM_def, recombCellsM_sec4Graph_eq]
  rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases j with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases l with rfl | rfl | rfl | rfl <;>
    simp [Subtype.ext_iff, sec4Cell5_val, sec4Cell6_val, sec4Cell7_val, sec4Cell8_val,
      h5, h6, h7, h8, div_add_self_right_eq_one_sub h56, div_add_self_right_eq_one_sub h78]

/-- **Positive Gibbs measure realization**: for any parameters `a, b, c, d ∈ (0, 1)`, there exist
strictly positive probability measures `μF` on `↥sec4CellsF` and `μM` on `↥sec4CellsFᶜ` realizing
`(a, b, c, d)` and matching `(sec4Pf a b, sec4Pm c d)` across all parent pairs. -/
theorem exists_gibbsMeasure_sec4 {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) :
    ∃ (μF : StdSimplex ℝ ↥sec4CellsF) (μM : StdSimplex ℝ ↥sec4CellsFᶜ),
      (∀ σ, 0 < μF.weights σ) ∧ (∀ σ, 0 < μM.weights σ) ∧
        a = μF.weights sec4Cell1 / (μF.weights sec4Cell1 + μF.weights sec4Cell2) ∧
        b = μF.weights sec4Cell3 / (μF.weights sec4Cell3 + μF.weights sec4Cell4) ∧
        c = μM.weights sec4Cell5 / (μM.weights sec4Cell5 + μM.weights sec4Cell6) ∧
        d = μM.weights sec4Cell7 / (μM.weights sec4Cell7 + μM.weights sec4Cell8) ∧
        (∀ i j k, gibbsCoeffF sec4Graph sec4CellsF μF (sec4CellsFEquiv.symm i)
            (sec4CellsMEquiv.symm j) (sec4CellsFEquiv.symm k) = sec4Pf a b i j k) ∧
        (∀ i j l, gibbsCoeffM sec4Graph sec4CellsF μM (sec4CellsFEquiv.symm i)
            (sec4CellsMEquiv.symm j) (sec4CellsMEquiv.symm l) = sec4Pm c d i j l) := by
  let wF : Fin 4 → ℝ := ![a / 2, (1 - a) / 2, b / 2, (1 - b) / 2]
  let wM : Fin 4 → ℝ := ![c / 2, (1 - c) / 2, d / 2, (1 - d) / 2]
  have hwF_pos : ∀ i : Fin 4, 0 < wF i := fun i ↦ by
    rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
      simp [wF] <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hwM_pos : ∀ i : Fin 4, 0 < wM i := fun i ↦ by
    rcases finFour_cases i with rfl | rfl | rfl | rfl <;>
      simp [wM] <;> linarith [hc.1, hc.2, hd.1, hd.2]
  let μF : StdSimplex ℝ ↥sec4CellsF :=
    { weights := Finsupp.equivFunOnFinite.symm fun σ ↦ wF (sec4CellsFEquiv σ)
      nonneg := fun σ ↦ by simpa using (hwF_pos (sec4CellsFEquiv σ)).le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have hsum :
            ∑ σ : ↥sec4CellsF,
                (Finsupp.equivFunOnFinite.symm fun τ ↦ wF (sec4CellsFEquiv τ)) σ =
              ∑ σ : ↥sec4CellsF, wF (sec4CellsFEquiv σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by simp
        rw [hsum, Equiv.sum_comp sec4CellsFEquiv wF, Fin.sum_univ_four]
        simp [wF]
        ring }
  let μM : StdSimplex ℝ ↥sec4CellsFᶜ :=
    { weights := Finsupp.equivFunOnFinite.symm fun σ ↦ wM (sec4CellsMEquiv σ)
      nonneg := fun σ ↦ by simpa using (hwM_pos (sec4CellsMEquiv σ)).le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have hsum :
            ∑ σ : ↥sec4CellsFᶜ,
                (Finsupp.equivFunOnFinite.symm fun τ ↦ wM (sec4CellsMEquiv τ)) σ =
              ∑ σ : ↥sec4CellsFᶜ, wM (sec4CellsMEquiv σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by simp
        rw [hsum, Equiv.sum_comp sec4CellsMEquiv wM, Fin.sum_univ_four]
        simp [wM]
        ring }
  have hμFpos : ∀ σ, 0 < μF.weights σ := fun σ ↦ by simpa [μF] using hwF_pos (sec4CellsFEquiv σ)
  have hμMpos : ∀ σ, 0 < μM.weights σ := fun σ ↦ by simpa [μM] using hwM_pos (sec4CellsMEquiv σ)
  have ha_eq : a = μF.weights sec4Cell1 / (μF.weights sec4Cell1 + μF.weights sec4Cell2) := by
    simp [μF, sec4CellsFEquiv, wF]
    ring
  have hb_eq : b = μF.weights sec4Cell3 / (μF.weights sec4Cell3 + μF.weights sec4Cell4) := by
    simp [μF, sec4CellsFEquiv, wF]
    ring
  have hc_eq : c = μM.weights sec4Cell5 / (μM.weights sec4Cell5 + μM.weights sec4Cell6) := by
    simp [μM, sec4CellsMEquiv, wM]
    ring
  have hd_eq : d = μM.weights sec4Cell7 / (μM.weights sec4Cell7 + μM.weights sec4Cell8) := by
    simp [μM, sec4CellsMEquiv, wM]
    ring
  refine ⟨μF, μM, hμFpos, hμMpos, ha_eq, hb_eq, hc_eq, hd_eq, fun i j k ↦ ?_, fun i j l ↦ ?_⟩
  · rw [gibbsCoeffF_sec4Graph_eq_sec4Pf μF hμFpos i j k, ← ha_eq, ← hb_eq]
  · rw [gibbsCoeffM_sec4Graph_eq_sec4Pm μM hμMpos i j l, ← hc_eq, ← hd_eq]

/-- The explicit bisexual quadratic stochastic operator `V : S³ × S³ → S³ × S³` defined from the
heredity tensors `(sec4Pf a b, sec4Pm c d)` (`\ref{exam2.kso}`). -/
noncomputable def sec4V (a b c d : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) →
      StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) :=
  (isBisexualCubic_sec4 ha hb hc hd).bisexualQuadraticSimplexOp

/-- Definitional unfolding of `sec4V`. -/
theorem sec4V_def (a b c d : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    sec4V a b c d ha hb hc hd = (isBisexualCubic_sec4 ha hb hc hd).bisexualQuadraticSimplexOp :=
  rfl

/-- `sec4V` satisfies `IsBisexualQSO`. -/
theorem isBisexualQSO_sec4V (a b c d : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    IsBisexualQSO (sec4V a b c d ha hb hc hd) :=
  (isBisexualCubic_sec4 ha hb hc hd).isBisexualQSO

private lemma sum_weights_fin4 (x : StdSimplex ℝ (Fin 4)) :
    x.weights 0 + x.weights 1 + x.weights 2 + x.weights 3 = 1 := by
  have h := x.total_of_fintype
  rw [Fin.sum_univ_four] at h
  linarith

/-- First female coordinate formula for `sec4V` (`x₁' = x₁ - (1 - a) x₁ y₂ + a x₂ y₁`). -/
theorem weights_sec4V_fst_0 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 0 =
      z.1.weights 0 - (1 - a) * z.1.weights 0 * z.2.weights 1 +
        a * z.1.weights 1 * z.2.weights 0 := by
  have hy := sum_weights_fin4 z.2
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_four, sec4Pf_apply]
  norm_num
  linear_combination z.1.weights 0 * hy

/-- Second female coordinate formula for `sec4V` (`x₂' = x₂ - a x₂ y₁ + (1 - a) x₁ y₂`). -/
theorem weights_sec4V_fst_1 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 1 =
      z.1.weights 1 - a * z.1.weights 1 * z.2.weights 0 +
        (1 - a) * z.1.weights 0 * z.2.weights 1 := by
  have hy := sum_weights_fin4 z.2
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_four, sec4Pf_apply]
  norm_num
  linear_combination z.1.weights 1 * hy

/-- Third female coordinate formula for `sec4V` (`x₃' = x₃ - (1 - b) x₃ y₄ + b x₄ y₃`). -/
theorem weights_sec4V_fst_2 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 2 =
      z.1.weights 2 - (1 - b) * z.1.weights 2 * z.2.weights 3 +
        b * z.1.weights 3 * z.2.weights 2 := by
  have hy := sum_weights_fin4 z.2
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_four, sec4Pf_apply]
  norm_num
  linear_combination z.1.weights 2 * hy

/-- Fourth female coordinate formula for `sec4V` (`x₄' = x₄ - b x₄ y₃ + (1 - b) x₃ y₄`). -/
theorem weights_sec4V_fst_3 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 3 =
      z.1.weights 3 - b * z.1.weights 3 * z.2.weights 2 +
        (1 - b) * z.1.weights 2 * z.2.weights 3 := by
  have hy := sum_weights_fin4 z.2
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_four, sec4Pf_apply]
  norm_num
  linear_combination z.1.weights 3 * hy

/-- First male coordinate formula for `sec4V` (`y₁' = y₁ - (1 - c) x₂ y₁ + c x₁ y₂`). -/
theorem weights_sec4V_snd_0 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 0 =
      z.2.weights 0 - (1 - c) * z.1.weights 1 * z.2.weights 0 +
        c * z.1.weights 0 * z.2.weights 1 := by
  have hx := sum_weights_fin4 z.1
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_four, sec4Pm_apply]
  norm_num
  linear_combination z.2.weights 0 * hx

/-- Second male coordinate formula for `sec4V` (`y₂' = y₂ - c x₁ y₂ + (1 - c) x₂ y₁`). -/
theorem weights_sec4V_snd_1 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 1 =
      z.2.weights 1 - c * z.1.weights 0 * z.2.weights 1 +
        (1 - c) * z.1.weights 1 * z.2.weights 0 := by
  have hx := sum_weights_fin4 z.1
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_four, sec4Pm_apply]
  norm_num
  linear_combination z.2.weights 1 * hx

/-- Third male coordinate formula for `sec4V` (`y₃' = y₃ - (1 - d) x₄ y₃ + d x₃ y₄`). -/
theorem weights_sec4V_snd_2 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 2 =
      z.2.weights 2 - (1 - d) * z.1.weights 3 * z.2.weights 2 +
        d * z.1.weights 2 * z.2.weights 3 := by
  have hx := sum_weights_fin4 z.1
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_four, sec4Pm_apply]
  norm_num
  linear_combination z.2.weights 2 * hx

/-- Fourth male coordinate formula for `sec4V` (`y₄' = y₄ - d x₃ y₄ + (1 - d) x₄ y₃`). -/
theorem weights_sec4V_snd_3 {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 3 =
      z.2.weights 3 - d * z.1.weights 2 * z.2.weights 3 +
        (1 - d) * z.1.weights 3 * z.2.weights 2 := by
  have hx := sum_weights_fin4 z.1
  rw [sec4V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_four, sec4Pm_apply]
  norm_num
  linear_combination z.2.weights 3 * hx

/-- The invariant slice `I_{a₀ c₀}` in `S³ × S³` (`\ref{a0c0}`). -/
def sec4InvSlice (a₀ c₀ : ℝ) : Set (StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :=
  {z | z.1.weights 0 + z.1.weights 1 = a₀ ∧ z.1.weights 2 + z.1.weights 3 = 1 - a₀ ∧
    z.2.weights 0 + z.2.weights 1 = c₀ ∧ z.2.weights 2 + z.2.weights 3 = 1 - c₀}

/-- Definitional unfolding of `sec4InvSlice`. -/
theorem sec4InvSlice_def (a₀ c₀ : ℝ) :
    sec4InvSlice a₀ c₀ =
      {z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) |
        z.1.weights 0 + z.1.weights 1 = a₀ ∧ z.1.weights 2 + z.1.weights 3 = 1 - a₀ ∧
          z.2.weights 0 + z.2.weights 1 = c₀ ∧ z.2.weights 2 + z.2.weights 3 = 1 - c₀} :=
  rfl

/-- Membership characterization for `sec4InvSlice`. -/
@[simp, grind =]
theorem mem_sec4InvSlice_iff (a₀ c₀ : ℝ) (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    z ∈ sec4InvSlice a₀ c₀ ↔
      z.1.weights 0 + z.1.weights 1 = a₀ ∧ z.1.weights 2 + z.1.weights 3 = 1 - a₀ ∧
        z.2.weights 0 + z.2.weights 1 = c₀ ∧ z.2.weights 2 + z.2.weights 3 = 1 - c₀ :=
  Iff.rfl

/-- Pairwise sum conservation for female coordinates `0` and `1`: `x₁' + x₂' = x₁ + x₂`. -/
theorem weights_sec4V_fst_zero_add_one {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 0 + (sec4V a b c d ha hb hc hd z).1.weights 1 =
      z.1.weights 0 + z.1.weights 1 := by
  rw [weights_sec4V_fst_0, weights_sec4V_fst_1]
  ring

/-- Pairwise sum conservation for female coordinates `2` and `3`: `x₃' + x₄' = x₃ + x₄`. -/
theorem weights_sec4V_fst_two_add_three {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).1.weights 2 + (sec4V a b c d ha hb hc hd z).1.weights 3 =
      z.1.weights 2 + z.1.weights 3 := by
  rw [weights_sec4V_fst_2, weights_sec4V_fst_3]
  ring

/-- Pairwise sum conservation for male coordinates `0` and `1`: `y₁' + y₂' = y₁ + y₂`. -/
theorem weights_sec4V_snd_zero_add_one {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 0 + (sec4V a b c d ha hb hc hd z).2.weights 1 =
      z.2.weights 0 + z.2.weights 1 := by
  rw [weights_sec4V_snd_0, weights_sec4V_snd_1]
  ring

/-- Pairwise sum conservation for male coordinates `2` and `3`: `y₃' + y₄' = y₃ + y₄`. -/
theorem weights_sec4V_snd_two_add_three {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    (sec4V a b c d ha hb hc hd z).2.weights 2 + (sec4V a b c d ha hb hc hd z).2.weights 3 =
      z.2.weights 2 + z.2.weights 3 := by
  rw [weights_sec4V_snd_2, weights_sec4V_snd_3]
  ring

/-- **Lemma 2 (`\label{lemmaI}`, sharp part (1))**: for any `z ∈ S³ × S³`, `sec4V z` belongs to
the slice `sec4InvSlice (z.1.weights 0 + z.1.weights 1) (z.2.weights 0 + z.2.weights 1)` determined
by `z`'s own initial pairwise sums. -/
theorem sec4V_mem_sec4InvSlice_self {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :
    sec4V a b c d ha hb hc hd z ∈
      sec4InvSlice (z.1.weights 0 + z.1.weights 1) (z.2.weights 0 + z.2.weights 1) := by
  have hx := sum_weights_fin4 z.1
  have hy := sum_weights_fin4 z.2
  rw [mem_sec4InvSlice_iff, weights_sec4V_fst_zero_add_one, weights_sec4V_fst_two_add_three,
    weights_sec4V_snd_zero_add_one, weights_sec4V_snd_two_add_three]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · linarith
  · linarith

/-- **Lemma 2 (`\label{lemmaI}`, part (2))**: each slice `sec4InvSlice a₀ c₀` is forward-invariant
under `sec4V`. -/
theorem mapsTo_sec4V_sec4InvSlice {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (a₀ c₀ : ℝ) :
    MapsTo (sec4V a b c d ha hb hc hd) (sec4InvSlice a₀ c₀) (sec4InvSlice a₀ c₀) := by
  intro z hz
  rw [mem_sec4InvSlice_iff] at hz ⊢
  rw [weights_sec4V_fst_zero_add_one, weights_sec4V_fst_two_add_three,
    weights_sec4V_snd_zero_add_one, weights_sec4V_snd_two_add_three]
  exact hz

/-- **Erratum 3 witness (`\label{lemmaI}` part (1))**: for fixed `a₀ = 1 / 2` and `c₀ = 1 / 2`,
the vertex pair `z = (StdSimplex.single 0, StdSimplex.single 0) ∈ S³ × S³` maps outside
`sec4InvSlice (1 / 2) (1 / 2)` under `sec4V`. -/
theorem erratum3_sec4V_notMem_invSlice {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    sec4V a b c d ha hb hc hd (StdSimplex.single 0, StdSimplex.single 0) ∉
      sec4InvSlice (1 / 2) (1 / 2) := by
  intro hmem
  rw [mem_sec4InvSlice_iff, weights_sec4V_fst_zero_add_one] at hmem
  have h01 := hmem.1
  simp only [StdSimplex.weights_single] at h01
  norm_num at h01

end Sec4Operators

end Papers.arxiv_2303_03884
