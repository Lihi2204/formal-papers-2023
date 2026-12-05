module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2312_09116.SubdivideEdge

/-!
# Iterated Uniform Edge Subdivision and Degree-2 Cycle Cleaning Boundary Analysis

This module formalizes iterated uniform edge subdivision (`subdivideEdges`) and the degree-2
cycle cleaning boundary analysis from Section 4 (`\label{sec:equil_approximations}`, lines 373–400)
of Chong-Son Dröge and Anna Weller, "Numerical Computation of Non-Equilateral Quantum Graph
Spectra" (`arXiv:2312.09116v1`):

1. **Iterated uniform edge subdivision (`subdivideEdges`)**: defines `subdivideEdges G N` splitting
   each bounded edge `e` into `N e : ℕ+` equal sub-edges of length `G.edgeLen e / N e`, and proves
   `isNKEigenvalue_subdivideEdges_iff` and `schrodingerEigval_subdivideEdges_eq` by induction over
   intermediate prefix subdivisions.
2. **Degree-2 cleaning boundary witness on $C_3$ (`cycleThree`,
   `cycleThree_no_simple_cleaned_graph`, `cycleThreeMetricGraph`,
   `bouquetGraph_one_vertexDegree_eq_two`)**: exhibits the 3-cycle where every vertex has degree
   `2`, proves that no nonempty simple graph with no degree-2 vertices and minimum degree `≥ 2`
   preserves `|V| - |E| = 0`, and shows on `MetricGraph` that suppressing two degree-2 vertices of
   a 3-cycle reaches the 1-vertex self-loop bouquet `bouquetGraph 1` whose single vertex still has
   `vertexDegree () = 2`.

## Main declarations

- `subdivideEdges`, `subdivideEdges_def`, `subdivideEdges_edgeLen`,
  `isNKEigenvalue_subdivideEdges_iff`, `schrodingerEigval_subdivideEdges_eq`
- `cycleThree`, `cycleThree_degree_eq_two`, `cycleThree_euler_eq_zero`,
  `cycleThree_no_simple_cleaned_graph`, `cycleThreeMetricGraph`,
  `cycleThreeMetricGraph_vertexDegree_eq_two`, `bouquetGraph_one_vertexDegree_eq_two`

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Section 4, lines 373–400):
- Lines 391–400 (extended graphs obtained by subdividing edges into equal sub-edges):
  `subdivideEdges`, `subdivideEdges_edgeLen`, `isNKEigenvalue_subdivideEdges_iff`,
  `schrodingerEigval_subdivideEdges_eq`.
- Lines 373–389 (degree-2 cleaning boundary on cycles): `cycleThree`,
  `cycleThree_no_simple_cleaned_graph`, `cycleThreeMetricGraph`,
  `bouquetGraph_one_vertexDegree_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_09116

open MetricGraph Set SimpleGraph

universe u v

/-! ### 1. Iterated Uniform Edge Subdivision `subdivideEdges` -/

section SubdivideEdges

/-- Extended metric multigraph obtained from `G` by subdividing each bounded edge `e` uniformly
into `N e : ℕ+` sub-edges of equal length `G.edgeLen e / N e`. -/
@[expose] noncomputable def subdivideEdges {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (N : BEdge → ℕ+) :
    MetricGraph (V ⊕ Σ e : BEdge, Fin ((N e : ℕ) - 1)) (Σ e : BEdge, Fin (N e : ℕ)) Empty where
  src p := if hj : p.2.1 = 0 then .inl (G.src p.1)
    else .inr ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩
  tgt p := if hj : p.2.1 + 1 = (N p.1 : ℕ) then .inl (G.tgt p.1)
    else .inr ⟨p.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩
  edgeLenPos p :=
    ⟨G.edgeLen p.1 / (N p.1 : ℝ), div_pos (G.edgeLen_pos p.1) (Nat.cast_pos.mpr (N p.1).pos)⟩
  rayOrigin := Empty.elim

/-- Definitional unfolding of `subdivideEdges`. -/
theorem subdivideEdges_def {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ+) :
    subdivideEdges G N =
      ⟨fun p ↦ if hj : p.2.1 = 0 then .inl (G.src p.1)
        else .inr ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩,
       fun p ↦ if hj : p.2.1 + 1 = (N p.1 : ℕ) then .inl (G.tgt p.1)
        else .inr ⟨p.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩,
       fun p ↦ ⟨G.edgeLen p.1 / (N p.1 : ℝ),
        div_pos (G.edgeLen_pos p.1) (Nat.cast_pos.mpr (N p.1).pos)⟩, Empty.elim⟩ := rfl

@[simp]
theorem subdivideEdges_edgeLen {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ+)
    (p : Σ e : BEdge, Fin (N e : ℕ)) :
    (subdivideEdges G N).edgeLen p = G.edgeLen p.1 / (N p.1 : ℝ) := rfl

private noncomputable def partialSubdivideEdges {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (N M : BEdge → ℕ+) (hM : ∀ e, M e ≤ N e) :
    MetricGraph (V ⊕ Σ e : BEdge, Fin ((M e : ℕ) - 1)) (Σ e : BEdge, Fin (M e : ℕ)) Empty where
  src p := if hj : p.2.1 = 0 then .inl (G.src p.1)
    else .inr ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩
  tgt p := if hj : p.2.1 + 1 = (M p.1 : ℕ) then .inl (G.tgt p.1)
    else .inr ⟨p.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩
  edgeLenPos p :=
    if p.2.1 + 1 = (M p.1 : ℕ) then
      ⟨((N p.1 : ℕ) - (M p.1 : ℕ) + 1 : ℝ) * (G.edgeLen p.1 / (N p.1 : ℝ)), by
        have hle : (M p.1 : ℝ) ≤ (N p.1 : ℝ) := Nat.cast_le.mpr (hM p.1)
        exact mul_pos (by linarith) (div_pos (G.edgeLen_pos p.1) (Nat.cast_pos.mpr (N p.1).pos))⟩
    else ⟨G.edgeLen p.1 / (N p.1 : ℝ), div_pos (G.edgeLen_pos p.1) (Nat.cast_pos.mpr (N p.1).pos)⟩
  rayOrigin := Empty.elim

private noncomputable def partialSubdivideStepM {BEdge : Type*}
    (M : BEdge → ℕ+) (e₀ : BEdge) : BEdge → ℕ+ := by
  classical exact fun e ↦ if e = e₀ then ⟨(M e₀ : ℕ) + 1, Nat.succ_pos _⟩ else M e

@[simp]
private lemma partialSubdivideStepM_coe_self {BEdge : Type*} (M : BEdge → ℕ+) (e₀ : BEdge) :
    ((partialSubdivideStepM M e₀ e₀ : ℕ+) : ℕ) = (M e₀ : ℕ) + 1 := by simp [partialSubdivideStepM]

@[simp]
private lemma partialSubdivideStepM_coe_of_ne {BEdge : Type*} (M : BEdge → ℕ+) {e e₀ : BEdge}
    (hne : e ≠ e₀) : ((partialSubdivideStepM M e₀ e : ℕ+) : ℕ) = (M e : ℕ) := by
  simp [partialSubdivideStepM, hne]

private noncomputable def partialSubdivideStepVEquiv {V BEdge : Type*}
    (M : BEdge → ℕ+) (e₀ : BEdge) :
    Option (V ⊕ Σ e : BEdge, Fin ((M e : ℕ) - 1)) ≃
      (V ⊕ Σ e : BEdge, Fin ((partialSubdivideStepM M e₀ e : ℕ) - 1)) := by
  classical
  exact
    { toFun := fun
        | none => .inr ⟨e₀, ⟨(M e₀ : ℕ) - 1, by simp⟩⟩
        | some (.inl v) => .inl v
        | some (.inr ⟨e, j⟩) => .inr ⟨e, ⟨j.1, by
            by_cases h : e = e₀; · subst h; have := j.2; simp; omega
            simp [h, j.2]⟩⟩
      invFun := fun
        | .inl v => some (.inl v)
        | .inr ⟨e, j⟩ => if he : e = e₀ ∧ j.1 = (M e₀ : ℕ) - 1 then none
            else some (.inr ⟨e, ⟨j.1, by
              have hj := j.2; by_cases h : e = e₀
              · subst h; simp only [partialSubdivideStepM_coe_self] at hj
                have : j.1 ≠ (M e : ℕ) - 1 := fun hq ↦ he ⟨rfl, hq⟩; omega
              · simp only [partialSubdivideStepM_coe_of_ne M h] at hj; exact hj⟩⟩)
      left_inv := fun
        | none => by simp
        | some (.inl v) => rfl
        | some (.inr ⟨e, j⟩) => by
            have hj : ¬ (e = e₀ ∧ j.1 = (M e₀ : ℕ) - 1) := by
              rintro ⟨rfl, hq⟩; have := j.2; omega
            simp [hj]
      right_inv := fun
        | .inl v => rfl
        | .inr ⟨e, j⟩ => by
            by_cases he : e = e₀ ∧ j.1 = (M e₀ : ℕ) - 1
            · have he' := he; rcases he with ⟨rfl, hq⟩; simp only [he']
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hq]))))
            · simp [he] }

private noncomputable def partialSubdivideStepBEdgeEquiv {BEdge : Type*}
    (M : BEdge → ℕ+) (e₀ : BEdge) :
    SubdivideEdgeIdx (⟨e₀, ⟨(M e₀ : ℕ) - 1, Nat.sub_lt (M e₀).pos Nat.one_pos⟩⟩ :
      Σ e : BEdge, Fin (M e : ℕ)) ≃
      (Σ e : BEdge, Fin (partialSubdivideStepM M e₀ e : ℕ)) := by
  classical
  exact
    { toFun := fun
        | .inr false => ⟨e₀, ⟨(M e₀ : ℕ) - 1, by simp⟩⟩
        | .inr true => ⟨e₀, ⟨(M e₀ : ℕ), by simp⟩⟩
        | .inl ⟨⟨e, j⟩, _⟩ => ⟨e, ⟨j.1, by
            by_cases h : e = e₀; · subst h; simp
            simp [h, j.2]⟩⟩
      invFun := fun q ↦
        if hq : q.1 = e₀ ∧ q.2.1 = (M e₀ : ℕ) - 1 then .inr false
        else if hq2 : q.1 = e₀ ∧ q.2.1 = (M e₀ : ℕ) then .inr true
        else .inl ⟨⟨q.1, ⟨q.2.1, by
          cases q with | mk e j => cases j with | mk j hq' =>
          have hq_not : ¬ (e = e₀ ∧ j = (M e₀ : ℕ) - 1) := hq
          have hq2_not : ¬ (e = e₀ ∧ j = (M e₀ : ℕ)) := hq2
          by_cases h : e = e₀
          · subst h
            have hq_lt : j < (M e : ℕ) + 1 := by simpa [partialSubdivideStepM_coe_self] using hq'
            have h2 : j ≠ (M e : ℕ) := fun h' ↦ hq2_not ⟨rfl, h'⟩
            exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hq_lt) h2
          · simp only [partialSubdivideStepM_coe_of_ne M h] at hq'; exact hq'⟩⟩, by
          rcases q with ⟨e, j⟩; intro heq
          have h1 : e = e₀ := congrArg Sigma.fst heq; subst h1
          exact hq ⟨rfl, congrArg (fun z : Σ e, Fin (M e : ℕ) ↦ z.2.1) heq⟩⟩
      left_inv := fun
        | .inl ⟨⟨e, j⟩, hp⟩ => by
            have hne1 : ¬ (e = e₀ ∧ j.1 = (M e₀ : ℕ) - 1) := by
              rintro ⟨rfl, h2⟩; exact hp (Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
            have hne2 : ¬ (e = e₀ ∧ j.1 = (M e₀ : ℕ)) := by
              rintro ⟨rfl, _⟩; have := j.2; omega
            simp [hne1, hne2]
        | .inr false => by simp
        | .inr true => by
            have hne1 : (M e₀ : ℕ) ≠ (M e₀ : ℕ) - 1 := by have := (M e₀).pos; omega
            simp [hne1]
      right_inv := fun ⟨e, j⟩ ↦ by
        by_cases hq : e = e₀ ∧ j.1 = (M e₀ : ℕ) - 1
        · have hq' := hq; rcases hq with ⟨rfl, hq⟩; simp only [hq']
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hq])))
        · by_cases hq2 : e = e₀ ∧ j.1 = (M e₀ : ℕ)
          · have hq2' := hq2; rcases hq2 with ⟨rfl, hq2⟩
            have hne1 : (M e : ℕ) ≠ (M e : ℕ) - 1 := by have := (M e).pos; omega
            simp only [hq2', hne1, ↓reduceDIte, and_self]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hq2.symm))
          · simp [hq, hq2] }

private def partialSubdivideBaseCombIso {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (N : BEdge → ℕ+) (h1 : ∀ e, (1 : ℕ+) ≤ N e) :
    (partialSubdivideEdges G N (fun _ ↦ 1) h1).CombIso G where
  vEquiv := { toFun := fun | .inl v => v | .inr x => Fin.elim0 x.2, invFun := .inl
              left_inv := fun | .inl _ => rfl | .inr x => Fin.elim0 x.2
              right_inv := fun _ ↦ rfl }
  bEdgeEquiv := { toFun := fun p ↦ p.1, invFun := fun e ↦ ⟨e, ⟨0, Nat.zero_lt_one⟩⟩
                  left_inv := fun ⟨e, j⟩ ↦
                    Sigma.ext rfl (heq_of_eq (Fin.ext (by have := j.2; simp at *; omega)))
                  right_inv := fun _ ↦ rfl }
  rayEquiv := Equiv.refl Empty
  edgeLen_eq p := by
    have hp0 : p.2.1 = 0 := Nat.lt_one_iff.mp p.2.2
    have hN0 : (N p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N p.1).pos.ne'
    dsimp only [partialSubdivideEdges]; rw [edgeLen_def, edgeLen_def]
    simp only [PNat.val_ofNat, hp0, zero_add, ↓reduceIte, Nat.cast_one, sub_add_cancel]
    exact (mul_div_cancel₀ (G.edgeLen p.1) hN0).symm
  endpoints_eq p := by
    have hp0 : p.2.1 = 0 := Nat.lt_one_iff.mp p.2.2
    dsimp only [partialSubdivideEdges]; simp only [hp0, zero_add]; rfl
  rayOrigin_eq r := r.elim

private def partialSubdivideTopCombIso {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (N : BEdge → ℕ+) :
    (partialSubdivideEdges G N N (fun _ ↦ le_rfl)).CombIso (subdivideEdges G N) where
  vEquiv := Equiv.refl _
  bEdgeEquiv := Equiv.refl _
  rayEquiv := Equiv.refl Empty
  edgeLen_eq p := by
    simp only [partialSubdivideEdges, subdivideEdges, edgeLen_def, Equiv.refl_apply]
    split_ifs <;> simp
  endpoints_eq _ := rfl
  rayOrigin_eq r := r.elim

private noncomputable def partialSubdivideStepCombIso {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (N M : BEdge → ℕ+) (hM : ∀ e, M e ≤ N e)
    (e₀ : BEdge) (hM' : ∀ e, partialSubdivideStepM M e₀ e ≤ N e)
    (ht₀ : (G.edgeLen e₀ / (N e₀ : ℝ)) ∈ Ioo 0 ((partialSubdivideEdges G N M hM).edgeLen
      ⟨e₀, ⟨(M e₀ : ℕ) - 1, Nat.sub_lt (M e₀).pos Nat.one_pos⟩⟩)) :
    ((partialSubdivideEdges G N M hM).subdivideEdge
      ⟨e₀, ⟨(M e₀ : ℕ) - 1, Nat.sub_lt (M e₀).pos Nat.one_pos⟩⟩
      (G.edgeLen e₀ / (N e₀ : ℝ)) ht₀).CombIso
      (partialSubdivideEdges G N (partialSubdivideStepM M e₀) hM') where
  vEquiv := partialSubdivideStepVEquiv M e₀
  bEdgeEquiv := partialSubdivideStepBEdgeEquiv M e₀
  rayEquiv := Equiv.refl Empty
  edgeLen_eq e' := by
    have hlast : (M e₀ : ℕ) - 1 + 1 = (M e₀ : ℕ) := Nat.sub_add_cancel (M e₀).pos
    have hne0 : (M e₀ : ℕ) - 1 ≠ (M e₀ : ℕ) := by have := (M e₀).pos; omega
    rcases e' with ⟨⟨e, j⟩, hp⟩ | (false | true)
    · rw [subdivideEdge_edgeLen_inl]
      dsimp only [partialSubdivideStepBEdgeEquiv, Equiv.coe_fn_mk, partialSubdivideEdges]
      rw [edgeLen_def, edgeLen_def]
      by_cases h1 : e = e₀
      · subst h1
        have hne : j.1 ≠ (M e : ℕ) - 1 := fun h2 ↦ hp (Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
        have hlt1 : j.1 + 1 ≠ (M e : ℕ) := by have := j.2; omega
        simp [hlt1, j.2.ne]
      · simp [h1]
    · rw [subdivideEdge_edgeLen_inr_false]
      simp [partialSubdivideStepBEdgeEquiv, partialSubdivideEdges, edgeLen_def, hne0]
    · rw [subdivideEdge_edgeLen_inr_true]
      simp only [partialSubdivideStepBEdgeEquiv, Equiv.coe_fn_mk, partialSubdivideEdges,
        edgeLen_def, hlast, partialSubdivideStepM_coe_self, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]; ring
  endpoints_eq e' := by
    have hlast : (M e₀ : ℕ) - 1 + 1 = (M e₀ : ℕ) := Nat.sub_add_cancel (M e₀).pos
    have hne0 : (M e₀ : ℕ) - 1 ≠ (M e₀ : ℕ) := by have := (M e₀).pos; omega
    rcases e' with ⟨⟨e, j⟩, hp⟩ | (false | true)
    · rw [subdivideEdge_src_inl, subdivideEdge_tgt_inl]
      congr 1
      · simp only [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv,
          Equiv.coe_fn_mk, partialSubdivideEdges]; split_ifs with h0 <;> simp
      · simp only [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv,
          Equiv.coe_fn_mk, partialSubdivideEdges]
        by_cases h1 : e = e₀
        · subst h1
          have hne : j.1 ≠ (M e : ℕ) - 1 := fun h2 ↦ hp (Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
          have hlt1 : j.1 + 1 ≠ (M e : ℕ) := by have := j.2; omega
          simp [hlt1, j.2.ne]
        · by_cases ha : (j : ℕ) + 1 = (M e : ℕ) <;>
            simp [ha, partialSubdivideStepM_coe_of_ne M h1]
    · rw [subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false]
      congr 1
      · simp only [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv,
          Equiv.coe_fn_mk, partialSubdivideEdges]; split_ifs with h0 <;> simp
      · simp [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv,
          partialSubdivideEdges, hne0]
    · rw [subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true]
      have h0 : (M e₀ : ℕ) ≠ 0 := (M e₀).pos.ne'
      congr 1
      · simp [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv, partialSubdivideEdges, h0]
      · simp [partialSubdivideStepBEdgeEquiv, partialSubdivideStepVEquiv,
          partialSubdivideEdges, hlast]
  rayOrigin_eq r := r.elim

private lemma partialSubdivideEdges_congr {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N M₁ M₂ : BEdge → ℕ+)
    (hM₁ : ∀ e, M₁ e ≤ N e) (hM₂ : ∀ e, M₂ e ≤ N e) (h_eq : M₁ = M₂) :
    (∀ lam : ℝ, IsNKEigenvalue (partialSubdivideEdges G N M₁ hM₁) lam ↔
      IsNKEigenvalue (partialSubdivideEdges G N M₂ hM₂) lam) ∧
    (∀ (j : ℕ),
      (partialSubdivideEdges G N M₁ hM₁).schrodingerEigval ∅ 0 0 j =
        (partialSubdivideEdges G N M₂ hM₂).schrodingerEigval ∅ 0 0 j) := by
  subst h_eq; exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩

private lemma partialSubdivideEdges_spec {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ+) :
    ∀ (k : ℕ) (M : BEdge → ℕ+) (hM : ∀ e, M e ≤ N e),
      (∑ e : BEdge, ((M e : ℕ) - 1)) = k →
      (∀ lam : ℝ, IsNKEigenvalue (partialSubdivideEdges G N M hM) lam ↔ IsNKEigenvalue G lam) ∧
      (∀ (j : ℕ),
        (partialSubdivideEdges G N M hM).schrodingerEigval ∅ 0 0 j =
          G.schrodingerEigval ∅ 0 0 j) := by
  classical
  intro k; induction k with
  | zero =>
    intro M hM hk
    have hM1 : M = fun _ ↦ 1 := by
      ext e
      have h0 : (M e : ℕ) - 1 = 0 := Finset.sum_eq_zero_iff.mp hk e (Finset.mem_univ e)
      have hpos := (M e).pos; exact Subtype.ext (by change (M e : ℕ) = 1; omega)
    subst hM1
    refine ⟨fun lam ↦ combIso_isNKEigenvalue_iff (partialSubdivideBaseCombIso G N hM) lam,
      fun j ↦ ?_⟩
    exact combIso_schrodingerEigval_eq (partialSubdivideBaseCombIso G N hM) j
  | succ k ih =>
    intro M hM hk
    have hex : ∃ e₀ : BEdge, 1 < (M e₀ : ℕ) := by
      by_contra hall; push Not at hall
      have h0 : ∑ e : BEdge, ((M e : ℕ) - 1) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by have := hall e; omega
      omega
    obtain ⟨e₀, he₀⟩ := hex
    let M₀ : BEdge → ℕ+ := fun e ↦ if e = e₀ then ⟨(M e₀ : ℕ) - 1, by omega⟩ else M e
    have hM₀ : ∀ e, M₀ e ≤ N e := fun e ↦ by
      by_cases h : e = e₀
      · subst h; simp only [M₀, ↓reduceIte]
        exact Subtype.mk_le_mk.mpr ((Nat.sub_le _ _).trans (hM e))
      · simp only [M₀, h, ↓reduceIte]; exact hM e
    have he₀lt : M₀ e₀ < N e₀ := by
      have hle : (M e₀ : ℕ) ≤ (N e₀ : ℕ) := hM e₀
      change ((M₀ e₀ : ℕ+) : ℕ) < (N e₀ : ℕ)
      simp only [M₀, ↓reduceIte, PNat.mk_coe]; omega
    have hk₀ : (∑ e : BEdge, ((M₀ e : ℕ) - 1)) = k := by
      have hsum : (∑ e : BEdge, ((M₀ e : ℕ) - 1)) + 1 = ∑ e : BEdge, ((M e : ℕ) - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        have hrest : ∑ e ∈ Finset.univ.erase e₀, ((M₀ e : ℕ) - 1) =
            ∑ e ∈ Finset.univ.erase e₀, ((M e : ℕ) - 1) :=
          Finset.sum_congr rfl fun e he ↦ by simp [M₀, Finset.ne_of_mem_erase he]
        rw [hrest]; simp only [M₀, ↓reduceIte, PNat.mk_coe]; omega
      omega
    obtain ⟨ih_nk, ih_eig⟩ := ih M₀ hM₀ hk₀
    have hM'_eq : partialSubdivideStepM M₀ e₀ = M := by
      ext e; by_cases h : e = e₀
      · subst h; simp only [partialSubdivideStepM, M₀, ↓reduceIte]
        exact Subtype.ext (by change (M e : ℕ) - 1 + 1 = (M e : ℕ); omega)
      · simp only [partialSubdivideStepM, M₀, h, ↓reduceIte]
    have hM' : ∀ e, partialSubdivideStepM M₀ e₀ e ≤ N e := hM'_eq ▸ hM
    let e_last : Σ e : BEdge, Fin (M₀ e : ℕ) :=
      ⟨e₀, ⟨(M₀ e₀ : ℕ) - 1, Nat.sub_lt (M₀ e₀).pos Nat.one_pos⟩⟩
    let t₀ : ℝ := G.edgeLen e₀ / (N e₀ : ℝ)
    have ht₀ : t₀ ∈ Ioo 0 ((partialSubdivideEdges G N M₀ hM₀).edgeLen e_last) := by
      have hpos : 0 < t₀ := div_pos (G.edgeLen_pos e₀) (Nat.cast_pos.mpr (N e₀).pos)
      have hlast : (M₀ e₀ : ℕ) - 1 + 1 = (M₀ e₀ : ℕ) := Nat.sub_add_cancel (M₀ e₀).pos
      have hlt : (M₀ e₀ : ℝ) + 1 ≤ (N e₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt he₀lt
      refine ⟨hpos, ?_⟩
      simp only [partialSubdivideEdges, e_last, edgeLen_def, hlast, ↓reduceIte]
      dsimp only [t₀, edgeLen_def] at hpos ⊢; nlinarith
    have hstep := partialSubdivideStepCombIso G N M₀ hM₀ e₀ hM' ht₀
    obtain ⟨hcongr_nk, hcongr_eig⟩ :=
      partialSubdivideEdges_congr G N (partialSubdivideStepM M₀ e₀) M hM' hM hM'_eq
    refine ⟨fun lam ↦ ?_, fun j ↦ ?_⟩
    · exact (hcongr_nk lam).symm.trans
        ((combIso_isNKEigenvalue_iff hstep lam).symm.trans
          ((isNKEigenvalue_subdivideEdge_iff _ e_last t₀ ht₀ lam).trans (ih_nk lam)))
    · exact (hcongr_eig j).symm.trans
        ((combIso_schrodingerEigval_eq hstep j).symm.trans
          ((schrodingerEigval_subdivideEdge_eq _ e_last t₀ ht₀ j).trans (ih_eig j)))

/-- **Iterated uniform edge-subdivision spectral invariance**: subdividing every edge `e` of `G`
uniformly into `N e : ℕ+` equal sub-edges preserves all Neumann–Kirchhoff eigenvalues. -/
theorem isNKEigenvalue_subdivideEdges_iff {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ+) (lam : ℝ) :
    IsNKEigenvalue (subdivideEdges G N) lam ↔ IsNKEigenvalue G lam :=
  (combIso_isNKEigenvalue_iff (partialSubdivideTopCombIso G N) lam).symm.trans
    ((partialSubdivideEdges_spec G N (∑ e : BEdge, ((N e : ℕ) - 1)) N
      (fun _ ↦ le_rfl) rfl).1 lam)

/-- **Iterated uniform edge-subdivision Courant–Fischer invariance**: subdividing every edge `e`
uniformly into `N e : ℕ+` equal sub-edges preserves every variational eigenvalue
`schrodingerEigval ∅ 0 0 k`. -/
theorem schrodingerEigval_subdivideEdges_eq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ+) (k : ℕ) :
    (subdivideEdges G N).schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k :=
  (combIso_schrodingerEigval_eq (partialSubdivideTopCombIso G N) k).symm.trans
    ((partialSubdivideEdges_spec G N (∑ e : BEdge, ((N e : ℕ) - 1)) N
      (fun _ ↦ le_rfl) rfl).2 k)

end SubdivideEdges

/-! ### 2. Degree-2 Cleaning Boundary Witness on Cycle $C_3$ -/

section CycleThreeBoundary

/-- The 3-cycle simple graph $C_3$ on `Fin 3`, where any two distinct vertices are adjacent. -/
@[expose] def cycleThree : SimpleGraph (Fin 3) := ⊤

/-- Every vertex of $C_3$ has combinatorial degree `2`. -/
theorem cycleThree_degree_eq_two (v : Fin 3) :
    have : DecidableRel cycleThree.Adj := inferInstanceAs (DecidableRel (· ≠ ·))
    cycleThree.degree v = 2 := by
  fin_cases v <;> decide

/-- The 3-cycle $C_3$ satisfies `|V| - |E| = 0`. -/
theorem cycleThree_euler_eq_zero :
    have : DecidableRel cycleThree.Adj := inferInstanceAs (DecidableRel (· ≠ ·))
    Fintype.card (Fin 3) - cycleThree.edgeFinset.card = 0 := by decide

/-- **Simple-graph obstruction to eliminating all degree-2 vertices on $C_3$**:
no nonempty finite simple graph on `Fin k` (`k ≥ 1`) with minimum degree `≥ 2` and no degree-2
vertices can have Euler characteristic `|V| - |E| = 0` (in fact `|V| - |E| < 0`). -/
theorem cycleThree_no_simple_cleaned_graph {k : ℕ} (hk : 1 ≤ k) (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (hdeg2 : ∀ v : Fin k, H.degree v ≠ 2)
    (hmin : ∀ v : Fin k, 2 ≤ H.degree v) : (k : ℤ) - (H.edgeFinset.card : ℤ) < 0 := by
  have hdeg3 : ∀ v : Fin k, 3 ≤ H.degree v := fun v ↦ by
    have h1 := hmin v; have h2 := hdeg2 v; omega
  have hsum : 3 * k ≤ ∑ v : Fin k, H.degree v := by
    calc 3 * k = ∑ _ : Fin k, 3 := by simp [mul_comm]
      _ ≤ ∑ v : Fin k, H.degree v := Finset.sum_le_sum fun v _ ↦ hdeg3 v
  have hhand := H.sum_degrees_eq_twice_card_edges
  omega

/-- Metric 3-cycle graph on `Fin 3` with three directed edges `0 → 1`, `1 → 2`, `2 → 0` of lengths
`ℓ₁, ℓ₂, ℓ₃ > 0`. -/
@[expose] def cycleThreeMetricGraph (ℓ₁ ℓ₂ ℓ₃ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    MetricGraph (Fin 3) (Fin 3) Empty :=
  ofEdgeLen (fun | 0 => 0 | 1 => 1 | 2 => 2) (fun | 0 => 1 | 1 => 2 | 2 => 0)
    (fun | 0 => ℓ₁ | 1 => ℓ₂ | 2 => ℓ₃) (fun | 0 => hℓ₁ | 1 => hℓ₂ | 2 => hℓ₃) Empty.elim

/-- Every vertex of `cycleThreeMetricGraph ℓ₁ ℓ₂ ℓ₃` has degree `2`. -/
theorem cycleThreeMetricGraph_vertexDegree_eq_two (ℓ₁ ℓ₂ ℓ₃ : ℝ)
    (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (v : Fin 3) :
    (cycleThreeMetricGraph ℓ₁ ℓ₂ ℓ₃ hℓ₁ hℓ₂ hℓ₃).vertexDegree v = 2 := by
  rw [vertexDegree_eq_card_filter_add]
  dsimp only [cycleThreeMetricGraph]
  simp only [ofEdgeLen_src, ofEdgeLen_tgt]
  fin_cases v <;> rfl

/-- The single vertex `()` of the 1-loop bouquet metric graph `bouquetGraph 1` (obtained after
suppressing two degree-2 vertices of a 3-cycle) still has `vertexDegree () = 2`. -/
theorem bouquetGraph_one_vertexDegree_eq_two (L : ℝ) (hL : 0 < L) :
    (bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)).vertexDegree () = 2 := by
  rw [vertexDegree_eq_card_filter_add]
  simp only [bouquetGraph_src, bouquetGraph_tgt]
  rfl

end CycleThreeBoundary

/-! ### 3. Iterated Degree-2 Vertex Cleaning (`\mathrm{clean}(\Gamma)`) -/

section IteratedDegreeTwoCleaning

/-- A vertex `v` of a rayless metric multigraph `G` is suppressible (cleanable) if it has degree
`2` and carries no self-loop (`main.tex` lines 373–389, Definition 1 & Theorem 4). -/
@[expose] def IsDegTwoSuppressible {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (v : V) :
    Prop :=
  G.vertexDegree v = 2 ∧ ∀ e : BEdge, ¬ (G.src e = v ∧ G.tgt e = v)

/-- Definitional unfolding of `IsDegTwoSuppressible G v`. -/
lemma isDegTwoSuppressible_def {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (v : V) :
    IsDegTwoSuppressible G v =
      (G.vertexDegree v = 2 ∧ ∀ e : BEdge, ¬ (G.src e = v ∧ G.tgt e = v)) :=
  rfl

private def incidHalfEdgeBEdge {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V} :
    G.IncidHalfEdge v → BEdge
  | .outEdge e _ => e
  | .inEdge e _ => e
  | .ray r _ => r.elim

private def incidHalfEdgeOther {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V} :
    G.IncidHalfEdge v → V
  | .outEdge e _ => G.tgt e
  | .inEdge e _ => G.src e
  | .ray r _ => r.elim

private lemma incidHalfEdgeOther_ne {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V}
    (hnoloop : ∀ e : BEdge, ¬ (G.src e = v ∧ G.tgt e = v)) (h : G.IncidHalfEdge v) :
    incidHalfEdgeOther h ≠ v := by
  cases h with
  | outEdge e hsrc => intro htgt; exact hnoloop e ⟨hsrc, htgt⟩
  | inEdge e htgt => intro hsrc; exact hnoloop e ⟨hsrc, htgt⟩
  | ray r _ => exact r.elim

private lemma incidHalfEdge_endpoints {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V}
    (h : G.IncidHalfEdge v) :
    s(G.src (incidHalfEdgeBEdge h), G.tgt (incidHalfEdgeBEdge h)) = s(incidHalfEdgeOther h, v) := by
  cases h with
  | outEdge e hsrc => dsimp [incidHalfEdgeBEdge, incidHalfEdgeOther]; rw [hsrc, Sym2.eq_swap]
  | inEdge e htgt => dsimp [incidHalfEdgeBEdge, incidHalfEdgeOther]; rw [htgt]
  | ray r _ => exact r.elim

private lemma incidHalfEdgeBEdge_ne {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V}
    (hnoloop : ∀ e : BEdge, ¬ (G.src e = v ∧ G.tgt e = v))
    {h₀ h₁ : G.IncidHalfEdge v} (hne : h₀ ≠ h₁) :
    incidHalfEdgeBEdge h₀ ≠ incidHalfEdgeBEdge h₁ := by
  cases h₀ with
  | ray r _ => exact r.elim
  | outEdge e₀ hsrc₀ =>
    cases h₁ with
    | ray r _ => exact r.elim
    | outEdge e₁ hsrc₁ =>
      intro heq; dsimp [incidHalfEdgeBEdge] at heq; subst heq; exact hne rfl
    | inEdge e₁ htgt₁ =>
      intro heq; dsimp [incidHalfEdgeBEdge] at heq; subst heq; exact hnoloop e₀ ⟨hsrc₀, htgt₁⟩
  | inEdge e₀ htgt₀ =>
    cases h₁ with
    | ray r _ => exact r.elim
    | outEdge e₁ hsrc₁ =>
      intro heq; dsimp [incidHalfEdgeBEdge] at heq; subst heq; exact hnoloop e₀ ⟨hsrc₁, htgt₀⟩
    | inEdge e₁ htgt₁ =>
      intro heq; dsimp [incidHalfEdgeBEdge] at heq; subst heq; exact hne rfl

private lemma exists_suppressDegreeTwo_data {V BEdge : Type*} [Finite BEdge]
    (G : MetricGraph V BEdge Empty) (v : V) (hv : IsDegTwoSuppressible G v) :
    ∃ (v₁ v₂ : V), v₁ ≠ v ∧ v₂ ≠ v ∧ ∃ (e₁ e₂ : BEdge),
      e₁ ≠ e₂ ∧
      s(G.src e₁, G.tgt e₁) = s(v₁, v) ∧
      s(G.src e₂, G.tgt e₂) = s(v, v₂) ∧
      ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v := by
  classical
  let _ : Fintype BEdge := Fintype.ofFinite BEdge
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm
  have hcard : Fintype.card (G.IncidHalfEdge v) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← G.vertexDegree_def]
    exact hv.1
  let eq2 : G.IncidHalfEdge v ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let h₀ := eq2.symm 0
  let h₁ := eq2.symm 1
  have hhne : h₀ ≠ h₁ := fun h ↦ by
    have := congrArg eq2 h
    simp [h₀, h₁] at this
  have hcov : ∀ h : G.IncidHalfEdge v, h = h₀ ∨ h = h₁ := by
    intro h
    have hi : eq2 h = 0 ∨ eq2 h = 1 := by
      generalize eq2 h = idx
      fin_cases idx <;> simp
    rcases hi with hi0 | hi1
    · left; exact eq2.injective (hi0.trans (eq2.apply_symm_apply 0).symm)
    · right; exact eq2.injective (hi1.trans (eq2.apply_symm_apply 1).symm)
  refine ⟨incidHalfEdgeOther h₀, incidHalfEdgeOther h₁,
    incidHalfEdgeOther_ne hv.2 h₀, incidHalfEdgeOther_ne hv.2 h₁,
    incidHalfEdgeBEdge h₀, incidHalfEdgeBEdge h₁,
    incidHalfEdgeBEdge_ne hv.2 hhne,
    incidHalfEdge_endpoints h₀,
    (incidHalfEdge_endpoints h₁).trans Sym2.eq_swap,
    fun e he1 he2 ↦ ⟨fun hsrc ↦ ?_, fun htgt ↦ ?_⟩⟩
  · rcases hcov (.outEdge e hsrc) with h | h
    · exact he1 (congrArg incidHalfEdgeBEdge h)
    · exact he2 (congrArg incidHalfEdgeBEdge h)
  · rcases hcov (.inEdge e htgt) with h | h
    · exact he1 (congrArg incidHalfEdgeBEdge h)
    · exact he2 (congrArg incidHalfEdgeBEdge h)

private noncomputable def suppressIncidHalfEdgeEquiv {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v)
    {w : V} (hw : w ≠ v) :
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).IncidHalfEdge ⟨w, hw⟩ ≃
      G.IncidHalfEdge w := by
  classical
  let G' := suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other
  have h1_alt : ∀ (e : BEdge) (a : V), s(G.src e, G.tgt e) = s(a, v) → a = w →
      G.src e = w ∨ G.tgt e = w := by
    intro e a hend haw
    rcases Sym2.eq_iff.mp hend with ⟨hs, _⟩ | ⟨_, ht⟩
    · left; exact hs.trans haw
    · right; exact ht.trans haw
  have h1_ne : ∀ (e : BEdge) (a : V), a ≠ v → s(G.src e, G.tgt e) = s(a, v) →
      G.src e ≠ G.tgt e := by
    intro e a ha hend hloop
    rw [hloop] at hend
    rcases Sym2.eq_iff.mp hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ha (h1.symm.trans h2)
    · exact ha (h2.symm.trans h1)
  let toOrig (e : BEdge) (a : V) (ha : a ≠ v) (hend : s(G.src e, G.tgt e) = s(a, v))
      (haw : a = w) : G.IncidHalfEdge w :=
    if hs : G.src e = w then .outEdge e hs
    else .inEdge e ((h1_alt e a hend haw).resolve_left hs)
  have h_e1_src_tgt : ∀ (h : G.src e₁ = w ∨ G.tgt e₁ = w), v₁ = w := by
    intro h
    rcases h with hs | ht
    · rcases Sym2.eq_iff.mp hend₁ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm.trans hs
      · exact (hw (h1.symm.trans hs).symm).elim
    · rcases Sym2.eq_iff.mp hend₁ with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (hw (h2.symm.trans ht).symm).elim
      · exact h2.symm.trans ht
  have h_e2_src_tgt : ∀ (h : G.src e₂ = w ∨ G.tgt e₂ = w), v₂ = w := by
    intro h
    rcases h with hs | ht
    · rcases Sym2.eq_iff.mp hend₂ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hw (h1.symm.trans hs).symm).elim
      · exact h1.symm.trans hs
    · rcases Sym2.eq_iff.mp hend₂ with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm.trans ht
      · exact (hw (h2.symm.trans ht).symm).elim
  exact
    { toFun := fun
        | .outEdge (.inl e) h => .outEdge e.1 (congrArg Subtype.val h)
        | .inEdge (.inl e) h => .inEdge e.1 (congrArg Subtype.val h)
        | .outEdge (.inr ()) h => toOrig e₁ v₁ hv₁ hend₁ (congrArg Subtype.val h)
        | .inEdge (.inr ()) h =>
            toOrig e₂ v₂ hv₂ (hend₂.trans Sym2.eq_swap) (congrArg Subtype.val h)
        | .ray r _ => r.elim
      invFun := fun
        | .outEdge e h =>
            if he1 : e = e₁ then
              .outEdge (.inr ()) (Subtype.ext (h_e1_src_tgt (Or.inl (he1 ▸ h))))
            else if he2 : e = e₂ then
              .inEdge (.inr ()) (Subtype.ext (h_e2_src_tgt (Or.inl (he2 ▸ h))))
            else .outEdge (.inl ⟨e, he1, he2⟩) (Subtype.ext h)
        | .inEdge e h =>
            if he1 : e = e₁ then
              .outEdge (.inr ()) (Subtype.ext (h_e1_src_tgt (Or.inr (he1 ▸ h))))
            else if he2 : e = e₂ then
              .inEdge (.inr ()) (Subtype.ext (h_e2_src_tgt (Or.inr (he2 ▸ h))))
            else .inEdge (.inl ⟨e, he1, he2⟩) (Subtype.ext h)
        | .ray r _ => r.elim
      left_inv := fun h ↦ by
        rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r, _⟩
        · rcases e with e | ⟨⟩
          · simp [e.2.1, e.2.2]
          · dsimp only [toOrig]
            split_ifs with hs <;> simp
        · rcases e with e | ⟨⟩
          · simp [e.2.1, e.2.2]
          · dsimp only [toOrig]
            split_ifs with hs <;> simp [he₁₂.symm]
        · exact r.elim
      right_inv := fun h ↦ by
        rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r, _⟩
        · by_cases he1 : e = e₁
          · subst e; simp [toOrig, he]
          · by_cases he2 : e = e₂
            · subst e; simp [toOrig, he, he₁₂.symm]
            · simp [he1, he2]
        · by_cases he1 : e = e₁
          · subst e
            have hns : ¬ G.src e₁ = w := fun hs ↦ h1_ne e₁ v₁ hv₁ hend₁ (hs.trans he.symm)
            simp [toOrig, hns]
          · by_cases he2 : e = e₂
            · subst e
              have hns : ¬ G.src e₂ = w := fun hs ↦
                h1_ne e₂ v₂ hv₂ (hend₂.trans Sym2.eq_swap) (hs.trans he.symm)
              simp [he₁₂.symm, toOrig, hns]
            · simp [he1, he2]
        · exact r.elim }

private lemma suppressDegreeTwoVertex_vertexDegree_eq {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v)
    {w : V} (hw : w ≠ v) :
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).vertexDegree ⟨w, hw⟩ =
      G.vertexDegree w :=
  Nat.card_congr
    (suppressIncidHalfEdgeEquiv G v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂ h_other hw)

private def walkEdgeCount {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    ∀ {a b : V}, G.Walk a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .consFwd _ _ _ q => walkEdgeCount q + 1
  | _, _, .consBwd _ _ _ q => walkEdgeCount q + 1

private lemma suppressDegreeTwoVertex_isPreconnected {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (hconn : G.IsPreconnected)
    (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v) :
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).IsPreconnected := by
  classical
  let G' := suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other
  have he1_ne_of_src_tgt {e : BEdge} (hs : G.src e ≠ v) (ht : G.tgt e ≠ v) :
      e ≠ e₁ ∧ e ≠ e₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; rcases Sym2.eq_iff.mp hend₁ with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ht h2
      · exact hs h1
    · subst h; rcases Sym2.eq_iff.mp hend₂ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hs h1
      · exact ht h2
  have hinc_cases {e : BEdge} {x : V} (hx : x ≠ v) (hv_e : G.src e = v ∨ G.tgt e = v)
      (hx_e : (G.src e = x ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = x)) :
      (e = e₁ ∧ x = v₁) ∨ (e = e₂ ∧ x = v₂) := by
    have he12 : e = e₁ ∨ e = e₂ := by
      by_contra hnot; push Not at hnot
      rcases hv_e with hs | ht
      · exact (h_other e hnot.1 hnot.2).1 hs
      · exact (h_other e hnot.1 hnot.2).2 ht
    rcases he12 with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rcases hx_e with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rcases Sym2.eq_iff.mp hend₁ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hs.symm.trans h1
        · exact (hx (hs.symm.trans h1)).elim
      · rcases Sym2.eq_iff.mp hend₁ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (hx (ht.symm.trans h2)).elim
        · exact ht.symm.trans h2
    · right; refine ⟨rfl, ?_⟩
      rcases hx_e with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rcases Sym2.eq_iff.mp hend₂ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hx (hs.symm.trans h1)).elim
        · exact hs.symm.trans h1
      · rcases Sym2.eq_iff.mp hend₂ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ht.symm.trans h2
        · exact (hx (ht.symm.trans h2)).elim
  have hbridge {a d : V} (ha : a ≠ v) (hd : d ≠ v)
      (ha_case : ∃ e, (e = e₁ ∧ a = v₁) ∨ (e = e₂ ∧ a = v₂))
      (hd_case : ∃ e', (e' = e₁ ∧ d = v₁) ∨ (e' = e₂ ∧ d = v₂)) :
      Nonempty (G'.Walk ⟨a, ha⟩ ⟨d, hd⟩) := by
    rcases ha_case with ⟨_, h1 | h1⟩ <;> rcases hd_case with ⟨_, h2 | h2⟩
    · have had : a = d := h1.2.trans h2.2.symm
      subst had; exact ⟨Walk.nil (G := G') ⟨a, ha⟩⟩
    · exact ⟨Walk.consFwd (G := G') (v := ⟨d, hd⟩) (.inr ())
        (Subtype.ext h1.2.symm) (Subtype.ext h2.2.symm) (Walk.nil (G := G') ⟨d, hd⟩)⟩
    · exact ⟨Walk.consBwd (G := G') (v := ⟨d, hd⟩) (.inr ())
        (Subtype.ext h1.2.symm) (Subtype.ext h2.2.symm) (Walk.nil (G := G') ⟨d, hd⟩)⟩
    · have had : a = d := h1.2.trans h2.2.symm
      subst had; exact ⟨Walk.nil (G := G') ⟨a, ha⟩⟩
  have hd_of_step {e' : BEdge} {d : V}
      (hstep : (G.src e' = v ∧ G.tgt e' = d) ∨ (G.tgt e' = v ∧ G.src e' = d)) : d ≠ v := by
    intro hdv
    have hloop : G.src e' = v ∧ G.tgt e' = v := by
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans hdv⟩
      · exact ⟨h2.trans hdv, h1⟩
    have he12 : e' = e₁ ∨ e' = e₂ := by
      by_contra hnot; push Not at hnot
      exact (h_other e' hnot.1 hnot.2).1 hloop.1
    rcases he12 with rfl | rfl
    · rcases Sym2.eq_iff.mp hend₁ with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hv₁ (h1'.symm.trans hloop.1)
      · exact hv₁ (h2'.symm.trans hloop.2)
    · rcases Sym2.eq_iff.mp hend₂ with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hv₂ (h2'.symm.trans hloop.2)
      · exact hv₂ (h1'.symm.trans hloop.1)
  have hwalk : ∀ (n : ℕ) {a b : V} (p : G.Walk a b),
      walkEdgeCount p ≤ n → ∀ (ha : a ≠ v) (hb : b ≠ v), Nonempty (G'.Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
    intro n; induction n with
    | zero =>
      intro a b p hp ha hb
      cases p with
      | nil _ => exact ⟨Walk.nil (G := G') ⟨a, ha⟩⟩
      | consFwd _ _ _ q | consBwd _ _ _ q => simp [walkEdgeCount] at hp
    | succ n ih =>
      intro a b p hp ha hb
      cases p with
      | nil _ => exact ⟨Walk.nil (G := G') ⟨a, ha⟩⟩
      | @consFwd _ c _ e hsrc htgt q =>
        simp only [walkEdgeCount] at hp
        by_cases hc : c = v
        · cases hc
          cases q with
          | nil _ => exact (hb rfl).elim
          | @consFwd _ d _ e' hsrc' htgt' q' =>
            simp only [walkEdgeCount] at hp
            have h1 := hinc_cases ha (Or.inr htgt) (Or.inl ⟨hsrc, htgt⟩)
            have hd := hd_of_step (Or.inl ⟨hsrc', htgt'⟩)
            have h2 := hinc_cases hd (Or.inl hsrc') (Or.inr ⟨hsrc', htgt'⟩)
            obtain ⟨w₁⟩ := hbridge ha hd ⟨e, h1⟩ ⟨e', h2⟩
            obtain ⟨w₂⟩ := ih q' (by omega) hd hb
            exact ⟨w₁.append w₂⟩
          | @consBwd _ d _ e' htgt' hsrc' q' =>
            simp only [walkEdgeCount] at hp
            have h1 := hinc_cases ha (Or.inr htgt) (Or.inl ⟨hsrc, htgt⟩)
            have hd := hd_of_step (Or.inr ⟨htgt', hsrc'⟩)
            have h2 := hinc_cases hd (Or.inr htgt') (Or.inl ⟨hsrc', htgt'⟩)
            obtain ⟨w₁⟩ := hbridge ha hd ⟨e, h1⟩ ⟨e', h2⟩
            obtain ⟨w₂⟩ := ih q' (by omega) hd hb
            exact ⟨w₁.append w₂⟩
        · obtain ⟨he1, he2⟩ := he1_ne_of_src_tgt (hsrc.symm ▸ ha) (htgt.symm ▸ hc)
          obtain ⟨w⟩ := ih q (by omega) hc hb
          exact ⟨Walk.consFwd (G := G') (v := ⟨c, hc⟩) (.inl ⟨e, he1, he2⟩)
            (Subtype.ext hsrc) (Subtype.ext htgt) w⟩
      | @consBwd _ c _ e htgt hsrc q =>
        simp only [walkEdgeCount] at hp
        by_cases hc : c = v
        · cases hc
          cases q with
          | nil _ => exact (hb rfl).elim
          | @consFwd _ d _ e' hsrc' htgt' q' =>
            simp only [walkEdgeCount] at hp
            have h1 := hinc_cases ha (Or.inl hsrc) (Or.inr ⟨hsrc, htgt⟩)
            have hd := hd_of_step (Or.inl ⟨hsrc', htgt'⟩)
            have h2 := hinc_cases hd (Or.inl hsrc') (Or.inr ⟨hsrc', htgt'⟩)
            obtain ⟨w₁⟩ := hbridge ha hd ⟨e, h1⟩ ⟨e', h2⟩
            obtain ⟨w₂⟩ := ih q' (by omega) hd hb
            exact ⟨w₁.append w₂⟩
          | @consBwd _ d _ e' htgt' hsrc' q' =>
            simp only [walkEdgeCount] at hp
            have h1 := hinc_cases ha (Or.inl hsrc) (Or.inr ⟨hsrc, htgt⟩)
            have hd := hd_of_step (Or.inr ⟨htgt', hsrc'⟩)
            have h2 := hinc_cases hd (Or.inr htgt') (Or.inl ⟨hsrc', htgt'⟩)
            obtain ⟨w₁⟩ := hbridge ha hd ⟨e, h1⟩ ⟨e', h2⟩
            obtain ⟨w₂⟩ := ih q' (by omega) hd hb
            exact ⟨w₁.append w₂⟩
        · obtain ⟨he1, he2⟩ := he1_ne_of_src_tgt (hsrc.symm ▸ hc) (htgt.symm ▸ ha)
          obtain ⟨w⟩ := ih q (by omega) hc hb
          exact ⟨Walk.consBwd (G := G') (v := ⟨c, hc⟩) (.inl ⟨e, he1, he2⟩)
            (Subtype.ext htgt) (Subtype.ext hsrc) w⟩
  intro u w
  obtain ⟨p⟩ := hconn u.1 w.1
  exact hwalk (walkEdgeCount p) p le_rfl u.2 w.2

/-- **Iterated degree-2 vertex cleaning (`\mathrm{clean}(\Gamma)`, Definition 1 & Theorem 4,
`main.tex` lines 373–389)**: repeatedly suppressing non-loop degree-2 vertices of any finite
rayless metric multigraph `G` terminates in a cleaned metric multigraph `G'` having no suppressible
degree-2 vertices, the exact same Neumann–Kirchhoff eigenvalues, and the exact same
Courant–Fischer variational eigenvalues `schrodingerEigval ∅ 0 0 k`. Moreover, if `G` is
walk-preconnected and possesses at least one vertex of degree `≠ 2`, then `G'` is also
walk-preconnected and possesses at least one vertex of degree `≠ 2`. -/
theorem exists_cleaned_metricGraph {V : Type u} {BEdge : Type v} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) :
    ∃ (V' : Type u) (BEdge' : Type v) (_ : Finite V') (_ : Fintype BEdge')
      (G' : MetricGraph V' BEdge' Empty),
      (∀ v' : V', ¬ IsDegTwoSuppressible G' v') ∧
      (∀ lam : ℝ, IsNKEigenvalue G' lam ↔ IsNKEigenvalue G lam) ∧
      (∀ k : ℕ, G'.schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k) ∧
      (G.IsPreconnected → G'.IsPreconnected) ∧
      ((∃ w : V, G.vertexDegree w ≠ 2) → ∃ w' : V', G'.vertexDegree w' ≠ 2) := by
  classical
  let _ := Fintype.ofFinite V
  have hind : ∀ (n : ℕ) {W : Type u} {E : Type v} [Fintype W] [Fintype E]
      (H : MetricGraph W E Empty), Fintype.card W ≤ n →
      ∃ (W' : Type u) (E' : Type v) (_ : Finite W') (_ : Fintype E')
        (H' : MetricGraph W' E' Empty),
        (∀ v' : W', ¬ IsDegTwoSuppressible H' v') ∧
        (∀ lam : ℝ, IsNKEigenvalue H' lam ↔ IsNKEigenvalue H lam) ∧
        (∀ k : ℕ, H'.schrodingerEigval ∅ 0 0 k = H.schrodingerEigval ∅ 0 0 k) ∧
        (H.IsPreconnected → H'.IsPreconnected) ∧
        ((∃ w : W, H.vertexDegree w ≠ 2) → ∃ w' : W', H'.vertexDegree w' ≠ 2) := by
    intro n
    induction n with
    | zero =>
      intro W E _ _ H hcard
      refine ⟨W, E, inferInstance, inferInstance, H, fun v hv ↦ ?_,
        fun _ ↦ Iff.rfl, fun _ ↦ rfl, id, id⟩
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    | succ n ih =>
      intro W E _ _ H hcard
      by_cases hex : ∃ v : W, IsDegTwoSuppressible H v
      · obtain ⟨v, hv⟩ := hex
        obtain ⟨v₁, v₂, hv₁, hv₂, e₁, e₂, he₁₂, hend₁, hend₂, h_other⟩ :=
          exists_suppressDegreeTwo_data H v hv
        let H₁ := suppressDegreeTwoVertex H v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other
        have hlt : Fintype.card {u : W // u ≠ v} < Fintype.card W :=
          Fintype.card_subtype_lt (fun h ↦ h rfl)
        obtain ⟨W', E', instW', instE', H', hclean, hnk, heig, hconn', hdeg'⟩ :=
          ih H₁ (by omega)
        refine ⟨W', E', instW', instE', H', hclean,
          fun lam ↦ (hnk lam).trans
            (isNKEigenvalue_suppress_degree_two_iff H v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂
              h_other lam),
          fun k ↦ (heig k).trans
            (schrodingerEigval_suppress_degree_two_eq H v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂
              h_other k),
          fun hpc ↦ hconn'
            (suppressDegreeTwoVertex_isPreconnected H hpc v v₁ v₂ hv₁ hv₂ e₁ e₂ hend₁ hend₂
              h_other),
          fun ⟨w, hw⟩ ↦ ?_⟩
        have hwv : w ≠ v := fun h ↦ hw (h ▸ hv.1)
        refine hdeg' ⟨⟨w, hwv⟩, ?_⟩
        rw [suppressDegreeTwoVertex_vertexDegree_eq H v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂
          h_other hwv]
        exact hw
      · push Not at hex
        exact ⟨W, E, inferInstance, inferInstance, H, hex,
          fun _ ↦ Iff.rfl, fun _ ↦ rfl, id, id⟩
  exact hind (Fintype.card V) G le_rfl

/-- On a walk-preconnected finite metric multigraph possessing at least one vertex of degree `≠ 2`,
the absence of suppressible non-loop degree-2 vertices implies that **every** vertex has degree
`≠ 2` (`main.tex` lines 373–389). -/
theorem forall_vertexDegree_ne_two_of_not_isDegTwoSuppressible {V BEdge : Type*}
    [Finite BEdge] (G : MetricGraph V BEdge Empty)
    (hconn : G.IsPreconnected) (hex : ∃ w : V, G.vertexDegree w ≠ 2)
    (hclean : ∀ v : V, ¬ IsDegTwoSuppressible G v) (v : V) :
    G.vertexDegree v ≠ 2 := by
  classical
  let _ := Fintype.ofFinite BEdge
  intro hdeg2
  have hloop_ex : ∃ e : BEdge, G.src e = v ∧ G.tgt e = v := by
    by_contra hno
    push Not at hno
    exact hclean v ⟨hdeg2, fun e h ↦ hno e h.1 h.2⟩
  obtain ⟨e₀, hsrc₀, htgt₀⟩ := hloop_ex
  obtain ⟨w, hw⟩ := hex
  have hvw : w ≠ v := fun h ↦ hw (h ▸ hdeg2)
  obtain ⟨p⟩ := hconn v w
  have hex_nonloop : ∃ e₁ : BEdge,
      (G.src e₁ = v ∧ G.tgt e₁ ≠ v) ∨ (G.tgt e₁ = v ∧ G.src e₁ ≠ v) := by
    have hwalk_ind : ∀ {a b : V} (q : G.Walk a b), a = v → b ≠ v →
        ∃ e₁ : BEdge, (G.src e₁ = v ∧ G.tgt e₁ ≠ v) ∨ (G.tgt e₁ = v ∧ G.src e₁ ≠ v) := by
      intro a b q
      induction q with
      | nil _ => intro ha hb; exact (hb ha).elim
      | @consFwd _ c _ e hsrc htgt q' ih =>
        intro ha hb
        by_cases hc : c = v
        · exact ih hc hb
        · exact ⟨e, Or.inl ⟨hsrc.trans ha, htgt.symm ▸ hc⟩⟩
      | @consBwd _ c _ e htgt hsrc q' ih =>
        intro ha hb
        by_cases hc : c = v
        · exact ih hc hb
        · exact ⟨e, Or.inr ⟨htgt.trans ha, hsrc.symm ▸ hc⟩⟩
    exact hwalk_ind p rfl hvw
  obtain ⟨e₁, hside⟩ := hex_nonloop
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm
  let a₀ : G.IncidHalfEdge v := .outEdge e₀ hsrc₀
  let a₁ : G.IncidHalfEdge v := .inEdge e₀ htgt₀
  have ha01 : a₀ ≠ a₁ := fun h ↦ nomatch h
  have ha2_ex : ∃ a₂ : G.IncidHalfEdge v, a₀ ≠ a₂ ∧ a₁ ≠ a₂ := by
    rcases hside with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · refine ⟨.outEdge e₁ hs, fun h ↦ ?_, fun h ↦ nomatch h⟩
      have he01 : e₀ = e₁ := congrArg incidHalfEdgeBEdge h
      exact ht (he01 ▸ htgt₀)
    · refine ⟨.inEdge e₁ ht, (fun h ↦ nomatch h), fun h ↦ ?_⟩
      have he01 : e₀ = e₁ := congrArg incidHalfEdgeBEdge h
      exact hs (he01 ▸ hsrc₀)
  obtain ⟨a₂, ha02, ha12⟩ := ha2_ex
  have hcard3 : 3 ≤ Fintype.card (G.IncidHalfEdge v) := by
    have hsub : ({a₀, a₁, a₂} : Finset (G.IncidHalfEdge v)).card ≤
        Fintype.card (G.IncidHalfEdge v) := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hsub
    · exact hsub
    · simp [ha12]
    · simp [ha01, ha02]
  rw [G.vertexDegree_def, Nat.card_eq_fintype_card] at hdeg2
  omega

/-- **Complete degree-2 cleaning theorem for non-cycle connected graphs (`main.tex` lines
373–389)**: every walk-preconnected finite rayless metric multigraph `G` with at least one vertex
of degree `≠ 2` admits a cleaned metric multigraph `G'` with **no** degree-2 vertices (`∀ v',
G'.vertexDegree v' ≠ 2`) and identical Neumann–Kirchhoff and Courant–Fischer spectra. -/
theorem exists_cleaned_metricGraph_of_isPreconnected_exists_deg_ne_two
    {V : Type u} {BEdge : Type v} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty)
    (hconn : G.IsPreconnected) (hex : ∃ w : V, G.vertexDegree w ≠ 2) :
    ∃ (V' : Type u) (BEdge' : Type v) (_ : Finite V') (_ : Fintype BEdge')
      (G' : MetricGraph V' BEdge' Empty),
      (∀ v' : V', G'.vertexDegree v' ≠ 2) ∧
      (∀ lam : ℝ, IsNKEigenvalue G' lam ↔ IsNKEigenvalue G lam) ∧
      (∀ k : ℕ, G'.schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k) := by
  obtain ⟨V', BEdge', instV', instE', G', hclean, hnk, heig, hconn', hdeg'⟩ :=
    exists_cleaned_metricGraph G
  exact ⟨V', BEdge', instV', instE', G',
    forall_vertexDegree_ne_two_of_not_isDegTwoSuppressible G' (hconn' hconn) (hdeg' hex) hclean,
    hnk, heig⟩

end IteratedDegreeTwoCleaning

end Papers.arxiv_2312_09116
