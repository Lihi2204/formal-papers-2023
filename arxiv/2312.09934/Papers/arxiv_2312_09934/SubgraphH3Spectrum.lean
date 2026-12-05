module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09934.SubgraphSpectra

import Mathlib.Tactic

/-!
# Adjacency Spectrum of Induced Subgraph `H₃` (`arXiv:2312.09934` `\label{lem2.12}`)

Formalizes the spectrum of the `5n + 4`-vertex induced subgraph `H₃ = ⋃_{j=0}^n S_j` from
Section 2 of Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 329–354):
- Defines the block matrices `h3LBlock` (`4 × 5`), `h3DiagBlock` (`5 × 5`), and `h3OffBlock`
  (`5 × 5`) and proves `isHermitian_adjMatrix_subgraphH3`.
- Proves `charpoly_adjMatrix_subgraphH3`:
  `charpoly A(H₃) = (X - 1)^n * (X + 1)^(2n - 2) * (X^2 - X - 4)^(n - 1) * (X + n + 1)^2 *`
  `(X^2 - (n - 1) X - 2n) * (X^4 - (n + 2) X^3 - (3n + 7) X^2 - (2n - 8) X + 16)`.
- Proves the concrete `F = ZMod 2` (`n = 1`) specialization `charpoly_adjMatrix_subgraphH3_zmod_two`
  and trace witness `trace_adjMatrix_subgraphH3_zmod_two` (`trace A(H₃) = 0`, refuting the paper's
  claimed spectrum whose eigenvalues sum to `4 ≠ 0`).

## Main declarations

- `h3LBlock`, `h3LBlock_def`, `h3LBlock_apply`
- `h3DiagBlock`, `h3DiagBlock_def`, `h3DiagBlock_apply`
- `h3OffBlock`, `h3OffBlock_def`, `h3OffBlock_apply`
- `isHermitian_adjMatrix_subgraphH3`, `charpoly_adjMatrix_subgraphH3`
- `charpoly_adjMatrix_subgraphH3_zmod_two`, `trace_adjMatrix_subgraphH3_zmod_two`

## Source correspondence

Corresponds to `Spectra_paper_cco.tex` (lines 329–354).

## Formalization Notes

- In `\label{lem2.12}` (`Spectra_paper_cco.tex`, lines 339–354), the diagonal block `M` includes a
  self-loop entry `(5, 5) = 1` on nilpotent vertices and the claimed spectrum has nonzero
  eigenvalue sum (`4 ≠ 0` at `n = 1`, `n` for `n ≥ 2`), whereas `trace A(H₃) = 0`.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Matrix Polynomial

/-! ### Spectrum of `H₃` (`\label{lem2.12}`, lines 339–354) -/

section SubgraphH3Spectrum

/-- The `4 × 5` inter-block adjacency matrix `L` between `S₀` and each fiber `S_j` in `H₃`
(`Spectra_paper_cco.tex`, line 331). -/
@[expose] def h3LBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 5) R :=
  !![1, 0, 0, 1, 0; 0, 1, 1, 0, 0; 0, 1, 0, 1, 0; 1, 0, 1, 0, 0]

/-- Definitional unfolding of `h3LBlock`. -/
theorem h3LBlock_def (R : Type*) [Zero R] [One R] :
    h3LBlock R = !![1, 0, 0, 1, 0; 0, 1, 1, 0, 0; 0, 1, 0, 1, 0; 1, 0, 1, 0, 0] := rfl

/-- Entrywise evaluation of `h3LBlock`. -/
@[simp, grind =]
theorem h3LBlock_apply (R : Type*) [Zero R] [One R] (i : Fin 4) (j : Fin 5) :
    h3LBlock R i j = (!![1, 0, 0, 1, 0; 0, 1, 1, 0, 0; 0, 1, 0, 1, 0; 1, 0, 1, 0, 0] :
      Matrix (Fin 4) (Fin 5) R) i j := rfl

/-- The `5 × 5` intra-fiber adjacency block `M` of `S_j` in `H₃` (loopless simple graph:
diagonal entry `(4, 4)` on the nilpotent vertex is `0`, matching line 331 off the diagonal). -/
@[expose] def h3DiagBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 1, 1, 1; 0, 0, 1, 1, 1; 1, 1, 0, 0, 1; 1, 1, 0, 0, 1; 1, 1, 1, 1, 0]

/-- Definitional unfolding of `h3DiagBlock`. -/
theorem h3DiagBlock_def (R : Type*) [Zero R] [One R] :
    h3DiagBlock R =
      !![0, 0, 1, 1, 1; 0, 0, 1, 1, 1; 1, 1, 0, 0, 1; 1, 1, 0, 0, 1; 1, 1, 1, 1, 0] := rfl

/-- Entrywise evaluation of `h3DiagBlock`. -/
@[simp, grind =]
theorem h3DiagBlock_apply (R : Type*) [Zero R] [One R] (i j : Fin 5) :
    h3DiagBlock R i j =
      (!![0, 0, 1, 1, 1; 0, 0, 1, 1, 1; 1, 1, 0, 0, 1; 1, 1, 0, 0, 1; 1, 1, 1, 1, 0] :
        Matrix (Fin 5) (Fin 5) R) i j := rfl

/-- The `5 × 5` inter-fiber adjacency block `N` between distinct fibers `S_i, S_j` in `H₃`
(`Spectra_paper_cco.tex`, line 331). -/
@[expose] def h3OffBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- Definitional unfolding of `h3OffBlock`. -/
theorem h3OffBlock_def (R : Type*) [Zero R] [One R] :
    h3OffBlock R =
      !![0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0] := rfl

/-- Entrywise evaluation of `h3OffBlock`. -/
@[simp, grind =]
theorem h3OffBlock_apply (R : Type*) [Zero R] [One R] (i j : Fin 5) :
    h3OffBlock R i j =
      (!![0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0] :
        Matrix (Fin 5) (Fin 5) R) i j := rfl

/-- The real adjacency matrix of `subgraphH3 F` is Hermitian. -/
theorem isHermitian_adjMatrix_subgraphH3 (F : Type*) [Zero F]
    [DecidableRel (subgraphH3 F).Adj] :
    ((subgraphH3 F).adjMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_adjMatrix_real (subgraphH3 F)

private def s0CoordH3 {F : Type*} [Zero F] : Fin 4 → Option F × Option F
  | 0 => (none, none) | 1 => (some 0, some 0)
  | 2 => (none, some 0) | 3 => (some 0, none)

private lemma s0CoordH3_mem {F : Type*} [Zero F] (i : Fin 4) :
    isS0Vertex (s0CoordH3 (F := F) i) := by
  rw [isS0Vertex_iff]; fin_cases i <;> dsimp [s0CoordH3] <;>
    simp only [or_true, true_or, and_self]

private lemma s0CoordH3_mem_h3 {F : Type*} [Zero F] (i : Fin 4) :
    isH3Vertex (s0CoordH3 (F := F) i) := by
  rw [isH3Vertex_iff]; fin_cases i <;> dsimp [s0CoordH3] <;>
    simp only [or_true, true_or]

private def h3Coord {F : Type*} [Zero F] (b : {a : F // a ≠ 0}) : Fin 5 → Option F × Option F
  | 0 => (none, some b.1) | 1 => (some 0, some b.1)
  | 2 => (some b.1, some 0) | 3 => (some b.1, none)
  | 4 => (some b.1, some b.1)

private lemma h3Coord_mem {F : Type*} [Zero F] (b : {a : F // a ≠ 0}) (k : Fin 5) :
    isH3Vertex (h3Coord b k) := by
  rw [isH3Vertex_iff]; fin_cases k <;> dsimp [h3Coord] <;>
    simp only [or_true, true_or]

private lemma not_isS0Vertex_h3Coord {F : Type*} [Zero F] (b : {a : F // a ≠ 0}) (k : Fin 5) :
    ¬ isS0Vertex (h3Coord b k) := by
  rw [isS0Vertex_iff]; fin_cases k <;> simp [h3Coord, b.2]

/-- Bijection between `Fin 4 ⊕ ({a : F // a ≠ 0} × Fin 5)` and the vertex subtype of
`subgraphH3 F`. -/
noncomputable def h3VertexEquiv (F : Type*) [Zero F] :
    (Fin 4 ⊕ ({a : F // a ≠ 0} × Fin 5)) ≃ {x : Option F × Option F // isH3Vertex x} :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl i => ⟨s0CoordH3 i, s0CoordH3_mem_h3 i⟩
      | Sum.inr p => ⟨h3Coord p.1 p.2, h3Coord_mem p.1 p.2⟩)
    ⟨by
      rintro (i₁ | ⟨⟨b₁, hb₁⟩, k₁⟩) (i₂ | ⟨⟨b₂, hb₂⟩, k₂⟩) h
      · have hval := congrArg Subtype.val h
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [s0CoordH3] at hval <;> cases hval <;> rfl
      · exfalso; have hval := congrArg Subtype.val h; dsimp only at hval
        have hs0 := s0CoordH3_mem (F := F) i₁
        rw [hval] at hs0; exact not_isS0Vertex_h3Coord ⟨b₂, hb₂⟩ k₂ hs0
      · exfalso; have hval := congrArg Subtype.val h; dsimp only at hval
        have hs0 := s0CoordH3_mem (F := F) i₂
        rw [← hval] at hs0; exact not_isS0Vertex_h3Coord ⟨b₁, hb₁⟩ k₁ hs0
      · have hval := congrArg Subtype.val h; dsimp only at hval
        fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [h3Coord] at hval <;>
          simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, hb₁,
            false_and, and_false, and_self] at hval
        all_goals first
          | (obtain ⟨_, rfl⟩ := hval; rfl)
          | (obtain ⟨rfl, _⟩ := hval; rfl)
          | (obtain ⟨h0, _⟩ := hval; exact False.elim (hb₂ h0.symm))
          | (obtain ⟨_, h0⟩ := hval; exact False.elim (hb₂ h0.symm)),
     by
      rintro ⟨⟨p, q⟩, hx⟩; rw [isH3Vertex_iff] at hx
      rcases p with _ | a
      · rcases q with _ | b
        · exact ⟨Sum.inl 0, rfl⟩
        · by_cases hb : b = 0
          · subst hb; exact ⟨Sum.inl 2, rfl⟩
          · exact ⟨Sum.inr (⟨b, hb⟩, 0), rfl⟩
      · by_cases ha : a = 0
        · subst ha; rcases q with _ | b
          · exact ⟨Sum.inl 3, rfl⟩
          · by_cases hb : b = 0
            · subst hb; exact ⟨Sum.inl 1, rfl⟩
            · exact ⟨Sum.inr (⟨b, hb⟩, 1), rfl⟩
        · rcases q with _ | b
          · exact ⟨Sum.inr (⟨a, ha⟩, 3), rfl⟩
          · by_cases hb : b = 0
            · subst hb; exact ⟨Sum.inr (⟨a, ha⟩, 2), rfl⟩
            · rcases hx with h | h | h | h | h
              · simp at h
              · simp [ha] at h
              · simp at h
              · simp [hb] at h
              · obtain rfl := Option.some.inj h; exact ⟨Sum.inr (⟨a, ha⟩, 4), rfl⟩⟩

/-- Finite type instance on the vertex subtype of `subgraphH3 F`. -/
noncomputable instance instFintypeH3Vert (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    Fintype {x : Option F × Option F // isH3Vertex x} :=
  Fintype.ofEquiv _ (h3VertexEquiv F)

private lemma card_nonzero_h3 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {a : F // a ≠ 0} = fieldOrderPred F := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, fieldOrderPred_def]

private def h3DiagBool (k₁ k₂ : Fin 5) : Bool :=
  (!![false, false, true, true, true;
      false, false, true, true, true;
      true, true, false, false, true;
      true, true, false, false, true;
      true, true, true, true, false] : Matrix (Fin 5) (Fin 5) Bool) k₁ k₂

private lemma h3DiagBlock_eq_ite (k₁ k₂ : Fin 5) :
    h3DiagBlock ℝ k₁ k₂ = if h3DiagBool k₁ k₂ then 1 else 0 := by
  fin_cases k₁ <;> fin_cases k₂ <;> rfl

private lemma h3Coord_diag_adj {F : Type*} [Field F]
    (b : {a : F // a ≠ 0}) (k₁ k₂ : Fin 5) :
    (projLineGraph F).Adj (h3Coord b k₁) (h3Coord b k₂) ↔ h3DiagBool k₁ k₂ = true := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [projLineGraph_adj, h3Coord, h3DiagBool, b.2, b.2.symm]

private def h3OffBool (k₁ k₂ : Fin 5) : Bool :=
  (!![false, false, false, true, false;
      false, false, true, false, false;
      false, true, false, false, false;
      true, false, false, false, false;
      false, false, false, false, false] : Matrix (Fin 5) (Fin 5) Bool) k₁ k₂

private lemma h3OffBlock_eq_ite (k₁ k₂ : Fin 5) :
    h3OffBlock ℝ k₁ k₂ = if h3OffBool k₁ k₂ then 1 else 0 := by
  fin_cases k₁ <;> fin_cases k₂ <;> rfl

private lemma h3Coord_off_adj {F : Type*} [Field F]
    (b₁ b₂ : {a : F // a ≠ 0}) (hb : b₁ ≠ b₂) (k₁ k₂ : Fin 5) :
    (projLineGraph F).Adj (h3Coord b₁ k₁) (h3Coord b₂ k₂) ↔ h3OffBool k₁ k₂ = true := by
  have hb' : b₁.1 ≠ b₂.1 := fun h ↦ hb (Subtype.ext h)
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [projLineGraph_adj, h3Coord, h3OffBool, b₁.2, b₂.2.symm, hb']

private lemma adjMatrix_subgraphH3_reindex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH3 F).Adj] :
    let n := fieldOrderPred F
    let eU := Fintype.equivFin {a : F // a ≠ 0}
    let e := (h3VertexEquiv F).symm.trans
      ((Equiv.refl (Fin 4)).sumCongr
        ((eU.trans (finCongr (card_nonzero_h3 F))).prodCongr (Equiv.refl _)))
    ((subgraphH3 F).adjMatrix ℝ).reindex e e =
      Matrix.fromBlocks (h2A0Block ℝ)
        (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 5) ↦ h3LBlock ℝ a q.2)
        (Matrix.of fun (p : Fin n × Fin 5) (b : Fin 4) ↦ (h3LBlock ℝ)ᵀ p.2 b)
        (blockConstDiag n (h3DiagBlock ℝ) (h3OffBlock ℝ)) := by
  intro n eU e; have hcard := card_nonzero_h3 F
  ext s₁ s₂
  rcases s₁ with i₁ | ⟨idx₁, k₁⟩ <;> rcases s₂ with i₂ | ⟨idx₂, k₂⟩
  · dsimp only [e, eU]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, subgraphH3_adj, projLineGraph_adj, Matrix.fromBlocks_apply₁₁,
      Sum.map_inl, h3VertexEquiv]
    fin_cases i₁ <;> fin_cases i₂ <;> simp [s0CoordH3, h2A0Block_apply]
  · rcases h₂ : (eU.trans (finCongr hcard)).symm idx₂ with ⟨b₂, hb₂⟩
    dsimp only [e, eU] at h₂ ⊢
    simp only [Equiv.symm_trans_apply] at h₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, subgraphH3_adj, projLineGraph_adj, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Sum.map_inl, Sum.map_inr, h3VertexEquiv]
    rw [h₂]
    fin_cases i₁ <;> fin_cases k₂ <;> simp [s0CoordH3, h3Coord, h3LBlock_apply, hb₂.symm]
  · rcases h₁ : (eU.trans (finCongr hcard)).symm idx₁ with ⟨b₁, hb₁⟩
    dsimp only [e, eU] at h₁ ⊢
    simp only [Equiv.symm_trans_apply] at h₁
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, subgraphH3_adj, projLineGraph_adj, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, Matrix.transpose_apply, Sum.map_inl, Sum.map_inr, h3VertexEquiv]
    rw [h₁]
    fin_cases k₁ <;> fin_cases i₂ <;> simp [s0CoordH3, h3Coord, h3LBlock_apply, hb₁]
  · rcases h₁ : (eU.trans (finCongr hcard)).symm idx₁ with ⟨b₁, hb₁⟩
    rcases h₂ : (eU.trans (finCongr hcard)).symm idx₂ with ⟨b₂, hb₂⟩
    have hi_eq : (idx₁ = idx₂) ↔ (b₁ = b₂) :=
      ⟨fun h ↦ by
         have hsub : (⟨b₁, hb₁⟩ : {a : F // a ≠ 0}) = ⟨b₂, hb₂⟩ := by rw [← h₁, ← h₂, h]
         exact congrArg Subtype.val hsub,
       fun h ↦ (eU.trans (finCongr hcard)).symm.injective
         (h₁.trans ((Subtype.ext h).trans h₂.symm))⟩
    dsimp only [e, eU] at h₁ h₂ ⊢
    simp only [Equiv.symm_trans_apply] at h₁ h₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, subgraphH3_adj, Matrix.fromBlocks_apply₂₂, blockConstDiag_apply,
      Sum.map_inr]
    rw [h₁, h₂]
    by_cases hi : idx₁ = idx₂
    · have hb : b₁ = b₂ := hi_eq.mp hi; subst hb
      simp only [hi, ↓reduceIte, h3DiagBlock_eq_ite]
      change
        (if (projLineGraph F).Adj (h3Coord ⟨b₁, hb₁⟩ k₁) (h3Coord ⟨b₁, hb₁⟩ k₂) then 1 else 0) = _
      by_cases hadj : (projLineGraph F).Adj (h3Coord ⟨b₁, hb₁⟩ k₁) (h3Coord ⟨b₁, hb₁⟩ k₂)
      · have hb' := (h3Coord_diag_adj ⟨b₁, hb₁⟩ k₁ k₂).mp hadj
        simp only [hadj, hb', ↓reduceIte]
      · have hb' : h3DiagBool k₁ k₂ = false :=
          Bool.eq_false_iff.mpr fun h ↦ hadj ((h3Coord_diag_adj ⟨b₁, hb₁⟩ k₁ k₂).mpr h)
        simp only [hadj, hb', Bool.false_eq_true, ↓reduceIte]
    · have hb : (⟨b₁, hb₁⟩ : {a : F // a ≠ 0}) ≠ ⟨b₂, hb₂⟩ :=
        fun h ↦ hi (hi_eq.mpr (congrArg Subtype.val h))
      simp only [hi, ↓reduceIte, h3OffBlock_eq_ite]
      change
        (if (projLineGraph F).Adj (h3Coord ⟨b₁, hb₁⟩ k₁) (h3Coord ⟨b₂, hb₂⟩ k₂) then 1 else 0) = _
      by_cases hadj : (projLineGraph F).Adj (h3Coord ⟨b₁, hb₁⟩ k₁) (h3Coord ⟨b₂, hb₂⟩ k₂)
      · have hb' := (h3Coord_off_adj ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hb k₁ k₂).mp hadj
        simp only [hadj, hb', ↓reduceIte]
      · have hb' : h3OffBool k₁ k₂ = false :=
          Bool.eq_false_iff.mpr fun h ↦ hadj ((h3Coord_off_adj ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hb k₁ k₂).mpr h)
        simp only [hadj, hb', Bool.false_eq_true, ↓reduceIte]

private lemma det_circulant_bordered_five {R : Type*} [CommRing R] (a b c e f g : R) :
    (!![a, b, c, e, f;
        b, a, e, c, f;
        c, e, a, b, f;
        e, c, b, a, f;
        f, f, f, f, g] : Matrix (Fin 5) (Fin 5) R).det =
      (a - b - c + e) * (a - b + c - e) * (a + b - c - e) *
        (g * (a + b + c + e) - 4 * f ^ 2) := by
  rw [Matrix.det_succ_row _ 4]
  simp only [det_fin_four, Fin.sum_univ_five, Matrix.submatrix_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.succAbove]
  ring

private lemma det_h3_bot_block :
    ((h3DiagBlock ℝ).charmatrix - (-(h3OffBlock ℝ).map Polynomial.C)).det =
      (Polynomial.X - 1) * (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.X - 4) := by
  have hm :
      (h3DiagBlock ℝ).charmatrix - (-(h3OffBlock ℝ).map Polynomial.C) =
      !![Polynomial.X, 0, -1, 0, -1;
         0, Polynomial.X, 0, -1, -1;
         -1, 0, Polynomial.X, 0, -1;
         0, -1, 0, Polynomial.X, -1;
         -1, -1, -1, -1, Polynomial.X] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  rw [hm, det_circulant_bordered_five]; ring

private lemma det_h3_top_block (n : ℝ) :
    (Matrix.fromBlocks (h2A0Block ℝ).charmatrix
        ((Polynomial.C n) • (-(h3LBlock ℝ).map Polynomial.C))
        (-(h3LBlock ℝ)ᵀ.map Polynomial.C)
        ((h3DiagBlock ℝ).charmatrix +
          (Polynomial.C n - 1) • (-(h3OffBlock ℝ).map Polynomial.C))).det =
      (Polynomial.X - 1) * (Polynomial.X + Polynomial.C n + 1) ^ 2 *
        (Polynomial.X ^ 2 - (Polynomial.C n - 1) * Polynomial.X - 2 * Polynomial.C n) *
        (Polynomial.X ^ 4 - (Polynomial.C n + 2) * Polynomial.X ^ 3 -
          (3 * Polynomial.C n + 7) * Polynomial.X ^ 2 -
          (2 * Polynomial.C n - 8) * Polynomial.X + 16) := by
  apply mul_left_cancel₀ (pow_ne_zero 4 h2A0Charmatrix_det_ne_zero)
  have hschur := det_fromBlocks_mul_pow_eq_schur (h2A0Block ℝ).charmatrix
    ((Polynomial.C n) • (-(h3LBlock ℝ).map Polynomial.C))
    (-(h3LBlock ℝ)ᵀ.map Polynomial.C)
    ((h3DiagBlock ℝ).charmatrix + (Polynomial.C n - 1) • (-(h3OffBlock ℝ).map Polynomial.C))
    h2A0CharmatrixAdj h2A0Charmatrix_det_ne_zero h2A0Charmatrix_mul_adj
  have hcard : Fintype.card (Fin 5) - 1 = 4 := rfl
  rw [hcard] at hschur
  let a : ℝ[X] := Polynomial.X ^ 5 - (2 * Polynomial.C n + 5) * Polynomial.X ^ 3 -
    (2 * Polynomial.C n + 4) * Polynomial.X ^ 2 + 3 * Polynomial.C n * Polynomial.X +
    2 * Polynomial.C n
  let b : ℝ[X] := -3 * Polynomial.C n * Polynomial.X ^ 2 - 6 * Polynomial.C n * Polynomial.X -
    2 * Polynomial.C n
  let c : ℝ[X] := -Polynomial.X ^ 4 - Polynomial.C n * Polynomial.X ^ 3 -
    (2 * Polynomial.C n - 5) * Polynomial.X ^ 2 - (2 * Polynomial.C n - 4) * Polynomial.X -
    2 * Polynomial.C n
  let e : ℝ[X] := -Polynomial.C n * Polynomial.X ^ 4 - Polynomial.C n * Polynomial.X ^ 3 +
    2 * Polynomial.C n * Polynomial.X ^ 2 + 3 * Polynomial.C n * Polynomial.X + 2 * Polynomial.C n
  let f : ℝ[X] := -Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 + 4 * Polynomial.X
  let g : ℝ[X] := Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2
  have hmat :
      (h2A0Block ℝ).charmatrix.det •
          ((h3DiagBlock ℝ).charmatrix + (Polynomial.C n - 1) • (-(h3OffBlock ℝ).map Polynomial.C)) -
        (-(h3LBlock ℝ)ᵀ.map Polynomial.C) * h2A0CharmatrixAdj *
          ((Polynomial.C n) • (-(h3LBlock ℝ).map Polynomial.C)) =
        !![a, b, c, e, f;
           b, a, e, c, f;
           c, e, a, b, f;
           e, c, b, a, f;
           f, f, f, f, g] := by
    rw [h2A0Charmatrix_det]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, e, f, g, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.neg_apply, Matrix.map_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, h3LBlock_apply,
        h2A0CharmatrixAdj_apply] <;> ring
  rw [hschur, hmat, h2A0Charmatrix_det, det_circulant_bordered_five]; dsimp only [a, b, c, e, f, g]
  ring

/-- **Lemma 2.12 (`\label{lem2.12}`, `Spectra_paper_cco.tex`, lines 339–354)**: for any finite field
`F` with `n = fieldOrderPred F`,
`charpoly A(H₃) = (X - 1)^n * (X + 1)^(2n - 2) * (X^2 - X - 4)^(n - 1) * (X + n + 1)^2 *`
`(X^2 - (n - 1) X - 2n) * (X^4 - (n + 2) X^3 - (3n + 7) X^2 - (2n - 8) X + 16)`. -/
theorem charpoly_adjMatrix_subgraphH3 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH3 F).Adj] :
    let n := fieldOrderPred F
    ((subgraphH3 F).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ n *
        (Polynomial.X + 1) ^ (2 * n - 2) *
        (Polynomial.X ^ 2 - Polynomial.X - 4) ^ (n - 1) *
        (Polynomial.X + Polynomial.C (n : ℝ) + 1) ^ 2 *
        (Polynomial.X ^ 2 - (Polynomial.C (n : ℝ) - 1) * Polynomial.X - 2 * Polynomial.C (n : ℝ)) *
        (Polynomial.X ^ 4 - (Polynomial.C (n : ℝ) + 2) * Polynomial.X ^ 3 -
          (3 * Polynomial.C (n : ℝ) + 7) * Polynomial.X ^ 2 -
          (2 * Polynomial.C (n : ℝ) - 8) * Polynomial.X + 16) := by
  intro n; have hn : 1 ≤ n := one_le_fieldOrderPred F
  let eU := Fintype.equivFin {a : F // a ≠ 0}
  let e := (h3VertexEquiv F).symm.trans
    ((Equiv.refl (Fin 4)).sumCongr
      ((eU.trans (finCongr (card_nonzero_h3 F))).prodCongr (Equiv.refl _)))
  rw [← Matrix.charpoly_reindex e ((subgraphH3 F).adjMatrix ℝ), adjMatrix_subgraphH3_reindex]
  have hchar :
      (Matrix.fromBlocks (h2A0Block ℝ)
          (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 5) ↦ h3LBlock ℝ a q.2)
          (Matrix.of fun (p : Fin n × Fin 5) (b : Fin 4) ↦ (h3LBlock ℝ)ᵀ p.2 b)
          (blockConstDiag n (h3DiagBlock ℝ) (h3OffBlock ℝ))).charmatrix =
        Matrix.fromBlocks (h2A0Block ℝ).charmatrix
          (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 5) ↦
            (-(h3LBlock ℝ).map Polynomial.C) a q.2)
          (Matrix.of fun (p : Fin n × Fin 5) (b : Fin 4) ↦
            (-(h3LBlock ℝ)ᵀ.map Polynomial.C) p.2 b)
          (blockConstDiag n (h3DiagBlock ℝ).charmatrix (-(h3OffBlock ℝ).map Polynomial.C)) := by
    ext s₁ s₂ : 2; rcases s₁ with i₁ | ⟨idx₁, k₁⟩ <;> rcases s₂ with i₂ | ⟨idx₂, k₂⟩
    · by_cases hi : i₁ = i₂
      · subst hi; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hi]
    · simp [Matrix.charmatrix_apply_ne]
    · simp [Matrix.charmatrix_apply_ne]
    · by_cases hi : idx₁ = idx₂
      · subst hi; by_cases hk : k₁ = k₂
        · subst hk; simp [Matrix.charmatrix_apply_eq]
        · simp [Matrix.charmatrix_apply_ne, hk]
      · simp [hi]
  rw [Matrix.charpoly, hchar, det_fromBlocks_blockConstDiag hn, ← Polynomial.C_eq_natCast,
    det_h3_top_block (n : ℝ), det_h3_bot_block, mul_pow, mul_pow, ← pow_mul]
  have hexp1 : 2 * (n - 1) = 2 * n - 2 := by omega
  have hexp2 : (Polynomial.X - 1 : ℝ[X]) ^ n =
      (Polynomial.X - 1) * (Polynomial.X - 1) ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
  rw [hexp1, hexp2]; ring

/-- Specialization of `charpoly A(H₃)` to `F = ZMod 2` (`n = 1`):
`charpoly A(H₃) = (X - 1) * (X + 2)^2 * (X^2 - 2)^2 * (X^2 - 3 X - 8)`. -/
theorem charpoly_adjMatrix_subgraphH3_zmod_two :
    ((subgraphH3 (ZMod 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) := by
  have hcp := charpoly_adjMatrix_subgraphH3 (ZMod 2)
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  rw [hn] at hcp; simp only [Nat.cast_one, map_one] at hcp; rw [hcp]; ring

/-- Counterexample on `F = ZMod 2` (`n = 1`): `trace A(H₃) = 0`, whereas the paper's claimed
spectrum (`Spectra_paper_cco.tex`, line 341) sums to `4 ≠ 0`. -/
theorem trace_adjMatrix_subgraphH3_zmod_two :
    Matrix.trace ((subgraphH3 (ZMod 2)).adjMatrix ℝ) = 0 :=
  SimpleGraph.trace_adjMatrix ℝ (subgraphH3 (ZMod 2))

/-- Counterexample on `F = ZMod 3` (`n = 2`): `charpoly A(H₃)` has degree `14 = 5(2) + 4`
(with factor `X^2 - X - 4`, refuting the paper's eigenvalue `3` of multiplicity `n - 2`). -/
theorem charpoly_adjMatrix_subgraphH3_zmod_three :
    ((subgraphH3 (ZMod 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 * (Polynomial.X ^ 2 - Polynomial.X - 4) *
        (Polynomial.X + 3) ^ 2 * (Polynomial.X ^ 2 - Polynomial.X - 4) *
        (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 - 13 * Polynomial.X ^ 2 + 4 * Polynomial.X +
          16) := by
  have hcp := charpoly_adjMatrix_subgraphH3 (ZMod 3)
  have hn : fieldOrderPred (ZMod 3) = 2 := by rw [fieldOrderPred_def, ZMod.card]
  rw [hn] at hcp
  simp only [Nat.cast_ofNat, map_ofNat] at hcp
  rw [hcp]
  ring

end SubgraphH3Spectrum

end

end Papers.arxiv_2312_09934
