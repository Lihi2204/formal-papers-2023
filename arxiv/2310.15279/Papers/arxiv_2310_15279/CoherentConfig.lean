module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.SudokuSymmetry
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coherent Configuration and Adjacency Algebra for Rectangular-Box Sudoku

Formalization of Section 3 (`\label{sec:aa}`, `linear-sudoku-arxiv3.tex` lines 610--1070) of
Dukes and Nimegeers (`arXiv:2310.15279v3`), under standard Lean axioms, re-exporting
`Papers.arxiv_2310_15279.EdgeRelations` and `Papers.arxiv_2310_15279.SudokuSymmetry`:
- Re-exported edge relations & Table 2 degrees (`EdgeRelations`): 0-indexed `edgeRelIdx`
  (`r : Fin 69` = $R_{r.1 + 1}$ in Figure 3), `edgeRel`, `edgeRelAdj`, `sudokuAdjacencyAlgebra`,
  `edgeRelSourceType`, `edgeRelDegree`, `card_edgeRel_row_eq`, and `sum_edgeRelAdj_row`.
- Re-exported symmetry group & Proposition 3.1 (`SudokuSymmetry`): `SudokuSymGroup`
  ($\Gamma_{hw}$), `SudokuSymGroup.toHostAut`, `edgeStructureConst`,
  `edgeRelAdj_mul_eq_sum_structureConst`, `edgeRelTranspose`, `transpose_edgeRelAdj`,
  `one_eq_sum_diag_edgeRelAdj`, `edgeRel_injective`, `isCoherentConfig_edgeRel`,
  `isCoherentBasis_edgeRelAdj`, `isCoherentAlgebra_sudokuAdjacencyAlgebra`, and
  `finrank_sudokuAdjacencyAlgebra`.
- Proposition 3.2 (`\label{prop:struct-linear}`, lines 952--960): `exists_mvPoly_structureConst`
  (row choices in $\{0, 1, h-2, h-1, h, n-2h, n-h, n\}$, column choices in
  $\{0, 1, w-2, w-1, w, n-2w, n-w, n\}$, symbol choices in $\{0, 1, n-2, n-1, n\}$, and box
  choices as products from $\{0, 1, h-2, h-1, h\}$ and $\{0, 1, w-2, w-1, w\}$).
- Proposition 3.3: `normalMatrix_eq_edgeRelAdj` and
  `normalMatrix_mem_sudokuAdjacencyAlgebra`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Proposition 3.2: polynomiality and degree bound for structure constants -/

private def twoPtClass {m : ℕ} (x : Fin m) : Fin 3 :=
  if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2

private def embed01 {m : ℕ} (hm : 2 ≤ m) (b : Fin 2) : Fin m := ⟨b.1, by omega⟩
private def fin2To3 (b : Fin 2) : Fin 3 := ⟨b.1, by omega⟩

private lemma twoPtClass_embed01 {m : ℕ} (hm : 2 ≤ m) (b : Fin 2) :
    twoPtClass (embed01 hm b) = fin2To3 b := by fin_cases b <;> rfl

private lemma eqBit_embed01_left {m : ℕ} (hm : 2 ≤ m) (b : Fin 2) (x : Fin m) :
    eqBit (embed01 hm b) x = eqBit (fin2To3 b) (twoPtClass x) := by
  fin_cases b <;> simp only [eqBit_def, embed01, fin2To3, twoPtClass, Fin.ext_iff] <;>
    split_ifs <;> omega

private lemma eqBit_embed01_right {m : ℕ} (hm : 2 ≤ m) (x : Fin m) (b : Fin 2) :
    eqBit x (embed01 hm b) = eqBit (twoPtClass x) (fin2To3 b) := by
  rw [eqBit_symm, eqBit_embed01_left, eqBit_symm]

private lemma card_filter_twoPtClass {m : ℕ} (hm : 2 ≤ m) (a : Fin 3) :
    (Finset.univ.filter (fun x : Fin m ↦ twoPtClass x = a)).card =
      match a.1 with | 0 => 1 | 1 => 1 | _ => m - 2 := by
  let z₀ : Fin m := ⟨0, by omega⟩; let z₁ : Fin m := ⟨1, by omega⟩
  fin_cases a <;> dsimp only
  · rw [show (Finset.univ.filter fun x : Fin m ↦ twoPtClass x = ⟨0, _⟩) = {z₀} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        twoPtClass, Fin.ext_iff, z₀]; split_ifs <;> omega]; simp
  · rw [show (Finset.univ.filter fun x : Fin m ↦ twoPtClass x = ⟨1, _⟩) = {z₁} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        twoPtClass, Fin.ext_iff, z₁]; split_ifs <;> omega]; simp
  · rw [show (Finset.univ.filter fun x : Fin m ↦ twoPtClass x = ⟨2, _⟩) = Finset.univ \ {z₀, z₁} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, twoPtClass, Fin.ext_iff, z₀, z₁]
      split_ifs <;> omega, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (show z₀ ≠ z₁ by simp [z₀, z₁, Fin.ext_iff])]
    rfl

private def mapEdgeCoord {α₁ β₁ α₂ β₂ : Type*} (f : α₁ → α₂) (g : β₁ → β₂)
    (x : EdgeCoord α₁ β₁) : EdgeCoord α₂ β₂ :=
  (x.1, (f x.2.1.1, g x.2.1.2), (f x.2.2.1, g x.2.2.2))

private lemma eqBit_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) :
    eqBit u v = if eqBit u.1 v.1 = 0 ∧ eqBit u.2 v.2 = 0 then 0 else 1 := by
  simp only [eqBit_def, Prod.ext_iff]; by_cases h1 : u.1 = v.1 <;>
    by_cases h2 : u.2 = v.2 <;> simp [h1, h2]

private lemma coordRelCode_embed_left {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (x₀ : EdgeCoord (Fin 2) (Fin 2)) (y : EdgeCoord (Fin w) (Fin h)) :
    coordRelCode (mapEdgeCoord (embed01 hw) (embed01 hh) x₀) y =
      coordRelCode (mapEdgeCoord fin2To3 fin2To3 x₀) (mapEdgeCoord twoPtClass twoPtClass y) := by
  rcases x₀ with ⟨t₁, ⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨t₂, ⟨_, _⟩, ⟨_, _⟩⟩
  fin_cases t₁ <;> fin_cases t₂ <;> simp [mapEdgeCoord, coordRelCode_def, rowCoordRel_def,
    colCoordRel_def, boxCoordRel_def, eqBit_pair_eq, eqBit_embed01_left]

private lemma coordRelCode_embed_right {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (y : EdgeCoord (Fin w) (Fin h)) (z₀ : EdgeCoord (Fin 2) (Fin 2)) :
    coordRelCode y (mapEdgeCoord (embed01 hw) (embed01 hh) z₀) =
      coordRelCode (mapEdgeCoord twoPtClass twoPtClass y) (mapEdgeCoord fin2To3 fin2To3 z₀) := by
  rcases y with ⟨t₁, ⟨_, _⟩, ⟨_, _⟩⟩; rcases z₀ with ⟨t₂, ⟨_, _⟩, ⟨_, _⟩⟩
  fin_cases t₁ <;> fin_cases t₂ <;> simp [mapEdgeCoord, coordRelCode_def, rowCoordRel_def,
    colCoordRel_def, boxCoordRel_def, eqBit_pair_eq, eqBit_embed01_right]

private noncomputable def twoPtPoly (v : Fin 2) (a : Fin 3) : MvPolynomial (Fin 2) ℤ :=
  match a.1 with | 0 => 1 | 1 => 1 | _ => MvPolynomial.X v - MvPolynomial.C 2

private lemma degreeOf_twoPtPoly_le (v u : Fin 2) (a : Fin 3) :
    (twoPtPoly v a).degreeOf u ≤ if u = v then 1 else 0 := by
  fin_cases a <;> dsimp only [twoPtPoly]
  · simp
  · simp
  · exact (MvPolynomial.degreeOf_sub_le u _ _).trans
      (by rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]; omega)

private lemma eval_twoPtPoly {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (a : Fin 3) :
    MvPolynomial.eval ![↑h, ↑w] (twoPtPoly 0 a) =
      ((Finset.univ.filter (fun q : Fin h ↦ twoPtClass q = a)).card : ℤ) ∧
    MvPolynomial.eval ![↑h, ↑w] (twoPtPoly 1 a) =
      ((Finset.univ.filter (fun p : Fin w ↦ twoPtClass p = a)).card : ℤ) := by
  rw [card_filter_twoPtClass hh, card_filter_twoPtClass hw]
  fin_cases a <;> simp [twoPtPoly, Nat.cast_sub hh, Nat.cast_sub hw]

/-- Proposition 3.2 (`\label{prop:struct-linear}`, `linear-sudoku-arxiv3.tex`, lines 952--960):
in the coherent configuration defined by $\Gamma_{hw}$, every structure constant $p_{ij}^k$ is given
for $h, w \ge 2$ by a polynomial in $\mathbb{Z}[h, w]$ of degree at most $2$ in each variable
(built from factors of degree at most $1$ corresponding to row counts in
$\{0, 1, h-2, h-1, h, n-2h, n-h, n\}$, column counts in $\{0, 1, w-2, w-1, w, n-2w, n-w, n\}$,
symbol counts in $\{0, 1, n-2, n-1, n\}$, and box counts in
$\{0, 1, h-2, h-1, h\} \times \{0, 1, w-2, w-1, w\}$). -/
theorem exists_mvPoly_structureConst (i j k : Fin 69) :
    ∃ P : MvPolynomial (Fin 2) ℤ,
      P.degreeOf 0 ≤ 2 ∧ P.degreeOf 1 ≤ 2 ∧
      ∀ h w : ℕ, 2 ≤ h → 2 ≤ w →
        MvPolynomial.eval ![↑h, ↑w] P = (edgeStructureConst h w i j k : ℤ) := by
  obtain ⟨⟨e₁₀, e₂₀⟩, he₀⟩ := edgeRel_nonempty (h := 2) (w := 2) le_rfl le_rfl k
  let x₀ := edgeCoordEquiv 2 2 e₁₀; let z₀ := edgeCoordEquiv 2 2 e₂₀
  let x₃ := mapEdgeCoord fin2To3 fin2To3 x₀; let z₃ := mapEdgeCoord fin2To3 fin2To3 z₀
  let ci := RelCode.ofFin i; let cj := RelCode.ofFin j
  let term (c : EdgeCoord (Fin 3) (Fin 3)) : MvPolynomial (Fin 2) ℤ :=
    if coordRelCode x₃ c = ci ∧ coordRelCode c z₃ = cj then
      twoPtPoly 1 c.2.1.1 * twoPtPoly 0 c.2.1.2 * twoPtPoly 1 c.2.2.1 * twoPtPoly 0 c.2.2.2
    else 0
  have hdeg (v : Fin 2) : (∑ c : EdgeCoord (Fin 3) (Fin 3), term c).degreeOf v ≤ 2 :=
    Finset.induction_on Finset.univ (by simp) fun c s hcs ih ↦ by
      rw [Finset.sum_insert hcs]; refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ?_ ih)
      dsimp only [term]; split_ifs
      · have m1 := MvPolynomial.degreeOf_mul_le v
          (twoPtPoly 1 c.2.1.1 * twoPtPoly 0 c.2.1.2 * twoPtPoly 1 c.2.2.1) (twoPtPoly 0 c.2.2.2)
        have m2 := MvPolynomial.degreeOf_mul_le v
          (twoPtPoly 1 c.2.1.1 * twoPtPoly 0 c.2.1.2) (twoPtPoly 1 c.2.2.1)
        have m3 := MvPolynomial.degreeOf_mul_le v (twoPtPoly 1 c.2.1.1) (twoPtPoly 0 c.2.1.2)
        have h4 : (if v = 1 then 1 else 0) + (if v = 0 then 1 else 0) +
            (if v = 1 then 1 else 0) + (if v = 0 then 1 else 0) = 2 := by fin_cases v <;> decide
        linarith [degreeOf_twoPtPoly_le 1 v c.2.1.1, degreeOf_twoPtPoly_le 0 v c.2.1.2,
          degreeOf_twoPtPoly_le 1 v c.2.2.1, degreeOf_twoPtPoly_le 0 v c.2.2.2]
      · simp
  refine ⟨∑ c : EdgeCoord (Fin 3) (Fin 3), term c, hdeg 0, hdeg 1, fun h w hh hw ↦ ?_⟩
  have hproj {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (u : EdgeCoord (Fin 2) (Fin 2)) :
      mapEdgeCoord twoPtClass twoPtClass (mapEdgeCoord (embed01 hm₁) (embed01 hm₂) u) =
        mapEdgeCoord fin2To3 fin2To3 u := by dsimp only [mapEdgeCoord]; simp [twoPtClass_embed01]
  have hx₃z₃ : coordRelCode x₃ z₃ = RelCode.ofFin k := by
    have hk0 := (edgeRelIdx_eq_iff_coord e₁₀ e₂₀ k).mp (mem_edgeRel_iff.mp he₀)
    have hem := coordRelCode_embed_left (le_rfl : 2 ≤ 2) le_rfl x₀ z₀
    change coordRelCode x₀ z₀ = coordRelCode x₃ (mapEdgeCoord twoPtClass twoPtClass z₀) at hem
    rw [show z₀ = mapEdgeCoord (embed01 (le_rfl : 2 ≤ 2)) (embed01 le_rfl) z₀ from rfl,
      hproj le_rfl le_rfl z₀] at hem; exact hem.symm.trans hk0
  let x := (edgeCoordEquiv h w).symm (mapEdgeCoord (embed01 hw) (embed01 hh) x₀)
  let z := (edgeCoordEquiv h w).symm (mapEdgeCoord (embed01 hw) (embed01 hh) z₀)
  have hxz : edgeRelIdx x z = k := by
    rw [edgeRelIdx_eq_iff_coord]; simp only [x, z, Equiv.apply_symm_apply,
      coordRelCode_embed_left hh hw, hproj hw hh z₀]; exact hx₃z₃
  let proj := mapEdgeCoord (α₁ := Fin w) (β₁ := Fin h) twoPtClass twoPtClass
  rw [← edgeStructureConst_eq_card_of_mem hxz, card_filter_equiv (edgeCoordEquiv h w),
    card_filter_congr (Q := fun y ↦ coordRelCode x₃ (proj y) = ci ∧ coordRelCode (proj y) z₃ = cj)
      (fun y ↦ by simp only [edgeRelIdx_eq_iff_coord, x, z, Equiv.apply_symm_apply,
        coordRelCode_embed_left hh hw, coordRelCode_embed_right hh hw, x₃, z₃, ci, cj, proj]),
    Finset.card_filter, Nat.cast_sum, map_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [term]
  by_cases hc : coordRelCode x₃ c = ci ∧ coordRelCode c z₃ = cj
  · simp only [hc, and_self, ↓reduceIte, map_mul, (eval_twoPtPoly hh hw _).1,
      (eval_twoPtPoly hh hw _).2]
    rcases c with ⟨tc, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩; dsimp only
    have hfib : ((Finset.univ : Finset (EdgeCoord (Fin w) (Fin h))).filter
        (fun y ↦ proj y = (tc, (a₁, b₁), (a₂, b₂)))).card =
        (Finset.univ.filter (fun p : Fin w ↦ twoPtClass p = a₁)).card *
        (Finset.univ.filter (fun q : Fin h ↦ twoPtClass q = b₁)).card *
        (Finset.univ.filter (fun p : Fin w ↦ twoPtClass p = a₂)).card *
        (Finset.univ.filter (fun q : Fin h ↦ twoPtClass q = b₂)).card := by
      rw [card_filter_congr (Q := fun y : EdgeCoord (Fin w) (Fin h) ↦ y.1 = tc ∧
          ((twoPtClass y.2.1.1 = a₁ ∧ twoPtClass y.2.1.2 = b₁) ∧
           (twoPtClass y.2.2.1 = a₂ ∧ twoPtClass y.2.2.2 = b₂)))
        (fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp [proj, mapEdgeCoord, and_assoc])]
      have htc : (Finset.univ.filter (fun t : Fin 4 ↦ t = tc)).card = 1 := by
        rw [show (Finset.univ.filter (fun t : Fin 4 ↦ t = tc)) = {tc} by ext; simp]
        simp
      rw [card_filter_prod (P := fun t : Fin 4 ↦ t = tc)
          (Q := fun uv : (Fin w × Fin h) × (Fin w × Fin h) ↦
            (twoPtClass uv.1.1 = a₁ ∧ twoPtClass uv.1.2 = b₁) ∧
            (twoPtClass uv.2.1 = a₂ ∧ twoPtClass uv.2.2 = b₂)),
        card_filter_prod (P := fun u : Fin w × Fin h ↦ twoPtClass u.1 = a₁ ∧ twoPtClass u.2 = b₁)
          (Q := fun v : Fin w × Fin h ↦ twoPtClass v.1 = a₂ ∧ twoPtClass v.2 = b₂),
        card_filter_prod (P := fun p : Fin w ↦ twoPtClass p = a₁)
          (Q := fun q : Fin h ↦ twoPtClass q = b₁),
        card_filter_prod (P := fun p : Fin w ↦ twoPtClass p = a₂)
          (Q := fun q : Fin h ↦ twoPtClass q = b₂), htc]
      ring
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]]
    simp only [Finset.sum_const, hc, and_self, ↓reduceIte, Int.nsmul_eq_mul, hfib]
    push_cast; ring
  · simp only [hc, ↓reduceIte, map_zero]
    exact (Finset.sum_eq_zero fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]; simp [hc]).symm

/-! ### Proposition 3.3: normal matrix $M = W W^\top$ in the adjacency algebra -/

private inductive PredKind (α β : Type) | all | pt (a : α) | fib (b : β)

private def PredKind.eval {α β : Type} (f : α → β) : PredKind α β → α → Prop
  | .all, _ => True | .pt a, x => x = a | .fib b, x => f x = b

private instance instDecidablePredKindEval {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (p : PredKind α β) : DecidablePred (p.eval f) := fun x ↦ by
  cases p <;> unfold PredKind.eval <;> infer_instance

private def PredKind.interCard {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (m : ℕ) : PredKind α β → PredKind α β → ℕ
  | .all, .all => Fintype.card α | .all, .pt _ | .pt _, .all => 1
  | .all, .fib _ | .fib _, .all => m | .pt a₁, .pt a₂ => if a₁ = a₂ then 1 else 0
  | .pt a₁, .fib b₂ => if f a₁ = b₂ then 1 else 0 | .fib b₁, .pt a₂ => if b₁ = f a₂ then 1 else 0
  | .fib b₁, .fib b₂ => if b₁ = b₂ then m else 0

private lemma card_filter_eq_and {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (Q : α → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun x ↦ x = a ∧ Q x)).card = if Q a then 1 else 0 := by
  by_cases h : Q a
  · rw [show (Finset.univ.filter fun x ↦ x = a ∧ Q x) = {a} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ h⟩⟩]; simp [h]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨rfl, hx⟩ ↦ h hx)]
    simp [h]

private lemma card_predKind {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) {m : ℕ} (hf : ∀ b, (Finset.univ.filter (fun x ↦ f x = b)).card = m)
    (p₁ p₂ : PredKind α β) [DecidablePred fun x ↦ p₁.eval f x ∧ p₂.eval f x] :
    (Finset.univ.filter (fun x ↦ p₁.eval f x ∧ p₂.eval f x)).card = p₁.interCard f m p₂ := by
  rcases p₁ with _ | a₁ | b₁ <;> rcases p₂ with _ | a₂ | b₂ <;> dsimp only [PredKind.interCard]
  · rw [card_filter_congr (Q := fun _ ↦ True) (fun _ ↦ by simp [PredKind.eval])]; simp
  · rw [card_filter_congr (Q := fun x ↦ x = a₂ ∧ True) (fun _ ↦ by simp [PredKind.eval]),
      card_filter_eq_and]; simp
  · rw [card_filter_congr (Q := fun x ↦ f x = b₂) (fun _ ↦ by simp [PredKind.eval]), hf]
  · rw [card_filter_congr (Q := fun x ↦ x = a₁ ∧ True) (fun _ ↦ by simp [PredKind.eval]),
      card_filter_eq_and]; simp
  · rw [card_filter_congr (Q := fun x ↦ x = a₁ ∧ x = a₂) (fun _ ↦ by simp [PredKind.eval]),
      card_filter_eq_and]
  · rw [card_filter_congr (Q := fun x ↦ x = a₁ ∧ f x = b₂) (fun _ ↦ by simp [PredKind.eval]),
      card_filter_eq_and]
  · rw [card_filter_congr (Q := fun x ↦ f x = b₁) (fun _ ↦ by simp [PredKind.eval]), hf]
  · rw [card_filter_congr (Q := fun x ↦ x = a₂ ∧ f x = b₁)
      (fun _ ↦ by simp [PredKind.eval, and_comm]), card_filter_eq_and]
    simp [eq_comm]
  · by_cases h : b₁ = b₂
    · subst h; rw [card_filter_congr (Q := fun x ↦ f x = b₁) (fun _ ↦ by simp [PredKind.eval]), hf]
      simp
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ ⟨h1, h2⟩ ↦ h (h1.symm.trans h2))]
      simp [h]

private def rowPK {h w : ℕ} : SudokuEdge h w → PredKind (Fin (h * w)) (Fin w)
  | .rc i _ | .rs i _ => .pt i | .cs _ _ => .all | .bs ℓ _ => .fib (boxRowBundle ℓ)
private def colPK {h w : ℕ} : SudokuEdge h w → PredKind (Fin (h * w)) (Fin h)
  | .rc _ j | .cs j _ => .pt j | .rs _ _ => .all | .bs ℓ _ => .fib (boxColBundle ℓ)
private def symPK {h w : ℕ} : SudokuEdge h w → PredKind (Fin (h * w)) (Fin (h * w))
  | .rc _ _ => .all | .rs _ k | .cs _ k | .bs _ k => .pt k

private def normalCoeff (h w : ℕ) (r : Fin 69) : ℝ :=
  match r.1 with
  | 0 | 15 | 31 | 61 => h * w | 45 | 49 => w | 53 | 57 => h
  | 9 | 12 | 21 | 24 | 27 | 29 | 37 | 41 => 1 | _ => 0

/-- Proposition 3.3: explicit expansion of the normal matrix $M = W W^\top$ as a
linear combination of the coherent-configuration adjacency matrices $A_1, \dots, A_{69}$. -/
theorem normalMatrix_eq_edgeRelAdj (h w : ℕ) :
    normalMatrix h w =
      (h * w : ℝ) • (edgeRelAdj h w 0 + edgeRelAdj h w 15 +
        edgeRelAdj h w 31 + edgeRelAdj h w 61) +
      (w : ℝ) • (edgeRelAdj h w 45 + edgeRelAdj h w 49) +
      (h : ℝ) • (edgeRelAdj h w 53 + edgeRelAdj h w 57) +
      (edgeRelAdj h w 9 + edgeRelAdj h w 12 + edgeRelAdj h w 21 + edgeRelAdj h w 24 +
        edgeRelAdj h w 27 + edgeRelAdj h w 29 + edgeRelAdj h w 37 + edgeRelAdj h w 41) := by
  have hmem_sep : ∀ (e : SudokuEdge h w) (t : SudokuTile h w), e ∈ tileEdges t ↔
      (rowPK e).eval rowBundle t.1 ∧ (colPK e).eval colBundle t.2.1 ∧ (symPK e).eval id t.2.2 := by
    intro e ⟨i, j, k⟩; cases e
    · simp [mem_tileEdges_iff, rowPK, colPK, symPK, PredKind.eval, eq_comm]
    · simp [mem_tileEdges_iff, rowPK, colPK, symPK, PredKind.eval, eq_comm]
    · simp [mem_tileEdges_iff, rowPK, colPK, symPK, PredKind.eval, eq_comm]
    · rw [mem_tileEdges_iff]; dsimp [rowPK, colPK, symPK, PredKind.eval]
      simp only [SudokuEdge.bs.injEq, reduceCtorEq, false_or]
      rw [eq_comm (b := sudokuBox i j), sudokuBox_eq_iff]; simp [eq_comm, and_assoc]
  have hrhs : ∀ r : Fin 69,
      (h * w : ℝ) * ((if r = 0 then 1 else 0) + (if r = 15 then 1 else 0) +
        (if r = 31 then 1 else 0) + (if r = 61 then 1 else 0)) +
      (w : ℝ) * ((if r = 45 then 1 else 0) + (if r = 49 then 1 else 0)) +
      (h : ℝ) * ((if r = 53 then 1 else 0) + (if r = 57 then 1 else 0)) +
      ((if r = 9 then 1 else 0) + (if r = 12 then 1 else 0) + (if r = 21 then 1 else 0) +
       (if r = 24 then 1 else 0) + (if r = 27 then 1 else 0) + (if r = 29 then 1 else 0) +
       (if r = 37 then 1 else 0) + (if r = 41 then 1 else 0)) = normalCoeff h w r := by
    intro r; fin_cases r <;> simp [normalCoeff]
  ext e f
  simp only [Matrix.add_apply, Matrix.smul_apply, edgeRelAdj_apply, smul_eq_mul, hrhs,
    normalMatrix_apply]
  have hprod : ((Finset.univ : Finset (SudokuTile h w)).filter
      (fun t ↦ e ∈ tileEdges t ∧ f ∈ tileEdges t)).card =
      (rowPK e).interCard rowBundle h (rowPK f) *
      ((colPK e).interCard colBundle w (colPK f) * (symPK e).interCard id 1 (symPK f)) := by
    rw [card_filter_congr (Q := fun t : SudokuTile h w ↦
          ((rowPK e).eval rowBundle t.1 ∧ (rowPK f).eval rowBundle t.1) ∧
          (((colPK e).eval colBundle t.2.1 ∧ (colPK f).eval colBundle t.2.1) ∧
           ((symPK e).eval id t.2.2 ∧ (symPK f).eval id t.2.2)))
        (fun ⟨i, j, k⟩ ↦ by rw [hmem_sep e (i, j, k), hmem_sep f (i, j, k)]; tauto),
      card_filter_prod (P := fun i ↦ (rowPK e).eval rowBundle i ∧ (rowPK f).eval rowBundle i)
        (Q := fun jk : Fin (h * w) × Fin (h * w) ↦
          ((colPK e).eval colBundle jk.1 ∧ (colPK f).eval colBundle jk.1) ∧
          ((symPK e).eval id jk.2 ∧ (symPK f).eval id jk.2)),
      card_filter_prod (P := fun j ↦ (colPK e).eval colBundle j ∧ (colPK f).eval colBundle j)
        (Q := fun k ↦ (symPK e).eval id k ∧ (symPK f).eval id k),
      card_predKind (m := h) rowBundle (fun p ↦ by rw [← rowsInBundle_def, card_rowsInBundle]),
      card_predKind (m := w) colBundle (fun q ↦ by rw [← colsInBundle_def, card_colsInBundle]),
      card_predKind (m := 1) id (fun k ↦ by
        rw [show (Finset.univ.filter fun x ↦ id x = k) = {k} by ext; simp]
        simp)]
  rw [hprod]
  have hbox_eq : ∀ ℓ₁ ℓ₂ : Fin (h * w),
      ℓ₁ = ℓ₂ ↔ boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂ :=
    fun _ _ ↦ by rw [← (boxProdEquiv h w).injective.eq_iff, Prod.ext_iff]; rfl
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩ <;>
    rcases f with ⟨i₂, j₂⟩ | ⟨i₂, k₂⟩ | ⟨j₂, k₂⟩ | ⟨ℓ₂, k₂⟩ <;>
    dsimp only [rowPK, colPK, symPK, PredKind.interCard, Fintype.card_fin]
  · by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
      by_cases hrb : rowBundle i₁ = rowBundle i₂ <;> by_cases hcb : colBundle j₁ = colBundle j₂ <;>
      simp [rowRel_def, colRel_def, normalCoeff, hi, hj, hrb, hcb]
  · by_cases hi : i₁ = i₂ <;> by_cases hrb : rowBundle i₁ = rowBundle i₂ <;>
      simp [rowRel_def, normalCoeff, hi, hrb]
  · by_cases hj : j₁ = j₂ <;> by_cases hcb : colBundle j₁ = colBundle j₂ <;>
      simp [colRel_def, normalCoeff, hj, hcb]
  · by_cases hb1 : rowBundle i₁ = boxRowBundle ℓ₂ <;>
      by_cases hb2 : colBundle j₁ = boxColBundle ℓ₂ <;>
      simp [boxRel_def, sudokuBox_eq_iff, boxRowBundle_sudokuBox, boxColBundle_sudokuBox,
        normalCoeff, hb1, hb2]
  · by_cases hi : i₁ = i₂ <;> by_cases hrb : rowBundle i₁ = rowBundle i₂ <;>
      simp [rowRel_def, normalCoeff, hi, hrb]
  · by_cases hi : i₁ = i₂ <;> by_cases hrb : rowBundle i₁ = rowBundle i₂ <;>
      by_cases hk : k₁ = k₂ <;> simp [rowRel_def, eqBit_def, normalCoeff, hi, hrb, hk]
  · by_cases hk : k₁ = k₂ <;> simp [eqBit_def, normalCoeff, hk]
  · by_cases hb : rowBundle i₁ = boxRowBundle ℓ₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [eqBit_def, normalCoeff, hb, hk]
  · by_cases hj : j₁ = j₂ <;> by_cases hcb : colBundle j₁ = colBundle j₂ <;>
      simp [colRel_def, normalCoeff, hj, hcb]
  · by_cases hk : k₁ = k₂ <;> simp [eqBit_def, normalCoeff, hk]
  · by_cases hj : j₁ = j₂ <;> by_cases hcb : colBundle j₁ = colBundle j₂ <;>
      by_cases hk : k₁ = k₂ <;> simp [colRel_def, eqBit_def, normalCoeff, hj, hcb, hk]
  · by_cases hb : colBundle j₁ = boxColBundle ℓ₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [eqBit_def, normalCoeff, hb, hk]
  · by_cases hb1 : boxRowBundle ℓ₁ = rowBundle i₂ <;>
      by_cases hb2 : boxColBundle ℓ₁ = colBundle j₂ <;>
      simp [boxRel_def, eq_comm (a := ℓ₁), sudokuBox_eq_iff, boxRowBundle_sudokuBox,
        boxColBundle_sudokuBox, eq_comm (a := rowBundle i₂), eq_comm (a := colBundle j₂),
        normalCoeff, hb1, hb2]
  · by_cases hb : boxRowBundle ℓ₁ = rowBundle i₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [eqBit_def, normalCoeff, hb, hk]
  · by_cases hb : boxColBundle ℓ₁ = colBundle j₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [eqBit_def, normalCoeff, hb, hk]
  · by_cases hℓ : ℓ₁ = ℓ₂ <;> by_cases hk : k₁ = k₂
    · subst hℓ hk; simp [boxRel_def, eqBit_def, normalCoeff]
    · subst hℓ; simp [boxRel_def, eqBit_def, normalCoeff, hk]
    · have hnot : ¬(boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂) :=
        mt (hbox_eq ℓ₁ ℓ₂).mpr hℓ
      by_cases hb1 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
        by_cases hb2 : boxColBundle ℓ₁ = boxColBundle ℓ₂ <;>
        simp [boxRel_def, eqBit_def, normalCoeff, hℓ, hk, hb1, hb2] at hnot ⊢
    · have hnot : ¬(boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂) :=
        mt (hbox_eq ℓ₁ ℓ₂).mpr hℓ
      by_cases hb1 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
        by_cases hb2 : boxColBundle ℓ₁ = boxColBundle ℓ₂ <;>
        simp [boxRel_def, eqBit_def, normalCoeff, hℓ, hk, hb1, hb2] at hnot ⊢

/-- Proposition 3.3: the normal matrix $M = W W^\top$ belongs to the Sudoku adjacency algebra
$\mathfrak{A}$. -/
theorem normalMatrix_mem_sudokuAdjacencyAlgebra (h w : ℕ) :
    normalMatrix h w ∈ sudokuAdjacencyAlgebra h w := by
  rw [normalMatrix_eq_edgeRelAdj]
  repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem |
    exact edgeRelAdj_mem_sudokuAdjacencyAlgebra h w _

end Papers.arxiv_2310_15279
