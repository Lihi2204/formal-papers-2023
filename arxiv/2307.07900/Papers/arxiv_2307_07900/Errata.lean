module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07900.FacetPairing
public import Papers.arxiv_2307_07900.SlicePeriodicity

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases

/-!
# Counterexample Witnesses for Source Statement Qualifications

This module formalizes in Lean under standard Lean axioms explicit counterexample witnesses — each
satisfying all standing assumptions of Joseph Doolittle and Alex McDonough, *Fragmenting any
Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`) ($0 < r$, $0 < k$, $\det(M) \ne 0$,
and `IsGenericDirection M w`) — illustrating the hypotheses clarified in
`Papers/arxiv_2307_07900/README.md` (`## Formalization Notes`):

1. **Proposition 5.10**:
   `counterexample_prop_sameproj_singular_fragment` and
   `counterexample_prop_sameproj_gamma_col_block`.
2. **Lemma 5.13**: `counterexample_lem_contrib_intrinsicFrontier`.
3. **Theorem 5.25 & Corollary 5.26**:
   `counterexample_thm_sameproj_and_doubleIntersection_singular_fragment`.
4. **Proposition 7.3 (Section 7 Slice Periodicity)**: `counterexample_slice_periodicity_int_shift`
   and `exists_neg_det_botSubmatrix_complFragment`.
-/

public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

/-! ### Internal Helpers -/

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private theorem fin3_ext {α : Type*} {x y : Fin 3 → α}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
private theorem fin3_eq_zero {z : Fin 3 → ℤ} (h0 : z 0 = 0) (h1 : z 1 = 0) (h2 : z 2 = 0) :
    z = 0 := fin3_ext h0 h1 h2

private theorem isColGeneric_one {m : ℕ} (N : Matrix (Fin 1) (Fin m) ℝ)
    (v : Fin 1 → ℝ) (hv : v 0 ≠ 0) : IsColGeneric N v := fun S hS hmem ↦ by
  rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)] at hmem
  simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
  exact hv (congrFun hmem 0)

private theorem isColGeneric_two {m : ℕ} (N : Matrix (Fin 2) (Fin m) ℝ) (v : Fin 2 → ℝ)
    (hv : v ≠ 0) (hcol : ∀ (j : Fin m) (c : ℝ), c • N.col j ≠ v) : IsColGeneric N v :=
  fun S hS hmem ↦ by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0] at hmem; simp [hv] at hmem
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp hS) hpos)
    rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem; exact hcol j c hc

private theorem inv_mulVec_eq_iff {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (hN : IsUnit N.det)
    (w u : Fin d → ℝ) : N⁻¹ *ᵥ w = u ↔ N *ᵥ u = w :=
  ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec],
   fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]⟩

private theorem isColGeneric_of_mulVec {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (hN : IsUnit N.det)
    {w : Fin d → ℝ} (u : Fin d → ℝ) (hu : N *ᵥ u = w) (hne : ∀ i, u i ≠ 0) :
    IsColGeneric N w := by
  rw [isColGeneric_iff_inv_mulVec_ne_zero N hN w, (inv_mulVec_eq_iff hN w u).mpr hu]; exact hne

private theorem isColGeneric_of_zero_row {d m : ℕ} {N : Matrix (Fin d) (Fin m) ℝ}
    {w : Fin d → ℝ} (row : Fin d) (hrow : ∀ col, N row col = 0) (hw : w row ≠ 0) :
    IsColGeneric N w := fun S _ hmem ↦ by
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj row
  have hsub : N.col '' (S : Set (Fin m)) ⊆ (LinearMap.ker φ : Set (Fin d → ℝ)) := by
    rintro _ ⟨col, _, rfl⟩; exact hrow col
  exact hw (Submodule.span_le.mpr hsub hmem)

private theorem psc21_cases (σ : Set.powersetCard (Fin 2) 1) :
    σ = Set.powersetCard.ofCard (s := {0}) (by decide) ∨
      σ = Set.powersetCard.ofCard (s := {1}) (by decide) := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.prop
  rcases fin2_cases x with rfl | rfl
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hx)

private theorem psc32_cases (σ : Set.powersetCard (Fin 3) 2) :
    σ = Set.powersetCard.ofCard (s := {0, 1}) (by decide) ∨
      σ = Set.powersetCard.ofCard (s := {0, 2}) (by decide) ∨
      σ = Set.powersetCard.ofCard (s := {1, 2}) (by decide) := by
  have h := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ.val, σ.prop⟩
  rw [show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide]
    at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private theorem frag_castAdd {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (row : Fin r) (col : Fin (r + k)) :
    fragmentMatrix M σ (Fin.castAdd k row) col =
      if col ∈ σ.val then M (Fin.castAdd k row) col else 0 := by
  by_cases h : col ∈ σ.val <;> simp [h]

private theorem frag_natAdd {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (row : Fin k) (col : Fin (r + k)) :
    fragmentMatrix M σ (Fin.natAdd r row) col =
      if col ∈ σ.val then 0 else -M (Fin.natAdd r row) col := by
  by_cases h : col ∈ σ.val <;> simp [h]

private theorem frag_fin11_of (a b c d : ℝ) :
    fragmentMatrix (r := 1) (k := 1) (Matrix.of ![![a, b], ![c, d]])
        (Set.powersetCard.ofCard (s := {0}) (by decide)) = Matrix.of ![![a, 0], ![0, -d]] ∧
      fragmentMatrix (r := 1) (k := 1) (Matrix.of ![![a, b], ![c, d]])
        (Set.powersetCard.ofCard (s := {1}) (by decide)) = Matrix.of ![![0, b], ![-c, 0]] := by
  constructor <;>
    (ext i j; refine Fin.addCases (fun r0 ↦ ?_) (fun r1 ↦ ?_) i
     · rw [frag_castAdd]; fin_cases r0; fin_cases j <;> simp [Set.powersetCard.ofCard]
     · rw [frag_natAdd]; fin_cases r1; fin_cases j <;> simp [Set.powersetCard.ofCard])

private theorem mulVec_fin11 (A : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) (v : Fin (1 + 1) → ℝ) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem mulVec_fin21 (A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) (v : Fin (2 + 1) → ℝ) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2,
      A 1 0 * v 0 + A 1 1 * v 1 + A 1 2 * v 2, A 2 0 * v 0 + A 2 1 * v 1 + A 2 2 * v 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem isGeneric_fin11 {M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ} {w : Fin (1 + 1) → ℝ}
    (hM : IsUnit M.det) (u : Fin 2 → ℝ) (hu : M *ᵥ u = w) (hune : ∀ i, u i ≠ 0)
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0)
    (h0 : IsColGeneric (fragmentMatrix M (Set.powersetCard.ofCard (s := {0}) (by decide))) w)
    (h1 : IsColGeneric (fragmentMatrix M (Set.powersetCard.ofCard (s := {1}) (by decide))) w) :
    IsGenericDirection M w :=
  ⟨isColGeneric_of_mulVec hM u hu hune, fun σ ↦ (psc21_cases σ).elim (· ▸ h0) (· ▸ h1),
    isColGeneric_one _ _ hw0, isColGeneric_one _ _ hw1⟩

private theorem emb_singleton {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (hs : s = {a})
    (hc : s.card = 1) : s.orderEmbOfFin hc 0 = a :=
  Finset.mem_singleton.mp (hs ▸ Finset.orderEmbOfFin_mem s hc 0)

private theorem int_lt_of_cast {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : a < b := by exact_mod_cast h
private theorem int_le_of_cast {a b : ℤ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := by exact_mod_cast h
private theorem int_eq_of_cast {a b : ℤ} (h : (a : ℝ) = (b : ℝ)) : a = b := by exact_mod_cast h
private theorem int_zero_Ioo {z : ℤ} (h1 : (-1 : ℝ) < (z : ℝ)) (h2 : (z : ℝ) < 1) : z = 0 := by
  have := int_lt_of_cast (a := -1) (b := z) (by push_cast; exact h1)
  have := int_lt_of_cast (a := z) (b := 1) (by push_cast; exact h2); omega
private theorem int_zero_Ioc {z : ℤ} (h1 : (-1 : ℝ) < (z : ℝ)) (h2 : (z : ℝ) ≤ 0) : z = 0 := by
  have := int_lt_of_cast (a := -1) (b := z) (by push_cast; exact h1)
  have := int_le_of_cast (a := z) (b := 0) (by push_cast; exact h2); omega
private theorem half_ne_int (n : ℤ) : (1 / 2 : ℝ) ≠ (n : ℝ) := fun hn ↦ by
  have := int_lt_of_cast (a := 0) (b := n) (by push_cast; linarith)
  have := int_lt_of_cast (a := n) (b := 1) (by push_cast; linarith); omega
private theorem mem_box_of_pos {d : ℕ} {c x : Fin d → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i ∧ x i < 1) : x ∈ halfOpenCoordBox c := fun i ↦
  ⟨fun hn ↦ absurd (hc i) (not_lt_of_gt hn), fun _ ↦ hx i⟩

/-! ### 1. Proposition 5.10 Counterexamples -/

/-- **Proposition 5.10, singular fragment witness**: for $r = k = 1$,
$M = I_2$, generic $\mathbf{w} = (1, 1)$, $\tau = \emptyset$, and $\mathbf{z} = \mathbf{0}$,
$\mathbf{F}(\mathbf{0}, \tau)$ contains an invertible-fragment facet $f_1$ (projected relative
interior $\{0\}$) and a singular-fragment facet $f_2$ ($F_2 = \emptyset$). -/
theorem counterexample_prop_sameproj_singular_fragment :
    let M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := 1
    let w : Fin (1 + 1) → ℝ := ![1, 1]
    let τ : Set.powersetCard (Fin (1 + 1)) (1 - 1) :=
      Set.powersetCard.ofCard (s := ∅) (by decide)
    let f₁ : FacetIndex 1 1 := tildeFacet 0 (Set.powersetCard.ofCard (s := {0}) (by decide)) 0 0
    let f₂ : FacetIndex 1 1 := tildeFacet 0 (Set.powersetCard.ofCard (s := {1}) (by decide)) 1 0
    0 < 1 ∧ 0 < 1 ∧ IsUnit M.det ∧ IsGenericDirection M w ∧
      f₁ ∈ facetGroupTau (by decide) 0 τ ∧ f₂ ∈ facetGroupTau (by decide) 0 τ ∧
      intrinsicInterior ℝ (projFirst '' facetSet M w f₁) ≠
        intrinsicInterior ℝ (projFirst '' facetSet M w f₂) := by
  intro M w τ f₁ f₂
  have hM_of : M = Matrix.of ![![1, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let σ₀ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {0}) (by decide)
  let σ₁ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {1}) (by decide)
  obtain ⟨hS0, hS1⟩ := hM_of ▸ frag_fin11_of 1 0 0 1
  have hM : IsUnit M.det := by simp [M]
  have hS0_u : IsUnit (fragmentMatrix M σ₀).det := by rw [hS0, Matrix.det_fin_two_of]; norm_num
  have hw : IsGenericDirection M w :=
    isGeneric_fin11 hM ![1, 1] (by simp [M, w]) (by intro i; fin_cases i <;> norm_num)
      (by simp [w]) (by simp [w])
      (isColGeneric_of_mulVec hS0_u ![1, -1]
        (by rw [hS0, mulVec_fin11]; ext i; fin_cases i <;> simp [w])
        (by intro i; fin_cases i <;> norm_num))
      (isColGeneric_of_zero_row 0 (fun c ↦ by rw [hS1]; fin_cases c <;> simp) (by simp [w]))
  have hmc : ∀ j : Fin 2, j ∈ complTau (by decide) τ := fun j ↦ by
    rw [mem_complTau]; change j ∉ (∅ : Finset (Fin 2)); exact Finset.notMem_empty j
  have hf₁ : f₁ ∈ facetGroupTau (by decide) 0 τ := (mem_facetGroupTau_iff (by decide) 0 τ f₁).mpr
    ⟨0, hmc 0, 0, by rw [show insertTau (by decide) τ 0 (hmc 0) = σ₀ from
      Subtype.ext (by change insert (0 : Fin 2) ∅ = {0}; decide)]⟩
  have hf₂ : f₂ ∈ facetGroupTau (by decide) 0 τ := (mem_facetGroupTau_iff (by decide) 0 τ f₂).mpr
    ⟨1, hmc 1, 0, by rw [show insertTau (by decide) τ 1 (hmc 1) = σ₁ from
      Subtype.ext (by change insert (1 : Fin 2) ∅ = {1}; decide)]⟩
  refine ⟨by decide, by decide, hM, hw, hf₁, hf₂, fun heq ↦ ?_⟩
  have hint₁ : (0 : Fin 1 → ℝ) ∈ intrinsicInterior ℝ (projFirst '' facetSet M w f₁) := by
    rw [intrinsicInterior_projFirst_facetSet_of_mem_facetGroupTau (by decide) hw 0 τ hf₁ hS0_u]
    exact ⟨0, ⟨0, fun a ↦ Fin.elim0 a, by ext i; simp [Matrix.mulVec, dotProduct]⟩, by simp⟩
  have hf₂_e : facetSet M w f₂ = ∅ := facetSet_of_not_isUnit_det w (f := f₂)
    (by change ¬ IsUnit (fragmentMatrix M σ₁).det; rw [hS1, Matrix.det_fin_two_of]; norm_num)
  rw [heq, hf₂_e, Set.image_empty, intrinsicInterior_empty] at hint₁; exact hint₁

/-- **Proposition 5.10, column-block witness for
$\overline{\mathbf{F}}(\mathbf{z}, \gamma)$**: for $r = k = 2$,
$M = \mathrm{diag}(1, 1, -1, -2)$, generic $\mathbf{w} = (1, 1, 1, 1)$,
$\gamma = \{0, 1, 2\}$, and $\mathbf{z} = \mathbf{0}$, the relative interior of $\widehat{p}_2(F)$
for $F = \widetilde{\mathcal{F}}(\mathbf{0}, \{0, 1\}, 2, 0) \in
\overline{\mathbf{F}}(\mathbf{0}, \gamma)$ uses $\overline{\mathbf{c}}_i$ (`colLastNeg`) rather
than $\mathbf{c}_i$ (`colFirst`). -/
theorem counterexample_prop_sameproj_gamma_col_block :
    let M : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -2]]
    let w : Fin (2 + 2) → ℝ := ![1, 1, 1, 1]
    let γ : Set.powersetCard (Fin (2 + 2)) (2 + 1) :=
      Set.powersetCard.ofCard (s := {0, 1, 2}) (by decide)
    let f : FacetIndex 2 2 := tildeFacet 0 (Set.powersetCard.ofCard (s := {0, 1}) (by decide)) 2 0
    0 < 2 ∧ 0 < 2 ∧ IsUnit M.det ∧ IsGenericDirection M w ∧
      f ∈ facetGroupGamma 0 γ ∧ IsUnit (fragmentMatrix M f.σ).det ∧
      intrinsicInterior ℝ (projLast '' facetSet M w f) =
        (· + projLast (M *ᵥ intVec 0)) ''
          {v : Fin 2 → ℝ | ∃ x : Fin (2 + 2) → ℝ,
            (∀ i ∈ (complGamma (by decide) γ).val, 0 < x i ∧ x i < 1) ∧
              (∑ i ∈ (complGamma (by decide) γ).val, x i • colLastNeg M i) = v} ∧
      intrinsicInterior ℝ (projLast '' facetSet M w f) ≠
        (· + projLast (M *ᵥ intVec 0)) ''
          {v : Fin 2 → ℝ | ∃ x : Fin (2 + 2) → ℝ,
            (∀ i ∈ (complGamma (by decide) γ).val, 0 < x i ∧ x i < 1) ∧
              (∑ i ∈ (complGamma (by decide) γ).val, x i • colFirst M i) = v} := by
  intro M w γ f
  have hM_d : M = Matrix.diagonal ![1, 1, -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.diagonal]
  have hM : IsUnit M.det := by rw [hM_d, Matrix.det_diagonal]; simp [Fin.prod_univ_four]
  let σ₀₁ : Set.powersetCard (Fin (2 + 2)) 2 := Set.powersetCard.ofCard (s := {0, 1}) (by decide)
  have hS01 : fragmentMatrix M σ₀₁ = Matrix.diagonal ![1, 1, 1, 2] := by
    ext i j; refine Fin.addCases (fun r0 ↦ ?_) (fun r1 ↦ ?_) i
    · rw [frag_castAdd]
      fin_cases r0 <;> fin_cases j <;> simp [M, σ₀₁, Set.powersetCard.ofCard, Matrix.diagonal]
    · rw [frag_natAdd]
      fin_cases r1 <;> fin_cases j <;> simp [M, σ₀₁, Set.powersetCard.ofCard, Matrix.diagonal]
  have hS01_u : IsUnit (fragmentMatrix M σ₀₁).det := by
    rw [hS01, Matrix.det_diagonal]; simp [Fin.prod_univ_four]
  have hw : IsGenericDirection M w := by
    refine ⟨isColGeneric_of_mulVec hM ![1, 1, -1, -1 / 2]
        (by rw [hM_d]; ext i; fin_cases i <;> norm_num [w, Matrix.mulVec_diagonal])
        (by intro i; fin_cases i <;> norm_num), fun σ ↦ ?_,
      isColGeneric_two _ _ (by intro h; have := congrFun h 0; simp [w] at this) (fun j c hc ↦ by
        have h0 := congrFun hc 0; have h1 := congrFun hc 1
        fin_cases j <;> simp [M, w, orderEmbOfFin_univ_apply] at h0 h1),
      isColGeneric_two _ _ (by intro h; have := congrFun h 0; simp [w] at this) (fun j c hc ↦ by
        have h0 := congrFun hc 0; have h1 := congrFun hc 1
        fin_cases j <;> simp [M, w, orderEmbOfFin_univ_apply] at h0 h1)⟩
    by_cases h0 : (0 : Fin 4) ∈ σ.val
    · by_cases h1 : (1 : Fin 4) ∈ σ.val
      · have hσ : σ = σ₀₁ := Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          simp only [σ₀₁, Set.powersetCard.ofCard, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (by rw [σ.prop]; decide)).symm
        rw [hσ]; exact isColGeneric_of_mulVec hS01_u ![1, 1, 1, 1 / 2]
          (by rw [hS01]; ext i; fin_cases i <;> norm_num [w, Matrix.mulVec_diagonal])
          (by intro i; fin_cases i <;> norm_num)
      · exact isColGeneric_of_zero_row (Fin.castAdd 2 1)
          (fun c ↦ by rw [frag_castAdd, hM_d]; fin_cases c <;> simp [h1]) (by simp [w])
    · exact isColGeneric_of_zero_row (Fin.castAdd 2 0)
        (fun c ↦ by rw [frag_castAdd, hM_d]; fin_cases c <;> simp [h0]) (by simp [w])
  have h2_m : (2 : Fin (2 + 2)) ∈ γ := by
    change (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide
  have hf : f ∈ facetGroupGamma 0 γ := (mem_facetGroupGamma_iff 0 γ f).mpr ⟨2, h2_m, 0, by
    rw [show eraseGamma γ 2 h2_m = σ₀₁ from
      Subtype.ext (by change ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1}; decide)]⟩
  have hcg : (complGamma (by decide) γ).val = {3} := by decide
  have hemb := emb_singleton hcg (complGamma (by decide) γ).prop
  have hint_eq : intrinsicInterior ℝ (projLast '' facetSet M w f) =
      (· + projLast (M *ᵥ intVec 0)) ''
        {v : Fin 2 → ℝ | ∃ x : Fin (2 + 2) → ℝ,
          (∀ i ∈ (complGamma (by decide) γ).val, 0 < x i ∧ x i < 1) ∧
            (∑ i ∈ (complGamma (by decide) γ).val, x i • colLastNeg M i) = v} := by
    rw [intrinsicInterior_projLast_facetSet_of_mem_facetGroupGamma (by decide) hw 0 γ hf hS01_u]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, hcg, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
    have hsum1 : ∀ g : Fin (2 - 1) → ℝ, (∑ i : Fin (2 - 1), g i) = g 0 := Fin.sum_univ_one
    constructor
    · rintro ⟨x, hx, rfl⟩; refine ⟨fun _ ↦ x 0, hx 0, ?_⟩
      ext row; simp only [Matrix.mulVec, dotProduct, botSubmatrix_apply, Pi.smul_apply,
        colLastNeg_apply, smul_eq_mul]; rw [hsum1, hemb]; ring
    · rintro ⟨x, hx, rfl⟩; refine ⟨fun _ ↦ x 3, fun b ↦ by fin_cases b; exact hx, ?_⟩
      ext row; simp only [Matrix.mulVec, dotProduct, botSubmatrix_apply, Pi.smul_apply,
        colLastNeg_apply, smul_eq_mul]; rw [hsum1, hemb]; ring
  refine ⟨by decide, by decide, hM, hw, hf, hS01_u, hint_eq, fun hbad ↦ ?_⟩
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ intrinsicInterior ℝ (projLast '' facetSet M w f) := by
    rw [hint_eq]; refine ⟨![0, 1], ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_⟩, by simp⟩
    rw [hcg, Finset.sum_singleton]; ext row; fin_cases row <;> norm_num [M]
  rw [hbad] at hmem; rcases hmem with ⟨v, ⟨x, _, hsum⟩, hv_eq⟩
  rw [hcg, Finset.sum_singleton] at hsum
  have hv0 : v = 0 := by rw [← hsum]; ext row; fin_cases row <;> simp [M]
  rw [hv0] at hv_eq; have h1 := congrFun hv_eq 1; simp at h1

/-! ### 2. Lemma 5.13 Boundary-Crossing Counterexample -/

private abbrev lcM : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ :=
  Matrix.of ![![1, 0, 2], ![0, 1, 1], ![-1, -1, -1]]
private abbrev lcσ01 : Set.powersetCard (Fin 3) 2 :=
  Set.powersetCard.ofCard (s := {0, 1}) (by decide)
private abbrev lcσ02 : Set.powersetCard (Fin 3) 2 :=
  Set.powersetCard.ofCard (s := {0, 2}) (by decide)
private abbrev lcσ12 : Set.powersetCard (Fin 3) 2 :=
  Set.powersetCard.ofCard (s := {1, 2}) (by decide)

private theorem lc_mulVec_intVec (z : Fin (2 + 1) → ℤ) :
    lcM *ᵥ intVec z = ![(z 0 : ℝ) + 2 * (z 2 : ℝ), (z 1 : ℝ) + (z 2 : ℝ),
      -((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ))] := by
  rw [mulVec_fin21]; exact fin3_ext (by simp) (by simp) (by simp; ring)

private theorem lc_frags :
    fragmentMatrix lcM lcσ01 = 1 ∧
      fragmentMatrix lcM lcσ02 = Matrix.of ![![1, 0, 2], ![0, 0, 1], ![0, 1, 0]] ∧
      fragmentMatrix lcM lcσ12 = Matrix.of ![![0, 0, 2], ![0, 1, 1], ![1, 0, 0]] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; refine Fin.addCases (fun r0 ↦ ?_) (fun r1 ↦ ?_) i
     · rw [frag_castAdd]
       fin_cases r0 <;> fin_cases j <;> simp [lcM, Set.powersetCard.ofCard, Matrix.one_apply]
     · rw [frag_natAdd]
       fin_cases r1; fin_cases j <;> simp [lcM, Set.powersetCard.ofCard, Matrix.one_apply])

private theorem lc_coords {v0 v1 v2 : ℝ} {z : Fin (2 + 1) → ℤ} {x : Fin (2 + 1) → ℝ} :
    (fragmentMatrix lcM lcσ01 *ᵥ x + lcM *ᵥ intVec z = ![v0, v1, v2] →
      x 0 + (z 0 : ℝ) + 2 * (z 2 : ℝ) = v0 ∧ x 1 + (z 1 : ℝ) + (z 2 : ℝ) = v1 ∧
        x 2 - ((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ)) = v2) ∧
    (fragmentMatrix lcM lcσ02 *ᵥ x + lcM *ᵥ intVec z = ![v0, v1, v2] →
      x 0 + 2 * x 2 + (z 0 : ℝ) + 2 * (z 2 : ℝ) = v0 ∧ x 2 + (z 1 : ℝ) + (z 2 : ℝ) = v1 ∧
        x 1 - ((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ)) = v2) ∧
    (fragmentMatrix lcM lcσ12 *ᵥ x + lcM *ᵥ intVec z = ![v0, v1, v2] →
      2 * x 2 + (z 0 : ℝ) + 2 * (z 2 : ℝ) = v0 ∧ x 1 + x 2 + (z 1 : ℝ) + (z 2 : ℝ) = v1 ∧
        x 0 - ((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ)) = v2) := by
  obtain ⟨hS01, hS02, hS12⟩ := lc_frags
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (first | rw [hS01, Matrix.one_mulVec, lc_mulVec_intVec] at h
           | rw [hS02, mulVec_fin21, lc_mulVec_intVec] at h
           | rw [hS12, mulVec_fin21, lc_mulVec_intVec] at h
     have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
     simp only [Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
     exact ⟨by linarith, by linarith, by linarith⟩)

private theorem lc_inv_data :
    IsUnit lcM.det ∧ IsGenericDirection lcM ![1, 1, 1] ∧
      (fragmentMatrix lcM lcσ01).det = 1 ∧ (fragmentMatrix lcM lcσ02).det = -1 ∧
      (fragmentMatrix lcM lcσ12).det = -2 ∧
      (fragmentMatrix lcM lcσ01)⁻¹ *ᵥ ![1, 1, 1] = ![1, 1, 1] ∧
      (fragmentMatrix lcM lcσ02)⁻¹ *ᵥ ![1, 1, 1] = ![-1, 1, 1] ∧
      (fragmentMatrix lcM lcσ12)⁻¹ *ᵥ ![1, 1, 1] = ![1, 1 / 2, 1 / 2] := by
  obtain ⟨hS01, hS02, hS12⟩ := lc_frags
  have hM : IsUnit lcM.det := by rw [Matrix.det_fin_three]; norm_num [lcM]
  have hd01 : (fragmentMatrix lcM lcσ01).det = 1 := by rw [hS01]; simp
  have hd02 : (fragmentMatrix lcM lcσ02).det = -1 := by rw [hS02, Matrix.det_fin_three]; norm_num
  have hd12 : (fragmentMatrix lcM lcσ12).det = -2 := by rw [hS12, Matrix.det_fin_three]; norm_num
  have hc01 : (fragmentMatrix lcM lcσ01)⁻¹ *ᵥ ![1, 1, 1] = ![1, 1, 1] :=
    (inv_mulVec_eq_iff (by rw [hd01]; norm_num) _ _).mpr (by rw [hS01]; simp)
  have hc02 : (fragmentMatrix lcM lcσ02)⁻¹ *ᵥ ![1, 1, 1] = ![-1, 1, 1] :=
    (inv_mulVec_eq_iff (by rw [hd02]; norm_num) _ _).mpr
      (by rw [hS02, mulVec_fin21]; exact fin3_ext (by norm_num) (by norm_num) (by norm_num))
  have hc12 : (fragmentMatrix lcM lcσ12)⁻¹ *ᵥ ![1, 1, 1] = ![1, 1 / 2, 1 / 2] :=
    (inv_mulVec_eq_iff (by rw [hd12]; norm_num) _ _).mpr
      (by rw [hS12, mulVec_fin21]; exact fin3_ext (by norm_num) (by norm_num) (by norm_num))
  have hM_mul : lcM *ᵥ ![-2, -1 / 2, 3 / 2] = ![1, 1, 1] := by
    rw [mulVec_fin21]; exact fin3_ext (by norm_num [lcM]) (by norm_num [lcM]) (by norm_num [lcM])
  refine ⟨hM, ⟨isColGeneric_of_mulVec hM ![-2, -1 / 2, 3 / 2] hM_mul
      (by intro i; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num),
    fun σ ↦ ?_, ?_, isColGeneric_one _ _ (by simp)⟩, hd01, hd02, hd12, hc01, hc02, hc12⟩
  · rcases psc32_cases σ with rfl | rfl | rfl
    · rw [isColGeneric_iff_inv_mulVec_ne_zero _ (by rw [hd01]; norm_num) _, hc01]
      intro i; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
    · rw [isColGeneric_iff_inv_mulVec_ne_zero _ (by rw [hd02]; norm_num) _, hc02]
      intro i; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
    · rw [isColGeneric_iff_inv_mulVec_ne_zero _ (by rw [hd12]; norm_num) _, hc12]
      intro i; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  · refine isColGeneric_two _ _ (by intro h; have := congrFun h 0; simp at this) fun j c hc ↦ ?_
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Matrix.col_apply, topSubmatrix_apply, smul_eq_mul, wFirst_apply]
      at h0 h1
    generalize (univCard (2 + 1)).val.orderEmbOfFin (univCard (2 + 1)).prop j = idx at h0 h1
    change c * lcM 0 idx = (![1, 1, 1] : Fin 3 → ℝ) 0 at h0
    change c * lcM 1 idx = (![1, 1, 1] : Fin 3 → ℝ) 1 at h1
    rcases fin3_cases idx with rfl | rfl | rfl
    · norm_num [lcM] at h1
    · norm_num [lcM] at h0
    · norm_num [lcM] at h0 h1; linarith

private theorem lc_signedTileCount_diag (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    signedTileCount (r := 2) (k := 1) lcM ![1, 1, 1] ![a, a, b] = -1 := by
  obtain ⟨hS01, _, hS12⟩ := lc_frags
  obtain ⟨_, hw, hd01, hd02, hd12, hc01, hc02, hc12⟩ := lc_inv_data
  have hsz : ∀ (z : Fin 3 → ℤ) (t : ℝ), 0 ≤ t → t < 1 →
      t - ((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ)) = b → -(z 0 + z 1 + z 2) = 0 := fun z t h0 h1 he ↦
    int_zero_Ioo (z := -(z 0 + z 1 + z 2)) (by push_cast; linarith) (by push_cast; linarith)
  have h01 : ∀ z : Fin 3 → ℤ, ![a, a, b] ∈ tile lcM ![1, 1, 1] z lcσ01 ↔ z = 0 := fun z ↦ by
    rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix _)
      (by rw [hd01]; norm_num), hc01]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.1 heq
      have := (hx 0).2 (by norm_num); have := (hx 1).2 (by norm_num)
      have hb2 := (hx 2).2 (by norm_num); have := hsz z (x 2) hb2.1 hb2.2 h2
      have := int_zero_Ioo (z := z 0 + 2 * z 2) (by push_cast; linarith) (by push_cast; linarith)
      have := int_zero_Ioo (z := z 1 + z 2) (by push_cast; linarith) (by push_cast; linarith)
      exact fin3_eq_zero (by omega) (by omega) (by omega)
    · rintro rfl; refine ⟨![a, a, b], ⟨![a, a, b], mem_box_of_pos
        (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num)
        (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
          exact ⟨by simp; linarith, by simp; linarith⟩), by rw [hS01]; simp⟩, by simp⟩
  have h02 : ∀ z : Fin 3 → ℤ, ![a, a, b] ∉ tile lcM ![1, 1, 1] z lcσ02 := fun z hm ↦ by
    rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix _)
      (by rw [hd02]; norm_num), hc02] at hm
    rcases hm with ⟨_, ⟨x, hx, rfl⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.1 heq
    have := (hx 0).1 (by norm_num); have hb1 := (hx 1).2 (by norm_num)
    have := (hx 2).2 (by norm_num); have := hsz z (x 1) hb1.1 hb1.2 h2
    have := int_zero_Ioo (z := z 1 + z 2) (by push_cast; linarith) (by push_cast; linarith)
    have := int_lt_of_cast (a := 0) (b := 2 * z 1 - z 0) (by push_cast; linarith)
    have := int_lt_of_cast (a := 2 * z 1 - z 0) (b := 2) (by push_cast; linarith); omega
  let z₁ : Fin 3 → ℤ := ![1, 0, -1]
  have h12 : ∀ z : Fin 3 → ℤ, ![a, a, b] ∈ tile lcM ![1, 1, 1] z lcσ12 ↔ z = 0 ∨ z = z₁ :=
    fun z ↦ by
    rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix _)
      (by rw [hd12]; norm_num), hc12]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.2 heq
      have hb0 := (hx 0).2 (by norm_num); have := (hx 1).2 (by norm_num)
      have := (hx 2).2 (by norm_num); have := hsz z (x 0) hb0.1 hb0.2 h2
      have := int_lt_of_cast (a := -2) (b := z 0 + 2 * z 2) (by push_cast; linarith)
      have := int_lt_of_cast (a := z 0 + 2 * z 2) (b := 1) (by push_cast; linarith)
      have := int_lt_of_cast (a := -2) (b := 2 * z 1 - z 0) (by push_cast; linarith)
      have := int_lt_of_cast (a := 2 * z 1 - z 0) (b := 2) (by push_cast; linarith)
      rcases (by omega : z 0 + 2 * z 2 = 0 ∨ z 0 + 2 * z 2 = -1) with hz02 | hz02
      · exact Or.inl (fin3_eq_zero (by omega) (by omega) (by omega))
      · exact Or.inr (fin3_ext (by simp [z₁]; omega) (by simp [z₁]; omega) (by simp [z₁]; omega))
    · rintro (rfl | rfl)
      · refine ⟨![a, a, b], ⟨![b, a / 2, a / 2], mem_box_of_pos
            (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num)
            (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
              exact ⟨by simp; linarith, by simp; linarith⟩), ?_⟩, by simp⟩
        change fragmentMatrix lcM lcσ12 *ᵥ ![b, a / 2, a / 2] = ![a, a, b]
        rw [hS12, mulVec_fin21]; exact fin3_ext (by simp; ring) (by simp) (by simp)
      · refine ⟨![1 + a, 1 + a, b], ⟨![b, (1 + a) / 2, (1 + a) / 2], mem_box_of_pos
            (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num)
            (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
              exact ⟨by simp; linarith, by simp; linarith⟩), ?_⟩, ?_⟩
        · change fragmentMatrix lcM lcσ12 *ᵥ ![b, (1 + a) / 2, (1 + a) / 2] = ![1 + a, 1 + a, b]
          rw [hS12, mulVec_fin21]; exact fin3_ext (by simp; ring) (by simp) (by simp)
        · change ![1 + a, 1 + a, b] + lcM *ᵥ intVec z₁ = ![a, a, b]
          rw [lc_mulVec_intVec]; exact fin3_ext (by simp [z₁]; ring) (by simp [z₁]) (by simp [z₁])
  classical
  let pI : PosTileIndex lcM := (0, ⟨lcσ01, by rw [hd01]; norm_num⟩)
  let n0 : NegTileIndex lcM := (0, ⟨lcσ12, by rw [hd12]; norm_num⟩)
  let n1 : NegTileIndex lcM := (z₁, ⟨lcσ12, by rw [hd12]; norm_num⟩)
  rw [signedTileCount_eq_finset_sum ![1, 1, 1] ![a, a, b] {pI} {n0, n1}]
  · have hne : n0 ≠ n1 := fun h ↦ by
      have h0 := congrFun (congrArg Prod.fst h) 0; simp [n0, n1, z₁] at h0
    rw [Finset.sum_singleton, Finset.sum_pair hne]
    simp only [posTile_def, negTile_def, pI, n0, n1, supportInd_of_mem ((h01 0).mpr rfl),
      supportInd_of_mem ((h12 0).mpr (Or.inl rfl)),
      supportInd_of_mem ((h12 z₁).mpr (Or.inr rfl))]; norm_num
  · rintro ⟨z, ⟨σ, hpos⟩⟩ hnot hm; rcases psc32_cases σ with rfl | rfl | rfl
    · have hz := (h01 z).mp hm; subst hz; exact hnot (Finset.mem_singleton.mpr rfl)
    · linarith [hd02]
    · linarith [hd12]
  · rintro ⟨z, ⟨σ, hneg⟩⟩ hnot hm; rcases psc32_cases σ with rfl | rfl | rfl
    · linarith [hd01]
    · exact h02 z hm
    · rcases (h12 z).mp hm with rfl | rfl
      · exact hnot (Finset.mem_insert_self _ _)
      · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem lc_facets_at_q (f : FacetIndex 2 1) :
    (![0, 0, 1 / 2] : Fin 3 → ℝ) ∈ facetSet lcM ![1, 1, 1] f ↔
      f ∈ ({⟨0, lcσ01, 0, 0⟩, ⟨0, lcσ01, 1, 0⟩, ⟨0, lcσ02, 0, 0⟩,
        ⟨![1, 1, -2], lcσ02, 2, 1⟩, ⟨0, lcσ12, 1, 0⟩, ⟨0, lcσ12, 2, 0⟩} :
        Finset (FacetIndex 2 1)) := by
  let w : Fin (2 + 1) → ℝ := ![1, 1, 1]
  obtain ⟨hS01, hS02, hS12⟩ := lc_frags
  obtain ⟨_, _, hd01, hd02, hd12, hc01, hc02, hc12⟩ := lc_inv_data
  have hu01 : IsUnit (fragmentMatrix lcM lcσ01).det := by rw [hd01]; norm_num
  have hu02 : IsUnit (fragmentMatrix lcM lcσ02).det := by rw [hd02]; norm_num
  have hu12 : IsUnit (fragmentMatrix lcM lcσ12).det := by rw [hd12]; norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hqf; rcases f with ⟨z, σ, j, s⟩
    let sv : ℤ := s.val; have hsv_r : (s.val : ℝ) = (sv : ℝ) := by simp [sv]
    have hsv_lt : s.val < 2 := s.isLt
    have hsumz : ∀ t : ℝ, 0 ≤ t → t < 1 → t - ((z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ)) = 1 / 2 →
        -(z 0 + z 1 + z 2) = 0 := fun t h0 h1 he ↦
      int_zero_Ioo (z := -(z 0 + z 1 + z 2)) (by push_cast; linarith) (by push_cast; linarith)
    have mk0 : ∀ {σ' j'}, z 0 = 0 → z 1 = 0 → z 2 = 0 → s.val = 0 →
        (⟨z, σ', j', s⟩ : FacetIndex 2 1) = ⟨0, σ', j', 0⟩ := fun h0 h1 h2 hs ↦ by
      congr 1
      · exact fin3_eq_zero h0 h1 h2
      · exact Fin.ext hs
    rcases psc32_cases σ with rfl | rfl | rfl
    · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ01, j, s⟩) hu01, hc01] at hqf
      rcases hqf with ⟨x, ⟨hxj, hxi⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.1 heq
      dsimp only at hxj hxi; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
      · have := (hxi 1 (by decide)).2 (by norm_num)
        have h2b := (hxi 2 (by decide)).2 (by norm_num); have := hsumz (x 2) h2b.1 h2b.2 h2
        have := int_zero_Ioc (z := z 1 + z 2) (by push_cast; linarith) (by push_cast; linarith)
        have := int_eq_of_cast (a := sv + z 0 + 2 * z 2) (b := 0) (by push_cast; linarith)
        exact Or.inl (mk0 (by omega) (by omega) (by omega) (by omega))
      · have := (hxi 0 (by decide)).2 (by norm_num)
        have h2b := (hxi 2 (by decide)).2 (by norm_num); have := hsumz (x 2) h2b.1 h2b.2 h2
        have := int_zero_Ioc (z := z 0 + 2 * z 2) (by push_cast; linarith)
          (by push_cast; linarith)
        have := int_eq_of_cast (a := sv + z 1 + z 2) (b := 0) (by push_cast; linarith)
        exact Or.inr (Or.inl (mk0 (by omega) (by omega) (by omega) (by omega)))
      · exact False.elim (half_ne_int (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
    · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ02, j, s⟩) hu02, hc02] at hqf
      rcases hqf with ⟨x, ⟨hxj, hxi⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.1 heq
      dsimp only at hxj hxi; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
      · have h1b := (hxi 1 (by decide)).2 (by norm_num)
        have := (hxi 2 (by decide)).2 (by norm_num); have := hsumz (x 1) h1b.1 h1b.2 h2
        have := int_zero_Ioc (z := z 1 + z 2) (by push_cast; linarith) (by push_cast; linarith)
        have := int_eq_of_cast (a := sv + z 0 - 2 * z 1) (b := 0) (by push_cast; linarith)
        exact Or.inr (Or.inr (Or.inl (mk0 (by omega) (by omega) (by omega) (by omega))))
      · exact False.elim (half_ne_int (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
      · have := (hxi 0 (by decide)).1 (by norm_num)
        have h1b := (hxi 1 (by decide)).2 (by norm_num); have := hsumz (x 1) h1b.1 h1b.2 h2
        have := int_eq_of_cast (a := sv + z 1 + z 2) (b := 0) (by push_cast; linarith)
        have := int_le_of_cast (a := -1) (b := 2 * sv + z 0 + 2 * z 2) (by push_cast; linarith)
        have := int_lt_of_cast (a := 2 * sv + z 0 + 2 * z 2) (b := 0) (by push_cast; linarith)
        right; right; right; left; congr 1
        · exact fin3_ext (by simp; omega) (by simp; omega) (by simp; omega)
        · exact Fin.ext (by omega)
    · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ12, j, s⟩) hu12, hc12] at hqf
      rcases hqf with ⟨x, ⟨hxj, hxi⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.2 heq
      dsimp only at hxj hxi; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
      · exact False.elim (half_ne_int (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
      · have h0b := (hxi 0 (by decide)).2 (by norm_num)
        have := (hxi 2 (by decide)).2 (by norm_num); have := hsumz (x 0) h0b.1 h0b.2 h2
        have := int_lt_of_cast (a := -2) (b := z 0 + 2 * z 2) (by push_cast; linarith)
        have := int_le_of_cast (a := z 0 + 2 * z 2) (b := 0) (by push_cast; linarith)
        have := int_eq_of_cast (a := 2 * sv + 2 * z 1 - z 0) (b := 0) (by push_cast; linarith)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk0 (by omega) (by omega) (by omega)
          (by omega))))))
      · have h0b := (hxi 0 (by decide)).2 (by norm_num)
        have := (hxi 1 (by decide)).2 (by norm_num); have := hsumz (x 0) h0b.1 h0b.2 h2
        have := int_eq_of_cast (a := 2 * sv + z 0 + 2 * z 2) (b := 0) (by push_cast; linarith)
        have := int_zero_Ioc (z := sv + z 1 + z 2) (by push_cast; linarith)
          (by push_cast; linarith)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk0 (by omega) (by omega) (by omega)
          (by omega))))))
  · have mkM : ∀ {z σ j s} (hu : IsUnit (fragmentMatrix lcM σ).det) (x : Fin 3 → ℝ),
        x ∈ facetCoordBox ((fragmentMatrix lcM σ)⁻¹ *ᵥ w) j s →
        fragmentMatrix lcM σ *ᵥ x + lcM *ᵥ intVec z = ![0, 0, 1 / 2] →
        (![0, 0, 1 / 2] : Fin 3 → ℝ) ∈ facetSet lcM w ⟨z, σ, j, s⟩ := fun hu x hx heq ↦ by
      rw [facetSet_of_isUnit_det w (f := ⟨_, _, _, _⟩) hu]; exact ⟨x, hx, heq⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mkM hu01 ![0, 0, 1 / 2] (by rw [hc01]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [exact absurd rfl hi; norm_num; norm_num]⟩)
        (by rw [hS01]; simp)
    · exact mkM hu01 ![0, 0, 1 / 2] (by rw [hc01]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [norm_num; exact absurd rfl hi; norm_num]⟩)
        (by rw [hS01]; simp)
    · exact mkM hu02 ![0, 1 / 2, 0] (by rw [hc02]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [exact absurd rfl hi; norm_num; norm_num]⟩)
        (by rw [hS02, mulVec_fin21]; exact fin3_ext (by norm_num) (by norm_num) (by norm_num))
    · exact mkM hu02 ![1, 1 / 2, 1] (by rw [hc02]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [norm_num; norm_num; exact absurd rfl hi]⟩)
        (by rw [hS02, mulVec_fin21, lc_mulVec_intVec]
            exact fin3_ext (by norm_num) (by norm_num) (by norm_num))
    · exact mkM hu12 ![1 / 2, 0, 0] (by rw [hc12]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [norm_num; exact absurd rfl hi; norm_num]⟩)
        (by rw [hS12, mulVec_fin21]; exact fin3_ext (by norm_num) (by norm_num) (by norm_num))
    · exact mkM hu12 ![1 / 2, 0, 0] (by rw [hc12]; exact ⟨by simp, fun i hi ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> [norm_num; norm_num; exact absurd rfl hi]⟩)
        (by rw [hS12, mulVec_fin21]; exact fin3_ext (by norm_num) (by norm_num) (by norm_num))

/-- **Lemma 5.13, relative-boundary crossing witness**: for $r = 2$,
$k = 1$, $M = \begin{bmatrix} 1 & 0 & 2 \\ 0 & 1 & 1 \\ -1 & -1 & -1 \end{bmatrix}$
($\det M = 2$), generic $\mathbf{w} = (1, 1, 1)$, $\mathbf{p} = (-1/20, -1/20, 9/20)$,
$\varepsilon = 1/10$, and $\mathbf{q} = (0, 0, 1/2) \in (\mathbf{p}, \mathbf{p} + \varepsilon
\mathbf{w})$, the closed segment $[\mathbf{p}, \mathbf{p} + \varepsilon \mathbf{w}]$ meets the
union of all tile facets in $\{\mathbf{q}\}$, yet $f(\mathbf{p} + \varepsilon \mathbf{w}) -
f(\mathbf{p}) = 0 \ne 2 = \sum_{F \ni \mathbf{q}} \mathrm{wsgn}(F)\mathrm{tsgn}(F)$. -/
theorem counterexample_lem_contrib_intrinsicFrontier :
    let M : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ :=
      Matrix.of ![![1, 0, 2], ![0, 1, 1], ![-1, -1, -1]]
    let w : Fin (2 + 1) → ℝ := ![1, 1, 1]
    let p : Fin (2 + 1) → ℝ := ![-1 / 20, -1 / 20, 9 / 20]
    let ε : ℝ := 1 / 10
    let q : Fin (2 + 1) → ℝ := ![0, 0, 1 / 2]
    0 < 2 ∧ 0 < 1 ∧ 0 < ε ∧
      ∃ (hM : IsUnit M.det) (hw : IsGenericDirection M w),
        q ∈ openSegment ℝ p (p + ε • w) ∧
        segment ℝ p (p + ε • w) ∩ (⋃ f : FacetIndex 2 1, facetSet M w f) = {q} ∧
        signedTileCount M w (p + ε • w) - signedTileCount M w p = 0 ∧
        (∑ f ∈ (finite_facetSet_containing hM hw q).toFinset, wsgn M w f * tsgn M f) = 2 ∧
        signedTileCount M w (p + ε • w) - signedTileCount M w p ≠
          ∑ f ∈ (finite_facetSet_containing hM hw q).toFinset, wsgn M w f * tsgn M f := by
  intro M w p ε q
  obtain ⟨hM, hw, hd01, hd02, hd12, hc01, hc02, hc12⟩ := lc_inv_data
  have hu01 : IsUnit (fragmentMatrix lcM lcσ01).det := by rw [hd01]; norm_num
  have hu02 : IsUnit (fragmentMatrix lcM lcσ02).det := by rw [hd02]; norm_num
  have hu12 : IsUnit (fragmentMatrix lcM lcσ12).det := by rw [hd12]; norm_num
  have hq_open : q ∈ openSegment ℝ p (p + ε • w) := by
    rw [openSegment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact fin3_ext (by norm_num [p, ε, w, q]) (by norm_num [p, ε, w, q])
      (by norm_num [p, ε, w, q])
  have hinter : segment ℝ p (p + ε • w) ∩ (⋃ f : FacetIndex 2 1, facetSet M w f) = {q} := by
    refine Set.Subset.antisymm ?_ fun u hu_eq ↦ ?_
    · rintro u ⟨hu_seg, hu_un⟩
      rw [segment_eq_image] at hu_seg; rcases hu_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      dsimp only at hu_un ⊢; rw [Set.mem_iUnion] at hu_un
      rcases hu_un with ⟨⟨z, σ, j, s⟩, hu_f⟩
      let t : ℝ := -1 / 20 + α / 10; let sv : ℤ := s.val
      have hsv_r : (s.val : ℝ) = (sv : ℝ) := by simp [sv]
      have ht_lo : -1 / 20 ≤ t := by dsimp [t]; linarith
      have ht_hi : t ≤ 1 / 20 := by dsimp [t]; linarith
      have hpt : (1 - α) • p + α • (p + ε • w) = ![t, t, 1 / 2 + t] :=
        fin3_ext (by simp [p, ε, w, t]; ring) (by simp [p, ε, w, t]; ring)
          (by simp [p, ε, w, t]; ring)
      rw [hpt] at hu_f ⊢
      have ht0 : ∀ n : ℤ, t = (n : ℝ) → t = 0 := fun n hn ↦ by
        simp [hn, int_zero_Ioo (z := n) (by linarith) (by linarith)]
      have hnot_h : ∀ n : ℤ, 1 / 2 + t ≠ (n : ℝ) := fun n hn ↦ by
        have := int_lt_of_cast (a := 0) (b := n) (by push_cast; linarith)
        have := int_lt_of_cast (a := n) (b := 1) (by push_cast; linarith); omega
      have ht_zero : t = 0 := by
        rcases psc32_cases σ with rfl | rfl | rfl
        · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ01, j, s⟩) hu01] at hu_f
          rcases hu_f with ⟨x, ⟨hxj, _⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.1 heq
          dsimp only at hxj; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
          · exact ht0 (sv + z 0 + 2 * z 2) (by push_cast; linarith)
          · exact ht0 (sv + z 1 + z 2) (by push_cast; linarith)
          · exact False.elim (hnot_h (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
        · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ02, j, s⟩) hu02] at hu_f
          rcases hu_f with ⟨x, ⟨hxj, _⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.1 heq
          dsimp only at hxj; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
          · exact ht0 (2 * z 1 - z 0 - sv) (by push_cast; linarith)
          · exact False.elim (hnot_h (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
          · exact ht0 (sv + z 1 + z 2) (by push_cast; linarith)
        · rw [facetSet_of_isUnit_det w (f := ⟨z, lcσ12, j, s⟩) hu12] at hu_f
          rcases hu_f with ⟨x, ⟨hxj, _⟩, heq⟩; obtain ⟨h0, h1, h2⟩ := lc_coords.2.2 heq
          dsimp only at hxj; rw [hsv_r] at hxj; rcases fin3_cases j with rfl | rfl | rfl
          · exact False.elim (hnot_h (sv - z 0 - z 1 - z 2) (by push_cast; linarith))
          · exact ht0 (2 * sv + 2 * z 1 - z 0) (by push_cast; linarith)
          · exact ht0 (2 * sv + z 0 + 2 * z 2) (by push_cast; linarith)
      rw [Set.mem_singleton_iff, ht_zero]
      exact fin3_ext (by simp [q]) (by simp [q]) (by simp [q])
    · rw [Set.mem_singleton_iff.mp hu_eq]
      exact ⟨openSegment_subset_segment ℝ _ _ hq_open, Set.mem_iUnion.mpr ⟨⟨0, lcσ01, 0, 0⟩,
        (lc_facets_at_q ⟨0, lcσ01, 0, 0⟩).mpr (Finset.mem_insert_self _ _)⟩⟩
  have hjump : signedTileCount M w (p + ε • w) - signedTileCount M w p = 0 := by
    have hpε : p + ε • w = ![1 / 20, 1 / 20, 11 / 20] :=
      fin3_ext (by norm_num [p, ε, w]) (by norm_num [p, ε, w]) (by norm_num [p, ε, w])
    have hps : p = ![19 / 20, 19 / 20, 9 / 20] + M *ᵥ intVec ![1, 0, -1] := by
      rw [lc_mulVec_intVec]; exact fin3_ext (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    rw [hpε, lc_signedTileCount_diag (1 / 20) (11 / 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hps, signedTileCount_add_mulVec_intVec,
      lc_signedTileCount_diag (19 / 20) (9 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]; norm_num
  have hsum :
      (∑ f ∈ (finite_facetSet_containing hM hw q).toFinset, wsgn M w f * tsgn M f) = 2 := by
    classical
    let f₁ : FacetIndex 2 1 := ⟨0, lcσ01, 0, 0⟩; let f₂ : FacetIndex 2 1 := ⟨0, lcσ01, 1, 0⟩
    let f₃ : FacetIndex 2 1 := ⟨0, lcσ02, 0, 0⟩
    let f₄ : FacetIndex 2 1 := ⟨![1, 1, -2], lcσ02, 2, 1⟩
    let f₅ : FacetIndex 2 1 := ⟨0, lcσ12, 1, 0⟩; let f₆ : FacetIndex 2 1 := ⟨0, lcσ12, 2, 0⟩
    have htoF : (finite_facetSet_containing hM hw q).toFinset = {f₁, f₂, f₃, f₄, f₅, f₆} := by
      ext f; rw [Set.Finite.mem_toFinset]; exact lc_facets_at_q f
    have hnd : ∀ a b : FacetIndex 2 1, (a.σ.val, a.j) ≠ (b.σ.val, b.j) → a ≠ b :=
      fun _ _ hne h ↦ hne (congrArg (fun x ↦ (x.σ.val, x.j)) h)
    rw [htoF,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]
                            rintro (h | h | h | h | h) <;> exact hnd _ _ (by decide) h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]
                            rintro (h | h | h | h) <;> exact hnd _ _ (by decide) h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]
                            rintro (h | h | h) <;> exact hnd _ _ (by decide) h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]
                            rintro (h | h) <;> exact hnd _ _ (by decide) h),
      Finset.sum_pair (hnd _ _ (by decide))]
    have hw_p : ∀ (f : FacetIndex 2 1), IsUnit (fragmentMatrix M f.σ).det →
        f.s = 0 → 0 < ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j → wsgn M w f = 1 :=
      fun _ hu hs hpos ↦ (wsgn_eq_one_iff_coord hw hu).mpr (Or.inl ⟨hs, hpos⟩)
    have hw_n : ∀ (f : FacetIndex 2 1), IsUnit (fragmentMatrix M f.σ).det →
        ¬ (f.s = 0 ∧ 0 < ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j ∨
          f.s = 1 ∧ ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j < 0) → wsgn M w f = -1 :=
      fun f hu hno ↦ (wsgn_eq_one_or_neg_one M w f).resolve_left
        (mt (wsgn_eq_one_iff_coord hw hu).mp hno)
    have ht_p : ∀ (f : FacetIndex 2 1), 0 < (fragmentMatrix M f.σ).det → tsgn M f = 1 :=
      fun f h ↦ (tsgn_eq_one_iff M f).mpr h
    have ht_n : ∀ (f : FacetIndex 2 1), (fragmentMatrix M f.σ).det < 0 → tsgn M f = -1 :=
      fun _ h ↦ (tsgn_eq_neg_one_iff_of_det_ne_zero (ne_of_lt h)).mpr h
    rw [
      hw_p f₁ hu01 rfl (by change 0 < ((fragmentMatrix lcM lcσ01)⁻¹ *ᵥ w) 0; rw [hc01]; norm_num),
      hw_p f₂ hu01 rfl (by change 0 < ((fragmentMatrix lcM lcσ01)⁻¹ *ᵥ w) 1; rw [hc01]; norm_num),
      hw_n f₃ hu02 (by dsimp only [f₃]; rw [hc02]; norm_num),
      hw_n f₄ hu02 (by dsimp only [f₄]; rw [hc02]; norm_num),
      hw_p f₅ hu12 rfl (by change 0 < ((fragmentMatrix lcM lcσ12)⁻¹ *ᵥ w) 1; rw [hc12]; norm_num),
      hw_p f₆ hu12 rfl (by change 0 < ((fragmentMatrix lcM lcσ12)⁻¹ *ᵥ w) 2; rw [hc12]; norm_num),
      ht_p f₁ (by change 0 < (fragmentMatrix lcM lcσ01).det; linarith),
      ht_p f₂ (by change 0 < (fragmentMatrix lcM lcσ01).det; linarith),
      ht_n f₃ (by change (fragmentMatrix lcM lcσ02).det < 0; linarith),
      ht_n f₄ (by change (fragmentMatrix lcM lcσ02).det < 0; linarith),
      ht_n f₅ (by change (fragmentMatrix lcM lcσ12).det < 0; linarith),
      ht_n f₆ (by change (fragmentMatrix lcM lcσ12).det < 0; linarith)]; norm_num
  exact ⟨by decide, by decide, by norm_num [ε], hM, hw, hq_open, hinter, hjump, hsum,
    by rw [hjump, hsum]; decide⟩

/-! ### 3. Section 5.5 Singular-Fragment Counterexample -/

/-- **Section 5.5 (`\label{thm:sameproj}` and `\label{cor:DoubleIntersection}`), singular-fragment
witness**: for $r = k = 1$, $M = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$, generic
$\mathbf{w} = (1, 2)$, $\tau = \emptyset$, $\mathbf{z} = \mathbf{0}$, and $\mathbf{p} = (0,
-1/2)$, $S_{\{1\}}(M)$ is singular, so neither $\mathbf{F}^\uparrow(\mathbf{0}, \tau)$ nor
$\mathbf{F}^\downarrow(\mathbf{0}, \tau)$ covers $Z(\overline{C}_{\widehat{\tau}}(M))$, and
$\mathbf{p}$ avoids all facet relative boundaries while lying in
$\mathbf{F}^\downarrow(\mathbf{0}, \tau)$ with no partner in
$\mathbf{F}^\uparrow(\mathbf{0}, \tau)$. -/
theorem counterexample_thm_sameproj_and_doubleIntersection_singular_fragment :
    let M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let w : Fin (1 + 1) → ℝ := ![1, 2]
    let τ : Set.powersetCard (Fin (1 + 1)) (1 - 1) :=
      Set.powersetCard.ofCard (s := ∅) (by decide)
    let p : Fin (1 + 1) → ℝ := ![0, -1 / 2]
    0 < 1 ∧ 0 < 1 ∧ IsUnit M.det ∧ IsGenericDirection M w ∧
      (⋃ f ∈ facetGroupTauUp (by decide) M w 0 τ, projLast '' facetSet M w f) ≠
        (· + projLast (M *ᵥ intVec 0)) ''
          halfOpenZonotope (botSubmatrix M (complTau (by decide) τ)) (wLast w) ∧
      (⋃ f ∈ facetGroupTauDown (by decide) M w 0 τ, projLast '' facetSet M w f) ≠
        (· + projLast (M *ᵥ intVec 0)) ''
          halfOpenZonotope (botSubmatrix M (complTau (by decide) τ)) (wLast w) ∧
      (∀ f ∈ facetGroupTau (by decide) 0 τ, p ∉ intrinsicFrontier ℝ (facetSet M w f)) ∧
      (∃ f ∈ facetGroupTau (by decide) 0 τ, p ∈ facetSet M w f) ∧
      ¬ (∃ f ∈ facetGroupTauUp (by decide) M w 0 τ, p ∈ facetSet M w f) := by
  intro M w τ p
  have hM : IsUnit M.det := by rw [Matrix.det_fin_two_of]; norm_num
  let σ₀ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {0}) (by decide)
  let σ₁ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {1}) (by decide)
  obtain ⟨hS0, hS1⟩ := frag_fin11_of 1 0 1 1
  have hS0_det : (fragmentMatrix M σ₀).det = -1 := by rw [hS0, Matrix.det_fin_two_of]; norm_num
  have hS0_u : IsUnit (fragmentMatrix M σ₀).det := by rw [hS0_det]; norm_num
  have hS1_det : (fragmentMatrix M σ₁).det = 0 := by rw [hS1, Matrix.det_fin_two_of]; norm_num
  have hS0_inv : (fragmentMatrix M σ₀)⁻¹ *ᵥ w = ![1, -2] :=
    (inv_mulVec_eq_iff hS0_u w ![1, -2]).mpr
      (by rw [hS0, mulVec_fin11]; ext i; fin_cases i <;> simp [w])
  have hw : IsGenericDirection M w :=
    isGeneric_fin11 hM ![1, 1]
      (by rw [mulVec_fin11]; ext i; rcases fin2_cases i with rfl | rfl <;> norm_num [M, w])
      (by intro i; rcases fin2_cases i with rfl | rfl <;> norm_num) (by simp [w]) (by simp [w])
      (by rw [isColGeneric_iff_inv_mulVec_ne_zero _ hS0_u w, hS0_inv]
          intro i; rcases fin2_cases i with rfl | rfl <;> norm_num)
      (isColGeneric_of_zero_row 0 (fun c ↦ by rw [hS1]; fin_cases c <;> simp) (by simp [w]))
  let f₀₀ : FacetIndex 1 1 := tildeFacet 0 σ₀ 0 0; let f₀₁ : FacetIndex 1 1 := tildeFacet 0 σ₀ 0 1
  have hf_cases : ∀ f ∈ facetGroupTau (by decide) 0 τ, f = f₀₀ ∨ f = f₀₁ ∨ f.σ = σ₁ := by
    intro f hf; obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupTau_iff (by decide) 0 τ f).mp hf
    rcases fin2_cases j with rfl | rfl
    · rw [show insertTau (by decide) τ 0 hj = σ₀ from
        Subtype.ext (by change insert (0 : Fin 2) ∅ = {0}; decide)]
      rcases fin2_cases s with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · exact Or.inr (Or.inr (Subtype.ext (by change insert (1 : Fin 2) ∅ = {1}; decide)))
  have h0_mem : (0 : Fin (1 + 1)) ∈ complTau (by decide) τ := by
    rw [mem_complTau]; change (0 : Fin 2) ∉ (∅ : Finset (Fin 2)); decide
  have hf₀₀_mem : f₀₀ ∈ facetGroupTau (by decide) 0 τ :=
    (mem_facetGroupTau_iff (by decide) 0 τ f₀₀).mpr ⟨0, h0_mem, 0, by
      rw [show insertTau (by decide) τ 0 h0_mem = σ₀ from
        Subtype.ext (by change insert (0 : Fin 2) ∅ = {0}; decide)]⟩
  have hf₀₀_w : wsgn M w f₀₀ = 1 := by
    rw [wsgn_tildeFacet_eq_one_iff_coord hw 0 0 0 hS0_u, hS0_inv]; norm_num
  have hf₀₁_w : wsgn M w f₀₁ = -1 := by rw [wsgn_tildeFacet_one_eq_neg hw 0 0 hS0_u, hf₀₀_w]
  have hσ₀_t : ∀ s, tsgn M (tildeFacet 0 σ₀ 0 s) = -1 := fun s ↦
    (tsgn_eq_neg_one_iff_of_det_ne_zero (by change (fragmentMatrix M σ₀).det ≠ 0; linarith)).mpr
      (by change (fragmentMatrix M σ₀).det < 0; linarith)
  have hf₀₀_nu : f₀₀ ∉ facetGroupTauUp (by decide) M w 0 τ := by
    rw [mem_facetGroupTauUp_iff, hf₀₀_w, hσ₀_t 0]; norm_num
  have hf₀₁_nd : f₀₁ ∉ facetGroupTauDown (by decide) M w 0 τ := by
    rw [mem_facetGroupTauDown_iff, hf₀₁_w, hσ₀_t 1]; norm_num
  have hp_f₀₀ : p ∈ facetSet M w f₀₀ ∧ p ∈ intrinsicInterior ℝ (facetSet M w f₀₀) := by
    have hint : p ∈ intrinsicInterior ℝ (facetSet M w f₀₀) := by
      rw [intrinsicInterior_facetSet hw (f := f₀₀) hS0_u]
      refine ⟨![0, 1 / 2], ⟨by simp [f₀₀], fun i hi ↦ by
        rcases fin2_cases i with rfl | rfl <;> [exact absurd (by simp [f₀₀]) hi; norm_num]⟩, ?_⟩
      change fragmentMatrix M σ₀ *ᵥ ![0, 1 / 2] + M *ᵥ intVec f₀₀.z = p
      rw [show f₀₀.z = 0 by simp [f₀₀], hS0, mulVec_fin11]
      ext row; rcases fin2_cases row with rfl | rfl <;> norm_num [p]
    exact ⟨intrinsicInterior_subset hint, hint⟩
  have hf₀₁_eq : f₀₁ = ⟨-(1 : ℤ) • Pi.single 0 1, σ₀, 0, 1⟩ := by
    simpa [f₀₁] using tildeFacet_of_mem (0 : Fin 2 → ℤ) (show (0 : Fin 2) ∈ σ₀.val by decide) 1
  have hf₀₁_cl : ∀ q ∈ closure (facetSet M w f₀₁), q 1 ≤ -1 := fun q hq ↦ by
    rw [hf₀₁_eq, closure_facetSet hw (f := ⟨-(1 : ℤ) • Pi.single 0 1, σ₀, 0, 1⟩) hS0_u] at hq
    rcases hq with ⟨x, hx, rfl⟩; have hx1 := (hx.2 1 (by decide)).1
    change (fragmentMatrix M σ₀ *ᵥ x + M *ᵥ intVec (-(1 : ℤ) • Pi.single 0 1)) 1 ≤ -1
    rw [hS0, mulVec_fin11, mulVec_fin11]
    simp only [M, Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      intVec_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]; norm_num; linarith
  have hbot_col : ∀ j : Fin 2, botSubmatrix M (complTau (by decide) τ) 0 j = -1 := fun j ↦ by
    rw [botSubmatrix_apply]
    generalize (complTau (by decide) τ).val.orderEmbOfFin (complTau (by decide) τ).prop j = idx
    fin_cases idx <;> simp [M]
  have hmem_z : ∀ t : ℝ, -2 < t → t < 0 → (![t] : Fin 1 → ℝ) ∈ (· + projLast (M *ᵥ intVec 0)) ''
      halfOpenZonotope (botSubmatrix M (complTau (by decide) τ)) (wLast w) := fun t hgt hlt ↦ by
    refine ⟨![t], ⟨min ((t + 2) / 4) (-t / 4), lt_min (by linarith) (by linarith),
      fun ε hε hεδ ↦ ?_⟩, by simp⟩
    have := lt_of_lt_of_le hεδ (min_le_left _ _); have := lt_of_lt_of_le hεδ (min_le_right _ _)
    rw [mem_closedZonotope_iff]
    refine ⟨fun _ ↦ -(t + 2 * ε) / 2, fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩
    ext row; fin_cases row
    change (∑ j : Fin 2, botSubmatrix M (complTau (by decide) τ) 0 j * (-(t + 2 * ε) / 2)) =
      t + ε * wLast w 0
    simp only [Fin.sum_univ_two, hbot_col, wLast_apply]; norm_num [w]; ring
  refine ⟨by decide, by decide, hM, hw, fun heq ↦ ?_, fun heq ↦ ?_, fun f hf hp_fr ↦ ?_,
    ⟨f₀₀, hf₀₀_mem, hp_f₀₀.1⟩, ?_⟩
  · have hz := hmem_z (-1 / 2) (by norm_num) (by norm_num)
    rw [← heq, Set.mem_iUnion₂] at hz; rcases hz with ⟨f, hf_up, q, hq, hq_proj⟩
    rcases hf_cases f ((mem_facetGroupTauUp_iff (by decide) M w 0 τ f).mp hf_up).1 with
      rfl | rfl | hσ1
    · exact hf₀₀_nu hf_up
    · have : q 1 = -1 / 2 := congrFun hq_proj 0; linarith [hf₀₁_cl q (subset_closure hq)]
    · rw [facetSet_of_not_isUnit_det w (by rw [hσ1, hS1_det]; simp)] at hq; exact hq
  · have hz := hmem_z (-3 / 2) (by norm_num) (by norm_num)
    rw [← heq, Set.mem_iUnion₂] at hz; rcases hz with ⟨f, hf_dn, q, hq, hq_proj⟩
    rcases hf_cases f ((mem_facetGroupTauDown_iff (by decide) M w 0 τ f).mp hf_dn).1 with
      rfl | rfl | hσ1
    · rw [show f₀₀ = ⟨0, σ₀, 0, 0⟩ from tildeFacet_zero 0 σ₀ 0,
        facetSet_of_isUnit_det w (f := ⟨0, σ₀, 0, 0⟩) hS0_u] at hq
      rcases hq with ⟨x, hx, rfl⟩
      have hx1 : x 1 ≤ 1 := by
        have h := (hx.2 1 (by decide)).1; rw [hS0_inv] at h; exact (h (by norm_num)).2
      have hq1 : (fragmentMatrix M σ₀ *ᵥ x + M *ᵥ intVec 0) 1 = -3 / 2 := congrFun hq_proj 0
      rw [hS0, mulVec_fin11] at hq1; simp at hq1; linarith
    · exact hf₀₁_nd hf_dn
    · rw [facetSet_of_not_isUnit_det w (by rw [hσ1, hS1_det]; simp)] at hq; exact hq
  · rcases hf_cases f hf with rfl | rfl | hσ1
    · exact ((mem_intrinsicInterior_facetSet_iff_notMem_intrinsicFrontier hp_f₀₀.1).mp
        hp_f₀₀.2) hp_fr
    · have := hf₀₁_cl p
        (intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hp_fr))
      simp [p] at this; linarith
    · rw [facetSet_of_not_isUnit_det w (by rw [hσ1, hS1_det]; simp),
        intrinsicFrontier_empty] at hp_fr; exact hp_fr
  · rintro ⟨f, hf_up, hp_f⟩
    rcases hf_cases f ((mem_facetGroupTauUp_iff (by decide) M w 0 τ f).mp hf_up).1 with
      rfl | rfl | hσ1
    · exact hf₀₀_nu hf_up
    · have := hf₀₁_cl p (subset_closure hp_f); simp [p] at this; linarith
    · rw [facetSet_of_not_isUnit_det w (by rw [hσ1, hS1_det]; simp)] at hp_f; exact hp_f

/-! ### 4. Section 7 Slice Periodicity Counterexamples -/

private theorem minorGcd_eq_one_of_unit_minor {r k : ℕ}
    (L : Matrix (Fin k) (Fin (r + k)) ℤ) (s : Set.powersetCard (Fin (r + k)) k)
    (hu : IsUnit (L.submatrix id (s.val.orderEmbOfFin s.prop)).det) : L.minorGcd = 1 := by
  have hdvd : L.minorGcd ∣ (1 : ℤ) :=
    (Matrix.minorGcd_dvd L (s.val.orderEmbOfFin s.prop).toEmbedding).trans
      (isUnit_iff_dvd_one.mp hu)
  exact Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg L) hdvd

private theorem one_inv_mulVec {d : ℕ} (v : Fin d → ℝ) :
    (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *ᵥ v = v :=
  (inv_mulVec_eq_iff (by simp) v v).mpr (Matrix.one_mulVec v)

/-- **Proposition 7.3 (Section 7), non-integer coset-shift witness**: for $r = k = 1$,
$M = \begin{bmatrix} \sqrt{2} & 1 \\ -1 & 0 \end{bmatrix}$ ($\det(M) = 1$), generic
$\mathbf{w} = (1, -1)$, and $\sigma = \{1\}$, $\overline{C}_{[2]}(M) = \begin{bmatrix} 1 & 0
\end{bmatrix}$ is integer-valued with maximal-minor GCD `1`, yet no $B \in \mathbb{R}^{1 \times
1}$ and integer shift $\mathbf{x}_1 \in \mathbb{Z}^1$ generate the nonempty slices of
$\mathcal{T}(\mathbf{z}, \sigma)$. -/
theorem counterexample_slice_periodicity_int_shift :
    let M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![Real.sqrt 2, 1], ![-1, 0]]
    let w : Fin (1 + 1) → ℝ := ![1, -1]
    let L : Matrix (Fin 1) (Fin (1 + 1)) ℤ := Matrix.of ![![1, 0]]
    let σ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {1}) (by decide)
    0 < 1 ∧ 0 < 1 ∧ IsUnit M.det ∧ IsGenericDirection M w ∧
      botSubmatrix M (univCard (1 + 1)) = L.map (Int.cast : ℤ → ℝ) ∧ L.minorGcd = 1 ∧
      ((L.submatrix id
        ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det).natAbs = 1 ∧
      ¬ ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (x₁ : Fin 1 → ℤ),
          {S : Set (Fin 1 → ℝ) |
              ∃ z : Fin (1 + 1) → ℤ, S = sliceFirst (tile M w z σ) ∧ S.Nonempty} =
            {S : Set (Fin 1 → ℝ) |
              ∃ u : Fin 1 → ℤ,
                S = (· + (intVec x₁ + B *ᵥ intVec u)) ''
                  halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)} := by
  intro M w L σ
  have hM : IsUnit M.det := by rw [Matrix.det_fin_two_of]; norm_num
  have hsqrt : Real.sqrt 2 ≠ 1 := fun h ↦ irrational_sqrt_two ⟨1, by simpa using h.symm⟩
  obtain ⟨hS0, hS1⟩ := frag_fin11_of (Real.sqrt 2) 1 (-1) 0
  have hS1_u : IsUnit (fragmentMatrix M σ).det := by rw [hS1, Matrix.det_fin_two_of]; norm_num
  have hw : IsGenericDirection M w :=
    isGeneric_fin11 hM ![1, 1 - Real.sqrt 2]
      (by rw [mulVec_fin11]; ext i; rcases fin2_cases i with rfl | rfl <;> simp [M, w])
      (by intro i; rcases fin2_cases i with rfl | rfl <;>
        [norm_num; exact sub_ne_zero.mpr hsqrt.symm])
      (by simp [w]) (by simp [w])
      (isColGeneric_of_zero_row 1 (fun c ↦ by rw [hS0]; fin_cases c <;> simp) (by simp [w]))
      (isColGeneric_of_mulVec hS1_u ![-1, 1]
        (by rw [hS1, mulVec_fin11]; ext i; rcases fin2_cases i with rfl | rfl <;> norm_num [w])
        (by intro i; rcases fin2_cases i with rfl | rfl <;> norm_num))
  have hL : botSubmatrix M (univCard (1 + 1)) = L.map (Int.cast : ℤ → ℝ) := by
    ext row col; fin_cases row; fin_cases col <;> simp [M, L, orderEmbOfFin_univ_apply]
  have hemb_cs :=
    emb_singleton (show (complFragment σ).val = {0} by decide) (complFragment σ).prop
  have hmdet :
      (L.submatrix id ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det = 1 := by
    rw [Matrix.det_unique]
    change L 0 ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop 0) = 1
    rw [hemb_cs]; simp [L]
  have hgcd : L.minorGcd = 1 :=
    minorGcd_eq_one_of_unit_minor L (complFragment σ) (by rw [hmdet]; exact isUnit_one)
  refine ⟨by decide, by decide, hM, hw, hL, hgcd, by rw [hmdet]; rfl, ?_⟩
  rintro ⟨B, x₁, hfam⟩
  have htop : topSubmatrix M σ = 1 := by
    have hemb_s := emb_singleton (show σ.val = {1} from rfl) σ.prop
    ext row col; rw [Fin.eq_zero row, Fin.eq_zero col, topSubmatrix_apply, hemb_s]; simp [M]
  have hparp : halfOpenParallelepiped (topSubmatrix M σ) (wFirst w) =
      {y : Fin 1 → ℝ | 0 ≤ y 0 ∧ y 0 < 1} := by
    rw [halfOpenParallelepiped_eq_of_isUnit_det (hw.topSubmatrix σ) (by rw [htop]; simp),
      htop, one_inv_mulVec]
    ext y; simp only [Matrix.one_mulVec, Set.mem_image, mem_halfOpenCoordBox_iff,
      Set.mem_ofPred_eq]
    have hw0 : (0 : ℝ) < wFirst w 0 := by simp [w]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hx 0).2 hw0, fun hy ↦ ⟨y, mem_box_of_pos
      (fun i ↦ by rw [Fin.eq_zero i]; exact hw0) (fun i ↦ by rw [Fin.eq_zero i]; exact hy), rfl⟩⟩
  have hS₀ : ((· + (intVec x₁ + B *ᵥ intVec 0)) ''
      halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) ∈
      {S : Set (Fin 1 → ℝ) | ∃ z : Fin (1 + 1) → ℤ, S = sliceFirst (tile M w z σ) ∧ S.Nonempty} :=
    hfam.symm ▸ ⟨0, rfl⟩
  rcases hS₀ with ⟨z, hz_eq, hz_ne⟩
  have hz_mem : botSubmatrix M (univCard (1 + 1)) *ᵥ intVec z ∈
      halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w) := by
    by_contra hnot; rw [sliceFirst_tile_eq_of_notMem (by decide) (by decide) hw hnot] at hz_eq
    rw [hz_eq] at hz_ne; exact Set.not_nonempty_empty hz_ne
  have hbot_cs : botSubmatrix M (complFragment σ) = 1 := by
    ext row col; rw [Fin.eq_zero row, Fin.eq_zero col, botSubmatrix_apply, hemb_cs]; simp [M]
  have hz0 : z 0 = 1 := by
    rw [halfOpenParallelepiped_eq_of_isUnit_det (hw.botSubmatrix _) (by rw [hbot_cs]; simp),
      hbot_cs, one_inv_mulVec] at hz_mem
    rcases hz_mem with ⟨y, hy, hy_eq⟩; simp only [Matrix.one_mulVec] at hy hy_eq
    have hy0_b := (hy 0).1 (show wLast w 0 < 0 by simp [w])
    have hy0_v : y 0 = (z 0 : ℝ) := by
      have h := congrFun hy_eq 0; rw [hL] at h
      simpa [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    rw [hy0_v] at hy0_b
    have := int_lt_of_cast (a := 0) (b := z 0) (by push_cast; exact hy0_b.1)
    have := int_le_of_cast (a := z 0) (b := 1) (by push_cast; exact hy0_b.2); omega
  rw [sliceFirst_tile_eq_of_mem (by decide) (by decide) hw hz_mem, hparp,
    intVec_zero, Matrix.mulVec_zero, add_zero] at hz_eq
  let c₁ : ℝ := (x₁ 0 : ℝ); let c₂ : ℝ := Real.sqrt 2 + (z 1 : ℝ)
  have htop_z : topSubmatrix M (univCard (1 + 1)) *ᵥ intVec z = ![c₂] := by
    ext row; fin_cases row
    simp [M, c₂, hz0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, orderEmbOfFin_univ_apply]
  rw [htop_z, show intVec x₁ = ![c₁] from by ext r; fin_cases r; simp [c₁]] at hz_eq
  have hsm : ∀ (c t : ℝ), (![t] : Fin 1 → ℝ) ∈ ((· + ![c]) '' {y : Fin 1 → ℝ | 0 ≤ y 0 ∧ y 0 < 1})
      ↔ c ≤ t ∧ t < c + 1 := fun c t ↦ by
    simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨y, hy, hy_eq⟩
      have h0 := congrFun hy_eq 0; simp only [Pi.add_apply, Matrix.cons_val_zero] at h0
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro ht
      exact ⟨![t - c], ⟨by simp; linarith, by simp; linarith⟩, by ext r; fin_cases r; simp⟩
  have hbd : ∀ t : ℝ, c₁ ≤ t ∧ t < c₁ + 1 ↔ c₂ ≤ t ∧ t < c₂ + 1 := fun t ↦ by
    rw [← hsm c₁ t, hz_eq, hsm c₂ t]
  have heq_c : Real.sqrt 2 = ((x₁ 0 - z 1 : ℤ) : ℝ) := by
    have : c₁ = c₂ := le_antisymm
      ((hbd c₂).mpr ⟨le_rfl, by linarith⟩).1 ((hbd c₁).mp ⟨le_rfl, by linarith⟩).1
    dsimp only [c₁, c₂] at this; push_cast; linarith
  exact irrational_sqrt_two ⟨x₁ 0 - z 1, by exact_mod_cast heq_c.symm⟩

/-- **Proposition 7.3 (Section 7), negative minor determinant witness**: for $r = 1$,
$k = 1$, $M = I_2$, generic $\mathbf{w} = (1, -1)$, $L = \begin{bmatrix} 0 & -1 \end{bmatrix}$,
and $\sigma = \{0\}$, `L.minorGcd = 1` and a nonempty slice exists at
$\mathbf{z} = \mathbf{0}$, yet $\det(\overline{C}_{\widehat{\sigma}}(M)) = -1 < 0$. -/
theorem exists_neg_det_botSubmatrix_complFragment :
    let M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let w : Fin (1 + 1) → ℝ := ![1, -1]
    let L : Matrix (Fin 1) (Fin (1 + 1)) ℤ := Matrix.of ![![0, -1]]
    let σ : Set.powersetCard (Fin (1 + 1)) 1 := Set.powersetCard.ofCard (s := {0}) (by decide)
    0 < 1 ∧ 0 < 1 ∧ IsUnit M.det ∧ IsGenericDirection M w ∧
      botSubmatrix M (univCard (1 + 1)) = L.map (Int.cast : ℤ → ℝ) ∧ L.minorGcd = 1 ∧
      (botSubmatrix M (complFragment σ)).det = -1 ∧ (sliceFirst (tile M w 0 σ)).Nonempty := by
  intro M w L σ
  have hM_one : M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM : IsUnit M.det := by rw [hM_one]; simp
  obtain ⟨hS0, hS1⟩ := frag_fin11_of 1 0 0 1
  have hS0_u : IsUnit (fragmentMatrix M σ).det := by rw [hS0, Matrix.det_fin_two_of]; norm_num
  have hw : IsGenericDirection M w :=
    isGeneric_fin11 hM ![1, -1] (by rw [hM_one]; simp [w])
      (by intro i; rcases fin2_cases i with rfl | rfl <;> norm_num) (by simp [w]) (by simp [w])
      (isColGeneric_of_mulVec hS0_u ![1, 1]
        (by rw [hS0, mulVec_fin11]; ext i; rcases fin2_cases i with rfl | rfl <;> norm_num [w])
        (by intro i; rcases fin2_cases i with rfl | rfl <;> norm_num))
      (isColGeneric_of_zero_row 0 (fun c ↦ by rw [hS1]; fin_cases c <;> simp) (by simp [w]))
  have hL : botSubmatrix M (univCard (1 + 1)) = L.map (Int.cast : ℤ → ℝ) := by
    ext row col; fin_cases row; fin_cases col <;> simp [M, L, orderEmbOfFin_univ_apply]
  have hemb_cs :=
    emb_singleton (show (complFragment σ).val = {1} by decide) (complFragment σ).prop
  have hmdet :
      (L.submatrix id ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det = -1 := by
    rw [Matrix.det_unique]
    change L 0 ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop 0) = -1
    rw [hemb_cs]; simp [L]
  have hgcd : L.minorGcd = 1 := minorGcd_eq_one_of_unit_minor L (complFragment σ)
    (by rw [hmdet]; exact isUnit_one.neg)
  have hbot_det : (botSubmatrix M (complFragment σ)).det = -1 := by
    rw [Matrix.det_unique]; change botSubmatrix M (complFragment σ) 0 0 = -1
    rw [botSubmatrix_apply, hemb_cs]; simp [M]
  have hne : (sliceFirst (tile M w 0 σ)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_sliceFirst_iff, tile_zero,
      halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hS0_u]
    have hinv : (fragmentMatrix M σ)⁻¹ *ᵥ w = ![1, 1] :=
      (inv_mulVec_eq_iff hS0_u w ![1, 1]).mpr
        (by rw [hS0, mulVec_fin11]; ext i; rcases fin2_cases i with rfl | rfl <;> norm_num [w])
    rw [hinv]; refine ⟨0, fun i ↦ ?_, by simp⟩; fin_cases i <;> norm_num
  exact ⟨by decide, by decide, hM, hw, hL, hgcd, hbot_det, hne⟩

end Papers.arxiv_2307_07900
