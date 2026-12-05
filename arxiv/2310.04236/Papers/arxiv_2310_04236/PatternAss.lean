module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.ArborallySatisfied
import Mathlib.Tactic.Linarith

/-!
# Arborally Satisfied Supersets for Pattern-Avoiding Point Sets (Theorem 1)

Formalization of **Theorem 1** (Section 1 & Section 3.1) of Berendsohn, Kozma, and Opler:
every planar point set `P` of size `n` in general position avoiding a permutation `π` of size
`k ≥ 1` admits an arborally satisfied superset `A ⊇ P` of cardinality bounded in terms of `n` and
the Füredi–Hajnal limit `c_π`. Also includes a formal counterexample illustrating why the
single-step merge update in Section 4 (`B = Q ∩ G(ℛ)`) produces a point set `A ∪ B` that is
locally monotone-connected within each non-homogeneous rectangle pair (Lemma
`p:ass-tww-invariants`) rather than already globally arborally satisfied before the final merge.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- **Theorem 1** (Section 1 & Section 3.1, Berendsohn–Kozma–Opler): Every planar point set `P`
of size `n` in general position avoiding a permutation `π` of size `k ≥ 1` admits an arborally
satisfied superset `A ⊇ P`. -/
theorem exists_arborallySatisfied_superset_of_avoidsPattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {P : Finset Point2} (hP : InGeneralPosition P)
    (hav : PointSetAvoidsPattern P π) :
    ∃ A : Finset Point2,
      P ⊆ A ∧ IsArborallySatisfied A ∧
      A.card ≤ P.card + (P.card - 1) * (2 * (2 * Nat.ceil (5 * π.furediHajnalLimit)) + 4) ^ 2 := by
  have htww := pointSetTwinWidth_le_of_avoidsPattern hk π hP hav
  exact exists_arborallySatisfied_superset_of_twinWidth htww

/-- Concrete example illustrating why the intermediate point set `A ∪ B` after a single merge step
in Section 4 (`Lemma p:ass-tww-invariants`) is not yet globally arborally satisfied (invariant (ii)
only enforces monotone connectivity across non-homogeneous rectangle pairs until all rectangles
merge): for `A = {(1, 0), (2, 1), (3, 2)}` with `Q₁ = {(1, 0)}`, `Q₂ = {(2, 1)}`, and
`R₃ = {(3, 2)}`, merging `Q₁` and `Q₂` into `Q = [1, 2] × [0, 1]` yields `B = {(1, 0), (1, 1),
(2, 0), (2, 1)}`, and `A ∪ B` is not arborally satisfied because the bounding box `[2, 3] × [1, 2]`
of `(2, 1)` and `(3, 2)` contains no third point of `A ∪ B`. -/
theorem counterexample_ass_naive_step_not_arborallySatisfied :
    let p₁ := mkPoint2 1 0
    let p₂ := mkPoint2 2 1
    let p₃ := mkPoint2 3 2
    let A : Finset Point2 := {p₁, p₂, p₃}
    let Q₁ := AxisRect.singleton p₁
    let Q₂ := AxisRect.singleton p₂
    let fam : Finset AxisRect := {Q₁, Q₂, AxisRect.singleton p₃}
    let B := (rectGrid fam).filter fun pt ↦ pt ∈ Q₁.merge Q₂
    ¬ IsArborallySatisfied (A ∪ B) := by
  classical
  intro p₁ p₂ p₃ A Q₁ Q₂ fam B hsat
  have hp2_B : p₂ ∈ B := by
    refine Finset.mem_filter.mpr ⟨mem_rectGrid_iff.mpr ⟨⟨Q₂, ?_, Or.inl (by simp [Q₂])⟩,
      ⟨Q₂, ?_, Or.inl (by simp [Q₂])⟩⟩, ?_⟩
    · simp [fam]
    · simp [fam]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Q₁, Q₂, p₁, p₂, AxisRect.merge_xMin, AxisRect.merge_xMax,
          AxisRect.merge_yMin, AxisRect.merge_yMax]
  have hp2_AB : p₂ ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hp2_B)
  have hp3_AB : p₃ ∈ A ∪ B := Finset.mem_union.mpr (Or.inl (by simp [A]))
  rcases hsat p₂ hp2_AB p₃ hp3_AB with
    hx | hy | ⟨r, hrAB, hrne1, hrne2, hx1, hx2, hy1, hy2⟩
  · simp [p₂, p₃] at hx
  · simp [p₂, p₃] at hy
  · simp only [xCoord_mkPoint2, yCoord_mkPoint2, p₂, p₃] at hx1 hx2 hy1 hy2
    have hxmin : min (2 : ℝ) 3 = 2 := min_eq_left (by norm_num)
    have hxmax : max (2 : ℝ) 3 = 3 := max_eq_right (by norm_num)
    have hymin : min (1 : ℝ) 2 = 1 := min_eq_left (by norm_num)
    have hymax : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
    rw [hxmin] at hx1; rw [hxmax] at hx2; rw [hymin] at hy1; rw [hymax] at hy2
    rcases Finset.mem_union.mp hrAB with hrA | hrB
    · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hrA
      rcases hrA with rfl | rfl | rfl
      · simp [p₁] at hx1
      · exact hrne1 rfl
      · exact hrne2 rfl
    · have hrQ := (Finset.mem_filter.mp hrB).2
      have hrx_le : xCoord r ≤ 2 := by
        have h1 : xCoord r ≤ max (1 : ℝ) 2 := by
          simpa [Q₁, Q₂, p₁, p₂, AxisRect.merge_xMax] using hrQ.2.1
        linarith [max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
      have hry_le : yCoord r ≤ 1 := by
        have h1 : yCoord r ≤ max (0 : ℝ) 1 := by
          simpa [Q₁, Q₂, p₁, p₂, AxisRect.merge_yMax] using hrQ.2.2.2
        linarith [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      apply hrne1
      apply point2_ext <;> simp [p₂] <;> linarith

end Papers.arxiv_2310_04236
