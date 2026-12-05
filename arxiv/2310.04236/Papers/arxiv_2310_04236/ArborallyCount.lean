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

public import Papers.arxiv_2310_04236.BalancedCorollaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arborally Satisfied Point Sets and Merge-Step Grid Intersection Counting

Formalization of the arborally satisfied point-set predicate (`\S 3.1`), the rectangle-side grid
`G(ℛ)`, and **Lemma `p:ass-tww-count`** (Section 4) of Berendsohn, Kozma, and Opler: when
`fam'` is obtained from `fam` by merging `Q₁, Q₂ ∈ fam` into `Q = Q₁.merge Q₂` and at most `d`
rectangles of `fam'` are non-homogeneous with `Q`, the newly covered grid set `Q ∩ G(fam)` has
cardinality at most `(2 * d + 4)^2`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- A planar point set `A` is *arborally satisfied* (`\S 3.1`, Demaine et al. 2007) if for every
pair of points `p, q ∈ A`, either `xCoord p = xCoord q`, `yCoord p = yCoord q`, or the closed
axis-parallel bounding box of `{p, q}` contains a third point `r ∈ A \ {p, q}`. -/
def IsArborallySatisfied (A : Finset Point2) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A,
    xCoord p = xCoord q ∨ yCoord p = yCoord q ∨
      ∃ r ∈ A, r ≠ p ∧ r ≠ q ∧
        min (xCoord p) (xCoord q) ≤ xCoord r ∧ xCoord r ≤ max (xCoord p) (xCoord q) ∧
        min (yCoord p) (yCoord q) ≤ yCoord r ∧ yCoord r ≤ max (yCoord p) (yCoord q)

/-- The set `G(ℛ)` of grid intersection points formed by extending all vertical sides (`xMin`,
`xMax`) and horizontal sides (`yMin`, `yMax`) of rectangles in `fam`. -/
noncomputable def rectGrid (fam : Finset AxisRect) : Finset Point2 := by
  classical
  exact ((fam.image AxisRect.xMin ∪ fam.image AxisRect.xMax) ×ˢ
    (fam.image AxisRect.yMin ∪ fam.image AxisRect.yMax)).image fun p ↦ mkPoint2 p.1 p.2

theorem mem_rectGrid_iff {fam : Finset AxisRect} {pt : Point2} :
    pt ∈ rectGrid fam ↔
      (∃ R ∈ fam, xCoord pt = R.xMin ∨ xCoord pt = R.xMax) ∧
      (∃ R ∈ fam, yCoord pt = R.yMin ∨ yCoord pt = R.yMax) := by
  classical
  simp only [rectGrid, Finset.mem_image, Finset.mem_product, Finset.mem_union]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [xCoord_mkPoint2, yCoord_mkPoint2]
    refine ⟨?_, ?_⟩
    · rcases hx with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
      · exact ⟨R, hR, Or.inl rfl⟩
      · exact ⟨R, hR, Or.inr rfl⟩
    · rcases hy with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
      · exact ⟨R, hR, Or.inl rfl⟩
      · exact ⟨R, hR, Or.inr rfl⟩
  · rintro ⟨⟨Rx, hRx, hx⟩, ⟨Ry, hRy, hy⟩⟩
    refine ⟨(xCoord pt, yCoord pt), ⟨?_, ?_⟩, ?_⟩
    · rcases hx with hx | hx
      · left; exact ⟨Rx, hRx, hx.symm⟩
      · right; exact ⟨Rx, hRx, hx.symm⟩
    · rcases hy with hy | hy
      · left; exact ⟨Ry, hRy, hy.symm⟩
      · right; exact ⟨Ry, hRy, hy.symm⟩
    · apply point2_ext <;> simp

noncomputable instance instDecidablePredMemAxisRect (R : AxisRect) : DecidablePred (· ∈ R) :=
  fun _ ↦ Classical.propDecidable _

/-- **Lemma `p:ass-tww-count`**: When `fam'` is obtained from `fam` by merging `Q₁, Q₂ ∈ fam` into
`Q = Q₁.merge Q₂` and at most `d` rectangles of `fam'` are non-homogeneous with `Q`, the set of
newly added grid points `Q ∩ G(fam)` has cardinality at most `(2 * d + 4)^2`. -/
theorem card_assStepAdded_le {fam fam' : Finset AxisRect} {Q₁ Q₂ : AxisRect} {d : ℕ}
    (hfam' : fam' = insert (Q₁.merge Q₂) ((fam \ {Q₁}) \ {Q₂}))
    (hdeg : (fam'.filter fun S ↦ S ≠ Q₁.merge Q₂ ∧ ¬ (Q₁.merge Q₂).IsHomogeneous S).card ≤ d) :
    ((rectGrid fam).filter fun pt ↦ pt ∈ Q₁.merge Q₂).card ≤ (2 * d + 4) ^ 2 := by
  classical
  set Q := Q₁.merge Q₂
  let rel0 : Finset AxisRect :=
    insert Q₁ (insert Q₂ (fam'.filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S))
  have hrel0_card : rel0.card ≤ d + 2 := by
    calc rel0.card
      _ ≤ (insert Q₂ (fam'.filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (fam'.filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ d + 2 := by omega
  let xs : Finset ℝ := rel0.image AxisRect.xMin ∪ rel0.image AxisRect.xMax
  let ys : Finset ℝ := rel0.image AxisRect.yMin ∪ rel0.image AxisRect.yMax
  have hxs_card : xs.card ≤ 2 * d + 4 := by
    calc xs.card
      _ ≤ (rel0.image AxisRect.xMin).card + (rel0.image AxisRect.xMax).card :=
          Finset.card_union_le _ _
      _ ≤ rel0.card + rel0.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (d + 2) + (d + 2) := Nat.add_le_add hrel0_card hrel0_card
      _ = 2 * d + 4 := by ring
  have hys_card : ys.card ≤ 2 * d + 4 := by
    calc ys.card
      _ ≤ (rel0.image AxisRect.yMin).card + (rel0.image AxisRect.yMax).card :=
          Finset.card_union_le _ _
      _ ≤ rel0.card + rel0.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (d + 2) + (d + 2) := Nat.add_le_add hrel0_card hrel0_card
      _ = 2 * d + 4 := by ring
  have hQ1_rel : Q₁ ∈ rel0 := Finset.mem_insert_self _ _
  have hQ2_rel : Q₂ ∈ rel0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx_mem : ∀ {R : AxisRect}, R ∈ rel0 → ∀ {x : ℝ}, (x = R.xMin ∨ x = R.xMax) → x ∈ xs := by
    intro R hR x hx
    simp only [xs, Finset.mem_union, Finset.mem_image]
    rcases hx with rfl | rfl
    · left; exact ⟨R, hR, rfl⟩
    · right; exact ⟨R, hR, rfl⟩
  have hy_mem : ∀ {R : AxisRect}, R ∈ rel0 → ∀ {y : ℝ}, (y = R.yMin ∨ y = R.yMax) → y ∈ ys := by
    intro R hR y hy
    simp only [ys, Finset.mem_union, Finset.mem_image]
    rcases hy with rfl | rfl
    · left; exact ⟨R, hR, rfl⟩
    · right; exact ⟨R, hR, rfl⟩
  have hsub : ((rectGrid fam).filter fun pt ↦ pt ∈ Q) ⊆
      (xs ×ˢ ys).image fun p ↦ mkPoint2 p.1 p.2 := by
    intro pt hpt
    rcases Finset.mem_filter.mp hpt with ⟨hgrid, hptQ⟩
    rcases mem_rectGrid_iff.mp hgrid with ⟨⟨Rx, hRx, hx⟩, ⟨Ry, hRy, hy⟩⟩
    have hptx : xCoord pt ∈ xs := by
      by_cases h1 : Rx = Q₁
      · subst h1; exact hx_mem hQ1_rel hx
      · by_cases h2 : Rx = Q₂
        · subst h2; exact hx_mem hQ2_rel hx
        · by_cases h3 : Rx = Q
          · subst h3
            rcases hx with hx | hx
            · simp only [Q, AxisRect.merge_xMin] at hx
              rcases min_cases Q₁.xMin Q₂.xMin with ⟨hm, _⟩ | ⟨hm, _⟩
              · exact hx_mem hQ1_rel (Or.inl (hx.trans hm))
              · exact hx_mem hQ2_rel (Or.inl (hx.trans hm))
            · simp only [Q, AxisRect.merge_xMax] at hx
              rcases max_cases Q₁.xMax Q₂.xMax with ⟨hm, _⟩ | ⟨hm, _⟩
              · exact hx_mem hQ1_rel (Or.inr (hx.trans hm))
              · exact hx_mem hQ2_rel (Or.inr (hx.trans hm))
          · have hRx_fam' : Rx ∈ fam' := by
              rw [hfam']
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hRx, Finset.mem_singleton.not.mpr h1⟩,
                 Finset.mem_singleton.not.mpr h2⟩)
            have hnhom : ¬ Q.IsHomogeneous Rx := by
              rintro ⟨hx_disj, _⟩
              rcases hx with hx | hx <;> rcases hx_disj with h | h <;>
                linarith [hptQ.1, hptQ.2.1, Rx.hx]
            have hRx_rel : Rx ∈ rel0 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hRx_fam', h3, hnhom⟩))
            exact hx_mem hRx_rel hx
    have hpty : yCoord pt ∈ ys := by
      by_cases h1 : Ry = Q₁
      · subst h1; exact hy_mem hQ1_rel hy
      · by_cases h2 : Ry = Q₂
        · subst h2; exact hy_mem hQ2_rel hy
        · by_cases h3 : Ry = Q
          · subst h3
            rcases hy with hy | hy
            · simp only [Q, AxisRect.merge_yMin] at hy
              rcases min_cases Q₁.yMin Q₂.yMin with ⟨hm, _⟩ | ⟨hm, _⟩
              · exact hy_mem hQ1_rel (Or.inl (hy.trans hm))
              · exact hy_mem hQ2_rel (Or.inl (hy.trans hm))
            · simp only [Q, AxisRect.merge_yMax] at hy
              rcases max_cases Q₁.yMax Q₂.yMax with ⟨hm, _⟩ | ⟨hm, _⟩
              · exact hy_mem hQ1_rel (Or.inr (hy.trans hm))
              · exact hy_mem hQ2_rel (Or.inr (hy.trans hm))
          · have hRy_fam' : Ry ∈ fam' := by
              rw [hfam']
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hRy, Finset.mem_singleton.not.mpr h1⟩,
                 Finset.mem_singleton.not.mpr h2⟩)
            have hnhom : ¬ Q.IsHomogeneous Ry := by
              rintro ⟨_, hy_disj⟩
              rcases hy with hy | hy <;> rcases hy_disj with h | h <;>
                linarith [hptQ.2.2.1, hptQ.2.2.2, Ry.hy]
            have hRy_rel : Ry ∈ rel0 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hRy_fam', h3, hnhom⟩))
            exact hy_mem hRy_rel hy
    refine Finset.mem_image.mpr ⟨(xCoord pt, yCoord pt), Finset.mem_product.mpr ⟨hptx, hpty⟩, ?_⟩
    apply point2_ext <;> simp
  calc ((rectGrid fam).filter fun pt ↦ pt ∈ Q).card
    _ ≤ ((xs ×ˢ ys).image fun p ↦ mkPoint2 p.1 p.2).card := Finset.card_le_card hsub
    _ ≤ (xs ×ˢ ys).card := Finset.card_image_le
    _ = xs.card * ys.card := Finset.card_product xs ys
    _ ≤ (2 * d + 4) * (2 * d + 4) := Nat.mul_le_mul hxs_card hys_card
    _ = (2 * d + 4) ^ 2 := by ring

end Papers.arxiv_2310_04236
