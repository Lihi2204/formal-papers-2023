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

public import Papers.arxiv_2310_04236.ArborallyCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arborally Satisfied Supersets for Low Twin-Width Point Sets (`Theorem p:ass-tww`)

Formalization of **Lemma `p:ass-tww-invariants`** and **Theorem `p:ass-tww`** (Section 4) of
Berendsohn, Kozma, and Opler: every planar point set `P` of size `n` and twin-width at most `d`
admits an arborally satisfied superset `A ⊇ P` of bounded cardinality, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- Monotone axis-parallel path connectivity `x ~_A y` used in `Lemma p:ass-tww-invariants`:
closed under axis-aligned segments and monotone intermediate relay points in `A`.
-/
inductive IsMonotoneConnected (A : Finset Point2) : Point2 → Point2 → Prop
  | refl (p : Point2) : IsMonotoneConnected A p p
  | base (p q : Point2) :
      (xCoord p = xCoord q ∨ yCoord p = yCoord q) →
      IsMonotoneConnected A p q
  | relay (p c q : Point2) :
      c ∈ A →
      min (xCoord p) (xCoord q) ≤ xCoord c → xCoord c ≤ max (xCoord p) (xCoord q) →
      min (yCoord p) (yCoord q) ≤ yCoord c → yCoord c ≤ max (yCoord p) (yCoord q) →
      IsMonotoneConnected A p c → IsMonotoneConnected A c q → IsMonotoneConnected A p q

private theorem IsMonotoneConnected.mono {A B : Finset Point2} (hAB : A ⊆ B)
    {p q : Point2} (h : IsMonotoneConnected A p q) : IsMonotoneConnected B p q := by
  induction h with
  | refl p => exact .refl p
  | base p q h => exact .base p q h
  | relay p c q hcA h1 h2 h3 h4 _ _ ih1 ih2 =>
    exact .relay p c q (hAB hcA) h1 h2 h3 h4 ih1 ih2

private theorem isArborallySatisfied_of_monotoneConnected {A : Finset Point2}
    (h : ∀ p ∈ A, ∀ q ∈ A, IsMonotoneConnected A p q) : IsArborallySatisfied A := by
  intro p hp q hq
  induction h p hp q hq with
  | refl p => exact Or.inl rfl
  | base _ _ hbase =>
    rcases hbase with hx | hy
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
  | relay p c q hcA h1 h2 h3 h4 _ _ ih1 ih2 =>
    by_cases hcp : c = p
    · subst hcp; exact ih2 hcA hq
    · by_cases hcq : c = q
      · subst hcq; exact ih1 hp hcA
      · exact Or.inr (Or.inr ⟨c, hcA, hcp, hcq, h1, h2, h3, h4⟩)


/-- Single-step invariant preservation (**Lemma `p:ass-tww-invariants`**): if `A` satisfies
`(i) ∀ R ∈ fam, (R ∩ G(fam)) ⊆ A`, `(ii) ∀ R, R' ∈ fam, ¬ R.IsHomogeneous R' → R ~_A R'`, and
`(iii) ∀ pt ∈ A, ∃ R ∈ fam, pt ∈ R`, and `fam' = insert (Q₁.merge Q₂) ((fam \ {Q₁}) \ {Q₂})`, then
`A' = A ∪ ((Q₁.merge Q₂) ∩ G(fam))` satisfies `(i)`, `(ii)`, and `(iii)` for `fam'`. -/
theorem assStep_invariants {fam fam' : Finset AxisRect} {Q₁ Q₂ : AxisRect}
    (hQ₁ : Q₁ ∈ fam) (hQ₂ : Q₂ ∈ fam)
    (hfam' : fam' = insert (Q₁.merge Q₂) ((fam \ {Q₁}) \ {Q₂}))
    {A : Finset Point2}
    (hinv1 : ∀ R ∈ fam, ∀ pt ∈ rectGrid fam, pt ∈ R → pt ∈ A)
    (hinv2 : ∀ R ∈ fam, ∀ R' ∈ fam, ¬ R.IsHomogeneous R' →
      ∀ x ∈ A, x ∈ R → ∀ y ∈ A, y ∈ R' → IsMonotoneConnected A x y)
    (hcov : ∀ pt ∈ A, ∃ R ∈ fam, pt ∈ R) :
    let B := (rectGrid fam).filter fun pt ↦ pt ∈ Q₁.merge Q₂
    let A' := A ∪ B
    (∀ R ∈ fam', ∀ pt ∈ rectGrid fam', pt ∈ R → pt ∈ A') ∧
    (∀ R ∈ fam', ∀ R' ∈ fam', ¬ R.IsHomogeneous R' →
      ∀ x ∈ A', x ∈ R → ∀ y ∈ A', y ∈ R' → IsMonotoneConnected A' x y) ∧
    (∀ pt ∈ A', ∃ R ∈ fam', pt ∈ R) := by
  classical
  set Q := Q₁.merge Q₂
  set B := (rectGrid fam).filter fun pt ↦ pt ∈ Q
  set A' := A ∪ B
  have hAA' : A ⊆ A' := Finset.subset_union_left
  have hBA' : B ⊆ A' := Finset.subset_union_right
  have hsub_fam : (fam \ {Q₁}) \ {Q₂} ⊆ fam := fun R hR ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR).1).1
  have hQ_fam' : Q ∈ fam' := by rw [hfam']; exact Finset.mem_insert_self _ _
  have hQ1_sub_Q : ∀ pt, pt ∈ Q₁ → pt ∈ Q := fun pt h ↦
    ⟨le_trans (min_le_left _ _) h.1, le_trans h.2.1 (le_max_left _ _),
     le_trans (min_le_left _ _) h.2.2.1, le_trans h.2.2.2 (le_max_left _ _)⟩
  have hQ2_sub_Q : ∀ pt, pt ∈ Q₂ → pt ∈ Q := fun pt h ↦
    ⟨le_trans (min_le_right _ _) h.1, le_trans h.2.1 (le_max_right _ _),
     le_trans (min_le_right _ _) h.2.2.1, le_trans h.2.2.2 (le_max_right _ _)⟩
  have hgrid_sub : rectGrid fam' ⊆ rectGrid fam := by
    intro pt hpt
    rcases mem_rectGrid_iff.mp hpt with ⟨⟨Rx, hRx, hx⟩, ⟨Ry, hRy, hy⟩⟩
    rw [hfam'] at hRx hRy
    rw [mem_rectGrid_iff]
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_insert.mp hRx with rfl | hRx'
      · rcases hx with hx | hx
        · simp only [Q, AxisRect.merge_xMin] at hx
          rcases min_cases Q₁.xMin Q₂.xMin with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inl (hx.trans hm)⟩
          · exact ⟨Q₂, hQ₂, Or.inl (hx.trans hm)⟩
        · simp only [Q, AxisRect.merge_xMax] at hx
          rcases max_cases Q₁.xMax Q₂.xMax with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inr (hx.trans hm)⟩
          · exact ⟨Q₂, hQ₂, Or.inr (hx.trans hm)⟩
      · exact ⟨Rx, hsub_fam hRx', hx⟩
    · rcases Finset.mem_insert.mp hRy with rfl | hRy'
      · rcases hy with hy | hy
        · simp only [Q, AxisRect.merge_yMin] at hy
          rcases min_cases Q₁.yMin Q₂.yMin with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inl (hy.trans hm)⟩
          · exact ⟨Q₂, hQ₂, Or.inl (hy.trans hm)⟩
        · simp only [Q, AxisRect.merge_yMax] at hy
          rcases max_cases Q₁.yMax Q₂.yMax with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inr (hy.trans hm)⟩
          · exact ⟨Q₂, hQ₂, Or.inr (hy.trans hm)⟩
      · exact ⟨Ry, hsub_fam hRy', hy⟩
  have hinv1' : ∀ R ∈ fam', ∀ pt ∈ rectGrid fam', pt ∈ R → pt ∈ A' := by
    intro R hR pt hpt hptR
    have hpt0 : pt ∈ rectGrid fam := hgrid_sub hpt
    rw [hfam'] at hR
    rcases Finset.mem_insert.mp hR with rfl | hR'
    · exact hBA' (Finset.mem_filter.mpr ⟨hpt0, hptR⟩)
    · exact hAA' (hinv1 R (hsub_fam hR') pt hpt0 hptR)
  have hcov' : ∀ pt ∈ A', ∃ R ∈ fam', pt ∈ R := by
    intro pt hpt
    rcases Finset.mem_union.mp hpt with hptA | hptB
    · rcases hcov pt hptA with ⟨R, hR, hptR⟩
      by_cases h1 : R = Q₁
      · subst h1; exact ⟨Q, hQ_fam', hQ1_sub_Q pt hptR⟩
      · by_cases h2 : R = Q₂
        · subst h2; exact ⟨Q, hQ_fam', hQ2_sub_Q pt hptR⟩
        · refine ⟨R, ?_, hptR⟩
          rw [hfam']
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hR, Finset.mem_singleton.not.mpr h1⟩,
             Finset.mem_singleton.not.mpr h2⟩)
    · exact ⟨Q, hQ_fam', (Finset.mem_filter.mp hptB).2⟩
  refine ⟨hinv1', ?_, hcov'⟩
  -- Helper: any two points in `B` are monotone-connected in `A'` (Case 2)
  have hB_conn : ∀ x ∈ B, ∀ y ∈ B, IsMonotoneConnected A' x y := by
    intro x hxB y hyB
    rcases Finset.mem_filter.mp hxB with ⟨hxG, hxQ⟩
    rcases Finset.mem_filter.mp hyB with ⟨hyG, hyQ⟩
    rcases mem_rectGrid_iff.mp hxG with ⟨hRx, _⟩
    rcases mem_rectGrid_iff.mp hyG with ⟨_, hRy⟩
    let z := mkPoint2 (xCoord x) (yCoord y)
    have hzB : z ∈ B := by
      refine Finset.mem_filter.mpr ⟨mem_rectGrid_iff.mpr ?_, ?_⟩
      · simpa [z] using ⟨hRx, hRy⟩
      · exact ⟨hxQ.1, hxQ.2.1, hyQ.2.2.1, hyQ.2.2.2⟩
    refine .relay x z y (hBA' hzB) (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z])
      (.base x z (Or.inl (by simp [z]))) (.base z y (Or.inr (by simp [z])))
  -- Helper: `x ∈ B` and `y ∈ A` with `y ∈ Q'` where `Q'` is non-homogeneous with `Q` (Cases 3 & 4)
  have hBQ'_conn : ∀ {Q' : AxisRect}, Q' ∈ fam → ¬ Q.IsHomogeneous Q' →
      ∀ x ∈ B, ∀ y ∈ A, y ∈ Q' → IsMonotoneConnected A' x y := by
    intro Q' hQ' hQQ' x hxB y hyA hyQ'
    have hQ'nhom : ¬ Q'.IsHomogeneous Q' := fun h ↦ by rcases h.1 with h1 | h1 <;> linarith [Q'.hx]
    by_cases hxQ' : x ∈ Q'
    · have hxA : x ∈ A := hinv1 Q' hQ' x (Finset.mem_filter.mp hxB).1 hxQ'
      exact (hinv2 Q' hQ' Q' hQ' hQ'nhom x hxA hxQ' y hyA hyQ').mono hAA'
    · rcases Finset.mem_filter.mp hxB with ⟨hxG, hxQ⟩
      rcases mem_rectGrid_iff.mp hxG with ⟨hRx, hRy⟩
      by_cases hxonQ' : Q'.xMin ≤ xCoord x ∧ xCoord x ≤ Q'.xMax
      · let cy : ℝ := if yCoord x < Q'.yMin then Q'.yMin else Q'.yMax
        let c := mkPoint2 (xCoord x) cy
        have hc_grid : c ∈ rectGrid fam := by
          rw [mem_rectGrid_iff]
          refine ⟨by simpa [c] using hRx, ⟨Q', hQ', ?_⟩⟩
          dsimp [c, cy]; split_ifs <;> simp
        have hcQ' : c ∈ Q' := by
          refine ⟨by simpa [c] using hxonQ'.1, by simpa [c] using hxonQ'.2, ?_, ?_⟩
          · dsimp [c, cy]; split_ifs <;> linarith [Q'.hy]
          · dsimp [c, cy]; split_ifs <;> linarith [Q'.hy]
        have hcA : c ∈ A := hinv1 Q' hQ' c hc_grid hcQ'
        have hcy_bounds : min (yCoord x) (yCoord y) ≤ yCoord c ∧
            yCoord c ≤ max (yCoord x) (yCoord y) := by
          have hy_not : ¬ (Q'.yMin ≤ yCoord x ∧ yCoord x ≤ Q'.yMax) :=
            fun hy_in ↦ hxQ' ⟨hxonQ'.1, hxonQ'.2, hy_in.1, hy_in.2⟩
          dsimp [c, cy]
          split_ifs with hlt
          · exact ⟨le_trans (min_le_left _ _) (le_of_lt hlt),
              le_trans hyQ'.2.2.1 (le_max_right _ _)⟩
          · have hgt : Q'.yMax < yCoord x := by
              by_contra hle; push Not at hle; exact hy_not ⟨by linarith, hle⟩
            exact ⟨le_trans (min_le_right _ _) hyQ'.2.2.2,
              le_trans (le_of_lt hgt) (le_max_left _ _)⟩
        exact .relay x c y (hAA' hcA) (by simp [c]) (by simp [c]) hcy_bounds.1 hcy_bounds.2
          (.base x c (Or.inl (by simp [c])))
          ((hinv2 Q' hQ' Q' hQ' hQ'nhom c hcA hcQ' y hyA hyQ').mono hAA')
      · by_cases hyonQ' : Q'.yMin ≤ yCoord x ∧ yCoord x ≤ Q'.yMax
        · let cx : ℝ := if xCoord x < Q'.xMin then Q'.xMin else Q'.xMax
          let c := mkPoint2 cx (yCoord x)
          have hc_grid : c ∈ rectGrid fam := by
            rw [mem_rectGrid_iff]
            refine ⟨⟨Q', hQ', ?_⟩, by simpa [c] using hRy⟩
            dsimp [c, cx]; split_ifs <;> simp
          have hcQ' : c ∈ Q' := by
            refine ⟨?_, ?_, by simpa [c] using hyonQ'.1, by simpa [c] using hyonQ'.2⟩
            · dsimp [c, cx]; split_ifs <;> linarith [Q'.hx]
            · dsimp [c, cx]; split_ifs <;> linarith [Q'.hx]
          have hcA : c ∈ A := hinv1 Q' hQ' c hc_grid hcQ'
          have hcx_bounds : min (xCoord x) (xCoord y) ≤ xCoord c ∧
              xCoord c ≤ max (xCoord x) (xCoord y) := by
            dsimp [c, cx]
            split_ifs with hlt
            · exact ⟨le_trans (min_le_left _ _) (le_of_lt hlt),
                le_trans hyQ'.1 (le_max_right _ _)⟩
            · have hgt : Q'.xMax < xCoord x := by
                by_contra hle; push Not at hle; exact hxonQ' ⟨by linarith, hle⟩
              exact ⟨le_trans (min_le_right _ _) hyQ'.2.1,
                le_trans (le_of_lt hgt) (le_max_left _ _)⟩
          exact .relay x c y (hAA' hcA) hcx_bounds.1 hcx_bounds.2 (by simp [c]) (by simp [c])
            (.base x c (Or.inr (by simp [c])))
            ((hinv2 Q' hQ' Q' hQ' hQ'nhom c hcA hcQ' y hyA hyQ').mono hAA')
        · have hx_out : xCoord x < Q'.xMin ∨ Q'.xMax < xCoord x := by
            by_contra h; push Not at h; exact hxonQ' h
          have hy_out : yCoord x < Q'.yMin ∨ Q'.yMax < yCoord x := by
            by_contra h; push Not at h; exact hyonQ' h
          let cx : ℝ := if xCoord x < Q'.xMin then Q'.xMin else Q'.xMax
          let cy : ℝ := if yCoord x < Q'.yMin then Q'.yMin else Q'.yMax
          let c := mkPoint2 cx cy
          have hc_grid : c ∈ rectGrid fam := by
            rw [mem_rectGrid_iff]
            refine ⟨⟨Q', hQ', ?_⟩, ⟨Q', hQ', ?_⟩⟩
            · dsimp [c, cx]; split_ifs <;> simp
            · dsimp [c, cy]; split_ifs <;> simp
          have hcQ' : c ∈ Q' := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [c, cx, cy] <;> split_ifs <;> linarith [Q'.hx, Q'.hy]
          have hcA : c ∈ A := hinv1 Q' hQ' c hc_grid hcQ'
          have hcx_bounds : min (xCoord x) (xCoord y) ≤ xCoord c ∧
              xCoord c ≤ max (xCoord x) (xCoord y) := by
            dsimp [c, cx]
            split_ifs with hlt
            · exact ⟨le_trans (min_le_left _ _) (le_of_lt hlt),
                le_trans hyQ'.1 (le_max_right _ _)⟩
            · have hgt : Q'.xMax < xCoord x := hx_out.resolve_left hlt
              exact ⟨le_trans (min_le_right _ _) hyQ'.2.1,
                le_trans (le_of_lt hgt) (le_max_left _ _)⟩
          have hcy_bounds : min (yCoord x) (yCoord y) ≤ yCoord c ∧
              yCoord c ≤ max (yCoord x) (yCoord y) := by
            dsimp [c, cy]
            split_ifs with hlt
            · exact ⟨le_trans (min_le_left _ _) (le_of_lt hlt),
                le_trans hyQ'.2.2.1 (le_max_right _ _)⟩
            · have hgt : Q'.yMax < yCoord x := hy_out.resolve_left hlt
              exact ⟨le_trans (min_le_right _ _) hyQ'.2.2.2,
                le_trans (le_of_lt hgt) (le_max_left _ _)⟩
          have hxc : IsMonotoneConnected A' x c := by
            by_cases hx_ov : Q'.xMin ≤ Q.xMax ∧ Q.xMin ≤ Q'.xMax
            · let z := mkPoint2 cx (yCoord x)
              have hcx_Q : Q.xMin ≤ cx ∧ cx ≤ Q.xMax := by
                dsimp [cx]
                split_ifs with hlt
                · exact ⟨le_trans hxQ.1 (le_of_lt hlt), hx_ov.1⟩
                · have hgt : Q'.xMax < xCoord x := hx_out.resolve_left hlt
                  exact ⟨hx_ov.2, le_trans (le_of_lt hgt) hxQ.2.1⟩
              have hzB : z ∈ B := by
                refine Finset.mem_filter.mpr ⟨mem_rectGrid_iff.mpr ⟨⟨Q', hQ', ?_⟩, ?_⟩,
                  ⟨hcx_Q.1, hcx_Q.2, hxQ.2.2.1, hxQ.2.2.2⟩⟩
                · dsimp [z, cx]; split_ifs <;> simp
                · simpa [z] using hRy
              refine .relay x z c (hBA' hzB) (by simp [z, c]) (by simp [z, c])
                (by simp [z]) (by simp [z])
                (.base x z (Or.inr (by simp [z]))) (.base z c (Or.inl (by simp [z, c])))
            · have hy_ov : Q'.yMin ≤ Q.yMax ∧ Q.yMin ≤ Q'.yMax := by
                by_contra hno
                exact hQQ' ⟨by
                  by_contra h1; push Not at h1
                  exact hx_ov ⟨by linarith, by linarith⟩, by
                  by_contra h2; push Not at h2
                  exact hno ⟨by linarith, by linarith⟩⟩
              let z := mkPoint2 (xCoord x) cy
              have hcy_Q : Q.yMin ≤ cy ∧ cy ≤ Q.yMax := by
                dsimp [cy]
                split_ifs with hlt
                · exact ⟨le_trans hxQ.2.2.1 (le_of_lt hlt), hy_ov.1⟩
                · have hgt : Q'.yMax < yCoord x := hy_out.resolve_left hlt
                  exact ⟨hy_ov.2, le_trans (le_of_lt hgt) hxQ.2.2.2⟩
              have hzB : z ∈ B := by
                refine Finset.mem_filter.mpr ⟨mem_rectGrid_iff.mpr ⟨?_, ⟨Q', hQ', ?_⟩⟩,
                  ⟨hxQ.1, hxQ.2.1, hcy_Q.1, hcy_Q.2⟩⟩
                · simpa [z] using hRx
                · dsimp [z, cy]; split_ifs <;> simp
              refine .relay x z c (hBA' hzB) (by simp [z]) (by simp [z])
                (by simp [z, c]) (by simp [z, c])
                (.base x z (Or.inl (by simp [z]))) (.base z c (Or.inr (by simp [z, c])))
          exact .relay x c y (hAA' hcA) hcx_bounds.1 hcx_bounds.2 hcy_bounds.1 hcy_bounds.2
            hxc ((hinv2 Q' hQ' Q' hQ' hQ'nhom c hcA hcQ' y hyA hyQ').mono hAA')
  -- Unified helper: `x ∈ A ∩ R ∩ Q` (`R ∈ fam`) and `y ∈ A ∩ Q'` (`¬ Q.IsHomogeneous Q'`)
  have hRQ'_conn : ∀ {R Q' : AxisRect}, R ∈ fam → Q' ∈ fam → ¬ Q.IsHomogeneous Q' →
      ∀ x ∈ A, x ∈ R → x ∈ Q → ∀ y ∈ A, y ∈ Q' → IsMonotoneConnected A' x y := by
    intro R Q' hR hQ' hQQ' x hxA hxR hxQ y hyA hyQ'
    by_cases hRQ' : ¬ R.IsHomogeneous Q'
    · exact (hinv2 R hR Q' hQ' hRQ' x hxA hxR y hyA hyQ').mono hAA'
    · push Not at hRQ'
      have hx_disj := hRQ'.1
      have hy_disj := hRQ'.2
      let rx : ℝ := if R.xMax < Q'.xMin then R.xMax else R.xMin
      let ry : ℝ := if R.yMax < Q'.yMin then R.yMax else R.yMin
      let rc := mkPoint2 rx ry
      have hrcR : rc ∈ R := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [rc, rx, ry] <;> split_ifs <;> linarith [R.hx, R.hy]
      have hrc_grid : rc ∈ rectGrid fam := by
        rw [mem_rectGrid_iff]
        refine ⟨⟨R, hR, ?_⟩, ⟨R, hR, ?_⟩⟩
        · dsimp [rc, rx]; split_ifs <;> simp
        · dsimp [rc, ry]; split_ifs <;> simp
      have hrcA : rc ∈ A := hinv1 R hR rc hrc_grid hrcR
      let zx : ℝ := max Q.xMin (min Q.xMax rx)
      let zy : ℝ := max Q.yMin (min Q.yMax ry)
      let z := mkPoint2 zx zy
      have hzx_grid : ∃ Rx ∈ fam, zx = Rx.xMin ∨ zx = Rx.xMax := by
        dsimp [zx]
        rcases le_total Q.xMax rx with h1 | h1
        · rw [min_eq_left h1, max_eq_right Q.hx]
          simp only [Q, AxisRect.merge_xMax]
          rcases max_cases Q₁.xMax Q₂.xMax with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inr hm⟩
          · exact ⟨Q₂, hQ₂, Or.inr hm⟩
        · rw [min_eq_right h1]
          rcases le_total Q.xMin rx with h2 | h2
          · rw [max_eq_right h2]
            refine ⟨R, hR, ?_⟩
            dsimp [rx]; split_ifs <;> simp
          · rw [max_eq_left h2]
            simp only [Q, AxisRect.merge_xMin]
            rcases min_cases Q₁.xMin Q₂.xMin with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact ⟨Q₁, hQ₁, Or.inl hm⟩
            · exact ⟨Q₂, hQ₂, Or.inl hm⟩
      have hzy_grid : ∃ Ry ∈ fam, zy = Ry.yMin ∨ zy = Ry.yMax := by
        dsimp [zy]
        rcases le_total Q.yMax ry with h1 | h1
        · rw [min_eq_left h1, max_eq_right Q.hy]
          simp only [Q, AxisRect.merge_yMax]
          rcases max_cases Q₁.yMax Q₂.yMax with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨Q₁, hQ₁, Or.inr hm⟩
          · exact ⟨Q₂, hQ₂, Or.inr hm⟩
        · rw [min_eq_right h1]
          rcases le_total Q.yMin ry with h2 | h2
          · rw [max_eq_right h2]
            refine ⟨R, hR, ?_⟩
            dsimp [ry]; split_ifs <;> simp
          · rw [max_eq_left h2]
            simp only [Q, AxisRect.merge_yMin]
            rcases min_cases Q₁.yMin Q₂.yMin with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact ⟨Q₁, hQ₁, Or.inl hm⟩
            · exact ⟨Q₂, hQ₂, Or.inl hm⟩
      have hzQ : z ∈ Q := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [z, zx]
        · simp [z, zx, max_le_iff, Q.hx]
        · simp [z, zy]
        · simp [z, zy, max_le_iff, Q.hy]
      have hzG : z ∈ rectGrid fam :=
        mem_rectGrid_iff.mpr ⟨by simpa [z] using hzx_grid, by simpa [z] using hzy_grid⟩
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hzG, hzQ⟩
      have hzR : z ∈ R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [z, zx, xCoord_mkPoint2]
          exact le_max_of_le_right (le_min (le_trans hxR.1 hxQ.2.1) (by simpa [rc] using hrcR.1))
        · simp only [z, zx, xCoord_mkPoint2]
          exact max_le (le_trans hxQ.1 hxR.2.1)
            (le_trans (min_le_right _ _) (by simpa [rc] using hrcR.2.1))
        · simp only [z, zy, yCoord_mkPoint2]
          exact le_max_of_le_right (le_min
            (le_trans hxR.2.2.1 hxQ.2.2.2) (by simpa [rc] using hrcR.2.2.1))
        · simp only [z, zy, yCoord_mkPoint2]
          exact max_le (le_trans hxQ.2.2.1 hxR.2.2.2)
            (le_trans (min_le_right _ _) (by simpa [rc] using hrcR.2.2.2))
      have hzA : z ∈ A := hinv1 R hR z hzG hzR
      have hrx_box : min (xCoord x) (xCoord y) ≤ rx ∧ rx ≤ max (xCoord x) (xCoord y) := by
        dsimp [rx]; split_ifs with hlt
        · exact ⟨le_trans (min_le_left _ _) hxR.2.1,
            le_trans (le_of_lt (lt_of_lt_of_le hlt hyQ'.1)) (le_max_right _ _)⟩
        · have hgt : Q'.xMax < R.xMin := hx_disj.resolve_left hlt
          exact ⟨le_trans (min_le_right _ _) (le_of_lt (lt_of_le_of_lt hyQ'.2.1 hgt)),
            le_trans hxR.1 (le_max_left _ _)⟩
      have hry_box : min (yCoord x) (yCoord y) ≤ ry ∧ ry ≤ max (yCoord x) (yCoord y) := by
        dsimp [ry]; split_ifs with hlt
        · exact ⟨le_trans (min_le_left _ _) hxR.2.2.2,
            le_trans (le_of_lt (lt_of_lt_of_le hlt hyQ'.2.2.1)) (le_max_right _ _)⟩
        · have hgt : Q'.yMax < R.yMin := hy_disj.resolve_left hlt
          exact ⟨le_trans (min_le_right _ _) (le_of_lt (lt_of_le_of_lt hyQ'.2.2.2 hgt)),
            le_trans hxR.2.2.1 (le_max_left _ _)⟩
      have hcx_box : min (xCoord x) (xCoord y) ≤ xCoord z ∧
          xCoord z ≤ max (xCoord x) (xCoord y) := by
        simp only [z, zx, xCoord_mkPoint2]
        exact ⟨le_max_of_le_right (le_min (le_trans (min_le_left _ _) hxQ.2.1) hrx_box.1),
          max_le (le_trans hxQ.1 (le_max_left _ _)) (le_trans (min_le_right _ _) hrx_box.2)⟩
      have hcy_box : min (yCoord x) (yCoord y) ≤ yCoord z ∧
          yCoord z ≤ max (yCoord x) (yCoord y) := by
        simp only [z, zy, yCoord_mkPoint2]
        exact ⟨le_max_of_le_right (le_min (le_trans (min_le_left _ _) hxQ.2.2.2) hry_box.1),
          max_le (le_trans hxQ.2.2.1 (le_max_left _ _)) (le_trans (min_le_right _ _) hry_box.2)⟩
      have hxz : IsMonotoneConnected A' x z :=
        (hinv2 R hR R hR (fun h ↦ by rcases h.1 with h1 | h1 <;> linarith [R.hx])
          x hxA hxR z hzA hzR).mono hAA'
      exact .relay x z y (hBA' hzB) hcx_box.1 hcx_box.2 hcy_box.1 hcy_box.2
        hxz (hBQ'_conn hQ' hQQ' z hzB y hyA hyQ')
  -- Symmetry helper for `IsMonotoneConnected`
  have hsymm : ∀ {p q : Point2}, IsMonotoneConnected A' p q → IsMonotoneConnected A' q p := by
    intro p q h
    induction h with
    | refl p => exact .refl p
    | base p q h => exact .base q p (h.imp Eq.symm Eq.symm)
    | relay p c q hc h1 h2 h3 h4 _ _ ih1 ih2 =>
      rw [min_comm (xCoord p) (xCoord q)] at h1
      rw [max_comm (xCoord p) (xCoord q)] at h2
      rw [min_comm (yCoord p) (yCoord q)] at h3
      rw [max_comm (yCoord p) (yCoord q)] at h4
      exact .relay q c p hc h1 h2 h3 h4 ih2 ih1
  -- Case I: any `x, y ∈ A ∪ B` in non-homogeneous rectangles `R, R' ∈ fam'` are monotone-connected
  have hAB_conn : ∀ {R R' : AxisRect}, R ∈ fam' → R' ∈ fam' → ¬ R.IsHomogeneous R' →
      ∀ x ∈ A ∪ B, x ∈ R → ∀ y ∈ A ∪ B, y ∈ R' → IsMonotoneConnected A' x y := by
    intro R R' hR hR' hRR' x hxAB hxR y hyAB hyR'
    rw [hfam'] at hR hR'
    rcases Finset.mem_insert.mp hR with rfl | hR_old <;>
      rcases Finset.mem_insert.mp hR' with rfl | hR'_old
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · rcases hcov x hxA with ⟨Rx, hRx, hxRx⟩
        have hQRx : ¬ Q.IsHomogeneous Rx := fun h ↦ by
          rcases h.1 with h1 | h1 <;> linarith [hxR.1, hxR.2.1, hxRx.1, hxRx.2.1]
        rcases Finset.mem_union.mp hyAB with hyA | hyB
        · rcases hcov y hyA with ⟨Ry, hRy, hyRy⟩
          have hQRy : ¬ Q.IsHomogeneous Ry := fun h ↦ by
            rcases h.1 with h1 | h1 <;> linarith [hyR'.1, hyR'.2.1, hyRy.1, hyRy.2.1]
          by_cases hRxRy : Rx.IsHomogeneous Ry
          · have hRx_nhom : ¬ Rx.IsHomogeneous Rx := fun h ↦ by
              rcases h.1 with h1 | h1 <;> linarith [Rx.hx]
            let cx_coord : ℝ := if Rx.xMax < Ry.xMin then Rx.xMax else Rx.xMin
            let cy_coord : ℝ := if Rx.yMax < Ry.yMin then Rx.yMax else Rx.yMin
            let cx := mkPoint2 cx_coord cy_coord
            have hcx_bounds :
                min (xCoord x) (xCoord y) ≤ cx_coord ∧ cx_coord ≤ max (xCoord x) (xCoord y) ∧
                min (yCoord x) (yCoord y) ≤ cy_coord ∧ cy_coord ≤ max (yCoord x) (yCoord y) := by
              have hxm1 := min_le_left (xCoord x) (xCoord y)
              have hxm2 := min_le_right (xCoord x) (xCoord y)
              have hxM1 := le_max_left (xCoord x) (xCoord y)
              have hxM2 := le_max_right (xCoord x) (xCoord y)
              have hym1 := min_le_left (yCoord x) (yCoord y)
              have hym2 := min_le_right (yCoord x) (yCoord y)
              have hyM1 := le_max_left (yCoord x) (yCoord y)
              have hyM2 := le_max_right (yCoord x) (yCoord y)
              dsimp only [cx_coord, cy_coord]
              rcases hRxRy with ⟨hx1 | hx2, hy1 | hy2⟩
              · simp only [hx1, hy1, ↓reduceIte]
                refine ⟨?_, ?_, ?_, ?_⟩ <;>
                  linarith [hxRx.1, hxRx.2.1, hxRx.2.2.1, hxRx.2.2.2,
                    hyRy.1, hyRy.2.1, hyRy.2.2.1, hyRy.2.2.2]
              · have hny : ¬ Rx.yMax < Ry.yMin := by linarith [Rx.hy, Ry.hy]
                simp only [hx1, hny, ↓reduceIte]
                refine ⟨?_, ?_, ?_, ?_⟩ <;>
                  linarith [hxRx.1, hxRx.2.1, hxRx.2.2.1, hxRx.2.2.2,
                    hyRy.1, hyRy.2.1, hyRy.2.2.1, hyRy.2.2.2]
              · have hnx : ¬ Rx.xMax < Ry.xMin := by linarith [Rx.hx, Ry.hx]
                simp only [hnx, hy1, ↓reduceIte]
                refine ⟨?_, ?_, ?_, ?_⟩ <;>
                  linarith [hxRx.1, hxRx.2.1, hxRx.2.2.1, hxRx.2.2.2,
                    hyRy.1, hyRy.2.1, hyRy.2.2.1, hyRy.2.2.2]
              · have hnx : ¬ Rx.xMax < Ry.xMin := by linarith [Rx.hx, Ry.hx]
                have hny : ¬ Rx.yMax < Ry.yMin := by linarith [Rx.hy, Ry.hy]
                simp only [hnx, hny, ↓reduceIte]
                refine ⟨?_, ?_, ?_, ?_⟩ <;>
                  linarith [hxRx.1, hxRx.2.1, hxRx.2.2.1, hxRx.2.2.2,
                    hyRy.1, hyRy.2.1, hyRy.2.2.1, hyRy.2.2.2]
            have hcx_Rx : cx ∈ Rx := by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [cx, cx_coord, cy_coord] <;>
                split_ifs <;> linarith [Rx.hx, Rx.hy]
            have hcx_B : cx ∈ B := by
              refine Finset.mem_filter.mpr ⟨mem_rectGrid_iff.mpr ⟨⟨Rx, hRx, ?_⟩, ⟨Rx, hRx, ?_⟩⟩, ?_⟩
              · dsimp [cx, cx_coord]; split_ifs <;> simp
              · dsimp [cx, cy_coord]; split_ifs <;> simp
              · exact ⟨le_trans (le_min hxR.1 hyR'.1) hcx_bounds.1,
                  le_trans hcx_bounds.2.1 (max_le hxR.2.1 hyR'.2.1),
                  le_trans (le_min hxR.2.2.1 hyR'.2.2.1) hcx_bounds.2.2.1,
                  le_trans hcx_bounds.2.2.2 (max_le hxR.2.2.2 hyR'.2.2.2)⟩
            have hcx_A : cx ∈ A := hinv1 Rx hRx cx (Finset.mem_filter.mp hcx_B).1 hcx_Rx
            exact .relay x cx y (hBA' hcx_B)
              (by simpa [cx] using hcx_bounds.1) (by simpa [cx] using hcx_bounds.2.1)
              (by simpa [cx] using hcx_bounds.2.2.1) (by simpa [cx] using hcx_bounds.2.2.2)
              ((hinv2 Rx hRx Rx hRx hRx_nhom x hxA hxRx cx hcx_A hcx_Rx).mono hAA')
              (hBQ'_conn hRy hQRy cx hcx_B y hyA hyRy)
          · exact (hinv2 Rx hRx Ry hRy hRxRy x hxA hxRx y hyA hyRy).mono hAA'
        · exact hsymm (hBQ'_conn hRx hQRx y hyB x hxA hxRx)
      · rcases Finset.mem_union.mp hyAB with hyA | hyB
        · rcases hcov y hyA with ⟨Ry, hRy, hyRy⟩
          have hQRy : ¬ Q.IsHomogeneous Ry := fun h ↦ by
            rcases h.1 with h1 | h1 <;> linarith [hyR'.1, hyR'.2.1, hyRy.1, hyRy.2.1]
          exact hBQ'_conn hRy hQRy x hxB y hyA hyRy
        · exact hB_conn x hxB y hyB
    · have hR'_fam : R' ∈ fam := hsub_fam hR'_old
      have hyA : y ∈ A := by
        rcases Finset.mem_union.mp hyAB with hyA | hyB
        · exact hyA
        · exact hinv1 R' hR'_fam y (Finset.mem_filter.mp hyB).1 hyR'
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · rcases hcov x hxA with ⟨Rx, hRx, hxRx⟩
        exact hRQ'_conn hRx hR'_fam hRR' x hxA hxRx hxR y hyA hyR'
      · exact hBQ'_conn hR'_fam hRR' x hxB y hyA hyR'
    · have hR_fam : R ∈ fam := hsub_fam hR_old
      have hQR : ¬ Q.IsHomogeneous R := fun h ↦ hRR' ⟨h.1.symm, h.2.symm⟩
      have hxA : x ∈ A := by
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exact hxA
        · exact hinv1 R hR_fam x (Finset.mem_filter.mp hxB).1 hxR
      rcases Finset.mem_union.mp hyAB with hyA | hyB
      · rcases hcov y hyA with ⟨Ry, hRy, hyRy⟩
        exact hsymm (hRQ'_conn hRy hR_fam hQR y hyA hyRy hyR' x hxA hxR)
      · exact hsymm (hBQ'_conn hR_fam hQR y hyB x hxA hxR)
    · have hR_fam : R ∈ fam := hsub_fam hR_old
      have hR'_fam : R' ∈ fam := hsub_fam hR'_old
      have hxA : x ∈ A := by
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exact hxA
        · exact hinv1 R hR_fam x (Finset.mem_filter.mp hxB).1 hxR
      have hyA : y ∈ A := by
        rcases Finset.mem_union.mp hyAB with hyA | hyB
        · exact hyA
        · exact hinv1 R' hR'_fam y (Finset.mem_filter.mp hyB).1 hyR'
      exact (hinv2 R hR_fam R' hR'_fam hRR' x hxA hxR y hyA hyR').mono hAA'
  exact fun R hR R' hR' hRR' x hxR y hyR' ↦ hAB_conn hR hR' hRR' x hxR y hyR'

/-- **Theorem `p:ass-tww`** (Section 5, Berendsohn–Kozma–Opler): Every planar point set `P` of
size `n` and twin-width at most `d` admits an arborally satisfied superset `A ⊇ P` of size at most
`n + (n - 1) * (2 * d + 4)^2 = O(n * d^2)`. -/
theorem exists_arborallySatisfied_superset_of_twinWidth {P : Finset Point2} {d : ℕ}
    (htww : pointSetTwinWidth P ≤ d) :
    ∃ A : Finset Point2,
      P ⊆ A ∧ IsArborallySatisfied A ∧
      A.card ≤ P.card + (P.card - 1) * (2 * d + 4) ^ 2 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · refine ⟨∅, Finset.Subset.refl _, ?_, by simp⟩
    intro p hp; simp at hp
  · have hn : 1 ≤ P.card := hPne.card_pos
    rcases pointSetTwinWidth_spec hPne with ⟨ms, hwide0⟩
    have hwide : ms.IsWide d := fun i R hR ↦ lt_of_lt_of_le (hwide0 i R hR) htww
    let stepPair : (i : ℕ) → (hi_lt : i < P.card) →
        { A : Finset Point2 //
          P ⊆ A ∧ A.card ≤ P.card + i * (2 * d + 4) ^ 2 ∧
          (∀ R ∈ ms.families ⟨i, hi_lt⟩, ∀ pt ∈ rectGrid (ms.families ⟨i, hi_lt⟩),
            pt ∈ R → pt ∈ A) ∧
          (∀ R ∈ ms.families ⟨i, hi_lt⟩, ∀ R' ∈ ms.families ⟨i, hi_lt⟩,
            ¬ R.IsHomogeneous R' →
            ∀ x ∈ A, x ∈ R → ∀ y ∈ A, y ∈ R' → IsMonotoneConnected A x y) ∧
          (∀ pt ∈ A, ∃ R ∈ ms.families ⟨i, hi_lt⟩, pt ∈ R) } :=
      Nat.rec
        (fun h0 ↦ ⟨P, Finset.Subset.refl _, by simp,
          by
            rw [ms.init h0]
            intro R hR pt hpt hptR
            rcases Finset.mem_image.mp hR with ⟨p, hpP, rfl⟩
            rw [AxisRect.mem_singleton_iff.mp hptR]
            exact hpP,
          by
            rw [ms.init h0]
            intro R hR R' hR' hRR' x _ hxR y _ hyR'
            rcases Finset.mem_image.mp hR with ⟨p, _, rfl⟩
            rcases Finset.mem_image.mp hR' with ⟨q, _, rfl⟩
            rw [AxisRect.mem_singleton_iff.mp hxR, AxisRect.mem_singleton_iff.mp hyR']
            refine .base p q ?_
            by_cases hxe : xCoord p = xCoord q
            · exact Or.inl hxe
            · right
              by_contra hye
              apply hRR'
              simp only [AxisRect.IsHomogeneous_def, AxisRect.singleton_xMin,
                AxisRect.singleton_xMax, AxisRect.singleton_yMin, AxisRect.singleton_yMax]
              exact ⟨lt_or_gt_of_ne hxe, lt_or_gt_of_ne hye⟩,
          by
            rw [ms.init h0]
            intro pt hpt
            exact ⟨AxisRect.singleton pt, Finset.mem_image_of_mem _ hpt,
              AxisRect.mem_singleton_iff.mpr rfl⟩⟩)
        (fun i ih hi ↦
          let prev := ih (Nat.lt_of_succ_lt hi)
          let hstep := ms.step i hi
          let Q₁ := Classical.choose hstep
          let Q₂ := Classical.choose (Classical.choose_spec hstep)
          let hspec := Classical.choose_spec (Classical.choose_spec hstep)
          let fam := ms.families ⟨i, Nat.lt_of_succ_lt hi⟩
          let B := (rectGrid fam).filter fun pt ↦ pt ∈ Q₁.merge Q₂
          let A' := prev.1 ∪ B
          have hdeg : ((ms.families ⟨i + 1, hi⟩).filter
              fun S ↦ S ≠ Q₁.merge Q₂ ∧ ¬ (Q₁.merge Q₂).IsHomogeneous S).card ≤ d := by
            have hQmem : Q₁.merge Q₂ ∈ ms.families ⟨i + 1, hi⟩ := by
              rw [hspec.2.2.2]; exact Finset.mem_insert_self _ _
            have hlt := hwide ⟨i + 1, hi⟩ (Q₁.merge Q₂) hQmem
            rw [redGraph_degree_eq] at hlt
            omega
          have hB_card : B.card ≤ (2 * d + 4) ^ 2 := card_assStepAdded_le hspec.2.2.2 hdeg
          have hcard' : A'.card ≤ P.card + (i + 1) * (2 * d + 4) ^ 2 := by
            calc A'.card
              _ ≤ prev.1.card + B.card := Finset.card_union_le _ _
              _ ≤ (P.card + i * (2 * d + 4) ^ 2) + (2 * d + 4) ^ 2 :=
                  Nat.add_le_add prev.2.2.1 hB_card
              _ = P.card + (i + 1) * (2 * d + 4) ^ 2 := by ring
          have hinv' := assStep_invariants hspec.1 hspec.2.1 hspec.2.2.2
            prev.2.2.2.1 prev.2.2.2.2.1 prev.2.2.2.2.2
          ⟨A', Finset.Subset.trans prev.2.1 Finset.subset_union_left,
            hcard', hinv'.1, hinv'.2.1, hinv'.2.2⟩)
    let final := stepPair (P.card - 1) (Nat.sub_lt hn Nat.one_pos)
    refine ⟨final.1, final.2.1, ?_, final.2.2.1⟩
    apply isArborallySatisfied_of_monotoneConnected
    intro x hx y hy
    rcases final.2.2.2.2.2 x hx with ⟨Rx, hRx, hxRx⟩
    rcases final.2.2.2.2.2 y hy with ⟨Ry, hRy, hyRy⟩
    have hcard1 := ms.final_card hn
    have hRxy : Rx = Ry := Finset.card_le_one.mp (by omega) Rx hRx Ry hRy
    subst hRxy
    exact final.2.2.2.2.1 Rx hRx Rx hRx
      (fun h ↦ by rcases h.1 with h1 | h1 <;> linarith [Rx.hx]) x hx hxRx y hy hyRy

end Papers.arxiv_2310_04236
