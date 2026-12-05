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

public import Papers.arxiv_2310_04236.GridDecomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance-Balanced Decomposition and Pattern-Avoiding Twin-Width Bounds

Formalization of the main structural theorems of Section 5 and Section 2.2 of Berendsohn, Kozma,
and Opler: existence of distance-balanced merge sequences of width $O(c_\pi)$ for $\pi$-avoiding
point sets (Theorem 7), the Guillemot–Marx bound $\mathrm{tww}(P) = O(c_\pi)$ (Theorem 4),
bounded twin-width of canonical grid permutations (Lemma 2), and distance-balanced merge sequences
parameterized by twin-width (Corollary 1), under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Cell Pigeonhole via Marcus–Tardos and Inductive Step -/

private theorem card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  ext x
  by_cases hx : p x <;> simp [hx]

private theorem card_sdiff_singleton {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) : (s \ {a}).card = s.card - 1 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha),
    Finset.card_singleton]

/-- Helper bound for a `StepState`: the number of wide columns times `t` is at most `m / 9`,
`(r / 2) * t ≤ m + W * t`, and non-wide columns `r'` satisfy `r' * t ≤ 3 * m` whenever `2 ≤ r'`. -/
private theorem stepState_col_bounds {P : Finset Point2} {t m : ℕ}
    (st : StepState P t m) [DecidablePred st.G.IsWideCol] :
    9 * (Finset.univ.filter st.G.IsWideCol).card * t ≤ m ∧
    (st.r / 2) * t ≤ m + (Finset.univ.filter st.G.IsWideCol).card * t ∧
    (2 ≤ st.r - (Finset.univ.filter st.G.IsWideCol).card →
      (st.r - (Finset.univ.filter st.G.IsWideCol).card) * t ≤ 3 * m) := by
  classical
  set W := (Finset.univ.filter st.G.IsWideCol).card
  have h20W : 20 * W ≤ st.r - 1 := st.G.twenty_mul_card_wideCols_le st.hr
  let pairRects : ℕ → Finset AxisRect := fun j ↦
    if hj : 2 * j + 1 < st.r then
      st.fam.filter fun R ↦
        ∃ y : Fin st.s,
          st.G.rectInCell ⟨2 * j, Nat.lt_of_succ_lt hj⟩ y R ∨
          st.G.rectInCell ⟨2 * j + 1, hj⟩ y R
    else ∅
  have hpair_sum : (st.r / 2) * t ≤ m + W * t := by
    let goodJ := (Finset.range (st.r / 2)).filter fun j ↦
      ∃ hj : 2 * j + 1 < st.r,
        ¬ st.G.IsWideCol ⟨2 * j, Nat.lt_of_succ_lt hj⟩ ∧
        ¬ st.G.IsWideCol ⟨2 * j + 1, hj⟩
    let badJ := (Finset.range (st.r / 2)).filter fun j ↦
      ¬ ∃ hj : 2 * j + 1 < st.r,
        ¬ st.G.IsWideCol ⟨2 * j, Nat.lt_of_succ_lt hj⟩ ∧
        ¬ st.G.IsWideCol ⟨2 * j + 1, hj⟩
    have hsplit : goodJ.card + badJ.card = st.r / 2 := by
      rw [card_filter_add_not, Finset.card_range]
    have hbad_le_W : badJ.card ≤ W := by
      let toWide : ℕ → Fin st.r := fun j ↦
        if hj : 2 * j + 1 < st.r then
          if st.G.IsWideCol ⟨2 * j, Nat.lt_of_succ_lt hj⟩ then ⟨2 * j, Nat.lt_of_succ_lt hj⟩
          else ⟨2 * j + 1, hj⟩
        else ⟨0, st.hr⟩
      refine Finset.card_le_card_of_injOn toWide ?_ ?_
      · intro j hjB
        rcases Finset.mem_filter.mp hjB with ⟨hjR, hjnot⟩
        have hjlt : 2 * j + 1 < st.r := by
          have := Finset.mem_range.mp hjR; omega
        simp only [toWide, hjlt, ↓reduceDIte]
        by_cases hw1 : st.G.IsWideCol ⟨2 * j, Nat.lt_of_succ_lt hjlt⟩
        · simp only [hw1, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
        · simp only [hw1, ↓reduceIte]
          have hw2 : st.G.IsWideCol ⟨2 * j + 1, hjlt⟩ := by
            by_contra hnw2
            exact hjnot ⟨hjlt, hw1, hnw2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hjlt₁ : 2 * j₁ + 1 < st.r := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1; omega
        have hjlt₂ : 2 * j₂ + 1 < st.r := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
        simp only [toWide, hjlt₁, hjlt₂, ↓reduceDIte] at heq
        have hval : (if st.G.IsWideCol ⟨2 * j₁, Nat.lt_of_succ_lt hjlt₁⟩ then
              (⟨2 * j₁, Nat.lt_of_succ_lt hjlt₁⟩ : Fin st.r) else ⟨2 * j₁ + 1, hjlt₁⟩).val =
            (if st.G.IsWideCol ⟨2 * j₂, Nat.lt_of_succ_lt hjlt₂⟩ then
              (⟨2 * j₂, Nat.lt_of_succ_lt hjlt₂⟩ : Fin st.r) else ⟨2 * j₂ + 1, hjlt₂⟩).val :=
          congrArg Fin.val heq
        split_ifs at hval <;> dsimp only at hval <;> omega
    have hgood_mul_le : goodJ.card * t ≤ m := by
      calc goodJ.card * t
        _ = ∑ _j ∈ goodJ, t := by simp [Finset.sum_const]
        _ ≤ ∑ j ∈ goodJ, (pairRects j).card := by
            refine Finset.sum_le_sum fun j hjG ↦ ?_
            rcases (Finset.mem_filter.mp hjG).2 with ⟨hjlt, hnw1, hnw2⟩
            simp only [pairRects, hjlt, ↓reduceDIte]
            exact le_of_lt (st.col_pair_gt (2 * j) hjlt hnw1 hnw2)
        _ = (goodJ.biUnion pairRects).card := by
            rw [Finset.card_biUnion]
            intro j₁ hj₁ j₂ hj₂ hne
            change Disjoint (pairRects j₁) (pairRects j₂)
            rw [Finset.disjoint_left]
            intro R hR₁ hR₂
            rcases (Finset.mem_filter.mp hj₁).2 with ⟨hjlt₁, _, _⟩
            rcases (Finset.mem_filter.mp hj₂).2 with ⟨hjlt₂, _, _⟩
            simp only [pairRects, hjlt₁, hjlt₂, ↓reduceDIte, Finset.mem_filter] at hR₁ hR₂
            rcases hR₁ with ⟨_, y₁, hy₁⟩
            rcases hR₂ with ⟨_, y₂, hy₂⟩
            have hx₁ : ∃ x₁ : Fin st.r, st.G.cols.memCell x₁ R.xMin ∧
                (x₁.val = 2 * j₁ ∨ x₁.val = 2 * j₁ + 1) := by
              rcases hy₁ with h | h
              · exact ⟨⟨2 * j₁, _⟩, h.1, Or.inl rfl⟩
              · exact ⟨⟨2 * j₁ + 1, _⟩, h.1, Or.inr rfl⟩
            have hx₂ : ∃ x₂ : Fin st.r, st.G.cols.memCell x₂ R.xMin ∧
                (x₂.val = 2 * j₂ ∨ x₂.val = 2 * j₂ + 1) := by
              rcases hy₂ with h | h
              · exact ⟨⟨2 * j₂, _⟩, h.1, Or.inl rfl⟩
              · exact ⟨⟨2 * j₂ + 1, _⟩, h.1, Or.inr rfl⟩
            rcases hx₁ with ⟨x₁, hmx₁, hv₁⟩
            rcases hx₂ with ⟨x₂, hmx₂, hv₂⟩
            have hx12 := st.G.cols.unique_of_memCell hmx₁ hmx₂
            have hv12 : x₁.val = x₂.val := congrArg Fin.val hx12
            omega
        _ ≤ st.fam.card := by
            refine Finset.card_le_card fun R hR ↦ ?_
            rcases Finset.mem_biUnion.mp hR with ⟨j, hjG, hRj⟩
            rcases (Finset.mem_filter.mp hjG).2 with ⟨hjlt, _, _⟩
            simp only [pairRects, hjlt, ↓reduceDIte, Finset.mem_filter] at hRj
            exact hRj.1
        _ = m := st.card_eq
    calc (st.r / 2) * t
      _ = (goodJ.card + badJ.card) * t := by rw [hsplit]
      _ = goodJ.card * t + badJ.card * t := Nat.add_mul _ _ _
      _ ≤ m + W * t := Nat.add_le_add hgood_mul_le (Nat.mul_le_mul_right t hbad_le_W)
  have h9W : 9 * W * t ≤ m := by
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hW1 : 1 ≤ W := Nat.pos_of_ne_zero hW0
      have h10W : 10 * W ≤ st.r / 2 := by omega
      have h10Wt : 10 * W * t ≤ m + W * t := by
        calc 10 * W * t
          _ ≤ (st.r / 2) * t := Nat.mul_le_mul_right t h10W
          _ ≤ m + W * t := hpair_sum
      have h10Wt_eq : 10 * W * t = W * t + 9 * W * t := by ring
      omega
  refine ⟨h9W, hpair_sum, fun hr'_ge2 ↦ ?_⟩
  set r' := st.r - W
  have hr_eq : st.r = r' + W := by
    have hW_le : W ≤ st.r := by
      calc W ≤ (Finset.univ : Finset (Fin st.r)).card := Finset.card_filter_le _ _
        _ = st.r := Finset.card_fin st.r
    omega
  have hr'_half_ge1 : 1 ≤ r' / 2 := by omega
  have ht_le : t ≤ m + W * t := by
    calc t = 1 * t := (Nat.one_mul t).symm
      _ ≤ (r' / 2) * t := Nat.mul_le_mul_right t hr'_half_ge1
      _ ≤ (st.r / 2) * t := Nat.mul_le_mul_right t (by omega)
      _ ≤ m + W * t := hpair_sum
  by_cases hW0 : W = 0
  · have hr'_le : r' ≤ 2 * (st.r / 2) + 1 := by omega
    calc r' * t
      _ ≤ (2 * (st.r / 2) + 1) * t := Nat.mul_le_mul_right t hr'_le
      _ = 2 * ((st.r / 2) * t) + t := by ring
      _ ≤ 2 * (m + W * t) + (m + W * t) := Nat.add_le_add (Nat.mul_le_mul_left 2 hpair_sum) ht_le
      _ = 3 * m := by simp [hW0]; ring
  · have hr'_le : r' ≤ 2 * (st.r / 2) := by omega
    have h9W' : 2 * (W * t) ≤ m := by
      have h9_eq : 9 * W * t = 4 * (2 * (W * t)) + W * t := by ring
      omega
    calc r' * t
      _ ≤ (2 * (st.r / 2)) * t := Nat.mul_le_mul_right t hr'_le
      _ = 2 * ((st.r / 2) * t) := by ring
      _ ≤ 2 * (m + W * t) := Nat.mul_le_mul_left 2 hpair_sum
      _ = 2 * m + 2 * (W * t) := by ring
      _ ≤ 3 * m := by omega

/-- Helper bound for a `StepState`: symmetric row version of `stepState_col_bounds`. -/
private theorem stepState_row_bounds {P : Finset Point2} {t m : ℕ}
    (st : StepState P t m) [DecidablePred st.G.IsTallRow] :
    9 * (Finset.univ.filter st.G.IsTallRow).card * t ≤ m ∧
    (st.s / 2) * t ≤ m + (Finset.univ.filter st.G.IsTallRow).card * t ∧
    (2 ≤ st.s - (Finset.univ.filter st.G.IsTallRow).card →
      (st.s - (Finset.univ.filter st.G.IsTallRow).card) * t ≤ 3 * m) := by
  classical
  let swapR : AxisRect → AxisRect := fun R ↦
    { xMin := R.yMin, xMax := R.yMax, yMin := R.xMin, yMax := R.xMax, hx := R.hy, hy := R.hx }
  have hswap_inj : Function.Injective swapR := by
    intro A B h
    ext
    · linarith [congrArg AxisRect.yMin h]
    · linarith [congrArg AxisRect.yMax h]
    · linarith [congrArg AxisRect.xMin h]
    · linarith [congrArg AxisRect.xMax h]
  let Gswap : UnitSquareGridding st.s st.r := ⟨st.G.rows, st.G.cols⟩
  let st' : StepState (P.image fun p ↦ mkPoint2 (yCoord p) (xCoord p)) t m := {
    fam := st.fam.image swapR
    r := st.s
    s := st.r
    G := Gswap
    card_eq := by rw [Finset.card_image_of_injective _ hswap_inj, st.card_eq]
    hm := st.hm
    hr := st.hs
    hs := st.hr
    part := st.part.image fun S ↦ S.image fun p ↦ mkPoint2 (yCoord p) (xCoord p)
    fam_eq := by
      ext R'
      simp only [st.fam_eq, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        refine ⟨S.image fun p ↦ mkPoint2 (yCoord p) (xCoord p), ⟨S, hS, rfl⟩, ?_⟩
        rcases st.part_ne S hS with ⟨hSne, _⟩
        rw [bboxOpt_of_nonempty hSne, bboxOpt_of_nonempty (hSne.image _)]
        ext <;> simp [swapR, AxisRect.bbox_xMin, AxisRect.bbox_xMax, AxisRect.bbox_yMin,
          AxisRect.bbox_yMax, Finset.sup'_image, Finset.inf'_image, Function.comp_def]
      · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        refine ⟨bboxOpt S, ⟨S, hS, rfl⟩, ?_⟩
        rcases st.part_ne S hS with ⟨hSne, _⟩
        rw [bboxOpt_of_nonempty hSne, bboxOpt_of_nonempty (hSne.image _)]
        ext <;> simp [swapR, AxisRect.bbox_xMin, AxisRect.bbox_xMax, AxisRect.bbox_yMin,
          AxisRect.bbox_yMax, Finset.sup'_image, Finset.inf'_image, Function.comp_def]
    part_ne := by
      rintro S' hS'
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      rcases st.part_ne S hS with ⟨hSne, hSP⟩
      exact ⟨hSne.image _, Finset.image_subset_image hSP⟩
    part_disj := by
      intro A' hA' B' hB' hAB'
      rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h ↦ hAB' (by rw [h])
      change Disjoint (A.image fun p ↦ mkPoint2 (yCoord p) (xCoord p))
        (B.image fun p ↦ mkPoint2 (yCoord p) (xCoord p))
      rw [Finset.disjoint_left]
      intro pt hptA hptB
      rcases Finset.mem_image.mp hptA with ⟨p, hpA, rfl⟩
      rcases Finset.mem_image.mp hptB with ⟨q, hqB, heq⟩
      have hpq : p = q := by
        have h1 := congrArg xCoord heq
        have h2 := congrArg yCoord heq
        simp only [xCoord_mkPoint2, yCoord_mkPoint2] at h1 h2
        apply point2_ext <;> linarith
      exact Finset.disjoint_left.mp (st.part_disj hA hB hAB) hpA (hpq ▸ hqB)
    in_cell := by
      rintro R' hR'
      rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
      rcases st.in_cell R hR with ⟨x, y, hxy⟩
      exact ⟨y, x, hxy.2.2.1, hxy.2.2.2, hxy.1, hxy.2.1⟩
    col_le := fun y ↦ by
      calc ((st.fam.image swapR).filter fun R' ↦ ∃ x : Fin st.r, Gswap.rectInCell y x R').card
        _ ≤ (st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.rectInCell x y R).card := by
            refine Finset.card_le_card_of_injOn swapR ?_ fun _ _ _ _ h ↦ hswap_inj h
            rintro R' hR'
            rcases Finset.mem_filter.mp hR' with ⟨hRimg, x, hx⟩
            rcases Finset.mem_image.mp hRimg with ⟨R, hR, rfl⟩
            have hswap_inv : swapR (swapR R) = R := by ext <;> rfl
            rw [hswap_inv]
            exact Finset.mem_filter.mpr ⟨hR, x, hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩
        _ ≤ t := st.row_le y
    row_le := fun x ↦ by
      calc ((st.fam.image swapR).filter fun R' ↦ ∃ y : Fin st.s, Gswap.rectInCell y x R').card
        _ ≤ (st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.rectInCell x y R).card := by
            refine Finset.card_le_card_of_injOn swapR ?_ fun _ _ _ _ h ↦ hswap_inj h
            rintro R' hR'
            rcases Finset.mem_filter.mp hR' with ⟨hRimg, y, hy⟩
            rcases Finset.mem_image.mp hRimg with ⟨R, hR, rfl⟩
            have hswap_inv : swapR (swapR R) = R := by ext <;> rfl
            rw [hswap_inv]
            exact Finset.mem_filter.mpr ⟨hR, y, hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩
        _ ≤ t := st.col_le x
    col_pair_gt := fun j hj h1 h2 ↦ by
      calc t
        _ < (st.fam.filter fun R ↦ ∃ x : Fin st.r,
              st.G.rectInCell x ⟨j, Nat.lt_of_succ_lt hj⟩ R ∨
              st.G.rectInCell x ⟨j + 1, hj⟩ R).card := st.row_pair_gt j hj h1 h2
        _ ≤ ((st.fam.image swapR).filter fun R' ↦ ∃ x : Fin st.r,
              Gswap.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ x R' ∨
              Gswap.rectInCell ⟨j + 1, hj⟩ x R').card := by
            refine Finset.card_le_card_of_injOn swapR ?_ fun _ _ _ _ h ↦ hswap_inj h
            rintro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRfam, x, hx⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hRfam, x, ?_⟩
            rcases hx with hx1 | hx2
            · left; exact ⟨hx1.2.2.1, hx1.2.2.2, hx1.1, hx1.2.1⟩
            · right; exact ⟨hx2.2.2.1, hx2.2.2.2, hx2.1, hx2.2.1⟩
    row_pair_gt := fun j hj h1 h2 ↦ by
      calc t
        _ < (st.fam.filter fun R ↦ ∃ y : Fin st.s,
              st.G.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ y R ∨
              st.G.rectInCell ⟨j + 1, hj⟩ y R).card := st.col_pair_gt j hj h1 h2
        _ ≤ ((st.fam.image swapR).filter fun R' ↦ ∃ y : Fin st.s,
              Gswap.rectInCell y ⟨j, Nat.lt_of_succ_lt hj⟩ R' ∨
              Gswap.rectInCell y ⟨j + 1, hj⟩ R').card := by
            refine Finset.card_le_card_of_injOn swapR ?_ fun _ _ _ _ h ↦ hswap_inj h
            rintro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRfam, y, hy⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hRfam, y, ?_⟩
            rcases hy with hy1 | hy2
            · left; exact ⟨hy1.2.2.1, hy1.2.2.2, hy1.1, hy1.2.1⟩
            · right; exact ⟨hy2.2.2.1, hy2.2.2.2, hy2.1, hy2.2.1⟩
    size_le := by
      rintro R' hR'
      rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
      exact ⟨(st.size_le R hR).2, (st.size_le R hR).1⟩
    super_col := fun y hy ↦ by
      calc ((P.image fun p ↦ mkPoint2 (yCoord p) (xCoord p)).filter fun pt ↦
              Gswap.cols.memCell y (xCoord pt)).card
        _ ≤ (P.filter fun pt ↦ st.G.rows.memCell y (yCoord pt)).card := by
            refine Finset.card_le_card_of_injOn
              (fun pt ↦ mkPoint2 (yCoord pt) (xCoord pt)) ?_ ?_
            · intro pt hpt
              rcases Finset.mem_filter.mp hpt with ⟨hptImg, hcell⟩
              rcases Finset.mem_image.mp hptImg with ⟨p, hpP, rfl⟩
              simp only [Gswap, xCoord_mkPoint2] at hcell
              have hinv : mkPoint2 (yCoord (mkPoint2 (yCoord p) (xCoord p)))
                  (xCoord (mkPoint2 (yCoord p) (xCoord p))) = p := by
                apply point2_ext <;> simp
              dsimp only
              rw [hinv]
              exact Finset.mem_filter.mpr ⟨hpP, hcell⟩
            · intro p₁ _ p₂ _ h
              have h1 := congrArg xCoord h
              have h2 := congrArg yCoord h
              simp only [xCoord_mkPoint2, yCoord_mkPoint2] at h1 h2
              apply point2_ext <;> linarith
        _ ≤ t := st.super_row y hy
    super_row := fun x hx ↦ by
      calc ((P.image fun p ↦ mkPoint2 (yCoord p) (xCoord p)).filter fun pt ↦
              Gswap.rows.memCell x (yCoord pt)).card
        _ ≤ (P.filter fun pt ↦ st.G.cols.memCell x (xCoord pt)).card := by
            refine Finset.card_le_card_of_injOn
              (fun pt ↦ mkPoint2 (yCoord pt) (xCoord pt)) ?_ ?_
            · intro pt hpt
              rcases Finset.mem_filter.mp hpt with ⟨hptImg, hcell⟩
              rcases Finset.mem_image.mp hptImg with ⟨p, hpP, rfl⟩
              simp only [Gswap, yCoord_mkPoint2] at hcell
              have hinv : mkPoint2 (yCoord (mkPoint2 (yCoord p) (xCoord p)))
                  (xCoord (mkPoint2 (yCoord p) (xCoord p))) = p := by
                apply point2_ext <;> simp
              dsimp only
              rw [hinv]
              exact Finset.mem_filter.mpr ⟨hpP, hcell⟩
            · intro p₁ _ p₂ _ h
              have h1 := congrArg xCoord h
              have h2 := congrArg yCoord h
              simp only [xCoord_mkPoint2, yCoord_mkPoint2] at h1 h2
              apply point2_ext <;> linarith
        _ ≤ t := st.super_col x hx
  }
  have hcard_eq : (Finset.univ.filter st.G.IsTallRow).card =
      (Finset.univ.filter st'.G.IsWideCol).card := by
    refine Finset.card_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, st', Gswap,
        UnitSquareGridding.IsWideCol_def] at hy ⊢
      simpa [UnitSquareGridding.IsTallRow_def] using hy
    · intro y hy
      refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, st', Gswap,
        UnitSquareGridding.IsWideCol_def, UnitSquareGridding.IsTallRow_def] at hy ⊢
      exact hy
  have h := stepState_col_bounds st'
  change 9 * (Finset.univ.filter st'.G.IsWideCol).card * t ≤ m ∧
    (st'.r / 2) * t ≤ m + (Finset.univ.filter st'.G.IsWideCol).card * t ∧
    (2 ≤ st'.r - (Finset.univ.filter st'.G.IsWideCol).card →
      (st'.r - (Finset.univ.filter st'.G.IsWideCol).card) * t ≤ 3 * m) at h
  rwa [hcard_eq]

/-- By the Marcus–Tardos theorem, whenever `2 ≤ m`, `2 ≤ k`, and `5 * c_π ≤ t`, there exist two
distinct rectangles in `st.fam` lying in the same non-wide, non-tall cell `(x, y)` of `st.G`. -/
private theorem stepState_exists_same_cell {P : Finset Point2} {t m k : ℕ}
    (st : StepState P t m) (hm2 : 2 ≤ m) (hk : 2 ≤ k)
    (π : Equiv.Perm (Fin k))
    (hav : PointSetAvoidsPattern P π)
    (ht : 1 ≤ t) (ht_fh : 5 * π.furediHajnalLimit ≤ (t : ℝ)) :
    ∃ A ∈ st.fam, ∃ B ∈ st.fam, A ≠ B ∧
      ∃ x : Fin st.r, ∃ y : Fin st.s,
        ¬ st.G.IsWideCol x ∧ ¬ st.G.IsTallRow y ∧
        st.G.rectInCell x y A ∧ st.G.rectInCell x y B := by
  classical
  by_contra hnone
  push Not at hnone
  let nonWideCols := Finset.univ.filter fun x : Fin st.r ↦ ¬ st.G.IsWideCol x
  let nonTallRows := Finset.univ.filter fun y : Fin st.s ↦ ¬ st.G.IsTallRow y
  set r' := nonWideCols.card
  set s' := nonTallRows.card
  have hr'_eq : r' = st.r - (Finset.univ.filter st.G.IsWideCol).card := by
    have hadd := card_filter_add_not (Finset.univ : Finset (Fin st.r)) st.G.IsWideCol
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    exact Nat.eq_sub_of_add_eq' hadd
  have hs'_eq : s' = st.s - (Finset.univ.filter st.G.IsTallRow).card := by
    have hadd := card_filter_add_not (Finset.univ : Finset (Fin st.s)) st.G.IsTallRow
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    exact Nat.eq_sub_of_add_eq' hadd
  let isoC : Fin r' ≃o nonWideCols := nonWideCols.orderIsoOfFin rfl
  let isoR : Fin s' ≃o nonTallRows := nonTallRows.orderIsoOfFin rfl
  let M : Matrix (Fin s') (Fin r') Bool := fun a b ↦
    decide (∃ R ∈ st.fam, st.G.rectInCell (isoC b).1 (isoR a).1 R)
  let famW := st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.IsWideCol x ∧ ∃ y, st.G.rectInCell x y R
  let famT := st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.IsTallRow y ∧ ∃ x, st.G.rectInCell x y R
  let famN := st.fam.filter fun R ↦
    ∃ x : Fin st.r, ∃ y : Fin st.s, ¬ st.G.IsWideCol x ∧ ¬ st.G.IsTallRow y ∧ st.G.rectInCell x y R
  have hcov : st.fam ⊆ famW ∪ (famT ∪ famN) := by
    intro R hR
    rcases st.in_cell R hR with ⟨x, y, hxy⟩
    simp only [Finset.mem_union, Finset.mem_filter, famW, famT, famN]
    by_cases hw : st.G.IsWideCol x
    · left; exact ⟨hR, x, hw, y, hxy⟩
    · by_cases htR : st.G.IsTallRow y
      · right; left; exact ⟨hR, y, htR, x, hxy⟩
      · right; right; exact ⟨hR, x, y, hw, htR, hxy⟩
  have hfamW_le : famW.card ≤ (Finset.univ.filter st.G.IsWideCol).card * t := by
    calc famW.card
      _ ≤ ((Finset.univ.filter st.G.IsWideCol).biUnion fun x ↦
            st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.rectInCell x y R).card := by
          refine Finset.card_le_card fun R hR ↦ ?_
          rcases Finset.mem_filter.mp hR with ⟨hRfam, x, hw, y, hxy⟩
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
            Finset.mem_filter.mpr ⟨hRfam, y, hxy⟩⟩
      _ ≤ ∑ x ∈ Finset.univ.filter st.G.IsWideCol,
            (st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.rectInCell x y R).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Finset.univ.filter st.G.IsWideCol, t :=
          Finset.sum_le_sum fun x _ ↦ st.col_le x
      _ = (Finset.univ.filter st.G.IsWideCol).card * t := by
          simp [Finset.sum_const]
  have hfamT_le : famT.card ≤ (Finset.univ.filter st.G.IsTallRow).card * t := by
    calc famT.card
      _ ≤ ((Finset.univ.filter st.G.IsTallRow).biUnion fun y ↦
            st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.rectInCell x y R).card := by
          refine Finset.card_le_card fun R hR ↦ ?_
          rcases Finset.mem_filter.mp hR with ⟨hRfam, y, htR, x, hxy⟩
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htR⟩,
            Finset.mem_filter.mpr ⟨hRfam, x, hxy⟩⟩
      _ ≤ ∑ y ∈ Finset.univ.filter st.G.IsTallRow,
            (st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.rectInCell x y R).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Finset.univ.filter st.G.IsTallRow, t :=
          Finset.sum_le_sum fun y _ ↦ st.row_le y
      _ = (Finset.univ.filter st.G.IsTallRow).card * t := by
          simp [Finset.sum_const]
  have hfamN_le : famN.card ≤ M.countTrue := by
    by_cases hNempty : famN.Nonempty
    · have hr'_pos : 0 < r' := by
        rcases hNempty with ⟨R, hR⟩
        rcases (Finset.mem_filter.mp hR).2 with ⟨x, _, hnw, _, _⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnw⟩⟩
      have hs'_pos : 0 < s' := by
        rcases hNempty with ⟨R, hR⟩
        rcases (Finset.mem_filter.mp hR).2 with ⟨_, y, _, hnt, _⟩
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩⟩
      let cellOfR : AxisRect → Fin s' × Fin r' := fun R ↦
        if h : ∃ x : Fin st.r, ∃ y : Fin st.s,
            ¬ st.G.IsWideCol x ∧ ¬ st.G.IsTallRow y ∧ st.G.rectInCell x y R then
          let x := Classical.choose h
          let y := Classical.choose (Classical.choose_spec h)
          have hspec := Classical.choose_spec (Classical.choose_spec h)
          (isoR.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1⟩⟩,
           isoC.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩⟩)
        else (⟨0, hs'_pos⟩, ⟨0, hr'_pos⟩)
      calc famN.card
        _ ≤ (Finset.univ.filter fun p : Fin s' × Fin r' ↦ M p.1 p.2 = true).card := by
            refine Finset.card_le_card_of_injOn cellOfR ?_ ?_
            · intro R hR
              rcases Finset.mem_filter.mp hR with ⟨hRfam, hex⟩
              have hspec := Classical.choose_spec (Classical.choose_spec hex)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [cellOfR, hex, ↓reduceDIte, M, decide_eq_true_eq,
                OrderIso.apply_symm_apply]
              exact ⟨R, hRfam, hspec.2.2⟩
            · intro R₁ hR₁ R₂ hR₂ heq
              rcases Finset.mem_filter.mp hR₁ with ⟨hR₁fam, hex₁⟩
              rcases Finset.mem_filter.mp hR₂ with ⟨hR₂fam, hex₂⟩
              simp only [cellOfR, hex₁, hex₂, ↓reduceDIte] at heq
              have heq' := Prod.mk.inj heq
              have hcy : Classical.choose (Classical.choose_spec hex₁) =
                  Classical.choose (Classical.choose_spec hex₂) :=
                congrArg Subtype.val (isoR.symm.injective heq'.1)
              have hcx : Classical.choose hex₁ = Classical.choose hex₂ :=
                congrArg Subtype.val (isoC.symm.injective heq'.2)
              have hspec₁ := Classical.choose_spec (Classical.choose_spec hex₁)
              have hspec₂ := Classical.choose_spec (Classical.choose_spec hex₂)
              have hxy₂ : st.G.rectInCell (Classical.choose hex₁)
                  (Classical.choose (Classical.choose_spec hex₁)) R₂ := by
                convert hspec₂.2.2 using 2
              by_contra hneR
              exact hnone R₁ hR₁fam R₂ hR₂fam hneR _ _ hspec₁.1 hspec₁.2.1 hspec₁.2.2 hxy₂
        _ = M.countTrue := by
            simp only [Matrix.countTrue_def, Finset.card_filter, Fintype.sum_prod_type]
    · rw [Finset.not_nonempty_iff_eq_empty] at hNempty
      simp [hNempty]
  have hm_le : m ≤ (Finset.univ.filter st.G.IsWideCol).card * t +
      (Finset.univ.filter st.G.IsTallRow).card * t + M.countTrue := by
    calc m = st.fam.card := st.card_eq.symm
      _ ≤ (famW ∪ (famT ∪ famN)).card := Finset.card_le_card hcov
      _ ≤ famW.card + (famT ∪ famN).card := Finset.card_union_le _ _
      _ ≤ famW.card + (famT.card + famN.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ _ := by omega
  rcases stepState_col_bounds st with ⟨h9W, _, hr'_bound⟩
  rcases stepState_row_bounds st with ⟨h9T, _, hs'_bound⟩
  have h8W' : 8 * ((Finset.univ.filter st.G.IsWideCol).card * t) ≤ m := by
    linarith [show 8 * ((Finset.univ.filter st.G.IsWideCol).card * t) ≤
      9 * (Finset.univ.filter st.G.IsWideCol).card * t by
        calc 8 * ((Finset.univ.filter st.G.IsWideCol).card * t)
          _ = 8 * (Finset.univ.filter st.G.IsWideCol).card * t := by ring
          _ ≤ 9 * (Finset.univ.filter st.G.IsWideCol).card * t :=
              Nat.mul_le_mul_right t (by omega)]
  have h8T' : 8 * ((Finset.univ.filter st.G.IsTallRow).card * t) ≤ m := by
    linarith [show 8 * ((Finset.univ.filter st.G.IsTallRow).card * t) ≤
      9 * (Finset.univ.filter st.G.IsTallRow).card * t by
        calc 8 * ((Finset.univ.filter st.G.IsTallRow).card * t)
          _ = 8 * (Finset.univ.filter st.G.IsTallRow).card * t := by ring
          _ ≤ 9 * (Finset.univ.filter st.G.IsTallRow).card * t :=
              Nat.mul_le_mul_right t (by omega)]
  have hM_ge : 3 * m ≤ 4 * M.countTrue := by omega
  have hmax_ge2 : 2 ≤ max s' r' := by
    by_contra hlt2
    push Not at hlt2
    have hM_le1 : M.countTrue ≤ 1 := by
      calc M.countTrue ≤ s' * r' := M.countTrue_le_mul
        _ ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
        _ = 1 := rfl
    omega
  have hmax_mul_t : max s' r' * t ≤ 3 * m := by
    rcases le_total s' r' with hsr | hrs
    · rw [max_eq_right hsr]
      rw [hr'_eq] at hsr ⊢
      exact hr'_bound (by omega)
    · rw [max_eq_left hrs]
      rw [hs'_eq] at hrs ⊢
      exact hs'_bound (by omega)
  have hfh_pos : 0 < π.furediHajnalLimit :=
    lt_of_lt_of_le zero_lt_one (π.one_le_furediHajnalLimit hk)
  have hfh_lt : π.furediHajnalLimit * (max s' r' : ℝ) < (M.countTrue : ℝ) := by
    have hmax_real : (max s' r' : ℝ) * (t : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hmax_mul_t
    have hM_real : 3 * (m : ℝ) ≤ 4 * (M.countTrue : ℝ) := by exact_mod_cast hM_ge
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : π.furediHajnalLimit * (max s' r' : ℝ) ≤ ((t : ℝ) / 5) * (max s' r' : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((t : ℝ) / 5) * (max s' r' : ℝ) = ((max s' r' : ℝ) * (t : ℝ)) / 5 := by ring
    linarith
  rcases matrixContains_of_furediHajnalLimit_lt (by omega : 1 ≤ k) M π hfh_lt with ⟨ι, κ, hM_pi⟩
  have hex_pt : ∀ i : Fin k, ∃ p ∈ P,
      st.G.cols.memCell (isoC (κ i)).1 (xCoord p) ∧
      st.G.rows.memCell (isoR (ι (π i))).1 (yCoord p) := by
    intro i
    have hMi : M (ι (π i)) (κ i) = true := hM_pi (π i) i (by simp [permMatrix_def])
    simp only [M, decide_eq_true_eq] at hMi
    rcases hMi with ⟨R, hRfam, hRcell⟩
    rcases st.is_bbox hRfam with ⟨S, hSne, hSP, rfl⟩
    rcases hSne with ⟨p, hpS⟩
    exact ⟨p, hSP hpS, st.G.memCell_of_rectInCell hRcell (AxisRect.singleton_le_bbox hpS)⟩
  apply hav
  refine ⟨fun i ↦ Classical.choose (hex_pt i),
    fun i ↦ (Classical.choose_spec (hex_pt i)).1, ?_, ?_⟩
  · intro i j hij
    have hi := (Classical.choose_spec (hex_pt i)).2.1
    have hj := (Classical.choose_spec (hex_pt j)).2.1
    have hcol_lt : (isoC (κ i)).1 < (isoC (κ j)).1 :=
      Subtype.coe_lt_coe.mpr (isoC.lt_iff_lt.mpr (κ.lt_iff_lt.mpr hij))
    have hmono : st.G.cols.bounds (isoC (κ i)).1.succ ≤
        st.G.cols.bounds (isoC (κ j)).1.castSucc :=
      st.G.cols.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hcol_lt)
    have hj_gt := hj.1
    have hj_ne0 : (isoC (κ j)).1.val ≠ 0 := by have := Fin.lt_def.mp hcol_lt; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne0] at hj_gt
    linarith [hi.2]
  · intro i j
    have hi := (Classical.choose_spec (hex_pt i)).2.2
    have hj := (Classical.choose_spec (hex_pt j)).2.2
    constructor
    · intro hylt
      by_contra hpi
      push Not at hpi
      rcases eq_or_lt_of_le hpi with hpij | hpji
      · have hij := π.injective hpij
        subst hij
        exact lt_irrefl _ hylt
      · have hrow_lt : (isoR (ι (π j))).1 < (isoR (ι (π i))).1 :=
          Subtype.coe_lt_coe.mpr (isoR.lt_iff_lt.mpr (ι.lt_iff_lt.mpr hpji))
        have hmono : st.G.rows.bounds (isoR (ι (π j))).1.succ ≤
            st.G.rows.bounds (isoR (ι (π i))).1.castSucc :=
          st.G.rows.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hrow_lt)
        have hi_gt := hi.1
        have hi_ne0 : (isoR (ι (π i))).1.val ≠ 0 := by have := Fin.lt_def.mp hrow_lt; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne0] at hi_gt
        linarith [hj.2]
    · intro hpilt
      have hrow_lt : (isoR (ι (π i))).1 < (isoR (ι (π j))).1 :=
        Subtype.coe_lt_coe.mpr (isoR.lt_iff_lt.mpr (ι.lt_iff_lt.mpr hpilt))
      have hmono : st.G.rows.bounds (isoR (ι (π i))).1.succ ≤
          st.G.rows.bounds (isoR (ι (π j))).1.castSucc :=
        st.G.rows.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hrow_lt)
      have hj_gt := hj.1
      have hj_ne0 : (isoR (ι (π j))).1.val ≠ 0 := by have := Fin.lt_def.mp hrow_lt; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne0] at hj_gt
      linarith [hi.2]

/-- Single merge step from `StepState P t (m' + 1)` to `StepState P t m'` (`1 ≤ m'`), merging
two distinct rectangles in the same non-wide, non-tall cell `(x, y)` and re-coarsening. -/
private theorem stepState_step {P : Finset Point2} {t m' k : ℕ}
    (st : StepState P t (m' + 1)) (hm' : 1 ≤ m') (hk : 2 ≤ k)
    (π : Equiv.Perm (Fin k)) (hP : InGeneralPosition P)
    (hav : PointSetAvoidsPattern P π)
    (ht : 1 ≤ t) (ht_fh : 5 * π.furediHajnalLimit ≤ (t : ℝ)) :
    ∃ A ∈ st.fam, ∃ B ∈ st.fam, A ≠ B ∧
      ∃ st' : StepState P t m',
        st'.fam = insert (A.merge B) ((st.fam \ {A}) \ {B}) := by
  classical
  rcases stepState_exists_same_cell st (by omega) hk π hav ht ht_fh with
    ⟨A, hA, B, hB, hAB, x, y, hnw, hnt, hAxy, hBxy⟩
  have hAB_in_cell : st.G.rectInCell x y (A.merge B) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [AxisRect.merge_xMin]
      rcases le_total A.xMin B.xMin with h | h
      · rw [min_eq_left h]; exact hAxy.1
      · rw [min_eq_right h]; exact hBxy.1
    · simp only [AxisRect.merge_xMax]
      rcases le_total A.xMax B.xMax with h | h
      · rw [max_eq_right h]; exact hBxy.2.1
      · rw [max_eq_left h]; exact hAxy.2.1
    · simp only [AxisRect.merge_yMin]
      rcases le_total A.yMin B.yMin with h | h
      · rw [min_eq_left h]; exact hAxy.2.2.1
      · rw [min_eq_right h]; exact hBxy.2.2.1
    · simp only [AxisRect.merge_yMax]
      rcases le_total A.yMax B.yMax with h | h
      · rw [max_eq_right h]; exact hBxy.2.2.2
      · rw [max_eq_left h]; exact hAxy.2.2.2
  have hAB_size : (A.merge B).width ≤ (20 : ℝ) / (st.r : ℝ) ∧
      (A.merge B).height ≤ (20 : ℝ) / (st.s : ℝ) := by
    simp only [UnitSquareGridding.IsWideCol_def, not_lt] at hnw
    simp only [UnitSquareGridding.IsTallRow_def, not_lt] at hnt
    have hw_le : (A.merge B).width ≤ st.G.cols.width x := by
      have hb1 := st.G.cols.memCell_bounds hAB_in_cell.1
      have hb2 := st.G.cols.memCell_bounds hAB_in_cell.2.1
      simp only [AxisRect.width_def, IntervalPartition.width_def]
      linarith
    have hh_le : (A.merge B).height ≤ st.G.rows.width y := by
      have hb1 := st.G.rows.memCell_bounds hAB_in_cell.2.2.1
      have hb2 := st.G.rows.memCell_bounds hAB_in_cell.2.2.2
      simp only [AxisRect.height_def, IntervalPartition.width_def]
      linarith
    exact ⟨le_trans hw_le hnw, le_trans hh_le hnt⟩
  have hA_part : ∃ SA ∈ st.part, bboxOpt SA = A := by
    simpa [st.fam_eq] using hA
  have hB_part : ∃ SB ∈ st.part, bboxOpt SB = B := by
    simpa [st.fam_eq] using hB
  rcases hA_part with ⟨SA, hSA, hSA_box⟩
  rcases hB_part with ⟨SB, hSB, hSB_box⟩
  have hSAB : SA ≠ SB := fun h ↦ hAB (by rw [← hSA_box, ← hSB_box, h])
  let part' : Finset (Finset Point2) := insert (SA ∪ SB) ((st.part \ {SA}) \ {SB})
  have hnotmemP : SA ∪ SB ∉ (st.part \ {SA}) \ {SB} := by
    intro hmem
    have hdiff1 := Finset.mem_sdiff.mp hmem
    have hdiff2 := Finset.mem_sdiff.mp hdiff1.1
    have hSR : SA ∪ SB ∈ st.part := hdiff2.1
    have hSRneA : SA ∪ SB ≠ SA := Finset.mem_singleton.not.mp hdiff2.2
    rcases (st.part_ne SA hSA).1 with ⟨p, hpA⟩
    exact Finset.disjoint_left.mp (st.part_disj hSA hSR hSRneA.symm) hpA
      (Finset.mem_union_left _ hpA)
  have hpart'_ne : ∀ S ∈ part', S.Nonempty ∧ S ⊆ P := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · rcases st.part_ne SA hSA with ⟨hSAne, hSAP⟩
      rcases st.part_ne SB hSB with ⟨_, hSBP⟩
      exact ⟨hSAne.mono Finset.subset_union_left, Finset.union_subset hSAP hSBP⟩
    · exact st.part_ne S (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hS').1).1
  have hpart'_disj : (part' : Set (Finset Point2)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_insert.mp hS₁ with rfl | hS₁' <;>
      rcases Finset.mem_insert.mp hS₂ with rfl | hS₂'
    · exact absurd rfl hne
    · have hS₂_diff1 := Finset.mem_sdiff.mp hS₂'
      have hS₂_diff2 := Finset.mem_sdiff.mp hS₂_diff1.1
      exact Finset.disjoint_union_left.mpr
        ⟨st.part_disj hSA hS₂_diff2.1 (fun h ↦ hS₂_diff2.2 (Finset.mem_singleton.mpr h.symm)),
         st.part_disj hSB hS₂_diff2.1 (fun h ↦ hS₂_diff1.2 (Finset.mem_singleton.mpr h.symm))⟩
    · have hS₁_diff1 := Finset.mem_sdiff.mp hS₁'
      have hS₁_diff2 := Finset.mem_sdiff.mp hS₁_diff1.1
      exact Finset.disjoint_union_right.mpr
        ⟨st.part_disj hS₁_diff2.1 hSA (Finset.mem_singleton.not.mp hS₁_diff2.2),
         st.part_disj hS₁_diff2.1 hSB (Finset.mem_singleton.not.mp hS₁_diff1.2)⟩
    · have hS₁_part := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hS₁').1).1
      have hS₂_part := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hS₂').1).1
      exact st.part_disj hS₁_part hS₂_part hne
  let fam' : Finset AxisRect := part'.image bboxOpt
  have hfam'_eq : fam' = insert (A.merge B) ((st.fam \ {A}) \ {B}) := by
    ext R
    simp only [fam', part', Finset.image_insert, Finset.mem_insert]
    rw [bboxOpt_union (st.part_ne SA hSA).1 (st.part_ne SB hSB).1, hSA_box, hSB_box]
    apply or_congr_right
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, st.fam_eq]
    constructor
    · rintro ⟨S, ⟨⟨hS, hSA'⟩, hSB'⟩, rfl⟩
      refine ⟨⟨⟨S, hS, rfl⟩, fun h ↦ hSA' ?_⟩, fun h ↦ hSB' ?_⟩
      · exact bboxOpt_injOn_of_generalPosition hP st.part_ne st.part_disj
          hS hSA (h.trans hSA_box.symm)
      · exact bboxOpt_injOn_of_generalPosition hP st.part_ne st.part_disj
          hS hSB (h.trans hSB_box.symm)
    · rintro ⟨⟨⟨S, hS, rfl⟩, hSA'⟩, hSB'⟩
      exact ⟨S, ⟨⟨hS, fun h ↦ hSA' (by rw [h, hSA_box])⟩, fun h ↦ hSB' (by rw [h, hSB_box])⟩, rfl⟩
  have hpart_card : st.part.card = m' + 1 := by
    have hinj := bboxOpt_injOn_of_generalPosition hP st.part_ne st.part_disj
    rw [← Finset.card_image_of_injOn hinj, ← st.fam_eq, st.card_eq]
  have hcard' : fam'.card = m' := by
    rw [Finset.card_image_of_injOn (bboxOpt_injOn_of_generalPosition hP hpart'_ne hpart'_disj),
      Finset.card_insert_of_notMem hnotmemP,
      card_sdiff_singleton (Finset.mem_sdiff.mpr ⟨hSB, Finset.mem_singleton.not.mpr hSAB.symm⟩),
      card_sdiff_singleton hSA, hpart_card]
    simp only [Nat.add_sub_cancel]
    exact Nat.sub_add_cancel hm'
  have hsub_fam : (st.fam \ {A}) \ {B} ⊆ st.fam := fun R hR ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR).1).1
  have hcoarsen : ∃ st' : StepState P t m', st'.fam = fam' := by
    refine stepState_coarsen fam' part' st.r st.s st.G hcard' hm' st.hr st.hs rfl
      hpart'_ne hpart'_disj ?_ ?_ ?_ ?_ st.super_col st.super_row
    · intro R hR
      rw [hfam'_eq] at hR
      rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact ⟨x, y, hAB_in_cell⟩
      · exact st.in_cell R (hsub_fam hR')
    · intro x₀
      by_cases hx₀ : x₀ = x
      · subst hx₀
        have hsub : (fam'.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) ⊆
            insert (A.merge B)
              (((st.fam.filter fun R ↦
                ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B}) := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRfam', y₀, hy₀⟩
          rw [hfam'_eq] at hRfam'
          rcases Finset.mem_insert.mp hRfam' with rfl | hR'
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hsub_fam hR', y₀, hy₀⟩
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).2
            · exact (Finset.mem_sdiff.mp hR').2
        have hAin : A ∈ st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R :=
          Finset.mem_filter.mpr ⟨hA, y, hAxy⟩
        have hBin : B ∈ (st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) \ {A} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hB, y, hBxy⟩,
            Finset.mem_singleton.not.mpr hAB.symm⟩
        calc (fam'.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R).card
          _ ≤ (insert (A.merge B)
                (((st.fam.filter fun R ↦
                  ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B})).card :=
              Finset.card_le_card hsub
          _ ≤ (((st.fam.filter fun R ↦
                ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B}).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R).card := by
              rw [card_sdiff_singleton hBin, card_sdiff_singleton hAin]
              have hge2 : 2 ≤
                  (st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R).card := by
                have hpair : ({A, B} : Finset AxisRect) ⊆
                    st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R := by
                  intro R hR
                  rcases Finset.mem_insert.mp hR with rfl | hR'
                  · exact hAin
                  · rw [Finset.mem_singleton.mp hR']; exact Finset.mem_filter.mpr ⟨hB, y, hBxy⟩
                calc 2 = ({A, B} : Finset AxisRect).card := (Finset.card_pair hAB).symm
                  _ ≤ _ := Finset.card_le_card hpair
              omega
          _ ≤ t := st.col_le x₀
      · have hsub : (fam'.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) ⊆
            (st.fam.filter fun R ↦ ∃ y₀ : Fin st.s, st.G.rectInCell x₀ y₀ R) := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRfam', y₀, hy₀⟩
          rw [hfam'_eq] at hRfam'
          rcases Finset.mem_insert.mp hRfam' with rfl | hR'
          · exfalso
            exact hx₀ (st.G.cols.unique_of_memCell hy₀.1 hAB_in_cell.1)
          · exact Finset.mem_filter.mpr ⟨hsub_fam hR', y₀, hy₀⟩
        exact le_trans (Finset.card_le_card hsub) (st.col_le x₀)
    · intro y₀
      by_cases hy₀ : y₀ = y
      · subst hy₀
        have hsub : (fam'.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) ⊆
            insert (A.merge B)
              (((st.fam.filter fun R ↦
                ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B}) := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRfam', x₀, hx₀⟩
          rw [hfam'_eq] at hRfam'
          rcases Finset.mem_insert.mp hRfam' with rfl | hR'
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hsub_fam hR', x₀, hx₀⟩
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).2
            · exact (Finset.mem_sdiff.mp hR').2
        have hAin : A ∈ st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R :=
          Finset.mem_filter.mpr ⟨hA, x, hAxy⟩
        have hBin : B ∈ (st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) \ {A} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hB, x, hBxy⟩,
            Finset.mem_singleton.not.mpr hAB.symm⟩
        calc (fam'.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R).card
          _ ≤ (insert (A.merge B)
                (((st.fam.filter fun R ↦
                  ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B})).card :=
              Finset.card_le_card hsub
          _ ≤ (((st.fam.filter fun R ↦
                ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) \ {A}) \ {B}).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R).card := by
              rw [card_sdiff_singleton hBin, card_sdiff_singleton hAin]
              have hge2 : 2 ≤
                  (st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R).card := by
                have hpair : ({A, B} : Finset AxisRect) ⊆
                    st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R := by
                  intro R hR
                  rcases Finset.mem_insert.mp hR with rfl | hR'
                  · exact hAin
                  · rw [Finset.mem_singleton.mp hR']; exact Finset.mem_filter.mpr ⟨hB, x, hBxy⟩
                calc 2 = ({A, B} : Finset AxisRect).card := (Finset.card_pair hAB).symm
                  _ ≤ _ := Finset.card_le_card hpair
              omega
          _ ≤ t := st.row_le y₀
      · have hsub : (fam'.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) ⊆
            (st.fam.filter fun R ↦ ∃ x₀ : Fin st.r, st.G.rectInCell x₀ y₀ R) := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRfam', x₀, hx₀⟩
          rw [hfam'_eq] at hRfam'
          rcases Finset.mem_insert.mp hRfam' with rfl | hR'
          · exfalso
            exact hy₀ (st.G.rows.unique_of_memCell hx₀.2.2.1 hAB_in_cell.2.2.1)
          · exact Finset.mem_filter.mpr ⟨hsub_fam hR', x₀, hx₀⟩
        exact le_trans (Finset.card_le_card hsub) (st.row_le y₀)
    · intro R hR
      rw [hfam'_eq] at hR
      rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact hAB_size
      · exact st.size_le R (hsub_fam hR')
  rcases hcoarsen with ⟨st', hst'_fam⟩
  exact ⟨A, hA, B, hB, hAB, st', hst'_fam.trans hfam'_eq⟩

/-! ### 2. Distance-Balanced Merge Sequences and Pattern-Avoiding Twin-Width -/

/-- **Theorem 7 (`thm:decomposition`)**: Every nonempty planar point set `P ⊆ [0, 1]^2` in
general position avoiding a permutation `π` of size `k ≥ 2` admits a `(2 * t)`-wide
distance-balanced merge sequence for `t = ⌈5 · c_π⌉`. -/
theorem exists_distanceBalanced_mergeSequence_unitSquare {k : ℕ} (hk : 2 ≤ k)
    (π : Equiv.Perm (Fin k)) {P : Finset Point2} (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (hPne : P.Nonempty) (hav : PointSetAvoidsPattern P π) :
    ∃ db : DistanceBalancedMergeSeq P (2 * Nat.ceil (5 * π.furediHajnalLimit)),
      db.ms.IsWide (2 * Nat.ceil (5 * π.furediHajnalLimit)) := by
  classical
  set t := Nat.ceil (5 * π.furediHajnalLimit)
  have hfh_pos : 0 < π.furediHajnalLimit :=
    lt_of_lt_of_le zero_lt_one (π.one_le_furediHajnalLimit hk)
  have ht_fh : 5 * π.furediHajnalLimit ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (by linarith)
  have hfam_cast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (st : StepState P t m₁),
      (h ▸ st).fam = st.fam := by
    intro m₁ m₂ h st; subst h; rfl
  let stateSeq : (i : ℕ) → i < P.card → StepState P t (P.card - i) :=
    Nat.rec
      (fun _ ↦
        have heq : P.card - 0 = P.card := Nat.sub_zero P.card
        heq ▸ Classical.choose (stepState_init hP hP01 hPne ht_pos))
      (fun i ih hi ↦
        let st_i := ih (Nat.lt_of_succ_lt hi)
        have heq : P.card - i = (P.card - (i + 1)) + 1 := by omega
        let st_i' : StepState P t ((P.card - (i + 1)) + 1) := heq ▸ st_i
        let hstep := stepState_step st_i' (by omega) hk π hP hav ht_pos ht_fh
        Classical.choose (Classical.choose_spec (Classical.choose_spec hstep).2).2.2)
  have hstateSeq_zero : ∀ h0 : 0 < P.card,
      (stateSeq 0 h0).fam = P.image AxisRect.singleton := by
    intro h0
    dsimp only [stateSeq]
    exact (hfam_cast_eq (Nat.sub_zero P.card) _).trans
      (Classical.choose_spec (stepState_init hP hP01 hPne ht_pos))
  have hstateSeq_succ : ∀ (i : ℕ) (hi : i + 1 < P.card),
      ∃ A ∈ (stateSeq i (Nat.lt_of_succ_lt hi)).fam,
      ∃ B ∈ (stateSeq i (Nat.lt_of_succ_lt hi)).fam, A ≠ B ∧
        (stateSeq (i + 1) hi).fam =
          insert (A.merge B) (((stateSeq i (Nat.lt_of_succ_lt hi)).fam \ {A}) \ {B}) := by
    intro i hi
    set st_i := stateSeq i (Nat.lt_of_succ_lt hi)
    have heq : P.card - i = (P.card - (i + 1)) + 1 := by omega
    let st_i' : StepState P t ((P.card - (i + 1)) + 1) := heq ▸ st_i
    have hfam_cast : st_i'.fam = st_i.fam := hfam_cast_eq heq st_i
    let hstep := stepState_step st_i' (by omega) hk π hP hav ht_pos ht_fh
    let A := Classical.choose hstep
    let B := Classical.choose (Classical.choose_spec hstep).2
    rcases Classical.choose_spec (Classical.choose_spec hstep).2 with ⟨hB, hAB, hst'⟩
    have hA : A ∈ st_i.fam := hfam_cast ▸ (Classical.choose_spec hstep).1
    have hB' : B ∈ st_i.fam := hfam_cast ▸ hB
    have hspec : (stateSeq (i + 1) hi).fam = insert (A.merge B) ((st_i.fam \ {A}) \ {B}) := by
      have h0 := Classical.choose_spec hst'
      change (Classical.choose hst').fam = _
      rw [h0]
      change insert (A.merge B) ((st_i'.fam \ {A}) \ {B}) = _
      rw [hfam_cast]
    exact ⟨A, hA, B, hB', hAB, hspec⟩
  let ms : MergeSequence P := {
    families := fun idx ↦ (stateSeq idx.val idx.isLt).fam
    init := fun h ↦ hstateSeq_zero h
    step := fun i hi ↦ by
      rcases hstateSeq_succ i hi with ⟨A, hA, B, hB, hAB, heq⟩
      exact ⟨A, B, hA, hB, hAB, heq⟩
    final_card := fun h ↦ by
      rw [(stateSeq (P.card - 1) (Nat.sub_lt h Nat.one_pos)).card_eq]
      omega
  }
  have hwide : ms.IsWide (2 * t) := by
    intro idx R hR
    set st := stateSeq idx.val idx.isLt
    change R ∈ st.fam at hR
    rw [redGraph_degree_eq]
    rcases st.in_cell R hR with ⟨xR, yR, hxyR⟩
    have hsub : (st.fam.filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S) ⊆
        ((st.fam.filter fun S ↦ ∃ y : Fin st.s, st.G.rectInCell xR y S) \ {R}) ∪
        ((st.fam.filter fun S ↦ ∃ x : Fin st.r, st.G.rectInCell x yR S) \ {R}) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSfam, hSR, hnhom⟩
      rcases st.in_cell S hSfam with ⟨xS, yS, hxyS⟩
      have hor : xS = xR ∨ yS = yR := by
        by_contra hneither
        push Not at hneither
        apply hnhom
        refine ⟨?_, ?_⟩
        · rcases lt_trichotomy xR xS with hlt | rfl | hgt
          · left
            have hmono : st.G.cols.bounds xR.succ ≤ st.G.cols.bounds xS.castSucc :=
              st.G.cols.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hxS_gt := hxyS.1.1
            have hxS_ne0 : xS.val ≠ 0 := by have := Fin.lt_def.mp hlt; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS_ne0] at hxS_gt
            linarith [hxyR.2.1.2]
          · exact absurd rfl hneither.1.symm
          · right
            have hmono : st.G.cols.bounds xS.succ ≤ st.G.cols.bounds xR.castSucc :=
              st.G.cols.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
            have hxR_gt := hxyR.1.1
            have hxR_ne0 : xR.val ≠ 0 := by have := Fin.lt_def.mp hgt; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxR_ne0] at hxR_gt
            linarith [hxyS.2.1.2]
        · rcases lt_trichotomy yR yS with hlt | rfl | hgt
          · left
            have hmono : st.G.rows.bounds yR.succ ≤ st.G.rows.bounds yS.castSucc :=
              st.G.rows.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hyS_gt := hxyS.2.2.1.1
            have hyS_ne0 : yS.val ≠ 0 := by have := Fin.lt_def.mp hlt; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyS_ne0] at hyS_gt
            linarith [hxyR.2.2.2.2]
          · exact absurd rfl hneither.2.symm
          · right
            have hmono : st.G.rows.bounds yS.succ ≤ st.G.rows.bounds yR.castSucc :=
              st.G.rows.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
            have hyR_gt := hxyR.2.2.1.1
            have hyR_ne0 : yR.val ≠ 0 := by have := Fin.lt_def.mp hgt; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyR_ne0] at hyR_gt
            linarith [hxyS.2.2.2.2]
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
      rcases hor with rfl | rfl
      · left; exact ⟨⟨hSfam, yS, hxyS⟩, hSR⟩
      · right; exact ⟨⟨hSfam, xS, hxyS⟩, hSR⟩
    have hRinC : R ∈ st.fam.filter fun S ↦ ∃ y : Fin st.s, st.G.rectInCell xR y S :=
      Finset.mem_filter.mpr ⟨hR, yR, hxyR⟩
    have hRinR : R ∈ st.fam.filter fun S ↦ ∃ x : Fin st.r, st.G.rectInCell x yR S :=
      Finset.mem_filter.mpr ⟨hR, xR, hxyR⟩
    calc (st.fam.filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card
      _ ≤ (((st.fam.filter fun S ↦ ∃ y : Fin st.s, st.G.rectInCell xR y S) \ {R}) ∪
            ((st.fam.filter fun S ↦ ∃ x : Fin st.r, st.G.rectInCell x yR S) \ {R})).card :=
          Finset.card_le_card hsub
      _ ≤ ((st.fam.filter fun S ↦ ∃ y : Fin st.s, st.G.rectInCell xR y S) \ {R}).card +
          ((st.fam.filter fun S ↦ ∃ x : Fin st.r, st.G.rectInCell x yR S) \ {R}).card :=
          Finset.card_union_le _ _
      _ = ((st.fam.filter fun S ↦ ∃ y : Fin st.s, st.G.rectInCell xR y S).card - 1) +
          ((st.fam.filter fun S ↦ ∃ x : Fin st.r, st.G.rectInCell x yR S).card - 1) := by
          rw [card_sdiff_singleton hRinC, card_sdiff_singleton hRinR]
      _ ≤ (t - 1) + (t - 1) := Nat.add_le_add (Nat.sub_le_sub_right (st.col_le xR) 1)
          (Nat.sub_le_sub_right (st.row_le yR) 1)
      _ < 2 * t := by omega
  have hdiv2 : (2 * t) / 2 = t := Nat.mul_div_right t (by omega)
  refine ⟨{
    ms := ms
    wide := hwide
    numCols := fun idx ↦ (stateSeq idx.val idx.isLt).r
    numRows := fun idx ↦ (stateSeq idx.val idx.isLt).s
    gridding := fun idx ↦ (stateSeq idx.val idx.isLt).G
    row_sparse := fun idx y ↦ by rw [hdiv2]; exact (stateSeq idx.val idx.isLt).row_le y
    col_sparse := fun idx x ↦ by rw [hdiv2]; exact (stateSeq idx.val idx.isLt).col_le x
    rect_in_cell := fun idx R hR ↦
      ⟨(stateSeq idx.val idx.isLt).in_cell R hR, (stateSeq idx.val idx.isLt).size_le R hR⟩
    super_wide_col := fun idx x hx ↦ by
      rw [hdiv2]; exact (stateSeq idx.val idx.isLt).super_col x hx
    super_tall_row := fun idx y hy ↦ by
      rw [hdiv2]; exact (stateSeq idx.val idx.isLt).super_row y hy
    grid_size := fun idx ↦ by
      set st := stateSeq idx.val idx.isLt
      have hcard_m : st.fam.card = P.card - idx.val := st.card_eq
      have hm_real : (P.card - idx.val : ℝ) = ((P.card - idx.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt idx.isLt)]
      rw [hm_real]
      constructor
      · -- `(9 / 40) * (2 * t) * (max st.r st.s - 1) ≤ P.card - idx.val`
        rcases stepState_col_bounds st with ⟨h9W, hpairC, _⟩
        rcases stepState_row_bounds st with ⟨h9T, hpairR, _⟩
        have hcol_real : ((st.r - 1 : ℕ) : ℝ) * (t : ℝ) ≤
            (20 : ℝ) / 9 * ((P.card - idx.val : ℕ) : ℝ) := by
          have h1 : (st.r - 1) * t ≤ 2 * ((st.r / 2) * t) := by
            calc (st.r - 1) * t ≤ (2 * (st.r / 2)) * t := Nat.mul_le_mul_right t (by omega)
              _ = 2 * ((st.r / 2) * t) := by ring
          have h2 : (st.r - 1) * t ≤ 2 * (P.card - idx.val) +
              2 * ((Finset.univ.filter st.G.IsWideCol).card * t) := by
            have := Nat.mul_le_mul_left 2 hpairC
            omega
          have h1r : ((st.r - 1 : ℕ) : ℝ) * (t : ℝ) ≤ 2 * ((P.card - idx.val : ℕ) : ℝ) +
              2 * (((Finset.univ.filter st.G.IsWideCol).card * t : ℕ) : ℝ) := by
            exact_mod_cast h2
          have h9r : 9 * (((Finset.univ.filter st.G.IsWideCol).card * t : ℕ) : ℝ) ≤
              ((P.card - idx.val : ℕ) : ℝ) := by
            have h9' : 9 * ((Finset.univ.filter st.G.IsWideCol).card * t) ≤ P.card - idx.val := by
              linarith [show 9 * ((Finset.univ.filter st.G.IsWideCol).card * t) =
                9 * (Finset.univ.filter st.G.IsWideCol).card * t by ring]
            exact_mod_cast h9'
          linarith
        have hrow_real : ((st.s - 1 : ℕ) : ℝ) * (t : ℝ) ≤
            (20 : ℝ) / 9 * ((P.card - idx.val : ℕ) : ℝ) := by
          have h1 : (st.s - 1) * t ≤ 2 * ((st.s / 2) * t) := by
            calc (st.s - 1) * t ≤ (2 * (st.s / 2)) * t := Nat.mul_le_mul_right t (by omega)
              _ = 2 * ((st.s / 2) * t) := by ring
          have h2 : (st.s - 1) * t ≤ 2 * (P.card - idx.val) +
              2 * ((Finset.univ.filter st.G.IsTallRow).card * t) := by
            have := Nat.mul_le_mul_left 2 hpairR
            omega
          have h1r : ((st.s - 1 : ℕ) : ℝ) * (t : ℝ) ≤ 2 * ((P.card - idx.val : ℕ) : ℝ) +
              2 * (((Finset.univ.filter st.G.IsTallRow).card * t : ℕ) : ℝ) := by
            exact_mod_cast h2
          have h9r : 9 * (((Finset.univ.filter st.G.IsTallRow).card * t : ℕ) : ℝ) ≤
              ((P.card - idx.val : ℕ) : ℝ) := by
            have h9' : 9 * ((Finset.univ.filter st.G.IsTallRow).card * t) ≤ P.card - idx.val := by
              linarith [show 9 * ((Finset.univ.filter st.G.IsTallRow).card * t) =
                9 * (Finset.univ.filter st.G.IsTallRow).card * t by ring]
            exact_mod_cast h9'
          linarith
        have hr1_cast : ((st.r - 1 : ℕ) : ℝ) = (st.r : ℝ) - 1 := by
          rw [Nat.cast_sub st.hr, Nat.cast_one]
        have hs1_cast : ((st.s - 1 : ℕ) : ℝ) = (st.s : ℝ) - 1 := by
          rw [Nat.cast_sub st.hs, Nat.cast_one]
        rw [hr1_cast] at hcol_real
        rw [hs1_cast] at hrow_real
        have hmax_sub : (max (st.r : ℝ) (st.s : ℝ) - 1) * (t : ℝ) ≤
            (20 : ℝ) / 9 * ((P.card - idx.val : ℕ) : ℝ) := by
          rcases le_total (st.r : ℝ) (st.s : ℝ) with hrs | hsr
          · rwa [max_eq_right hrs]
          · rwa [max_eq_left hsr]
        have hd_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
        rw [hd_cast]
        linarith
      · -- `P.card - idx.val ≤ (1 / 2) * (2 * t) * min st.r st.s`
        have hm_le_rt : P.card - idx.val ≤ st.r * t := by
          calc P.card - idx.val = st.fam.card := hcard_m.symm
            _ ≤ (Finset.univ.biUnion fun x : Fin st.r ↦
                  st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.rectInCell x y R).card := by
                refine Finset.card_le_card fun R hR ↦ ?_
                rcases st.in_cell R hR with ⟨x, y, hxy⟩
                exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
                  Finset.mem_filter.mpr ⟨hR, y, hxy⟩⟩
            _ ≤ ∑ x : Fin st.r,
                  (st.fam.filter fun R ↦ ∃ y : Fin st.s, st.G.rectInCell x y R).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x : Fin st.r, t := Finset.sum_le_sum fun x _ ↦ st.col_le x
            _ = st.r * t := by simp [Finset.sum_const]
        have hm_le_st : P.card - idx.val ≤ st.s * t := by
          calc P.card - idx.val = st.fam.card := hcard_m.symm
            _ ≤ (Finset.univ.biUnion fun y : Fin st.s ↦
                  st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.rectInCell x y R).card := by
                refine Finset.card_le_card fun R hR ↦ ?_
                rcases st.in_cell R hR with ⟨x, y, hxy⟩
                exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
                  Finset.mem_filter.mpr ⟨hR, x, hxy⟩⟩
            _ ≤ ∑ y : Fin st.s,
                  (st.fam.filter fun R ↦ ∃ x : Fin st.r, st.G.rectInCell x y R).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _y : Fin st.s, t := Finset.sum_le_sum fun y _ ↦ st.row_le y
            _ = st.s * t := by simp [Finset.sum_const]
        have hrt_real : ((P.card - idx.val : ℕ) : ℝ) ≤ (st.r : ℝ) * (t : ℝ) := by
          exact_mod_cast hm_le_rt
        have hst_real : ((P.card - idx.val : ℕ) : ℝ) ≤ (st.s : ℝ) * (t : ℝ) := by
          exact_mod_cast hm_le_st
        have hd_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
        rw [hd_cast]
        rcases le_total (st.r : ℝ) (st.s : ℝ) with hrs | hsr
        · rw [min_eq_left hrs]; linarith
        · rw [min_eq_right hsr]; linarith
  }, hwide⟩

/-- **Theorem 4 (`thm:tw`, Guillemot–Marx 2014)**: Every planar point set `P` in general position
avoiding a permutation `π` of size `k ≥ 1` has twin-width at most `2 * ⌈5 · c_π⌉ = O(c_π)`. -/
theorem pointSetTwinWidth_le_of_avoidsPattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {P : Finset Point2} (hP : InGeneralPosition P)
    (hav : PointSetAvoidsPattern P π) :
    pointSetTwinWidth P ≤ 2 * Nat.ceil (5 * π.furediHajnalLimit) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp [pointSetTwinWidth_def]
  · by_cases hk1 : k = 1
    · subst hk1
      exfalso
      rcases hPne with ⟨p, hp⟩
      apply hav
      refine ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd hij (by omega), fun i j ↦ ?_⟩
      fin_cases i; fin_cases j; simp
    · have hk2 : 2 ≤ k := by omega
      -- Normalize `P` into `[0, 1]^2` via an order-preserving affine rescaling
      let xMin := P.inf' hPne xCoord
      let xMax := P.sup' hPne xCoord
      let yMin := P.inf' hPne yCoord
      let yMax := P.sup' hPne yCoord
      have hx_le : xMin ≤ xMax := by
        rcases hPne with ⟨p, hp⟩
        exact le_trans (Finset.inf'_le xCoord hp) (Finset.le_sup' xCoord hp)
      have hy_le : yMin ≤ yMax := by
        rcases hPne with ⟨p, hp⟩
        exact le_trans (Finset.inf'_le yCoord hp) (Finset.le_sup' yCoord hp)
      let dx : ℝ := xMax - xMin + 1
      let dy : ℝ := yMax - yMin + 1
      have hdx : 0 < dx := by dsimp [dx]; linarith
      have hdy : 0 < dy := by dsimp [dy]; linarith
      let normPt : Point2 → Point2 := fun p ↦
        mkPoint2 ((xCoord p - xMin) / dx) ((yCoord p - yMin) / dy)
      let denormPt : Point2 → Point2 := fun q ↦
        mkPoint2 (xMin + xCoord q * dx) (yMin + yCoord q * dy)
      have hdenorm_norm : ∀ p : Point2, denormPt (normPt p) = p := by
        intro p
        apply point2_ext
        · simp only [denormPt, normPt, xCoord_mkPoint2, div_mul_cancel₀ _ (ne_of_gt hdx)]
          ring
        · simp only [denormPt, normPt, yCoord_mkPoint2, div_mul_cancel₀ _ (ne_of_gt hdy)]
          ring
      let Q := P.image normPt
      have hQne : Q.Nonempty := hPne.image normPt
      have hP_eq : P = Q.image denormPt := by
        ext p
        simp only [Q, Finset.mem_image]
        constructor
        · intro hp; exact ⟨normPt p, ⟨p, hp, rfl⟩, hdenorm_norm p⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hdenorm_norm]
      have hQ01 : ∀ q ∈ Q, q 0 ∈ Set.Icc (0 : ℝ) 1 ∧ q 1 ∈ Set.Icc (0 : ℝ) 1 := by
        rintro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hx0 : xMin ≤ xCoord p := Finset.inf'_le xCoord hp
        have hx1 : xCoord p ≤ xMax := Finset.le_sup' xCoord hp
        have hy0 : yMin ≤ yCoord p := Finset.inf'_le yCoord hp
        have hy1 : yCoord p ≤ yMax := Finset.le_sup' yCoord hp
        change xCoord (normPt p) ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord (normPt p) ∈ Set.Icc (0 : ℝ) 1
        simp only [normPt, Set.mem_Icc, xCoord_mkPoint2, yCoord_mkPoint2]
        refine ⟨⟨div_nonneg (by linarith) (le_of_lt hdx),
            (div_le_one hdx).mpr (by dsimp [dx]; linarith)⟩,
          ⟨div_nonneg (by linarith) (le_of_lt hdy),
            (div_le_one hdy).mpr (by dsimp [dy]; linarith)⟩⟩
      have hQ_gp : InGeneralPosition Q := by
        intro q₁ hq₁ q₂ hq₂ hqne
        rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h ↦ hqne (by rw [h])
        rcases hP p₁ hp₁ p₂ hp₂ hpne with ⟨hxne, hyne⟩
        refine ⟨?_, ?_⟩
        · intro hxeq
          simp only [normPt, xCoord_mkPoint2] at hxeq
          have hx12 : xCoord p₁ = xCoord p₂ := by
            have := (div_left_inj₀ (ne_of_gt hdx)).mp hxeq
            linarith
          exact hxne hx12
        · intro hyeq
          simp only [normPt, yCoord_mkPoint2] at hyeq
          have hy12 : yCoord p₁ = yCoord p₂ := by
            have := (div_left_inj₀ (ne_of_gt hdy)).mp hyeq
            linarith
          exact hyne hy12
      have hQ_av : PointSetAvoidsPattern Q π := by
        rintro ⟨f, hfQ, hfx, hfy⟩
        apply hav
        refine ⟨fun i ↦ denormPt (f i), fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
        · dsimp only
          rcases Finset.mem_image.mp (hfQ i) with ⟨p, hp, hfp⟩
          rw [← hfp, hdenorm_norm]
          exact hp
        · simp only [denormPt, xCoord_mkPoint2]
          exact add_lt_add_right (mul_lt_mul_of_pos_right (hfx i j hij) hdx) xMin
        · simp only [denormPt, yCoord_mkPoint2]
          simp only [add_lt_add_iff_left, mul_lt_mul_iff_left₀ hdy]
          exact hfy i j
      rcases exists_distanceBalanced_mergeSequence_unitSquare hk2 π hQ_gp hQ01 hQne hQ_av with
        ⟨db, hwide⟩
      have htww_Q : pointSetTwinWidth Q ≤ 2 * Nat.ceil (5 * π.furediHajnalLimit) :=
        pointSetTwinWidth_le hQne hwide
      have htww_P : pointSetTwinWidth P ≤ pointSetTwinWidth Q := by
        rw [hP_eq]
        refine pointSetTwinWidth_le_of_coordMono hQne ?_ ?_
        · intro q₁ _ q₂ _
          simp only [denormPt, xCoord_mkPoint2, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hdx]
        · intro q₁ _ q₂ _
          simp only [denormPt, yCoord_mkPoint2, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hdy]
      exact le_trans htww_P htww_Q

/-- **Theorem 4 (`thm:tw`, Guillemot–Marx 2014, permutation form)**: Every permutation `τ`
avoiding a permutation `π` of size `k ≥ 1` has twin-width at most `2 * ⌈5 · c_π⌉`. -/
theorem permTwinWidth_le_of_avoidsPattern {n k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) (hav : PermAvoidsPattern τ π) :
    permTwinWidth τ ≤ 2 * Nat.ceil (5 * π.furediHajnalLimit) :=
  pointSetTwinWidth_le_of_avoidsPattern hk π (inGeneralPosition_permPointSet τ)
    (fun h ↦ hav ((pointSetContainsPattern_permPointSet_iff τ π).mp h))

end Papers.arxiv_2310_04236


