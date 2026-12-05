module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amal S. Alali, Shahbaz Ali, Muhammad Adnan,
   Delfim F. M. Torres, "On Sharp Bounds of Local Fractional Metric Dimension for Certain
   Symmetrical Algebraic Structure Graphs", arXiv:2311.03147 (v1),
   https://arxiv.org/abs/2311.03147, DOI: https://doi.org/10.3390/sym15101911. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03147.Basic

/-!
# Closed-Form Distance and Theorem 3 for `T_w⟨1, 2, w - 1⟩` (`arXiv:2311.03147v1`)

This module formalizes the exact shortest-walk distance on the Toeplitz graph `T_w⟨1, 2, w - 1⟩`,
the triangle dual lower bound `3 / 2 ≤ ldim_f(G)` for triangle-containing graphs, and all five
cases of Theorem 3 (`lines 479–1109`) of `arXiv:2311.03147v1`:

1. **Closed-form distance (`t12wDist`)**: For `3 ≤ w`, `toeplitz12w_connected` and
   `toeplitz12w_dist_eq` certify via `dist_eq_of_geodesic` that
   `dist u v = min ((b - a + 1) / 2) ((a + 1) / 2 + 1 + (w - b) / 2)` where `a = min u v`,
   `b = max u v`.
2. **Triangle dual (`3 / 2 ≤ ldim_f`)**: `localFracMetricDim_ge_three_half_of_triangle` assigns
   weight `1 / 2` to the three edges of any triangle `{a, b, c}` in `G`, showing via the `edist`
   triangle inequality (`Adj.diff_dist_adj`) that no vertex resolves all three edges. Applied to
   `{0, 1, 2}`, this gives `3 / 2 ≤ ldim_f(T_w⟨1, 2, w - 1⟩)` for all `3 ≤ w`.
3. **Theorem 3 Cases 1–5**:
   * Case 1 (`w = 4`): `theorem3_case1_four` proves `ldim_f(T_4⟨1, 2, 3⟩) = 2`.
   * Case 2 (`w % 4 = 0`, `8 ≤ w`): `theorem3_case2_mod0` proves `w / (w - 2) ≤ ldim_f ≤ 2`.
   * Case 3 (`w % 4 = 1`, `5 ≤ w`): `theorem3_case3_mod1` proves
     `w / (w - 1) ≤ ldim_f ≤ 2w / (w + 1)`.
   * Case 4 (`w % 4 = 2`, `2 ≤ w`): `theorem3_case4_mod2` proves `1 ≤ ldim_f ≤ 2`.
   * Case 5 (`w % 4 = 3`, `3 ≤ w`, repaired): `theorem3_case5_three` proves `ldim_f = 3 / 2` at
     `w = 3`, `theorem3_case5_mod3_ge7` proves exact `ldim_f = 2` for `w ≥ 7` (showing the
     paper's `4w / (3w - 5)` upper bound fails for `w ≥ 7`), and `theorem3_case5_mod3_bounds`
     combines the sharp `w / (w - 1) ≤ ldim_f ≤ 2` bounds for all `3 ≤ w`, `w % 4 = 3`.

## Main declarations

* `Papers.arxiv_2311_03147.t12wDist`
* `Papers.arxiv_2311_03147.toeplitz12w_connected`
* `Papers.arxiv_2311_03147.toeplitz12w_dist_eq`
* `Papers.arxiv_2311_03147.localFracMetricDim_ge_three_half_of_triangle`
* `Papers.arxiv_2311_03147.theorem3_case1_four`
* `Papers.arxiv_2311_03147.theorem3_case2_mod0`
* `Papers.arxiv_2311_03147.theorem3_case3_mod1`
* `Papers.arxiv_2311_03147.theorem3_case4_mod2`
* `Papers.arxiv_2311_03147.theorem3_case5_three`
* `Papers.arxiv_2311_03147.theorem3_case5_mod3_ge7`
* `Papers.arxiv_2311_03147.theorem3_case5_mod3_bounds`

## Source correspondence

* Section 3, Theorem 3 (`lines 479–1109`): Cases 1–5 (`theorem3_case1_four` through
  `theorem3_case5_mod3_bounds`), with repaired Case 5 upper bound (`2` for `w ≥ 7`).

## Formalization notes

* In Theorem 3 Case 5 (`lines 493, 1102–1107`), the claimed upper bound `4w / (3w - 5)` fails for
  every `w ≡ 3 (mod 4)` with `w ≥ 7`, where `ldim_f(T_w⟨1, 2, w - 1⟩) = 2 > 4w / (3w - 5)`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### 1. Closed-form distance on `T_w⟨1, 2, w - 1⟩` -/

section DistanceFormula

private lemma nat_dist_eq_natAbs (x y : ℕ) :
    Nat.dist x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

/-- Closed-form shortest-walk distance on `T_w⟨1, 2, w - 1⟩` for `3 ≤ w`. -/
def t12wDist (w : ℕ) (u v : Fin w) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  min ((b - a + 1) / 2) ((a + 1) / 2 + 1 + (w - b) / 2)

/-- Definitional expansion of `t12wDist`. -/
theorem t12wDist_def (w : ℕ) (u v : Fin w) :
    t12wDist w u v =
      let a := min u.val v.val
      let b := max u.val v.val
      min ((b - a + 1) / 2) ((a + 1) / 2 + 1 + (w - b) / 2) := rfl

/-- `t12wDist` vanishes on the diagonal. -/
@[simp, grind =] theorem t12wDist_self (w : ℕ) (u : Fin w) : t12wDist w u u = 0 := by
  simp [t12wDist]

/-- Symmetry of `t12wDist`. -/
theorem t12wDist_comm (w : ℕ) (u v : Fin w) : t12wDist w u v = t12wDist w v u := by
  simp [t12wDist, min_comm, max_comm]

/-- `t12wDist` when `u.val ≤ v.val`. -/
theorem t12wDist_of_le {w : ℕ} {u v : Fin w} (h : u.val ≤ v.val) :
    t12wDist w u v = min ((v.val - u.val + 1) / 2) ((u.val + 1) / 2 + 1 + (w - v.val) / 2) := by
  simp [t12wDist, min_eq_left h, max_eq_right h]

/-- `t12wDist` when `v.val ≤ u.val`. -/
theorem t12wDist_of_ge {w : ℕ} {u v : Fin w} (h : v.val ≤ u.val) :
    t12wDist w u v = min ((u.val - v.val + 1) / 2) ((v.val + 1) / 2 + 1 + (w - u.val) / 2) := by
  simp [t12wDist, min_eq_right h, max_eq_left h]

/-- Whenever `Nat.dist u.val v.val ≤ w / 2`, the direct `{1, 2}`-path attains `t12wDist w u v`. -/
theorem t12wDist_eq_dist_half {w : ℕ} {u v : Fin w} (hle : Nat.dist u.val v.val ≤ w / 2) :
    t12wDist w u v = (Nat.dist u.val v.val + 1) / 2 := by
  rcases le_total u.val v.val with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hle
    rw [t12wDist_of_le h, Nat.dist_eq_sub_of_le h]
    exact min_eq_left (by omega)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hle
    rw [t12wDist_of_ge h, Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    exact min_eq_left (by omega)

/-- For `3 ≤ w`, `T_w⟨1, 2, w - 1⟩` is connected. -/
theorem toeplitz12w_connected {w : ℕ} (hw : 3 ≤ w) :
    (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).Connected :=
  toeplitzGraph_connected_of_one_mem (by omega) (by simp)

private lemma toeplitz12w_adj_cases {w : ℕ} {u x : Fin w}
    (hux : (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).Adj u x) :
    (u.val + 1 = x.val ∨ x.val + 1 = u.val) ∨
      (u.val + 2 = x.val ∨ x.val + 2 = u.val) ∨
      (u.val = 0 ∧ x.val = w - 1 ∨ x.val = 0 ∧ u.val = w - 1) := by
  obtain ⟨hne, hmem⟩ := toeplitzGraph_adj.mp hux
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hu := u.isLt
  have hx := x.isLt
  have hne_val : u.val ≠ x.val := Fin.val_ne_of_ne hne
  rcases le_total u.val x.val with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hmem
    rcases hmem with h1 | h2 | h3 <;> omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hmem
    rcases hmem with h1 | h2 | h3 <;> omega

/-- Exact closed-form graph distance on `T_w⟨1, 2, w - 1⟩` for all `3 ≤ w`. -/
theorem toeplitz12w_dist_eq {w : ℕ} (hw : 3 ≤ w) (u v : Fin w) :
    (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).dist u v = t12wDist w u v := by
  let G := toeplitzGraph w ({1, 2, w - 1} : Set ℕ)
  refine (dist_eq_of_geodesic (G := G) (t12wDist w) (t12wDist_self w) ?_ ?_ ?_).2 u v
  · intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    rcases le_total a.val b.val with h | h
    · rw [t12wDist_of_le h] at hab; exact Fin.ext (by omega)
    · rw [t12wDist_of_ge h] at hab; exact Fin.ext (by omega)
  · intro a x b hax
    rcases toeplitz12w_adj_cases hax with (h1 | h1) | (h2 | h2) | (⟨ha0, hx1⟩ | ⟨hx0, ha1⟩)
    · rcases le_total a.val b.val with hab | hba <;> rcases le_total x.val b.val with hxb | hbx <;>
        [rw [t12wDist_of_le hab, t12wDist_of_le hxb];
         rw [t12wDist_of_le hab, t12wDist_of_ge hbx];
         rw [t12wDist_of_ge hba, t12wDist_of_le hxb];
         rw [t12wDist_of_ge hba, t12wDist_of_ge hbx]] <;> omega
    · rcases le_total a.val b.val with hab | hba <;> rcases le_total x.val b.val with hxb | hbx <;>
        [rw [t12wDist_of_le hab, t12wDist_of_le hxb];
         rw [t12wDist_of_le hab, t12wDist_of_ge hbx];
         rw [t12wDist_of_ge hba, t12wDist_of_le hxb];
         rw [t12wDist_of_ge hba, t12wDist_of_ge hbx]] <;> omega
    · rcases le_total a.val b.val with hab | hba <;> rcases le_total x.val b.val with hxb | hbx <;>
        [rw [t12wDist_of_le hab, t12wDist_of_le hxb];
         rw [t12wDist_of_le hab, t12wDist_of_ge hbx];
         rw [t12wDist_of_ge hba, t12wDist_of_le hxb];
         rw [t12wDist_of_ge hba, t12wDist_of_ge hbx]] <;> omega
    · rcases le_total a.val b.val with hab | hba <;> rcases le_total x.val b.val with hxb | hbx <;>
        [rw [t12wDist_of_le hab, t12wDist_of_le hxb];
         rw [t12wDist_of_le hab, t12wDist_of_ge hbx];
         rw [t12wDist_of_ge hba, t12wDist_of_le hxb];
         rw [t12wDist_of_ge hba, t12wDist_of_ge hbx]] <;> omega
    · have := b.isLt
      rw [t12wDist_of_le (by omega), t12wDist_of_ge (by omega)]
      omega
    · have := b.isLt
      rw [t12wDist_of_ge (by omega), t12wDist_of_le (by omega)]
      omega
  · intro a b hpos
    have ha := a.isLt
    have hb := b.isLt
    have hne : a ≠ b := fun h ↦ by subst h; simp at hpos
    have hne_val : a.val ≠ b.val := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hne_val with hab | hba
    · rw [t12wDist_of_le hab.le] at hpos ⊢
      by_cases hdir : (b.val - a.val + 1) / 2 ≤ (a.val + 1) / 2 + 1 + (w - b.val) / 2
      · rw [min_eq_left hdir]
        by_cases hadj1 : a.val + 1 = b.val
        · refine ⟨b, toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) hadj1, ?_⟩
          rw [t12wDist_self]; omega
        · refine ⟨⟨a.val + 2, by omega⟩,
            toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl, ?_⟩
          rw [t12wDist_of_le (by dsimp; omega)]
          have hle := min_le_left (((b.val - (⟨a.val + 2, by omega⟩ : Fin w).val) + 1) / 2)
            ((((⟨a.val + 2, by omega⟩ : Fin w).val + 1) / 2 + 1 + (w - b.val) / 2))
          dsimp at hle ⊢; omega
      · rw [min_eq_right (le_of_not_ge hdir)]
        by_cases ha0 : a.val = 0
        · refine ⟨⟨w - 1, by omega⟩,
            toeplitzGraph_adj_of_add (d := w - 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
          rw [t12wDist_of_ge (by dsimp; omega)]
          have hle := min_le_left ((((⟨w - 1, by omega⟩ : Fin w).val - b.val + 1) / 2))
            ((b.val + 1) / 2 + 1 + (w - (⟨w - 1, by omega⟩ : Fin w).val) / 2)
          dsimp at hle ⊢; omega
        · by_cases ha1 : a.val = 1
          · refine ⟨⟨0, by omega⟩,
              toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            rw [t12wDist_of_le (by dsimp; omega)]
            have hle := min_le_right ((b.val - (⟨0, by omega⟩ : Fin w).val + 1) / 2)
              (((⟨0, by omega⟩ : Fin w).val + 1) / 2 + 1 + (w - b.val) / 2)
            dsimp at hle ⊢; omega
          · refine ⟨⟨a.val - 2, by omega⟩,
              toeplitzGraph_adj_of_sub (d := 2) (by omega) (by simp) (by dsimp; omega), ?_⟩
            rw [t12wDist_of_le (by dsimp; omega)]
            have hle := min_le_right ((b.val - (⟨a.val - 2, by omega⟩ : Fin w).val + 1) / 2)
              (((⟨a.val - 2, by omega⟩ : Fin w).val + 1) / 2 + 1 + (w - b.val) / 2)
            dsimp at hle ⊢; omega
    · rw [t12wDist_of_ge hba.le] at hpos ⊢
      by_cases hdir : (a.val - b.val + 1) / 2 ≤ (b.val + 1) / 2 + 1 + (w - a.val) / 2
      · rw [min_eq_left hdir]
        by_cases hadj1 : b.val + 1 = a.val
        · refine ⟨b, toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) hadj1, ?_⟩
          rw [t12wDist_self]; omega
        · refine ⟨⟨a.val - 2, by omega⟩,
            toeplitzGraph_adj_of_sub (d := 2) (by omega) (by simp) (by dsimp; omega), ?_⟩
          rw [t12wDist_of_ge (by dsimp; omega)]
          have hle := min_le_left (((⟨a.val - 2, by omega⟩ : Fin w).val - b.val + 1) / 2)
            ((b.val + 1) / 2 + 1 + (w - (⟨a.val - 2, by omega⟩ : Fin w).val) / 2)
          dsimp at hle ⊢; omega
      · rw [min_eq_right (le_of_not_ge hdir)]
        by_cases haw1 : a.val = w - 1
        · refine ⟨⟨0, by omega⟩,
            toeplitzGraph_adj_of_sub (d := w - 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
          rw [t12wDist_of_le (by dsimp; omega)]
          have hle := min_le_left ((b.val - (⟨0, by omega⟩ : Fin w).val + 1) / 2)
            (((⟨0, by omega⟩ : Fin w).val + 1) / 2 + 1 + (w - b.val) / 2)
          dsimp at hle ⊢; omega
        · by_cases haw2 : a.val = w - 2
          · refine ⟨⟨w - 1, by omega⟩,
              toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            rw [t12wDist_of_ge (by dsimp; omega)]
            have hle := min_le_right (((⟨w - 1, by omega⟩ : Fin w).val - b.val + 1) / 2)
              ((b.val + 1) / 2 + 1 + (w - (⟨w - 1, by omega⟩ : Fin w).val) / 2)
            dsimp at hle ⊢; omega
          · refine ⟨⟨a.val + 2, by omega⟩,
              toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl, ?_⟩
            rw [t12wDist_of_ge (by dsimp; omega)]
            have hle := min_le_right (((⟨a.val + 2, by omega⟩ : Fin w).val - b.val + 1) / 2)
              ((b.val + 1) / 2 + 1 + (w - (⟨a.val + 2, by omega⟩ : Fin w).val) / 2)
            dsimp at hle ⊢; omega

end DistanceFormula

/-! ### 2. Triangle dual lower bound -/

section TriangleDual

private lemma edge_ne_of_adj_left {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hac : G.Adj a c) (had : G.Adj a d) (hab : G.Adj a b) (hcd_e : G.Adj c d) :
    (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd_e⟩ := by
  intro h
  have hval : s(a, b) = s(c, d) := congrArg Subtype.val h
  have hmem : a ∈ s(c, d) := hval ▸ Sym2.mem_mk_left a b
  simp only [Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact hac.ne rfl
  · exact had.ne rfl

/-- Any simple graph containing a triangle `{a, b, c}` satisfies `3 / 2 ≤ G.localFracMetricDim`
via the dual packing placing `1 / 2` on each of the three triangle edges. -/
theorem localFracMetricDim_ge_three_half_of_triangle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    (3 : ℝ) / 2 ≤ G.localFracMetricDim := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let e1 : G.edgeSet := ⟨s(a, b), hab⟩
  let e2 : G.edgeSet := ⟨s(b, c), hbc⟩
  let e3 : G.edgeSet := ⟨s(a, c), hac⟩
  have h12 : e1 ≠ e2 := edge_ne_of_adj_left hab hac hab hbc
  have h13 : e1 ≠ e3 := by
    intro h
    have hval : s(a, b) = s(a, c) := congrArg Subtype.val h
    have hmem : b ∈ s(a, c) := hval ▸ Sym2.mem_mk_right a b
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hab.ne rfl
    · exact hbc.ne rfl
  have h23 : e2 ≠ e3 := edge_ne_of_adj_left hab.symm hbc hbc hac
  let E3 : Finset G.edgeSet := {e1, e2, e3}
  have hE3_card : E3.card = 3 := by
    dsimp [E3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  let y : G.edgeSet → ℝ := fun e ↦ if e ∈ E3 then (1 : ℝ) / 2 else 0
  have hy_nonneg : ∀ e : G.edgeSet, 0 ≤ y e := fun e ↦ by dsimp [y]; split_ifs <;> norm_num
  have hnot_all : ∀ v : V, ¬ (e1 ∈ G.resolvingEdgeFinset v ∧
      e2 ∈ G.resolvingEdgeFinset v ∧ e3 ∈ G.resolvingEdgeFinset v) := by
    intro v ⟨hv1, hv2, hv3⟩
    simp only [SimpleGraph.mem_resolvingEdgeFinset_iff,
      SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff, e1, e2, e3] at hv1 hv2 hv3
    have hra : G.Reachable v a := by
      by_contra hnr
      have hnrb : ¬ G.Reachable v b := fun hrb ↦ hnr (hrb.trans hab.symm.reachable)
      exact hv1 ((SimpleGraph.edist_eq_top_of_not_reachable hnr).trans
        (SimpleGraph.edist_eq_top_of_not_reachable hnrb).symm)
    have hrb : G.Reachable v b := hra.trans hab.reachable
    have hrc : G.Reachable v c := hra.trans hac.reachable
    rw [← hra.coe_dist_eq_edist, ← hrb.coe_dist_eq_edist, Nat.cast_injective.ne_iff] at hv1
    rw [← hrb.coe_dist_eq_edist, ← hrc.coe_dist_eq_edist, Nat.cast_injective.ne_iff] at hv2
    rw [← hra.coe_dist_eq_edist, ← hrc.coe_dist_eq_edist, Nat.cast_injective.ne_iff] at hv3
    have d1 := hab.diff_dist_adj (u := v)
    have d2 := hbc.diff_dist_adj (u := v)
    have d3 := hac.diff_dist_adj (u := v)
    omega
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨hy_nonneg, fun v ↦ ?_⟩
    have hcard_le : (G.resolvingEdgeFinset v ∩ E3).card ≤ 2 := by
      have hssub : G.resolvingEdgeFinset v ∩ E3 ⊂ E3 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_right, fun heq ↦ hnot_all v ?_⟩
        have hm1 : e1 ∈ G.resolvingEdgeFinset v ∩ E3 := by rw [heq]; simp [E3]
        have hm2 : e2 ∈ G.resolvingEdgeFinset v ∩ E3 := by rw [heq]; simp [E3]
        have hm3 : e3 ∈ G.resolvingEdgeFinset v ∩ E3 := by rw [heq]; simp [E3]
        exact ⟨(Finset.mem_inter.mp hm1).1, (Finset.mem_inter.mp hm2).1,
          (Finset.mem_inter.mp hm3).1⟩
      have hlt := Finset.card_lt_card hssub
      omega
    have hfilt : (G.resolvingEdgeFinset v).filter (· ∈ E3) = G.resolvingEdgeFinset v ∩ E3 := by
      ext e; simp [Finset.mem_inter]
    have hsum_eq : ∑ e ∈ G.resolvingEdgeFinset v, y e =
        ((G.resolvingEdgeFinset v ∩ E3).card : ℝ) * ((1 : ℝ) / 2) := by
      dsimp [y]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hr : ((G.resolvingEdgeFinset v ∩ E3).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    linarith
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  have hsum_y : ∑ e : G.edgeSet, y e = 3 / 2 := by
    have hpart : ∑ e : G.edgeSet, y e = ∑ _ ∈ E3, ((1 : ℝ) / 2) := by
      dsimp [y]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
    rw [hpart, Finset.sum_const, hE3_card, nsmul_eq_mul]
    norm_num
  linarith

/-- For all `3 ≤ w`, `{0, 1, 2}` forms a triangle in `T_w⟨1, 2, w - 1⟩`, giving
`3 / 2 ≤ ldim_f(T_w⟨1, 2, w - 1⟩)`. -/
theorem toeplitz12w_localFracMetricDim_ge_three_half {w : ℕ} (hw : 3 ≤ w) :
    (3 : ℝ) / 2 ≤ (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim := by
  let v0 : Fin w := ⟨0, by omega⟩
  let v1 : Fin w := ⟨1, by omega⟩
  let v2 : Fin w := ⟨2, by omega⟩
  have h01 : (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).Adj v0 v1 :=
    toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  have h12 : (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).Adj v1 v2 :=
    toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  have h02 : (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).Adj v0 v2 :=
    toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl
  exact localFracMetricDim_ge_three_half_of_triangle h01 h12 h02

end TriangleDual

/-! ### 3. Theorem 3 Cases 1–5 (`lines 479–1109`) -/

section TheoremThree

/-- **Theorem 3, Case 1 (`w = 4`)**: `T_4⟨1, 2, 3⟩ ≅ K_4` has `ldim_f(T_4⟨1, 2, 3⟩) = 2`. -/
theorem theorem3_case1_four :
    (toeplitzGraph 4 ({1, 2, 3} : Set ℕ)).localFracMetricDim = 2 := by
  let G := toeplitzGraph 4 ({1, 2, 3} : Set ℕ)
  have hconn : G.Connected := toeplitz12w_connected (by omega)
  have hdist : ∀ u v : Fin 4, G.dist u v = t12wDist 4 u v := toeplitz12w_dist_eq (by omega)
  let ζ : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hζ : G.IsLocalResolvingFun ζ := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun e ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.localResolvingCard_def]
    have h2 : (2 : ℝ) ≤ (G.localResolvingCard e.1 : ℝ) := by
      exact_mod_cast G.two_le_localResolvingCard (e := e)
    linarith
  have hub : G.localFracMetricDim ≤ 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hsum : ∑ _ : Fin 4, ((1 : ℝ) / 2) = 2 := by norm_num
    linarith
  let y : G.edgeSet → ℝ := fun _ ↦ (1 : ℝ) / 3
  have hrdeg_le : ∀ v : Fin 4, G.resolvingDegree v ≤ 3 := by
    intro v
    have hcard_eq : G.resolvingDegree v =
        (Finset.univ.filter fun e : G.edgeSet ↦
          e.1.lift ⟨fun a b ↦ decide (t12wDist 4 v a ≠ t12wDist 4 v b),
            fun a b ↦ by simp [ne_comm]⟩ = true).card := by
      rw [SimpleGraph.resolvingDegree_def]
      congr 1
      ext ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        simp [SimpleGraph.mem_resolvingEdgeFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          hconn.mem_localResolvingNeighborhood_iff_dist, hdist v a, hdist v b]
    rw [hcard_eq]
    have hdec : ∀ w : Fin 4,
        (Finset.univ.filter fun p : Sym2 (Fin 4) ↦
          p ∈ G.edgeFinset ∧
            p.lift ⟨fun a b ↦ decide (t12wDist 4 w a ≠ t12wDist 4 w b),
              fun a b ↦ by simp [ne_comm]⟩ = true).card ≤ 3 := by decide
    have hsub : (Finset.univ.filter fun e : G.edgeSet ↦
        e.1.lift ⟨fun a b ↦ decide (t12wDist 4 v a ≠ t12wDist 4 v b),
          fun a b ↦ by simp [ne_comm]⟩ = true).card ≤
        (Finset.univ.filter fun p : Sym2 (Fin 4) ↦
          p ∈ G.edgeFinset ∧
            p.lift ⟨fun a b ↦ decide (t12wDist 4 v a ≠ t12wDist 4 v b),
              fun a b ↦ by simp [ne_comm]⟩ = true).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨G.mem_edgeFinset.mpr e.2, he⟩
    exact hsub.trans (hdec v)
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.resolvingDegree_def]
    have hle : (G.resolvingDegree v : ℝ) ≤ 3 := by exact_mod_cast hrdeg_le v
    change (G.resolvingDegree v : ℝ) * ((1 : ℝ) / 3) ≤ 1
    linarith
  have hecard : 6 ≤ Fintype.card G.edgeSet := by
    have heq : G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [← Set.toFinset_card G.edgeSet]
      rfl
    have h6 : 6 ≤ G.edgeFinset.card := by decide
    exact h6.trans_eq heq
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlb
  have h6r : (6 : ℝ) ≤ (Fintype.card G.edgeSet : ℝ) := by exact_mod_cast hecard
  have hlb' : (6 : ℝ) * ((1 : ℝ) / 3) ≤ G.localFracMetricDim := by
    have hmul : (6 : ℝ) * ((1 : ℝ) / 3) ≤ (Fintype.card G.edgeSet : ℝ) * ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right h6r (by norm_num)
    exact hmul.trans hlb
  linarith

private lemma case2_mod0_dist_of_le {k : ℕ} {q x : Fin (4 * k)} (hq : 2 * k - 3 ≤ q.val)
    (hqx : q.val ≤ x.val) (hx : x.val ≤ 4 * k - 3) :
    t12wDist (4 * k) q x = (x.val - q.val + 1) / 2 := by
  rw [t12wDist_of_le hqx]
  exact min_eq_left (by omega)

private lemma case2_mod0_dist_of_ge {k : ℕ} {q x : Fin (4 * k)} (hq : q.val ≤ 2 * k)
    (hxq : x.val ≤ q.val) :
    t12wDist (4 * k) q x = (q.val - x.val + 1) / 2 := by
  rw [t12wDist_of_ge hxq]
  exact min_eq_left (by omega)

private lemma case2_mod0_step1_res_left {k : ℕ} {q x y : Fin (4 * k)}
    (h1 : x.val + 1 = y.val) (hy : y.val ≤ 4 * k - 3)
    (hql : 2 * k - 3 ≤ q.val) (hqx : q.val ≤ x.val) (hpar : (x.val - q.val) % 2 = 0) :
    t12wDist (4 * k) q x ≠ t12wDist (4 * k) q y := by
  rw [case2_mod0_dist_of_le hql hqx (by omega), case2_mod0_dist_of_le hql (by omega) hy]
  omega

private lemma case2_mod0_step1_res_right {k : ℕ} {q x y : Fin (4 * k)}
    (h1 : x.val + 1 = y.val) (hqh : q.val ≤ 2 * k)
    (hyq : y.val ≤ q.val) (hpar : (q.val - x.val) % 2 = 1) :
    t12wDist (4 * k) q x ≠ t12wDist (4 * k) q y := by
  rw [case2_mod0_dist_of_ge hqh (by omega), case2_mod0_dist_of_ge hqh hyq]
  omega

private lemma case2_mod0_step2_res {k : ℕ} {q x y : Fin (4 * k)}
    (h2 : x.val + 2 = y.val) (hy : y.val ≤ 4 * k - 3)
    (hql : 2 * k - 3 ≤ q.val) (hqh : q.val ≤ 2 * k) (hne : q.val ≠ x.val + 1) :
    t12wDist (4 * k) q x ≠ t12wDist (4 * k) q y := by
  rcases lt_trichotomy q.val (x.val + 1) with hlt | heq | hgt
  · rw [case2_mod0_dist_of_le hql (by omega) (by omega),
      case2_mod0_dist_of_le hql (by omega) hy]
    omega
  · exact absurd heq hne
  · rw [case2_mod0_dist_of_ge hqh (by omega), case2_mod0_dist_of_ge hqh (by omega)]
    omega

private lemma case2_mod0_resolve_step1 {k : ℕ} (hk : 2 ≤ k) {x y : Fin (4 * k)}
    (h1 : x.val + 1 = y.val) :
    ∃ a b : Fin (4 * k), a ≠ b ∧
      (2 * k - 3 ≤ a.val ∧ a.val ≤ 2 * k) ∧
      (2 * k - 3 ≤ b.val ∧ b.val ≤ 2 * k) ∧
      t12wDist (4 * k) a x ≠ t12wDist (4 * k) a y ∧
      t12wDist (4 * k) b x ≠ t12wDist (4 * k) b y := by
  let q0 : Fin (4 * k) := ⟨2 * k - 3, by omega⟩
  let q1 : Fin (4 * k) := ⟨2 * k - 2, by omega⟩
  let q2 : Fin (4 * k) := ⟨2 * k - 1, by omega⟩
  let q3 : Fin (4 * k) := ⟨2 * k, by omega⟩
  have hq0 : q0.val = 2 * k - 3 := rfl
  have hq1 : q1.val = 2 * k - 2 := rfl
  have hq2 : q2.val = 2 * k - 1 := rfl
  have hq3 : q3.val = 2 * k := rfl
  have hy := y.isLt
  by_cases hy_le : y.val ≤ 4 * k - 3
  · by_cases hlo : x.val ≤ 2 * k - 4
    · by_cases hp : (q0.val - x.val) % 2 = 1
      · refine ⟨q0, q2, Fin.ne_of_val_ne (by rw [hq0, hq2]; omega),
          by rw [hq0]; omega, by rw [hq2]; omega,
          case2_mod0_step1_res_right h1 (by rw [hq0]; omega) (by rw [hq0]; omega) hp,
          case2_mod0_step1_res_right h1 (by rw [hq2]; omega) (by rw [hq2]; omega)
            (by rw [hq0] at hp; rw [hq2]; omega)⟩
      · refine ⟨q1, q3, Fin.ne_of_val_ne (by rw [hq1, hq3]; omega),
          by rw [hq1]; omega, by rw [hq3]; omega,
          case2_mod0_step1_res_right h1 (by rw [hq1]; omega) (by rw [hq1]; omega)
            (by rw [hq0] at hp; rw [hq1]; omega),
          case2_mod0_step1_res_right h1 (by rw [hq3]) (by rw [hq3]; omega)
            (by rw [hq0] at hp; rw [hq3]; omega)⟩
    · by_cases hm0 : x.val = 2 * k - 3
      · refine ⟨q0, q1, Fin.ne_of_val_ne (by rw [hq0, hq1]; omega),
          by rw [hq0]; omega, by rw [hq1]; omega,
          case2_mod0_step1_res_left h1 hy_le (by rw [hq0]) (by rw [hq0]; omega)
            (by rw [hq0]; omega),
          case2_mod0_step1_res_right h1 (by rw [hq1]; omega) (by rw [hq1]; omega)
            (by rw [hq1]; omega)⟩
      · by_cases hm1 : x.val = 2 * k - 2
        · refine ⟨q1, q2, Fin.ne_of_val_ne (by rw [hq1, hq2]; omega),
            by rw [hq1]; omega, by rw [hq2]; omega,
            case2_mod0_step1_res_left h1 hy_le (by rw [hq1]; omega) (by rw [hq1]; omega)
              (by rw [hq1]; omega),
            case2_mod0_step1_res_right h1 (by rw [hq2]; omega) (by rw [hq2]; omega)
              (by rw [hq2]; omega)⟩
        · by_cases hm2 : x.val = 2 * k - 1
          · refine ⟨q2, q3, Fin.ne_of_val_ne (by rw [hq2, hq3]; omega),
              by rw [hq2]; omega, by rw [hq3]; omega,
              case2_mod0_step1_res_left h1 hy_le (by rw [hq2]; omega) (by rw [hq2]; omega)
                (by rw [hq2]; omega),
              case2_mod0_step1_res_right h1 (by rw [hq3]) (by rw [hq3]; omega)
                (by rw [hq3]; omega)⟩
          · by_cases hp : (x.val - q0.val) % 2 = 0
            · refine ⟨q0, q2, Fin.ne_of_val_ne (by rw [hq0, hq2]; omega),
                by rw [hq0]; omega, by rw [hq2]; omega,
                case2_mod0_step1_res_left h1 hy_le (by rw [hq0]) (by rw [hq0]; omega) hp,
                case2_mod0_step1_res_left h1 hy_le (by rw [hq2]; omega) (by rw [hq2]; omega)
                  (by rw [hq0] at hp; rw [hq2]; omega)⟩
            · refine ⟨q1, q3, Fin.ne_of_val_ne (by rw [hq1, hq3]; omega),
                by rw [hq1]; omega, by rw [hq3]; omega,
                case2_mod0_step1_res_left h1 hy_le (by rw [hq1]; omega) (by rw [hq1]; omega)
                  (by rw [hq0] at hp; rw [hq1]; omega),
                case2_mod0_step1_res_left h1 hy_le (by rw [hq3]; omega) (by rw [hq3]; omega)
                  (by rw [hq0] at hp; rw [hq3]; omega)⟩
  · rcases (by omega : y.val = 4 * k - 2 ∨ y.val = 4 * k - 1) with hy42 | hy41
    · refine ⟨q0, q2, Fin.ne_of_val_ne (by rw [hq0, hq2]; omega),
        by rw [hq0]; omega, by rw [hq2]; omega, ?_, ?_⟩
      · rw [t12wDist_of_le (by rw [hq0]; omega), t12wDist_of_le (by rw [hq0]; omega), hq0]; omega
      · rw [t12wDist_of_le (by rw [hq2]; omega), t12wDist_of_le (by rw [hq2]; omega), hq2]; omega
    · refine ⟨q0, q3, Fin.ne_of_val_ne (by rw [hq0, hq3]; omega),
        by rw [hq0]; omega, by rw [hq3]; omega, ?_, ?_⟩
      · rw [t12wDist_of_le (by rw [hq0]; omega), t12wDist_of_le (by rw [hq0]; omega), hq0]; omega
      · rw [t12wDist_of_le (by rw [hq3]; omega), t12wDist_of_le (by rw [hq3]; omega), hq3]; omega

private lemma case2_mod0_resolve_step2 {k : ℕ} (hk : 2 ≤ k) {x y : Fin (4 * k)}
    (h2 : x.val + 2 = y.val) :
    ∃ a b : Fin (4 * k), a ≠ b ∧
      (2 * k - 3 ≤ a.val ∧ a.val ≤ 2 * k) ∧
      (2 * k - 3 ≤ b.val ∧ b.val ≤ 2 * k) ∧
      t12wDist (4 * k) a x ≠ t12wDist (4 * k) a y ∧
      t12wDist (4 * k) b x ≠ t12wDist (4 * k) b y := by
  let q0 : Fin (4 * k) := ⟨2 * k - 3, by omega⟩
  let q1 : Fin (4 * k) := ⟨2 * k - 2, by omega⟩
  let q2 : Fin (4 * k) := ⟨2 * k - 1, by omega⟩
  let q3 : Fin (4 * k) := ⟨2 * k, by omega⟩
  have hq0 : q0.val = 2 * k - 3 := rfl
  have hq1 : q1.val = 2 * k - 2 := rfl
  have hq2 : q2.val = 2 * k - 1 := rfl
  have hq3 : q3.val = 2 * k := rfl
  have hy := y.isLt
  by_cases hy_le : y.val ≤ 4 * k - 3
  · by_cases hodd : x.val + 1 = 2 * k - 3 ∨ x.val + 1 = 2 * k - 1
    · refine ⟨q1, q3, Fin.ne_of_val_ne (by rw [hq1, hq3]; omega),
        by rw [hq1]; omega, by rw [hq3]; omega,
        case2_mod0_step2_res h2 hy_le (by rw [hq1]; omega) (by rw [hq1]; omega)
          (by rw [hq1]; omega),
        case2_mod0_step2_res h2 hy_le (by rw [hq3]; omega) (by rw [hq3])
          (by rw [hq3]; omega)⟩
    · refine ⟨q0, q2, Fin.ne_of_val_ne (by rw [hq0, hq2]; omega),
        by rw [hq0]; omega, by rw [hq2]; omega,
        case2_mod0_step2_res h2 hy_le (by rw [hq0]) (by rw [hq0]; omega)
          (by rw [hq0]; omega),
        case2_mod0_step2_res h2 hy_le (by rw [hq2]; omega) (by rw [hq2]; omega)
          (by rw [hq2]; omega)⟩
  · rcases (by omega : y.val = 4 * k - 2 ∨ y.val = 4 * k - 1) with hy42 | hy41
    · refine ⟨q0, q1, Fin.ne_of_val_ne (by rw [hq0, hq1]; omega),
        by rw [hq0]; omega, by rw [hq1]; omega, ?_, ?_⟩
      · rw [t12wDist_of_le (by rw [hq0]; omega), t12wDist_of_le (by rw [hq0]; omega), hq0]; omega
      · rw [t12wDist_of_le (by rw [hq1]; omega), t12wDist_of_le (by rw [hq1]; omega), hq1]; omega
    · refine ⟨q2, q3, Fin.ne_of_val_ne (by rw [hq2, hq3]; omega),
        by rw [hq2]; omega, by rw [hq3]; omega, ?_, ?_⟩
      · rw [t12wDist_of_le (by rw [hq2]; omega), t12wDist_of_le (by rw [hq2]; omega), hq2]; omega
      · rw [t12wDist_of_le (by rw [hq3]; omega), t12wDist_of_le (by rw [hq3]; omega), hq3]; omega

private lemma case2_mod0_resolve_two {k : ℕ} (hk : 2 ≤ k) {u v : Fin (4 * k)}
    (huv : (toeplitzGraph (4 * k) ({1, 2, 4 * k - 1} : Set ℕ)).Adj u v) :
    ∃ a b : Fin (4 * k), a ≠ b ∧
      (2 * k - 3 ≤ a.val ∧ a.val ≤ 2 * k) ∧
      (2 * k - 3 ≤ b.val ∧ b.val ≤ 2 * k) ∧
      t12wDist (4 * k) a u ≠ t12wDist (4 * k) a v ∧
      t12wDist (4 * k) b u ≠ t12wDist (4 * k) b v := by
  suffices h : ∀ x y : Fin (4 * k),
      (toeplitzGraph (4 * k) ({1, 2, 4 * k - 1} : Set ℕ)).Adj x y → x.val < y.val →
      ∃ a b : Fin (4 * k), a ≠ b ∧
        (2 * k - 3 ≤ a.val ∧ a.val ≤ 2 * k) ∧
        (2 * k - 3 ≤ b.val ∧ b.val ≤ 2 * k) ∧
        t12wDist (4 * k) a x ≠ t12wDist (4 * k) a y ∧
        t12wDist (4 * k) b x ≠ t12wDist (4 * k) b y by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hxy | hyx
    · exact h u v huv hxy
    · obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := h v u huv.symm hyx
      exact ⟨a, b, hab, ha, hb, h1.symm, h2.symm⟩
  intro x y hxy hlt
  rcases toeplitz12w_adj_cases hxy with (h1 | h1) | (h2 | h2) | (⟨hx0, hyw⟩ | ⟨hy0, hxw⟩)
  · exact case2_mod0_resolve_step1 hk h1
  · omega
  · exact case2_mod0_resolve_step2 hk h2
  · omega
  · let q0 : Fin (4 * k) := ⟨2 * k - 3, by omega⟩
    let q1 : Fin (4 * k) := ⟨2 * k - 2, by omega⟩
    have hq0 : q0.val = 2 * k - 3 := rfl
    have hq1 : q1.val = 2 * k - 2 := rfl
    refine ⟨q0, q1, Fin.ne_of_val_ne (by rw [hq0, hq1]; omega),
      by rw [hq0]; omega, by rw [hq1]; omega, ?_, ?_⟩
    · rw [t12wDist_of_ge (by rw [hq0]; omega), t12wDist_of_le (by rw [hq0]; omega), hq0]; omega
    · rw [t12wDist_of_ge (by rw [hq1]; omega), t12wDist_of_le (by rw [hq1]; omega), hq1]; omega
  · omega

/-- **Theorem 3, Case 2 (`w % 4 = 0`, `8 ≤ w`)**:
`w / (w - 2) ≤ ldim_f(T_w⟨1, 2, w - 1⟩) ≤ 2`. -/
theorem theorem3_case2_mod0 {w : ℕ} (hw8 : 8 ≤ w) (hmod : w % 4 = 0) :
    (w : ℝ) / ((w - 2 : ℕ) : ℝ) ≤ (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ≤ 2 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk2 : 2 ≤ k := by omega
  clear hw8
  let G := toeplitzGraph (4 * k) ({1, 2, 4 * k - 1} : Set ℕ)
  have hconn : G.Connected := toeplitz12w_connected (by omega)
  have hdist : ∀ u v : Fin (4 * k), G.dist u v = t12wDist (4 * k) u v :=
    toeplitz12w_dist_eq (by omega)
  have hlb_tri : (3 : ℝ) / 2 ≤ G.localFracMetricDim :=
    toeplitz12w_localFracMetricDim_ge_three_half (by omega)
  have hden_pos : (0 : ℝ) < ((4 * k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k - 2)
  have hratio : ((4 * k : ℕ) : ℝ) / ((4 * k - 2 : ℕ) : ℝ) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hnat : (2 : ℝ) * ((4 * k : ℕ) : ℝ) ≤ 3 * ((4 * k - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (4 * k) ≤ 3 * (4 * k - 2))
    linarith
  have hlb : ((4 * k : ℕ) : ℝ) / ((4 * k - 2 : ℕ) : ℝ) ≤ G.localFracMetricDim :=
    hratio.trans hlb_tri
  let ζ : Fin (4 * k) → ℝ :=
    fun x ↦ if 2 * k - 3 ≤ x.val ∧ x.val ≤ 2 * k then (1 : ℝ) / 2 else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ by dsimp [ζ]; split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
    obtain ⟨a, b, hab, ha, hb, hda, hdb⟩ := case2_mod0_resolve_two hk2 huv
    have hmem_a : a ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk,
        hconn.mem_localResolvingNeighborhood_iff_dist, hdist a u, hdist a v]
      exact hda
    have hmem_b : b ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk,
        hconn.mem_localResolvingNeighborhood_iff_dist, hdist b u, hdist b v]
      exact hdb
    have hsub : ({a, b} : Finset (Fin (4 * k))) ⊆ G.localResolvingFinset s(u, v) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_ab : (1 : ℝ) ≤ ∑ x ∈ ({a, b} : Finset (Fin (4 * k))), ζ x := by
      rw [Finset.sum_pair hab]
      dsimp [ζ]
      simp [ha, hb]
      norm_num
    exact hsum_ab.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
      dsimp [ζ]; split_ifs <;> norm_num)
  have hQ_card : (Finset.univ.filter fun x : Fin (4 * k) ↦
      2 * k - 3 ≤ x.val ∧ x.val ≤ 2 * k).card = 4 := by
    let Q : Finset (Fin (4 * k)) :=
      {⟨2 * k - 3, by omega⟩, ⟨2 * k - 2, by omega⟩,
       ⟨2 * k - 1, by omega⟩, ⟨2 * k, by omega⟩}
    have hfilter_eq : (Finset.univ.filter fun x : Fin (4 * k) ↦
        2 * k - 3 ≤ x.val ∧ x.val ≤ 2 * k) = Q := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Q]
      omega
    rw [hfilter_eq]
    dsimp [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
  have hsum_ζ : ∑ x : Fin (4 * k), ζ x = 2 := by
    have hfilt : ∑ x : Fin (4 * k), ζ x =
        ∑ _ ∈ Finset.univ.filter (fun x : Fin (4 * k) ↦
          2 * k - 3 ≤ x.val ∧ x.val ≤ 2 * k), ((1 : ℝ) / 2) := by
      dsimp [ζ]
      rw [← Finset.sum_filter]
    rw [hfilt, Finset.sum_const, hQ_card, nsmul_eq_mul]
    norm_num
  have hub : G.localFracMetricDim ≤ 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    linarith
  exact ⟨hlb, hub⟩

private lemma card_filter_two_Ico_le {n q a1 b1 a2 b2 : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hcover : ∀ j : Fin n, p j → (a1 ≤ j.val ∧ j.val < b1) ∨ (a2 ≤ j.val ∧ j.val < b2))
    (hcard : (b1 - a1) + (b2 - a2) ≤ q) :
    (Finset.univ.filter p).card ≤ q := by
  have himg : (Finset.univ.filter p).image Fin.val ⊆ Finset.Ico a1 b1 ∪ Finset.Ico a2 b2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_union, Finset.mem_Ico]
    exact hcover j hj
  calc
    (Finset.univ.filter p).card = ((Finset.univ.filter p).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico a1 b1 ∪ Finset.Ico a2 b2).card := Finset.card_le_card himg
    _ ≤ (Finset.Ico a1 b1).card + (Finset.Ico a2 b2).card := Finset.card_union_le _ _
    _ = (b1 - a1) + (b2 - a2) := by simp [Nat.card_Ico]
    _ ≤ q := hcard

private lemma case3_mod1_eq_count_le {q : ℕ} (hq : 1 ≤ q) {u v : Fin (4 * q + 1)}
    (huv : (toeplitzGraph (4 * q + 1) ({1, 2, 4 * q} : Set ℕ)).Adj u v) :
    (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
      t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ u =
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ v).card ≤ q := by
  suffices h : ∀ x y : Fin (4 * q + 1),
      (toeplitzGraph (4 * q + 1) ({1, 2, 4 * q} : Set ℕ)).Adj x y → x.val < y.val →
      (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y).card ≤ q by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hxy | hyx
    · exact h u v huv hxy
    · refine (h v u huv.symm hyx).trans_eq' ?_
      congr 1; ext j; simp [eq_comm]
  intro x y hxy hlt
  have hx := x.isLt
  have hy := y.isLt
  rcases toeplitz12w_adj_cases hxy with (h1 | h1) | (h2 | h2) | (⟨hx0, hyw⟩ | ⟨hy0, hxw⟩)
  · by_cases hx_even : x.val % 2 = 0
    · set m := x.val / 2
      have hsub : ∀ j : Fin (2 * q + 1),
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
            t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y →
          (m + 1 ≤ j.val ∧ j.val ≤ m + q) ∨ j.val + q + 1 ≤ m := by
        intro j hdist
        rcases le_or_gt j.val m with hjm | hmj
        · rw [t12wDist_of_le (by dsimp; omega), t12wDist_of_le (by dsimp; omega)] at hdist
          dsimp at hdist; omega
        · rw [t12wDist_of_ge (by dsimp; omega), t12wDist_of_ge (by dsimp; omega)] at hdist
          dsimp at hdist; omega
      refine card_filter_two_Ico_le (a1 := 0) (b1 := m - q) (a2 := m + 1)
          (b2 := min (m + q + 1) (2 * q + 1)) (fun j hj ↦ ?_) (by omega)
      have hj' := hsub j hj
      have hj_lt := j.isLt
      omega
    · set m := x.val / 2
      have hsub : ∀ j : Fin (2 * q + 1),
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
            t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y →
          (m + 1 ≤ j.val + q ∧ j.val ≤ m) ∨ m + q + 2 ≤ j.val := by
        intro j hdist
        rcases le_or_gt j.val m with hjm | hmj
        · rw [t12wDist_of_le (by dsimp; omega), t12wDist_of_le (by dsimp; omega)] at hdist
          dsimp at hdist; omega
        · rw [t12wDist_of_ge (by dsimp; omega), t12wDist_of_ge (by dsimp; omega)] at hdist
          dsimp at hdist; omega
      refine card_filter_two_Ico_le (a1 := m + 1 - q) (b1 := m + 1) (a2 := m + q + 2)
          (b2 := 2 * q + 1) (fun j hj ↦ ?_) (by omega)
      have hj' := hsub j hj
      have hj_lt := j.isLt
      omega
  · omega
  · have huniq : ∀ j : Fin (2 * q + 1),
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y →
        (x.val % 2 = 0 ∧ (q ≤ x.val / 2 ∧ j.val = x.val / 2 - q ∨
          x.val / 2 < q ∧ j.val = x.val / 2 + q + 1)) ∨
        (x.val % 2 = 1 ∧ 2 * j.val = x.val + 1) := by
      intro j hdj
      rcases lt_trichotomy (2 * j.val) (x.val + 1) with hltj | heqj | hgtj
      · rw [t12wDist_of_le (by dsimp; omega), t12wDist_of_le (by dsimp; omega)] at hdj
        dsimp at hdj; omega
      · exact Or.inr ⟨by omega, heqj⟩
      · rw [t12wDist_of_ge (by dsimp; omega), t12wDist_of_ge (by dsimp; omega)] at hdj
        dsimp at hdj; omega
    have hcard1 : (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      rcases huniq j₁ hj₁ with ⟨hx0, hu1⟩ | ⟨hx1, hu1⟩ <;>
        rcases huniq j₂ hj₂ with ⟨hx0', hu2⟩ | ⟨hx1', hu2⟩ <;>
        exact Fin.ext (by omega)
    exact hcard1.trans hq
  · omega
  · have huniq : ∀ j : Fin (2 * q + 1),
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y →
        j.val = q := by
      intro j hdj
      rw [t12wDist_of_ge (by dsimp; omega), t12wDist_of_le (by dsimp; omega)] at hdj
      dsimp at hdj; omega
    have hcard1 : (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ x =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext ((huniq j₁ hj₁).trans (huniq j₂ hj₂).symm)
    exact hcard1.trans hq
  · omega

/-- **Theorem 3, Case 3 (`w % 4 = 1`, `5 ≤ w`)**:
`w / (w - 1) ≤ ldim_f(T_w⟨1, 2, w - 1⟩) ≤ 2 * w / (w + 1)`. -/
theorem theorem3_case3_mod1 {w : ℕ} (hw5 : 5 ≤ w) (hmod : w % 4 = 1) :
    (w : ℝ) / ((w - 1 : ℕ) : ℝ) ≤ (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ≤
        2 * (w : ℝ) / ((w + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, w = 4 * q + 1 := ⟨w / 4, by omega⟩
  have hq1 : 1 ≤ q := by omega
  clear hw5 hmod
  let G := toeplitzGraph (4 * q + 1) ({1, 2, 4 * q + 1 - 1} : Set ℕ)
  have hconn : G.Connected := toeplitz12w_connected (by omega)
  have hdist : ∀ u v : Fin (4 * q + 1), G.dist u v = t12wDist (4 * q + 1) u v :=
    toeplitz12w_dist_eq (by omega)
  have hlb_tri : (3 : ℝ) / 2 ≤ G.localFracMetricDim :=
    toeplitz12w_localFracMetricDim_ge_three_half (by omega)
  have hden_pos : (0 : ℝ) < ((4 * q + 1 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 4 * q + 1 - 1)
  have hratio : ((4 * q + 1 : ℕ) : ℝ) / ((4 * q + 1 - 1 : ℕ) : ℝ) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hnat : (2 : ℝ) * ((4 * q + 1 : ℕ) : ℝ) ≤ 3 * ((4 * q + 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (4 * q + 1) ≤ 3 * (4 * q + 1 - 1))
    linarith
  have hlb : ((4 * q + 1 : ℕ) : ℝ) / ((4 * q + 1 - 1 : ℕ) : ℝ) ≤ G.localFracMetricDim :=
    hratio.trans hlb_tri
  let ζ : Fin (4 * q + 1) → ℝ :=
    fun x ↦ if x.val % 2 = 0 then (1 : ℝ) / ((q + 1 : ℕ) : ℝ) else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp [ζ]
      split_ifs
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one (by exact_mod_cast (by omega : 0 < q + 1))]
        exact_mod_cast (by omega : 1 ≤ q + 1)
      · exact ⟨le_rfl, zero_le_one⟩
    · have huv' : (toeplitzGraph (4 * q + 1) ({1, 2, 4 * q} : Set ℕ)).Adj u v := by
        simpa [G] using huv
      have hle_q := case3_mod1_eq_count_le hq1 huv'
      let S_eq := Finset.univ.filter fun j : Fin (2 * q + 1) ↦
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ u =
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ v
      let S_ne := Finset.univ.filter fun j : Fin (2 * q + 1) ↦
        t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ u ≠
          t12wDist (4 * q + 1) ⟨2 * j.val, by omega⟩ v
      have hunion : S_eq ∪ S_ne = Finset.univ := by
        ext j
        simp only [S_eq, S_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      have hdisj : Disjoint S_eq S_ne := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [S_eq, S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
      have hpart : S_eq.card + S_ne.card = 2 * q + 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hcard_ne : q + 1 ≤ S_ne.card := by
        have hS_eq_card : S_eq.card ≤ q := hle_q
        omega
      let S_img : Finset (Fin (4 * q + 1)) :=
        S_ne.image fun j ↦ ⟨2 * j.val, by omega⟩
      have hinj_img : Function.Injective (fun j : Fin (2 * q + 1) ↦
          (⟨2 * j.val, by omega⟩ : Fin (4 * q + 1))) := fun j₁ j₂ h ↦
        Fin.ext (by simpa [Fin.ext_iff] using h)
      have himg_card : q + 1 ≤ S_img.card := by
        rw [Finset.card_image_of_injective _ hinj_img]
        exact hcard_ne
      have hsub_R : S_img ⊆ G.localResolvingFinset s(u, v) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          hconn.mem_localResolvingNeighborhood_iff_dist, hdist _ u, hdist _ v]
        exact hj
      have hval_img : ∀ x ∈ S_img, ζ x = (1 : ℝ) / ((q + 1 : ℕ) : ℝ) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        dsimp [ζ]; simp
      have hsum_img : (1 : ℝ) ≤ ∑ x ∈ S_img, ζ x := by
        rw [Finset.sum_congr rfl hval_img, Finset.sum_const, nsmul_eq_mul]
        have hcard_r : ((q + 1 : ℕ) : ℝ) ≤ (S_img.card : ℝ) := by exact_mod_cast himg_card
        have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q + 1)
        rw [mul_one_div, le_div_iff₀ hq_pos]
        linarith
      exact hsum_img.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_R fun x _ _ ↦ by
        dsimp [ζ]; split_ifs <;> positivity)
  have hsum_ζ : ∑ x : Fin (4 * q + 1), ζ x =
      ((2 * q + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
    let E_even : Finset (Fin (4 * q + 1)) :=
      Finset.univ.filter fun x : Fin (4 * q + 1) ↦ x.val % 2 = 0
    have hE_card : E_even.card = 2 * q + 1 := by
      have hbij : E_even = (Finset.univ : Finset (Fin (2 * q + 1))).image
          fun j ↦ ⟨2 * j.val, by omega⟩ := by
        ext x
        simp only [E_even, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff]
        constructor
        · intro hmod; refine ⟨⟨x.val / 2, by omega⟩, ?_⟩; dsimp; omega
        · rintro ⟨j, hj⟩; omega
      rw [hbij, Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro j₁ j₂ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
    have hfilt : ∑ x : Fin (4 * q + 1), ζ x =
        ∑ _ ∈ E_even, ((1 : ℝ) / ((q + 1 : ℕ) : ℝ)) := by
      dsimp [ζ, E_even]
      rw [← Finset.sum_filter]
    rw [hfilt, Finset.sum_const, hE_card, nsmul_eq_mul, mul_one_div]
  have hrat : ((2 * q + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) ≤
      2 * ((4 * q + 1 : ℕ) : ℝ) / ((4 * q + 1 + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < q + 1))
      (by exact_mod_cast (by omega : 0 < 4 * q + 1 + 1))]
    push_cast
    have hdiff : 2 * (4 * (q : ℝ) + 1) * ((q : ℝ) + 1) -
        (2 * (q : ℝ) + 1) * (4 * (q : ℝ) + 1 + 1) = 2 * (q : ℝ) := by ring
    linarith [(by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]
  have hub : G.localFracMetricDim ≤ 2 * ((4 * q + 1 : ℕ) : ℝ) / ((4 * q + 1 + 1 : ℕ) : ℝ) :=
    (G.localFracMetricDim_le_of_isLocalResolvingFun hζ).trans (hsum_ζ ▸ hrat)
  exact ⟨hlb, hub⟩

/-- **Theorem 3, Case 4 (`w % 4 = 2`, `2 ≤ w`)**:
`1 ≤ ldim_f(T_w⟨1, 2, w - 1⟩) ≤ 2`. -/
theorem theorem3_case4_mod2 {w : ℕ} (hw2 : 2 ≤ w) (hmod : w % 4 = 2) :
    (1 : ℝ) ≤ (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ≤ 2 := by
  by_cases hw_eq2 : w = 2
  · subst hw_eq2
    let G := toeplitzGraph 2 ({1, 2, 1} : Set ℕ)
    have hadj01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
    have hlb : (1 : ℝ) ≤ G.localFracMetricDim :=
      G.one_le_localFracMetricDim_of_exists_adj ⟨_, _, hadj01⟩
    have hub : G.localFracMetricDim ≤ 2 := by simpa using G.localFracMetricDim_le_card
    exact ⟨hlb, hub⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, w = 4 * q + 2 := ⟨w / 4, by omega⟩
    have hq1 : 1 ≤ q := by omega
    clear hw2 hmod hw_eq2
    let G := toeplitzGraph (4 * q + 2) ({1, 2, 4 * q + 2 - 1} : Set ℕ)
    have hadj01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
    have hlb : (1 : ℝ) ≤ G.localFracMetricDim :=
      G.one_le_localFracMetricDim_of_exists_adj ⟨_, _, hadj01⟩
    have hconn : G.Connected := toeplitz12w_connected (by omega)
    have hdist : ∀ u v : Fin (4 * q + 2), G.dist u v = t12wDist (4 * q + 2) u v :=
      toeplitz12w_dist_eq (by omega)
    let a : Fin (4 * q + 2) := ⟨2 * q - 1, by omega⟩
    let b : Fin (4 * q + 2) := ⟨2 * q, by omega⟩
    have ha_val : a.val = 2 * q - 1 := rfl
    have hb_val : b.val = 2 * q := rfl
    have ha_dist : ∀ y : Fin (4 * q + 2),
        t12wDist (4 * q + 2) a y = (Int.natAbs ((a.val : ℤ) - (y.val : ℤ)) + 1) / 2 := by
      intro y
      rw [← nat_dist_eq_natAbs]
      have hy := y.isLt
      rcases le_total a.val y.val with h | h
      · rw [t12wDist_of_le h, Nat.dist_eq_sub_of_le h]
        rw [ha_val]; exact min_eq_left (by omega)
      · rw [t12wDist_of_ge h, Nat.dist_comm, Nat.dist_eq_sub_of_le h]
        rw [ha_val]; exact min_eq_left (by omega)
    have hb_dist : ∀ y : Fin (4 * q + 2),
        t12wDist (4 * q + 2) b y = (Int.natAbs ((b.val : ℤ) - (y.val : ℤ)) + 1) / 2 := by
      intro y
      rw [← nat_dist_eq_natAbs]
      refine t12wDist_eq_dist_half ?_
      rw [nat_dist_eq_natAbs, hb_val]
      have := y.isLt; omega
    have hgen : G.IsLocalMetricGenerator ({a, b} : Set (Fin (4 * q + 2))) := by
      rw [hconn.isLocalMetricGenerator_iff_dist]
      intro u v huv
      by_contra hnot
      push Not at hnot
      have hda := hnot a (by simp)
      have hdb := hnot b (by simp)
      rw [hdist a u, hdist a v, ha_dist u, ha_dist v, ha_val] at hda
      rw [hdist b u, hdist b v, hb_dist u, hb_dist v, hb_val] at hdb
      have hu := u.isLt
      have hv := v.isLt
      have huv' : (toeplitzGraph (4 * q + 2) ({1, 2, 4 * q + 2 - 1} : Set ℕ)).Adj u v := huv
      rcases toeplitz12w_adj_cases huv' with (h1 | h1) | (h2 | h2) | (⟨hu0, hvw⟩ | ⟨hv0, huw⟩) <;>
        omega
    exact ⟨hlb, localFracMetricDim_le_two_of_pair_generator hgen⟩

/-- **Theorem 3, Case 5 (`w = 3`)**: `T_3⟨1, 2, 2⟩ ≅ K_3` has `ldim_f(T_3⟨1, 2, 2⟩) = 3 / 2`. -/
theorem theorem3_case5_three :
    (toeplitzGraph 3 ({1, 2, 2} : Set ℕ)).localFracMetricDim = 3 / 2 := by
  let G := toeplitzGraph 3 ({1, 2, 2} : Set ℕ)
  have hlb : (3 : ℝ) / 2 ≤ G.localFracMetricDim :=
    toeplitz12w_localFracMetricDim_ge_three_half (by omega)
  let ζ : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hζ : G.IsLocalResolvingFun ζ := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun e ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.localResolvingCard_def]
    have h2 : (2 : ℝ) ≤ (G.localResolvingCard e.1 : ℝ) := by
      exact_mod_cast G.two_le_localResolvingCard (e := e)
    linarith
  have hub : G.localFracMetricDim ≤ 3 / 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hsum : ∑ _ : Fin 3, ((1 : ℝ) / 2) = 3 / 2 := by norm_num
    linarith
  exact le_antisymm hub hlb

/-- **Theorem 3, Case 5 repaired (`w % 4 = 3`, `7 ≤ w`)**: for all `w ≡ 3 (mod 4)` with
`7 ≤ w`, the exact local fractional metric dimension is `2` (refuting the paper's `4w / (3w - 5)`
upper bound, which is strictly less than `2` for `w ≥ 7`). -/
theorem theorem3_case5_mod3_ge7 {w : ℕ} (hw7 : 7 ≤ w) (hmod : w % 4 = 3) :
    (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim = 2 := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, w = 4 * q + 3 := ⟨w / 4, by omega⟩
  have hq1 : 1 ≤ q := by omega
  clear hw7 hmod
  let G := toeplitzGraph (4 * q + 3) ({1, 2, 4 * q + 3 - 1} : Set ℕ)
  have hconn : G.Connected := toeplitz12w_connected (by omega)
  have hdist : ∀ u v : Fin (4 * q + 3), G.dist u v = t12wDist (4 * q + 3) u v :=
    toeplitz12w_dist_eq (by omega)
  let a : Fin (4 * q + 3) := ⟨2 * q, by omega⟩
  let b : Fin (4 * q + 3) := ⟨2 * q + 1, by omega⟩
  have ha_val : a.val = 2 * q := rfl
  have hb_val : b.val = 2 * q + 1 := rfl
  have ha_dist : ∀ y : Fin (4 * q + 3),
      t12wDist (4 * q + 3) a y = (Int.natAbs ((a.val : ℤ) - (y.val : ℤ)) + 1) / 2 := by
    intro y
    rw [← nat_dist_eq_natAbs]
    have hy := y.isLt
    rcases le_total a.val y.val with h | h
    · rw [t12wDist_of_le h, Nat.dist_eq_sub_of_le h, ha_val]
      exact min_eq_left (by omega)
    · rw [t12wDist_of_ge h, Nat.dist_comm, Nat.dist_eq_sub_of_le h, ha_val]
      exact min_eq_left (by omega)
  have hb_dist : ∀ y : Fin (4 * q + 3),
      t12wDist (4 * q + 3) b y = (Int.natAbs ((b.val : ℤ) - (y.val : ℤ)) + 1) / 2 := by
    intro y
    rw [← nat_dist_eq_natAbs]
    refine t12wDist_eq_dist_half ?_
    rw [nat_dist_eq_natAbs, hb_val]
    have := y.isLt; omega
  have hgen : G.IsLocalMetricGenerator ({a, b} : Set (Fin (4 * q + 3))) := by
    rw [hconn.isLocalMetricGenerator_iff_dist]
    intro u v huv
    by_contra hnot
    push Not at hnot
    have hda := hnot a (by simp)
    have hdb := hnot b (by simp)
    rw [hdist a u, hdist a v, ha_dist u, ha_dist v, ha_val] at hda
    rw [hdist b u, hdist b v, hb_dist u, hb_dist v, hb_val] at hdb
    have hu := u.isLt
    have hv := v.isLt
    have huv' : (toeplitzGraph (4 * q + 3) ({1, 2, 4 * q + 3 - 1} : Set ℕ)).Adj u v := huv
    rcases toeplitz12w_adj_cases huv' with (h1 | h1) | (h2 | h2) | (⟨hu0, hvw⟩ | ⟨hv0, huw⟩) <;>
      omega
  have hub : G.localFracMetricDim ≤ 2 := localFracMetricDim_le_two_of_pair_generator hgen
  -- Lower bound `2 ≤ ldim_f`: dual placing `1/2` on `{(0,1), (1,2), (2q+2,2q+3), (2q+3,2q+4)}`.
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let v0 : Fin (4 * q + 3) := ⟨0, by omega⟩
  let v1 : Fin (4 * q + 3) := ⟨1, by omega⟩
  let v2 : Fin (4 * q + 3) := ⟨2, by omega⟩
  let m0 : Fin (4 * q + 3) := ⟨2 * q + 2, by omega⟩
  let m1 : Fin (4 * q + 3) := ⟨2 * q + 3, by omega⟩
  let m2 : Fin (4 * q + 3) := ⟨2 * q + 4, by omega⟩
  have hv0 : v0.val = 0 := rfl
  have hv1 : v1.val = 1 := rfl
  have hv2 : v2.val = 2 := rfl
  have hm0 : m0.val = 2 * q + 2 := rfl
  have hm1 : m1.val = 2 * q + 3 := rfl
  have hm2 : m2.val = 2 * q + 4 := rfl
  have he01 : G.Adj v0 v1 := toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  have he12 : G.Adj v1 v2 := toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  have hm01 : G.Adj m0 m1 := toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  have hm12 : G.Adj m1 m2 := toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl
  let e1 : G.edgeSet := ⟨s(v0, v1), he01⟩
  let e2 : G.edgeSet := ⟨s(v1, v2), he12⟩
  let e3 : G.edgeSet := ⟨s(m0, m1), hm01⟩
  let e4 : G.edgeSet := ⟨s(m1, m2), hm12⟩
  have hne_pair : ∀ x₁ x₂ y₁ y₂ : Fin (4 * q + 3),
      x₁.val ≠ y₁.val → x₁.val ≠ y₂.val →
      ∀ (hx : G.Adj x₁ x₂) (hy : G.Adj y₁ y₂),
        (⟨s(x₁, x₂), hx⟩ : G.edgeSet) ≠ ⟨s(y₁, y₂), hy⟩ := by
    intro x₁ x₂ y₁ y₂ h1 h2 hx hy h
    have hval : s(x₁, x₂) = s(y₁, y₂) := congrArg Subtype.val h
    have hmem : x₁ ∈ s(y₁, y₂) := hval ▸ Sym2.mem_mk_left x₁ x₂
    simp only [Sym2.mem_iff, Fin.ext_iff] at hmem
    rcases hmem with hh | hh <;> [exact h1 hh; exact h2 hh]
  have h12 : e1 ≠ e2 := hne_pair v0 v1 v1 v2 (by rw [hv0, hv1]; omega)
    (by rw [hv0, hv2]; omega) he01 he12
  have h13 : e1 ≠ e3 := hne_pair v0 v1 m0 m1 (by rw [hv0, hm0]; omega)
    (by rw [hv0, hm1]; omega) he01 hm01
  have h14 : e1 ≠ e4 := hne_pair v0 v1 m1 m2 (by rw [hv0, hm1]; omega)
    (by rw [hv0, hm2]; omega) he01 hm12
  have h23 : e2 ≠ e3 := hne_pair v1 v2 m0 m1 (by rw [hv1, hm0]; omega)
    (by rw [hv1, hm1]; omega) he12 hm01
  have h24 : e2 ≠ e4 := hne_pair v1 v2 m1 m2 (by rw [hv1, hm1]; omega)
    (by rw [hv1, hm2]; omega) he12 hm12
  have h34 : e3 ≠ e4 := hne_pair m0 m1 m1 m2 (by rw [hm0, hm1]; omega)
    (by rw [hm0, hm2]; omega) hm01 hm12
  let E4 : Finset G.edgeSet := {e1, e2, e3, e4}
  have hE4_card : E4.card = 4 := by
    dsimp [E4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h34
    · simp [h23, h24]
    · simp [h12, h13, h14]
  let y : G.edgeSet → ℝ := fun e ↦ if e ∈ E4 then (1 : ℝ) / 2 else 0
  have hy_nonneg : ∀ e : G.edgeSet, 0 ≤ y e := fun e ↦ by dsimp [y]; split_ifs <;> norm_num
  have hleft_only : ∀ v : Fin (4 * q + 3),
      t12wDist (4 * q + 3) v v0 ≠ t12wDist (4 * q + 3) v v1 →
      t12wDist (4 * q + 3) v v1 ≠ t12wDist (4 * q + 3) v v2 →
      v.val = 1 := by
    intro v hd01 hd12
    have hv := v.isLt
    by_contra hv1_ne
    rcases (by omega : v.val = 0 ∨ v.val = 2 ∨ 3 ≤ v.val) with hv0_eq | hv2_eq | hv3_ge
    · apply hd12
      rw [t12wDist_of_le (by rw [hv1]; omega), t12wDist_of_le (by rw [hv2]; omega), hv1, hv2]
      omega
    · apply hd01
      rw [t12wDist_of_ge (by rw [hv0]; omega), t12wDist_of_ge (by rw [hv1]; omega), hv0, hv1]
      omega
    · rw [t12wDist_of_ge (by rw [hv0]; omega)] at hd01
      rw [t12wDist_of_ge (by rw [hv1]; omega)] at hd01 hd12
      rw [t12wDist_of_ge (by rw [hv2]; omega)] at hd12
      rw [hv0, hv1] at hd01
      rw [hv1, hv2] at hd12
      omega
  have hright_only : ∀ v : Fin (4 * q + 3),
      t12wDist (4 * q + 3) v m0 ≠ t12wDist (4 * q + 3) v m1 →
      t12wDist (4 * q + 3) v m1 ≠ t12wDist (4 * q + 3) v m2 →
      v.val = 2 * q + 3 := by
    intro v hd01 hd12
    have hv := v.isLt
    by_contra hvm1_ne
    rcases (by omega : v.val ≤ 2 * q + 1 ∨ v.val = 2 * q + 2 ∨ v.val = 2 * q + 4 ∨
        2 * q + 5 ≤ v.val) with hvlo | hvm0 | hvm2 | hvhi
    · rw [t12wDist_of_le (by rw [hm0]; omega)] at hd01
      rw [t12wDist_of_le (by rw [hm1]; omega)] at hd01 hd12
      rw [t12wDist_of_le (by rw [hm2]; omega)] at hd12
      rw [hm0, hm1] at hd01
      rw [hm1, hm2] at hd12
      omega
    · apply hd12
      rw [t12wDist_of_le (by rw [hm1]; omega), t12wDist_of_le (by rw [hm2]; omega), hm1, hm2]
      omega
    · apply hd01
      rw [t12wDist_of_ge (by rw [hm0]; omega), t12wDist_of_ge (by rw [hm1]; omega), hm0, hm1]
      omega
    · rw [t12wDist_of_ge (by rw [hm0]; omega)] at hd01
      rw [t12wDist_of_ge (by rw [hm1]; omega)] at hd01 hd12
      rw [t12wDist_of_ge (by rw [hm2]; omega)] at hd12
      rw [hm0, hm1] at hd01
      rw [hm1, hm2] at hd12
      omega
  have hv1_right : t12wDist (4 * q + 3) v1 m0 = t12wDist (4 * q + 3) v1 m1 ∧
      t12wDist (4 * q + 3) v1 m1 = t12wDist (4 * q + 3) v1 m2 := by
    rw [t12wDist_of_le (by rw [hv1, hm0]; omega),
      t12wDist_of_le (by rw [hv1, hm1]; omega),
      t12wDist_of_le (by rw [hv1, hm2]; omega), hv1, hm0, hm1, hm2]
    omega
  have hm1_left : t12wDist (4 * q + 3) m1 v0 = t12wDist (4 * q + 3) m1 v1 ∧
      t12wDist (4 * q + 3) m1 v1 = t12wDist (4 * q + 3) m1 v2 := by
    rw [t12wDist_of_ge (by rw [hv0, hm1]; omega),
      t12wDist_of_ge (by rw [hv1, hm1]; omega),
      t12wDist_of_ge (by rw [hv2, hm1]; omega), hv0, hv1, hv2, hm1]
    omega
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨hy_nonneg, fun v ↦ ?_⟩
    have hmem_iff : ∀ x y : Fin (4 * q + 3), (hadj : G.Adj x y) →
        ((⟨s(x, y), hadj⟩ : G.edgeSet) ∈ G.resolvingEdgeFinset v ↔
          t12wDist (4 * q + 3) v x ≠ t12wDist (4 * q + 3) v y) := by
      intro x y hadj
      rw [SimpleGraph.mem_resolvingEdgeFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk,
        hconn.mem_localResolvingNeighborhood_iff_dist, hdist v x, hdist v y]
    have hcard_le : (G.resolvingEdgeFinset v ∩ E4).card ≤ 2 := by
      have hleft_card : ((G.resolvingEdgeFinset v ∩ {e1, e2}).card ≤ 1) ∨ v.val = 1 := by
        by_cases hboth : e1 ∈ G.resolvingEdgeFinset v ∧ e2 ∈ G.resolvingEdgeFinset v
        · exact Or.inr (hleft_only v ((hmem_iff v0 v1 he01).mp hboth.1)
            ((hmem_iff v1 v2 he12).mp hboth.2))
        · left
          have hss : G.resolvingEdgeFinset v ∩ {e1, e2} ⊂ ({e1, e2} : Finset G.edgeSet) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_right, fun heq ↦ hboth ⟨?_, ?_⟩⟩
            · exact (Finset.mem_inter.mp (by rw [heq]; simp : e1 ∈ _)).1
            · exact (Finset.mem_inter.mp (by rw [heq]; simp : e2 ∈ _)).1
          have hlt := Finset.card_lt_card hss
          have hc2 : ({e1, e2} : Finset G.edgeSet).card = 2 := Finset.card_pair h12
          omega
      have hright_card : ((G.resolvingEdgeFinset v ∩ {e3, e4}).card ≤ 1) ∨ v.val = 2 * q + 3 := by
        by_cases hboth : e3 ∈ G.resolvingEdgeFinset v ∧ e4 ∈ G.resolvingEdgeFinset v
        · exact Or.inr (hright_only v ((hmem_iff m0 m1 hm01).mp hboth.1)
            ((hmem_iff m1 m2 hm12).mp hboth.2))
        · left
          have hss : G.resolvingEdgeFinset v ∩ {e3, e4} ⊂ ({e3, e4} : Finset G.edgeSet) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_right, fun heq ↦ hboth ⟨?_, ?_⟩⟩
            · exact (Finset.mem_inter.mp (by rw [heq]; simp : e3 ∈ _)).1
            · exact (Finset.mem_inter.mp (by rw [heq]; simp : e4 ∈ _)).1
          have hlt := Finset.card_lt_card hss
          have hc2 : ({e3, e4} : Finset G.edgeSet).card = 2 := Finset.card_pair h34
          omega
      have hsplit : G.resolvingEdgeFinset v ∩ E4 =
          (G.resolvingEdgeFinset v ∩ {e1, e2}) ∪ (G.resolvingEdgeFinset v ∩ {e3, e4}) := by
        ext e
        simp only [E4, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨he, rfl | rfl | rfl | rfl⟩
          · exact Or.inl ⟨he, Or.inl rfl⟩
          · exact Or.inl ⟨he, Or.inr rfl⟩
          · exact Or.inr ⟨he, Or.inl rfl⟩
          · exact Or.inr ⟨he, Or.inr rfl⟩
        · rintro (⟨he, rfl | rfl⟩ | ⟨he, rfl | rfl⟩)
          · exact ⟨he, Or.inl rfl⟩
          · exact ⟨he, Or.inr (Or.inl rfl)⟩
          · exact ⟨he, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨he, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [hsplit]
      have hle_union := Finset.card_union_le (G.resolvingEdgeFinset v ∩ {e1, e2})
        (G.resolvingEdgeFinset v ∩ {e3, e4})
      rcases hleft_card with hl1 | hv1_eq <;> rcases hright_card with hr1 | hvm1_eq
      · omega
      · have hveqm1 : v = m1 := Fin.ext (by rw [hm1]; exact hvm1_eq)
        subst hveqm1
        have hdisj_left : G.resolvingEdgeFinset m1 ∩ {e1, e2} = ∅ := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          intro he he12'
          rcases he12' with rfl | rfl
          · exact (hmem_iff v0 v1 he01).mp he hm1_left.1
          · exact (hmem_iff v1 v2 he12).mp he hm1_left.2
        rw [hdisj_left, Finset.empty_union]
        have hle2 : (G.resolvingEdgeFinset m1 ∩ {e3, e4}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      · have hveqv1 : v = v1 := Fin.ext (by rw [hv1]; exact hv1_eq)
        subst hveqv1
        have hdisj_right : G.resolvingEdgeFinset v1 ∩ {e3, e4} = ∅ := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          intro he he34'
          rcases he34' with rfl | rfl
          · exact (hmem_iff m0 m1 hm01).mp he hv1_right.1
          · exact (hmem_iff m1 m2 hm12).mp he hv1_right.2
        rw [hdisj_right, Finset.union_empty]
        have hle2 : (G.resolvingEdgeFinset v1 ∩ {e1, e2}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      · exfalso; omega
    have hfilt : (G.resolvingEdgeFinset v).filter (· ∈ E4) = G.resolvingEdgeFinset v ∩ E4 := by
      ext e; simp [Finset.mem_inter]
    have hsum_eq : ∑ e ∈ G.resolvingEdgeFinset v, y e =
        ((G.resolvingEdgeFinset v ∩ E4).card : ℝ) * ((1 : ℝ) / 2) := by
      dsimp [y]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hr : ((G.resolvingEdgeFinset v ∩ E4).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    linarith
  have hsum_y : ∑ e : G.edgeSet, y e = 2 := by
    have hpart : ∑ e : G.edgeSet, y e = ∑ _ ∈ E4, ((1 : ℝ) / 2) := by
      dsimp [y]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
    rw [hpart, Finset.sum_const, hE4_card, nsmul_eq_mul]
    norm_num
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  linarith

/-- **Theorem 3, Case 5 combined bounds (`w % 4 = 3`, `3 ≤ w`)**:
`w / (w - 1) ≤ ldim_f(T_w⟨1, 2, w - 1⟩) ≤ 2`. -/
theorem theorem3_case5_mod3_bounds {w : ℕ} (hw3 : 3 ≤ w) (hmod : w % 4 = 3) :
    (w : ℝ) / ((w - 1 : ℕ) : ℝ) ≤ (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph w ({1, 2, w - 1} : Set ℕ)).localFracMetricDim ≤ 2 := by
  by_cases hw_eq3 : w = 3
  · subst hw_eq3
    have hval := theorem3_case5_three
    change ((3 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) ≤
        (toeplitzGraph 3 ({1, 2, 2} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph 3 ({1, 2, 2} : Set ℕ)).localFracMetricDim ≤ 2
    rw [hval]
    norm_num
  · have hw7 : 7 ≤ w := by omega
    have hval := theorem3_case5_mod3_ge7 hw7 hmod
    rw [hval]
    refine ⟨?_, le_rfl⟩
    have hden_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 1)
    rw [div_le_iff₀ hden_pos]
    exact_mod_cast (by omega : w ≤ 2 * (w - 1))

end TheoremThree

end Papers.arxiv_2311_03147
