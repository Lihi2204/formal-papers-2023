module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Constant Approximation for Unit Squares (Structural Results)

This module formalizes the mathematical lemmas of Section 2 (`sec-unitsq`, `main.tex:214-428`) of
Bandyapadhyay, Lochet, Saurabh, and Xue (`arXiv:2305.03985`):

* Section 2.1: Grid decomposition (`gridCell`, `cellOf`, 9-neighborhood property, and
  Lemma 2.1 `lem_grid`, `main.tex:223-236`).
* Section 2.2: LP relaxation (`IsMMGSCLPFeasible`, `mmgscLPOpt`, compactness existence
  `exists_mmgscLPOpt`, Fact 2.2 `fact_lp_le_opt` at `main.tex:264-273`, 4-corner partition,
  and Fact 2.3 `fact_corner_quarter` at `main.tex:283-290`).
* Section 2.3: The one-corner case (Fact 2.4 `fact_nogap` at `main.tex:316-355`,
  Fact 2.5 `fact_sqgeo` at `main.tex:357-368`, dominance/maximality, Lemma 2.6
  `lem_onecorner_add_two` at `main.tex:375-423`, and 4-corner reflection symmetries).
-/

public section

namespace Papers.arxiv_2305_03985

/-! ### Section 2.1: Restricting `S` to a Grid Cell -/

/-- Half-open unit grid cell `[i, i + 1) × [j, j + 1)` in `ℝ^2` (`main.tex:220`). -/
@[expose] def gridCell (i j : ℤ) : Set (Point 2) :=
  { p : Point 2 | (i : ℝ) ≤ p 0 ∧ p 0 < (i : ℝ) + 1 ∧ (j : ℝ) ≤ p 1 ∧ p 1 < (j : ℝ) + 1 }

theorem mem_gridCell_iff {i j : ℤ} {p : Point 2} :
    p ∈ gridCell i j ↔ (i : ℝ) ≤ p 0 ∧ p 0 < (i : ℝ) + 1 ∧ (j : ℝ) ≤ p 1 ∧ p 1 < (j : ℝ) + 1 :=
  Iff.rfl

/-- Closed unit grid cell `[i, i + 1] × [j, j + 1]` in `ℝ^2`. -/
@[expose] def closedGridCell (i j : ℤ) : Set (Point 2) :=
  { p : Point 2 | (i : ℝ) ≤ p 0 ∧ p 0 ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ p 1 ∧ p 1 ≤ (j : ℝ) + 1 }

theorem gridCell_subset_closedGridCell (i j : ℤ) : gridCell i j ⊆ closedGridCell i j :=
  fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2.le⟩

/-- The unique half-open grid cell index `(⌊p 0⌋, ⌊p 1⌋)` containing `p`. -/
noncomputable def cellOf (p : Point 2) : ℤ × ℤ :=
  (⌊p 0⌋, ⌊p 1⌋)

@[simp] theorem cellOf_fst (p : Point 2) : (cellOf p).1 = ⌊p 0⌋ := by
  simp [cellOf]

@[simp] theorem cellOf_snd (p : Point 2) : (cellOf p).2 = ⌊p 1⌋ := by
  simp [cellOf]

theorem mem_gridCell_cellOf (p : Point 2) : p ∈ gridCell (cellOf p).1 (cellOf p).2 :=
  ⟨Int.floor_le (p 0), Int.lt_floor_add_one (p 0), Int.floor_le (p 1), Int.lt_floor_add_one (p 1)⟩

theorem cellOf_eq_of_mem_gridCell {p : Point 2} {i j : ℤ} (h : p ∈ gridCell i j) :
    cellOf p = (i, j) := by
  ext
  · exact Int.floor_eq_iff.mpr ⟨h.1, h.2.1⟩
  · exact Int.floor_eq_iff.mpr ⟨h.2.2.1, h.2.2.2⟩

/-- Points of `S` lying in grid cell `c`. -/
noncomputable def pointsInCell (S : Finset (Point 2)) (c : ℤ × ℤ) : Finset (Point 2) := by
  classical exact S.filter fun p ↦ cellOf p = c

/-- Unit squares of `Q` intersecting grid cell `c`. -/
noncomputable def squaresInCell (Q : Finset UnitSquare) (c : ℤ × ℤ) : Finset UnitSquare := by
  classical exact Q.filter fun q ↦ ((q : Set (Point 2)) ∩ gridCell c.1 c.2).Nonempty

theorem mem_pointsInCell_iff {S : Finset (Point 2)} {c : ℤ × ℤ} {p : Point 2} :
    p ∈ pointsInCell S c ↔ p ∈ S ∧ cellOf p = c := by
  classical
  simp [pointsInCell]

theorem mem_squaresInCell_iff {Q : Finset UnitSquare} {c : ℤ × ℤ} {q : UnitSquare} :
    q ∈ squaresInCell Q c ↔ q ∈ Q ∧ ((q : Set (Point 2)) ∩ gridCell c.1 c.2).Nonempty := by
  classical
  simp [squaresInCell]

/-- The `3 × 3` neighborhood of grid cells centered at `c`. -/
@[expose] def cellNbhd (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1)

theorem self_mem_cellNbhd (c : ℤ × ℤ) : c ∈ cellNbhd c := by
  simp only [cellNbhd, Finset.mem_product, Finset.mem_Icc]
  omega

theorem card_cellNbhd (c : ℤ × ℤ) : (cellNbhd c).card = 9 := by
  simp only [cellNbhd, Finset.card_product, Int.card_Icc]
  have h1 : c.1 + 1 + 1 - (c.1 - 1) = 3 := by omega
  have h2 : c.2 + 1 + 1 - (c.2 - 1) = 3 := by omega
  rw [h1, h2]
  decide

/-- Any unit square containing `p'` and intersecting cell `c` satisfies `c ∈ cellNbhd (cellOf p')`
(`main.tex:232`). -/
theorem unitSquare_inter_gridCell_mem_cellNbhd {p' : Point 2} {q : UnitSquare} {c : ℤ × ℤ}
    (hp' : p' ∈ q) (hinter : ((q : Set (Point 2)) ∩ gridCell c.1 c.2).Nonempty) :
    c ∈ cellNbhd (cellOf p') := by
  obtain ⟨r, hrq, hrc⟩ := hinter
  have hp'c := mem_gridCell_cellOf p'
  rw [SetLike.mem_coe, mem_unitSquare_iff] at hrq
  rw [mem_unitSquare_iff] at hp'
  have hx1 : ((cellOf p').1 - 1 : ℤ) ≤ c.1 := by
    have hreal : ((cellOf p').1 - 1 : ℤ) < (c.1 + 1 : ℤ) := by
      have : ((cellOf p').1 : ℝ) - 1 < (c.1 : ℝ) + 1 := by
        linarith [hp'c.1, hp'.2.1, hrq.1, hrc.2.1]
      exact_mod_cast this
    omega
  have hx2 : c.1 ≤ (cellOf p').1 + 1 := by
    have hreal : (c.1 : ℤ) < ((cellOf p').1 + 2 : ℤ) := by
      have : (c.1 : ℝ) < ((cellOf p').1 : ℝ) + 2 := by linarith [hrc.1, hrq.2.1, hp'.1, hp'c.2.1]
      exact_mod_cast this
    omega
  have hy1 : ((cellOf p').2 - 1 : ℤ) ≤ c.2 := by
    have hreal : ((cellOf p').2 - 1 : ℤ) < (c.2 + 1 : ℤ) := by
      have : ((cellOf p').2 : ℝ) - 1 < (c.2 : ℝ) + 1 := by
        linarith [hp'c.2.2.1, hp'.2.2.2, hrq.2.2.1, hrc.2.2.2]
      exact_mod_cast this
    omega
  have hy2 : c.2 ≤ (cellOf p').2 + 1 := by
    have hreal : (c.2 : ℤ) < ((cellOf p').2 + 2 : ℤ) := by
      have : (c.2 : ℝ) < ((cellOf p').2 : ℝ) + 2 := by
        linarith [hrc.2.2.1, hrq.2.2.2, hp'.2.2.1, hp'c.2.2.2]
      exact_mod_cast this
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩

theorem mmgscOpt_cell_le (S S' : Finset (Point 2)) (Q : Finset UnitSquare) (c : ℤ × ℤ)
    (hcov : IsSetCover S Q) :
    mmgscOpt (pointsInCell S c) S' (squaresInCell Q c) ≤ mmgscOpt S S' Q := by
  classical
  obtain ⟨Z, hZQ, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S') hcov
  let Zc : Finset UnitSquare :=
    Z.filter fun q : UnitSquare ↦ ((q : Set (Point 2)) ∩ gridCell c.1 c.2).Nonempty
  have hZc_sub : Zc ⊆ squaresInCell Q c := by
    intro q hq
    rw [mem_squaresInCell_iff]
    exact ⟨hZQ (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hZc_cov : IsSetCover (pointsInCell S c) Zc := by
    intro p hp
    rw [mem_pointsInCell_iff] at hp
    obtain ⟨q, hqZ, hpq⟩ := hZcov p hp.1
    refine ⟨q, Finset.mem_filter.mpr ⟨hqZ, p, hpq, ?_⟩, hpq⟩
    have hpc := mem_gridCell_cellOf p
    rw [hp.2] at hpc
    exact hpc
  calc mmgscOpt (pointsInCell S c) S' (squaresInCell Q c)
      ≤ memb S' Zc := mmgscOpt_le hZc_sub hZc_cov
    _ ≤ memb S' Z := memb_mono_right (Finset.filter_subset _ _)
    _ = mmgscOpt S S' Q := hZmemb

/-- **Lemma 2.1 (`lem-grid`, `main.tex:223-236`)**: Combining `r`-approximate generalized MMGSC
solutions over all active unit grid cells yields a `9 * r`-approximate solution globally. -/
theorem lem_grid {S S' : Finset (Point 2)} {Q : Finset UnitSquare}
    (cells : Finset (ℤ × ℤ)) (hcells : ∀ p ∈ S, cellOf p ∈ cells)
    (Qstar : ℤ × ℤ → Finset UnitSquare) (r : ℝ) (hr : 0 ≤ r)
    (hcov : IsSetCover S Q)
    (hsub : ∀ c ∈ cells, Qstar c ⊆ squaresInCell Q c)
    (hcell_cov : ∀ c ∈ cells, IsSetCover (pointsInCell S c) (Qstar c))
    (hcell_approx : ∀ c ∈ cells,
      (memb S' (Qstar c) : ℝ) ≤ r * (mmgscOpt (pointsInCell S c) S' (squaresInCell Q c) : ℝ)) :
    let Z : Finset UnitSquare := by classical exact cells.biUnion Qstar
    Z ⊆ Q ∧
    IsSetCover S Z ∧
    (memb S' Z : ℝ) ≤ 9 * r * (mmgscOpt S S' Q : ℝ) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hq
    exact (mem_squaresInCell_iff.mp (hsub c hc hqc)).1
  · intro p hp
    have hpc : cellOf p ∈ cells := hcells p hp
    obtain ⟨q, hq, hpq⟩ := hcell_cov (cellOf p) hpc p (mem_pointsInCell_iff.mpr ⟨hp, rfl⟩)
    exact ⟨q, Finset.mem_biUnion.mpr ⟨cellOf p, hpc, hq⟩, hpq⟩
  · have hpoint : ∀ p' ∈ S',
        (pointMemb p' (cells.biUnion Qstar) : ℝ) ≤ 9 * r * (mmgscOpt S S' Q : ℝ) := by
      intro p' hp'
      let nb := cells ∩ cellNbhd (cellOf p')
      have hfilt_sub : (cells.biUnion Qstar).filter (fun q ↦ p' ∈ q) ⊆
          nb.biUnion (fun c ↦ (Qstar c).filter (fun q ↦ p' ∈ q)) := by
        intro q hq
        obtain ⟨hqU, hp'q⟩ := Finset.mem_filter.mp hq
        obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hqU
        have hinter := (mem_squaresInCell_iff.mp (hsub c hc hqc)).2
        have hmem_nb : c ∈ nb :=
          Finset.mem_inter.mpr ⟨hc, unitSquare_inter_gridCell_mem_cellNbhd hp'q hinter⟩
        exact Finset.mem_biUnion.mpr ⟨c, hmem_nb, Finset.mem_filter.mpr ⟨hqc, hp'q⟩⟩
      have hcard_nat : pointMemb p' (cells.biUnion Qstar) ≤
          ∑ c ∈ nb, pointMemb p' (Qstar c) := by
        rw [pointMemb_eq_card_filter]
        calc ((cells.biUnion Qstar).filter (fun q ↦ p' ∈ q)).card
            ≤ (nb.biUnion (fun c ↦ (Qstar c).filter (fun q ↦ p' ∈ q))).card :=
              Finset.card_le_card hfilt_sub
          _ ≤ ∑ c ∈ nb, ((Qstar c).filter (fun q ↦ p' ∈ q)).card := Finset.card_biUnion_le
          _ = ∑ c ∈ nb, pointMemb p' (Qstar c) :=
              Finset.sum_congr rfl fun c _ ↦ (pointMemb_eq_card_filter p' (Qstar c)).symm
      have hnb_card : nb.card ≤ 9 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_cellNbhd (cellOf p'))
      calc (pointMemb p' (cells.biUnion Qstar) : ℝ)
          ≤ ∑ c ∈ nb, (pointMemb p' (Qstar c) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ∑ c ∈ nb, (memb S' (Qstar c) : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ Nat.cast_le.mpr (pointMemb_le_memb hp')
        _ ≤ ∑ c ∈ nb, r * (mmgscOpt (pointsInCell S c) S' (squaresInCell Q c) : ℝ) :=
            Finset.sum_le_sum fun c hc ↦ hcell_approx c (Finset.mem_inter.mp hc).1
        _ ≤ ∑ _c ∈ nb, r * (mmgscOpt S S' Q : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (mmgscOpt_cell_le S S' Q c hcov)) hr
        _ = (nb.card : ℝ) * (r * (mmgscOpt S S' Q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (r * (mmgscOpt S S' Q : ℝ)) := by
            have hnn : 0 ≤ r * (mmgscOpt S S' Q : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnb_card) hnn
        _ = 9 * r * (mmgscOpt S S' Q : ℝ) := by ring
    by_cases hne : S'.Nonempty
    · obtain ⟨p', hp', heq⟩ := exists_mem_pointMemb_eq_memb (Z := cells.biUnion Qstar) hne
      rw [← heq]
      exact hpoint p' hp'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, memb_empty_left, Nat.cast_zero]
      positivity

/-! ### Section 2.2: Partitioning the Instance Using the LP Relaxation -/

/-- Feasibility of `(x, y)` for the generalized MMGSC linear program (`main.tex:252-259`). -/
@[expose] def IsMMGSCLPFeasible (S S' : Finset (Point 2)) (Q : Finset UnitSquare)
    (x : UnitSquare → ℝ) (y : ℝ) : Prop :=
  IsFracSetCover S Q x ∧ 0 ≤ y ∧ ∀ p' ∈ S', fracPointMemb p' Q x ≤ y

/-- Optimal objective value `y*` of the generalized MMGSC LP relaxation (`main.tex:252-262`). -/
noncomputable def mmgscLPOpt (S S' : Finset (Point 2)) (Q : Finset UnitSquare) : ℝ :=
  sInf { y : ℝ | ∃ x, IsMMGSCLPFeasible S S' Q x y }

/-- Existence of an optimal solution `(x*, y*)` for the LP relaxation whenever `(S, Q)` is
coverable (proved by compactness of `[0, 1]^Q`). -/
theorem exists_mmgscLPOpt {S S' : Finset (Point 2)} {Q : Finset UnitSquare}
    (hcov : IsSetCover S Q) :
    ∃ x : UnitSquare → ℝ,
      IsMMGSCLPFeasible S S' Q x (mmgscLPOpt S S' Q) ∧
      fracMemb S' Q x = mmgscLPOpt S S' Q := by
  classical
  let K : Set (Q → ℝ) := { v | (∀ q : Q, v q ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ p ∈ S, (1 : ℝ) ≤ ∑ q ∈ Q.attach with p ∈ q.1, v q }
  have hcont_sum : ∀ (p : Point 2),
      Continuous (fun v : Q → ℝ ↦ ∑ q ∈ Q.attach with p ∈ q.1, v q) := by
    intro p
    have hgen : ∀ (A : Finset Q), Continuous (fun v : Q → ℝ ↦ ∑ q ∈ A, v q) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun v : Q → ℝ ↦ ∑ q ∈ insert a s, v q) =
            fun v ↦ v a + ∑ q ∈ s, v q := by
          ext v; exact Finset.sum_insert ha
        rw [heq]
        exact (continuous_apply a).add ih
    exact hgen _
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : Q ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed K := by
      have h1 : IsClosed { v : Q → ℝ | ∀ q : Q, v q ∈ Set.Icc (0 : ℝ) 1 } := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun q ↦ isClosed_Icc.preimage (continuous_apply q)
      have h2 : IsClosed { v : Q → ℝ | ∀ p ∈ S, (1 : ℝ) ≤ ∑ q ∈ Q.attach with p ∈ q.1, v q } := by
        have heq : { v : Q → ℝ | ∀ p ∈ S, (1 : ℝ) ≤ ∑ q ∈ Q.attach with p ∈ q.1, v q } =
            ⋂ p ∈ S, (fun v : Q → ℝ ↦ ∑ q ∈ Q.attach with p ∈ q.1, v q) ⁻¹' Set.Ici 1 := by
          ext v; simp
        rw [heq]
        exact isClosed_biInter fun p _ ↦ isClosed_Ici.preimage (hcont_sum p)
      exact h1.inter h2
    exact hcube.of_isClosed_subset hclosed (fun v hv q _ ↦ hv.1 q)
  have hK_nonempty : K.Nonempty := by
    refine ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨q, hqQ, hpq⟩ := hcov p hp
    have hmem : (⟨q, hqQ⟩ : Q) ∈ Q.attach.filter (fun r ↦ p ∈ r.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpq⟩
    have hle := Finset.single_le_sum (f := fun _ : Q ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hmem
    simpa using hle
  let f : (Q → ℝ) → ℝ := fun v ↦
    if h : S'.Nonempty then
      S'.sup' h (fun p' ↦ ∑ q ∈ Q.attach with p' ∈ q.1, v q)
    else 0
  have hf_cont : Continuous f := by
    by_cases hne : S'.Nonempty
    · simp only [f, hne, ↓reduceDIte]
      have hsup : ∀ (T : Finset (Point 2)) (hT : T.Nonempty),
          Continuous (fun v : Q → ℝ ↦ T.sup' hT (fun p' ↦ ∑ q ∈ Q.attach with p' ∈ q.1, v q)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro hT; exact (Finset.not_nonempty_empty hT).elim
        | insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · have heq : (fun v : Q → ℝ ↦ (insert a s).sup' (Finset.insert_nonempty a s)
                (fun p' ↦ ∑ q ∈ Q.attach with p' ∈ q.1, v q)) =
                fun v ↦ max (∑ q ∈ Q.attach with a ∈ q.1, v q)
                  (s.sup' hs (fun p' ↦ ∑ q ∈ Q.attach with p' ∈ q.1, v q)) := by
              ext v
              exact Finset.sup'_insert hs _
            rw [heq]
            exact (hcont_sum a).max (ih hs)
          · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst hse
            simpa using hcont_sum a
      exact hsup S' hne
    · simp only [f, hne, ↓reduceDIte]
      exact continuous_const
  obtain ⟨v₀, hv₀K, hv₀min⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
  let x₀ : UnitSquare → ℝ := fun q ↦ if h : q ∈ Q then v₀ ⟨q, h⟩ else 0
  have hsum_eq : ∀ (p : Point 2) (v : Q → ℝ),
      fracPointMemb p Q (fun q ↦ if h : q ∈ Q then v ⟨q, h⟩ else 0) =
        ∑ q ∈ Q.attach with p ∈ q.1, v q := by
    intro p v
    rw [fracPointMemb_eq_sum]
    refine (Finset.sum_nbij (fun q : Q ↦ q.1) ?_ ?_ ?_ ?_).symm
    · intro q hq
      exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h
      exact Subtype.ext h
    · intro q hq
      obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hq
      exact ⟨⟨q, hqQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpq⟩, rfl⟩
    · intro q _
      simp [q.2]
  have hx₀_frac : IsFracSetCover S Q x₀ := by
    refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [x₀, hq, ↓reduceDIte]
      exact hv₀K.1 ⟨q, hq⟩
    · rw [hsum_eq p v₀]
      exact hv₀K.2 p hp
  have hf_eq : f v₀ = fracMemb S' Q x₀ := by
    by_cases hne : S'.Nonempty
    · rw [fracMemb_eq_sup' hne]
      simp only [f, hne, ↓reduceDIte]
      exact Finset.sup'_congr hne rfl fun p' _ ↦ (hsum_eq p' v₀).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, fracMemb_empty_left]
      simp [f, hne]
  have hopt_eq : mmgscLPOpt S S' Q = f v₀ := by
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro y ⟨_, _, hy, _⟩; exact hy⟩ ?_
      refine ⟨x₀, hx₀_frac, ?_, ?_⟩
      · rw [hf_eq]
        exact fracMemb_nonneg fun q hq ↦ (hx₀_frac.1 q hq).1
      · intro p' hp'
        rw [hf_eq]
        exact fracPointMemb_le_fracMemb hp'
    · refine le_csInf ⟨f v₀, x₀, hx₀_frac,
        by rw [hf_eq]; exact fracMemb_nonneg fun q hq ↦ (hx₀_frac.1 q hq).1,
        fun p' hp' ↦ by rw [hf_eq]; exact fracPointMemb_le_fracMemb hp'⟩ ?_
      rintro y ⟨x, hx_frac, hy0, hxy⟩
      let vx : Q → ℝ := fun q ↦ x q.1
      have hvxK : vx ∈ K := by
        refine ⟨fun q ↦ hx_frac.1 q.1 q.2, fun p hp ↦ ?_⟩
        have heq : ∑ q ∈ Q.attach with p ∈ q.1, vx q = fracPointMemb p Q x := by
          rw [← hsum_eq p vx, fracPointMemb_eq_sum, fracPointMemb_eq_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp [vx, (Finset.mem_filter.mp hq).1]
        rw [heq]
        exact hx_frac.2 p hp
      have hmin := hv₀min hvxK
      refine hmin.trans ?_
      by_cases hne : S'.Nonempty
      · simp only [f, hne, ↓reduceDIte, Finset.sup'_le_iff]
        intro p' hp'
        have heq : ∑ q ∈ Q.attach with p' ∈ q.1, vx q = fracPointMemb p' Q x := by
          rw [← hsum_eq p' vx, fracPointMemb_eq_sum, fracPointMemb_eq_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp [vx, (Finset.mem_filter.mp hq).1]
        rw [heq]
        exact hxy p' hp'
      · simp only [f, hne, ↓reduceDIte]
        exact hy0
  refine ⟨x₀, ⟨hx₀_frac, ?_, ?_⟩, ?_⟩
  · rw [hopt_eq, hf_eq]
    exact fracMemb_nonneg fun q hq ↦ (hx₀_frac.1 q hq).1
  · intro p' hp'
    rw [hopt_eq, hf_eq]
    exact fracPointMemb_le_fracMemb hp'
  · rw [hopt_eq, hf_eq]

/-- **Fact 2.2 (`main.tex:264-273`)**: The LP optimum `y*` satisfies `y* ≤ opt(S, S', Q)`. -/
theorem fact_lp_le_opt {S S' : Finset (Point 2)} {Q : Finset UnitSquare}
    (hcov : IsSetCover S Q) :
    mmgscLPOpt S S' Q ≤ (mmgscOpt S S' Q : ℝ) := by
  classical
  obtain ⟨Z, hZQ, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S') hcov
  let x : UnitSquare → ℝ := fun q ↦ if q ∈ Z then 1 else 0
  have hfeas : IsMMGSCLPFeasible S S' Q x (mmgscOpt S S' Q : ℝ) := by
    refine ⟨⟨fun q _ ↦ ?_, fun p hp ↦ ?_⟩, Nat.cast_nonneg _, fun p' hp' ↦ ?_⟩
    · by_cases hq : q ∈ Z <;> simp [x, hq]
    · obtain ⟨q, hqZ, hpq⟩ := hZcov p hp
      rw [fracPointMemb_eq_sum]
      have hmem : q ∈ Q.filter (fun r ↦ p ∈ r) := Finset.mem_filter.mpr ⟨hZQ hqZ, hpq⟩
      have hle := Finset.single_le_sum (f := x)
        (fun r _ ↦ by by_cases hr : r ∈ Z <;> simp [x, hr]) hmem
      simpa [x, hqZ] using hle
    · rw [fracPointMemb_eq_sum]
      have hsum : ∑ q ∈ Q with p' ∈ q, x q = (pointMemb p' Z : ℝ) := by
        rw [pointMemb_eq_card_filter, Finset.sum_boole]
        congr 2
        ext q
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hp'q⟩, hqZ⟩ ↦ ⟨hqZ, hp'q⟩, fun ⟨hqZ, hp'q⟩ ↦ ⟨⟨hZQ hqZ, hp'q⟩, hqZ⟩⟩
      rw [hsum, ← hZmemb]
      exact Nat.cast_le.mpr (pointMemb_le_memb hp')
  exact csInf_le ⟨0, by rintro y ⟨_, _, hy, _⟩; exact hy⟩ ⟨x, hfeas⟩

/-- The four corners of grid cell `(i, j)`:
`0 ↦ (i, j)` (bottom-left), `1 ↦ (i + 1, j)` (bottom-right),
`2 ↦ (i, j + 1)` (top-left), `3 ↦ (i + 1, j + 1)` (top-right). -/
@[expose] noncomputable def cellCorner (i j : ℤ) : Fin 4 → Point 2
  | ⟨0, _⟩ => mkPt2 (i : ℝ) (j : ℝ)
  | ⟨1, _⟩ => mkPt2 ((i : ℝ) + 1) (j : ℝ)
  | ⟨2, _⟩ => mkPt2 (i : ℝ) ((j : ℝ) + 1)
  | ⟨3, _⟩ => mkPt2 ((i : ℝ) + 1) ((j : ℝ) + 1)

/-- Every closed unit square intersecting `closedGridCell i j` contains one of its four corners
(`main.tex:277-278`). -/
theorem unitSquare_contains_corner_of_inter_closedGridCell {q : UnitSquare} {i j : ℤ}
    (hinter : ((q : Set (Point 2)) ∩ closedGridCell i j).Nonempty) :
    ∃ k : Fin 4, cellCorner i j k ∈ q := by
  obtain ⟨r, hrq, hrc⟩ := hinter
  rw [SetLike.mem_coe, mem_unitSquare_iff] at hrq
  have hx : (q.x - 1 ≤ (i : ℝ) ∧ (i : ℝ) ≤ q.x) ∨
      (q.x - 1 ≤ (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ q.x) := by
    by_cases h : (i : ℝ) + 1 ≤ q.x
    · exact Or.inr ⟨by linarith [hrq.1, hrc.2.1], h⟩
    · exact Or.inl ⟨by linarith [hrq.1, hrc.1], by linarith [hrq.2.1, hrc.1]⟩
  have hy : (q.y - 1 ≤ (j : ℝ) ∧ (j : ℝ) ≤ q.y) ∨
      (q.y - 1 ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ q.y) := by
    by_cases h : (j : ℝ) + 1 ≤ q.y
    · exact Or.inr ⟨by linarith [hrq.2.2.1, hrc.2.2.2], h⟩
    · exact Or.inl ⟨by linarith [hrq.2.2.1, hrc.2.2.1], by linarith [hrq.2.2.2, hrc.2.2.1]⟩
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · exact ⟨0, by simp [cellCorner, mem_unitSquare_iff, hx0.1, hx0.2, hy0.1, hy0.2]⟩
  · exact ⟨2, by simp [cellCorner, mem_unitSquare_iff, hx0.1, hx0.2, hy1.1, hy1.2]⟩
  · exact ⟨1, by simp [cellCorner, mem_unitSquare_iff, hx1.1, hx1.2, hy0.1, hy0.2]⟩
  · exact ⟨3, by simp [cellCorner, mem_unitSquare_iff, hx1.1, hx1.2, hy1.1, hy1.2]⟩

/-- Assign a unit square to the first corner `k : Fin 4` of cell `(i, j)` that it contains. -/
noncomputable def cornerIndex (i j : ℤ) (q : UnitSquare) : Fin 4 := by
  classical
  exact if cellCorner i j 0 ∈ q then 0
    else if cellCorner i j 1 ∈ q then 1
    else if cellCorner i j 2 ∈ q then 2
    else 3

theorem cellCorner_cornerIndex_mem {q : UnitSquare} {i j : ℤ}
    (h : ∃ k : Fin 4, cellCorner i j k ∈ q) :
    cellCorner i j (cornerIndex i j q) ∈ q := by
  classical
  unfold cornerIndex
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · obtain ⟨k, hk⟩ := h
    fin_cases k
    · exact (h0 hk).elim
    · exact (h1 hk).elim
    · exact (h2 hk).elim
    · exact hk

/-- The `k`-th sub-collection `Q_k ⊆ Q` in the 4-corner partition (`main.tex:278`). -/
noncomputable def cornerSquares (Q : Finset UnitSquare) (i j : ℤ) (k : Fin 4) :
    Finset UnitSquare := by
  classical exact Q.filter fun q ↦ cornerIndex i j q = k

theorem cornerSquares_subset (Q : Finset UnitSquare) (i j : ℤ) (k : Fin 4) :
    cornerSquares Q i j k ⊆ Q := by
  classical exact Finset.filter_subset _ _

theorem mem_cornerSquares_iff {Q : Finset UnitSquare} {i j : ℤ} {k : Fin 4} {q : UnitSquare} :
    q ∈ cornerSquares Q i j k ↔ q ∈ Q ∧ cornerIndex i j q = k := by
  classical simp [cornerSquares]

theorem sum_fracPointMemb_cornerSquares (p : Point 2) (Q : Finset UnitSquare) (i j : ℤ)
    (x : UnitSquare → ℝ) :
    ∑ k : Fin 4, fracPointMemb p (cornerSquares Q i j k) x = fracPointMemb p Q x := by
  classical
  have hterm : ∀ k : Fin 4,
      fracPointMemb p (cornerSquares Q i j k) x =
        ∑ q ∈ (Q.filter fun r ↦ p ∈ r).filter (fun r ↦ cornerIndex i j r = k), x q := by
    intro k
    rw [fracPointMemb_eq_sum]
    congr 1
    ext q
    simp only [Finset.mem_filter, mem_cornerSquares_iff]
    tauto
  simp_rw [hterm]
  rw [fracPointMemb_eq_sum]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Corner index `k : Fin 4` maximizing `δ_{p, k} = ∑_{q ∈ Q_k, p ∈ q} x q` (`main.tex:280-281`). -/
noncomputable def bestCorner (Q : Finset UnitSquare) (i j : ℤ) (x : UnitSquare → ℝ)
    (p : Point 2) : Fin 4 := by
  classical
  let δ : Fin 4 → ℝ := fun k ↦ fracPointMemb p (cornerSquares Q i j k) x
  exact if δ 1 ≤ δ 0 ∧ δ 2 ≤ δ 0 ∧ δ 3 ≤ δ 0 then 0
    else if δ 2 ≤ δ 1 ∧ δ 3 ≤ δ 1 then 1
    else if δ 3 ≤ δ 2 then 2
    else 3

theorem fracPointMemb_le_bestCorner (Q : Finset UnitSquare) (i j : ℤ) (x : UnitSquare → ℝ)
    (p : Point 2) (k : Fin 4) :
    fracPointMemb p (cornerSquares Q i j k) x ≤
      fracPointMemb p (cornerSquares Q i j (bestCorner Q i j x p)) x := by
  classical
  unfold bestCorner
  dsimp only
  split_ifs with h0 h1 h2
  · fin_cases k
    · exact le_rfl
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
  · have h01 : fracPointMemb p (cornerSquares Q i j 0) x ≤
        fracPointMemb p (cornerSquares Q i j 1) x := by
      by_contra hlt
      push Not at hlt
      exact h0 ⟨hlt.le, h1.1.trans hlt.le, h1.2.trans hlt.le⟩
    fin_cases k
    · exact h01
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · have h12 : fracPointMemb p (cornerSquares Q i j 1) x ≤
        fracPointMemb p (cornerSquares Q i j 2) x := by
      by_contra hlt
      push Not at hlt
      exact h1 ⟨hlt.le, h2.trans hlt.le⟩
    have h02 : fracPointMemb p (cornerSquares Q i j 0) x ≤
        fracPointMemb p (cornerSquares Q i j 2) x := by
      by_contra hlt
      push Not at hlt
      exact h0 ⟨h12.trans hlt.le, hlt.le, h2.trans hlt.le⟩
    fin_cases k
    · exact h02
    · exact h12
    · exact le_rfl
    · exact h2
  · push Not at h2
    have h13 : fracPointMemb p (cornerSquares Q i j 1) x ≤
        fracPointMemb p (cornerSquares Q i j 3) x := by
      by_contra hlt
      push Not at hlt
      exact h1 ⟨h2.le.trans hlt.le, hlt.le⟩
    have h03 : fracPointMemb p (cornerSquares Q i j 0) x ≤
        fracPointMemb p (cornerSquares Q i j 3) x := by
      by_contra hlt
      push Not at hlt
      exact h0 ⟨h13.trans hlt.le, h2.le.trans hlt.le, hlt.le⟩
    fin_cases k
    · exact h03
    · exact h13
    · exact h2.le
    · exact le_rfl

/-- Point set `S_k ⊆ S` assigned to corner `k : Fin 4` (`main.tex:279-281`). -/
noncomputable def cornerPoints (S : Finset (Point 2)) (Q : Finset UnitSquare) (i j : ℤ)
    (x : UnitSquare → ℝ) (k : Fin 4) : Finset (Point 2) := by
  classical exact S.filter fun p ↦ bestCorner Q i j x p = k

theorem mem_cornerPoints_iff {S : Finset (Point 2)} {Q : Finset UnitSquare} {i j : ℤ}
    {x : UnitSquare → ℝ} {k : Fin 4} {p : Point 2} :
    p ∈ cornerPoints S Q i j x k ↔ p ∈ S ∧ bestCorner Q i j x p = k := by
  classical simp [cornerPoints]

/-- **Fact 2.3 (`main.tex:283-290`)**: For each corner `k : Fin 4` and every `p ∈ S_k`,
`∑_{q ∈ Q_k, p ∈ q} x q ≥ 1 / 4`. -/
theorem fact_corner_quarter {S : Finset (Point 2)} {Q : Finset UnitSquare} {i j : ℤ}
    {x : UnitSquare → ℝ} (hx : IsNonnegFracCover S Q x) (k : Fin 4)
    {p : Point 2} (hp : p ∈ cornerPoints S Q i j x k) :
    (1 / 4 : ℝ) ≤ fracPointMemb p (cornerSquares Q i j k) x := by
  rw [mem_cornerPoints_iff] at hp
  have hsum : (1 : ℝ) ≤ ∑ l : Fin 4, fracPointMemb p (cornerSquares Q i j l) x := by
    rw [sum_fracPointMemb_cornerSquares]
    exact hx.2 p hp.1
  have hle : ∀ l : Fin 4, fracPointMemb p (cornerSquares Q i j l) x ≤
      fracPointMemb p (cornerSquares Q i j k) x := by
    intro l
    rw [← hp.2]
    exact fracPointMemb_le_bestCorner Q i j x p l
  have h4 : ∑ l : Fin 4, fracPointMemb p (cornerSquares Q i j l) x ≤
      4 * fracPointMemb p (cornerSquares Q i j k) x := by
    calc ∑ l : Fin 4, fracPointMemb p (cornerSquares Q i j l) x
        ≤ ∑ _l : Fin 4, fracPointMemb p (cornerSquares Q i j k) x :=
          Finset.sum_le_sum fun l _ ↦ hle l
      _ = 4 * fracPointMemb p (cornerSquares Q i j k) x := by simp
  linarith

/-- Rescaling `x` by `4` (and clamping to `[0, 1]`) gives a fractional set cover of
`(S_k, Q_k)` with fractional membership at most `4 * fracMemb S' Q x` (`main.tex:294-301`). -/
theorem corner_scaled_fracSetCover {S S' : Finset (Point 2)} {Q : Finset UnitSquare} {i j : ℤ}
    {x : UnitSquare → ℝ} (hx : IsNonnegFracCover S Q x) (k : Fin 4) :
    IsFracSetCover (cornerPoints S Q i j x k) (cornerSquares Q i j k) (fun q ↦ min (4 * x q) 1) ∧
    fracMemb S' (cornerSquares Q i j k) (fun q ↦ min (4 * x q) 1) ≤ 4 * fracMemb S' Q x := by
  classical
  have hnn : IsNonnegFracCover (cornerPoints S Q i j x k) (cornerSquares Q i j k)
      (fun q ↦ 4 * x q) := by
    refine ⟨fun q hq ↦ mul_nonneg (by norm_num) (hx.1 q (cornerSquares_subset Q i j k hq)),
      fun p hp ↦ ?_⟩
    rw [fracPointMemb_eq_sum, ← Finset.mul_sum, ← fracPointMemb_eq_sum]
    linarith [fact_corner_quarter hx k hp]
  refine ⟨hnn.clamp_le_one, ?_⟩
  have h4nn : 0 ≤ 4 * fracMemb S' Q x := mul_nonneg (by norm_num) (fracMemb_nonneg hx.1)
  rw [fracMemb_le_iff h4nn]
  intro p' hp'
  rw [fracPointMemb_eq_sum]
  calc ∑ q ∈ cornerSquares Q i j k with p' ∈ q, min (4 * x q) 1
      ≤ ∑ q ∈ cornerSquares Q i j k with p' ∈ q, (4 * x q) :=
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = 4 * fracPointMemb p' (cornerSquares Q i j k) x := by
        rw [← Finset.mul_sum, ← fracPointMemb_eq_sum]
    _ ≤ 4 * fracPointMemb p' Q x := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [fracPointMemb_eq_sum, fracPointMemb_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (cornerSquares_subset Q i j k))
          (fun q hq _ ↦ hx.1 q (Finset.mem_filter.mp hq).1)
    _ ≤ 4 * fracMemb S' Q x :=
        mul_le_mul_of_nonneg_left (fracPointMemb_le_fracMemb hp') (by norm_num)

/-! ### Section 2.3: The One-Corner Case -/

/-- If `q` contains the bottom-left corner `(i, j)` of cell `(i, j)`, then `i ≤ q.x ≤ i + 1`
and `j ≤ q.y ≤ j + 1`. -/
theorem unitSquare_bounds_of_mem_bl {q : UnitSquare} {i j : ℤ} (hq : mkPt2 i j ∈ q) :
    (i : ℝ) ≤ q.x ∧ q.x ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ q.y ∧ q.y ≤ (j : ℝ) + 1 := by
  rw [mem_unitSquare_iff] at hq
  simp only [mkPt2_zero, mkPt2_one] at hq
  exact ⟨hq.2.1, by linarith [hq.1], hq.2.2.2, by linarith [hq.2.2.1]⟩

/-- For `p ∈ closedGridCell i j` and `q` containing the bottom-left corner `(i, j)`,
`p ∈ q ↔ p 0 ≤ q.x ∧ p 1 ≤ q.y`. -/
theorem mem_unitSquare_of_bl_iff {p : Point 2} {q : UnitSquare} {i j : ℤ}
    (hp : p ∈ closedGridCell i j) (hq : mkPt2 i j ∈ q) :
    p ∈ q ↔ p 0 ≤ q.x ∧ p 1 ≤ q.y := by
  have hb := unitSquare_bounds_of_mem_bl hq
  rw [mem_unitSquare_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩,
    fun h ↦ ⟨by linarith [hp.1, hb.2.1], h.1, by linarith [hp.2.2.1, hb.2.2.2], h.2⟩⟩

/-- **Fact 2.4 (`fact-nogap`, `main.tex:316-355`)**: In the one-corner setting, the integrality gap
of minimum-size set cover is `1`: for every nonnegative fractional set cover `xhat` of `S₀`,
`minSetCoverSize S₀ Q ≤ ∑ q ∈ Q, xhat q`. -/
theorem fact_nogap_minSize {i j : ℤ} :
    ∀ (k : ℕ) {S₀ : Finset (Point 2)} {Q : Finset UnitSquare} {xhat : UnitSquare → ℝ},
      (∀ p ∈ S₀, p ∈ closedGridCell i j) →
      (∀ q ∈ Q, mkPt2 i j ∈ q) →
      IsNonnegFracCover S₀ Q xhat →
      ⌊∑ q ∈ Q, xhat q⌋₊ ≤ k →
      (minSetCoverSize S₀ Q : ℝ) ≤ ∑ q ∈ Q, xhat q := by
  classical
  intro k
  induction k with
  | zero =>
    intro S₀ Q xhat _ _ hx hfloor
    by_cases hS₀ : S₀ = ∅
    · subst hS₀
      rw [minSetCoverSize_empty_left, Nat.cast_zero]
      exact Finset.sum_nonneg hx.1
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS₀
      have hge1 : (1 : ℝ) ≤ ∑ q ∈ Q, xhat q := by
        calc (1 : ℝ) ≤ fracPointMemb p Q xhat := hx.2 p hp
          _ = ∑ q ∈ Q with p ∈ q, xhat q := fracPointMemb_eq_sum p Q xhat
          _ ≤ ∑ q ∈ Q, xhat q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦ hx.1 q hq
      have h1le : 1 ≤ ⌊∑ q ∈ Q, xhat q⌋₊ := Nat.le_floor (by exact_mod_cast hge1)
      omega
  | succ k ih =>
    intro S₀ Q xhat hS₀ hQ hx hfloor
    by_cases hS₀e : S₀ = ∅
    · subst hS₀e
      rw [minSetCoverSize_empty_left, Nat.cast_zero]
      exact Finset.sum_nonneg hx.1
    · have hne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₀e
      obtain ⟨p, hpS, hp_max⟩ := S₀.exists_max_image (fun r : Point 2 ↦ r 0) hne
      have hQp_ne : (Q.filter fun q ↦ p ∈ q).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : fracPointMemb p Q xhat = 0 := by
          rw [fracPointMemb_eq_sum, hemp, Finset.sum_empty]
        linarith [hx.2 p hpS]
      obtain ⟨Qp, hQp_filt, hQp_max⟩ :=
        (Q.filter fun q ↦ p ∈ q).exists_max_image (fun q : UnitSquare ↦ q.y) hQp_ne
      obtain ⟨hQpQ, hpQp⟩ := Finset.mem_filter.mp hQp_filt
      let x' : UnitSquare → ℝ := fun q ↦ if q = Qp then 1 else if p ∈ q then 0 else xhat q
      have hx'_nn : ∀ q ∈ Q, 0 ≤ x' q := by
        intro q hq
        simp only [x']
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact hx.1 q hq
      have hsum_le : ∑ q ∈ Q, x' q ≤ ∑ q ∈ Q, xhat q := by
        have hsplit1 : ∑ q ∈ Q, x' q =
            (∑ q ∈ Q with p ∈ q, x' q) + ∑ q ∈ Q with p ∉ q, x' q :=
          (Finset.sum_filter_add_sum_filter_not Q (fun q ↦ p ∈ q) x').symm
        have hsplit2 : ∑ q ∈ Q, xhat q =
            (∑ q ∈ Q with p ∈ q, xhat q) + ∑ q ∈ Q with p ∉ q, xhat q :=
          (Finset.sum_filter_add_sum_filter_not Q (fun q ↦ p ∈ q) xhat).symm
        have hpart1 : ∑ q ∈ Q with p ∈ q, x' q = 1 := by
          rw [Finset.sum_eq_single Qp]
          · simp [x']
          · intro q hq hne_q
            simp [x', hne_q, (Finset.mem_filter.mp hq).2]
          · intro hnot
            exact (hnot hQp_filt).elim
        have hpart2 : ∑ q ∈ Q with p ∉ q, x' q = ∑ q ∈ Q with p ∉ q, xhat q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hnotp : p ∉ q := (Finset.mem_filter.mp hq).2
          have hneq : q ≠ Qp := fun heq ↦ hnotp (heq ▸ hpQp)
          simp [x', hneq, hnotp]
        have hcovp : (1 : ℝ) ≤ ∑ q ∈ Q with p ∈ q, xhat q := by
          rw [← fracPointMemb_eq_sum]
          exact hx.2 p hpS
        linarith
      let S₁ := S₀.filter fun r ↦ r ∉ Qp
      let Q₁ := Q.erase Qp
      have hsum_erase : ∑ q ∈ Q₁, x' q = (∑ q ∈ Q, x' q) - 1 := by
        have hadd := Finset.add_sum_erase Q x' hQpQ
        have hx'Qp : x' Qp = 1 := by simp [x']
        linarith
      have hfloor₁ : ⌊∑ q ∈ Q₁, x' q⌋₊ ≤ k := by
        have hnn_sum : 0 ≤ ∑ q ∈ Q₁, x' q := Finset.sum_nonneg fun q hq ↦
          hx'_nn q (Finset.mem_of_mem_erase hq)
        have hle_sum : ∑ q ∈ Q₁, x' q ≤ (∑ q ∈ Q, xhat q) - 1 := by linarith
        by_contra hgt
        push Not at hgt
        have hk1 : (k + 1 : ℝ) ≤ ∑ q ∈ Q₁, x' q := by
          have := (Nat.le_floor_iff hnn_sum).mp hgt
          exact_mod_cast this
        have hk2 : (k + 2 : ℝ) ≤ ∑ q ∈ Q, xhat q := by linarith
        have hk2_nat : k + 2 ≤ ⌊∑ q ∈ Q, xhat q⌋₊ :=
          Nat.le_floor (by exact_mod_cast hk2)
        omega
      have hx'₁_cov : IsNonnegFracCover S₁ Q₁ x' := by
        refine ⟨fun q hq ↦ hx'_nn q (Finset.mem_of_mem_erase hq), fun r hr ↦ ?_⟩
        obtain ⟨hrS, hrNotQp⟩ := Finset.mem_filter.mp hr
        have hrx_le : r 0 ≤ Qp.x := (hp_max r hrS).trans (mem_unitSquare_iff.mp hpQp).2.1
        have hry_gt : Qp.y < r 1 := by
          by_contra hle
          push Not at hle
          exact hrNotQp ((mem_unitSquare_of_bl_iff (hS₀ r hrS) (hQ Qp hQpQ)).mpr ⟨hrx_le, hle⟩)
        have hfilt_eq : Q₁.filter (fun q ↦ r ∈ q) = Q.filter (fun q ↦ r ∈ q) := by
          ext q
          simp only [Q₁, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hqQ⟩, hrq⟩ ↦ ⟨hqQ, hrq⟩,
            fun ⟨hqQ, hrq⟩ ↦ ⟨⟨fun heq ↦ hrNotQp (heq ▸ hrq), hqQ⟩, hrq⟩⟩
        rw [fracPointMemb_eq_sum, hfilt_eq]
        have hcongr : ∑ q ∈ Q with r ∈ q, x' q = ∑ q ∈ Q with r ∈ q, xhat q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨hqQ, hrq⟩ := Finset.mem_filter.mp hq
          have hneq : q ≠ Qp := fun heq ↦ hrNotQp (heq ▸ hrq)
          have hnotp : p ∉ q := by
            intro hpq
            have hq_le := hQp_max q (Finset.mem_filter.mpr ⟨hqQ, hpq⟩)
            have hry_le := (mem_unitSquare_iff.mp hrq).2.2.2
            linarith
          simp [x', hneq, hnotp]
        rw [hcongr, ← fracPointMemb_eq_sum]
        exact hx.2 r hrS
      have hih := ih (fun r hr ↦ hS₀ r (Finset.mem_filter.mp hr).1)
        (fun q hq ↦ hQ q (Finset.mem_of_mem_erase hq)) hx'₁_cov hfloor₁
      have hcov_S₁ : IsSetCover S₁ Q₁ := by
        intro r hr
        by_contra hnone
        push Not at hnone
        have hzero : fracPointMemb r Q₁ x' = 0 := by
          rw [fracPointMemb_eq_sum]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          obtain ⟨hq1, hrq⟩ := Finset.mem_filter.mp hq
          exact (hnone q hq1 hrq).elim
        linarith [hx'₁_cov.2 r hr]
      obtain ⟨Z₁, hZ₁min, hZ₁card⟩ := exists_minSetCover hcov_S₁
      have hZ_sub : insert Qp Z₁ ⊆ Q := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact hQpQ
        · exact Finset.mem_of_mem_erase (hZ₁min.1 hq1)
      have hZ_cov : IsSetCover S₀ (insert Qp Z₁) := by
        intro r hr
        by_cases hrQp : r ∈ Qp
        · exact ⟨Qp, Finset.mem_insert_self _ _, hrQp⟩
        · obtain ⟨q, hq1, hrq⟩ := hZ₁min.2.1 r (Finset.mem_filter.mpr ⟨hr, hrQp⟩)
          exact ⟨q, Finset.mem_insert_of_mem hq1, hrq⟩
      have hmin_step : minSetCoverSize S₀ Q ≤ minSetCoverSize S₁ Q₁ + 1 := by
        calc minSetCoverSize S₀ Q
            ≤ (insert Qp Z₁).card := minSetCoverSize_le hZ_sub hZ_cov
          _ ≤ Z₁.card + 1 := Finset.card_insert_le _ _
          _ = minSetCoverSize S₁ Q₁ + 1 := by rw [hZ₁card]
      have hmin_real : (minSetCoverSize S₀ Q : ℝ) ≤ (minSetCoverSize S₁ Q₁ : ℝ) + 1 := by
        exact_mod_cast hmin_step
      linarith

/-- **Fact 2.4 (`fact-nogap`, `main.tex:316-319`)**: Exact statement for any minimum-size set cover
`Q₀ ⊆ Q` of `S₀ ⊆ S` and any fractional set cover `xhat` of `S₀`. -/
theorem fact_nogap {i j : ℤ} {S₀ : Finset (Point 2)} {Q Q₀ : Finset UnitSquare}
    {xhat : UnitSquare → ℝ}
    (hS₀ : ∀ p ∈ S₀, p ∈ closedGridCell i j)
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q)
    (hQ₀ : IsMinSetCover S₀ Q Q₀)
    (hx : IsFracSetCover S₀ Q xhat) :
    (Q₀.card : ℝ) ≤ ∑ q ∈ Q, xhat q := by
  rw [hQ₀.card_eq_minSetCoverSize]
  exact fact_nogap_minSize ⌊∑ q ∈ Q, xhat q⌋₊ hS₀ hQ hx.toNonneg le_rfl

/-- **Fact 2.5 (`fact-sqgeo`, `main.tex:357-368`)**: For three unit squares `Q⁻, Q, Q⁺` with
`Q⁻.x ≤ Q.x ≤ Q⁺.x` and `Q⁺.y ≤ Q.y ≤ Q⁻.y`, we have `Q⁻ ∩ Q⁺ ⊆ Q`. -/
theorem fact_sqgeo {Qminus Q Qplus : UnitSquare}
    (hx1 : Qminus.x ≤ Q.x) (hx2 : Q.x ≤ Qplus.x)
    (hy1 : Qplus.y ≤ Q.y) (hy2 : Q.y ≤ Qminus.y)
    {p : Point 2} (hm : p ∈ Qminus) (hp : p ∈ Qplus) :
    p ∈ Q := by
  rw [mem_unitSquare_iff] at hm hp ⊢
  exact ⟨by linarith [hp.1, hx2], by linarith [hm.2.1, hx1],
    by linarith [hm.2.2.1, hy2], by linarith [hp.2.2.2, hy1]⟩

/-- Dominance on the closed cell `(i, j)`: `q` is dominated by `q'` if
`q ∩ closedGridCell i j ⊆ q' ∩ closedGridCell i j` (`main.tex:370`). -/
@[expose] def DominatesOnCell (i j : ℤ) (q q' : UnitSquare) : Prop :=
  (q : Set (Point 2)) ∩ closedGridCell i j ⊆ (q' : Set (Point 2)) ∩ closedGridCell i j

theorem dominatesOnCell_iff_of_bl {i j : ℤ} {q q' : UnitSquare}
    (hq : mkPt2 i j ∈ q) (hq' : mkPt2 i j ∈ q') :
    DominatesOnCell i j q q' ↔ q.x ≤ q'.x ∧ q.y ≤ q'.y := by
  have hb := unitSquare_bounds_of_mem_bl hq
  constructor
  · intro hdom
    have htr_cell : mkPt2 q.x q.y ∈ closedGridCell i j :=
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
    have htr_q : mkPt2 q.x q.y ∈ q := by
      simp [mem_unitSquare_iff]
    have htr_q' := (hdom ⟨htr_q, htr_cell⟩).1
    rw [SetLike.mem_coe, mem_unitSquare_iff] at htr_q'
    simpa [mkPt2_zero, mkPt2_one] using ⟨htr_q'.2.1, htr_q'.2.2.2⟩
  · rintro ⟨hx, hy⟩ p ⟨hpq, hpc⟩
    refine ⟨?_, hpc⟩
    rw [SetLike.mem_coe, mem_unitSquare_of_bl_iff hpc hq']
    rw [SetLike.mem_coe, mem_unitSquare_of_bl_iff hpc hq] at hpq
    exact ⟨hpq.1.trans hx, hpq.2.trans hy⟩

/-- The subset `Q_max ⊆ Q` of maximal (undominated) unit squares on cell `(i, j)`
(`main.tex:371-372`). -/
noncomputable def maximalSquares (i j : ℤ) (Q : Finset UnitSquare) : Finset UnitSquare := by
  classical exact Q.filter fun q ↦ ∀ q' ∈ Q, DominatesOnCell i j q q' → q' = q

theorem mem_maximalSquares_iff {i j : ℤ} {Q : Finset UnitSquare} {q : UnitSquare} :
    q ∈ maximalSquares i j Q ↔ q ∈ Q ∧ ∀ q' ∈ Q, DominatesOnCell i j q q' → q' = q := by
  classical simp [maximalSquares]

theorem maximalSquares_subset (i j : ℤ) (Q : Finset UnitSquare) :
    maximalSquares i j Q ⊆ Q := by
  classical exact Finset.filter_subset _ _

/-- Every square in `Q` is dominated by some maximal square in `Q_max`. -/
theorem exists_maximal_dominating {i j : ℤ} {Q : Finset UnitSquare}
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q) {q : UnitSquare} (hq : q ∈ Q) :
    ∃ q' ∈ maximalSquares i j Q, DominatesOnCell i j q q' := by
  classical
  let D := Q.filter fun r ↦ DominatesOnCell i j q r
  have hDne : D.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Set.Subset.rfl⟩⟩
  obtain ⟨q', hq'D, hq'max⟩ := D.exists_max_image (fun r : UnitSquare ↦ r.x + r.y) hDne
  obtain ⟨hq'Q, hdom⟩ := Finset.mem_filter.mp hq'D
  refine ⟨q', mem_maximalSquares_iff.mpr ⟨hq'Q, fun r hrQ hdom' ↦ ?_⟩, hdom⟩
  have hrD : r ∈ D := Finset.mem_filter.mpr ⟨hrQ, hdom.trans hdom'⟩
  have hsum := hq'max r hrD
  have hxy := (dominatesOnCell_iff_of_bl (hQ q' hq'Q) (hQ r hrQ)).mp hdom'
  have hx : r.x = q'.x := by linarith
  have hy : r.y = q'.y := by linarith
  exact UnitSquare.ext hx hy

/-- **Lemma 2.6 (`main.tex:375-423`)**: In the one-corner setting, any minimum-size set cover
`Q* ⊆ Q_max` of `S` satisfies `memb(S', Q*) ≤ memb(S', x) + 2` for every fractional set cover `x`
of `S`. -/
theorem lem_onecorner_add_two {i j : ℤ} {S S' : Finset (Point 2)}
    {Q Qstar : Finset UnitSquare} {x : UnitSquare → ℝ}
    (hS : ∀ p ∈ S, p ∈ closedGridCell i j)
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q)
    (hmin : IsMinSetCover S Q Qstar)
    (hmax : Qstar ⊆ maximalSquares i j Q)
    (hx : IsFracSetCover S Q x) :
    (memb S' Qstar : ℝ) ≤ fracMemb S' Q x + 2 := by
  classical
  have hpoint : ∀ p' ∈ S', (pointMemb p' Qstar : ℝ) ≤ fracMemb S' Q x + 2 := by
    intro p' hp'
    let L : List UnitSquare := Qstar.toList.mergeSort (fun q₁ q₂ ↦ decide (q₁.x ≤ q₂.x))
    have hL_perm : L.Perm Qstar.toList := List.mergeSort_perm _ _
    have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList Qstar)
    have hL_mem : ∀ q, q ∈ L ↔ q ∈ Qstar := fun q ↦ by
      rw [hL_perm.mem_iff, Finset.mem_toList]
    have hL_sorted : L.Pairwise (fun q₁ q₂ ↦ q₁.x ≤ q₂.x) := by
      have hpw := List.pairwise_mergeSort (le := fun q₁ q₂ : UnitSquare ↦ decide (q₁.x ≤ q₂.x))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.x b.x)
        Qstar.toList
      exact hpw.imp (fun h ↦ of_decide_eq_true h)
    -- Strict monotonicity in `x` and strict anti-monotonicity in `y` along `L`.
    have hL_strict : ∀ a b : Fin L.length, a < b →
        L[a].x < L[b].x ∧ L[b].y < L[a].y := by
      intro a b hab
      have hle : L[a].x ≤ L[b].x := List.pairwise_iff_getElem.mp hL_sorted a.1 b.1 a.2 b.2 hab
      have hne : L[a] ≠ L[b] := fun heq ↦
        hab.ne ((List.nodup_iff_injective_getElem.mp hL_nodup) heq)
      have ha_max := mem_maximalSquares_iff.mp (hmax ((hL_mem _).mp (List.getElem_mem a.2)))
      have hb_max := mem_maximalSquares_iff.mp (hmax ((hL_mem _).mp (List.getElem_mem b.2)))
      have ha_bl := hQ _ ha_max.1
      have hb_bl := hQ _ hb_max.1
      have hylt : L[b].y < L[a].y := by
        by_contra hge
        push Not at hge
        have hdom : DominatesOnCell i j L[a] L[b] :=
          (dominatesOnCell_iff_of_bl ha_bl hb_bl).mpr ⟨hle, hge⟩
        exact hne (ha_max.2 _ hb_max.1 hdom).symm
      have hxlt : L[a].x < L[b].x := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hdom : DominatesOnCell i j L[b] L[a] :=
          (dominatesOnCell_iff_of_bl hb_bl ha_bl).mpr ⟨heq.symm.le, hylt.le⟩
        exact hne (hb_max.2 _ ha_max.1 hdom)
      exact ⟨hxlt, hylt⟩
    let hit : Finset (Fin L.length) := Finset.univ.filter fun idx ↦ p' ∈ L[idx]
    have hcard_hit : pointMemb p' Qstar = hit.card := by
      rw [pointMemb_eq_card_filter]
      refine (Finset.card_nbij (fun idx : Fin L.length ↦ L[idx]) ?_ ?_ ?_).symm
      · intro idx hidx
        exact Finset.mem_filter.mpr ⟨(hL_mem _).mp (List.getElem_mem idx.2),
          (Finset.mem_filter.mp hidx).2⟩
      · intro a _ b _ h
        exact List.nodup_iff_injective_getElem.mp hL_nodup h
      · intro q hq
        obtain ⟨hqS, hp'q⟩ := Finset.mem_filter.mp hq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hL_mem q).mpr hqS)
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'q⟩, rfl⟩
    rw [hcard_hit]
    by_cases hhit : hit.Nonempty
    · let im := hit.min' hhit
      let ip := hit.max' hhit
      have him_mem : im ∈ hit := Finset.min'_mem hit hhit
      have hip_mem : ip ∈ hit := Finset.max'_mem hit hhit
      have hp'_im : p' ∈ L[im] := (Finset.mem_filter.mp him_mem).2
      have hp'_ip : p' ∈ L[ip] := (Finset.mem_filter.mp hip_mem).2
      have him_le_ip : im.1 ≤ ip.1 := Finset.min'_le hit ip hip_mem
      have hcard_le_range : hit.card ≤ ip.1 - im.1 + 1 := by
        have hsub : hit.image Fin.val ⊆ Finset.Icc im.1 ip.1 := by
          intro n hn
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le hit idx hidx, Finset.le_max' hit idx hidx⟩
        calc hit.card = (hit.image Fin.val).card :=
              (Finset.card_image_of_injective hit Fin.val_injective).symm
          _ ≤ (Finset.Icc im.1 ip.1).card := Finset.card_le_card hsub
          _ = ip.1 + 1 - im.1 := Nat.card_Icc im.1 ip.1
          _ = ip.1 - im.1 + 1 := by omega
      by_cases hgap : ip.1 - im.1 ≤ 1
      · have h2 : (hit.card : ℝ) ≤ 2 := by exact_mod_cast (hcard_le_range.trans (by omega))
        linarith [fracMemb_nonneg (S' := S') (R := Q) (x := x) fun q hq ↦ (hx.1 q hq).1]
      · push Not at hgap
        -- Main case: `im.1 + 2 ≤ ip.1`.
        let R : Set (Point 2) :=
          { r : Point 2 | L[im].x < r 0 ∧ r 0 ≤ L[ip].x ∧ L[ip].y < r 1 ∧ r 1 ≤ L[im].y }
        let S₀ : Finset (Point 2) := S.filter fun r ↦ r ∈ R
        let midIdxs : Finset (Fin L.length) :=
          Finset.univ.filter fun idx ↦ im.1 < idx.1 ∧ idx.1 < ip.1
        let Q₀ : Finset UnitSquare := midIdxs.image fun idx ↦ L[idx]
        let Qout : Finset UnitSquare :=
          (Finset.univ.filter fun idx : Fin L.length ↦ idx.1 ≤ im.1 ∨ ip.1 ≤ idx.1).image
            fun idx ↦ L[idx]
        have hQ₀_card : Q₀.card = ip.1 - im.1 - 1 := by
          have hinj : Function.Injective (fun idx : Fin L.length ↦ L[idx]) :=
            fun a b h ↦ List.nodup_iff_injective_getElem.mp hL_nodup h
          have h1 : Q₀.card = midIdxs.card := Finset.card_image_of_injective midIdxs hinj
          have hbij : midIdxs.image Fin.val = Finset.Ioo im.1 ip.1 := by
            ext n
            simp only [midIdxs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ioo]
            constructor
            · rintro ⟨idx, ⟨h1, h2⟩, rfl⟩
              exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨⟨n, h2.trans ip.2⟩, ⟨h1, h2⟩, rfl⟩
          rw [h1, ← Finset.card_image_of_injective midIdxs Fin.val_injective, hbij, Nat.card_Ioo]
        have hdisj : Disjoint Q₀ Qout := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hq2
          have hab : a = b := List.nodup_iff_injective_getElem.mp hL_nodup hba.symm
          subst hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          omega
        have hunion_eq : Q₀ ∪ Qout = Qstar := by
          ext q
          simp only [Finset.mem_union, Q₀, Qout, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact (hL_mem _).mp (List.getElem_mem a.2)
          · intro hq
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hL_mem q).mpr hq)
            by_cases hmid : im.1 < idx ∧ idx < ip.1
            · exact Or.inl ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩, rfl⟩
            · have hout : idx ≤ im.1 ∨ ip.1 ≤ idx := by omega
              exact Or.inr ⟨⟨idx, hidx⟩, hout, rfl⟩
        have hQstar_card : Qstar.card = Q₀.card + Qout.card := by
          rw [← hunion_eq, Finset.card_union_of_disjoint hdisj]
        have hQ₀_sub : Q₀ ⊆ Q := by
          intro q hq
          exact hmin.1 (hunion_eq ▸ Finset.mem_union_left Qout hq)
        have hQout_sub : Qout ⊆ Q := by
          intro q hq
          exact hmin.1 (hunion_eq ▸ Finset.mem_union_right Q₀ hq)
        -- `Q₀` covers `S₀` (no square in `Qout` hits `R`).
        have hQ₀_cov : IsSetCover S₀ Q₀ := by
          intro r hr
          obtain ⟨hrS, hrR⟩ := Finset.mem_filter.mp hr
          obtain ⟨q, hqS, hrq⟩ := hmin.2.1 r hrS
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hL_mem q).mpr hqS)
          have hrq_m := mem_unitSquare_iff.mp hrq
          have hgt : im.1 < idx := by
            by_contra hle
            push Not at hle
            have hxle : L[idx].x ≤ L[im].x := by
              rcases eq_or_lt_of_le hle with heq | hlt
              · simp [heq]
              · exact (hL_strict ⟨idx, hidx⟩ im hlt).1.le
            linarith [hrR.1, hrq_m.2.1]
          have hlt : idx < ip.1 := by
            by_contra hge
            push Not at hge
            have hyle : L[idx].y ≤ L[ip].y := by
              rcases eq_or_lt_of_le hge with heq | hlt
              · simp [heq]
              · exact (hL_strict ip ⟨idx, hidx⟩ hlt).2.le
            linarith [hrR.2.2.1, hrq_m.2.2.2]
          exact ⟨L[idx], Finset.mem_image.mpr
            ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hlt⟩, rfl⟩, hrq⟩
        -- `Qout` covers `S \ S₀`.
        have hQout_cov : ∀ r ∈ S, r ∉ S₀ → ∃ q ∈ Qout, r ∈ q := by
          intro r hrS hrNot
          have hrNotR : r ∉ R := fun hR ↦ hrNot (Finset.mem_filter.mpr ⟨hrS, hR⟩)
          obtain ⟨q, hqS, hrq⟩ := hmin.2.1 r hrS
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hL_mem q).mpr hqS)
          by_cases hmid : im.1 < idx ∧ idx < ip.1
          · have h1 := hL_strict im ⟨idx, hidx⟩ hmid.1
            have h2 := hL_strict ⟨idx, hidx⟩ ip hmid.2
            have hrq_xy := (mem_unitSquare_of_bl_iff (hS r hrS)
              (hQ _ (hmin.1 hqS))).mp hrq
            have hrx_le_ip : r 0 ≤ L[ip].x := hrq_xy.1.trans h2.1.le
            have hry_le_im : r 1 ≤ L[im].y := hrq_xy.2.trans h1.2.le
            have hcases : r 0 ≤ L[im].x ∨ r 1 ≤ L[ip].y := by
              by_contra hneg
              push Not at hneg
              exact hrNotR ⟨hneg.1, hrx_le_ip, hneg.2, hry_le_im⟩
            rcases hcases with hle_im | hle_ip
            · refine ⟨L[im], Finset.mem_image.mpr
                ⟨im, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl le_rfl⟩, rfl⟩, ?_⟩
              exact (mem_unitSquare_of_bl_iff (hS r hrS)
                (hQ _ (hmin.1 ((hL_mem _).mp (List.getElem_mem im.2))))).mpr ⟨hle_im, hry_le_im⟩
            · refine ⟨L[ip], Finset.mem_image.mpr
                ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr le_rfl⟩, rfl⟩, ?_⟩
              exact (mem_unitSquare_of_bl_iff (hS r hrS)
                (hQ _ (hmin.1 ((hL_mem _).mp (List.getElem_mem ip.2))))).mpr ⟨hrx_le_ip, hle_ip⟩
          · have hout : idx ≤ im.1 ∨ ip.1 ≤ idx := by omega
            exact ⟨L[idx], Finset.mem_image.mpr
              ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩, hrq⟩
        -- Hence `Q₀` is a minimum-size set cover of `S₀` inside `Q`.
        have hQ₀_min : IsMinSetCover S₀ Q Q₀ := by
          refine ⟨hQ₀_sub, hQ₀_cov, fun Q' hQ'Q hQ'cov ↦ ?_⟩
          have hcov_all : IsSetCover S (Q' ∪ Qout) := by
            intro r hrS
            by_cases hr0 : r ∈ S₀
            · obtain ⟨q, hq, hrq⟩ := hQ'cov r hr0
              exact ⟨q, Finset.mem_union_left _ hq, hrq⟩
            · obtain ⟨q, hq, hrq⟩ := hQout_cov r hrS hr0
              exact ⟨q, Finset.mem_union_right _ hq, hrq⟩
          have hle := hmin.2.2 (Q' ∪ Qout) (Finset.union_subset hQ'Q hQout_sub) hcov_all
          have hcard_u := Finset.card_union_le Q' Qout
          omega
        -- Define `xhat` restricted to squares intersecting `R`.
        let xhat : UnitSquare → ℝ := fun q ↦
          if ((q : Set (Point 2)) ∩ R).Nonempty then x q else 0
        have hxhat_frac : IsFracSetCover S₀ Q xhat := by
          refine ⟨fun q hq ↦ ?_, fun r hr ↦ ?_⟩
          · simp only [xhat]
            split_ifs
            · exact hx.1 q hq
            · exact ⟨le_rfl, zero_le_one⟩
          · obtain ⟨hrS, hrR⟩ := Finset.mem_filter.mp hr
            rw [fracPointMemb_eq_sum]
            have hcongr : ∑ q ∈ Q with r ∈ q, xhat q = ∑ q ∈ Q with r ∈ q, x q := by
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hinter : ((q : Set (Point 2)) ∩ R).Nonempty :=
                ⟨r, (Finset.mem_filter.mp hq).2, hrR⟩
              simp [xhat, hinter]
            rw [hcongr, ← fracPointMemb_eq_sum]
            exact hx.2 r hrS
        have hnogap :=
          fact_nogap (fun r hr ↦ hS r (Finset.mem_filter.mp hr).1) hQ hQ₀_min hxhat_frac
        -- Every square `q ∈ Q` intersecting `R` satisfies `p' ∈ q`.
        have hinter_mem_p' : ∀ q ∈ Q, ((q : Set (Point 2)) ∩ R).Nonempty → p' ∈ q := by
          intro q hqQ ⟨r, hrq, hrR⟩
          have hrq_m := mem_unitSquare_iff.mp hrq
          have hq_x1 : L[im].x < q.x := lt_of_lt_of_le hrR.1 hrq_m.2.1
          have hq_y1 : L[ip].y < q.y := lt_of_lt_of_le hrR.2.2.1 hrq_m.2.2.2
          have him_max := mem_maximalSquares_iff.mp (hmax ((hL_mem _).mp (List.getElem_mem im.2)))
          have hip_max := mem_maximalSquares_iff.mp (hmax ((hL_mem _).mp (List.getElem_mem ip.2)))
          have hq_x2 : q.x ≤ L[ip].x := by
            by_contra hgt
            push Not at hgt
            have hdom : DominatesOnCell i j L[ip] q :=
              (dominatesOnCell_iff_of_bl (hQ _ hip_max.1) (hQ q hqQ)).mpr ⟨hgt.le, hq_y1.le⟩
            have heq := hip_max.2 q hqQ hdom
            rw [heq] at hgt
            exact lt_irrefl _ hgt
          have hq_y2 : q.y ≤ L[im].y := by
            by_contra hgt
            push Not at hgt
            have hdom : DominatesOnCell i j L[im] q :=
              (dominatesOnCell_iff_of_bl (hQ _ him_max.1) (hQ q hqQ)).mpr ⟨hq_x1.le, hgt.le⟩
            have heq := him_max.2 q hqQ hdom
            rw [heq] at hgt
            exact lt_irrefl _ hgt
          exact fact_sqgeo hq_x1.le hq_x2 hq_y1.le hq_y2 hp'_im hp'_ip
        have hsum_le_p' : ∑ q ∈ Q, xhat q ≤ fracPointMemb p' Q x := by
          rw [fracPointMemb_eq_sum]
          have h1 : ∑ q ∈ Q, xhat q = ∑ q ∈ Q with p' ∈ q, xhat q := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro q hqQ hnot
            have hnotp' : p' ∉ q := fun hp'q ↦ hnot (Finset.mem_filter.mpr ⟨hqQ, hp'q⟩)
            have hnointer : ¬ ((q : Set (Point 2)) ∩ R).Nonempty :=
              fun h ↦ hnotp' (hinter_mem_p' q hqQ h)
            simp [xhat, hnointer]
          rw [h1]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          simp only [xhat]
          split_ifs
          · exact le_rfl
          · exact (hx.1 q (Finset.mem_filter.mp hq).1).1
        have hcard_le_Q0 : (hit.card : ℝ) ≤ (Q₀.card : ℝ) + 2 := by
          have : hit.card ≤ Q₀.card + 2 := by omega
          exact_mod_cast this
        have hp'_le_fm := fracPointMemb_le_fracMemb (x := x) (R := Q) hp'
        linarith
    · have h0 : hit.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)
      rw [h0, Nat.cast_zero]
      linarith [fracMemb_nonneg (S' := S') (R := Q) (x := x) fun q hq ↦ (hx.1 q hq).1]
  by_cases hne : S'.Nonempty
  · obtain ⟨p', hp', heq⟩ := exists_mem_pointMemb_eq_memb (Z := Qstar) hne
    rw [← heq]
    exact hpoint p' hp'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, memb_empty_left, Nat.cast_zero]
    linarith [fracMemb_nonneg (S' := ∅) (R := Q) (x := x) fun q hq ↦ (hx.1 q hq).1]

/-! ### Reflection Symmetries for the Four Corners of a Grid Cell -/

/-- Reflection of a point in `ℝ^2` mapping corner `k` of cell `(i, j)` to corner `0` `(i, j)`. -/
@[expose] noncomputable def reflectPt (i j : ℤ) : Fin 4 → Point 2 → Point 2
  | ⟨0, _⟩, p => p
  | ⟨1, _⟩, p => mkPt2 (2 * (i : ℝ) + 1 - p 0) (p 1)
  | ⟨2, _⟩, p => mkPt2 (p 0) (2 * (j : ℝ) + 1 - p 1)
  | ⟨3, _⟩, p => mkPt2 (2 * (i : ℝ) + 1 - p 0) (2 * (j : ℝ) + 1 - p 1)

/-- Induced reflection on unit squares preserving `p ∈ q ↔ reflectPt p ∈ reflectSq q`. -/
@[expose] def reflectSq (i j : ℤ) : Fin 4 → UnitSquare → UnitSquare
  | ⟨0, _⟩, q => q
  | ⟨1, _⟩, q => ⟨2 * (i : ℝ) + 2 - q.x, q.y⟩
  | ⟨2, _⟩, q => ⟨q.x, 2 * (j : ℝ) + 2 - q.y⟩
  | ⟨3, _⟩, q => ⟨2 * (i : ℝ) + 2 - q.x, 2 * (j : ℝ) + 2 - q.y⟩

theorem reflectPt_involutive (i j : ℤ) (k : Fin 4) :
    Function.Involutive (reflectPt i j k) := by
  intro p
  fin_cases k
  · rfl
  · exact pt2_ext (by simp [reflectPt]) (by simp [reflectPt])
  · exact pt2_ext (by simp [reflectPt]) (by simp [reflectPt])
  · exact pt2_ext (by simp [reflectPt]) (by simp [reflectPt])

theorem reflectSq_involutive (i j : ℤ) (k : Fin 4) :
    Function.Involutive (reflectSq i j k) := by
  intro q
  fin_cases k <;> ext <;> simp [reflectSq]

theorem reflectPt_mem_reflectSq_iff (i j : ℤ) (k : Fin 4) (p : Point 2) (q : UnitSquare) :
    reflectPt i j k p ∈ reflectSq i j k q ↔ p ∈ q := by
  fin_cases k <;>
    simp only [reflectPt, reflectSq, mem_unitSquare_iff, mkPt2_zero, mkPt2_one] <;>
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem reflectPt_mem_closedGridCell_iff (i j : ℤ) (k : Fin 4) (p : Point 2) :
    reflectPt i j k p ∈ closedGridCell i j ↔ p ∈ closedGridCell i j := by
  fin_cases k <;>
    simp only [reflectPt, closedGridCell, Set.mem_ofPred_eq, mkPt2_zero, mkPt2_one] <;>
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem reflectPt_cellCorner (i j : ℤ) (k : Fin 4) :
    reflectPt i j k (cellCorner i j k) = mkPt2 (i : ℝ) (j : ℝ) := by
  fin_cases k
  · rfl
  · exact pt2_ext (by simp [reflectPt, cellCorner]; ring) (by simp [reflectPt, cellCorner])
  · exact pt2_ext (by simp [reflectPt, cellCorner]) (by simp [reflectPt, cellCorner]; ring)
  · exact pt2_ext (by simp [reflectPt, cellCorner]; ring) (by simp [reflectPt, cellCorner]; ring)

theorem mem_bl_reflectSq_iff (i j : ℤ) (k : Fin 4) (q : UnitSquare) :
    mkPt2 (i : ℝ) (j : ℝ) ∈ reflectSq i j k q ↔ cellCorner i j k ∈ q := by
  rw [← reflectPt_cellCorner i j k, reflectPt_mem_reflectSq_iff]

/-- Lemma 2.6 transferred via reflection to an arbitrary corner `k : Fin 4` of cell `(i, j)`. -/
theorem lem_onecorner_add_two_corner {i j : ℤ} (k : Fin 4)
    {S S' : Finset (Point 2)} {Q Qstar : Finset UnitSquare} {x : UnitSquare → ℝ}
    (hS : ∀ p ∈ S, p ∈ closedGridCell i j)
    (hQ : ∀ q ∈ Q, cellCorner i j k ∈ q)
    (hmin : IsMinSetCover S Q Qstar)
    (hmax : Qstar ⊆ maximalSquares i j Q)
    (hx : IsFracSetCover S Q x) :
    (memb S' Qstar : ℝ) ≤ fracMemb S' Q x + 2 := by
  classical
  let fP := reflectPt i j k
  let fQ := reflectSq i j k
  have hfP_inj : Function.Injective fP := (reflectPt_involutive i j k).injective
  have hfQ_inj : Function.Injective fQ := (reflectSq_involutive i j k).injective
  have hS_ref : ∀ p ∈ S.image fP, p ∈ closedGridCell i j := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    exact (reflectPt_mem_closedGridCell_iff i j k p₀).mpr (hS p₀ hp₀)
  have hQ_ref : ∀ q ∈ Q.image fQ, mkPt2 i j ∈ q := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    exact (mem_bl_reflectSq_iff i j k q₀).mpr (hQ q₀ hq₀)
  have hcov_iff : ∀ (Z : Finset UnitSquare),
      IsSetCover (S.image fP) (Z.image fQ) ↔ IsSetCover S Z := by
    intro Z
    constructor
    · intro h p hp
      obtain ⟨q', hq', hpq'⟩ := h (fP p) (Finset.mem_image_of_mem fP hp)
      obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.mp hq'
      exact ⟨q, hqZ, (reflectPt_mem_reflectSq_iff i j k p q).mp hpq'⟩
    · intro h p' hp'
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨q, hqZ, hpq⟩ := h p hpS
      exact ⟨fQ q, Finset.mem_image_of_mem fQ hqZ,
        (reflectPt_mem_reflectSq_iff i j k p q).mpr hpq⟩
  have hmin_ref : IsMinSetCover (S.image fP) (Q.image fQ) (Qstar.image fQ) := by
    refine ⟨Finset.image_subset_image hmin.1, (hcov_iff Qstar).mpr hmin.2.1,
      fun Z' hZ'Q hZ'cov ↦ ?_⟩
    let Z := Z'.image fQ
    have hZ_img : Z.image fQ = Z' := by
      ext q
      simp only [Z, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
        simpa [fQ, reflectSq_involutive i j k q'] using hq'
      · intro hq
        exact ⟨fQ q, ⟨q, hq, rfl⟩, reflectSq_involutive i j k q⟩
    have hZ_sub : Z ⊆ Q := by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨q₀, hq₀, hq₀eq⟩ := Finset.mem_image.mp (hZ'Q hq')
      simpa [← hq₀eq, fQ, reflectSq_involutive i j k q₀] using hq₀
    have hZ_cov : IsSetCover S Z := (hcov_iff Z).mp (hZ_img ▸ hZ'cov)
    calc (Qstar.image fQ).card = Qstar.card := Finset.card_image_of_injective _ hfQ_inj
      _ ≤ Z.card := hmin.2.2 Z hZ_sub hZ_cov
      _ = Z'.card := Finset.card_image_of_injective _ hfQ_inj
  have hmax_ref : Qstar.image fQ ⊆ maximalSquares i j (Q.image fQ) := by
    intro q' hq'
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hq'
    have hqmax := mem_maximalSquares_iff.mp (hmax hqS)
    refine mem_maximalSquares_iff.mpr ⟨Finset.mem_image_of_mem fQ hqmax.1, fun r' hr' hdom' ↦ ?_⟩
    obtain ⟨r, hrQ, rfl⟩ := Finset.mem_image.mp hr'
    have hdom : DominatesOnCell i j q r := by
      intro p ⟨hpq, hpc⟩
      have h1 := hdom' ⟨(reflectPt_mem_reflectSq_iff i j k p q).mpr hpq,
        (reflectPt_mem_closedGridCell_iff i j k p).mpr hpc⟩
      exact ⟨(reflectPt_mem_reflectSq_iff i j k p r).mp h1.1, hpc⟩
    rw [hqmax.2 r hrQ hdom]
  let x' : UnitSquare → ℝ := fun q ↦ x (fQ q)
  have hfrac_pt : ∀ p : Point 2, fracPointMemb (fP p) (Q.image fQ) x' = fracPointMemb p Q x := by
    intro p
    rw [fracPointMemb_eq_sum, fracPointMemb_eq_sum]
    refine (Finset.sum_nbij fQ ?_ ?_ ?_ ?_).symm
    · intro q hq
      obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem fQ hqQ,
        (reflectPt_mem_reflectSq_iff i j k p q).mpr hpq⟩
    · intro a _ b _ h
      exact hfQ_inj h
    · intro q' hq'
      obtain ⟨hq'Q, hpq'⟩ := Finset.mem_filter.mp hq'
      obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hq'Q
      exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, (reflectPt_mem_reflectSq_iff i j k p q).mp hpq'⟩, rfl⟩
    · intro q _
      simp [x', fQ, reflectSq_involutive i j k q]
  have hx_ref : IsFracSetCover (S.image fP) (Q.image fQ) x' := by
    refine ⟨fun q' hq' ↦ ?_, fun p' hp' ↦ ?_⟩
    · obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hq'
      simpa [x', fQ, reflectSq_involutive i j k q] using hx.1 q hqQ
    · obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
      rw [hfrac_pt p]
      exact hx.2 p hpS
  have hmain := lem_onecorner_add_two (S' := S'.image fP) hS_ref hQ_ref hmin_ref hmax_ref hx_ref
  have hmemb_eq : memb (S'.image fP) (Qstar.image fQ) = memb S' Qstar := by
    rw [memb_eq_sup, memb_eq_sup, Finset.sup_image]
    refine Finset.sup_congr rfl fun p' _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [pointMemb_eq_card_filter, pointMemb_eq_card_filter]
    refine (Finset.card_nbij fQ ?_ ?_ ?_).symm
    · intro q hq
      obtain ⟨hqS, hp'q⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem fQ hqS,
        (reflectPt_mem_reflectSq_iff i j k p' q).mpr hp'q⟩
    · intro a _ b _ h
      exact hfQ_inj h
    · intro q' hq'
      obtain ⟨hq'S, hp'q'⟩ := Finset.mem_filter.mp hq'
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hq'S
      exact ⟨q, Finset.mem_filter.mpr ⟨hqS, (reflectPt_mem_reflectSq_iff i j k p' q).mp hp'q'⟩, rfl⟩
  have hfm_eq : fracMemb (S'.image fP) (Q.image fQ) x' = fracMemb S' Q x := by
    by_cases hne : S'.Nonempty
    · have hne' : (S'.image fP).Nonempty := hne.image fP
      rw [fracMemb_eq_sup' hne', fracMemb_eq_sup' hne, Finset.sup'_image]
      exact Finset.sup'_congr hne rfl fun p' _ ↦ hfrac_pt p'
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  rw [hmemb_eq, hfm_eq] at hmain
  exact hmain

end Papers.arxiv_2305_03985
