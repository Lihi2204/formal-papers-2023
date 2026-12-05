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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Minimum Spanning Tree and Euclidean TSP for Pattern-Avoiding Point Sets

Formalization of Section 3.3 and Section 7 (**Observation** on `k`-increasing point sets and
**Theorem `thm:general-mst`** / **Theorem 3**) of Berendsohn, Kozma, and Opler:
- Fundamental metric inequalities `(1 / 2) * NN(P) ≤ MST(P) ≤ TSP(P) ≤ 2 * MST(P)` and
  `MStT(P) ≤ MST(P)` (`euclideanSteinerTree_le_euclideanMST`, `euclideanMST_le_euclideanTSP`,
  `euclideanTSP_le_two_mul_euclideanMST`, `euclideanTSP_le_two_mul_tree_superset`,
  `half_nearestNeighborSum_le_euclideanMST`).
- Constant tour bound `TSP(P) ≤ 4 * k` for `k`-increasing `P ⊆ [0, 1]^2`
  (`euclideanTSP_le_of_isKIncreasing`).
- Spanning tree extraction from a merge sequence (`euclideanMST_le_mergeSequence_sum`) and the
  `O(c_π * log n)` bounds for `MST(P)` and `TSP(P)` on `π`-avoiding `P ⊆ [0, 1]^2` in general
  position (`euclideanMST_le_of_avoidsPattern`, `euclideanTSP_le_of_avoidsPattern`).
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Euclidean Distance Bound Inside Axis-Parallel Rectangles -/

/-- The Euclidean distance between two points inside an axis-parallel rectangle `R` is bounded
by `R.width + R.height`. -/
theorem dist_le_width_add_height {R : AxisRect} {p q : Point2} (hp : p ∈ R) (hq : q ∈ R) :
    dist p q ≤ R.width + R.height := by
  have hw : 0 ≤ R.width := sub_nonneg.mpr R.hx
  have hh : 0 ≤ R.height := sub_nonneg.mpr R.hy
  have hw_eq : R.width = R.xMax - R.xMin := rfl
  have hh_eq : R.height = R.yMax - R.yMin := rfl
  have hdx : |xCoord p - xCoord q| ≤ R.width := by
    rw [abs_le]; constructor <;> linarith [hw_eq, hp.1, hp.2.1, hq.1, hq.2.1]
  have hdy : |yCoord p - yCoord q| ≤ R.height := by
    rw [abs_le]; constructor <;> linarith [hh_eq, hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2]
  have hdist_sq : dist p q ^ 2 = (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity),
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    rfl
  have h1 : (xCoord p - xCoord q) ^ 2 ≤ R.width ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hw])
  have h2 : (yCoord p - yCoord q) ^ 2 ≤ R.height ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hh])
  have hsq : dist p q ^ 2 ≤ (R.width + R.height) ^ 2 := by nlinarith
  nlinarith [dist_nonneg (x := p) (y := q)]

/-! ### 2. Euclidean MST, Steiner Tree, Nearest-Neighbor Sum, and TSP Tour Length -/

/-- Total Euclidean weight of a simple graph `T` on the subtype `↥P`. -/
noncomputable def euclideanGraphWeight (P : Finset Point2) (T : SimpleGraph ↥P) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩ e

theorem euclideanGraphWeight_def (P : Finset Point2) (T : SimpleGraph ↥P) :
    euclideanGraphWeight P T =
      let _inst : Fintype ↑T.edgeSet :=
        @Subtype.fintype (Sym2 ↥P) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
      ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩ e := by
  classical
  unfold euclideanGraphWeight
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

theorem euclideanGraphWeight_nonneg (P : Finset Point2) (T : SimpleGraph ↥P) :
    0 ≤ euclideanGraphWeight P T := by
  classical
  unfold euclideanGraphWeight
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; exact dist_nonneg

private theorem euclideanGraphWeight_bot (P : Finset Point2) :
    euclideanGraphWeight P ⊥ = 0 := by
  classical
  unfold euclideanGraphWeight SimpleGraph.edgeFinset
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have h1 : e ∈ (⊥ : SimpleGraph ↥P).edgeSet := Set.mem_toFinset.mp (by convert he)
  simp at h1

/-- Optimum Euclidean minimum spanning tree weight `MST(P)` over all trees `T` on `↥P`. -/
noncomputable def euclideanMST (P : Finset Point2) : ℝ :=
  sInf { w : ℝ | ∃ T : SimpleGraph ↥P, T.IsTree ∧ euclideanGraphWeight P T = w }

/-- Optimum Euclidean Steiner tree weight `MStT(P)` over all spanning trees on finite supersets
`S ⊇ P`. -/
noncomputable def euclideanSteinerTree (P : Finset Point2) : ℝ :=
  sInf { w : ℝ | ∃ S : Finset Point2, P ⊆ S ∧ S.Nonempty ∧
    ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T = w }

theorem euclideanSteinerTree_def (P : Finset Point2) :
    euclideanSteinerTree P =
      sInf { w : ℝ | ∃ S : Finset Point2, P ⊆ S ∧ S.Nonempty ∧
        ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T = w } := rfl

/-- Nearest-neighbor distance `d_x` from `x` to `P \ {x}` (or `0` if `P \ {x}` is empty). -/
noncomputable def nearestNeighborDist (P : Finset Point2) (x : Point2) : ℝ :=
  if (P.erase x).Nonempty then
    sInf { d : ℝ | ∃ y ∈ P.erase x, dist x y = d }
  else 0

theorem nearestNeighborDist_def (P : Finset Point2) (x : Point2) :
    nearestNeighborDist P x =
      if (P.erase x).Nonempty then
        sInf { d : ℝ | ∃ y ∈ P.erase x, dist x y = d }
      else 0 := rfl

/-- Total nearest-neighbor distance sum `NN(P) = ∑_{x ∈ P} d_x`. -/
noncomputable def nearestNeighborSum (P : Finset Point2) : ℝ :=
  ∑ x ∈ P, nearestNeighborDist P x

theorem nearestNeighborSum_def (P : Finset Point2) :
    nearestNeighborSum P = ∑ x ∈ P, nearestNeighborDist P x := rfl

/-- Closed Euclidean tour length of a cyclic ordering `σ : Fin n ≃ ↥P` (`n = P.card`). -/
noncomputable def cyclicTourLength (P : Finset Point2) (σ : Fin P.card ≃ ↥P) : ℝ :=
  if h : 2 ≤ P.card then
    ∑ i : Fin P.card,
      dist (σ i).val (σ ⟨(i.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩).val
  else 0

theorem cyclicTourLength_def (P : Finset Point2) (σ : Fin P.card ≃ ↥P) :
    cyclicTourLength P σ =
      if h : 2 ≤ P.card then
        ∑ i : Fin P.card,
          dist (σ i).val (σ ⟨(i.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩).val
      else 0 := rfl

/-- Optimum Euclidean traveling salesman tour length `TSP(P)`. -/
noncomputable def euclideanTSP (P : Finset Point2) : ℝ :=
  sInf { w : ℝ | ∃ σ : Fin P.card ≃ ↥P, cyclicTourLength P σ = w }

private theorem bddBelow_mstSet (P : Finset Point2) :
    BddBelow { w : ℝ | ∃ T : SimpleGraph ↥P, T.IsTree ∧ euclideanGraphWeight P T = w } :=
  ⟨0, by rintro w ⟨T, _, rfl⟩; exact euclideanGraphWeight_nonneg P T⟩

private theorem bddBelow_tspSet (P : Finset Point2) :
    BddBelow { w : ℝ | ∃ σ : Fin P.card ≃ ↥P, cyclicTourLength P σ = w } :=
  ⟨0, by
    rintro w ⟨σ, rfl⟩; unfold cyclicTourLength; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    · exact le_rfl⟩

private theorem nonempty_mstSet {P : Finset Point2} (hP : P.Nonempty) :
    { w : ℝ | ∃ T : SimpleGraph ↥P, T.IsTree ∧ euclideanGraphWeight P T = w }.Nonempty := by
  have : Nonempty ↥P := hP.to_subtype
  rcases (SimpleGraph.connected_top (V := ↥P)).exists_isTree_le with ⟨T, _, hT⟩
  exact ⟨_, T, hT, rfl⟩

private theorem isTree_of_connected_and_card_le {P : Finset Point2} (hP : P.Nonempty)
    {T : SimpleGraph ↥P} [Fintype ↑T.edgeSet]
    (hconn : T.Connected) (hcard : T.edgeFinset.card ≤ P.card - 1) :
    T.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  have : Nonempty ↥P := hP.to_subtype
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card] at h
  have heq : Fintype.card ↑T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
  rw [heq] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, heq]
  have hPpos : 1 ≤ P.card := hP.card_pos
  omega

private theorem euclideanTSP_le_zero_of_not_two_le {P : Finset Point2} (h2 : ¬ 2 ≤ P.card) :
    euclideanTSP P ≤ 0 := by
  let σ : Fin P.card ≃ ↥P :=
    (finCongr (Fintype.card_coe P).symm).trans (Fintype.equivFin ↥P).symm
  have htour0 : cyclicTourLength P σ = 0 := by
    unfold cyclicTourLength; exact dite_eq_right fun h ↦ absurd h h2
  refine (csInf_le (bddBelow_tspSet P) ⟨σ, rfl⟩).trans ?_; rw [htour0]

private theorem euclideanGraphWeight_le_sum_image {P : Finset Point2} (T : SimpleGraph ↥P)
    {ι : Type*} (s : Finset ι) (g : ι → ↥P × ↥P)
    (hsub : ∀ u v, T.Adj u v → ∃ i ∈ s, g i = (u, v) ∨ g i = (v, u)) :
    euclideanGraphWeight P T ≤ ∑ i ∈ s, dist (g i).1.val (g i).2.val := by
  classical
  unfold euclideanGraphWeight
  have hedge : T.edgeFinset ⊆ s.image fun i ↦ s((g i).1, (g i).2) := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hsub u v he with ⟨i, his, h1 | h2⟩
      · refine Finset.mem_image.mpr ⟨i, his, ?_⟩; rw [h1]
      · refine Finset.mem_image.mpr ⟨i, his, ?_⟩; rw [h2, Sym2.eq_swap]
  calc ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩ e
    _ ≤ ∑ e ∈ s.image (fun i ↦ s((g i).1, (g i).2)),
          Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩ e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hedge fun e _ _ ↦ ?_
        induction e using Sym2.ind with | _ u v => change 0 ≤ dist u.val v.val; exact dist_nonneg
    _ ≤ ∑ i ∈ s,
          Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩
            s((g i).1, (g i).2) := by
        refine Finset.sum_image_le_of_nonneg fun e _ ↦ ?_
        induction e using Sym2.ind with | _ u v => change 0 ≤ dist u.val v.val; exact dist_nonneg
    _ = ∑ i ∈ s, dist (g i).1.val (g i).2.val := Finset.sum_congr rfl fun i _ ↦ by simp

theorem euclideanSteinerTree_le_euclideanMST {P : Finset Point2} (hP : P.Nonempty) :
    euclideanSteinerTree P ≤ euclideanMST P := by
  have hbdd : BddBelow { w : ℝ | ∃ S : Finset Point2, P ⊆ S ∧ S.Nonempty ∧
      ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T = w } :=
    ⟨0, by rintro w ⟨S, _, _, T, _, rfl⟩; exact euclideanGraphWeight_nonneg S T⟩
  refine le_csInf (nonempty_mstSet hP) ?_
  rintro w ⟨T, hT, rfl⟩
  exact csInf_le hbdd ⟨P, Finset.Subset.refl _, hP, T, hT, rfl⟩

/-- Deleting the closing edge of a Hamiltonian cycle yields a spanning path (hence a spanning tree)
of weight at most the tour length: `MST(P) ≤ TSP(P)`. -/
theorem euclideanMST_le_euclideanTSP {P : Finset Point2} (hP : P.Nonempty) :
    euclideanMST P ≤ euclideanTSP P := by
  classical
  have hne_tsp : { w : ℝ | ∃ σ : Fin P.card ≃ ↥P, cyclicTourLength P σ = w }.Nonempty :=
    ⟨_, (finCongr (Fintype.card_coe P).symm).trans (Fintype.equivFin ↥P).symm, rfl⟩
  refine le_csInf hne_tsp ?_
  rintro w ⟨σ, rfl⟩
  by_cases h2 : 2 ≤ P.card
  · let T : SimpleGraph ↥P :=
      { Adj := fun u v ↦ ∃ i : Fin (P.card - 1),
          (u = σ ⟨i.val, by omega⟩ ∧ v = σ ⟨i.val + 1, by omega⟩) ∨
          (v = σ ⟨i.val, by omega⟩ ∧ u = σ ⟨i.val + 1, by omega⟩)
        symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
        loopless := ⟨fun u ⟨i, h⟩ ↦ by
          rcases h with ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩ <;>
            have hinj := Fin.mk.inj (σ.injective h2') <;> omega⟩ }
    have hconn : T.Connected := by
      have : Nonempty ↥P := hP.to_subtype
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      suffices h0 : ∀ k : ℕ, (hk : k < P.card) → T.Reachable (σ ⟨0, by omega⟩) (σ ⟨k, hk⟩) by
        have hu : T.Reachable (σ ⟨0, by omega⟩) u := by
          simpa using h0 (σ.symm u).val (σ.symm u).isLt
        have hv : T.Reachable (σ ⟨0, by omega⟩) v := by
          simpa using h0 (σ.symm v).val (σ.symm v).isLt
        exact hu.symm.trans hv
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)
    have hwt_img := euclideanGraphWeight_le_sum_image T (Finset.univ : Finset (Fin (P.card - 1)))
      (fun i ↦ (σ ⟨i.val, by omega⟩, σ ⟨i.val + 1, by omega⟩))
      (fun u v ⟨i, h⟩ ↦ ⟨i, Finset.mem_univ i, h.imp (fun ⟨hu, hv⟩ ↦ Prod.ext hu.symm hv.symm)
        (fun ⟨hv, hu⟩ ↦ Prod.ext hv.symm hu.symm)⟩)
    have hcard_le : T.edgeFinset.card ≤ P.card - 1 := by
      have hedge_sub : T.edgeFinset ⊆ (Finset.univ : Finset (Fin (P.card - 1))).image
          fun i ↦ s(σ ⟨i.val, by omega⟩, σ ⟨i.val + 1, by omega⟩) := by
        intro e he; rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Sym2.eq_swap⟩
      exact (Finset.card_le_card hedge_sub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
    have hwt_le : euclideanGraphWeight P T ≤ cyclicTourLength P σ := by
      unfold cyclicTourLength; rw [dite_eq_left h2]
      refine hwt_img.trans ?_
      let emb : Fin (P.card - 1) ↪ Fin P.card :=
        ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hsum_emb : ∑ i : Fin (P.card - 1),
          dist (σ ⟨i.val, by omega⟩).val (σ ⟨i.val + 1, by omega⟩).val =
          ∑ j ∈ Finset.univ.map emb,
            dist (σ j).val (σ ⟨(j.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩).val := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hemi : (emb i).val = i.val := rfl
        have hi_lt : i.val + 1 < P.card := by have := i.isLt; omega
        have hidx : (⟨((emb i).val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ : Fin P.card) =
            ⟨i.val + 1, hi_lt⟩ := Fin.ext (by rw [hemi]; exact Nat.mod_eq_of_lt hi_lt)
        rw [hidx]; rfl
      rw [hsum_emb]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ dist_nonneg)
    exact (csInf_le (bddBelow_mstSet P)
      ⟨T, isTree_of_connected_and_card_le hP hconn hcard_le, rfl⟩).trans hwt_le
  · have hcard1 : P.card = 1 := le_antisymm (by omega) hP.card_pos
    rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, rfl⟩
    have hsub : Subsingleton ↥({p₀} : Finset Point2) := ⟨fun u v ↦ Subtype.ext (by
      rw [Finset.mem_singleton.mp u.property, Finset.mem_singleton.mp v.property])⟩
    have htree_bot : (⊥ : SimpleGraph ↥({p₀} : Finset Point2)).IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr
        ⟨SimpleGraph.Connected.mk fun u v ↦ by rw [Subsingleton.elim u v], by simp⟩
    have htour0 : cyclicTourLength {p₀} σ = 0 := by
      unfold cyclicTourLength; exact dite_eq_right fun h ↦ absurd h h2
    rw [htour0, ← euclideanGraphWeight_bot {p₀}]; unfold euclideanMST
    exact csInf_le (bddBelow_mstSet {p₀}) ⟨⊥, htree_bot, rfl⟩

/-! ### 3. Doubling a Spanning Tree (`TSP ≤ 2 * MST`) and Nearest-Neighbor Bound (`NN / 2 ≤ MST`) -/

/-- Open polygonal path length of a list of vertices mapped into `Point2`. -/
noncomputable def listPathDist {V : Type*} (f : V → Point2) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => dist (f x) (f y) + listPathDist f (y :: xs)

/-- Closed cyclic tour length of a list of vertices mapped into `Point2`. -/
noncomputable def listCyclicDist {V : Type*} (f : V → Point2) : List V → ℝ
  | [] => 0
  | x :: xs => listPathDist f (x :: xs) + dist (f ((x :: xs).getLast (List.cons_ne_nil _ _))) (f x)

private theorem listPathDist_cons_insert {V : Type*} (f : V → Point2) (u v : V) :
    ∀ L : List V,
      listPathDist f (u :: v :: L) ≤ listPathDist f (u :: L) + 2 * dist (f v) (f u)
  | [] => by
    simp only [listPathDist, add_zero]; rw [dist_comm (f u) (f v)]
    linarith [dist_nonneg (x := f v) (y := f u)]
  | w :: ws => by
    simp only [listPathDist]; rw [dist_comm (f u) (f v)]
    linarith [dist_triangle (f v) (f u) (f w)]

private theorem listPathDist_append_eq {V : Type*} (f : V → Point2) :
    ∀ (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      listPathDist f (L₁ ++ L₂) =
        listPathDist f L₁ + dist (f (L₁.getLast h₁)) (f (L₂.head h₂)) + listPathDist f L₂
  | [], _, h₁, _ => absurd rfl h₁
  | [_], _ :: _, _, _ => by simp [listPathDist]
  | _ :: z :: xs, L₂, _, h₂ => by
    have hrec := listPathDist_append_eq f (z :: xs) L₂ (List.cons_ne_nil _ _) h₂
    simp only [List.cons_append, listPathDist, List.getLast_cons_cons] at hrec ⊢; linarith

private theorem listCyclicDist_insert_after {V : Type*} (f : V → Point2) (u v : V) :
    ∀ (L₁ L₂ : List V),
      listCyclicDist f (L₁ ++ u :: v :: L₂) ≤
        listCyclicDist f (L₁ ++ u :: L₂) + 2 * dist (f v) (f u)
  | [], [] => by
    simp only [List.nil_append, listCyclicDist, listPathDist, List.getLast_cons_cons,
      List.getLast_singleton, dist_self, add_zero, zero_add]
    rw [dist_comm (f u) (f v)]; linarith [dist_nonneg (x := f v) (y := f u)]
  | [], w :: ws => by
    simp only [List.nil_append, listCyclicDist, List.getLast_cons_cons]
    linarith [listPathDist_cons_insert f u v (w :: ws)]
  | a :: as, [] => by
    have hp1 := listPathDist_append_eq f (a :: as) [u, v] (List.cons_ne_nil _ _) (by simp)
    have hp2 := listPathDist_append_eq f (a :: as) [u] (List.cons_ne_nil _ _) (by simp)
    simp only [listCyclicDist, listPathDist, List.head_cons, add_zero] at hp1 hp2 ⊢
    change listPathDist f ((a :: as) ++ [u, v]) +
      dist (f (((a :: as) ++ [u, v]).getLast _)) (f a) ≤
      listPathDist f ((a :: as) ++ [u]) +
      dist (f (((a :: as) ++ [u]).getLast _)) (f a) + 2 * dist (f v) (f u)
    rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_append_of_ne_nil _ (by simp),
      List.getLast_cons_cons, List.getLast_singleton, List.getLast_singleton]
    rw [dist_comm (f u) (f v)] at hp1; linarith [dist_triangle (f v) (f u) (f a)]
  | a :: as, w :: ws => by
    have hp1 := listPathDist_append_eq f (a :: as) (u :: v :: w :: ws)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    have hp2 := listPathDist_append_eq f (a :: as) (u :: w :: ws)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    simp only [listCyclicDist, List.head_cons] at hp1 hp2 ⊢
    change listPathDist f ((a :: as) ++ (u :: v :: w :: ws)) +
      dist (f (((a :: as) ++ (u :: v :: w :: ws)).getLast _)) (f a) ≤
      listPathDist f ((a :: as) ++ (u :: w :: ws)) +
      dist (f (((a :: as) ++ (u :: w :: ws)).getLast _)) (f a) + 2 * dist (f v) (f u)
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons_cons, List.getLast_cons_cons, List.getLast_cons_cons]
    linarith [listPathDist_cons_insert f u v (w :: ws)]

private theorem listCyclicDist_map {V W : Type*} (g : V → W) (f : W → Point2) :
    ∀ L : List V, listCyclicDist f (L.map g) = listCyclicDist (f ∘ g) L
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, listCyclicDist, Function.comp_apply]; congr 1
    · suffices hp : ∀ K : List V, listPathDist f (K.map g) = listPathDist (f ∘ g) K from
        hp (x :: xs)
      intro K; induction K with
      | nil => rfl
      | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs =>
          change dist (f (g a)) (f (g b)) + listPathDist f ((b :: bs).map g) =
            dist (f (g a)) (f (g b)) + listPathDist (f ∘ g) (b :: bs)
          rw [ih]
    · congr 2; exact List.getLast_map (f := g) (l := x :: xs) (List.cons_ne_nil _ _)

private theorem listPathDist_nonneg {V : Type*} (f : V → Point2) :
    ∀ L : List V, 0 ≤ listPathDist f L
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: ys => add_nonneg dist_nonneg (listPathDist_nonneg f (y :: ys))

private theorem listPathDist_cons_sublist {V : Type*} (f : V → Point2) (a : V) :
    ∀ {ys xs : List V}, ys.Sublist xs → listPathDist f (a :: ys) ≤ listPathDist f (a :: xs)
  | [], [], _ => le_rfl
  | [], _ :: _, _ => add_nonneg dist_nonneg (listPathDist_nonneg f _)
  | b :: bs, x :: xs, hsub => by
    cases hsub with
    | cons _ hsub' =>
      have hrec := listPathDist_cons_sublist f x hsub'
      simp only [listPathDist] at hrec ⊢
      linarith [dist_triangle (f a) (f x) (f b)]
    | cons_cons _ hsub' =>
      have hrec := listPathDist_cons_sublist f b hsub'
      simp only [listPathDist] at hrec ⊢; linarith

private theorem listCyclicDist_sublist {V : Type*} (f : V → Point2) :
    ∀ {K₁ K₂ : List V}, K₁.Sublist K₂ → listCyclicDist f K₁ ≤ listCyclicDist f K₂
  | [], K₂, _ => by
    cases K₂ with
    | nil => exact le_rfl
    | cons x xs =>
      simp only [listCyclicDist]
      exact add_nonneg (listPathDist_nonneg f _) dist_nonneg
  | a :: as, b :: bs, hsub => by
    cases hsub with
    | cons _ hsub' =>
      cases bs with
      | nil => cases hsub'
      | cons c cs =>
        have hrec := listCyclicDist_sublist f hsub'
        simp only [listCyclicDist, listPathDist, List.getLast_cons_cons] at hrec ⊢
        have htri :
            dist (f ((c :: cs).getLast (List.cons_ne_nil c cs))) (f b) + dist (f b) (f c) ≥
              dist (f ((c :: cs).getLast (List.cons_ne_nil c cs))) (f c) :=
          dist_triangle _ _ (f c)
        linarith
    | cons_cons _ hsub' =>
      have hconcat : ∀ (r z : V) (zs : List V),
          listPathDist f (z :: zs) +
            dist (f ((z :: zs).getLast (List.cons_ne_nil z zs))) (f r) =
            listPathDist f (z :: (zs ++ [r])) := by
        intro r z zs; induction zs generalizing z with
        | nil => simp [listPathDist]
        | cons w ws ih =>
          simp only [List.cons_append, listPathDist, List.getLast_cons_cons] at ih ⊢
          linarith [ih w]
      change listPathDist f (a :: as) + dist (f ((a :: as).getLast _)) (f a) ≤
        listPathDist f (a :: bs) + dist (f ((a :: bs).getLast _)) (f a)
      rw [hconcat a a as, hconcat a a bs]
      exact listPathDist_cons_sublist f a (hsub'.append (List.Sublist.refl [a]))

private noncomputable def treeTourWeight {V : Type*} [Fintype V] (T : SimpleGraph V)
    (f : V → Point2) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun u v ↦ dist (f u) (f v), fun u v ↦ dist_comm (f u) (f v)⟩ e

private theorem exists_tree_tour_list :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n + 1 → T.IsTree → ∀ (f : V → Point2),
      ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧
        listCyclicDist f L ≤ 2 * treeTourWeight T f
  | 0, V, _, T, hcard, _, f => by
    classical
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V) with ⟨v₀⟩
    refine ⟨[v₀], List.nodup_singleton v₀, fun v ↦ by simp [Subsingleton.elim v v₀], ?_⟩
    simp only [listCyclicDist, listPathDist, List.getLast_singleton, dist_self, add_zero]
    unfold treeTourWeight
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ ?_)
    induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; exact dist_nonneg
  | n + 1, V, _, T, hcard, hT, f => by
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rcases hT.exists_vert_degree_one_of_nontrivial with ⟨v, hv_deg⟩
    rcases Finset.card_eq_one.mp (by simpa using hv_deg : (T.neighborFinset v).card = 1)
      with ⟨u, hu_nb⟩
    have huv_adj : T.Adj v u :=
      (SimpleGraph.mem_neighborFinset T v u).mp (hu_nb ▸ Finset.mem_singleton_self u)
    have huv_ne : u ≠ v := (T.ne_of_adj huv_adj).symm
    let V' := { x : V // x ≠ v }
    let T' : SimpleGraph V' := T.induce { x : V | x ≠ v }
    have hV'_card : Fintype.card V' = n + 1 := by
      have : Fintype.card V' = Fintype.card V - 1 := by simp [V', Fintype.card_subtype_compl]
      omega
    have hsub_edges : T'.edgeFinset.image (Sym2.map Subtype.val) = T.edgeFinset.erase s(v, u) := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_erase]
        constructor
        · rintro ⟨e', hadj, heq⟩; induction e' using Sym2.ind with
          | _ a' b' =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨fun h ↦ ?_, h1 ▸ h2 ▸ hadj⟩
              rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
              · exact a'.2 (h1.trans ha)
              · exact b'.2 (h2.trans hb)
            · refine ⟨fun h ↦ ?_, h1 ▸ h2 ▸ hadj.symm⟩
              rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
              · exact b'.2 (h2.trans ha)
              · exact a'.2 (h1.trans hb)
        · rintro ⟨hne_vu, hadj⟩
          have hav : a ≠ v := by
            intro hav_eq; subst a
            have hb : b ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v b).mpr hadj
            rw [hu_nb, Finset.mem_singleton] at hb
            exact hne_vu (Sym2.eq_iff.mpr (Or.inl ⟨rfl, hb⟩))
          have hbv : b ≠ v := by
            intro hbv_eq; subst b
            have ha : a ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v a).mpr hadj.symm
            rw [hu_nb, Finset.mem_singleton] at ha
            exact hne_vu (Sym2.eq_iff.mpr (Or.inr ⟨ha, rfl⟩))
          exact ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), hadj, rfl⟩
    have hinj_edges : Set.InjOn (Sym2.map (Subtype.val : V' → V)) T'.edgeFinset := by
      intro e₁ _ e₂ _ heq; induction e₁ using Sym2.ind with
      | _ a₁ b₁ => induction e₂ using Sym2.ind with
        | _ a₂ b₂ => simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff] at heq ⊢; exact heq
    have hT'_tree : T'.IsTree := by
      refine ⟨?_, hT.isAcyclic.comap (SimpleGraph.Embedding.induce (G := T) { x : V | x ≠ v }).toHom
        (SimpleGraph.Embedding.induce (G := T) { x : V | x ≠ v }).injective⟩
      have hne' : Nonempty V' := ⟨⟨u, huv_ne⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      let p := (hT.connected x.val y.val).some.bypass
      have hp : p.IsPath := (hT.connected x.val y.val).some.bypass_isPath
      have hp_ne_v : ∀ z ∈ p.support, z ≠ v := by
        intro z hz hzv; subst z
        have hex1 : ∀ {a c : V} (q : T.Walk a c),
            a ≠ c → ∃ w₁ ∈ q.support.dropLast, T.Adj w₁ c := by
          intro a c q; induction q with
          | nil => intro ha; exact absurd rfl ha
          | @cons a' b' c' hadj q' ih =>
            intro _
            by_cases hbc : b' = c'
            · subst hbc
              exact ⟨a', by simp [List.dropLast_cons_of_ne_nil
                (SimpleGraph.Walk.support_ne_nil q')], hadj⟩
            · rcases ih hbc with ⟨w₁, hw₁, hadj₁⟩
              exact ⟨w₁, by simp [List.dropLast_cons_of_ne_nil
                (SimpleGraph.Walk.support_ne_nil q'), hw₁], hadj₁⟩
        have hex2 : ∀ {b c : V} (q : T.Walk b c), b ≠ c → ∃ w₂ ∈ q.support.tail, T.Adj b w₂ := by
          intro b c q; cases q with
          | nil => intro h; exact absurd rfl h
          | @cons _ w₂ _ hadj _ => intro _; exact ⟨w₂, by simp, hadj⟩
        rcases hex1 (p.takeUntil v hz) x.2 with ⟨w₁, hw₁_mem, hadj₁⟩
        rcases hex2 (p.dropUntil v hz) y.2.symm with ⟨w₂, hw₂_mem, hadj₂⟩
        have hw₁_eq : w₁ = u := by
          have hm : w₁ ∈ T.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset T v w₁).mpr hadj₁.symm
          rwa [hu_nb, Finset.mem_singleton] at hm
        have hw₂_eq : w₂ = u := by
          have hm : w₂ ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v w₂).mpr hadj₂
          rwa [hu_nb, Finset.mem_singleton] at hm
        have hnd : ((p.takeUntil v hz).support ++ (p.dropUntil v hz).support.tail).Nodup := by
          rw [← SimpleGraph.Walk.support_append, p.take_spec hz]; exact hp.support_nodup
        exact (List.nodup_append.mp hnd).2.2 w₁ (List.dropLast_subset _ hw₁_mem)
          w₂ hw₂_mem (hw₁_eq.trans hw₂_eq.symm)
      have hlift : ∀ {a b : V} (q : T.Walk a b),
          (∀ z ∈ q.support, z ≠ v) → ∃ (ha : a ≠ v) (hb : b ≠ v), T'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q; induction q with
        | nil => intro hq; exact ⟨hq _ (by simp), hq _ (by simp), SimpleGraph.Reachable.refl _⟩
        | @cons a' b' c' hadj q' ih =>
          intro hq; have ha' : a' ≠ v := hq a' (by simp)
          rcases ih (fun z hz ↦ hq z (by simp [hz])) with ⟨hb', hc', hreach'⟩
          have hadj' : T'.Adj ⟨a', ha'⟩ ⟨b', hb'⟩ := hadj
          exact ⟨ha', hc', (SimpleGraph.Adj.reachable hadj').trans hreach'⟩
      rcases hlift p hp_ne_v with ⟨_, _, hreach⟩; exact hreach
    rcases exists_tree_tour_list n T' hV'_card hT'_tree (fun x : V' ↦ f x.val) with
      ⟨L', hL'_nodup, hL'_mem, hL'_wt⟩
    let u' : V' := ⟨u, huv_ne⟩
    rcases List.append_of_mem (hL'_mem u') with ⟨L₁', L₂', rfl⟩
    let L : List V := L₁'.map Subtype.val ++ u :: v :: L₂'.map Subtype.val
    refine ⟨L, ?_, ?_, ?_⟩
    · have hL'_nd : (L₁' ++ u' :: L₂').Nodup := hL'_nodup
      rw [List.nodup_append, List.nodup_cons] at hL'_nd
      rcases hL'_nd with ⟨hnd1, ⟨hu'_not2, hnd2⟩, hdisj⟩
      dsimp only [L]; rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
      refine ⟨hnd1.map Subtype.val_injective, ⟨?_, ⟨?_, hnd2.map Subtype.val_injective⟩⟩, ?_⟩
      · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        exact ⟨huv_ne, fun x hx hxu ↦ hu'_not2 ((Subtype.ext hxu : x = u') ▸ hx)⟩
      · simp only [List.mem_map, not_exists, not_and]; exact fun x _ hx ↦ x.property hx
      · intro a ha b hb hab; subst hab
        simp only [List.mem_cons, List.mem_map] at ha hb
        rcases ha with ⟨x₁, hx₁, rfl⟩
        rcases hb with hxu | hxv | ⟨x₂, hx₂, hxeq⟩
        · exact hdisj x₁ hx₁ u' List.mem_cons_self (Subtype.ext hxu)
        · exact x₁.property hxv
        · exact hdisj x₁ hx₁ x₂ (List.mem_cons_of_mem u' hx₂) (Subtype.ext hxeq.symm)
    · intro x; dsimp only [L]; simp only [List.mem_append, List.mem_map, List.mem_cons]
      by_cases hxv : x = v
      · subst hxv; exact Or.inr (Or.inr (Or.inl rfl))
      · rcases by simpa using hL'_mem ⟨x, hxv⟩ with h1 | h2 | h3
        · exact Or.inl ⟨⟨x, hxv⟩, h1, rfl⟩
        · exact Or.inr (Or.inl (congrArg Subtype.val h2))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨x, hxv⟩, h3, rfl⟩))
    · have hcyc_le : listCyclicDist f L ≤
          listCyclicDist (fun x : V' ↦ f x.val) (L₁' ++ u' :: L₂') + 2 * dist (f v) (f u) := by
        have hm := listCyclicDist_map (Subtype.val : V' → V) f (L₁' ++ u' :: L₂')
        rw [List.map_append, List.map_cons] at hm
        change listCyclicDist f (L₁'.map Subtype.val ++ u :: L₂'.map Subtype.val) =
          listCyclicDist (fun x : V' ↦ f x.val) (L₁' ++ u' :: L₂') at hm
        rw [← hm]
        exact listCyclicDist_insert_after f u v (L₁'.map Subtype.val) (L₂'.map Subtype.val)
      have hsum_eq : treeTourWeight T f =
          treeTourWeight T' (fun x : V' ↦ f x.val) + dist (f v) (f u) := by
        unfold treeTourWeight
        have huv_mem : s(v, u) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv_adj
        rw [← Finset.add_sum_erase _ _ huv_mem, add_comm]
        congr 1; rw [← hsub_edges, Finset.sum_image hinj_edges]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ a b => simp
      linarith

private theorem listPathDist_eq_sum_getElem {V : Type*} (f : V → Point2) :
    ∀ (x : V) (xs : List V),
      listPathDist f (x :: xs) = ∑ i : Fin xs.length,
        dist (f ((x :: xs)[i.val]'(by simp))) (f ((x :: xs)[i.val + 1]'(by simp)))
  | _, [] => by simp [listPathDist]
  | x, y :: ys => by
    rw [listPathDist, listPathDist_eq_sum_getElem f y ys]
    exact (Fin.sum_univ_succ fun i : Fin (y :: ys).length ↦
      dist (f ((x :: y :: ys)[i.val]'(by simp)))
        (f ((x :: y :: ys)[i.val + 1]'(by have := i.isLt; simp at this ⊢; omega)))).symm

/-- Convert a duplicate-free list covering all elements of `↥P` (`2 ≤ P.card`) into a cyclic
bijection `σ : Fin P.card ≃ ↥P` with the exact same cyclic tour length. -/
theorem cyclicTourLength_of_nodup_list {P : Finset Point2} (h2 : 2 ≤ P.card)
    (L : List ↥P) (hnodup : L.Nodup) (hmem : ∀ u : ↥P, u ∈ L) :
    ∃ σ : Fin P.card ≃ ↥P, cyclicTourLength P σ = listCyclicDist Subtype.val L := by
  have hlen : L.length = P.card := by
    have hset : L.toFinset = Finset.univ := by ext u; simp [hmem u]
    rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_univ, Fintype.card_coe]
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  let σ : Fin P.card ≃ ↥P := Equiv.ofBijective (fun i : Fin P.card ↦ L[i.val]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj (@hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)),
        by simp⟩)
  refine ⟨σ, ?_⟩
  unfold cyclicTourLength; rw [dite_eq_left h2]
  cases L with
  | nil => simp at hlen; omega
  | cons x xs =>
    have hcard_eq : P.card = xs.length + 1 := by simpa using hlen.symm
    rw [← Equiv.sum_comp (finCongr hcard_eq.symm), Fin.sum_univ_castSucc, listCyclicDist,
      listPathDist_eq_sum_getElem Subtype.val x xs]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmod : (i.val + 1) % P.card = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [σ, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast, Fin.val_castSucc, hmod]
    · have hmod : (xs.length + 1) % P.card = 0 := by rw [← hcard_eq, Nat.mod_self]
      have hlast : (x :: xs).getLast (List.cons_ne_nil x xs) =
          (x :: xs)[xs.length]'(by simp) := by
        rw [List.getLast_eq_getElem]; simp
      simp only [σ, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast, Fin.val_last,
        hmod, hlast]
      rfl

private theorem filterMap_sublist_map {α β : Type*} (p : α → Bool) (f : α → β) :
    ∀ L : List α,
      (L.filterMap fun a ↦ if p a then some (f a) else none).Sublist (L.map f)
  | [] => List.Sublist.slnil
  | a :: as => by
    simp only [List.filterMap_cons, List.map_cons]
    cases p a
    · exact List.Sublist.cons _ (filterMap_sublist_map p f as)
    · exact List.Sublist.cons_cons _ (filterMap_sublist_map p f as)

private theorem map_val_filterMap_mem {P S : Finset Point2} [DecidablePred (· ∈ P)] :
    ∀ L : List ↥S,
      (L.filterMap fun u : ↥S ↦ if h : u.val ∈ P then some (⟨u.val, h⟩ : ↥P) else none).map
        Subtype.val =
      L.filterMap fun u : ↥S ↦ if decide (u.val ∈ P) then some u.val else none
  | [] => rfl
  | u :: us => by
    simp only [List.filterMap_cons]
    by_cases hu : u.val ∈ P
    · simp [hu, map_val_filterMap_mem us]
    · simp [hu, map_val_filterMap_mem us]

/-- Doubling any spanning tree on a finite superset `S ⊇ P` and shortcutting onto `P` yields a
TSP tour on `P` of length at most `2 * euclideanGraphWeight S T`. -/
theorem euclideanTSP_le_two_mul_tree_superset {P S : Finset Point2} (hPS : P ⊆ S)
    {T : SimpleGraph ↥S} (hT : T.IsTree) :
    euclideanTSP P ≤ 2 * euclideanGraphWeight S T := by
  classical
  by_cases hcard2 : 2 ≤ P.card
  · have hSne : S.Nonempty := (Finset.card_pos.mp (by omega : 0 < P.card)).mono hPS
    have hScard : 1 ≤ S.card := hSne.card_pos
    have hcard_eq : Fintype.card ↥S = (S.card - 1) + 1 := by rw [Fintype.card_coe]; omega
    rcases exists_tree_tour_list (S.card - 1) T hcard_eq hT Subtype.val with
      ⟨LS, hLS_nodup, hLS_mem, hLS_wt⟩
    let LP : List ↥P := LS.filterMap fun u : ↥S ↦ if h : u.val ∈ P then some ⟨u.val, h⟩ else none
    have hLP_nodup : LP.Nodup := hLS_nodup.filterMap fun a b x ha hb ↦ by
      split_ifs at ha with haP
      · split_ifs at hb with hbP
        · simp only [Option.mem_def, Option.some.injEq] at ha hb
          exact Subtype.ext (congrArg (Subtype.val : ↥P → Point2) (ha.trans hb.symm))
        · simp at hb
      · simp at ha
    have hLP_mem : ∀ x : ↥P, x ∈ LP := fun x ↦
      List.mem_filterMap.mpr ⟨⟨x.val, hPS x.2⟩, hLS_mem _, by simp [x.2]⟩
    have hsub_map : (LP.map Subtype.val).Sublist (LS.map Subtype.val) := by
      rw [map_val_filterMap_mem LS]
      exact filterMap_sublist_map (fun u : ↥S ↦ decide (u.val ∈ P)) Subtype.val LS
    have hLP_dist : listCyclicDist Subtype.val LP ≤ listCyclicDist Subtype.val LS := by
      have h1 := listCyclicDist_map (Subtype.val : ↥P → Point2) id LP
      have h2 := listCyclicDist_map (Subtype.val : ↥S → Point2) id LS
      simp only [Function.comp_def, id_eq] at h1 h2
      rw [← h1, ← h2]; exact listCyclicDist_sublist id hsub_map
    rcases cyclicTourLength_of_nodup_list hcard2 LP hLP_nodup hLP_mem with ⟨σ, hσ⟩
    refine (csInf_le (bddBelow_tspSet P) ⟨σ, rfl⟩).trans ?_
    rw [hσ]; exact hLP_dist.trans hLS_wt
  · exact (euclideanTSP_le_zero_of_not_two_le hcard2).trans
      (mul_nonneg (by norm_num) (euclideanGraphWeight_nonneg S T))

/-- **Section 7 inequality (`TSP(P) ≤ 2 * MST(P)`)**: doubling any spanning tree of `P` and
shortcutting via the triangle inequality yields a tour of length at most `2 * MST(P)`. -/
theorem euclideanTSP_le_two_mul_euclideanMST {P : Finset Point2} (hP : P.Nonempty) :
    euclideanTSP P ≤ 2 * euclideanMST P := by
  suffices h : euclideanTSP P / 2 ≤ euclideanMST P by linarith
  refine le_csInf (nonempty_mstSet hP) ?_
  rintro w ⟨T, hT, rfl⟩
  have h2 := euclideanTSP_le_two_mul_tree_superset (Finset.Subset.refl P) hT
  linarith

/-- **Section 7 inequality (`(1 / 2) * NN(P) ≤ MST(P)`)**: in any spanning tree of `P` (`|P| ≥ 2`),
each vertex has an incident edge of length at least its nearest-neighbor distance, and summing over
all vertices counts each tree edge at most twice. -/
theorem half_nearestNeighborSum_le_euclideanMST {P : Finset Point2} (hP : P.Nonempty) :
    (1 / 2 : ℝ) * nearestNeighborSum P ≤ euclideanMST P := by
  classical
  refine le_csInf (nonempty_mstSet hP) ?_
  rintro w ⟨T, hT, rfl⟩
  by_cases h2 : 2 ≤ P.card
  · have hdeg_pos : ∀ u : ↥P, ∃ v : ↥P, T.Adj u v := by
      intro u
      have hnt : Nontrivial ↥P :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
      rcases exists_ne u with ⟨w', hw'⟩
      rcases hT.connected u w' with ⟨p⟩
      cases p with | nil => exact absurd rfl hw' | @cons _ v _ hadj _ => exact ⟨v, hadj⟩
    let pickEdge : ↥P → Sym2 ↥P := fun u ↦ s(u, Classical.choose (hdeg_pos u))
    have hpick_mem : ∀ u : ↥P, pickEdge u ∈ T.edgeFinset := fun u ↦
      SimpleGraph.mem_edgeFinset.mpr (Classical.choose_spec (hdeg_pos u))
    have hnn_le : ∀ u : ↥P, nearestNeighborDist P u.val ≤
        Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ (pickEdge u) := by
      intro u; let v := Classical.choose (hdeg_pos u)
      have hv_erase : v.val ∈ P.erase u.val :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr
          (T.ne_of_adj (Classical.choose_spec (hdeg_pos u))).symm, v.property⟩
      unfold nearestNeighborDist; split_ifs with hne
      · have hbdd : BddBelow { d : ℝ | ∃ y ∈ P.erase u.val, dist u.val y = d } :=
          ⟨0, by rintro d ⟨y, _, rfl⟩; exact dist_nonneg⟩
        simpa [pickEdge, v] using csInf_le hbdd ⟨v.val, hv_erase, rfl⟩
      · exact absurd ⟨v.val, hv_erase⟩ hne
    have hfiber_card : ∀ e ∈ T.edgeFinset,
        ((Finset.univ : Finset ↥P).filter fun u ↦ pickEdge u = e).card ≤ 2 := by
      intro e _; induction e using Sym2.ind with
      | _ a b =>
        calc ((Finset.univ : Finset ↥P).filter fun u ↦ pickEdge u = s(a, b)).card
          _ ≤ ({a, b} : Finset ↥P).card := Finset.card_le_card fun u hu ↦ by
              have heq := (Finset.mem_filter.mp hu).2
              simp only [pickEdge, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          _ ≤ 2 := Finset.card_le_two
    have hbound : nearestNeighborSum P ≤ 2 * euclideanGraphWeight P T := by
      unfold nearestNeighborSum; rw [← Finset.sum_coe_sort P (nearestNeighborDist P)]
      calc ∑ u : ↥P, nearestNeighborDist P u.val
        _ ≤ ∑ u : ↥P, Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩
              (pickEdge u) := Finset.sum_le_sum fun u _ ↦ hnn_le u
        _ = ∑ e ∈ T.edgeFinset, ∑ u ∈ (Finset.univ : Finset ↥P).filter (fun u ↦ pickEdge u = e),
              Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩
                (pickEdge u) := by
              rw [← Finset.sum_fiberwise_of_maps_to (fun u _ ↦ hpick_mem u)]
        _ ≤ ∑ e ∈ T.edgeFinset,
              2 * Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ e := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              have hcongr : ∑ u ∈ (Finset.univ : Finset ↥P).filter (fun u ↦ pickEdge u = e),
                    Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩
                      (pickEdge u) =
                  ((Finset.univ : Finset ↥P).filter (fun u ↦ pickEdge u = e)).card •
                    Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ e := by
                rw [← Finset.sum_const]
                exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
              rw [hcongr, nsmul_eq_mul]
              have hw_nonneg : 0 ≤ Sym2.lift
                  ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ e := by
                induction e using Sym2.ind with
                | _ a b => simp only [Sym2.lift_mk]; exact dist_nonneg
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card e he) hw_nonneg
        _ = 2 * euclideanGraphWeight P T := by rw [← Finset.mul_sum]; rfl
    linarith
  · have hcard1 : P.card = 1 := le_antisymm (by omega) hP.card_pos
    rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, rfl⟩
    simp [nearestNeighborSum, nearestNeighborDist]; linarith [euclideanGraphWeight_nonneg {p₀} T]

/-! ### 4. Observation (`L1176`): Constant TSP Bound for `k`-Increasing Point Sets -/

private def antiDiagLt (p q : Point2) : Prop :=
  xCoord p < xCoord q ∧ yCoord q < yCoord p

private theorem exists_minimal_antiDiagLt [DecidableRel antiDiagLt] (P : Finset Point2) :
    ∀ (m : ℕ) (p : Point2), p ∈ P →
      (P.filter fun q ↦ antiDiagLt q p).card ≤ m →
      ∃ q ∈ P, (∀ r ∈ P, ¬ antiDiagLt r q) ∧ (q = p ∨ antiDiagLt q p) := by
  intro m; induction m with
  | zero =>
    intro p hp hcard
    refine ⟨p, hp, fun r hr hrp ↦ ?_, Or.inl rfl⟩
    have hmem : r ∈ P.filter (fun q ↦ antiDiagLt q p) := Finset.mem_filter.mpr ⟨hr, hrp⟩
    have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
  | succ m ih =>
    intro p hp hcard
    by_cases hmin : ∀ r ∈ P, ¬ antiDiagLt r p
    · exact ⟨p, hp, hmin, Or.inl rfl⟩
    · push Not at hmin; rcases hmin with ⟨q, hqP, hqp⟩
      have hsub : (P.filter fun r ↦ antiDiagLt r q) ⊂ (P.filter fun r ↦ antiDiagLt r p) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
        · rcases Finset.mem_filter.mp hr with ⟨hrP, hrq⟩
          exact Finset.mem_filter.mpr ⟨hrP, lt_trans hrq.1 hqp.1, lt_trans hqp.2 hrq.2⟩
        · have hq_in : q ∈ P.filter fun r ↦ antiDiagLt r p := Finset.mem_filter.mpr ⟨hqP, hqp⟩
          rw [← heq] at hq_in; exact lt_irrefl _ (Finset.mem_filter.mp hq_in).2.1
      have hlt := Finset.card_lt_card hsub
      rcases ih q hqP (by omega) with ⟨w, hwP, hwmin, rfl | hwlt⟩
      · exact ⟨w, hwP, hwmin, Or.inr hqp⟩
      · exact ⟨w, hwP, hwmin, Or.inr ⟨lt_trans hwlt.1 hqp.1, lt_trans hqp.2 hwlt.2⟩⟩

private theorem exists_monotone_chain_partition :
    ∀ (k : ℕ) (P : Finset Point2), IsKIncreasingPointSet k P →
      ∃ chains : List (List Point2),
        chains.length ≤ k ∧
        (∀ C ∈ chains, C ≠ [] ∧ C.Pairwise (fun p q ↦ xCoord p ≤ xCoord q ∧ yCoord p ≤ yCoord q)) ∧
        chains.flatten.Nodup ∧ (∀ p, p ∈ chains.flatten ↔ p ∈ P)
  | 0, P, hk => by
    have hPempty : P = ∅ := by
      by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
      apply hk; refine ⟨fun _ : Fin 1 ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd hij (by omega),
        fun i j ↦ ?_⟩
      fin_cases i; fin_cases j; simp
    subst hPempty
    exact ⟨[], le_rfl, fun _ h ↦ absurd h (by simp), List.nodup_nil, fun p ↦ by simp⟩
  | k + 1, P, hk => by
    classical
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · exact ⟨[], Nat.zero_le _, fun _ h ↦ absurd h (by simp), List.nodup_nil, fun p ↦ by simp⟩
    · let M : Finset Point2 := P.filter fun p ↦ ∀ q ∈ P, ¬ antiDiagLt q p
      have hMne : M.Nonempty := by
        rcases hPne with ⟨p₀, hp₀⟩
        rcases exists_minimal_antiDiagLt P P.card p₀ hp₀ (by convert Finset.card_filter_le _ _) with
          ⟨q, hqP, hqmin, _⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqmin⟩⟩
      let toKey : Point2 → ℝ ×ₗ ℝ := fun p ↦ toLex (xCoord p, yCoord p)
      let fromKey : ℝ ×ₗ ℝ → Point2 := fun x ↦ mkPoint2 (ofLex x).1 (ofLex x).2
      have hfk_tk : ∀ p : Point2, fromKey (toKey p) = p := fun p ↦ mkPoint2_xCoord_yCoord p
      let C : List Point2 := ((M.image toKey).sort (· ≤ ·)).map fromKey
      have hmem_C : ∀ p : Point2, p ∈ C ↔ p ∈ M := by
        intro p; simp only [C, List.mem_map, Finset.mem_sort, Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨q, hqM, rfl⟩, rfl⟩; rwa [hfk_tk],
          fun hpM ↦ ⟨toKey p, ⟨p, hpM, rfl⟩, hfk_tk p⟩⟩
      have hC_ne : C ≠ [] := by
        intro hnil; rcases hMne with ⟨m, hm⟩
        have hmem := (hmem_C m).mpr hm; rw [hnil] at hmem; exact List.not_mem_nil hmem
      have hC_nodup : C.Nodup := by
        refine ((M.image toKey).sort_nodup (· ≤ ·)).map fun a b hab ↦ ?_
        have hx := congrArg xCoord hab; have hy := congrArg yCoord hab
        simp only [fromKey, xCoord_mkPoint2, yCoord_mkPoint2] at hx hy
        exact ofLex.injective (Prod.ext hx hy)
      have hC_pair : C.Pairwise (fun p q ↦ xCoord p ≤ xCoord q ∧ yCoord p ≤ yCoord q) := by
        rw [List.pairwise_map]
        refine ((M.image toKey).pairwise_sort (· ≤ ·)).imp_of_mem fun {a b} ha hb hab ↦ ?_
        rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp ha) with ⟨p, hpM, rfl⟩
        rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hb) with ⟨q, hqM, rfl⟩
        rw [hfk_tk, hfk_tk]
        have hnot_pq : ¬ antiDiagLt p q :=
          (Finset.mem_filter.mp hqM).2 p (Finset.mem_filter.mp hpM).1
        rcases Prod.Lex.le_iff.mp hab with hlt | ⟨hx, hy⟩
        · refine ⟨le_of_lt hlt, ?_⟩
          by_contra hy_gt; push Not at hy_gt; exact hnot_pq ⟨hlt, hy_gt⟩
        · exact ⟨le_of_eq hx, hy⟩
      have hPM_av : IsKIncreasingPointSet k (P \ M) := by
        rintro ⟨f, hfPM, hfx, hfy⟩
        have hf0_notM : f 0 ∉ M := (Finset.mem_sdiff.mp (hfPM 0)).2
        have hex : ∃ m ∈ P, antiDiagLt m (f 0) := by
          by_contra hno; push Not at hno
          exact hf0_notM (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hfPM 0)).1, hno⟩)
        rcases hex with ⟨m, hmP, hm_lt⟩
        apply hk
        refine ⟨Fin.cons m f, fun i ↦ Fin.cases hmP (fun i' ↦ (Finset.mem_sdiff.mp (hfPM i')).1) i,
          fun i j hij ↦ ?_, fun i j ↦ ?_⟩
        · cases i using Fin.cases with
          | zero => cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j'' =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              rcases eq_or_lt_of_le (Fin.zero_le j'') with rfl | hjpos
              · exact hm_lt.1
              · exact lt_trans hm_lt.1 (hfx 0 j'' hjpos)
          | succ i' => cases j using Fin.cases with
            | zero => exact absurd hij (by simp)
            | succ j'' => exact hfx i' j'' (by simpa [Fin.succ_lt_succ_iff] using hij)
        · have hy_bound : ∀ j'' : Fin (k + 1), yCoord (f j'') < yCoord m := by
            intro j''; rcases eq_or_lt_of_le (Fin.zero_le j'') with rfl | hjpos
            · exact hm_lt.2
            · have h0j : (revPerm (k + 1)) j'' < (revPerm (k + 1)) 0 := by
                change j''.rev < (0 : Fin (k + 1)).rev
                simp only [Fin.lt_def, Fin.val_rev]
                have := j''.isLt; omega
              exact lt_trans ((hfy j'' 0).mpr h0j) hm_lt.2
          cases i using Fin.cases with
          | zero => cases j using Fin.cases with
            | zero => simp
            | succ j'' =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hrev : (revPerm (k + 2)) j''.succ < (revPerm (k + 2)) 0 := by
                change j''.succ.rev < (0 : Fin (k + 2)).rev
                rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; simp
              exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt (hy_bound j''))),
                fun h ↦ absurd h (not_lt.mpr (le_of_lt hrev))⟩
          | succ i' => cases j using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hrev : (revPerm (k + 2)) i'.succ < (revPerm (k + 2)) 0 := by
                change i'.succ.rev < (0 : Fin (k + 2)).rev
                rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; simp
              exact ⟨fun _ ↦ hrev, fun _ ↦ hy_bound i'⟩
            | succ j'' =>
              simp only [Fin.cons_succ]; rw [hfy i' j'']
              change i'.rev < j''.rev ↔ i'.succ.rev < j''.succ.rev
              simp only [Fin.lt_def, Fin.val_rev, Fin.val_succ]
              have := i'.isLt; have := j''.isLt; omega
      rcases exists_monotone_chain_partition k (P \ M) hPM_av with
        ⟨chains', hlen', hchains', hnd', hmem'⟩
      refine ⟨C :: chains', by simp; omega, fun D hD ↦ ?_, ?_, fun p ↦ ?_⟩
      · rcases List.mem_cons.mp hD with rfl | hD'
        · exact ⟨hC_ne, hC_pair⟩
        · exact hchains' D hD'
      · simp only [List.flatten_cons, List.nodup_append]
        refine ⟨hC_nodup, hnd', fun p hpC q hqF hpq ↦ ?_⟩
        subst hpq; exact (Finset.mem_sdiff.mp ((hmem' p).mp hqF)).2 ((hmem_C p).mp hpC)
      · simp only [List.flatten_cons, List.mem_append, hmem_C, hmem', Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hm ↦ (Finset.mem_filter.mp hm).1) And.left,
          fun hp ↦ if hm : p ∈ M then Or.inl hm else Or.inr ⟨hp, hm⟩⟩

private theorem monotone_chain_pathDist_le {C : List Point2} (hC_ne : C ≠ [])
    (hC_pair : C.Pairwise (fun p q ↦ xCoord p ≤ xCoord q ∧ yCoord p ≤ yCoord q))
    (hC_01 : ∀ p ∈ C, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1) :
    listPathDist id C ≤ 2 := by
  suffices hg : ∀ (M : List Point2) (hM : M ≠ []),
      M.Pairwise (fun a b ↦ xCoord a ≤ xCoord b ∧ yCoord a ≤ yCoord b) →
      listPathDist id M ≤
        (xCoord (M.getLast hM) - xCoord (M.head hM)) +
        (yCoord (M.getLast hM) - yCoord (M.head hM)) by
    have h := hg C hC_ne hC_pair
    have hh := hC_01 (C.head hC_ne) (List.head_mem hC_ne)
    have hl := hC_01 (C.getLast hC_ne) (List.getLast_mem hC_ne)
    linarith [hh.1.1, hh.2.1, hl.1.2, hl.2.2]
  intro M; induction M with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro _ hpM; cases as with
    | nil => simp [listPathDist]
    | cons b bs =>
      rw [List.pairwise_cons] at hpM; have hab := hpM.1 b List.mem_cons_self
      have hd : dist a b ≤ (xCoord b - xCoord a) + (yCoord b - yCoord a) :=
        dist_le_width_add_height
          (R := ⟨xCoord a, xCoord b, yCoord a, yCoord b, hab.1, hab.2⟩)
          ⟨le_rfl, hab.1, le_rfl, hab.2⟩ ⟨hab.1, le_rfl, hab.2, le_rfl⟩
      have hrec := ih (List.cons_ne_nil b bs) hpM.2
      simp only [listPathDist, id_eq, List.head_cons, List.getLast_cons_cons] at hrec ⊢; linarith

private theorem chains_flatten_pathDist_le :
    ∀ (chains : List (List Point2)),
      chains.flatten ≠ [] →
      (∀ C ∈ chains, C ≠ [] ∧ C.Pairwise (fun p q ↦ xCoord p ≤ xCoord q ∧ yCoord p ≤ yCoord q)) →
      (∀ p ∈ chains.flatten, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1) →
      listPathDist id chains.flatten ≤ 4 * (chains.length : ℝ) - 2
  | [], hne, _, _ => absurd rfl hne
  | C :: Cs, _, hchains, h01 => by
    rcases hchains C List.mem_cons_self with ⟨hC_ne, hC_pair⟩
    have hC_01 : ∀ p ∈ C, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1 :=
      fun p hp ↦ h01 p (List.mem_flatten.mpr ⟨C, List.mem_cons_self, hp⟩)
    have hC_path := monotone_chain_pathDist_le hC_ne hC_pair hC_01
    cases hCs : Cs.flatten with
    | nil =>
      simp only [List.flatten_cons, hCs, List.append_nil, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have hlen_nn : (0 : ℝ) ≤ (Cs.length : ℝ) := Nat.cast_nonneg _; linarith
    | cons y ys =>
      have hCs_ne : Cs.flatten ≠ [] := by rw [hCs]; exact List.cons_ne_nil y ys
      have hCs_01 : ∀ p ∈ Cs.flatten, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1 :=
        fun p hp ↦ h01 p (by simp [hp])
      have hrec := chains_flatten_pathDist_le Cs hCs_ne
        (fun D hD ↦ hchains D (List.mem_cons_of_mem C hD)) hCs_01
      have hp1 := hC_01 _ (List.getLast_mem hC_ne)
      have hp2 := hCs_01 _ (List.head_mem hCs_ne)
      have hj : dist (C.getLast hC_ne) (Cs.flatten.head hCs_ne) ≤ (1 - 0) + (1 - 0) :=
        dist_le_width_add_height
          (R := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩)
          ⟨hp1.1.1, hp1.1.2, hp1.2.1, hp1.2.2⟩ ⟨hp2.1.1, hp2.1.2, hp2.2.1, hp2.2.2⟩
      rw [List.flatten_cons, listPathDist_append_eq id C Cs.flatten hC_ne hCs_ne]
      simp only [id_eq, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- **Observation (Section 3.3, L1176)**: If `P ⊆ [0, 1]^2` is `k`-increasing (i.e., avoids the
decreasing pattern `D_{k+1}`), then `TSP(P) ≤ 4 * k`. -/
theorem euclideanTSP_le_of_isKIncreasing {k : ℕ} {P : Finset Point2}
    (hP01 : ∀ p ∈ P, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1)
    (hk : IsKIncreasingPointSet k P) :
    euclideanTSP P ≤ 4 * (k : ℝ) := by
  by_cases h2 : 2 ≤ P.card
  · rcases exists_monotone_chain_partition k P hk with ⟨chains, hlen, hchains, hnd, hmem⟩
    let L : List ↥P := chains.flatten.pmap
      (fun p hp ↦ ⟨p, (hmem p).mp hp⟩) (fun _ hp ↦ hp)
    have hL_nodup : L.Nodup := List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val h) hnd
    have hL_mem : ∀ u : ↥P, u ∈ L := fun u ↦
      List.mem_pmap.mpr ⟨u.val, (hmem u.val).mpr u.property, rfl⟩
    have hL_dist : listCyclicDist Subtype.val L = listCyclicDist id chains.flatten := by
      have hmap : L.map Subtype.val = chains.flatten := by simp [L]
      rw [← hmap]; simpa [Function.comp_def] using (listCyclicDist_map Subtype.val id L).symm
    rcases cyclicTourLength_of_nodup_list h2 L hL_nodup hL_mem with ⟨σ, hσ⟩
    have hflat_ne : chains.flatten ≠ [] := by
      intro hnil; have hlen0 : L.length = 0 := by simp [L, hnil]
      have hlenP : L.length = P.card := by
        have hset : L.toFinset = Finset.univ := by ext u; simp [hL_mem u]
        rw [← List.toFinset_card_of_nodup hL_nodup, hset, Finset.card_univ, Fintype.card_coe]
      omega
    have h01_flat : ∀ p ∈ chains.flatten,
        xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1 :=
      fun p hp ↦ hP01 p ((hmem p).mp hp)
    have hpath := chains_flatten_pathDist_le chains hflat_ne hchains h01_flat
    have hcyc : listCyclicDist id chains.flatten ≤ 4 * (chains.length : ℝ) := by
      cases hf : chains.flatten with
      | nil => exact absurd hf hflat_ne
      | cons x xs =>
        simp only [listCyclicDist, id_eq]
        have hlast_mem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ chains.flatten := by
          rw [hf]; exact List.getLast_mem (List.cons_ne_nil x xs)
        have hx_mem : x ∈ chains.flatten := by rw [hf]; exact List.mem_cons_self
        have hp1 := h01_flat _ hlast_mem
        have hp2 := h01_flat x hx_mem
        have hclose : dist ((x :: xs).getLast (List.cons_ne_nil x xs)) x ≤ (1 - 0) + (1 - 0) :=
          dist_le_width_add_height
            (R := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩)
            ⟨hp1.1.1, hp1.1.2, hp1.2.1, hp1.2.2⟩ ⟨hp2.1.1, hp2.1.2, hp2.2.1, hp2.2.2⟩
        rw [hf] at hpath; linarith
    have hlen_real : (chains.length : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlen
    refine (csInf_le (bddBelow_tspSet P) ⟨σ, rfl⟩).trans ?_; rw [hσ, hL_dist]; linarith
  · exact (euclideanTSP_le_zero_of_not_two_le h2).trans (by positivity)

/-! ### 5. Spanning Tree from a Merge Sequence & Theorem `thm:general-mst` (Theorem 3) -/

/-- Replaying a merge sequence `ms` on a nonempty point set `P` in general position produces a
Euclidean spanning tree of `P` whose total weight is bounded by the sum of `width + height` of
the `n - 1` merged rectangles. -/
theorem euclideanMST_le_mergeSequence_sum {P : Finset Point2} (hP : InGeneralPosition P)
    (hPne : P.Nonempty) (ms : MergeSequence P) :
    ∃ (Q : (i : ℕ) → i + 1 < P.card → AxisRect),
      (∀ (i : ℕ) (hi : i + 1 < P.card), Q i hi ∈ ms.families ⟨i + 1, hi⟩) ∧
      euclideanMST P ≤ ∑ i ∈ Finset.range (P.card - 1),
        if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0 := by
  classical
  rcases ms.exists_partitions hP with
    ⟨parts, hparts_init, hparts_box, _, hparts_union, hparts_step⟩
  let Q : (i : ℕ) → i + 1 < P.card → AxisRect := fun i hi ↦
    (Classical.choose (hparts_step i hi)).merge
      (Classical.choose (Classical.choose_spec (hparts_step i hi)))
  have hQ_mem : ∀ (i : ℕ) (hi : i + 1 < P.card), Q i hi ∈ ms.families ⟨i + 1, hi⟩ := by
    intro i hi
    rcases Classical.choose_spec (Classical.choose_spec (hparts_step i hi)) with
      ⟨_, _, _, hfam', _, _⟩
    exact hfam'.symm ▸ Finset.mem_insert_self _ _
  refine ⟨Q, hQ_mem, ?_⟩
  let stepGraph : (k : ℕ) → (hk : k < P.card) →
      { G : SimpleGraph ↥P //
        G.edgeFinset.card ≤ k ∧
        euclideanGraphWeight P G ≤ ∑ i ∈ Finset.range k,
          (if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0) ∧
        ∀ R ∈ ms.families ⟨k, hk⟩,
          ∀ u v : ↥P, u.val ∈ parts ⟨k, hk⟩ R → v.val ∈ parts ⟨k, hk⟩ R → G.Reachable u v } :=
    Nat.rec
      (fun h0 ↦ ⟨⊥, by simp, by
        rw [euclideanGraphWeight_bot, Finset.range_zero, Finset.sum_empty], by
        intro R hR u v huR hvR; rw [ms.init h0] at hR
        rcases Finset.mem_image.mp hR with ⟨p, hpP, rfl⟩
        rw [hparts_init p hpP, Finset.mem_singleton] at huR hvR
        have huv : u = v := Subtype.ext (huR.trans hvR.symm)
        subst huv; exact SimpleGraph.Reachable.refl _⟩)
      (fun k ih hk ↦
        let prev := ih (Nat.lt_of_succ_lt hk)
        let A := Classical.choose (hparts_step k hk)
        let B := Classical.choose (Classical.choose_spec (hparts_step k hk))
        let hstep := Classical.choose_spec (Classical.choose_spec (hparts_step k hk))
        have hA_box := hparts_box ⟨k, Nat.lt_of_succ_lt hk⟩ A hstep.1
        have hB_box := hparts_box ⟨k, Nat.lt_of_succ_lt hk⟩ B hstep.2.1
        let p₁ := Classical.choose hA_box.1
        let p₂ := Classical.choose hB_box.1
        let u₁ : ↥P := ⟨p₁, hA_box.2.1 (Classical.choose_spec hA_box.1)⟩
        let u₂ : ↥P := ⟨p₂, hB_box.2.1 (Classical.choose_spec hB_box.1)⟩
        let e : Sym2 ↥P := s(u₁, u₂)
        let G' : SimpleGraph ↥P :=
          if hu12 : u₁ = u₂ then prev.1 else prev.1 ⊔ SimpleGraph.fromEdgeSet {e}
        have hedge_sub : G'.edgeFinset ⊆ insert e prev.1.edgeFinset := by
          intro x hx; rw [SimpleGraph.mem_edgeFinset] at hx; dsimp only [G'] at hx
          split_ifs at hx with hu12
          · exact Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr hx)
          · rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] at hx
            rcases hx with hx1 | ⟨hx2, _⟩
            · exact Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr hx1)
            · rw [Set.mem_singleton_iff] at hx2; rw [hx2]; exact Finset.mem_insert_self _ _
        have hG'_card : G'.edgeFinset.card ≤ k + 1 :=
          le_trans (Finset.card_le_card hedge_sub)
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right prev.2.1 1))
        have hdist_u12 : dist u₁.val u₂.val ≤ (Q k hk).width + (Q k hk).height := by
          have hp₁_sub : AxisRect.singleton p₁ ≤ A.merge B :=
            AxisRect.subrect_trans (AxisRect.singleton_le_bbox (Classical.choose_spec hA_box.1))
              (by rw [← hA_box.2.2]; exact AxisRect.left_le_merge A B)
          have hp₂_sub : AxisRect.singleton p₂ ≤ A.merge B :=
            AxisRect.subrect_trans (AxisRect.singleton_le_bbox (Classical.choose_spec hB_box.1))
              (by rw [← hB_box.2.2]; exact AxisRect.right_le_merge A B)
          exact dist_le_width_add_height
            ⟨hp₁_sub.1, hp₁_sub.2.1, hp₁_sub.2.2.1, hp₁_sub.2.2.2⟩
            ⟨hp₂_sub.1, hp₂_sub.2.1, hp₂_sub.2.2.1, hp₂_sub.2.2.2⟩
        have hG'_wt : euclideanGraphWeight P G' ≤ ∑ i ∈ Finset.range (k + 1),
            (if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0) := by
          rw [Finset.sum_range_succ, dite_eq_left hk]
          have hwt_le : euclideanGraphWeight P G' ≤
              euclideanGraphWeight P prev.1 + dist u₁.val u₂.val := by
            unfold euclideanGraphWeight
            have hsub_sum : ∑ x ∈ G'.edgeFinset,
                  Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ x ≤
                ∑ x ∈ insert e prev.1.edgeFinset,
                  Sym2.lift ⟨fun a b ↦ dist a.val b.val, fun a b ↦ dist_comm a.val b.val⟩ x := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hedge_sub fun x _ _ ↦ ?_
              induction x using Sym2.ind with | _ a b => simp only [Sym2.lift_mk]; exact dist_nonneg
            refine le_trans hsub_sum ?_
            by_cases he : e ∈ prev.1.edgeFinset
            · rw [Finset.insert_eq_of_mem he]; linarith [dist_nonneg (x := u₁.val) (y := u₂.val)]
            · rw [Finset.sum_insert he]; simp only [e, Sym2.lift_mk]; linarith
          exact le_trans hwt_le (add_le_add prev.2.2.1 hdist_u12)
        have hprev_le : prev.1 ≤ G' := by
          dsimp [G']; split_ifs <;> [exact le_rfl; exact le_sup_left]
        have hu12_reach : G'.Reachable u₁ u₂ := by
          dsimp [G']; split_ifs with hu12
          · rw [hu12]
          · refine SimpleGraph.Adj.reachable (Or.inr ?_); simp [SimpleGraph.fromEdgeSet, e, hu12]
        have hreach' : ∀ R ∈ ms.families ⟨k + 1, hk⟩,
            ∀ u v : ↥P, u.val ∈ parts ⟨k + 1, hk⟩ R → v.val ∈ parts ⟨k + 1, hk⟩ R →
              G'.Reachable u v := by
          intro R hR u v huR hvR; rw [hstep.2.2.2.1] at hR
          rcases Finset.mem_insert.mp hR with rfl | hR'
          · rw [hstep.2.2.2.2.1, Finset.mem_union] at huR hvR
            rcases huR with hu1 | hu2 <;> rcases hvR with hv1 | hv2
            · exact (prev.2.2.2 A hstep.1 u v hu1 hv1).mono hprev_le
            · exact ((prev.2.2.2 A hstep.1 u u₁ hu1 (Classical.choose_spec hA_box.1)).mono
                hprev_le).trans (hu12_reach.trans
                ((prev.2.2.2 B hstep.2.1 u₂ v (Classical.choose_spec hB_box.1) hv2).mono hprev_le))
            · exact ((prev.2.2.2 B hstep.2.1 u u₂ hu2 (Classical.choose_spec hB_box.1)).mono
                hprev_le).trans (hu12_reach.symm.trans
                ((prev.2.2.2 A hstep.1 u₁ v (Classical.choose_spec hA_box.1) hv1).mono hprev_le))
            · exact (prev.2.2.2 B hstep.2.1 u v hu2 hv2).mono hprev_le
          · rw [hstep.2.2.2.2.2 R hR'] at huR hvR
            exact (prev.2.2.2 R
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1 u v huR hvR).mono hprev_le
        ⟨G', hG'_card, hG'_wt, hreach'⟩)
  let ilast : Fin P.card := ⟨P.card - 1, Nat.sub_lt hPne.card_pos Nat.one_pos⟩
  let final := stepGraph ilast.val ilast.isLt
  have : Nonempty ↥P := hPne.to_subtype
  have hconn : final.1.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    rcases Finset.card_eq_one.mp (ms.final_card hPne.card_pos) with ⟨R₀, hR₀⟩
    have hR₀_mem : R₀ ∈ ms.families ilast := by rw [hR₀]; exact Finset.mem_singleton_self _
    have huR₀ : u.val ∈ parts ilast R₀ := by
      have hu := hparts_union ilast; rw [hR₀, Finset.singleton_biUnion] at hu; rw [hu]; exact u.2
    have hvR₀ : v.val ∈ parts ilast R₀ := by
      have hv := hparts_union ilast; rw [hR₀, Finset.singleton_biUnion] at hv; rw [hv]; exact v.2
    exact final.2.2.2 R₀ hR₀_mem u v huR₀ hvR₀
  have hfinal_wt := final.2.2.1; dsimp [ilast] at hfinal_wt
  exact (csInf_le (bddBelow_mstSet P)
    ⟨final.1, isTree_of_connected_and_card_le hPne hconn final.2.1, rfl⟩).trans hfinal_wt

/-- **Theorem `thm:general-mst`** (Section 3.3 & Section 7, Berendsohn–Kozma–Opler): For any
permutation `π` of size `k ≥ 1` with Füredi–Hajnal limit `c_π`, every `π`-avoiding planar point
set `P ⊆ [0, 1]^2` of size `n ≥ 2` in general position has Euclidean minimum spanning tree weight
at most `20 * (2 * ⌈5 * c_π⌉) * (1 + log (n - 1))`. -/
theorem euclideanMST_le_of_avoidsPattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {P : Finset Point2} (hn : 2 ≤ P.card)
    (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1)
    (hav : PointSetAvoidsPattern P π) :
    euclideanMST P ≤ 20 * ((2 * Nat.ceil (5 * π.furediHajnalLimit) : ℕ) : ℝ) *
      (1 + Real.log ((P.card - 1 : ℕ) : ℝ)) := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hk1 : k = 1
  · subst hk1; exfalso; rcases hPne with ⟨p, hp⟩; apply hav
    refine ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd hij (by omega), fun i j ↦ ?_⟩
    fin_cases i; fin_cases j; simp
  · rcases exists_distanceBalanced_mergeSequence_unitSquare (by omega : 2 ≤ k) π hP hP01 hPne hav
      with ⟨db, _⟩
    rcases euclideanMST_le_mergeSequence_sum hP hPne db.ms with ⟨Q, hQ, hmst_le⟩
    have hd_pos : 1 ≤ 2 * Nat.ceil (5 * π.furediHajnalLimit) := by
      have : 1 ≤ π.furediHajnalLimit := Equiv.Perm.one_le_furediHajnalLimit (by omega) π
      have : 1 ≤ Nat.ceil (5 * π.furediHajnalLimit) := Nat.ceil_pos.mpr (by positivity)
      omega
    have hsum_le := sum_merged_width_height_le hd_pos db Q hQ
    have hharm : ((harmonic (P.card - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((P.card - 1 : ℕ) : ℝ) := by
      simpa using harmonic_le_one_add_log (P.card - 1)
    have hcoeff_nn : 0 ≤ 20 * ((2 * Nat.ceil (5 * π.furediHajnalLimit) : ℕ) : ℝ) := by positivity
    exact le_trans (le_trans hmst_le hsum_le) (mul_le_mul_of_nonneg_left hharm hcoeff_nn)

/-- **Theorem `thm:general-mst` / Theorem 3** (TSP bound): For any permutation `π` of size `k ≥ 1`
with Füredi–Hajnal limit `c_π`, every `π`-avoiding planar point set `P ⊆ [0, 1]^2` of size `n ≥ 2`
in general position admits a Euclidean TSP tour of length at most
`40 * (2 * ⌈5 * c_π⌉) * (1 + log (n - 1))`. -/
theorem euclideanTSP_le_of_avoidsPattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {P : Finset Point2} (hn : 2 ≤ P.card)
    (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1)
    (hav : PointSetAvoidsPattern P π) :
    euclideanTSP P ≤ 40 * ((2 * Nat.ceil (5 * π.furediHajnalLimit) : ℕ) : ℝ) *
      (1 + Real.log ((P.card - 1 : ℕ) : ℝ)) := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := euclideanTSP_le_two_mul_euclideanMST hPne
  have h2 := euclideanMST_le_of_avoidsPattern hk π hn hP hP01 hav
  linarith

end Papers.arxiv_2310_04236
