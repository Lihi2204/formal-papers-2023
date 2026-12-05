module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2303_06432.RootWedgeTheorem
public import Papers.arxiv_2303_06432.StarDoubleStarBounds

/-!
# Worked Examples Base (`T₁`, `T₂`, `T_{w₂}` from `arXiv:2303.06432`, Section 3)

Shared path-distance and single-center lower-bound helpers together with the first three
concrete trees from the Section 3 Example and `Fig1.pdf` of Bantva and Vihol, *Some techniques
to find large lower bound trees for the radio number* (`arXiv:2303.06432`):

1. **`T₁` (`fig1T1`)**: `starGraph (none : Option (Fin 3))` (`diam = 2`, `W = {none}`, `rn = 4`,
   labels `0; 2, 3, 4`).
2. **`T₂` (`fig1T2`)**: multi-wedge of three `P₃` branches (`diam = 4`, `W = {none}`, `L = 9`,
   `rn = 13`, labels `0; 7, 3; 10, 4; 13, 5`).
3. **`T_{w₂}` (`fig1Tw2`)**: multi-wedge of `T₁` and `T₂` via Algorithm 1 (`diam = 4`,
   `rn = 22`, labels `0; 4, 7, 10; 16, 12; 19, 13; 22, 14`).

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3 Example and `Fig1.pdf`.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Path Graph Distance and Shared Order/Labeling Helpers -/

section Helpers

private theorem pathGraph_walk_abs_le {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v),
      Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ p.length
  | u, _, .nil => by simp
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
    have hstep := pathGraph_adj.mp hadj
    have hq := pathGraph_walk_abs_le q
    rw [Walk.length_cons]; omega

private theorem pathGraph_dist_le_sub {n : ℕ} :
    ∀ d : ℕ, ∀ i j : Fin n, i.1 ≤ j.1 → j.1 - i.1 = d → (pathGraph n).dist i j ≤ d
  | 0, i, j, hij, hd => by
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | d + 1, i, j, hij, hd => by
    have hi1 : i.1 + 1 < n := by have := j.isLt; omega
    let i' : Fin n := ⟨i.1 + 1, hi1⟩
    have hadj : (pathGraph n).Adj i i' := pathGraph_adj.mpr (Or.inl rfl)
    have hconn : (pathGraph n).Connected :=
      connected_pathGraph.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt))
    have htri := hconn.dist_triangle (u := i) (v := i') (w := j)
    have h1 : (pathGraph n).dist i i' = 1 := dist_eq_one_iff_adj.mpr hadj
    have h2 := pathGraph_dist_le_sub d i' j (by dsimp [i']; omega) (by dsimp [i']; omega)
    omega

/-- Exact graph distance in `pathGraph n`: `(pathGraph n).dist i j = |i - j|`. -/
theorem pathGraph_dist_eq (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have hconn : (pathGraph n).Connected :=
    connected_pathGraph.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  apply le_antisymm
  · rcases le_or_gt i.1 j.1 with hij | hji
    · have := pathGraph_dist_le_sub (j.1 - i.1) i j hij rfl; omega
    · rw [SimpleGraph.dist_comm]
      have := pathGraph_dist_le_sub (i.1 - j.1) j i (Nat.le_of_lt hji) rfl; omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
    rw [← hp]; exact pathGraph_walk_abs_le p

/-- Transfer `IsOptimalRadioLabeling` from a lower-bound ordering `U` when
`f = labelingOfOrder G U`. -/
theorem isOptimalRadioLabeling_of_eq_labelingOfOrder {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree)
    {U : Fin (Fintype.card V) ≃ V} (hU : IsLowerBoundOrder G U)
    {f : V → ℕ} (hf : ∀ x, f x = labelingOfOrder G U x) :
    IsOptimalRadioLabeling G f := by
  have heq : f = labelingOfOrder G U := funext hf
  obtain ⟨hrad, hspan, hrn⟩ := IsTree.isRadioLabeling_of_lowerBoundOrder hG hU
  exact (isOptimalRadioLabeling_def _ _).mpr ⟨heq ▸ hrad, by rw [heq, hspan, hrn]⟩

/-- Evaluate `labelingValueAtIndex G U t` against a concrete recurrence `val`. -/
theorem labelingValueAtIndex_eq_rec {V : Type*} [Fintype V] {G : SimpleGraph V}
    {U : Fin (Fintype.card V) ≃ V} {N : ℕ} (hN : Fintype.card V = N)
    (dcp : ℕ) (hdcp : G.diam + centerParity G = dcp)
    (lev : ℕ → ℕ)
    (hlev : ∀ t (ht : t < Fintype.card V), G.centroidDist (U ⟨t, ht⟩) = lev t)
    (val : ℕ → ℕ) (hv0 : val 0 = 0)
    (hv_step : ∀ t, val (t + 1) = val t + dcp - (lev t + lev (t + 1))) :
    ∀ t : ℕ, t < N → labelingValueAtIndex G U t = val t
  | 0, _ => by rw [labelingValueAtIndex_zero, hv0]
  | t + 1, ht => by
    have htV : t + 1 < Fintype.card V := by omega
    have ih := labelingValueAtIndex_eq_rec hN dcp hdcp lev hlev val hv0 hv_step t (by omega)
    rw [labelingValueAtIndex_succ G U htV, ih, hdcp, hlev t (by omega), hlev (t + 1) htV,
      hv_step t]

/-- Evaluate `labelingOfOrder G U x` against a concrete recurrence `val`. -/
theorem labelingOfOrder_eq_rec {V : Type*} [Fintype V] {G : SimpleGraph V}
    {U : Fin (Fintype.card V) ≃ V} {N : ℕ} (hN : Fintype.card V = N)
    (dcp : ℕ) (hdcp : G.diam + centerParity G = dcp)
    (lev : ℕ → ℕ)
    (hlev : ∀ t (ht : t < Fintype.card V), G.centroidDist (U ⟨t, ht⟩) = lev t)
    (val : ℕ → ℕ) (hv0 : val 0 = 0)
    (hv_step : ∀ t, val (t + 1) = val t + dcp - (lev t + lev (t + 1))) (x : V) :
    labelingOfOrder G U x = val (U.symm x).1 := by
  rw [labelingOfOrder_def]
  exact labelingValueAtIndex_eq_rec hN dcp hdcp lev hlev val hv0 hv_step (U.symm x).1
    (by rw [← hN]; exact (U.symm x).isLt)

/-- Prefix-sum identity on `Finset.Ico a b` for `pref 0 = 0`, `pref (n + 1) = pref n + g n`. -/
theorem sum_Ico_eq_sub_prefix (g pref : ℕ → ℕ) (hp0 : pref 0 = 0)
    (hps : ∀ n, pref (n + 1) = pref n + g n) :
    ∀ a b : ℕ, a ≤ b → ∑ t ∈ Finset.Ico a b, g t = pref b - pref a := by
  have hmono : ∀ ⦃x y : ℕ⦄, x ≤ y → pref x ≤ pref y := by
    intro x y hxy
    induction y with
    | zero =>
      have hx : x = 0 := by omega
      subst hx; exact le_rfl
    | succ y ih =>
      rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have := ih (by omega); rw [hps y]; omega
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [hp0]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), hps b]
      have hpa := hmono (by omega : a ≤ b)
      omega

/-- Unique weight center `{none}` from strict `distWeight` minimality at `none`. -/
theorem weightCenterSet_eq_singleton_none {V : Type*} [Fintype V]
    {G : SimpleGraph (Option V)} (h : ∀ x ≠ none, G.distWeight none < G.distWeight x) :
    G.weightCenterSet = {none} := by
  have hmin : G.distWeight none = G.graphWeight := by
    obtain ⟨m, hm⟩ := G.exists_distWeight_eq_graphWeight
    by_cases hm0 : m = none
    · rwa [← hm0]
    · have := h m hm0
      have hle := G.graphWeight_le_distWeight none
      omega
  ext x
  rw [SimpleGraph.mem_weightCenterSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ hmin⟩
  have := h x hne
  omega

/-- When `G.weightCenterSet = {none}`, `G.totalCentroidDist = G.distWeight none`. -/
theorem totalCentroidDist_eq_of_singleton_none {V : Type*} [Fintype V]
    {G : SimpleGraph (Option V)} (hW : G.weightCenterSet = {none}) :
    G.totalCentroidDist = G.distWeight none := by
  rw [totalCentroidDist_eq_graphWeight_of_weightCenterSet_eq_singleton hW]
  have : (none : Option V) ∈ G.weightCenterSet := by rw [hW]; simp
  exact (SimpleGraph.mem_weightCenterSet_iff.mp this).symm

/-- Verify `IsLowerBoundOrder` on a finite `Option V` graph with unique weight center `{none}`
via a prefix-sum distance bound over `Fin N`. -/
theorem isLowerBoundOrder_of_singleton_none {V : Type*} [Fintype V]
    {G : SimpleGraph (Option V)} {N : ℕ} (hN : Fintype.card (Option V) = N) (hN0 : 0 < N)
    (hW : G.weightCenterSet = {none}) (Ufin : Fin N ≃ Option V) (hU0 : Ufin ⟨0, hN0⟩ = none)
    (hadj : G.Adj none (Ufin ⟨N - 1, Nat.sub_lt hN0 one_pos⟩))
    (lev pref : ℕ → ℕ) (hlev : ∀ t (ht : t < N), G.centroidDist (Ufin ⟨t, ht⟩) = lev t)
    (hp0 : pref 0 = 0) (hps : ∀ n, pref (n + 1) = pref n + (lev n + lev (n + 1)))
    (hdist : ∀ a b : Fin N, a < b →
      (pref b.1 - pref a.1) + (G.diam + 1) ≤
        G.dist (Ufin a) (Ufin b) + (b.1 - a.1) * (G.diam + 1)) :
    IsLowerBoundOrder G ((finCongr hN).trans Ufin) := by
  have h0 : 0 < Fintype.card (Option V) := by rw [hN]; exact hN0
  refine (isLowerBoundOrder_def _ _).mpr
    ⟨(isLowerBoundOrderEndpoints_def _ _).mpr ⟨h0, fun w hW' ↦ ?_, fun w₁ w₂ hadj' hW' ↦ ?_⟩,
      (isLowerBoundOrderDist_def _ _).mpr fun i j hij ↦ ?_⟩
  · rw [hW, Set.singleton_eq_singleton_iff] at hW'; subst hW'
    have hlast : finCongr hN ⟨Fintype.card (Option V) - 1, Nat.sub_lt h0 one_pos⟩ =
        ⟨N - 1, Nat.sub_lt hN0 one_pos⟩ := Fin.ext (by dsimp; omega)
    refine ⟨?_, ?_⟩
    · change Ufin (finCongr hN ⟨0, h0⟩) = none
      have hfst : finCongr hN ⟨0, h0⟩ = ⟨0, hN0⟩ := Fin.ext rfl
      rw [hfst, hU0]
    · change G.Adj none
        (Ufin (finCongr hN ⟨Fintype.card (Option V) - 1, Nat.sub_lt h0 one_pos⟩))
      rw [hlast]; exact hadj
  · rw [hW] at hW'
    have h1 : w₁ = none := Set.mem_singleton_iff.mp (hW' ▸ Set.mem_insert w₁ {w₂})
    have h2 : w₂ = none := Set.mem_singleton_iff.mp (hW' ▸ Set.mem_insert_of_mem w₁ rfl)
    exact absurd (h1.trans h2.symm) hadj'.ne
  · rw [centerParity_eq_one_of_weightCenterSet_eq_singleton hW]
    let a : Fin N := finCongr hN i
    let b : Fin N := finCongr hN j
    have hsum : (∑ t ∈ Finset.Ico i.1 j.1,
        (if h : t + 1 < Fintype.card (Option V) then
          G.centroidDist (((finCongr hN).trans Ufin) ⟨t, by omega⟩) +
            G.centroidDist (((finCongr hN).trans Ufin) ⟨t + 1, h⟩)
        else 0)) =
        ∑ t ∈ Finset.Ico a.1 b.1, (lev t + lev (t + 1)) := by
      change (∑ t ∈ Finset.Ico a.1 b.1, _) = _
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      have htV : t + 1 < Fintype.card (Option V) := by have := b.isLt; omega
      rw [dite_eq_left htV]
      have htN : t < N := by have := b.isLt; omega
      have htN1 : t + 1 < N := by have := b.isLt; omega
      change G.centroidDist (Ufin ⟨t, htN⟩) + G.centroidDist (Ufin ⟨t + 1, htN1⟩) = _
      rw [hlev t htN, hlev (t + 1) htN1]
    rw [hsum, sum_Ico_eq_sub_prefix (fun t ↦ lev t + lev (t + 1)) pref hp0 hps a.1 b.1
      (Nat.le_of_lt hij)]
    exact hdist a b hij

end Helpers

/-! ### 2. `T₁` (`fig1T1 = S₃`) -/

section Fig1T1

/-- The star `T₁ = S₃` from `Fig1.pdf`. -/
abbrev fig1T1 : SimpleGraph (Option (Fin 3)) :=
  starGraph (none : Option (Fin 3))

/-- `fig1T1` is a tree. -/
theorem fig1T1_isTree : fig1T1.IsTree := isTree_starGraph (none : Option (Fin 3))

/-- `fig1T1` is a lower-bound tree (`T₁ ∈ 𝒯_{lb}`). -/
theorem fig1T1_isLowerBoundTree : IsLowerBoundTree fig1T1 :=
  isLowerBoundTree_starGraph (k := 3) (by omega)

/-- Diameter of `fig1T1` is `2`. -/
theorem fig1T1_diam : fig1T1.diam = 2 := diam_starGraph (k := 3) (by omega)

/-- Unique weight center of `fig1T1` is `{none}`. -/
theorem fig1T1_weightCenterSet : fig1T1.weightCenterSet = {none} :=
  weightCenterSet_starGraph (k := 3) (by omega)

/-- Radio number of `fig1T1` is `4`. -/
theorem fig1T1_radioNumber : fig1T1.radioNumber fig1T1.diam = 4 :=
  radioNumber_starGraph (k := 3) (by omega)

private def fig1OrderT1Fin : Fin 4 ≃ Option (Fin 3) where
  toFun i := match i.1 with | 0 => none | 1 => some 0 | 2 => some 1 | _ => some 2
  invFun | none => 0 | some ⟨0, _⟩ => 1 | some ⟨1, _⟩ => 2 | some ⟨2, _⟩ => 3
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  right_inv x := by rcases x with _ | ⟨_ | _ | _ | _, hs⟩ <;> first | rfl | omega

/-- Lower-bound vertex ordering of `fig1T1`: `none, some 0, some 1, some 2`. -/
def fig1OrderT1 : Fin (Fintype.card (Option (Fin 3))) ≃ Option (Fin 3) :=
  (finCongr (by simp : Fintype.card (Option (Fin 3)) = 4)).trans fig1OrderT1Fin

private def fig1T1Dist : Option (Fin 3) → Option (Fin 3) → ℕ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some b => if a = b then 0 else 2

private theorem fig1T1_dist_eq (x y : Option (Fin 3)) : fig1T1.dist x y = fig1T1Dist x y := by
  rcases x with _ | a <;> rcases y with _ | b
  · simp [fig1T1Dist]
  · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj (by simp))
  · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))
  · by_cases hab : a = b
    · subst hab; simp [fig1T1Dist]
    · simp only [fig1T1Dist, hab, ↓reduceIte]; exact starGraph_dist_some_ne hab

private theorem fig1T1_centroidDist_eq (x : Option (Fin 3)) :
    fig1T1.centroidDist x = match x with | none => 0 | some _ => 1 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton fig1T1_weightCenterSet,
    fig1T1_dist_eq]
  cases x <;> rfl

private def fig1T1LevelSeq : ℕ → ℕ
  | 0 => 0
  | _ => 1

private def fig1T1LevelPref : ℕ → ℕ
  | 0 => 0
  | n + 1 => fig1T1LevelPref n + (fig1T1LevelSeq n + fig1T1LevelSeq (n + 1))

private def fig1T1ValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1T1ValSeq t + 3 - (fig1T1LevelSeq t + fig1T1LevelSeq (t + 1))

/-- `fig1OrderT1` satisfies `IsLowerBoundOrder` for `fig1T1`. -/
theorem fig1OrderT1_isLowerBoundOrder : IsLowerBoundOrder fig1T1 fig1OrderT1 := by
  refine isLowerBoundOrder_of_singleton_none (by simp) (by decide) fig1T1_weightCenterSet
    fig1OrderT1Fin rfl (by simp [fig1OrderT1Fin, starGraph_adj]) fig1T1LevelSeq fig1T1LevelPref
    (fun t ht ↦ by
      rw [fig1T1_centroidDist_eq]; rcases t with _ | _ | _ | _ | _ <;> rfl)
    rfl (fun _ ↦ rfl) (fun a b hab ↦ ?_)
  rw [fig1T1_diam, fig1T1_dist_eq]
  have hdec : ∀ a b : Fin 4, a < b →
      (fig1T1LevelPref b.1 - fig1T1LevelPref a.1) + (2 + 1) ≤
        fig1T1Dist (fig1OrderT1Fin a) (fig1OrderT1Fin b) + (b.1 - a.1) * (2 + 1) := by decide
  exact hdec a b hab

/-- Optimal radio labeling of `fig1T1` shown in `Fig1.pdf`:
`0` at center, `2, 3, 4` at leaves. -/
def fig1LabelT1 : Option (Fin 3) → ℕ
  | none => 0
  | some ⟨0, _⟩ => 2
  | some ⟨1, _⟩ => 3
  | some ⟨2, _⟩ => 4

/-- `fig1LabelT1` coincides with `labelingOfOrder fig1T1 fig1OrderT1`. -/
theorem fig1LabelT1_eq_labelingOfOrder (x : Option (Fin 3)) :
    fig1LabelT1 x = labelingOfOrder fig1T1 fig1OrderT1 x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderT1)
    (by simp : Fintype.card (Option (Fin 3)) = 4) 3
    (by rw [fig1T1_diam, centerParity_eq_one_of_weightCenterSet_eq_singleton
      fig1T1_weightCenterSet])
    fig1T1LevelSeq (fun t ht ↦ by
      rw [fig1T1_centroidDist_eq]
      have ht4 : t < 4 := by simpa using ht
      change (match fig1OrderT1Fin ⟨t, ht4⟩ with | none => 0 | some _ => 1) = fig1T1LevelSeq t
      rcases t with _ | _ | _ | _ | _ <;> rfl)
    fig1T1ValSeq rfl (fun _ ↦ rfl) x]
  have heq : ∀ i : Fin 4, fig1LabelT1 (fig1OrderT1Fin i) = fig1T1ValSeq i.1 := by decide
  conv_lhs =>
    rw [show x = fig1OrderT1 (fig1OrderT1.symm x) from (fig1OrderT1.apply_symm_apply x).symm]
  exact heq ((finCongr (by simp : Fintype.card (Option (Fin 3)) = 4)) (fig1OrderT1.symm x))

/-- `fig1LabelT1` is an optimal radio labeling of `fig1T1`. -/
theorem fig1LabelT1_optimal : IsOptimalRadioLabeling fig1T1 fig1LabelT1 :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1T1_isTree
    fig1OrderT1_isLowerBoundOrder fig1LabelT1_eq_labelingOfOrder

end Fig1T1

/-! ### 3. `T₂` (`fig1T2`) -/

section Fig1T2

/-- Vertex type of `fig1T2`: multi-wedge of three copies of `Fin 3` at `0`. -/
abbrev Fig1T2V : Type := PointedWedgeVertex (fun _ : Fin 3 ↦ (0 : Fin 3))

/-- The tree `T₂` from `Fig1.pdf`: multi-wedge of three `P₃` paths at `0`. -/
abbrev fig1T2 : SimpleGraph Fig1T2V :=
  multiWedge (fun _ : Fin 3 ↦ pathGraph 3) (fun _ ↦ (0 : Fin 3))

/-- Vertex count of `fig1T2` is `7`. -/
theorem fig1T2_card : Fintype.card Fig1T2V = 7 := by
  rw [card_pointedWedgeVertex]; simp

/-- `fig1T2` is a tree. -/
theorem fig1T2_isTree : fig1T2.IsTree :=
  SimpleGraph.multiWedge_isTree_iff.mpr fun _ ↦ isTree_pathGraph.mpr (by decide)

private theorem fig1T2_dist_none_some (p : Σ _ : Fin 3, {v : Fin 3 // v ≠ (0 : Fin 3)}) :
    fig1T2.dist none (some p) = p.2.val.1 := by
  rw [SimpleGraph.dist_comm, ← multiWedgeVertexMap_of_ne _ p.1 p.2.2,
    multiWedge_dist_map_root (T := fun _ : Fin 3 ↦ pathGraph 3)
      (connected_pathGraph.mpr (by decide)),
    pathGraph_dist_eq]
  simp

private theorem fig1T2_dist_some_none (p : Σ _ : Fin 3, {v : Fin 3 // v ≠ (0 : Fin 3)}) :
    fig1T2.dist (some p) none = p.2.val.1 := by
  rw [SimpleGraph.dist_comm]; exact fig1T2_dist_none_some p

private theorem fig1T2_dist_some_some (p q : Σ _ : Fin 3, {v : Fin 3 // v ≠ (0 : Fin 3)}) :
    fig1T2.dist (some p) (some q) =
      if p.1 = q.1 then Int.natAbs ((p.2.val.1 : ℤ) - (q.2.val.1 : ℤ))
      else p.2.val.1 + q.2.val.1 := by
  have hc : ∀ _ : Fin 3, (pathGraph 3).Connected := fun _ ↦ connected_pathGraph.mpr (by decide)
  rw [← multiWedgeVertexMap_of_ne _ p.1 p.2.2, ← multiWedgeVertexMap_of_ne _ q.1 q.2.2]
  by_cases hpq : p.1 = q.1
  · rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩; dsimp only at hpq; subst hpq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      multiWedge_dist_map_same (T := fun _ : Fin 3 ↦ pathGraph 3) (hc i), pathGraph_dist_eq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
      multiWedge_dist_map_diff (T := fun _ : Fin 3 ↦ pathGraph 3) (hc p.1) (hc q.1) hpq,
      pathGraph_dist_eq, pathGraph_dist_eq]
    simp

private def fig1T2Dist : Fig1T2V → Fig1T2V → ℕ
  | none, none => 0
  | none, some q => q.2.val.1
  | some p, none => p.2.val.1
  | some p, some q =>
    if p.1 = q.1 then Int.natAbs ((p.2.val.1 : ℤ) - (q.2.val.1 : ℤ))
    else p.2.val.1 + q.2.val.1

private theorem fig1T2_dist_eq (x y : Fig1T2V) : fig1T2.dist x y = fig1T2Dist x y := by
  rcases x with _ | p <;> rcases y with _ | q
  · simp [fig1T2Dist]
  · rw [fig1T2_dist_none_some]; rfl
  · rw [fig1T2_dist_some_none]; rfl
  · rw [fig1T2_dist_some_some]; rfl

/-- Diameter of `fig1T2` is `4`. -/
theorem fig1T2_diam : fig1T2.diam = 4 := by
  have hed := SimpleGraph.connected_iff_ediam_ne_top.mp fig1T2_isTree.connected
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := fig1T2.exists_dist_eq_diam
    rw [← huv, fig1T2_dist_eq]
    rcases u with _ | p <;> rcases v with _ | q <;> dsimp [fig1T2Dist] <;>
      (try split_ifs) <;> omega
  · let u : Fig1T2V := some ⟨0, ⟨2, by decide⟩⟩
    let v : Fig1T2V := some ⟨1, ⟨2, by decide⟩⟩
    have hle := fig1T2.dist_le_diam hed (u := u) (v := v)
    rw [fig1T2_dist_eq] at hle; exact hle

private def fig1OrderT2Fin : Fin 7 ≃ Fig1T2V where
  toFun i := match i.1 with
    | 0 => none
    | 1 => some ⟨0, ⟨2, by decide⟩⟩
    | 2 => some ⟨1, ⟨2, by decide⟩⟩
    | 3 => some ⟨2, ⟨2, by decide⟩⟩
    | 4 => some ⟨0, ⟨1, by decide⟩⟩
    | 5 => some ⟨1, ⟨1, by decide⟩⟩
    | _ => some ⟨2, ⟨1, by decide⟩⟩
  invFun
    | none => 0
    | some ⟨i, ⟨v, _⟩⟩ => match i.1, v.1 with
      | 0, 1 => 4 | 0, 2 => 1 | 1, 1 => 5 | 1, 2 => 2 | 2, 1 => 6 | _, _ => 3
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  right_inv x := by
    rcases x with _ | ⟨⟨_ | _ | _ | _, hi⟩, ⟨⟨_ | _ | _ | _, hv⟩, hne⟩⟩
    all_goals first | rfl | exact absurd (Fin.ext rfl) hne | omega

/-- Lower-bound vertex ordering of `fig1T2` realizing labels `(0, 3, 4, 5, 7, 10, 13)`. -/
noncomputable def fig1OrderT2 : Fin (Fintype.card Fig1T2V) ≃ Fig1T2V :=
  (finCongr fig1T2_card).trans fig1OrderT2Fin

private theorem fig1T2_distWeight_lt (x : Fig1T2V) (hx : x ≠ none) :
    fig1T2.distWeight none < fig1T2.distWeight x := by
  have hwt : ∀ y : Fig1T2V, fig1T2.distWeight y =
      ∑ k : Fin 7, fig1T2Dist y (fig1OrderT2Fin k) := fun y ↦ by
    rw [SimpleGraph.distWeight_def, ← Equiv.sum_comp fig1OrderT2Fin]; simp_rw [fig1T2_dist_eq]
  rw [hwt none, hwt x]
  let i := fig1OrderT2Fin.symm x
  have hi0 : i ≠ 0 := fun h ↦ hx (by
    calc x = fig1OrderT2Fin i := (fig1OrderT2Fin.apply_symm_apply x).symm
      _ = fig1OrderT2Fin 0 := congrArg fig1OrderT2Fin h
      _ = none := rfl)
  rw [show x = fig1OrderT2Fin i from (fig1OrderT2Fin.apply_symm_apply x).symm]
  have hdec : ∀ j : Fin 7, j ≠ 0 →
      (∑ k : Fin 7, fig1T2Dist none (fig1OrderT2Fin k)) <
        ∑ k : Fin 7, fig1T2Dist (fig1OrderT2Fin j) (fig1OrderT2Fin k) := by decide
  exact hdec i hi0

/-- Unique weight center of `fig1T2` is `{none}`. -/
theorem fig1T2_weightCenterSet : fig1T2.weightCenterSet = {none} :=
  weightCenterSet_eq_singleton_none fig1T2_distWeight_lt

/-- Total centroid distance of `fig1T2` is `9`. -/
theorem fig1T2_totalCentroidDist : fig1T2.totalCentroidDist = 9 := by
  rw [totalCentroidDist_eq_of_singleton_none fig1T2_weightCenterSet, SimpleGraph.distWeight_def,
    ← Equiv.sum_comp fig1OrderT2Fin]
  simp_rw [fig1T2_dist_eq]
  decide

private theorem fig1T2_centroidDist_eq (x : Fig1T2V) :
    fig1T2.centroidDist x = match x with | none => 0 | some p => p.2.val.1 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton fig1T2_weightCenterSet,
    fig1T2_dist_eq]
  cases x <;> rfl

private def fig1T2LevelSeq : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0

private def fig1T2LevelPref : ℕ → ℕ
  | 0 => 0
  | n + 1 => fig1T2LevelPref n + (fig1T2LevelSeq n + fig1T2LevelSeq (n + 1))

private def fig1T2ValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1T2ValSeq t + 5 - (fig1T2LevelSeq t + fig1T2LevelSeq (t + 1))

private theorem fig1T2_centroidDist_order_fin (t : ℕ) (ht : t < 7) :
    fig1T2.centroidDist (fig1OrderT2Fin ⟨t, ht⟩) = fig1T2LevelSeq t := by
  rw [fig1T2_centroidDist_eq]
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

/-- `fig1OrderT2` satisfies `IsLowerBoundOrder` for `fig1T2`. -/
theorem fig1OrderT2_isLowerBoundOrder : IsLowerBoundOrder fig1T2 fig1OrderT2 := by
  refine isLowerBoundOrder_of_singleton_none fig1T2_card (by decide) fig1T2_weightCenterSet
    fig1OrderT2Fin rfl (by simp [fig1OrderT2Fin, pathGraph_adj]) fig1T2LevelSeq fig1T2LevelPref
    fig1T2_centroidDist_order_fin rfl (fun _ ↦ rfl) (fun a b hab ↦ ?_)
  rw [fig1T2_diam, fig1T2_dist_eq]
  have hdec : ∀ a b : Fin 7, a < b →
      (fig1T2LevelPref b.1 - fig1T2LevelPref a.1) + (4 + 1) ≤
        fig1T2Dist (fig1OrderT2Fin a) (fig1OrderT2Fin b) + (b.1 - a.1) * (4 + 1) := by decide
  exact hdec a b hab

/-- `fig1T2` is a lower-bound tree (`T₂ ∈ 𝒯_{lb}`). -/
theorem fig1T2_isLowerBoundTree : IsLowerBoundTree fig1T2 :=
  (isLowerBoundTree_def _).mpr
    ⟨fig1T2_isTree,
      (IsTree.isRadioLabeling_of_lowerBoundOrder fig1T2_isTree fig1OrderT2_isLowerBoundOrder).2.2⟩

/-- Radio number of `fig1T2` is `13`. -/
theorem fig1T2_radioNumber : fig1T2.radioNumber fig1T2.diam = 13 := by
  rw [((isLowerBoundTree_def _).mp fig1T2_isLowerBoundTree).2, treeRadioLowerBound_def,
    fig1T2_card, fig1T2_diam,
    centerParity_eq_one_of_weightCenterSet_eq_singleton fig1T2_weightCenterSet,
    fig1T2_totalCentroidDist]

/-- Optimal radio labeling of `fig1T2` shown in `Fig1.pdf`:
center `0`, arm `0`: `7, 3`, arm `1`: `10, 4`, arm `2`: `13, 5`. -/
def fig1LabelT2 : Fig1T2V → ℕ
  | none => 0
  | some ⟨i, ⟨v, _⟩⟩ => match i.1, v.1 with
    | 0, 1 => 7 | 0, 2 => 3 | 1, 1 => 10 | 1, 2 => 4 | 2, 1 => 13 | _, _ => 5

/-- `fig1LabelT2` coincides with `labelingOfOrder fig1T2 fig1OrderT2`. -/
theorem fig1LabelT2_eq_labelingOfOrder (x : Fig1T2V) :
    fig1LabelT2 x = labelingOfOrder fig1T2 fig1OrderT2 x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderT2) fig1T2_card 5
    (by rw [fig1T2_diam, centerParity_eq_one_of_weightCenterSet_eq_singleton
      fig1T2_weightCenterSet])
    fig1T2LevelSeq
    (fun t ht ↦ fig1T2_centroidDist_order_fin t (by rw [← fig1T2_card]; exact ht))
    fig1T2ValSeq rfl (fun _ ↦ rfl) x]
  have heq : ∀ i : Fin 7, fig1LabelT2 (fig1OrderT2Fin i) = fig1T2ValSeq i.1 := by decide
  conv_lhs =>
    rw [show x = fig1OrderT2 (fig1OrderT2.symm x) from (fig1OrderT2.apply_symm_apply x).symm]
  exact heq (finCongr fig1T2_card (fig1OrderT2.symm x))

/-- `fig1LabelT2` is an optimal radio labeling of `fig1T2`. -/
theorem fig1LabelT2_optimal : IsOptimalRadioLabeling fig1T2 fig1LabelT2 :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1T2_isTree
    fig1OrderT2_isLowerBoundOrder fig1LabelT2_eq_labelingOfOrder

end Fig1T2

/-! ### 4. `T_{w₂}` (`fig1Tw2`) -/

section Fig1Tw2

/-- Branch vertex types for `fig1Tw2`: `T₁` (`Option (Fin 3)`) at `0`, `T₂` at `1`. -/
@[expose] def Fig1Tw2V : Fin 2 → Type
  | ⟨0, _⟩ => Option (Fin 3)
  | ⟨1, _⟩ => Fig1T2V

/-- `Fintype` instance for `Fig1Tw2V`. -/
noncomputable instance instFintypeFig1Tw2V (i : Fin 2) : Fintype (Fig1Tw2V i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Option (Fin 3)))
  | ⟨1, _⟩ => inferInstanceAs (Fintype Fig1T2V)

/-- `DecidableEq` instance for `Fig1Tw2V`. -/
instance instDecidableEqFig1Tw2V (i : Fin 2) : DecidableEq (Fig1Tw2V i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 3)))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq Fig1T2V)

/-- Branch graphs for `fig1Tw2`: `fig1T1` at `0` and `fig1T2` at `1`. -/
@[expose] def fig1Tw2Graph : ∀ i : Fin 2, SimpleGraph (Fig1Tw2V i)
  | ⟨0, _⟩ => fig1T1
  | ⟨1, _⟩ => fig1T2

/-- Distinguished weight-center roots for `fig1Tw2`: `none` in both branches. -/
@[expose] def fig1Tw2Root : ∀ i : Fin 2, Fig1Tw2V i
  | ⟨0, _⟩ => (none : Option (Fin 3))
  | ⟨1, _⟩ => (none : Fig1T2V)

/-- The root-wedge tree `T_{w₂}` from `Fig1.pdf`, combining `T₁` and `T₂`. -/
abbrev fig1Tw2 : SimpleGraph (PointedWedgeVertex fig1Tw2Root) :=
  multiWedge fig1Tw2Graph fig1Tw2Root

/-- `fig1Tw2` is a lower-bound tree (`T_{w₂} ∈ 𝒯_{lb}`). -/
theorem fig1Tw2_isLowerBoundTree : IsLowerBoundTree fig1Tw2 :=
  multiWedge_isLowerBoundTree (k := 2) (by omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_isLowerBoundTree | exact fig1T2_isLowerBoundTree | omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_weightCenterSet | exact fig1T2_weightCenterSet | omega)

/-- `fig1Tw2` is a tree. -/
theorem fig1Tw2_isTree : fig1Tw2.IsTree :=
  ((isLowerBoundTree_def _).mp fig1Tw2_isLowerBoundTree).1

/-- Unique weight center of `fig1Tw2` is `{none}`. -/
theorem fig1Tw2_weightCenterSet : fig1Tw2.weightCenterSet = {none} :=
  weightCenterSet_multiWedge
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_isTree.connected | exact fig1T2_isTree.connected | omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_weightCenterSet | exact fig1T2_weightCenterSet | omega)

private theorem fig1Tw2_dist_root_le (i : Fin 2) (x : Fig1Tw2V i) :
    (fig1Tw2Graph i).dist x (fig1Tw2Root i) ≤ 2 := by
  rcases i with ⟨_ | _ | _, hi⟩
  · dsimp [Fig1Tw2V, fig1Tw2Graph, fig1Tw2Root] at x ⊢; rw [fig1T1_dist_eq]
    cases x <;> simp [fig1T1Dist]
  · dsimp [Fig1Tw2V, fig1Tw2Graph, fig1Tw2Root] at x ⊢; rw [fig1T2_dist_eq]
    rcases x with _ | p <;> simp [fig1T2Dist]; omega
  · omega

/-- Diameter of `fig1Tw2` is `4`. -/
theorem fig1Tw2_diam : fig1Tw2.diam = 4 := by
  have hc : ∀ i : Fin 2, (fig1Tw2Graph i).Connected := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ <;>
      first | exact fig1T1_isTree.connected | exact fig1T2_isTree.connected | omega
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := fig1Tw2.exists_dist_eq_diam
    rw [← huv]
    have hdiam_le : ∀ i : Fin 2, (fig1Tw2Graph i).diam ≤ 4 := fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _
      · dsimp [Fig1Tw2V, fig1Tw2Graph]; rw [fig1T1_diam]; omega
      · dsimp [Fig1Tw2V, fig1Tw2Graph]; rw [fig1T2_diam]
      · omega
    rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
    · simp
    · rw [SimpleGraph.dist_comm, ← multiWedgeVertexMap_of_ne _ j b.2,
        multiWedge_dist_map_root (hc j)]
      exact (fig1Tw2_dist_root_le j b.val).trans (by omega)
    · rw [← multiWedgeVertexMap_of_ne _ i a.2, multiWedge_dist_map_root (hc i)]
      exact (fig1Tw2_dist_root_le i a.val).trans (by omega)
    · rw [← multiWedgeVertexMap_of_ne _ i a.2, ← multiWedgeVertexMap_of_ne _ j b.2]
      by_cases hij : i = j
      · subst hij; rw [multiWedge_dist_map_same (hc i)]
        have hed_i : (fig1Tw2Graph i).ediam ≠ ⊤ := by
          rcases i with ⟨_ | _ | _, hi⟩
          · dsimp [Fig1Tw2V, fig1Tw2Graph]
            exact SimpleGraph.connected_iff_ediam_ne_top.mp fig1T1_isTree.connected
          · dsimp [Fig1Tw2V, fig1Tw2Graph]
            exact SimpleGraph.connected_iff_ediam_ne_top.mp fig1T2_isTree.connected
          · omega
        exact ((fig1Tw2Graph i).dist_le_diam hed_i).trans (hdiam_le i)
      · rw [multiWedge_dist_map_diff (hc i) (hc j) hij]
        have := fig1Tw2_dist_root_le i a.val; have := fig1Tw2_dist_root_le j b.val; omega
  · rw [← fig1T2_diam]; exact diam_le_multiWedge_diam hc 1

/-- Radio number of `fig1Tw2` is `22`. -/
theorem fig1Tw2_radioNumber : fig1Tw2.radioNumber fig1Tw2.diam = 22 := by
  have hrw := radioNumber_multiWedge (T := fig1Tw2Graph) (w := fig1Tw2Root) (k := 2) (by omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_isLowerBoundTree | exact fig1T2_isLowerBoundTree | omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_weightCenterSet | exact fig1T2_weightCenterSet | omega)
  rw [Fin.sum_univ_two] at hrw
  change fig1Tw2.radioNumber fig1Tw2.diam =
    (fig1T1.radioNumber fig1T1.diam +
      (Fintype.card (Option (Fin 3)) - 1) * (fig1Tw2.diam - fig1T1.diam)) +
    (fig1T2.radioNumber fig1T2.diam +
      (Fintype.card Fig1T2V - 1) * (fig1Tw2.diam - fig1T2.diam)) - 2 + 1 at hrw
  have hcard : Fintype.card (Option (Fin 3)) = 4 := by simp
  rw [hrw, fig1T1_radioNumber, fig1T2_radioNumber, fig1T1_diam, fig1T2_diam, fig1Tw2_diam,
    fig1T2_card, hcard]

/-- Branch lower-bound orderings for `fig1Tw2`. -/
noncomputable def fig1Tw2BranchOrders :
    ∀ i : Fin 2, Fin (Fintype.card (Fig1Tw2V i)) ≃ Fig1Tw2V i
  | ⟨0, _⟩ => fig1OrderT1
  | ⟨1, _⟩ => fig1OrderT2

private theorem fig1Tw2BranchOrders_zero (i : Fin 2) :
    fig1Tw2BranchOrders i ⟨0, Fintype.card_pos_iff.mpr ⟨fig1Tw2Root i⟩⟩ = fig1Tw2Root i := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | omega

/-- Algorithm 1 lower-bound vertex ordering of `fig1Tw2`. -/
noncomputable def fig1OrderTw2 :
    Fin (Fintype.card (PointedWedgeVertex fig1Tw2Root)) ≃
      PointedWedgeVertex fig1Tw2Root :=
  multiWedgeOrder fig1Tw2Root fig1Tw2BranchOrders fig1Tw2BranchOrders_zero

/-- `fig1OrderTw2` satisfies `IsLowerBoundOrder` for `fig1Tw2`. -/
theorem fig1OrderTw2_isLowerBoundOrder : IsLowerBoundOrder fig1Tw2 fig1OrderTw2 :=
  multiWedgeOrder_isLowerBoundOrder (k := 2) (by omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;> first | exact fig1T1_isTree | exact fig1T2_isTree | omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_weightCenterSet | exact fig1T2_weightCenterSet | omega)
    (fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1OrderT1_isLowerBoundOrder | exact fig1OrderT2_isLowerBoundOrder |
          omega)

/-- Optimal radio labeling of `fig1Tw2` shown in `Fig1.pdf`:
center `0`, `T₁` arms `4, 7, 10`, `T₂` arms `16-12, 19-13, 22-14`. -/
def fig1LabelTw2 : PointedWedgeVertex fig1Tw2Root → ℕ
  | none => 0
  | some ⟨⟨0, _⟩, ⟨some s, _⟩⟩ => 4 + 3 * s.1
  | some ⟨⟨1, _⟩, ⟨some ⟨i, ⟨v, _⟩⟩, _⟩⟩ => match i.1, v.1 with
    | 0, 1 => 16 | 0, 2 => 12 | 1, 1 => 19 | 1, 2 => 13 | 2, 1 => 22 | _, _ => 14
  | _ => 0

private theorem fig1Tw2_card :
    Fintype.card (PointedWedgeVertex fig1Tw2Root) = 10 := by
  rw [card_pointedWedgeVertex, Fin.sum_univ_two, Fintype.card_fin]
  change (Fintype.card (Option (Fin 3)) + Fintype.card Fig1T2V) - 2 + 1 = 10
  rw [fig1T2_card]; simp

private def fig1Tw2LevelSeq : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2
  | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0

private def fig1Tw2ValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1Tw2ValSeq t + 5 - (fig1Tw2LevelSeq t + fig1Tw2LevelSeq (t + 1))

private theorem fig1Tw2_order_apply_spec (t : ℕ)
    (ht : t < Fintype.card (PointedWedgeVertex fig1Tw2Root)) :
    fig1Tw2.centroidDist (fig1OrderTw2 ⟨t, ht⟩) = fig1Tw2LevelSeq t ∧
      fig1LabelTw2 (fig1OrderTw2 ⟨t, ht⟩) = fig1Tw2ValSeq t := by
  have hc : ∀ i : Fin 2, (fig1Tw2Graph i).Connected := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ <;>
      first | exact fig1T1_isTree.connected | exact fig1T2_isTree.connected | omega
  have hw : ∀ i : Fin 2, (fig1Tw2Graph i).weightCenterSet = {fig1Tw2Root i} :=
    fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;>
        first | exact fig1T1_weightCenterSet | exact fig1T2_weightCenterSet | omega
  have ht10 : t < 10 := by rw [← fig1Tw2_card]; exact ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [fig1OrderTw2, multiWedgeOrder_zero, centroidDist_multiWedge_root hc hw]
    exact ⟨rfl, rfl⟩
  · by_cases ht3 : t ≤ 3
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 3, t = j + 1 := ⟨t - 1, by omega, by omega⟩
      have hcard0 : j < Fintype.card (Fig1Tw2V 0) - 1 := by
        change j < Fintype.card (Option (Fin 3)) - 1; simp; omega
      have hsum0 : (∑ r : Fin (0 : Fin 2).1,
          (Fintype.card (Fig1Tw2V (Fin.castLE (0 : Fin 2).2.le r)) - 1)) = 0 := by
        dsimp; rw [Fin.sum_univ_zero]
      have ht' : (∑ r : Fin (0 : Fin 2).1,
          (Fintype.card (Fig1Tw2V (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + j + 1 <
          Fintype.card (PointedWedgeVertex fig1Tw2Root) := by
        rw [hsum0, fig1Tw2_card]; omega
      have heq := multiWedgeOrder_apply_block fig1Tw2Root fig1Tw2BranchOrders
        fig1Tw2BranchOrders_zero 0 ⟨j, hcard0⟩ ht'
      have hfin : (⟨j + 1, ht⟩ : Fin _) =
          ⟨(∑ r : Fin (0 : Fin 2).1,
            (Fintype.card (Fig1Tw2V (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + j + 1, ht'⟩ :=
        Fin.ext (by dsimp; rw [Fin.sum_univ_zero]; omega)
      have hj4 : j + 1 < Fintype.card (Fig1Tw2V 0) := by
        change j + 1 < Fintype.card (Option (Fin 3)); simp; omega
      have hT1 : fig1Tw2BranchOrders 0 ⟨j + 1, hj4⟩ = fig1OrderT1Fin ⟨j + 1, by omega⟩ := rfl
      have hne0 : fig1Tw2BranchOrders 0 ⟨j + 1, hj4⟩ ≠ fig1Tw2Root 0 := by
        change fig1OrderT1Fin ⟨j + 1, by omega⟩ ≠ none
        rcases j with _ | _ | _ | _ <;> exact Option.some_ne_none _
      rw [hfin, fig1OrderTw2, heq, centroidDist_multiWedge_map hc hw,
        multiWedgeVertexMap_of_ne fig1Tw2Root 0 hne0]
      constructor
      · rw [show (fig1Tw2Graph 0).centroidDist (fig1Tw2BranchOrders 0 ⟨j + 1, _⟩) =
            fig1T1.centroidDist (fig1OrderT1Fin ⟨j + 1, by omega⟩) from
          congrArg fig1T1.centroidDist hT1, fig1T1_centroidDist_eq]
        rcases j with _ | _ | _ | _ <;> first | rfl | omega
      · rcases j with _ | _ | _ | _ <;> first | rfl | omega
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 6, t = j + 4 := ⟨t - 4, by omega, by omega⟩
      have hcard1 : j < Fintype.card (Fig1Tw2V 1) - 1 := by
        change j < Fintype.card Fig1T2V - 1; rw [fig1T2_card]; omega
      have hsum1 : (∑ r : Fin (1 : Fin 2).1,
          (Fintype.card (Fig1Tw2V (Fin.castLE (1 : Fin 2).2.le r)) - 1)) = 3 := by
        dsimp [Fig1Tw2V]; rw [Fin.sum_univ_one]; change Fintype.card (Option (Fin 3)) - 1 = 3
        simp
      have ht' : (∑ r : Fin (1 : Fin 2).1,
          (Fintype.card (Fig1Tw2V (Fin.castLE (1 : Fin 2).2.le r)) - 1)) + j + 1 <
          Fintype.card (PointedWedgeVertex fig1Tw2Root) := by
        rw [hsum1, fig1Tw2_card]; omega
      have heq := multiWedgeOrder_apply_block fig1Tw2Root fig1Tw2BranchOrders
        fig1Tw2BranchOrders_zero 1 ⟨j, hcard1⟩ ht'
      have hfin : (⟨j + 4, ht⟩ : Fin _) =
          ⟨(∑ r : Fin (1 : Fin 2).1,
            (Fintype.card (Fig1Tw2V (Fin.castLE (1 : Fin 2).2.le r)) - 1)) + j + 1, ht'⟩ :=
        Fin.ext (by
          dsimp [Fig1Tw2V]; rw [Fin.sum_univ_one]
          change j + 4 = (Fintype.card (Option (Fin 3)) - 1) + j + 1; simp; omega)
      have hj7 : j + 1 < Fintype.card (Fig1Tw2V 1) := by
        change j + 1 < Fintype.card Fig1T2V; rw [fig1T2_card]; omega
      have hT2 : fig1Tw2BranchOrders 1 ⟨j + 1, hj7⟩ = fig1OrderT2Fin ⟨j + 1, by omega⟩ := rfl
      have hne1 : fig1Tw2BranchOrders 1 ⟨j + 1, hj7⟩ ≠ fig1Tw2Root 1 := by
        change fig1OrderT2Fin ⟨j + 1, by omega⟩ ≠ none
        rcases j with _ | _ | _ | _ | _ | _ | _ <;> exact Option.some_ne_none _
      rw [hfin, fig1OrderTw2, heq, centroidDist_multiWedge_map hc hw,
        multiWedgeVertexMap_of_ne fig1Tw2Root 1 hne1]
      constructor
      · rw [show (fig1Tw2Graph 1).centroidDist (fig1Tw2BranchOrders 1 ⟨j + 1, _⟩) =
            fig1T2.centroidDist (fig1OrderT2Fin ⟨j + 1, by omega⟩) from
          congrArg fig1T2.centroidDist hT2, fig1T2_centroidDist_eq]
        rcases j with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
      · rcases j with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

/-- `fig1LabelTw2` coincides with `labelingOfOrder fig1Tw2 fig1OrderTw2`. -/
theorem fig1LabelTw2_eq_labelingOfOrder (x : PointedWedgeVertex fig1Tw2Root) :
    fig1LabelTw2 x = labelingOfOrder fig1Tw2 fig1OrderTw2 x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderTw2) fig1Tw2_card 5
    (by rw [fig1Tw2_diam, centerParity_eq_one_of_weightCenterSet_eq_singleton
      fig1Tw2_weightCenterSet])
    fig1Tw2LevelSeq (fun t ht ↦ (fig1Tw2_order_apply_spec t ht).1) fig1Tw2ValSeq rfl
    (fun _ ↦ rfl) x]
  conv_lhs =>
    rw [show x = fig1OrderTw2 ⟨(fig1OrderTw2.symm x).1, (fig1OrderTw2.symm x).isLt⟩ from
      (fig1OrderTw2.apply_symm_apply x).symm]
  exact (fig1Tw2_order_apply_spec (fig1OrderTw2.symm x).1 (fig1OrderTw2.symm x).isLt).2

/-- `fig1LabelTw2` is an optimal radio labeling of `fig1Tw2`. -/
theorem fig1LabelTw2_optimal : IsOptimalRadioLabeling fig1Tw2 fig1LabelTw2 :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1Tw2_isTree
    fig1OrderTw2_isLowerBoundOrder fig1LabelTw2_eq_labelingOfOrder

end Fig1Tw2

end Papers.arxiv_2303_06432
