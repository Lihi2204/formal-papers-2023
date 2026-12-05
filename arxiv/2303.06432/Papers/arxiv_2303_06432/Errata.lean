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
public import Papers.arxiv_2303_06432.Examples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Witnesses (`arXiv:2303.06432`)

Concrete, `0`-`sorry` Lean counterexamples and verification theorems for the mathematical and
indexing errata in `NCETDM_Paper_DM-275.tex`:

1. **`erratum_thm21_thm22_K1`** (`NCETDM_Paper_DM-275.tex:123, :156`): the one-vertex tree `K₁`
   (`(⊥ : SimpleGraph Unit)`) satisfies `rn(K₁) = 0 < 1 = lb(K₁)`, showing that the omitted
   `n ≥ 2` (`Nontrivial V`) hypothesis is necessary in Theorems 2.1 and 2.2.
2. **`erratum_eq163_P4`** (`NCETDM_Paper_DM-275.tex:163`): on `P₄ = pathGraph 4`,
   `W(P₄) = {1, 2}`, `L(P₄) = 2`, `w(P₄) = 4`, so `2 L(P₄) + 4 = 2 w(P₄)` whereas
   `L(P₄) ≠ w(P₄) + 4/2`.
3. **`erratum_P3_in_lowerBoundTrees`** (`NCETDM_Paper_DM-275.tex:188`): `P₃ = pathGraph 3` is
   isomorphic to the star `S₂`, hence `P₃ ∈ 𝒯_{lb}` (`rn(P₃) = lb(P₃) = 3`), refuting the claim
   that every odd path `P_{2k+1}` (`k ≥ 1`) fails to be a lower-bound tree.
4. **`erratum_obs31de_centers`, `erratum_obs31de_fig1_centers`**
   (`NCETDM_Paper_DM-275.tex:205–206`): the newly added center vertices of `T_{S_k}` and `T_{D_k}`
   have centroid distance `0 ≠ L_T(w₀) + 1`, illustrated in general and on `fig1TS3`, `fig1TD2`.
5. **`erratum_alg1_index_offset`** (`NCETDM_Paper_DM-275.tex:229`): Algorithm 1's index formula
   `j + ∑_{z=1}^i n_{z-1}` with `n₀ = 0` exceeds the true `(n_z - 1)` prefix offset by `+(i - 1)`,
   going out of bounds and skipping `t = 4` on `fig1Tw2`.
6. **`erratum_thm32_two_alpha_le_diam`** (`NCETDM_Paper_DM-275.tex:242`): combining the
   five-vertex spider `S(2, 1, 1)` (`spider211`) with `S₂ = P₃` in `multiWedge` yields a valid
   Theorem 3.2 tree `W` of diameter `3` whose Algorithm 1 ordering attains `2α = 4 > 3 = diam(W)`,
   so only `2α ≤ diam(W) + 1` holds in general.

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, lines 123, 156, 163, 188, 205–206,
  229, and 242; verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. `K₁` Boundary Condition (`thm21_thm22_K1`) -/

section ErratumK1

/-- On `K₁ = (⊥ : SimpleGraph Unit)`, `rn(K₁) = 0` while both Liu's bound and
`treeRadioLowerBound` equal `1`, demonstrating the necessity of `Nontrivial V` (`n ≥ 2`). -/
theorem erratum_thm21_thm22_K1 :
    let T : SimpleGraph Unit := ⊥
    T.IsTree ∧
      T.radioNumber T.diam = 0 ∧
      treeRadioLowerBound T = 1 ∧
      (Fintype.card Unit - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight = 1 ∧
      ¬(treeRadioLowerBound T ≤ T.radioNumber T.diam) ∧
      ¬((Fintype.card Unit - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight ≤
        T.radioNumber T.diam) := by
  intro T
  have hT : T.IsTree := SimpleGraph.IsTree.of_subsingleton
  have hgw0 : T.graphWeight = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    simpa using T.graphWeight_le_distWeight ()
  have hsing : T.weightCenterSet = {()} := by
    ext v
    simp [T.mem_weightCenterSet_iff, hgw0]
  have hcp : centerParity T = 1 := centerParity_eq_one_of_weightCenterSet_eq_singleton hsing
  have htot : T.totalCentroidDist = 0 := by
    rw [T.totalCentroidDist_def]
    exact Finset.sum_eq_zero fun u _ ↦ T.centroidDist_eq_zero_of_mem (by rw [hsing]; simp)
  have hlb : treeRadioLowerBound T = 1 := by
    rw [treeRadioLowerBound_def, Fintype.card_unit, hcp, htot]
    simp
  have hliu : (Fintype.card Unit - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight = 1 := by
    rw [IsTree.liu_lowerBound_eq_treeRadioLowerBound hT, hlb]
  have hrn : T.radioNumber T.diam = 0 := by
    refine Nat.eq_zero_of_le_zero
      (SimpleGraph.radioNumber_le_iff.mpr ⟨fun _ ↦ 0, ?_, fun _ ↦ le_rfl⟩)
    rw [SimpleGraph.isRadioLabeling_iff]
    intro x y hxy
    exact False.elim (hxy (Subsingleton.elim x y))
  exact ⟨hT, hrn, hlb, hliu, by omega, by omega⟩

end ErratumK1

/-! ### 2. Bicentral Identity Sign Typo on `P₄` (`eq163_P4`) -/

section ErratumP4

private def pathGraph4Dist (u v : Fin 4) : ℕ :=
  Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ))

private theorem pathGraph4_dist_eq (u v : Fin 4) :
    (pathGraph 4).dist u v = pathGraph4Dist u v :=
  pathGraph_dist_eq 4 u v

/-- On `P₄ = pathGraph 4`, the weight centers are `1` and `2`, `totalCentroidDist = 2`, and
`graphWeight = 4`, verifying `2 * L(P₄) + 4 = 2 * w(P₄)` and refuting `L(P₄) = w(P₄) + 4/2`. -/
theorem erratum_eq163_P4 :
    (pathGraph 4).IsTree ∧
      (pathGraph 4).weightCenterSet = {(1 : Fin 4), (2 : Fin 4)} ∧
      (pathGraph 4).Adj 1 2 ∧
      (pathGraph 4).totalCentroidDist = 2 ∧
      (pathGraph 4).graphWeight = 4 ∧
      2 * (pathGraph 4).totalCentroidDist + Fintype.card (Fin 4) =
        2 * (pathGraph 4).graphWeight ∧
      (pathGraph 4).totalCentroidDist ≠
        (pathGraph 4).graphWeight + Fintype.card (Fin 4) / 2 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hW : (pathGraph 4).weightCenterSet = {(1 : Fin 4), (2 : Fin 4)} :=
    SimpleGraph.pathGraph_four_weightCenterSet
  have hadj : (pathGraph 4).Adj 1 2 := by decide
  have hL : (pathGraph 4).totalCentroidDist = 2 := by
    rw [SimpleGraph.totalCentroidDist_def]
    simp_rw [centroidDist_eq_min_of_weightCenterSet_eq_pair hW, pathGraph4_dist_eq]
    decide
  have hgw : (pathGraph 4).graphWeight = 4 := by
    have hid := IsTree.two_mul_totalCentroidDist_add_card_eq_of_pair hT hadj hW
    simp only [Fintype.card_fin] at hid
    omega
  refine ⟨hT, hW, hadj, hL, hgw, ?_, ?_⟩ <;> simp only [Fintype.card_fin] <;> omega

end ErratumP4

/-! ### 3. Counterexample `P₃ ∈ 𝒯_{lb}` (`P3_in_lowerBoundTrees`) -/

section ErratumP3

private def path3IsoStar2 : pathGraph 3 ≃g starGraph (none : Option (Fin 2)) where
  toFun i := match i.1 with | 0 => some 0 | 1 => none | _ => some 1
  invFun
    | none => 1
    | some ⟨0, _⟩ => 0
    | some ⟨_ + 1, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with _ | j
    · rfl
    · fin_cases j <;> rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> simp [pathGraph_adj, starGraph_adj]

/-- `P₃ = pathGraph 3` is isomorphic to the `2`-star `S₂`, hence belongs to `𝒯_{lb}` with
`rn(P₃) = lb(P₃) = 3`. -/
theorem erratum_P3_in_lowerBoundTrees :
    (pathGraph 3).IsTree ∧
      IsLowerBoundTree (pathGraph 3) ∧
      (pathGraph 3).radioNumber (pathGraph 3).diam = 3 ∧
      treeRadioLowerBound (pathGraph 3) = 3 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 3).diam = 2 := by
    rw [iso_diam_eq path3IsoStar2, diam_starGraph (k := 2) (by omega)]
  have hrn : (pathGraph 3).radioNumber (pathGraph 3).diam = 3 := by
    rw [iso_radioNumber_diam_eq path3IsoStar2, radioNumber_starGraph (k := 2) (by omega)]
  have htot : (pathGraph 3).totalCentroidDist = 2 := by
    have heq := path3IsoStar2.totalCentroidDist_eq
    rw [totalCentroidDist_starGraph (k := 2) (by omega)] at heq
    exact heq.symm
  have hcp : centerParity (pathGraph 3) = 1 :=
    centerParity_eq_one_of_weightCenterSet_eq_singleton
      SimpleGraph.pathGraph_three_weightCenterSet
  have hlb : treeRadioLowerBound (pathGraph 3) = 3 := by
    rw [treeRadioLowerBound_def, Fintype.card_fin, hdiam, hcp, htot]
  have his : IsLowerBoundTree (pathGraph 3) :=
    (isLowerBoundTree_def _).mpr ⟨hT, hrn.trans hlb.symm⟩
  exact ⟨hT, his, hrn, hlb⟩

end ErratumP3

/-! ### 4. Center Centroid Distance in `T_{S_k}` and `T_{D_k}` (`obs31de_centers`) -/

section ErratumObs31

/-- The newly added center vertices of `starTree k T w₀` and `doubleStarTree k T w₀` (`k ≥ 2`)
have centroid distance `0`, rather than `T.centroidDist w₀ + 1`. -/
theorem erratum_obs31de_centers {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ : V) :
    (starTree k T w₀).centroidDist (.inl none) = 0 ∧
      (starTree k T w₀).centroidDist (.inl none) ≠ T.centroidDist w₀ + 1 ∧
      (doubleStarTree k T w₀).centroidDist (.inl (.inl none)) = 0 ∧
      (doubleStarTree k T w₀).centroidDist (.inl (.inl none)) ≠ T.centroidDist w₀ + 1 ∧
      (doubleStarTree k T w₀).centroidDist (.inl (.inr none)) = 0 ∧
      (doubleStarTree k T w₀).centroidDist (.inl (.inr none)) ≠ T.centroidDist w₀ + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hS := centroidDist_starTree_root hk hT w₀
  have hDL := centroidDist_doubleStarTree_root_left hk1 hT w₀
  have hDR := centroidDist_doubleStarTree_root_right hk1 hT w₀
  exact ⟨hS, by omega, hDL, by omega, hDR, by omega⟩

/-- Concrete instance of `erratum_obs31de_centers` on `fig1TS3`, `fig1TD2`, and `fig1T`. -/
theorem erratum_obs31de_fig1_centers :
    fig1TS3.centroidDist (.inl none) = 0 ∧
      fig1TS3.centroidDist (.inl none) ≠ fig1T.centroidDist none + 1 ∧
      fig1TD2.centroidDist (.inl (.inl none)) = 0 ∧
      fig1TD2.centroidDist (.inl (.inl none)) ≠ fig1T.centroidDist none + 1 ∧
      fig1TD2.centroidDist (.inl (.inr none)) = 0 ∧
      fig1TD2.centroidDist (.inl (.inr none)) ≠ fig1T.centroidDist none + 1 ∧
      fig1T.centroidDist none = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    erratum_obs31de_centers (k := 3) (by omega) fig1T_isTree none
  obtain ⟨_, _, g3, g4, g5, g6⟩ :=
    erratum_obs31de_centers (k := 2) (by omega) fig1T_isTree none
  have hroot : fig1T.centroidDist none = 0 :=
    centroidDist_eq_zero_of_mem (by rw [fig1T_weightCenterSet]; simp)
  exact ⟨h1, h2, g3, g4, g5, g6, hroot⟩

end ErratumObs31

/-! ### 5. Algorithm 1 Index Offset (`alg1_index_offset`) -/

section ErratumAlg1

/-- Algorithm 1's index expression `j + ∑ z ∈ Finset.Ico 1 i, n z` (from `n₀ = 0` and
`∑_{z=1}^i n_{z-1}`) exceeds the true block offset `j + ∑ z ∈ Finset.Ico 1 i, (n z - 1)` by
`+(i - 1)`, going out of bounds and skipping index `4` on `fig1Tw2`. -/
theorem erratum_alg1_index_offset :
    (∀ {i j : ℕ}, 1 ≤ i → ∀ (n : ℕ → ℕ), (∀ r, 1 ≤ n r) →
      j + (∑ z ∈ Finset.Ico 1 i, n z) =
        (j + ∑ z ∈ Finset.Ico 1 i, (n z - 1)) + (i - 1)) ∧
      Fintype.card (Fig1Tw2V 0) = 4 ∧
      Fintype.card (Fig1Tw2V 1) = 7 ∧
      Fintype.card (PointedWedgeVertex fig1Tw2Root) = 10 ∧
      6 = Fintype.card (Fig1Tw2V 1) - 1 ∧
      6 + (0 + Fintype.card (Fig1Tw2V 0)) =
        Fintype.card (PointedWedgeVertex fig1Tw2Root) ∧
      (∀ j, 1 ≤ j → j ≤ Fintype.card (Fig1Tw2V 0) - 1 → j + 0 ≠ 4) ∧
      (∀ j, 1 ≤ j → j + (0 + Fintype.card (Fig1Tw2V 0)) ≠ 4) := by
  have hc0 : Fintype.card (Fig1Tw2V 0) = 4 := by
    change Fintype.card (Option (Fin 3)) = 4
    simp
  have hc1 : Fintype.card (Fig1Tw2V 1) = 7 := fig1T2_card
  have hcW : Fintype.card (PointedWedgeVertex fig1Tw2Root) = 10 := by
    rw [card_pointedWedgeVertex, Fin.sum_univ_two, Fintype.card_fin, hc0, hc1]
    simp
  refine ⟨fun {i j} _ n hpos ↦ ?_, hc0, hc1, hcW, by omega, by omega,
    fun j _ _ ↦ by omega, fun j _ ↦ by omega⟩
  have hsum : ∑ z ∈ Finset.Ico 1 i, n z =
      ∑ z ∈ Finset.Ico 1 i, ((n z - 1) + 1) :=
    Finset.sum_congr rfl fun z _ ↦ by have := hpos z; omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

end ErratumAlg1

/-! ### 6. Counterexample to `2α ≤ d` on `S(2, 1, 1) *₁ S₂` (`thm32_two_alpha_le_diam`) -/

section ErratumThm32

private def spider211Adj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 0 && v == 4) || (u == 4 && v == 0)

/-- The five-vertex spider `S(2, 1, 1)` on `Fin 5` with root `0`, arm `(0, 1, 2)` of length `2`,
and leaves `3, 4` adjacent to `0`. -/
def spider211 : SimpleGraph (Fin 5) where
  Adj u v := spider211Adj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

private def SpiderArmV : Fin 3 → Type
  | ⟨0, _⟩ => Fin 3
  | ⟨1, _⟩ => Fin 2
  | ⟨2, _⟩ => Fin 2

private instance instFintypeSpiderArmV (i : Fin 3) : Fintype (SpiderArmV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 2))

private instance instDecidableEqSpiderArmV (i : Fin 3) : DecidableEq (SpiderArmV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 2))

private def spiderArmGraph : ∀ i : Fin 3, SimpleGraph (SpiderArmV i)
  | ⟨0, _⟩ => pathGraph 3
  | ⟨1, _⟩ => pathGraph 2
  | ⟨2, _⟩ => pathGraph 2

private def spiderArmRoot : ∀ i : Fin 3, SpiderArmV i
  | ⟨0, _⟩ => (0 : Fin 3)
  | ⟨1, _⟩ => (0 : Fin 2)
  | ⟨2, _⟩ => (0 : Fin 2)

private abbrev SpiderArmVert : Type := PointedWedgeVertex spiderArmRoot

private abbrev spiderArmMW : SimpleGraph SpiderArmVert :=
  multiWedge spiderArmGraph spiderArmRoot

private def spiderArmVal : ∀ {i : Fin 3}, SpiderArmV i → ℕ
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.1
  | ⟨2, _⟩, x => x.1

private theorem spiderArmGraph_dist_eq (i : Fin 3) (u v : SpiderArmV i) :
    (spiderArmGraph i).dist u v = Int.natAbs ((spiderArmVal u : ℤ) - (spiderArmVal v : ℤ)) := by
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact pathGraph_dist_eq _ u v | omega

private theorem spiderArmGraph_dist_root (i : Fin 3) (u : SpiderArmV i) :
    (spiderArmGraph i).dist u (spiderArmRoot i) = spiderArmVal u := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · rw [spiderArmGraph_dist_eq]; simp [spiderArmRoot, spiderArmVal]
  · rw [spiderArmGraph_dist_eq]; simp [spiderArmRoot, spiderArmVal]
  · rw [spiderArmGraph_dist_eq]; simp [spiderArmRoot, spiderArmVal]
  · omega

private def spider211IsoMW : spider211 ≃g spiderArmMW where
  toFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some ⟨0, ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 0)⟩⟩
    | ⟨2, _⟩ => some ⟨0, ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0)⟩⟩
    | ⟨3, _⟩ => some ⟨1, ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0)⟩⟩
    | ⟨4, _⟩ => some ⟨2, ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0)⟩⟩
  invFun
    | none => 0
    | some ⟨⟨0, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 1
    | some ⟨⟨0, _⟩, ⟨⟨2, _⟩, _⟩⟩ => 2
    | some ⟨⟨1, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 3
    | some ⟨⟨2, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 4
    | _ => 0
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  right_inv x := by
    rcases x with _ | ⟨⟨_ | _ | _ | _, hi⟩, ⟨v, hne⟩⟩
    · rfl
    · rcases v with ⟨_ | _ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · rcases v with ⟨_ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · rcases v with ⟨_ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · omega
  map_rel_iff' {a b} := by
    rw [SimpleGraph.multiWedge_def]
    fin_cases a <;> fin_cases b <;>
      simp [spider211, spider211Adj, spiderArmGraph, spiderArmRoot, pathGraph_adj]

/-- `spider211` is a tree. -/
theorem spider211_isTree : spider211.IsTree :=
  spider211IsoMW.isTree_iff.mpr (SimpleGraph.multiWedge_isTree_iff.mpr fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | _ <;> first | exact isTree_pathGraph.mpr (by decide) | omega)

private def spiderArmDist : SpiderArmVert → SpiderArmVert → ℕ
  | none, none => 0
  | none, some q => spiderArmVal q.2.val
  | some p, none => spiderArmVal p.2.val
  | some p, some q =>
    if p.1 = q.1 then Int.natAbs ((spiderArmVal p.2.val : ℤ) - (spiderArmVal q.2.val : ℤ))
    else spiderArmVal p.2.val + spiderArmVal q.2.val

private theorem spiderArmMW_dist_eq (x y : SpiderArmVert) :
    spiderArmMW.dist x y = spiderArmDist x y := by
  have hc : ∀ i : Fin 3, (spiderArmGraph i).Connected := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | _ <;> first | exact connected_pathGraph.mpr (by decide) | omega
  rcases x with _ | p <;> rcases y with _ | q
  · simp [spiderArmDist]
  · dsimp [spiderArmDist]
    rw [SimpleGraph.dist_comm, ← multiWedgeVertexMap_of_ne _ q.1 q.2.2,
      multiWedge_dist_map_root (T := spiderArmGraph) (hc q.1), spiderArmGraph_dist_root]
  · dsimp [spiderArmDist]
    rw [← multiWedgeVertexMap_of_ne _ p.1 p.2.2,
      multiWedge_dist_map_root (T := spiderArmGraph) (hc p.1), spiderArmGraph_dist_root]
  · dsimp [spiderArmDist]
    rw [← multiWedgeVertexMap_of_ne _ p.1 p.2.2, ← multiWedgeVertexMap_of_ne _ q.1 q.2.2]
    by_cases hpq : p.1 = q.1
    · rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩; dsimp only at hpq; subst hpq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        multiWedge_dist_map_same (T := spiderArmGraph) (hc i), spiderArmGraph_dist_eq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        multiWedge_dist_map_diff (T := spiderArmGraph) (hc p.1) (hc q.1) hpq,
        spiderArmGraph_dist_root, spiderArmGraph_dist_root]

private def spider211Dist : Fin 5 → Fin 5 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, _ => 1
  | _, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, _ => 3
  | _, ⟨2, _⟩ => 3
  | _, _ => 2

private theorem spider211_dist_eq (u v : Fin 5) :
    spider211.dist u v = spider211Dist u v := by
  rw [← spider211IsoMW.dist_eq u v, spiderArmMW_dist_eq]
  fin_cases u <;> fin_cases v <;> rfl

/-- Diameter of `spider211` is `3`. -/
theorem spider211_diam : spider211.diam = 3 := by
  have hed := SimpleGraph.connected_iff_ediam_ne_top.mp spider211_isTree.connected
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := spider211.exists_dist_eq_diam
    rw [← huv, spider211_dist_eq]
    fin_cases u <;> fin_cases v <;> decide
  · have hle := spider211.dist_le_diam hed (u := (2 : Fin 5)) (v := (3 : Fin 5))
    rw [spider211_dist_eq] at hle
    exact hle

/-- Unique weight center of `spider211` is `{0}`. -/
theorem spider211_weightCenterSet : spider211.weightCenterSet = {0} := by
  have hlt : ∀ u : Fin 5, u ≠ 0 → spider211.distWeight 0 < spider211.distWeight u := by
    intro u hu
    simp_rw [SimpleGraph.distWeight_def, spider211_dist_eq]
    fin_cases u <;> first | exact absurd rfl hu | decide
  have hmin : spider211.distWeight 0 = spider211.graphWeight := by
    obtain ⟨m, hm⟩ := spider211.exists_distWeight_eq_graphWeight
    by_cases hm0 : m = 0
    · rwa [← hm0]
    · have := hlt m hm0
      have hle := spider211.graphWeight_le_distWeight 0
      omega
  ext u
  rw [SimpleGraph.mem_weightCenterSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ by_contra fun hne ↦ ?_, fun hu ↦ hu ▸ hmin⟩
  have := hlt u hne
  omega

private theorem spider211_centroidDist_eq (u : Fin 5) :
    spider211.centroidDist u = spider211Dist u 0 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton spider211_weightCenterSet,
    spider211_dist_eq]

private def spider211OrderFin : Fin 5 ≃ Fin 5 where
  toFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4 | _ => 1
  invFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1 | _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit lower-bound vertex ordering `[0, 3, 2, 4, 1]` for `spider211`. -/
def spider211Order : Fin (Fintype.card (Fin 5)) ≃ Fin 5 :=
  (finCongr (by simp : Fintype.card (Fin 5) = 5)).trans spider211OrderFin

/-- Zero index of `spider211Order` maps to `0`. -/
theorem spider211Order_zero :
    spider211Order ⟨0, Fintype.card_pos_iff.mpr ⟨(0 : Fin 5)⟩⟩ = 0 := by
  dsimp [spider211Order, spider211OrderFin]; rfl

private def spider211LevelSeq : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 0

private def spider211LevelPref : ℕ → ℕ
  | 0 => 0
  | n + 1 => spider211LevelPref n + (spider211LevelSeq n + spider211LevelSeq (n + 1))

/-- `spider211Order` satisfies `IsLowerBoundOrder` for `spider211`. -/
theorem spider211Order_isLowerBoundOrder : IsLowerBoundOrder spider211 spider211Order := by
  refine (isLowerBoundOrder_def _ _).mpr
    ⟨(isLowerBoundOrderEndpoints_def _ _).mpr ⟨by simp, fun w hW ↦ ?_, fun w₁ w₂ hadj hW ↦ ?_⟩,
      (isLowerBoundOrderDist_def _ _).mpr fun i j hij ↦ ?_⟩
  · rw [spider211_weightCenterSet, Set.singleton_eq_singleton_iff] at hW
    subst hW
    refine ⟨spider211Order_zero, ?_⟩
    dsimp [spider211, spider211Adj, spider211Order, spider211OrderFin]
    rfl
  · rw [spider211_weightCenterSet] at hW
    have h1 : w₁ = 0 := Set.mem_singleton_iff.mp (hW ▸ Set.mem_insert w₁ {w₂})
    have h2 : w₂ = 0 := Set.mem_singleton_iff.mp (hW ▸ Set.mem_insert_of_mem w₁ rfl)
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [centerParity_eq_one_of_weightCenterSet_eq_singleton spider211_weightCenterSet,
      spider211_diam]
    have hsum : (∑ t ∈ Finset.Ico i.1 j.1,
        (if h : t + 1 < Fintype.card (Fin 5) then
          spider211.centroidDist (spider211Order ⟨t, by omega⟩) +
            spider211.centroidDist (spider211Order ⟨t + 1, h⟩)
        else 0)) =
        spider211LevelPref j.1 - spider211LevelPref i.1 := by
      have hterm : ∀ t ∈ Finset.Ico i.1 j.1,
          (if h : t + 1 < Fintype.card (Fin 5) then
            spider211.centroidDist (spider211Order ⟨t, by omega⟩) +
              spider211.centroidDist (spider211Order ⟨t + 1, h⟩)
          else 0) = spider211LevelSeq t + spider211LevelSeq (t + 1) := fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        have hj5 : j.1 < 5 := j.isLt
        have ht5 : t + 1 < Fintype.card (Fin 5) := by simpa using by omega
        rw [dite_eq_left ht5, spider211_centroidDist_eq, spider211_centroidDist_eq]
        rcases t with _ | _ | _ | _ | _ <;> first | rfl | omega
      rw [Finset.sum_congr rfl hterm]
      exact sum_Ico_eq_sub_prefix (fun t ↦ spider211LevelSeq t + spider211LevelSeq (t + 1))
        spider211LevelPref rfl (fun _ ↦ rfl) i.1 j.1 (Nat.le_of_lt hij)
    rw [hsum, spider211_dist_eq]
    have hdec : ∀ a b : Fin 5, a < b →
        (spider211LevelPref b.1 - spider211LevelPref a.1) + (3 + 1) ≤
          spider211Dist (spider211OrderFin a) (spider211OrderFin b) + (b.1 - a.1) * (3 + 1) := by
      decide
    exact hdec (finCongr (by simp : Fintype.card (Fin 5) = 5) i)
      (finCongr (by simp : Fintype.card (Fin 5) = 5) j) hij

/-- `spider211` is a lower-bound tree (`S(2, 1, 1) ∈ 𝒯_{lb}`). -/
theorem spider211_isLowerBoundTree : IsLowerBoundTree spider211 :=
  (isLowerBoundTree_def _).mpr
    ⟨spider211_isTree,
      (IsTree.isRadioLabeling_of_lowerBoundOrder spider211_isTree
        spider211Order_isLowerBoundOrder).2.2⟩

private def star2OrderFin : Fin 3 ≃ Option (Fin 2) where
  toFun | ⟨0, _⟩ => none | ⟨1, _⟩ => some 0 | _ => some 1
  invFun | none => 0 | some ⟨0, _⟩ => 1 | _ => 2
  left_inv i := by rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | rfl | omega
  right_inv x := by rcases x with _ | ⟨_ | _ | _, hi⟩ <;> first | rfl | omega

private def star2Order : Fin (Fintype.card (Option (Fin 2))) ≃ Option (Fin 2) :=
  (finCongr (by simp : Fintype.card (Option (Fin 2)) = 3)).trans star2OrderFin

private def star2Dist : Option (Fin 2) → Option (Fin 2) → ℕ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some b => if a = b then 0 else 2

private theorem star2_dist_eq (x y : Option (Fin 2)) :
    (starGraph (none : Option (Fin 2))).dist x y = star2Dist x y := by
  rcases x with _ | a <;> rcases y with _ | b
  · simp [star2Dist]
  · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj (by simp))
  · exact dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))
  · by_cases hab : a = b
    · subst hab; simp [star2Dist]
    · simp only [star2Dist, hab, ↓reduceIte]; exact starGraph_dist_some_ne hab

private def star2LevelSeq : ℕ → ℕ
  | 0 => 0 | _ => 1

private def star2LevelPref : ℕ → ℕ
  | 0 => 0
  | n + 1 => star2LevelPref n + (star2LevelSeq n + star2LevelSeq (n + 1))

private theorem star2Order_isLowerBoundOrder :
    IsLowerBoundOrder (starGraph (none : Option (Fin 2))) star2Order := by
  refine isLowerBoundOrder_of_singleton_none (by simp) (by decide)
    (weightCenterSet_starGraph (k := 2) (by omega)) star2OrderFin rfl
    (by simp [star2OrderFin, starGraph_adj]) star2LevelSeq star2LevelPref
    (fun t ht ↦ by
      rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton
        (weightCenterSet_starGraph (k := 2) (by omega)), star2_dist_eq]
      rcases t with _ | _ | _ | _ <;> rfl)
    rfl (fun _ ↦ rfl) (fun a b hab ↦ ?_)
  rw [diam_starGraph (k := 2) (by omega), star2_dist_eq]
  have hdec : ∀ a b : Fin 3, a < b →
      (star2LevelPref b.1 - star2LevelPref a.1) + (2 + 1) ≤
        star2Dist (star2OrderFin a) (star2OrderFin b) + (b.1 - a.1) * (2 + 1) := by decide
  exact hdec a b hab

/-- Branch vertex types for `S(2, 1, 1) *₁ S₂`: `Fin 5` at `0` and `Option (Fin 2)` at `1`. -/
@[expose] def SpiderWedgeV : Fin 2 → Type
  | ⟨0, _⟩ => Fin 5
  | ⟨1, _⟩ => Option (Fin 2)

/-- `Fintype` instance for `SpiderWedgeV`. -/
instance instFintypeSpiderWedgeV (i : Fin 2) : Fintype (SpiderWedgeV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Option (Fin 2)))

/-- `DecidableEq` instance for `SpiderWedgeV`. -/
instance instDecidableEqSpiderWedgeV (i : Fin 2) : DecidableEq (SpiderWedgeV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 5))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 2)))

/-- Branch graphs for `S(2, 1, 1) *₁ S₂`: `spider211` at `0` and `S₂` at `1`. -/
def spiderWedgeGraph : ∀ i : Fin 2, SimpleGraph (SpiderWedgeV i)
  | ⟨0, _⟩ => spider211
  | ⟨1, _⟩ => starGraph (none : Option (Fin 2))

/-- Distinguished weight-center roots for `S(2, 1, 1) *₁ S₂`: `0` at `0` and `none` at `1`. -/
def spiderWedgeRoot : ∀ i : Fin 2, SpiderWedgeV i
  | ⟨0, _⟩ => (0 : Fin 5)
  | ⟨1, _⟩ => (none : Option (Fin 2))

/-- Branch lower-bound orderings for `S(2, 1, 1) *₁ S₂`. -/
def spiderWedgeBranchOrders :
    ∀ i : Fin 2, Fin (Fintype.card (SpiderWedgeV i)) ≃ SpiderWedgeV i
  | ⟨0, _⟩ => spider211Order
  | ⟨1, _⟩ => star2Order

/-- Each branch ordering of `S(2, 1, 1) *₁ S₂` starts at the branch's unique weight center. -/
theorem spiderWedgeBranchOrders_zero (i : Fin 2) :
    spiderWedgeBranchOrders i ⟨0, Fintype.card_pos_iff.mpr ⟨spiderWedgeRoot i⟩⟩ =
      spiderWedgeRoot i := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact spider211Order_zero
  · dsimp [spiderWedgeBranchOrders, spiderWedgeRoot, star2Order, star2OrderFin]; rfl
  · omega

/-- Counterexample witnessing that the intermediate step `2α ≤ d` in the proof of the
multi-wedge lower-bound theorem is false on `W = S(2, 1, 1) *₁ S₂`: both branches satisfy all
hypotheses, `W` is a lower-bound tree of diameter `3`, yet the Algorithm 1 ordering `U` has
indices `l < a < m` with `U l = none` (and likewise with `U l ≠ none` in branch `0`), `U a` in
branch `0`, and `U m` in branch `1` such that `W.diam < 2 * W.centroidDist (U a)` (`3 < 4`) while
`2 * W.centroidDist (U a) ≤ W.diam + 1`. -/
theorem erratum_thm32_two_alpha_le_diam :
    let W := multiWedge spiderWedgeGraph spiderWedgeRoot
    let U := multiWedgeOrder spiderWedgeRoot spiderWedgeBranchOrders spiderWedgeBranchOrders_zero
    (∀ i : Fin 2, IsLowerBoundTree (spiderWedgeGraph i)) ∧
      (∀ i : Fin 2, (spiderWedgeGraph i).weightCenterSet = {spiderWedgeRoot i}) ∧
      W.IsTree ∧
      W.diam = 3 ∧
      IsLowerBoundOrder W U ∧
      IsLowerBoundTree W ∧
      (∃ l a m : Fin (Fintype.card (PointedWedgeVertex spiderWedgeRoot)),
        l < a ∧ a < m ∧ U l = none ∧
          (∃ x : SpiderWedgeV 0, x ≠ spiderWedgeRoot 0 ∧
            U a = multiWedgeVertexMap spiderWedgeRoot 0 x) ∧
          (∃ y : SpiderWedgeV 1, y ≠ spiderWedgeRoot 1 ∧
            U m = multiWedgeVertexMap spiderWedgeRoot 1 y) ∧
          W.diam < 2 * W.centroidDist (U a) ∧
          2 * W.centroidDist (U a) ≤ W.diam + 1) ∧
      (∃ l a m : Fin (Fintype.card (PointedWedgeVertex spiderWedgeRoot)),
        l < a ∧ a < m ∧
          (∃ x₀ : SpiderWedgeV 0, x₀ ≠ spiderWedgeRoot 0 ∧
            U l = multiWedgeVertexMap spiderWedgeRoot 0 x₀) ∧
          (∃ x : SpiderWedgeV 0, x ≠ spiderWedgeRoot 0 ∧
            U a = multiWedgeVertexMap spiderWedgeRoot 0 x) ∧
          (∃ y : SpiderWedgeV 1, y ≠ spiderWedgeRoot 1 ∧
            U m = multiWedgeVertexMap spiderWedgeRoot 1 y) ∧
          W.diam < 2 * W.centroidDist (U a) ∧
          2 * W.centroidDist (U a) ≤ W.diam + 1) := by
  intro W U
  have hlb_b : ∀ i : Fin 2, IsLowerBoundTree (spiderWedgeGraph i) := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ <;> first | exact spider211_isLowerBoundTree |
      exact isLowerBoundTree_starGraph (k := 2) (by omega) | omega
  have hT_b : ∀ i : Fin 2, (spiderWedgeGraph i).IsTree := fun i ↦
    ((isLowerBoundTree_def _).mp (hlb_b i)).1
  have hc_b : ∀ i : Fin 2, (spiderWedgeGraph i).Connected := fun i ↦ (hT_b i).connected
  have hw_b : ∀ i : Fin 2, (spiderWedgeGraph i).weightCenterSet = {spiderWedgeRoot i} :=
    fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;> first | exact spider211_weightCenterSet |
        exact weightCenterSet_starGraph (k := 2) (by omega) | omega
  have hu_b : ∀ i : Fin 2, IsLowerBoundOrder (spiderWedgeGraph i) (spiderWedgeBranchOrders i) :=
    fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _ <;> first | exact spider211Order_isLowerBoundOrder |
        exact star2Order_isLowerBoundOrder | omega
  have hW_tree : W.IsTree := SimpleGraph.multiWedge_isTree_iff.mpr hT_b
  have hW_lb : IsLowerBoundTree W := multiWedge_isLowerBoundTree (k := 2) (by omega) hlb_b hw_b
  have hW_ord : IsLowerBoundOrder W U :=
    multiWedgeOrder_isLowerBoundOrder (k := 2) (by omega) hT_b hw_b hu_b
  have hroot_le : ∀ (i : Fin 2) (x : SpiderWedgeV i),
      (spiderWedgeGraph i).dist x (spiderWedgeRoot i) ≤ 2 - i.1 := by
    intro ⟨i, hi⟩ x
    rcases i with _ | _ | _
    · dsimp [SpiderWedgeV, spiderWedgeGraph, spiderWedgeRoot] at x ⊢
      rw [spider211_dist_eq]
      fin_cases x <;> decide
    · dsimp [SpiderWedgeV, spiderWedgeGraph, spiderWedgeRoot] at x ⊢
      rw [star2_dist_eq]
      cases x <;> simp [star2Dist]
    · omega
  have hW_diam : W.diam = 3 := by
    apply le_antisymm
    · obtain ⟨u, v, huv⟩ := W.exists_dist_eq_diam
      rw [← huv]
      have hdiam_le : ∀ i : Fin 2, (spiderWedgeGraph i).diam ≤ 3 := fun ⟨i, hi⟩ ↦ by
        rcases i with _ | _ | _
        · dsimp [SpiderWedgeV, spiderWedgeGraph]; rw [spider211_diam]
        · dsimp [SpiderWedgeV, spiderWedgeGraph]
          rw [diam_starGraph (k := 2) (by omega)]; omega
        · omega
      rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
      · simp
      · rw [SimpleGraph.dist_comm, ← multiWedgeVertexMap_of_ne _ j b.2,
          multiWedge_dist_map_root (hc_b j)]
        have := hroot_le j b.1; omega
      · rw [← multiWedgeVertexMap_of_ne _ i a.2, multiWedge_dist_map_root (hc_b i)]
        have := hroot_le i a.1; omega
      · rw [← multiWedgeVertexMap_of_ne _ i a.2, ← multiWedgeVertexMap_of_ne _ j b.2]
        by_cases hij : i = j
        · subst hij
          rw [multiWedge_dist_map_same (hc_b i)]
          have : Nonempty (SpiderWedgeV i) := ⟨spiderWedgeRoot i⟩
          have hed := SimpleGraph.connected_iff_ediam_ne_top.mp (hc_b i)
          exact ((spiderWedgeGraph i).dist_le_diam hed).trans (hdiam_le i)
        · rw [multiWedge_dist_map_diff (hc_b i) (hc_b j) hij]
          have ha := hroot_le i a.1
          have hb := hroot_le j b.1
          have hne := Fin.val_injective.ne hij
          omega
    · have hle := diam_le_multiWedge_diam (T := spiderWedgeGraph) (w := spiderWedgeRoot) hc_b 0
      dsimp [SpiderWedgeV, spiderWedgeGraph] at hle
      rwa [spider211_diam] at hle
  have hcard0 : Fintype.card (SpiderWedgeV 0) = 5 := by
    change Fintype.card (Fin 5) = 5; simp
  have hcard1 : Fintype.card (SpiderWedgeV 1) = 3 := by
    change Fintype.card (Option (Fin 2)) = 3; simp
  have hcardW : Fintype.card (PointedWedgeVertex spiderWedgeRoot) = 7 := by
    rw [card_pointedWedgeVertex, Fin.sum_univ_two, Fintype.card_fin, hcard0, hcard1]; decide
  have hU0 : U ⟨0, by rw [hcardW]; omega⟩ = none :=
    multiWedgeOrder_zero spiderWedgeRoot spiderWedgeBranchOrders spiderWedgeBranchOrders_zero _
  have hU1 : U ⟨1, by rw [hcardW]; omega⟩ =
      multiWedgeVertexMap spiderWedgeRoot 0 (3 : Fin 5) := by
    have ht1 : (∑ r : Fin (0 : Fin 2).1,
        (Fintype.card (SpiderWedgeV (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + 0 + 1 <
        Fintype.card (PointedWedgeVertex spiderWedgeRoot) := by
      dsimp; rw [Fin.sum_univ_zero, hcardW]; omega
    have hfin : (⟨1, by rw [hcardW]; omega⟩ : Fin _) =
        ⟨(∑ r : Fin (0 : Fin 2).1,
          (Fintype.card (SpiderWedgeV (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + 0 + 1, ht1⟩ :=
      Fin.ext (by dsimp; rw [Fin.sum_univ_zero])
    rw [hfin]
    exact multiWedgeOrder_apply_block spiderWedgeRoot spiderWedgeBranchOrders
      spiderWedgeBranchOrders_zero 0 ⟨0, by rw [hcard0]; omega⟩ ht1
  have hU2 : U ⟨2, by rw [hcardW]; omega⟩ =
      multiWedgeVertexMap spiderWedgeRoot 0 (2 : Fin 5) := by
    have ht2 : (∑ r : Fin (0 : Fin 2).1,
        (Fintype.card (SpiderWedgeV (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + 1 + 1 <
        Fintype.card (PointedWedgeVertex spiderWedgeRoot) := by
      dsimp; rw [Fin.sum_univ_zero, hcardW]; omega
    have hfin : (⟨2, by rw [hcardW]; omega⟩ : Fin _) =
        ⟨(∑ r : Fin (0 : Fin 2).1,
          (Fintype.card (SpiderWedgeV (Fin.castLE (0 : Fin 2).2.le r)) - 1)) + 1 + 1, ht2⟩ :=
      Fin.ext (by dsimp; rw [Fin.sum_univ_zero])
    rw [hfin]
    exact multiWedgeOrder_apply_block spiderWedgeRoot spiderWedgeBranchOrders
      spiderWedgeBranchOrders_zero 0 ⟨1, by rw [hcard0]; omega⟩ ht2
  have hU5 : U ⟨5, by rw [hcardW]; omega⟩ =
      multiWedgeVertexMap spiderWedgeRoot 1 (some 0 : Option (Fin 2)) := by
    have hcast : Fin.castLE (1 : Fin 2).2.le (0 : Fin 1) = 0 := rfl
    have ht5 : (∑ r : Fin (1 : Fin 2).1,
        (Fintype.card (SpiderWedgeV (Fin.castLE (1 : Fin 2).2.le r)) - 1)) + 0 + 1 <
        Fintype.card (PointedWedgeVertex spiderWedgeRoot) := by
      dsimp; rw [Fin.sum_univ_one, hcast, hcard0, hcardW]; omega
    have hfin : (⟨5, by rw [hcardW]; omega⟩ : Fin _) =
        ⟨(∑ r : Fin (1 : Fin 2).1,
          (Fintype.card (SpiderWedgeV (Fin.castLE (1 : Fin 2).2.le r)) - 1)) + 0 + 1, ht5⟩ :=
      Fin.ext (by dsimp; rw [Fin.sum_univ_one, hcast, hcard0])
    rw [hfin]
    exact multiWedgeOrder_apply_block spiderWedgeRoot spiderWedgeBranchOrders
      spiderWedgeBranchOrders_zero 1 ⟨0, by rw [hcard1]; omega⟩ ht5
  have hcent2 : W.centroidDist (U ⟨2, by rw [hcardW]; omega⟩) = 2 := by
    rw [hU2, centroidDist_multiWedge_map hc_b hw_b 0 (2 : Fin 5)]
    have hce : (spiderWedgeGraph 0).centroidDist (2 : Fin 5) = spider211.centroidDist 2 := by
      dsimp [SpiderWedgeV, spiderWedgeGraph]; congr!
    rw [hce, spider211_centroidDist_eq]; rfl
  have hne2 : ((2 : Fin 5) : SpiderWedgeV 0) ≠ spiderWedgeRoot 0 := by
    dsimp [SpiderWedgeV, spiderWedgeRoot]; decide
  have hne3 : ((3 : Fin 5) : SpiderWedgeV 0) ≠ spiderWedgeRoot 0 := by
    dsimp [SpiderWedgeV, spiderWedgeRoot]; decide
  have hne_s0 : (some 0 : SpiderWedgeV 1) ≠ spiderWedgeRoot 1 := by
    dsimp [SpiderWedgeV, spiderWedgeRoot]; exact Option.some_ne_none 0
  refine ⟨hlb_b, hw_b, hW_tree, hW_diam, hW_ord, hW_lb, ?_, ?_⟩
  · refine ⟨⟨0, by rw [hcardW]; omega⟩, ⟨2, by rw [hcardW]; omega⟩,
      ⟨5, by rw [hcardW]; omega⟩, Fin.mk_lt_mk.mpr (by decide),
      Fin.mk_lt_mk.mpr (by decide), hU0, ⟨(2 : Fin 5), hne2, hU2⟩,
      ⟨(some 0 : Option (Fin 2)), hne_s0, hU5⟩, ?_, ?_⟩
    · rw [hW_diam, hcent2]; omega
    · rw [hW_diam, hcent2]
  · refine ⟨⟨1, by rw [hcardW]; omega⟩, ⟨2, by rw [hcardW]; omega⟩,
      ⟨5, by rw [hcardW]; omega⟩, Fin.mk_lt_mk.mpr (by decide),
      Fin.mk_lt_mk.mpr (by decide), ⟨(3 : Fin 5), hne3, hU1⟩,
      ⟨(2 : Fin 5), hne2, hU2⟩, ⟨(some 0 : Option (Fin 2)), hne_s0, hU5⟩, ?_, ?_⟩
    · rw [hW_diam, hcent2]; omega
    · rw [hW_diam, hcent2]

end ErratumThm32

end Papers.arxiv_2303_06432
