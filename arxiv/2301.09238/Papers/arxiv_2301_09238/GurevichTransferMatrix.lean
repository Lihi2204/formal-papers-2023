module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gonçalves, Danilo Royer, Felipe
   Augusto Tasca, "Entropy of Local Homeomorphisms With Applications to Infinite Alphabet Shift
   Spaces", arXiv:2301.09238, https://arxiv.org/abs/2301.09238, DOI:
   https://doi.org/10.1093/imrn/rnad205. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.DirectedGraph
public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import Papers.arxiv_2301_09238.GraphMetricsEntropy
public import Papers.arxiv_2301_09238.GraphSubgraphEntropy

/-!
# Transfer-Matrix Word Coding for Bowen–Gurevich Separation Counts

This module provides the `Option F_L` marked-word encoding and transfer-matrix counting bounds used
in Section 7.3 of `arXiv:2301.09238`:

1. **Bowen separation bound (`gurevich_ssepCard_le_wCard`)**: truncating Gurevich edge labels above
   a threshold `L` bounds `DR.ssepCard` on `shiftDeaconuRenaultMap G hns hrf` by the number of
   `Option F_L`-marked finite graph words of length `n + M`.
2. **Transfer-matrix word bounds (`QWords_trunc_lower`, `QWords_inf_upper`)**: decomposing marked
   paths at consecutive `F_L`-hits relates `QWords` cardinalities below to powers of the truncated
   transfer matrix `transMatTrunc` and above to powers of the infinite-gap transfer matrix
   `transMatInf`.

## Main declarations

* `Papers.arxiv_2301_09238.GraphShift.HasNonePath`,
  `Papers.arxiv_2301_09238.GraphShift.wOfList`,
  `Papers.arxiv_2301_09238.GraphShift.allOptWords`,
  `Papers.arxiv_2301_09238.GraphShift.markedGraphWords`,
  `Papers.arxiv_2301_09238.GraphShift.gurevich_ssepCard_le_wCard`.
* `Papers.arxiv_2301_09238.GraphShift.edgeCountNone`,
  `Papers.arxiv_2301_09238.GraphShift.transTerm`,
  `Papers.arxiv_2301_09238.GraphShift.transMatTrunc`,
  `Papers.arxiv_2301_09238.GraphShift.transMatInf`,
  `Papers.arxiv_2301_09238.GraphShift.QWords`,
  `Papers.arxiv_2301_09238.GraphShift.QWords_trunc_lower`,
  `Papers.arxiv_2301_09238.GraphShift.QWords_inf_upper`.

## Source correspondence

Supporting transfer-matrix and word-coding machinery for `\label{andorinha}` (Section 7.3,
`main.tex:1361–1366`) of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal Filter Function Set

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

namespace GraphShift

section TransferMatrix

/-! ### 1. `Option F_L` Word Encoding and Bowen Separation Upper Bound -/

/-- Existence of a `g`-step path from `w` to `v` in `G` whose edges all avoid `F_L`. -/
def HasNonePath {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E) (g : ℕ) (w v : V) :
    Prop :=
  ∃ γ : List E, γ.length = g ∧ G.toUltragraph.IsPath γ ∧ (∀ e ∈ γ, e ∉ F_L) ∧
    if hne : γ ≠ [] then G.source (γ.head hne) = w ∧ G.range (γ.getLast hne) = v else w = v

theorem hasNonePath_def {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E) (g : ℕ)
    (w v : V) :
    HasNonePath G F_L g w v ↔
      ∃ γ : List E, γ.length = g ∧ G.toUltragraph.IsPath γ ∧ (∀ e ∈ γ, e ∉ F_L) ∧
        if hne : γ ≠ [] then G.source (γ.head hne) = w ∧ G.range (γ.getLast hne) = v
        else w = v := Iff.rfl

/-- Encode a list of edges by recording edges in `F_L` as `some` and all other edges as `none`. -/
noncomputable def wOfList {E : Type*} (F_L : Finset E) : List E → List (Option F_L) := by
  classical exact List.map fun e ↦ if he : e ∈ F_L then some ⟨e, he⟩ else none

@[simp, grind =] theorem wOfList_length {E : Type*} (F_L : Finset E) (α : List E) :
    (wOfList F_L α).length = α.length := List.length_map _

theorem wOfList_append {E : Type*} (F_L : Finset E) (α β : List E) :
    wOfList F_L (α ++ β) = wOfList F_L α ++ wOfList F_L β := by
  classical simp [wOfList]

theorem wOfList_take {E : Type*} (F_L : Finset E) (α : List E) (n : ℕ) :
    wOfList F_L (α.take n) = (wOfList F_L α).take n := by
  classical simp [wOfList, List.map_take]

theorem wOfList_drop {E : Type*} (F_L : Finset E) (α : List E) (n : ℕ) :
    wOfList F_L (α.drop n) = (wOfList F_L α).drop n := by
  classical simp [wOfList, List.map_drop]

theorem wOfList_cons_mem {E : Type*} {F_L : Finset E} {e : E} (he : e ∈ F_L) (t : List E) :
    wOfList F_L (e :: t) = some ⟨e, he⟩ :: wOfList F_L t := by
  classical simp [wOfList, he]

theorem wOfList_eq_replicate_none {E : Type*} (F_L : Finset E) {γ : List E}
    (hnone : ∀ e ∈ γ, e ∉ F_L) :
    wOfList F_L γ = List.replicate γ.length (none : Option F_L) := by
  classical
  induction γ with
  | nil => simp [wOfList]
  | cons a t ih =>
    simp only [wOfList, List.map_cons, dite_eq_right (hnone a (by simp)), List.length_cons,
      List.replicate_succ, List.cons.injEq, true_and]
    exact ih fun e he ↦ hnone e (by simp [he])

/-- Finite set of all `Option F_L` lists of length `ℓ`. -/
noncomputable def allOptWords {E : Type*} (F_L : Finset E) (ℓ : ℕ) :
    Finset (List (Option F_L)) := by
  classical exact Finset.univ.image fun f : Fin ℓ → Option F_L ↦ List.ofFn f

theorem mem_allOptWords_iff {E : Type*} {F_L : Finset E} {ℓ : ℕ} {w : List (Option F_L)} :
    w ∈ allOptWords F_L ℓ ↔ w.length = ℓ := by
  classical
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨f, _, rfl⟩; simp
  · refine Finset.mem_image.mpr ⟨fun i ↦ w[i.1]'(hw ▸ i.2), Finset.mem_univ _, ?_⟩
    subst hw; simp

/-- Finite set of all `Option F_L`-marked words arising from finite graph paths of length `ℓ`. -/
noncomputable def markedGraphWords {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (ℓ : ℕ) : Finset (List (Option F_L)) := by
  classical exact (allOptWords F_L ℓ).filter fun w ↦
    ∃ α ∈ finitePaths G ℓ, wOfList F_L α = w

theorem mem_markedGraphWords_iff {V E : Type*} {G : DirectedGraph V E} {F_L : Finset E}
    {ℓ : ℕ} {w : List (Option F_L)} :
    w ∈ markedGraphWords G F_L ℓ ↔ ∃ α ∈ finitePaths G ℓ, wOfList F_L α = w := by
  classical
  simp only [markedGraphWords, Finset.mem_filter, mem_allOptWords_iff]
  exact ⟨fun h ↦ h.2, fun ⟨α, hα, hw⟩ ↦ ⟨hw ▸ by simp [hα.1], α, hα, hw⟩⟩

/-- Every `(n, ε)`-separated subset of `shiftDeaconuRenaultMap G hns hrf` under the Gurevich
metric has cardinality bounded by `(markedGraphWords G F_L (n + M)).card`. -/
theorem gurevich_ssepCard_le_wCard {V E : Type*} {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) (h : E ↪ ℕ+) {K : Set G.toUltragraph.ShiftPoint}
    {ε : ℝ} (hε : 0 < ε) {M L : ℕ} (hM : (1 / 2 : ℝ) ^ M < ε / 4) (hL_pos : 1 ≤ L)
    (hL : (1 : ℝ) / (L : ℝ) < ε / 4) (F_L : Finset E) (hFL : ∀ e, e ∈ F_L ↔ (h e : ℕ) ≤ L)
    (n : ℕ) (hn : 1 ≤ n) :
    @DR.ssepCard G.toUltragraph.ShiftPoint (G.gurevichMetricSpace hrf h)
      (shiftDeaconuRenaultMap G hns hrf) n ε K ≤
      ((markedGraphWords G F_L (n + M)).card : ℕ∞) := by
  classical
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.gurevichMetricSpace hrf h
  let S := shiftDeaconuRenaultMap G hns hrf
  rw [DR.ssepCard_eq_sepCard_inter_iterDom S, shiftDeaconuRenaultMap_iterDom_eq_univ, inter_univ,
    DR.sepCard_le_iff]
  intro A hA
  let φ : G.toUltragraph.ShiftPoint → List (Option F_L) :=
    fun x ↦ wOfList F_L (x.prefixList (n + M))
  have hφ_mem : ∀ x, φ x ∈ markedGraphWords G F_L (n + M) := fun x ↦
    mem_markedGraphWords_iff.mpr ⟨x.prefixList (n + M),
      ⟨by rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp, x.prefixList_isPath (n + M)⟩, rfl⟩
  have hφ_inj : Set.InjOn φ A := fun x hx y hy heq ↦ by
    by_contra hne
    have hlt := ((DR.isSeparated_iff S).mp hA).2 x hx y hy hne
    have hcoord : ∀ k < n + M, G.edgeAt hrf x k = G.edgeAt hrf y k ∨
        (L < (h (G.edgeAt hrf x k) : ℕ) ∧ L < (h (G.edgeAt hrf y k) : ℕ)) := fun k hk ↦ by
      have hget := congrArg (fun l : List (Option F_L) ↦ l[k]?) heq
      simp only [φ, wOfList, G.prefixList_eq_ofFn_edgeAt hrf, List.map_ofFn,
        List.getElem?_ofFn, hk, ↓reduceDIte] at hget
      have hget' := Option.some.inj hget
      dsimp only [Function.comp_apply] at hget'
      by_cases hxk : G.edgeAt hrf x k ∈ F_L <;> by_cases hyk : G.edgeAt hrf y k ∈ F_L
      · rw [dite_eq_left hxk, dite_eq_left hyk] at hget'
        exact Or.inl (congrArg Subtype.val (Option.some.inj hget'))
      · rw [dite_eq_left hxk, dite_eq_right hyk] at hget'; simp at hget'
      · rw [dite_eq_right hxk, dite_eq_left hyk] at hget'; simp at hget'
      · exact Or.inr ⟨not_le.mp ((hFL _).not.mp hxk), not_le.mp ((hFL _).not.mp hyk)⟩
    have hle : DR.dynDist S n x y ≤ ε / 2 := by
      rw [DR.dynDist_le_iff S hn, DR.orbitDomainIndices_eq_range_of_mem S (by simp [S]),
        DR.orbitDomainIndices_eq_range_of_mem S (by simp [S])]
      intro i hi _
      have hi_lt : i < n := Finset.mem_range.mp hi
      change G.gurevichDist hrf h (S.toFun^[i] x) (S.toFun^[i] y) ≤ ε / 2
      rw [gurevichDist_def, ← (summable_gurevichTerm hrf h (S.toFun^[i] x) (S.toFun^[i] y)
        ).sum_add_tsum_nat_add M]
      have hs_half : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) := by
        simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
      have ht_half : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
        have h1 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) =
            (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
          simpa [pow_succ'] using summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
        rw [h1, tsum_geometric_two]; norm_num
      have hhead : (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) *
          |(1 : ℝ) / ((h (G.edgeAt hrf (S.toFun^[i] x) j) : ℕ) : ℝ) -
            1 / ((h (G.edgeAt hrf (S.toFun^[i] y) j) : ℕ) : ℝ)|) ≤ ε / 4 := by
        have hterm : ∀ j ∈ Finset.range M,
            |(1 : ℝ) / ((h (G.edgeAt hrf (S.toFun^[i] x) j) : ℕ) : ℝ) -
              1 / ((h (G.edgeAt hrf (S.toFun^[i] y) j) : ℕ) : ℝ)| ≤ ε / 4 := fun j hj ↦ by
          have hj_lt := Finset.mem_range.mp hj
          simp only [S, shiftDeaconuRenaultMap_toFun, edgeAt_iterate_shiftFun]
          rcases hcoord (j + i) (by omega) with heq' | ⟨hxL, hyL⟩
          · rw [heq', sub_self, abs_zero]; positivity
          · have hxinv : (1 : ℝ) / ((h (G.edgeAt hrf x (j + i)) : ℕ) : ℝ) ≤ 1 / (L : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hxL.le)
            have hyinv : (1 : ℝ) / ((h (G.edgeAt hrf y (j + i)) : ℕ) : ℝ) ≤ 1 / (L : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hyL.le)
            have hxp : (0 : ℝ) < 1 / ((h (G.edgeAt hrf x (j + i)) : ℕ) : ℝ) := by positivity
            have hyp : (0 : ℝ) < 1 / ((h (G.edgeAt hrf y (j + i)) : ℕ) : ℝ) := by positivity
            exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hL.le
        have hsum_pow : (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 :=
          (hs_half.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans_eq ht_half
        calc _ ≤ ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) * (ε / 4) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm j hj) (by positivity)
          _ = (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1)) * (ε / 4) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hsum_pow (by positivity)
          _ = ε / 4 := one_mul _
      have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + M + 1) *
          |(1 : ℝ) / ((h (G.edgeAt hrf (S.toFun^[i] x) (j + M)) : ℕ) : ℝ) -
            1 / ((h (G.edgeAt hrf (S.toFun^[i] y) (j + M)) : ℕ) : ℝ)|) ≤ ε / 4 := by
        refine ((((summable_gurevichTerm hrf h (S.toFun^[i] x) (S.toFun^[i] y)).comp_injective
          (add_left_injective M)).tsum_le_tsum (fun j ↦ ?_) (hs_half.mul_left ((1 / 2 : ℝ) ^ M))
          ).trans_eq (by rw [hs_half.tsum_mul_left, ht_half, mul_one])).trans hM.le
        have hmem (c : ℕ+) : (0 : ℝ) < 1 / ((c : ℕ) : ℝ) ∧ 1 / ((c : ℕ) : ℝ) ≤ 1 :=
          ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr c.pos) (by positivity)⟩
        have hmx := hmem (h (G.edgeAt hrf (S.toFun^[i] x) (j + M)))
        have hmy := hmem (h (G.edgeAt hrf (S.toFun^[i] y) (j + M)))
        have habs : |(1 : ℝ) / ((h (G.edgeAt hrf (S.toFun^[i] x) (j + M)) : ℕ) : ℝ) -
            1 / ((h (G.edgeAt hrf (S.toFun^[i] y) (j + M)) : ℕ) : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        refine (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq ?_
        dsimp only; rw [mul_one, ← pow_add]; congr 1; omega
      linarith
    linarith
  calc A.encard = (φ '' A).encard := hφ_inj.encard_image.symm
    _ ≤ (markedGraphWords G F_L (n + M) : Set (List (Option F_L))).encard :=
        Set.encard_mono (by rintro _ ⟨x, _, rfl⟩; exact Finset.mem_coe.mpr (hφ_mem x))
    _ = ((markedGraphWords G F_L (n + M)).card : ℕ∞) := by simp

/-! ### 2. Transfer-Matrix Counting of `F_L`-Marked Graph Words -/

/-- Number of `F_L`-edges emitted from `w` followed by a `g`-step `F_L`-avoiding path to `v`. -/
noncomputable def edgeCountNone {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (w v : V) (g : ℕ) : ℕ := by
  classical
  exact (F_L.filter fun e ↦ G.source e = w ∧ HasNonePath G F_L g (G.range e) v).card

theorem edgeCountNone_le_card {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (w v : V) (g : ℕ) : edgeCountNone G F_L w v g ≤ F_L.card := by
  classical exact Finset.card_filter_le _ _

/-- Single gap-`g` transfer-matrix term `r^(g+1) * edgeCountNone G F_L u v g`. -/
noncomputable def transTerm {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) (r : ℝ) (u v : V_L) (g : ℕ) : ℝ :=
  r ^ (g + 1) * (edgeCountNone G F_L u.1 v.1 g : ℝ)

theorem transTerm_def {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) (r : ℝ) (u v : V_L) (g : ℕ) :
    transTerm G F_L V_L r u v g = r ^ (g + 1) * (edgeCountNone G F_L u.1 v.1 g : ℝ) := rfl

theorem transTerm_nonneg {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) {r : ℝ} (hr : 0 ≤ r) (u v : V_L) (g : ℕ) :
    0 ≤ transTerm G F_L V_L r u v g :=
  mul_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)

/-- Truncated `V_L × V_L` transfer matrix summing gaps `g ≤ T`. -/
noncomputable def transMatTrunc {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) (r : ℝ) (T : ℕ) : Matrix V_L V_L ℝ :=
  Matrix.of fun u v ↦ ∑ g ∈ Finset.range (T + 1), transTerm G F_L V_L r u v g

@[simp, grind =] theorem transMatTrunc_apply {V E : Type*} (G : DirectedGraph V E)
    (F_L : Finset E) (V_L : Finset V) (r : ℝ) (T : ℕ) (u v : V_L) :
    transMatTrunc G F_L V_L r T u v =
      ∑ g ∈ Finset.range (T + 1), transTerm G F_L V_L r u v g := rfl

theorem transMatTrunc_nonneg {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) {r : ℝ} (hr : 0 ≤ r) (T : ℕ) (u v : V_L) :
    0 ≤ transMatTrunc G F_L V_L r T u v := by
  rw [transMatTrunc_apply]
  exact Finset.sum_nonneg fun g _ ↦ transTerm_nonneg G F_L V_L hr u v g

/-- Infinite-gap `V_L × V_L` transfer matrix summing `transTerm G F_L V_L r u v g` over `g : ℕ`. -/
noncomputable def transMatInf {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) (r : ℝ) : Matrix V_L V_L ℝ :=
  Matrix.of fun u v ↦ ∑' g : ℕ, transTerm G F_L V_L r u v g

@[simp, grind =] theorem transMatInf_apply {V E : Type*} (G : DirectedGraph V E)
    (F_L : Finset E) (V_L : Finset V) (r : ℝ) (u v : V_L) :
    transMatInf G F_L V_L r u v = ∑' g : ℕ, transTerm G F_L V_L r u v g := rfl

theorem transMatInf_nonneg {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) {r : ℝ} (hr : 0 ≤ r) (u v : V_L) :
    0 ≤ transMatInf G F_L V_L r u v :=
  tsum_nonneg fun g ↦ transTerm_nonneg G F_L V_L hr u v g

/-- Marked words of length `ℓ` arising from paths of edges in `E_sub` starting in `F_L` at
`u.1`, ending at `v.1`, and having exactly `k` occurrences of `F_L`. -/
noncomputable def QWords {V E : Type*} (G : DirectedGraph V E) (F_L : Finset E)
    (V_L : Finset V) (E_sub : Set E) (k : ℕ) (u v : V_L) (ℓ : ℕ) :
    Finset (List (Option F_L)) := by
  classical
  exact (allOptWords F_L ℓ).filter fun w ↦
    w.countP Option.isSome = k ∧
    ∃ (α : List E) (hne : α ≠ []), α.length = ℓ ∧ G.toUltragraph.IsPath α ∧
      (∀ e ∈ α, e ∈ E_sub) ∧ α.head hne ∈ F_L ∧ wOfList F_L α = w ∧
      G.source (α.head hne) = u.1 ∧ G.range (α.getLast hne) = v.1

theorem mem_QWords_iff {V E : Type*} {G : DirectedGraph V E} {F_L : Finset E}
    {V_L : Finset V} {E_sub : Set E} {k : ℕ} {u v : V_L} {ℓ : ℕ} {w : List (Option F_L)} :
    w ∈ QWords G F_L V_L E_sub k u v ℓ ↔
      w.countP Option.isSome = k ∧
      ∃ (α : List E) (hne : α ≠ []), α.length = ℓ ∧ G.toUltragraph.IsPath α ∧
        (∀ e ∈ α, e ∈ E_sub) ∧ α.head hne ∈ F_L ∧ wOfList F_L α = w ∧
        G.source (α.head hne) = u.1 ∧ G.range (α.getLast hne) = v.1 := by
  classical
  simp only [QWords, Finset.mem_filter, mem_allOptWords_iff]
  refine ⟨fun h ↦ h.2, fun ⟨hc, α, hne, hlen, hp, hsub, hhd, hw, hsrc, hlst⟩ ↦
    ⟨hw ▸ by simp [hlen], hc, α, hne, hlen, hp, hsub, hhd, hw, hsrc, hlst⟩⟩

theorem countP_isSome_wOfList {E : Type*} [DecidableEq E] (F_L : Finset E) (α : List E) :
    (wOfList F_L α).countP Option.isSome =
      (Finset.univ.filter fun i : Fin α.length ↦ α[i.1] ∈ F_L).card := by
  classical
  induction α with
  | nil => simp [wOfList]
  | cons a t ih =>
    rw [wOfList, List.map_cons, List.countP_cons]
    let S := Finset.univ.filter fun i : Fin (a :: t).length ↦ (a :: t)[i.1] ∈ F_L
    have hsplit : S = (if a ∈ F_L then {(0 : Fin (a :: t).length)} else ∅) ∪
        ((Finset.univ.filter fun i : Fin t.length ↦ t[i.1] ∈ F_L).image Fin.succ) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · by_cases ha : a ∈ F_L <;> simp [S, ha]
      · by_cases ha : a ∈ F_L <;> simp [S, ha, Fin.succ_ne_zero, Fin.succ_inj]
    have hdisj : Disjoint (if a ∈ F_L then ({(0 : Fin (a :: t).length)} : Finset _) else ∅)
        ((Finset.univ.filter fun i : Fin t.length ↦ t[i.1] ∈ F_L).image Fin.succ) := by
      by_cases ha : a ∈ F_L
      · rw [ite_eq_left ha, Finset.disjoint_singleton_left]; simp [Fin.succ_ne_zero]
      · rw [ite_eq_right ha]; exact Finset.disjoint_empty_left _
    have hcard : S.card = (if a ∈ F_L then 1 else 0) +
        (Finset.univ.filter fun i : Fin t.length ↦ t[i.1] ∈ F_L).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.succ_injective _)]
      by_cases ha : a ∈ F_L <;> simp [ha]
    have hS : S.card =
        (Finset.univ.filter fun i : Fin (a :: t).length ↦ (a :: t)[i.1] ∈ F_L).card := rfl
    rw [← hS, hcard, ← ih]
    by_cases ha : a ∈ F_L <;> simp [wOfList, ha, Nat.add_comm]

/-- Lower bound relating powers of the truncated transfer matrix `transMatTrunc` to `QWords` in
the finite subgraph `H`. -/
theorem QWords_trunc_lower {V E : Type*} [DecidableEq V] {G : DirectedGraph V E}
    (F_L : Finset E) {V_L : Finset V} (hV_rng : ∀ e ∈ F_L, G.range e ∈ V_L)
    (T : ℕ) (H : G.Subgraph) (hHF : (F_L : Set E) ⊆ H.edges)
    (π : V → V → ℕ → List E)
    (hπ : ∀ w ∈ V_L, ∀ v ∈ V_L, ∀ g ≤ T, HasNonePath G F_L g w v →
      (π w v g).length = g ∧ G.toUltragraph.IsPath (π w v g) ∧ (∀ e ∈ π w v g, e ∉ F_L) ∧
      (∀ e ∈ π w v g, e ∈ H.edges) ∧
      if hne : π w v g ≠ [] then G.source ((π w v g).head hne) = w ∧
        G.range ((π w v g).getLast hne) = v else w = v)
    (r : ℝ) (hr : 0 ≤ r) :
    ∀ k ≥ 1, ∀ u v : V_L,
      ((transMatTrunc G F_L V_L r T ^ k) u v) ≤
        ∑ ℓ ∈ Finset.Icc 1 (k * (T + 1)),
          ((QWords G F_L V_L H.edges k u v ℓ).card : ℝ) * r ^ ℓ := by
  classical
  let A := transMatTrunc G F_L V_L r T
  let Q := QWords G F_L V_L H.edges
  let S₁ (u v : V_L) (g : ℕ) : Finset E :=
    F_L.filter fun e ↦ G.source e = u.1 ∧ HasNonePath G F_L g (G.range e) v.1
  have hQ₁ : ∀ u v : V_L, ∀ g ≤ T, (S₁ u v g).card ≤ (Q 1 u v (g + 1)).card := by
    intro u v g hg
    let f : E → List (Option F_L) := fun e ↦
      (if he : e ∈ F_L then [some ⟨e, he⟩] else []) ++ List.replicate g none
    have hfinj : Set.InjOn f (S₁ u v g : Set E) := fun e₁ he₁ e₂ he₂ heq ↦ by
      have h1F := (Finset.mem_filter.mp he₁).1; have h2F := (Finset.mem_filter.mp he₂).1
      dsimp only [f] at heq; rw [dite_eq_left h1F, dite_eq_left h2F] at heq
      have h0 := congrArg (fun l ↦ l[0]?) heq
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
        Subtype.mk.injEq] at h0
      exact h0
    refine Finset.card_le_card_of_injOn f (fun e he ↦ ?_) hfinj
    rcases Finset.mem_filter.mp he with ⟨heF, he_src, hnp⟩
    have hπe := hπ (G.range e) (hV_rng e heF) v.1 v.2 g hg hnp
    let α : List E := e :: π (G.range e) v.1 g
    have hne : α ≠ [] := List.cons_ne_nil _ _
    have hlen : α.length = g + 1 := by simp [α, hπe.1]
    have hpath : G.toUltragraph.IsPath α := by
      rw [show α = [e] ++ π (G.range e) v.1 g from rfl, G.toUltragraph.isPath_append_iff]
      refine ⟨G.toUltragraph.isPath_singleton e, hπe.2.1, fun _ hπne ↦ ?_⟩
      have hπ2 := hπe.2.2.2.2; rw [dite_eq_left hπne] at hπ2
      simpa using hπ2.1
    have hsub : ∀ e' ∈ α, e' ∈ H.edges := fun e' he' ↦ by
      rcases List.mem_cons.mp he' with rfl | ht
      · exact hHF heF
      · exact hπe.2.2.2.1 e' ht
    have hlast : G.range (α.getLast hne) = v.1 := by
      by_cases hπne : π (G.range e) v.1 g = []
      · simp only [α, hπne, List.getLast_singleton]
        have hπ2 := hπe.2.2.2.2; rw [dite_eq_right (not_not.mpr hπne)] at hπ2; exact hπ2
      · rw [List.getLast_cons hπne]
        have hπ2 := hπe.2.2.2.2; rw [dite_eq_left hπne] at hπ2; exact hπ2.2
    have hw : wOfList F_L α = f e := by
      rw [show α = [e] ++ π (G.range e) v.1 g from rfl, wOfList_append,
        wOfList_eq_replicate_none F_L hπe.2.2.1, hπe.1]
      simp [f, wOfList, heF]
    refine Finset.mem_coe.mpr (mem_QWords_iff.mpr ⟨?_, α, hne, hlen, hpath, hsub, heF,
      hw, he_src, hlast⟩)
    rw [← hw, countP_isSome_wOfList F_L α]
    have hfilt : (Finset.univ.filter fun i : Fin α.length ↦ α[i.1] ∈ F_L) =
        {(⟨0, by simp [α]⟩ : Fin α.length)} := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [α, heF]
      · simp [α, hπe.2.2.1 _ (List.getElem_mem _), Fin.succ_ne_zero]
    rw [hfilt, Finset.card_singleton]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro u v
    rw [pow_one]
    calc A u v = ∑ g ∈ Finset.range (T + 1), ((S₁ u v g).card : ℝ) * r ^ (g + 1) := by
          simp only [A, transMatTrunc_apply, transTerm_def, S₁, edgeCountNone]
          refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [mul_comm]; convert rfl
      _ ≤ ∑ g ∈ Finset.range (T + 1), ((Q 1 u v (g + 1)).card : ℝ) * r ^ (g + 1) :=
          Finset.sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hQ₁ u v g (Nat.lt_succ_iff.mp (Finset.mem_range.mp hg))))
            (pow_nonneg hr _)
      _ = ∑ ℓ ∈ Finset.Icc 1 (1 * (T + 1)), ((Q 1 u v ℓ).card : ℝ) * r ^ ℓ := by
          have himg : Finset.Icc 1 (1 * (T + 1)) = (Finset.range (T + 1)).image (· + 1) := by
            ext m; simp only [one_mul, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩,
              fun ⟨a, ha, hm⟩ ↦ ⟨by omega, by omega⟩⟩
          rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  | succ k hk ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    let D := (Finset.univ : Finset V_L) ×ˢ (Finset.Icc 1 (k * (T + 1)) ×ˢ Finset.range (T + 1))
    let fib : V_L × ℕ × ℕ → ℕ := fun x ↦ x.2.1 + (x.2.2 + 1)
    have hfib_mem : ∀ x ∈ D, fib x ∈ Finset.Icc 1 ((k + 1) * (T + 1)) := fun x hx ↦ by
      rcases Finset.mem_product.mp hx with ⟨_, hx2⟩
      rcases Finset.mem_product.mp hx2 with ⟨hℓ₁, hg⟩
      rw [Finset.mem_Icc] at hℓ₁ ⊢; rw [Finset.mem_range] at hg
      dsimp only [fib]; exact ⟨by omega, by rw [Nat.add_one_mul]; omega⟩
    have hstep1 : ∑ c : V_L, ((A ^ k) u c) * A c v ≤
        ∑ x ∈ D, ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) * r ^ fib x := by
      have hprod_le : ∀ c : V_L, ((A ^ k) u c) * A c v ≤
          (∑ ℓ₁ ∈ Finset.Icc 1 (k * (T + 1)), ((Q k u c ℓ₁).card : ℝ) * r ^ ℓ₁) *
          (∑ g ∈ Finset.range (T + 1), ((S₁ c v g).card : ℝ) * r ^ (g + 1)) := fun c ↦ by
        refine mul_le_mul (ih u c) ?_ ?_ ?_
        · simp only [A, transMatTrunc_apply, transTerm_def, S₁, edgeCountNone]
          refine le_of_eq (Finset.sum_congr rfl fun g _ ↦ ?_); rw [mul_comm]; convert rfl
        · dsimp only [A]; rw [transMatTrunc_apply]
          exact Finset.sum_nonneg fun g _ ↦ transTerm_nonneg G F_L V_L hr c v g
        · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
      refine (Finset.sum_le_sum fun c _ ↦ hprod_le c).trans_eq ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum, D, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
        Finset.sum_congr rfl fun g _ ↦ by dsimp only [fib]; rw [pow_add]; ring
    have hfib_eq : ∑ x ∈ D, ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) * r ^ fib x =
        ∑ ℓ ∈ Finset.Icc 1 ((k + 1) * (T + 1)),
          (((∑ x ∈ D with fib x = ℓ,
            (Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℕ) : ℝ) * r ^ ℓ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hfib_mem]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Nat.cast_mul, (Finset.mem_filter.mp hx).2]
    refine hstep1.trans (hfib_eq.le.trans (Finset.sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_nonneg hr _)))
    let Sig := (D.filter fun x ↦ fib x = ℓ).sigma fun x ↦ Q k u x.1 x.2.1 ×ˢ S₁ x.1 v x.2.2
    have hcard_sig :
        ∑ x ∈ D with fib x = ℓ, (Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card = Sig.card := by
      simp [Sig, Finset.card_sigma, Finset.card_product]
    rw [hcard_sig]
    let joinW : Sigma (fun x : V_L × ℕ × ℕ ↦ List (Option F_L) × E) → List (Option F_L) :=
      fun ⟨x, w₁, e⟩ ↦
        w₁ ++ (if he : e ∈ F_L then [some ⟨e, he⟩] else []) ++ List.replicate x.2.2 none
    refine Finset.card_le_card_of_injOn joinW ?_ ?_
    · rintro ⟨⟨c, ℓ₁, g⟩, w₁, e⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hx, hp2⟩
      rcases Finset.mem_filter.mp hx with ⟨hxD, hfibℓ⟩
      rcases Finset.mem_product.mp hxD with ⟨_, hx2⟩
      rcases Finset.mem_product.mp hx2 with ⟨_, hgT⟩
      rcases Finset.mem_product.mp hp2 with ⟨hw₁, heS⟩
      rcases Finset.mem_filter.mp heS with ⟨heF, he_src, hnp⟩
      rcases mem_QWords_iff.mp hw₁ with ⟨hw₁_cnt, α₁, hα₁_ne, hα₁_len, hα₁_path,
        hα₁_sub, hα₁_hd, hw₁_eq, hα₁_src, hα₁_last⟩
      have hg_le : g ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hgT)
      have hπe := hπ (G.range e) (hV_rng e heF) v.1 v.2 g hg_le hnp
      let α : List E := α₁ ++ (e :: π (G.range e) v.1 g)
      have hne : α ≠ [] := by simp [α, hα₁_ne]
      have hlen : α.length = ℓ := by
        simp only [α, List.length_append, List.length_cons, hα₁_len, hπe.1]
        change ℓ₁ + (g + 1) = ℓ at hfibℓ; omega
      have hpath : G.toUltragraph.IsPath α := by
        rw [show α = α₁ ++ ([e] ++ π (G.range e) v.1 g) from rfl,
          G.toUltragraph.isPath_append_iff, G.toUltragraph.isPath_append_iff]
        refine ⟨hα₁_path, ⟨G.toUltragraph.isPath_singleton e, hπe.2.1, fun _ hπne ↦ ?_⟩,
          fun _ _ ↦ ?_⟩
        · have hπ2 := hπe.2.2.2.2; rw [dite_eq_left hπne] at hπ2; simpa using hπ2.1
        · simpa [hα₁_last] using he_src
      have hsub : ∀ e' ∈ α, e' ∈ H.edges := fun e' he' ↦ by
        rcases List.mem_append.mp he' with h1 | h2
        · exact hα₁_sub e' h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hHF heF
          · exact hπe.2.2.2.1 e' h3
      have hα_hd : α.head hne = α₁.head hα₁_ne := List.head_append_left hα₁_ne
      have hα_last : G.range (α.getLast hne) = v.1 := by
        rw [List.getLast_append_right (List.cons_ne_nil _ _)]
        by_cases hπne : π (G.range e) v.1 g = []
        · simp only [hπne, List.getLast_singleton]
          have hπ2 := hπe.2.2.2.2; rw [dite_eq_right (not_not.mpr hπne)] at hπ2; exact hπ2
        · rw [List.getLast_cons hπne]
          have hπ2 := hπe.2.2.2.2; rw [dite_eq_left hπne] at hπ2; exact hπ2.2
      have hw_eq : wOfList F_L α = joinW ⟨⟨c, ℓ₁, g⟩, w₁, e⟩ := by
        dsimp only [α, joinW]
        rw [wOfList_append, hw₁_eq, dite_eq_left heF, List.append_assoc]
        congr 1
        rw [show e :: π (G.range e) v.1 g = [e] ++ π (G.range e) v.1 g from rfl, wOfList_append,
          wOfList_eq_replicate_none F_L hπe.2.2.1, hπe.1]
        simp [wOfList, heF]
      have hw_cnt : (joinW ⟨⟨c, ℓ₁, g⟩, w₁, e⟩).countP Option.isSome = k + 1 := by
        dsimp only [joinW]
        rw [List.countP_append, List.countP_append, hw₁_cnt, dite_eq_left heF]
        simp
      exact Finset.mem_coe.mpr (mem_QWords_iff.mpr
        ⟨hw_cnt, α, hne, hlen, hpath, hsub, hα_hd ▸ hα₁_hd, hw_eq,
          hα_hd ▸ hα₁_src, hα_last⟩)
    · rintro ⟨⟨c₁, ℓ₁, g₁⟩, w₁, e₁⟩ hp₁ ⟨⟨c₂, ℓ₂, g₂⟩, w₂, e₂⟩ hp₂ heq
      have hF₁ := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_sigma.mp hp₁).2).2).1
      have hF₂ := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_sigma.mp hp₂).2).2).1
      have hsrc₁ := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_sigma.mp hp₁).2).2).2.1
      have hsrc₂ := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_sigma.mp hp₂).2).2).2.1
      have hw₁m := mem_QWords_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).1
      have hw₂m := mem_QWords_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).1
      dsimp only at hF₁ hF₂ hsrc₁ hsrc₂ hw₁m hw₂m
      have hℓ₁_len : w₁.length = ℓ₁ := by
        rcases hw₁m.2 with ⟨α₁, _, hlen₁, _, _, _, hw₁_eq, _⟩
        rw [← hw₁_eq, wOfList_length, hlen₁]
      have hℓ₂_len : w₂.length = ℓ₂ := by
        rcases hw₂m.2 with ⟨α₂, _, hlen₂, _, _, _, hw₂_eq, _⟩
        rw [← hw₂_eq, wOfList_length, hlen₂]
      dsimp only [joinW] at heq
      rw [dite_eq_left hF₁, dite_eq_left hF₂, List.append_assoc, List.append_assoc] at heq
      have htake_not_lt : ∀ {a b : List (Option F_L)} {ea : F_L} {ga : ℕ} {eb : F_L} {gb : ℕ},
          a.countP Option.isSome = k → b.countP Option.isSome = k →
          a ++ (some ea :: List.replicate ga none) = b ++ (some eb :: List.replicate gb none) →
          ¬ a.length < b.length := fun {a b ea ga eb gb} ha hb hab hlt ↦ by
        have ht := congrArg (List.take (a.length + 1)) hab
        rw [show a ++ some ea :: List.replicate ga none =
              (a ++ [some ea]) ++ List.replicate ga none by simp,
          List.take_left' (by simp), List.take_append_of_le_length (by omega)] at ht
        have hcnt := congrArg (List.countP Option.isSome) ht
        have hle_b : (List.take (a.length + 1) b).countP Option.isSome ≤
            b.countP Option.isSome := by
          conv_rhs => rw [← List.take_append_drop (a.length + 1) b, List.countP_append]
          exact Nat.le_add_right _ _
        simp only [List.countP_append, List.countP_cons, List.countP_nil, Option.isSome_some,
          ha, hb, ↓reduceIte] at hcnt hle_b
        omega
      have hlen_eq : w₁.length = w₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact htake_not_lt hw₁m.1 hw₂m.1 heq hlt
        · exact htake_not_lt hw₂m.1 hw₁m.1 heq.symm hgt
      have hw_eq : w₁ = w₂ := by
        have ht := congrArg (List.take w₁.length) heq
        simpa [hlen_eq] using ht
      have hdrop := congrArg (List.drop w₁.length) heq
      simp only [hlen_eq, List.drop_left'] at hdrop
      have he_eq : e₁ = e₂ := by
        have h0 := congrArg (fun l ↦ l[0]?) hdrop; simpa using h0
      have hg_eq : g₁ = g₂ := by
        have hl := congrArg List.length hdrop; simpa using hl
      have hc_eq : c₁ = c₂ := Subtype.ext (hsrc₁.symm.trans (he_eq ▸ hsrc₂))
      have hℓ_eq : ℓ₁ = ℓ₂ := hℓ₁_len.symm.trans (hlen_eq.trans hℓ₂_len)
      subst hc_eq; subst hℓ_eq; subst hg_eq; subst hw_eq; subst he_eq; rfl

/-- Upper bound controlling `QWords` weights over arbitrary graph paths by powers of the
infinite-gap transfer matrix `transMatInf`. -/
theorem QWords_inf_upper {V E : Type*} [DecidableEq V] {G : DirectedGraph V E}
    (F_L : Finset E) {V_L : Finset V} (hV_src : ∀ e ∈ F_L, G.source e ∈ V_L)
    (r : ℝ) (hr : 0 ≤ r) (hsum : ∀ u v : V_L, Summable fun g ↦ transTerm G F_L V_L r u v g) :
    ∀ k ≥ 1, ∀ (N : ℕ) (u v : V_L),
      ∑ ℓ ∈ Finset.range N, ((QWords G F_L V_L Set.univ k u v ℓ).card : ℝ) * r ^ ℓ ≤
        ((transMatInf G F_L V_L r ^ k) u v) := by
  classical
  let A := transMatInf G F_L V_L r
  let Q := QWords G F_L V_L Set.univ
  let S₁ (u v : V_L) (g : ℕ) : Finset E :=
    F_L.filter fun e ↦ G.source e = u.1 ∧ HasNonePath G F_L g (G.range e) v.1
  have hQ₁ : ∀ (ℓ : ℕ) (u v : V_L),
      (Q 1 u v ℓ).card ≤ if ℓ = 0 then 0 else (S₁ u v (ℓ - 1)).card := fun ℓ u v ↦ by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp only [↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
      ext w
      simp only [Q, mem_QWords_iff, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨α, hne, hlen, _⟩
      rw [List.length_eq_zero_iff] at hlen; exact absurd hlen hne
    · rw [ite_eq_right hℓ.ne']
      let f₁ : E → List (Option F_L) := fun e ↦
        (if he : e ∈ F_L then [some ⟨e, he⟩] else []) ++ List.replicate (ℓ - 1) none
      refine (Finset.card_le_card (s := Q 1 u v ℓ) (t := (S₁ u v (ℓ - 1)).image f₁)
        fun w hw ↦ ?_).trans Finset.card_image_le
      rcases mem_QWords_iff.mp hw with ⟨hcnt, α, hne, hlen, hpath, _, hhd, hw_eq, hsrc, hlst⟩
      cases α with
      | nil => exact absurd rfl hne
      | cons e t =>
        have hcnt_t : (wOfList F_L t).countP Option.isSome = 0 := by
          have h0 := hcnt
          rw [← hw_eq, wOfList_cons_mem (show e ∈ F_L from hhd), List.countP_cons] at h0
          simp only [Option.isSome_some, ↓reduceIte] at h0
          omega
        rw [List.countP_eq_zero] at hcnt_t
        have ht_none : ∀ e' ∈ t, e' ∉ F_L := fun e' he' heF ↦ by
          have hm : some ⟨e', heF⟩ ∈ wOfList F_L t := List.mem_map.mpr ⟨e', he', by simp [heF]⟩
          exact absurd (hcnt_t _ hm) (by simp)
        have he_mem : e ∈ S₁ u v (ℓ - 1) := Finset.mem_filter.mpr ⟨hhd, hsrc, t,
          by simp at hlen; omega, (G.toUltragraph.isPath_cons.mp hpath).1, ht_none, by
          by_cases ht : t = []
          · subst ht; rw [dite_eq_right (by simp)]; exact hlst
          · rw [dite_eq_left ht]; rw [List.getLast_cons ht] at hlst
            exact ⟨by simpa [List.head_eq_getElem_zero] using
              (G.toUltragraph.isPath_cons.mp hpath).2 ht, hlst⟩⟩
        refine Finset.mem_image.mpr ⟨e, he_mem, ?_⟩
        have hwt : wOfList F_L t = List.replicate (ℓ - 1) none := by
          rw [wOfList_eq_replicate_none F_L ht_none]; congr 1; simp at hlen; omega
        rw [← hw_eq, show e :: t = [e] ++ t from rfl, wOfList_append, hwt]
        simp [f₁, wOfList, dite_eq_left (show e ∈ F_L from hhd)]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro N u v
    calc ∑ ℓ ∈ Finset.range N, ((Q 1 u v ℓ).card : ℝ) * r ^ ℓ
        ≤ ∑ ℓ ∈ Finset.range N,
            (if ℓ = 0 then (0 : ℝ) else ((S₁ u v (ℓ - 1)).card : ℝ) * r ^ ℓ) :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            by_cases h0 : ℓ = 0
            · subst h0; have := hQ₁ 0 u v; simp at this; simp [this]
            · simp only [h0, ↓reduceIte]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa [h0] using hQ₁ ℓ u v))
                (pow_nonneg hr _)
      _ ≤ ∑ g ∈ Finset.range N, transTerm G F_L V_L r u v g := by
          have hite_ne : ∑ ℓ ∈ Finset.range N,
              (if ℓ = 0 then (0 : ℝ) else ((S₁ u v (ℓ - 1)).card : ℝ) * r ^ ℓ) =
              ∑ ℓ ∈ (Finset.range N).filter (· ≠ 0),
                ((S₁ u v (ℓ - 1)).card : ℝ) * r ^ ℓ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by by_cases h : ℓ = 0 <;> simp [h]
          rw [hite_ne]
          calc ∑ ℓ ∈ (Finset.range N).filter (· ≠ 0), ((S₁ u v (ℓ - 1)).card : ℝ) * r ^ ℓ
              = ∑ g ∈ ((Finset.range N).filter (· ≠ 0)).image (· - 1),
                  transTerm G F_L V_L r u v g := by
                rw [Finset.sum_image (by
                  intro a ha b hb h; dsimp only at h
                  have := (Finset.mem_filter.mp ha).2
                  have := (Finset.mem_filter.mp hb).2; omega)]
                refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
                have hne := (Finset.mem_filter.mp hℓ).2
                rw [transTerm_def, show ℓ - 1 + 1 = ℓ by omega, mul_comm]
                dsimp only [S₁, edgeCountNone]; convert rfl
            _ ≤ ∑ g ∈ Finset.range N, transTerm G F_L V_L r u v g := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ ↦
                  transTerm_nonneg G F_L V_L hr u v g)
                rintro g hg; obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hg
                have := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
                exact Finset.mem_range.mpr (by omega)
      _ ≤ (transMatInf G F_L V_L r ^ 1) u v := by
          rw [pow_one, transMatInf_apply]
          exact (hsum u v).sum_le_tsum (Finset.range N) fun g _ ↦
            transTerm_nonneg G F_L V_L hr u v g
  | succ k hk ih =>
    intro N u v
    rw [pow_succ, Matrix.mul_apply]
    let D := (Finset.univ : Finset V_L) ×ˢ (Finset.range N ×ˢ Finset.range N)
    let joinW : Sigma (fun x : V_L × ℕ × ℕ ↦ List (Option F_L) × E) → List (Option F_L) :=
      fun ⟨x, w₁, e⟩ ↦
        w₁ ++ (if he : e ∈ F_L then [some ⟨e, he⟩] else []) ++ List.replicate x.2.2 none
    have hsurj : ∀ ℓ ∈ Finset.range N, (Q (k + 1) u v ℓ).card ≤
        ∑ x ∈ D with x.2.1 + (x.2.2 + 1) = ℓ,
          (Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card := fun ℓ hℓN ↦ by
      let Sig := (D.filter fun x ↦ x.2.1 + (x.2.2 + 1) = ℓ).sigma
        fun x ↦ Q k u x.1 x.2.1 ×ˢ S₁ x.1 v x.2.2
      have hcard_sig :
          ∑ x ∈ D with x.2.1 + (x.2.2 + 1) = ℓ,
            (Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card = Sig.card := by
        simp [Sig, Finset.card_sigma, Finset.card_product]
      rw [hcard_sig]
      refine (Finset.card_le_card (s := Q (k + 1) u v ℓ) (t := Sig.image joinW) fun w hw ↦ ?_
        ).trans Finset.card_image_le
      rcases mem_QWords_iff.mp hw with ⟨hcnt, α, hne, hlen, hpath, _, hhd, hw_eq, hsrc, hlst⟩
      let Sidx : Finset (Fin α.length) := Finset.univ.filter fun i ↦ α[i.1] ∈ F_L
      have h0_mem : ⟨0, List.length_pos_of_ne_nil hne⟩ ∈ Sidx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.head_eq_getElem_zero] using hhd⟩
      have hSne : Sidx.Nonempty := ⟨_, h0_mem⟩
      have hScard : Sidx.card = k + 1 := by
        have hcp := countP_isSome_wOfList F_L α
        rw [hw_eq, hcnt] at hcp; exact hcp.symm
      let i_last : Fin α.length := Sidx.max' hSne
      have hi_pos : 0 < i_last.1 := by
        by_contra h0
        have hi0 : i_last.1 = 0 := by omega
        have hsub : Sidx ⊆ {⟨0, List.length_pos_of_ne_nil hne⟩} := fun j hj ↦ by
          rw [Finset.mem_singleton]
          exact Fin.ext (Nat.eq_zero_of_le_zero (hi0 ▸ Fin.le_def.mp (Sidx.le_max' j hj)))
        have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this; omega
      have he_last_F : α[i_last.1] ∈ F_L := (Finset.mem_filter.mp (Sidx.max'_mem hSne)).2
      let e := α[i_last.1]
      let c : V_L := ⟨G.source e, hV_src e he_last_F⟩
      let ℓ₁ : ℕ := i_last.1
      let g : ℕ := ℓ - (ℓ₁ + 1)
      let α₁ := α.take ℓ₁
      let γ := α.drop (ℓ₁ + 1)
      have hℓ₁_lt : ℓ₁ < ℓ := hlen ▸ i_last.2
      have hℓN' := Finset.mem_range.mp hℓN
      have hγ_none : ∀ e' ∈ γ, e' ∉ F_L := fun e' he' heF ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
        have hj' : ℓ₁ + 1 + j < α.length := by simp only [γ, List.length_drop] at hj; omega
        have hmem : (⟨ℓ₁ + 1 + j, hj'⟩ : Fin α.length) ∈ Sidx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [γ] using heF⟩
        have hle := Sidx.le_max' _ hmem
        change ℓ₁ + 1 + j ≤ ℓ₁ at hle; omega
      have hα_split : α = α₁ ++ [e] ++ γ := by
        rw [List.append_assoc, show [e] ++ γ = e :: γ from rfl]
        have hdrop : α.drop ℓ₁ = e :: γ := List.drop_eq_getElem_cons i_last.2
        simpa [α₁, hdrop] using (List.take_append_drop ℓ₁ α).symm
      have hw_split : w = wOfList F_L α₁ ++ ([some ⟨e, he_last_F⟩] ++ List.replicate g none) := by
        rw [← hw_eq]; conv_lhs => rw [hα_split]
        rw [wOfList_append, wOfList_append, List.append_assoc,
          wOfList_eq_replicate_none F_L hγ_none]
        have hγ_len : γ.length = g := by simp [γ, g, hlen]
        have hew : wOfList F_L [e] = [some ⟨e, he_last_F⟩] := by
          simp [wOfList, dite_eq_left (show e ∈ F_L from he_last_F)]
        rw [hγ_len, hew, List.singleton_append]
      have hcnt₁ : (wOfList F_L α₁).countP Option.isSome = k := by
        have h0 := hcnt; rw [hw_split, List.countP_append, List.countP_append] at h0
        simp only [List.countP_cons, Option.isSome_some, ↓reduceIte, List.countP_nil,
          List.countP_replicate, Option.isSome_none, Bool.false_eq_true] at h0
        omega
      have hα₁_ne : α₁ ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [α₁, Nat.min_eq_left hℓ₁_lt.le, hlen] at this; omega
      have hα₁_len : α₁.length = ℓ₁ := by simp [α₁, Nat.min_eq_left (hlen ▸ hℓ₁_lt.le)]
      have hα₁_path : G.toUltragraph.IsPath α₁ := hpath.take ℓ₁
      have hα₁_hd : α₁.head hα₁_ne ∈ F_L := by
        have : α₁.head hα₁_ne = α.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [α₁]
        exact this ▸ hhd
      have hα₁_src : G.source (α₁.head hα₁_ne) = u.1 := by
        have : α₁.head hα₁_ne = α.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [α₁]
        exact this ▸ hsrc
      have hα₁_last : G.range (α₁.getLast hα₁_ne) = c.1 := by
        rw [List.getLast_eq_getElem, show α₁[α₁.length - 1] = α[ℓ₁ - 1]'(by omega) by
          simp [α₁, hα₁_len]]
        have hstep := (G.toUltragraph_isPath_iff.mp hpath) (ℓ₁ - 1) (by omega)
        have hidx_eq : α[(ℓ₁ - 1) + 1]'(by omega) = α[ℓ₁]'(i_last.2) := by congr 1; omega
        exact hstep.symm.trans (congrArg G.source hidx_eq)
      have hw₁_mem : wOfList F_L α₁ ∈ Q k u c ℓ₁ := mem_QWords_iff.mpr
        ⟨hcnt₁, α₁, hα₁_ne, hα₁_len, hα₁_path, fun _ _ ↦ trivial, hα₁_hd, rfl,
          hα₁_src, hα₁_last⟩
      have hγ_path : G.toUltragraph.IsPath γ := by
        rw [G.toUltragraph_isPath_iff] at hpath ⊢
        intro i hi
        have hhi : ℓ₁ + 1 + i + 1 < α.length := by simp [γ] at hi; omega
        have hs := hpath (ℓ₁ + 1 + i) hhi
        simpa [γ, Nat.add_assoc] using hs
      have he_mem : e ∈ S₁ c v g := Finset.mem_filter.mpr ⟨he_last_F, rfl, γ,
        by simp [γ, g, hlen], hγ_path, hγ_none, by
          by_cases hγne : γ = []
          · simp only [hγne, ne_eq, not_true_eq_false, ↓reduceDIte]
            have hℓ_eq : ℓ₁ = α.length - 1 := by simp [γ] at hγne; omega
            have hl_eq : e = α.getLast hne := by
              rw [List.getLast_eq_getElem]; dsimp only [e]; congr 1
            exact hl_eq ▸ hlst
          · rw [dite_eq_left hγne]
            refine ⟨?_, ?_⟩
            · have h0 := (G.toUltragraph_isPath_iff.mp hpath) ℓ₁ (by
                have : γ.length > 0 := List.length_pos_of_ne_nil hγne
                simp [γ] at this; omega)
              simpa [γ, List.head_eq_getElem_zero] using h0
            · have hlast_eq : γ.getLast hγne = α.getLast hne := by
                rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                simp only [γ, List.getElem_drop, List.length_drop]
                congr 1; have : γ.length > 0 := List.length_pos_of_ne_nil hγne
                simp only [γ, List.length_drop] at this; omega
              exact hlast_eq ▸ hlst⟩
      have hℓ₁_N : ℓ₁ < N := hℓ₁_lt.trans hℓN'
      have hg_N : g < N := by dsimp only [g]; omega
      have hsum_ℓ : ℓ₁ + (g + 1) = ℓ := by dsimp only [g]; omega
      refine Finset.mem_image.mpr ⟨⟨⟨c, ℓ₁, g⟩, wOfList F_L α₁, e⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hℓ₁_N, Finset.mem_range.mpr hg_N⟩⟩, hsum_ℓ⟩,
          Finset.mem_product.mpr ⟨hw₁_mem, he_mem⟩⟩, ?_⟩
      dsimp only [joinW]; rw [dite_eq_left he_last_F, List.append_assoc]; exact hw_split.symm
    let Dsub := D.filter fun x ↦ x.2.1 + (x.2.2 + 1) ∈ Finset.range N
    have hstep1 : ∑ ℓ ∈ Finset.range N, ((Q (k + 1) u v ℓ).card : ℝ) * r ^ ℓ ≤
        ∑ x ∈ D, ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) *
          r ^ (x.2.1 + (x.2.2 + 1)) := by
      calc ∑ ℓ ∈ Finset.range N, ((Q (k + 1) u v ℓ).card : ℝ) * r ^ ℓ
          ≤ ∑ ℓ ∈ Finset.range N,
              (((∑ x ∈ D with x.2.1 + (x.2.2 + 1) = ℓ,
                (Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℕ) : ℝ) * r ^ ℓ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (hsurj ℓ hℓ)) (pow_nonneg hr _)
        _ = ∑ ℓ ∈ Finset.range N, ∑ x ∈ Dsub with x.2.1 + (x.2.2 + 1) = ℓ,
              ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) *
                r ^ (x.2.1 + (x.2.2 + 1)) := by
            refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr ?_ fun x hx ↦ ?_
            · ext x; simp only [Dsub, Finset.mem_filter]
              exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ hℓ⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
            · rw [Nat.cast_mul, (Finset.mem_filter.mp hx).2]
        _ = ∑ x ∈ Dsub,
              ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) *
                r ^ (x.2.1 + (x.2.2 + 1)) :=
            Finset.sum_fiberwise_of_maps_to (fun x hx ↦ (Finset.mem_filter.mp hx).2) _
        _ ≤ ∑ x ∈ D,
              ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) *
                r ^ (x.2.1 + (x.2.2 + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D) fun x _ _ ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hr _)
    have hD_prod : ∑ x ∈ D, ((Q k u x.1 x.2.1).card * (S₁ x.1 v x.2.2).card : ℝ) *
          r ^ (x.2.1 + (x.2.2 + 1)) =
        ∑ c : V_L, (∑ ℓ₁ ∈ Finset.range N, ((Q k u c ℓ₁).card : ℝ) * r ^ ℓ₁) *
          (∑ g ∈ Finset.range N, transTerm G F_L V_L r c v g) := by
      simp_rw [D, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
        Finset.sum_congr rfl fun g _ ↦ ?_
      have hc_eq : (S₁ c v g).card = edgeCountNone G F_L c.1 v.1 g := by
        dsimp only [S₁, edgeCountNone]; convert rfl
      rw [transTerm_def, hc_eq, pow_add]; ring
    refine hstep1.trans (hD_prod ▸ Finset.sum_le_sum fun c _ ↦ ?_)
    refine mul_le_mul (ih N u c) ?_ ?_ ?_
    · rw [transMatInf_apply]
      exact (hsum c v).sum_le_tsum (Finset.range N) fun g _ ↦
        transTerm_nonneg G F_L V_L hr c v g
    · exact Finset.sum_nonneg fun g _ ↦ transTerm_nonneg G F_L V_L hr c v g
    · have hA_nn : ∀ a b : V_L, 0 ≤ A a b := fun a b ↦ transMatInf_nonneg G F_L V_L hr a b
      have hpow_nn : ∀ m : ℕ, ∀ a b : V_L, 0 ≤ (A ^ m) a b := fun m ↦ by
        induction m with
        | zero => intro a b; by_cases hab : a = b <;> simp [hab]
        | succ m ihm =>
          intro a b; rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ihm a x) (hA_nn x b)
      exact hpow_nn k u c

end TransferMatrix

end GraphShift

end Papers.arxiv_2301_09238
