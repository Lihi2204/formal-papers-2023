module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13282.TreeMetricContraction

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Quasi-Isometry to Trees, Additive Distortion, and Kerr's Theorem

This module builds on `Papers.arxiv_2306_13282.TreeMetricContraction` to
establish the remaining quasi-isometry and additive-distortion results from Eli Berger and Paul
Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`, Sections 1 and 5):

1. **Quasi-isometries to trees yield bounded `odw` (`\label{quasitobags}` & `\label{quasitobags0}`,
   `main.tex:244–247, 647–660`)**:
   - `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_and_odw_le` and
     `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.odw_ne_top_and_toNat_le`: over any tree
     universe `W : Type v`, an `(L, C)`-quasi-isometry from `G` to a tree `T` forces
     `G.Connected` and `G.odw ≤ ⌊L * (L + 2 * C + 1)⌋`.
   - `Papers.arxiv_2306_13282.quasitobags0` and
     `Papers.arxiv_2306_13282.exists_isGraphQuasiIsometry_iff_connected_and_odw_ne_top`: combined
     two-way statement `\label{quasitobags0}` and existence equivalence showing `G` is connected
     with `G.odw ≠ ⊤` iff `G` admits a quasi-isometry to a `Type u` tree.
2. **`(1, C)`-quasi-isometries and `ad(G)` (`main.tex:210–216, 234–235`)**:
   - `Papers.arxiv_2306_13282.ad_le_of_isTree_any_universe`,
     `Papers.arxiv_2306_13282.ad_le_floor_of_isGraphQuasiIsometry_one`,
     `Papers.arxiv_2306_13282.ad_le_natCast_iff_exists_isGraphQuasiIsometry_one`, and
     `Papers.arxiv_2306_13282.ad_le_floor_iff_exists_isGraphQuasiIsometry_one`: universe-free
     upper bound on `ad(G)` and exact equivalence between `Papers.arxiv_2306_13282.ad G ≤ ⌊C⌋`
     and existence of a `(1, C)`-quasi-isometry to a tree for connected `G`, using
     `T.subtreeHull (Set.range φ)` and `Small.{u}` reindexing for arbitrary tree universes.
3. **Two-sided `\label{kerrapp}` sandwich (`main.tex:217–219`)**:
   - `Papers.arxiv_2306_13282.odw_le_two_mul_ad_add_one` and
     `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad`: unconditional lower bound
     `G.odw - 1 ≤ 2 * Papers.arxiv_2306_13282.ad G` via the `1`-subdivision of an optimal tree.
   - `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad_and_ad_le_of_connected`,
     `Papers.arxiv_2306_13282.odw_ne_top_iff_ad_ne_top_of_connected`, and
     `Papers.arxiv_2306_13282.odw_toNat_sub_one_div_two_le_ad_toNat_of_connected`: full sandwich
     `(odw(G) - 1) / 2 ≤ ad(G) ≤ 6 * odw(G) ≤ 6 * odw(G) + 1` and finiteness equivalence.
4. **Constructive Kerr's theorem for graphs (`\label{kerr}`, `main.tex:238–241`)**:
   - `Papers.arxiv_2306_13282.kerr_for_graphs`: for all `L, C : ℝ`,
     `C' = 6 * ⌊L * (L + 2 * C + 1)⌋` turns any `(L, C)`-quasi-isometry to an arbitrary-universe
     tree into a `(1, C')`-quasi-isometry to a `Type u` tree.
5. **Concrete `[Nontrivial]` witnesses**:
   - Positive witnesses on `pathGraph 3` and `cycleGraph 4`, and negative witnesses on
     `⊥ : SimpleGraph (Fin 2)`.

## Main declarations

- `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_and_odw_le`,
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.odw_ne_top_and_toNat_le`,
  `Papers.arxiv_2306_13282.quasitobags0`,
  `Papers.arxiv_2306_13282.exists_isGraphQuasiIsometry_iff_connected_and_odw_ne_top`
- `Papers.arxiv_2306_13282.ad_le_of_isTree_any_universe`,
  `Papers.arxiv_2306_13282.ad_le_floor_of_isGraphQuasiIsometry_one`,
  `Papers.arxiv_2306_13282.ad_le_natCast_iff_exists_isGraphQuasiIsometry_one`,
  `Papers.arxiv_2306_13282.ad_le_floor_iff_exists_isGraphQuasiIsometry_one`
- `Papers.arxiv_2306_13282.odw_le_two_mul_ad_add_one`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad_and_ad_le_of_connected`,
  `Papers.arxiv_2306_13282.odw_ne_top_iff_ad_ne_top_of_connected`,
  `Papers.arxiv_2306_13282.odw_toNat_sub_one_div_two_le_ad_toNat_of_connected`
- `Papers.arxiv_2306_13282.kerr_for_graphs`
- `Papers.arxiv_2306_13282.quasiIsometry_witness_pathGraph_three`,
  `Papers.arxiv_2306_13282.quasiIsometry_witness_cycleGraph_four`,
  `Papers.arxiv_2306_13282.quasiIsometry_witness_bot_fin_two`

## Source correspondence

- `main.tex` (Section 1, lines 244–247;
  Section 5, lines 647–660):
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_and_odw_le`,
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.odw_ne_top_and_toNat_le`,
  `Papers.arxiv_2306_13282.quasitobags0`,
  `Papers.arxiv_2306_13282.exists_isGraphQuasiIsometry_iff_connected_and_odw_ne_top`.
- `main.tex` (Section 1, lines 210–216, 234–235):
  `Papers.arxiv_2306_13282.ad_le_of_isTree_any_universe`,
  `Papers.arxiv_2306_13282.ad_le_floor_of_isGraphQuasiIsometry_one`,
  `Papers.arxiv_2306_13282.ad_le_natCast_iff_exists_isGraphQuasiIsometry_one`,
  `Papers.arxiv_2306_13282.ad_le_floor_iff_exists_isGraphQuasiIsometry_one`.
- `main.tex` (Section 1, lines 217–219):
  `Papers.arxiv_2306_13282.odw_le_two_mul_ad_add_one`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_two_mul_ad_and_ad_le_of_connected`,
  `Papers.arxiv_2306_13282.odw_ne_top_iff_ad_ne_top_of_connected`,
  `Papers.arxiv_2306_13282.odw_toNat_sub_one_div_two_le_ad_toNat_of_connected`.
- `main.tex` (Section 1, lines 238–241):
  `Papers.arxiv_2306_13282.kerr_for_graphs`.

## Formalization notes

- In `main.tex` (lines 245, 524, 648, 660, `\label{quasitobags}` and
  `\label{quasitobags0}`), the paper writes $\mathrm{odw}(G) \le L(L + C + 1) + C$. In line 660,
  solving $\frac{1}{L} d_G(u, v) - C \le L + C + 1$ for $d_G(u, v)$ multiplies $C$ by $L$, yielding
  the sharp bound $L(L + 2C + 1) = L(L + C + 1) + LC$ proven here (and witnessed in
  `Counterexamples.lean`).
- In `main.tex` (lines 234–235), the equivalence between `Papers.arxiv_2306_13282.ad G ≤ C` and
  existence of a `(1, C)`-quasi-isometry to a tree holds with `⌊C⌋` (for any real `0 ≤ C`) after
  pruning the target tree to the subtree hull of the image of `φ`.
- In `main.tex` (lines 217–219), the lower bound
  `(odw(G) - 1) / 2 ≤ ad(G)` requires no connectedness assumption on `G`, and the upper bound
  improves to `ad(G) ≤ 6 * odw(G)`.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

universe u v

/-! ### 1. `\label{quasitobags}` & `\label{quasitobags0}`: Quasi-Isometries to Trees Bound `odw` -/

section QuasiToBags

/-- **Theorem `\label{quasitobags}` (`main.tex:647–660`, sharp bound)**:
If `G : SimpleGraph V` admits an `(L, C)`-quasi-isometry to an arbitrary-universe tree
`T : SimpleGraph W` (`W : Type v`), then `G` is connected and
`G.odw ≤ ⌊L * (L + 2 * C + 1)⌋` (correcting `main.tex`'s `L(L + C + 1) + C`, which omits the
factor `L` on `C`). -/
theorem IsGraphQuasiIsometry.connected_and_odw_le {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} {L C : ℝ} {φ : V → W}
    (h : IsGraphQuasiIsometry G T L C φ) (hT : T.IsTree) :
    G.Connected ∧ G.odw ≤ ((Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞) := by
  have hconn : G.Connected := h.connected_of_isTree hT
  refine ⟨hconn, ?_⟩
  rw [isGraphQuasiIsometry_iff] at h
  rcases h with ⟨hL1, hC0, hdist, _⟩
  let r : ℕ := Nat.floor ((L + C + 1) / 2)
  let B : W → Set V := fun t ↦ {v : V | T.dist t (φ v) ≤ r}
  have hr_nonneg : 0 ≤ (L + C + 1) / 2 := by linarith
  have hTD : G.IsTreeDecomposition T B := by
    refine ⟨hT, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
      exact ⟨φ v, by simp⟩
    · intro u v hadj
      have huv_dist : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      have hT_le : (T.dist (φ u) (φ v) : ℝ) ≤ L + C := by
        have hup := ((hdist u v).2 (hconn u v)).2
        rw [huv_dist, Nat.cast_one, mul_one] at hup
        exact hup
      let d : ℕ := T.dist (φ u) (φ v)
      let t : W := (hT.uniquePath (φ u) (φ v)).getVert (d / 2)
      have ht_dist := dist_getVert_uniquePath hT (φ u) (φ v) (Nat.div_le_self d 2)
      have hd1 : T.dist t (φ u) ≤ (d + 1) / 2 := by rw [dist_comm, ht_dist.1]; omega
      have hd2 : T.dist t (φ v) ≤ (d + 1) / 2 := by rw [ht_dist.2]; omega
      have hhalf_le : (((d + 1) / 2 : ℕ) : ℝ) ≤ (L + C + 1) / 2 := by
        have h2 : (2 : ℝ) * (((d + 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast (by omega : 2 * ((d + 1) / 2) ≤ d + 1)
        linarith
      have hle_r : (d + 1) / 2 ≤ r := Nat.le_floor hhalf_le
      exact ⟨t, hd1.trans hle_r, hd2.trans hle_r⟩
    · intro v
      have hset : {t : W | v ∈ B t} = T.metricBall (φ v) r := by
        ext t
        simp only [Set.mem_ofPred_eq, B, mem_metricBall_iff_dist, hT.connected (φ v) t, true_and,
          dist_comm]
      change (T.induce {t : W | v ∈ B t}).Preconnected
      rw [hset]
      exact preconnected_induce_metricBall_of_isTree hT (φ v) r
  have hodw_le : G.HasOuterDiameterWidthLe ((Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞) := by
    refine HasOuterDiameterWidthLe.of_any_universe hTD ?_
    rw [outerDiameter_le_iff]
    intro t u hu v hv
    rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_le]
    have htu : (T.dist t (φ u) : ℝ) ≤ (L + C + 1) / 2 :=
      (Nat.cast_le.mpr hu).trans (Nat.floor_le hr_nonneg)
    have htv : (T.dist t (φ v) : ℝ) ≤ (L + C + 1) / 2 :=
      (Nat.cast_le.mpr hv).trans (Nat.floor_le hr_nonneg)
    have htriT : (T.dist (φ u) (φ v) : ℝ) ≤ (T.dist t (φ u) : ℝ) + (T.dist t (φ v) : ℝ) := by
      have htri_nat : T.dist (φ u) (φ v) ≤ T.dist t (φ u) + T.dist t (φ v) := by
        rw [dist_comm (u := t)]
        exact hT.connected.dist_triangle
      exact_mod_cast htri_nat
    have hlo : (G.dist u v : ℝ) / L - C ≤ (T.dist (φ u) (φ v) : ℝ) :=
      ((hdist u v).2 (hconn u v)).1
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hdiv : (G.dist u v : ℝ) / L ≤ L + 2 * C + 1 := by linarith
    exact Nat.le_floor (((div_le_iff₀ hLpos).mp hdiv).trans_eq (mul_comm _ _))
  exact odw_le_iff.mpr hodw_le

/-- Real-valued consequence of `\label{quasitobags}`: if `G` admits an `(L, C)`-quasi-isometry
into an arbitrary-universe tree `T`, then `G.odw ≠ ⊤` and
`(G.odw.toNat : ℝ) ≤ L * (L + 2 * C + 1)`. -/
theorem IsGraphQuasiIsometry.odw_ne_top_and_toNat_le {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} {L C : ℝ} {φ : V → W}
    (h : IsGraphQuasiIsometry G T L C φ) (hT : T.IsTree) :
    G.odw ≠ ⊤ ∧ (G.odw.toNat : ℝ) ≤ L * (L + 2 * C + 1) := by
  have hodw := (h.connected_and_odw_le hT).2
  have hne : G.odw ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hodw
  have hle_nat : G.odw.toNat ≤ Nat.floor (L * (L + 2 * C + 1)) := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]
    exact hodw
  have h0 : 0 ≤ L * (L + 2 * C + 1) := by
    rw [isGraphQuasiIsometry_iff] at h
    rcases h with ⟨hL1, hC0, _⟩
    nlinarith
  exact ⟨hne, (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le h0)⟩

/-- **Combined Theorem `\label{quasitobags0}` (`main.tex:244–247`, sharp bound)**:
(1) If `G` admits an `(L, C)`-quasi-isometry to an arbitrary-universe tree `T`, then
`G.Connected` and `G.odw ≤ ⌊L * (L + 2 * C + 1)⌋`;
(2) Conversely, if `G` is connected and `G.odw ≠ ⊤`, then `G` admits a
`(1, 6 * G.odw.toNat)`-quasi-isometry to a `Type u` tree. -/
theorem quasitobags0 {V : Type u} (G : SimpleGraph V) :
    (∀ {W : Type v} {T : SimpleGraph W} {L C : ℝ} {φ : V → W},
      T.IsTree → IsGraphQuasiIsometry G T L C φ →
        G.Connected ∧ G.odw ≤ ((Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞)) ∧
    (G.Connected → G.odw ≠ ⊤ →
      ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T 1 (6 * G.odw.toNat : ℝ) φ) :=
  ⟨fun hT hQI ↦ hQI.connected_and_odw_le hT,
    fun hconn hfin ↦ exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin⟩

/-- **Existence equivalence from `\label{quasitobags0}` (`main.tex:244–247`)**: A graph
`G : SimpleGraph V` (`V : Type u`) is connected with `G.odw ≠ ⊤` if and only if there exists a
tree `T : SimpleGraph W` (`W : Type u`) and an `(L, C)`-quasi-isometry from `G` to `T`. -/
theorem exists_isGraphQuasiIsometry_iff_connected_and_odw_ne_top {V : Type u}
    (G : SimpleGraph V) :
    G.Connected ∧ G.odw ≠ ⊤ ↔
      ∃ (W : Type u) (T : SimpleGraph W) (L C : ℝ) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T L C φ := by
  refine ⟨fun ⟨hconn, hfin⟩ ↦ ?_, fun ⟨W, T, L, C, φ, hT, hQI⟩ ↦ ?_⟩
  · obtain ⟨W, T, φ, hT, hQI⟩ := exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin
    exact ⟨W, T, 1, (6 * G.odw.toNat : ℝ), φ, hT, hQI⟩
  · exact ⟨(hQI.connected_and_odw_le hT).1, (hQI.odw_ne_top_and_toNat_le hT).1⟩

end QuasiToBags

/-! ### 2. `(1, C)`-Quasi-Isometries and Additive Distortion (`main.tex:234–235`) -/

section OneQuasiIsometryAndAd

/-- Any map `ϕ : V → W` from `G : SimpleGraph V` (`V : Type u`) into an arbitrary-universe tree
`T : SimpleGraph W` (`W : Type v`) upper-bounds `ad G` by `additiveDistortion G T ϕ`, by
reindexing the subtree hull of `Set.range ϕ` into `Type u`. -/
theorem ad_le_of_isTree_any_universe {V : Type u} {W : Type v} (G : SimpleGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (ϕ : V → W) :
    ad G ≤ additiveDistortion G T ϕ := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    let A : Set W := Set.range ϕ
    let H : T.Subgraph := T.subtreeHull A
    have hH : H.IsSubtree := hT.isSubtree_subtreeHull ⟨ϕ v₀, v₀, rfl⟩
    let r : W := ϕ v₀
    have hrH : r ∈ H.verts := T.subset_verts_subtreeHull A ⟨v₀, rfl⟩
    let coverFun : V × ℕ → H.verts := fun vn ↦
      let w := (hT.uniquePath r (ϕ vn.1)).getVert vn.2
      if hw : w ∈ H.verts then ⟨w, hw⟩ else ⟨r, hrH⟩
    have hsurj : Function.Surjective coverFun := by
      rintro ⟨y, hy⟩
      by_cases hyr : y = r
      · subst hyr
        exact ⟨(v₀, 0), by dsimp only [coverFun]; simp [hrH]⟩
      · obtain ⟨w, hw_path⟩ := exists_mem_uniquePath_range_of_mem_subtreeHull hT ϕ v₀ hy hyr
        rw [Walk.mem_support_iff_exists_getVert] at hw_path
        obtain ⟨n, hn, _⟩ := hw_path
        have hn' : (hT.uniquePath r (ϕ w)).getVert n = y := hn
        exact ⟨(w, n), by simp only [coverFun, hn', hy, ↓reduceDIte]⟩
    have hsmall : Small.{u} H.verts := small_of_surjective hsurj
    let W' : Type u := Shrink.{u} H.verts
    let eW : W' ≃ H.verts := (equivShrink H.verts).symm
    let T' : SimpleGraph W' := H.coe.comap eW
    let iso : T' ≃g H.coe := { toEquiv := eW, map_rel_iff' := Iff.rfl }
    have hT' : T'.IsTree := iso.isTree_iff.mpr hH.isTree
    let ϕ' : V → W' := fun v ↦ eW.symm ⟨ϕ v, T.subset_verts_subtreeHull A ⟨v, rfl⟩⟩
    have hdist_eq : ∀ a b : V, T'.dist (ϕ' a) (ϕ' b) = T.dist (ϕ a) (ϕ b) := fun a b ↦ by
      have h1 : T'.dist (ϕ' a) (ϕ' b) = H.coe.dist (eW (ϕ' a)) (eW (ϕ' b)) :=
        (iso.dist_eq (ϕ' a) (ϕ' b)).symm
      have he1 : eW (ϕ' a) = ⟨ϕ a, T.subset_verts_subtreeHull A ⟨a, rfl⟩⟩ :=
        eW.apply_symm_apply _
      have he2 : eW (ϕ' b) = ⟨ϕ b, T.subset_verts_subtreeHull A ⟨b, rfl⟩⟩ :=
        eW.apply_symm_apply _
      rw [h1, he1, he2, dist_subtree_coe_of_isTree hT hH]
    have hedist_eq : ∀ a b : V, T'.edist (ϕ' a) (ϕ' b) = T.edist (ϕ a) (ϕ b) := fun a b ↦ by
      rw [← (hT'.connected (ϕ' a) (ϕ' b)).coe_dist_eq_edist,
        ← (hT.connected (ϕ a) (ϕ b)).coe_dist_eq_edist, hdist_eq a b]
    have hadd_eq : additiveDistortion G T' ϕ' = additiveDistortion G T ϕ := by
      rw [additiveDistortion_def, additiveDistortion_def]
      congr 1
      funext a
      congr 1
      funext b
      rw [hedist_eq a b]
    exact (ad_le_of_isTree G hT' ϕ').trans_eq hadd_eq
  · have hP_tree : (⊥ : SimpleGraph (ULift.{u} Unit)).IsTree :=
      { connected :=
          { preconnected := fun a b ↦ by
              rcases a with ⟨⟨⟩⟩
              rcases b with ⟨⟨⟩⟩
              exact Reachable.refl _
            nonempty := ⟨ULift.up ()⟩ }
        isAcyclic := isAcyclic_bot }
    have had_zero : ad G ≤ (0 : ℕ∞) := by
      refine (ad_le_of_isTree G hP_tree (fun _ ↦ ULift.up ())).trans ?_
      exact (additiveDistortion_le_iff G _ _ 0).mpr fun u ↦ (hne ⟨u⟩).elim
    exact had_zero.trans bot_le

/-- Any `(1, C)`-quasi-isometry from `G : SimpleGraph V` (`V : Type u`) to an arbitrary-universe
tree `T : SimpleGraph W` (`W : Type v`) yields `ad G ≤ ⌊C⌋`, by reindexing the subtree hull of
`Set.range φ` into `Type u`. -/
theorem ad_le_floor_of_isGraphQuasiIsometry_one {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {C : ℝ} {φ : V → W}
    (h : IsGraphQuasiIsometry G T 1 C φ) :
    ad G ≤ (Nat.floor C : ℕ∞) := by
  have hconn : G.Connected := h.connected_of_isTree hT
  refine (ad_le_of_isTree_any_universe G hT φ).trans ?_
  rw [additiveDistortion_le_natCast_iff_of_isTree hT]
  refine ⟨hconn.preconnected, fun a b ↦ ?_⟩
  rw [isGraphQuasiIsometry_iff] at h
  rcases h with ⟨_, _, hdist, _⟩
  obtain ⟨hlo, hhi⟩ := (hdist a b).2 (hconn a b)
  rw [div_one] at hlo
  rw [one_mul] at hhi
  have habs : (Int.natAbs ((G.dist a b : ℤ) - (T.dist (φ a) (φ b) : ℤ)) : ℝ) ≤ C := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_le]
    push_cast
    constructor <;> linarith
  exact Nat.le_floor habs

/-- **Characterization (`main.tex:234–235`)**: For a connected graph `G : SimpleGraph V`
(`V : Type u`) and `k : ℕ`, `ad G ≤ k` if and only if there exists a tree `T : SimpleGraph W`
(`W : Type u`) and a `(1, k)`-quasi-isometry from `G` to `T`. -/
theorem ad_le_natCast_iff_exists_isGraphQuasiIsometry_one {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ) :
    ad G ≤ (k : ℕ∞) ↔
      ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T 1 (k : ℝ) φ := by
  refine ⟨fun had ↦ ?_, fun ⟨W, T, φ, hT, hQI⟩ ↦
    (ad_le_floor_of_isGraphQuasiIsometry_one hT hQI).trans_eq (by simp)⟩
  rw [ad_le_natCast_iff] at had
  obtain ⟨W, T, hT, φ, hdist⟩ := had
  rw [additiveDistortion_le_natCast_iff_of_isTree hT] at hdist
  obtain ⟨_, hbound⟩ := hdist
  obtain ⟨v₀⟩ := hconn.nonempty
  let H : T.Subgraph := T.subtreeHull (Set.range φ)
  have hH : H.IsSubtree := hT.isSubtree_subtreeHull ⟨φ v₀, v₀, rfl⟩
  let W₁ : Type u := H.verts
  let T₁ : SimpleGraph W₁ := H.coe
  let hT₁ : T₁.IsTree := hH.isTree
  let φ₁ : V → W₁ := fun v ↦ ⟨φ v, T.subset_verts_subtreeHull (Set.range φ) ⟨v, rfl⟩⟩
  refine ⟨W₁, T₁, φ₁, hT₁, ?_⟩
  rw [isGraphQuasiIsometry_iff_of_connected hconn hT₁.connected]
  refine ⟨le_rfl, Nat.cast_nonneg k, fun a b ↦ ?_, fun y ↦ ?_⟩
  · have hdeq : T₁.dist (φ₁ a) (φ₁ b) = T.dist (φ a) (φ b) := dist_subtree_coe_of_isTree hT hH _ _
    have hab : Int.natAbs ((G.dist a b : ℤ) - (T₁.dist (φ₁ a) (φ₁ b) : ℤ)) ≤ k := by
      rw [hdeq]; exact hbound a b
    have hab_real : |(G.dist a b : ℝ) - (T₁.dist (φ₁ a) (φ₁ b) : ℝ)| ≤ (k : ℝ) := by
      have hcast : (Int.natAbs ((G.dist a b : ℤ) - (T₁.dist (φ₁ a) (φ₁ b) : ℤ)) : ℝ) ≤
          (k : ℝ) := by exact_mod_cast hab
      rw [Nat.cast_natAbs, Int.cast_abs] at hcast
      push_cast at hcast
      exact hcast
    rw [abs_le] at hab_real
    rw [div_one, one_mul]
    constructor <;> linarith
  · by_cases hyr : y = φ₁ v₀
    · subst hyr
      exact ⟨v₀, by simp [Nat.cast_nonneg]⟩
    · have hy_val_ne : y.1 ≠ φ v₀ := fun h ↦ hyr (Subtype.ext h)
      obtain ⟨w, hw_path⟩ :=
        exists_mem_uniquePath_range_of_mem_subtreeHull hT φ v₀ y.2 hy_val_ne
      have hw_sec : φ₁ w ∈ hT₁.sector (φ₁ v₀) y :=
        (mem_uniquePath_subtree_iff_of_isTree hT hH).mpr hw_path
      have hr_nsec : φ₁ v₀ ∉ hT₁.sector (φ₁ v₀) y := by
        rw [IsTree.mem_sector_iff, hT₁.isAncestor_root_iff]
        exact hyr
      obtain ⟨p⟩ := hconn v₀ w
      obtain ⟨a, b, hadj, ha_nsec, hb_sec⟩ :=
        exists_adj_crossing_sector hT₁ (φ₁ v₀) y φ₁ p hr_nsec hw_sec
      have hy_on_path : y ∈ (hT₁.uniquePath (φ₁ a) (φ₁ b)).support :=
        mem_uniquePath_of_mem_of_notMem hT₁ ha_nsec hb_sec
      have hsplit := hT₁.dist_add_dist_eq_of_mem_uniquePath_support hy_on_path
      have hdeq : T₁.dist (φ₁ a) (φ₁ b) = T.dist (φ a) (φ b) := dist_subtree_coe_of_isTree hT hH _ _
      have hab_adj : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hadj
      have hbd := hbound a b
      rw [hab_adj] at hbd
      have hsum_le : T₁.dist (φ₁ a) y + T₁.dist (φ₁ b) y ≤ k + 1 := by
        have : T₁.dist (φ₁ b) y = T₁.dist y (φ₁ b) := dist_comm
        omega
      have hmin : T₁.dist (φ₁ a) y ≤ k ∨ T₁.dist (φ₁ b) y ≤ k := by omega
      rcases hmin with hda | hdb
      · exact ⟨a, by exact_mod_cast hda⟩
      · exact ⟨b, by exact_mod_cast hdb⟩

/-- Real-parameter form of `main.tex:234–235`: for connected `G : SimpleGraph V` (`V : Type u`)
and real `0 ≤ C`, `ad G ≤ ⌊C⌋` if and only if `G` admits a `(1, C)`-quasi-isometry to a tree
`T : SimpleGraph W` (`W : Type u`). -/
theorem ad_le_floor_iff_exists_isGraphQuasiIsometry_one {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) {C : ℝ} (hC : 0 ≤ C) :
    ad G ≤ (Nat.floor C : ℕ∞) ↔
      ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T 1 C φ := by
  refine ⟨fun had ↦ ?_, fun ⟨W, T, φ, hT, hQI⟩ ↦ ad_le_floor_of_isGraphQuasiIsometry_one hT hQI⟩
  obtain ⟨W, T, φ, hT, hQI⟩ :=
    (ad_le_natCast_iff_exists_isGraphQuasiIsometry_one hconn (Nat.floor C)).mp had
  exact ⟨W, T, φ, hT, hQI.mono le_rfl (Nat.floor_le hC)⟩

end OneQuasiIsometryAndAd

/-! ### 3. `\label{kerrapp}`: Two-Sided Sandwich Between `odw(G)` and `ad(G)` -/

section KerrApp

private def subdivGraph {W : Type*} (T : SimpleGraph W) : SimpleGraph (W ⊕ T.edgeSet) where
  Adj
    | .inl x, .inr e => x ∈ (e : Sym2 W)
    | .inr e, .inl x => x ∈ (e : Sym2 W)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by rcases a with x | e <;> rcases b with y | f <;> exact h⟩
  loopless := ⟨fun a h ↦ by rcases a with x | e <;> exact h⟩

private lemma subdivGraph_adj_inl_inr {W : Type*} (T : SimpleGraph W) (x : W) (e : T.edgeSet) :
    (subdivGraph T).Adj (.inl x) (.inr e) ↔ x ∈ (e : Sym2 W) := Iff.rfl

private lemma subdivGraph_adj_inr_inl {W : Type*} (T : SimpleGraph W) (e : T.edgeSet) (x : W) :
    (subdivGraph T).Adj (.inr e) (.inl x) ↔ x ∈ (e : Sym2 W) := Iff.rfl

private def subdivWalk {W : Type*} {T : SimpleGraph W} :
    ∀ {x y : W}, T.Walk x y → (subdivGraph T).Walk (.inl x) (.inl y)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hxz q =>
    Walk.cons (show (subdivGraph T).Adj (.inl x) (.inr ⟨s(x, z), hxz⟩) from Sym2.mem_mk_left x z)
      (Walk.cons
        (show (subdivGraph T).Adj (.inr ⟨s(x, z), hxz⟩) (.inl z) from Sym2.mem_mk_right x z)
        (subdivWalk q))

private lemma subdivWalk_length {W : Type*} {T : SimpleGraph W} {x y : W} (w : T.Walk x y) :
    (subdivWalk w).length = 2 * w.length := by
  induction w with
  | nil => simp [subdivWalk]
  | cons _ q ih => simp [subdivWalk, ih]; omega

private noncomputable def subdivHeight {W : Type*} {T : SimpleGraph W} (o : W) :
    W ⊕ T.edgeSet → ℕ
  | .inl x => 2 * T.dist o x
  | .inr e => Sym2.lift ⟨fun a b ↦ T.dist o a + T.dist o b, fun _ _ ↦ Nat.add_comm _ _⟩ e.1

private lemma sym2_eq_mk_of_mem_of_ne {W : Type*} {e : Sym2 W} {a b : W}
    (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim

private lemma subdivGraph_isTree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) :
    (subdivGraph T).IsTree := by
  obtain ⟨o⟩ := hT.connected.nonempty
  have hreach_o : ∀ v : W ⊕ T.edgeSet, (subdivGraph T).Reachable (.inl o) v := by
    rintro (x | ⟨e, he⟩)
    · exact ⟨subdivWalk (hT.uniquePath o x)⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have hstep : (subdivGraph T).Adj (.inl a) (.inr ⟨s(a, b), he⟩) := Sym2.mem_mk_left a b
        exact ⟨(subdivWalk (hT.uniquePath o a)).concat hstep⟩
  have hconn : (subdivGraph T).Connected :=
    (connected_iff _).mpr ⟨fun a b ↦ (hreach_o a).symm.trans (hreach_o b), ⟨.inl o⟩⟩
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq (subdivHeight o) fun v u w hvu hvw hu hw ↦ ?_⟩
  rcases v with x | ⟨e, he⟩
  · rcases u with u' | ⟨e₁, he₁⟩
    · exact False.elim hvu
    rcases w with w' | ⟨e₂, he₂⟩
    · exact False.elim hvw
    rw [subdivGraph_adj_inl_inr] at hvu hvw
    obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp hvu
    obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp hvw
    change e₁ = s(x, y₁) at hy₁
    change e₂ = s(x, y₂) at hy₂
    dsimp only [subdivHeight] at hu hw
    rw [hy₁] at he₁ hu
    rw [hy₂] at he₂ hw
    have hch : ∀ {y : W}, T.Adj x y → T.dist o x + T.dist o y ≤ 2 * T.dist o x →
        hT.IsChild o y x := fun hadj hle ↦ by
      rw [hT.isChild_iff_adj_and_dist_eq]
      rcases hT.dist_eq_dist_add_one_of_adj o hadj with h | h
      · exact ⟨hadj.symm, h⟩
      · omega
    have hy_eq : y₁ = y₂ :=
      (hch he₁ (by simpa using hu)).unique_parent
        (hch he₂ (by simpa using hw))
    subst hy_eq
    have he_eq : e₁ = e₂ := hy₁.trans hy₂.symm
    subst he_eq
    rfl
  · rcases u with a | u'
    swap; · exact False.elim hvu
    rcases w with b | w'
    swap; · exact False.elim hvw
    rw [subdivGraph_adj_inr_inl] at hvu hvw
    by_cases hab : a = b
    · subst hab; rfl
    · exfalso
      have he_eq : e = s(a, b) := sym2_eq_mk_of_mem_of_ne hvu hvw hab
      have hadj : T.Adj a b := by simpa [he_eq] using he
      have hne : T.dist o a ≠ T.dist o b := hT.dist_ne_of_adj o hadj
      have hha : 2 * T.dist o a ≤ T.dist o a + T.dist o b := by
        simpa [subdivHeight, he_eq] using hu
      have hhb : 2 * T.dist o b ≤ T.dist o a + T.dist o b := by
        simpa [subdivHeight, he_eq] using hw
      omega

private lemma subdivGraph_dist_inl {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (x y : W) :
    (subdivGraph T).dist (.inl x) (.inl y) = 2 * T.dist x y := by
  apply le_antisymm
  · exact ((subdivGraph T).dist_le (subdivWalk (hT.uniquePath x y))).trans_eq
      (by rw [subdivWalk_length, hT.uniquePath_length_eq_dist])
  · have hwalk : ∀ n (a b : W) (q : (subdivGraph T).Walk (.inl a) (.inl b)),
        q.length = n → 2 * T.dist a b ≤ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b q hlen
        cases q with
        | nil => simp
        | @cons _ v _ h₁ q₁ =>
          rcases v with v' | ⟨e, he⟩
          · exact False.elim h₁
          cases q₁ with
          | @cons _ w _ h₂ q₂ =>
            rcases w with z | w'
            swap; · exact False.elim h₂
            rw [subdivGraph_adj_inl_inr] at h₁
            rw [subdivGraph_adj_inr_inl] at h₂
            have hrec : 2 * T.dist z b ≤ q₂.length :=
              ih q₂.length (by simp only [Walk.length_cons] at hlen; omega) z b q₂ rfl
            have haz : T.dist a z ≤ 1 := by
              by_cases haz_eq : a = z
              · subst haz_eq; simp
              · have he_eq : e = s(a, z) := sym2_eq_mk_of_mem_of_ne h₁ h₂ haz_eq
                have hadj : T.Adj a z := by simpa [he_eq] using he
                exact (dist_eq_one_iff_adj.mpr hadj).le
            have htri := hT.connected.dist_triangle (u := a) (v := z) (w := b)
            simp only [Walk.length_cons] at hlen
            omega
    obtain ⟨q, hq⟩ := (subdivGraph_isTree hT).connected.exists_walk_length_eq_dist (.inl x) (.inl y)
    exact hwalk _ x y q hq

/-- **Lower bound of `\label{kerrapp}` (`main.tex:217–219`)**: For every simple graph
`G : SimpleGraph V` (`V : Type u`), `G.odw ≤ 2 * ad G + 1` unconditionally (via the
`1`-subdivision of a tree realizing `ad G`). -/
theorem odw_le_two_mul_ad_add_one {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ 2 * ad G + 1 := by
  by_cases had : ad G = ⊤
  · rw [had, show (2 : ℕ∞) * ⊤ + 1 = ⊤ by decide]; exact le_top
  · let k : ℕ := (ad G).toNat
    have had_le : ad G ≤ (k : ℕ∞) := (ENat.natCast_toNat had).symm.le
    rw [ad_le_natCast_iff] at had_le
    obtain ⟨W, T, hT, φ, hdist⟩ := had_le
    rw [additiveDistortion_le_natCast_iff_of_isTree hT] at hdist
    obtain ⟨hpre, hbound⟩ := hdist
    let T' : SimpleGraph (W ⊕ T.edgeSet) := subdivGraph T
    let hT' : T'.IsTree := subdivGraph_isTree hT
    let B : W ⊕ T.edgeSet → Set V := fun t' ↦ {v : V | T'.dist t' (.inl (φ v)) ≤ k + 1}
    have hTD : G.IsTreeDecomposition T' B := by
      refine ⟨hT', ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
        exact ⟨.inl (φ v), by simp⟩
      · intro u v hadj
        have huv : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
        have hbd := hbound u v
        rw [huv] at hbd
        have hT_le : T.dist (φ u) (φ v) ≤ k + 1 := by omega
        let d : ℕ := T.dist (φ u) (φ v)
        have hT'_eq : T'.dist (.inl (φ u)) (.inl (φ v)) = 2 * d :=
          subdivGraph_dist_inl hT (φ u) (φ v)
        let t' : W ⊕ T.edgeSet := (hT'.uniquePath (.inl (φ u)) (.inl (φ v))).getVert d
        have ht_dist :=
          dist_getVert_uniquePath hT' (.inl (φ u)) (.inl (φ v)) (k := d) (by omega)
        refine ⟨t', ?_, ?_⟩
        · change T'.dist t' (.inl (φ u)) ≤ k + 1
          rw [dist_comm, ht_dist.1]; exact hT_le
        · change T'.dist t' (.inl (φ v)) ≤ k + 1
          rw [ht_dist.2, hT'_eq]; omega
      · intro v
        have hset : {t' : W ⊕ T.edgeSet | v ∈ B t'} = T'.metricBall (.inl (φ v)) (k + 1) := by
          ext t'
          simp only [Set.mem_ofPred_eq, B, mem_metricBall_iff_dist,
            hT'.connected (.inl (φ v)) t', true_and, dist_comm]
        change (T'.induce {t' : W ⊕ T.edgeSet | v ∈ B t'}).Preconnected
        rw [hset]
        exact preconnected_induce_metricBall_of_isTree hT' (.inl (φ v)) (k + 1)
    have hodw_k : G.odw ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
      rw [odw_le_iff]
      refine HasOuterDiameterWidthLe.of_any_universe hTD ?_
      rw [outerDiameter_le_iff]
      intro t' u hu v hv
      rw [← (hpre u v).coe_dist_eq_edist, Nat.cast_le]
      have htri : T'.dist (.inl (φ u)) (.inl (φ v)) ≤
          T'.dist (.inl (φ u)) t' + T'.dist t' (.inl (φ v)) := hT'.connected.dist_triangle
      have htu : T'.dist (.inl (φ u)) t' ≤ k + 1 := by rw [dist_comm]; exact hu
      have htv : T'.dist t' (.inl (φ v)) ≤ k + 1 := hv
      rw [subdivGraph_dist_inl hT (φ u) (φ v)] at htri
      have hT_le : T.dist (φ u) (φ v) ≤ k + 1 := by omega
      have hbd := hbound u v
      omega
    have hcoe : ((2 * k + 1 : ℕ) : ℕ∞) = 2 * ad G + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ENat.natCast_toNat had]
    exact hodw_k.trans_eq hcoe

/-- Subtracted lower bound of `\label{kerrapp}` (`main.tex:217–219`): for every simple graph
`G : SimpleGraph V` (`V : Type u`), `G.odw - 1 ≤ 2 * ad G`. -/
theorem odw_sub_one_le_two_mul_ad {V : Type u} (G : SimpleGraph V) :
    G.odw - 1 ≤ 2 * ad G :=
  tsub_le_iff_right.mpr (odw_le_two_mul_ad_add_one G)

/-- **Theorem `\label{kerrapp}` (`main.tex:217–219`)**: For every connected graph
`G : SimpleGraph V` (`V : Type u`),
`G.odw - 1 ≤ 2 * ad G ∧ ad G ≤ 6 * G.odw ∧ ad G ≤ 6 * G.odw + 1`. -/
theorem odw_sub_one_le_two_mul_ad_and_ad_le_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.odw - 1 ≤ 2 * ad G ∧ ad G ≤ 6 * G.odw ∧ ad G ≤ 6 * G.odw + 1 :=
  ⟨odw_sub_one_le_two_mul_ad G, ad_le_six_mul_odw hconn,
    (ad_le_six_mul_odw hconn).trans le_self_add⟩

/-- Finiteness equivalence from `\label{kerrapp}`: for every connected graph `G`, `G.odw` is finite
if and only if `ad G` is finite. -/
theorem odw_ne_top_iff_ad_ne_top_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) : G.odw ≠ ⊤ ↔ ad G ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : (6 : ℕ∞) * G.odw ≠ ⊤ := WithTop.mul_ne_top WithTop.coe_ne_top h
    exact ne_top_of_le_ne_top htop (ad_le_six_mul_odw hconn)
  · have htop : (2 : ℕ∞) * ad G + 1 ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨WithTop.mul_ne_top WithTop.coe_ne_top h, WithTop.coe_ne_top⟩
    exact ne_top_of_le_ne_top htop (odw_le_two_mul_ad_add_one G)

/-- Real-valued corollary of `\label{kerrapp}` (`main.tex:217–219`): for every connected graph `G`
with `G.odw ≠ ⊤`, `ad G ≠ ⊤` and
`((G.odw.toNat : ℝ) - 1) / 2 ≤ ((ad G).toNat : ℝ) ∧
  ((ad G).toNat : ℝ) ≤ 6 * (G.odw.toNat : ℝ) + 1`. -/
theorem odw_toNat_sub_one_div_two_le_ad_toNat_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (hfin : G.odw ≠ ⊤) :
    ad G ≠ ⊤ ∧
      ((G.odw.toNat : ℝ) - 1) / 2 ≤ ((ad G).toNat : ℝ) ∧
        ((ad G).toNat : ℝ) ≤ 6 * (G.odw.toNat : ℝ) + 1 := by
  have had_fin : ad G ≠ ⊤ := (odw_ne_top_iff_ad_ne_top_of_connected hconn).mp hfin
  refine ⟨had_fin, ?_, ?_⟩
  · have hlo : G.odw ≤ 2 * ad G + 1 := odw_le_two_mul_ad_add_one G
    rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat had_fin] at hlo
    have hnat : G.odw.toNat ≤ 2 * (ad G).toNat + 1 := by exact_mod_cast hlo
    have hreal : (G.odw.toNat : ℝ) ≤ 2 * ((ad G).toNat : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  · have hhi : ad G ≤ 6 * G.odw := ad_le_six_mul_odw hconn
    rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat had_fin] at hhi
    have hnat : (ad G).toNat ≤ 6 * G.odw.toNat := by exact_mod_cast hhi
    have hreal : ((ad G).toNat : ℝ) ≤ 6 * (G.odw.toNat : ℝ) := by exact_mod_cast hnat
    linarith

end KerrApp

/-! ### 4. `\label{kerr}`: Constructive Kerr's Theorem for Graphs -/

section KerrTheorem

/-- **Theorem `\label{kerr}` (`main.tex:238–241`)**: For all `L, C : ℝ`, there exists `C' ≥ 0`
(explicitly `C' = 6 * ⌊L * (L + 2 * C + 1)⌋`) such that if a graph `G : SimpleGraph V`
(`V : Type u`) admits an `(L, C)`-quasi-isometry to an arbitrary-universe tree
`T : SimpleGraph W` (`W : Type v`), then `G` admits a `(1, C')`-quasi-isometry to a tree
`T' : SimpleGraph W'` in `Type u`. -/
theorem kerr_for_graphs (L C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ {V : Type u} {W : Type v} {G : SimpleGraph V} {T : SimpleGraph W} {φ : V → W},
        T.IsTree → IsGraphQuasiIsometry G T L C φ →
        ∃ (W' : Type u) (T' : SimpleGraph W') (φ' : V → W'),
          T'.IsTree ∧ IsGraphQuasiIsometry G T' 1 C' φ' := by
  let k : ℕ := Nat.floor (L * (L + 2 * C + 1))
  refine ⟨(6 * k : ℕ), Nat.cast_nonneg _, fun {V W G T φ} hT hQI ↦ ?_⟩
  obtain ⟨hconn, hodw_le⟩ := hQI.connected_and_odw_le hT
  have hfin : G.odw ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hodw_le
  have htoNat : G.odw.toNat ≤ k := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hfin]
    exact hodw_le
  obtain ⟨W', T', φ', hT', hQI'⟩ := exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin
  have hC_le : (6 * G.odw.toNat : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by
    push_cast
    have : (G.odw.toNat : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr htoNat
    linarith
  exact ⟨W', T', φ', hT', hQI'.mono le_rfl hC_le⟩

end KerrTheorem

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section QuasiIsometryWitnesses

/-- Positive `[Nontrivial]` witness on `pathGraph 3`: `ad (pathGraph 3) = 0`, `id` is a
`(1, 0)`-quasi-isometry to `pathGraph 3`, and `(pathGraph 3).odw = 1`. -/
theorem quasiIsometry_witness_pathGraph_three :
    ad (pathGraph 3) = 0 ∧
      IsGraphQuasiIsometry (pathGraph 3) (pathGraph 3) 1 0 id ∧
      (pathGraph 3).odw = 1 :=
  ⟨ad_eq_zero_of_isTree (isTree_pathGraph_add_one 2), isGraphQuasiIsometry_id (pathGraph 3),
    (isTree_pathGraph_add_one 2).odw_eq_one⟩

/-- Positive `[Nontrivial]` witness on `cycleGraph 4`: `(cycleGraph 4).odw = 2`,
`1 ≤ ad (cycleGraph 4)`, and `\label{kerr2}` yields a `(1, 12)`-quasi-isometry into a tree. -/
theorem quasiIsometry_witness_cycleGraph_four :
    (cycleGraph 4).odw = 2 ∧
      1 ≤ ad (cycleGraph 4) ∧
      ∃ (W : Type) (T : SimpleGraph W) (φ : Fin 4 → W),
        T.IsTree ∧ IsGraphQuasiIsometry (cycleGraph 4) T 1 12 φ := by
  have hodw : (cycleGraph 4).odw = 2 := odw_cycleGraph_four
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  refine ⟨hodw, ?_, ?_⟩
  · by_contra! hlt
    have had0 : ad (cycleGraph 4) ≤ ((0 : ℕ) : ℕ∞) := by
      cases had : ad (cycleGraph 4) with
      | top => rw [had] at hlt; exact absurd hlt (by simp)
      | coe n =>
        have hn_lt : n < 1 := by exact_mod_cast (had ▸ hlt)
        have hn : n = 0 := by omega
        simp [hn]
    rw [ad_le_natCast_iff] at had0
    obtain ⟨W, T, hT, φ, hdist⟩ := had0
    rw [additiveDistortion_le_natCast_iff_of_isTree hT] at hdist
    obtain ⟨_, hbound⟩ := hdist
    have hdeq : ∀ u v : Fin 4, T.dist (φ u) (φ v) = (cycleGraph 4).dist u v := fun u v ↦ by
      have hbd := hbound u v
      omega
    have hinj : Function.Injective φ := fun u v huv ↦ by
      have h0 : (cycleGraph 4).dist u v = 0 := by rw [← hdeq u v, huv, dist_self]
      exact hconn.dist_eq_zero_iff.mp h0
    let emb : cycleGraph 4 ↪g T :=
      { toFun := φ
        inj' := hinj
        map_rel_iff' := fun {u v} ↦ by
          simp only [Function.Embedding.coeFn_mk]
          rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, hdeq u v] }
    have hacyc : (cycleGraph 4).IsAcyclic := hT.isAcyclic.embedding emb
    let c : (cycleGraph 4).Walk 0 0 :=
      Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 0)
        (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 1)
          (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 2)
            (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 3) Walk.nil)))
    have hc : c.IsCycle := by
      dsimp [c]
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, by decide⟩
      rw [Walk.cons_isPath_iff]
      refine ⟨?_, by decide⟩
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.of_adj _, by decide⟩
    exact hacyc c hc
  · have hfin : (cycleGraph 4).odw ≠ ⊤ := by rw [hodw]; simp
    obtain ⟨W, T, φ, hT, hQI⟩ := exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin
    have h12 : (6 * (cycleGraph 4).odw.toNat : ℝ) = 12 := by rw [hodw]; norm_num
    rw [h12] at hQI
    exact ⟨W, T, φ, hT, hQI⟩

/-- Negative `[Nontrivial]` witness on `⊥ : SimpleGraph (Fin 2)`: disconnected, infinite
additive distortion `ad = ⊤`, and admitting no `(L, C)`-quasi-isometry to any tree. -/
theorem quasiIsometry_witness_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      ad (⊥ : SimpleGraph (Fin 2)) = ⊤ ∧
      ∀ {W : Type v} (T : SimpleGraph W) (L C : ℝ) (φ : Fin 2 → W),
        ¬ (T.IsTree ∧ IsGraphQuasiIsometry (⊥ : SimpleGraph (Fin 2)) T L C φ) := by
  have hnot_pre : ¬ (⊥ : SimpleGraph (Fin 2)).Preconnected := by
    intro hpre
    obtain ⟨p⟩ := hpre 0 1
    cases p with
    | cons hadj _ => exact hadj
  refine ⟨fun hconn ↦ hnot_pre hconn.preconnected, ad_eq_top_of_not_preconnected hnot_pre, ?_⟩
  rintro W T L C φ ⟨hT, hQI⟩
  exact hnot_pre (hQI.connected_of_isTree hT).preconnected

end QuasiIsometryWitnesses

end Papers.arxiv_2306_13282
