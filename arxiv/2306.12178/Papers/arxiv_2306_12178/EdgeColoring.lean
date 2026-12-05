module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_12178.Defs
public import Papers.arxiv_2306_12178.Sharpness

import Papers.arxiv_2306_12178.AlmostDistinguishing
import Papers.arxiv_2306_12178.ComponentGluing
import Papers.arxiv_2306_12178.ListCompression
import Papers.arxiv_2306_12178.LowDegree

/-!
# Small-Automorphism Symmetry Breaking by $3$-List Edge Colourings (`arXiv:2306.12178v1`)

Proof of the main edge-colouring theorem $D'_{l,s}(G) \le 3$ for every locally finite graph $G$
without a $K_2$ connected component, together with exact sharpness equalities on $K_3, K_4, K_5,
C_5$ and a concrete connected locally finite unbounded-degree witness graph for Jakub Kwaśny and
Marcin Stawiski, *Breaking small automorphisms by list colourings* (`arXiv:2306.12178v1`).

On each connected component $H$ of $G$, if $\Delta(H) \le 2$ we invoke the low-degree theorem from
`Papers.arxiv_2306_12178.LowDegree`. Otherwise we choose a vertex $r$ of degree at least $3$,
obtain two pinned neighbours $x_0 \neq y_0$ of $r$ via
`exists_pinned_neighbors_for_rooted_extension`, reserve a colour $\mathrm{pink}$ from the list of
$r x_0$, construct a rooted $2$-list edge colouring $c$ from the $\mathrm{pink}$-free residual
lists, colour $r x_0$ with $\mathrm{pink}$, and choose the colour of $r y_0$ from two distinct
non-pink candidates so that $r$ and $x_0$ have distinct incident colour multisets. This pins both
$r$ and $x_0$ under every colour-preserving automorphism while retaining rooted small-automorphism
breaking.

## Main declarations

- **Main $3$-list edge-colouring theorems and equivalences** (`Papers.arxiv_2306_12178`):
  `admitsSmallListDistinguishingEdgeLabeling_three`, `smallListDistinguishingIndex_le_three`,
  `exists_edgeFromLists_breaksSmallAuts_of_three_lists`,
  `exists_finset_breaksSmallAuts_of_card_three`, `smallDistinguishingIndex_le_three`,
  `smallListDistinguishingIndex_le_three_iff_hasNoK2Component`,
  `smallDistinguishingIndex_le_three_iff_hasNoK2Component`.
- **Exact sharpness evaluations** (`Papers.arxiv_2306_12178`):
  `smallDistinguishingIndex_complete_three`, `smallListDistinguishingIndex_complete_three`,
  `smallDistinguishingIndex_complete_four`, `smallListDistinguishingIndex_complete_four`,
  `smallDistinguishingIndex_complete_five`, `smallListDistinguishingIndex_complete_five`,
  `smallDistinguishingIndex_cycleGraph_five`, `smallListDistinguishingIndex_cycleGraph_five`.
- **Infinite locally finite unbounded-degree witness** (`Papers.arxiv_2306_12178`):
  `unboundedCliqueSpineGraph`, `unboundedCliqueSpineGraph_def`, `unboundedCliqueSpineGraph_adj`,
  `instLocallyFiniteUnboundedCliqueSpineGraph`, `connected_unboundedCliqueSpineGraph`,
  `hasNoK2Component_unboundedCliqueSpineGraph`, `unbounded_degree_unboundedCliqueSpineGraph`,
  `exists_isSmallAut_unboundedCliqueSpineGraph`,
  `smallListDistinguishingIndex_unboundedCliqueSpineGraph_le_three`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 1 (`main.tex:61–62`): exact evaluations $D'_s(G) = D'_{l,s}(G) = 3$ for
    $G \in \{K_3, K_4, K_5, C_5\}$ (`C_4` has $D'_s(C_4) = D'_{l,s}(C_4) = 2$; see below).
  - Section 2 (`main.tex:92–112`): proof of $D'_{l,s}(G) \le 3$ for locally finite graphs without a
    $K_2$ component via componentwise gluing, the $\Delta(H) \le 2$ base case, and the pink/root
    recolouring correction at a vertex of degree at least $3$.

## Formalization notes

See `Papers/arxiv_2306_12178/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2306_12178/Sharpness.lean` regarding the sharpness remark on $C_4$ at `main.tex:62`
($D'_s(C_4) = D'_{l,s}(C_4) = 2$). The main theorem $D'_{l,s}(G) \le 3$ (`main.tex:92–98`) holds
unconditionally without modification.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 1. Connected High-Degree Root Pinning and $3$-List Extension -/

section ConnectedExtension

private lemma two_le_encard_sdiff_singleton_of_three_le {K : Type*} {S : Set K}
    (hS : (3 : ℕ∞) ≤ S.encard) (p : K) : (2 : ℕ∞) ≤ (S \ {p}).encard := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have hpair : ∀ {a b : K}, a ≠ b → a ∈ S \ {p} → b ∈ S \ {p} →
      (2 : ℕ∞) ≤ (S \ {p}).encard := fun {a b} hab ha hb ↦ by
    rw [← Set.encard_pair hab]
    exact Set.encard_mono fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hzb
      · exact ha
      · exact Set.mem_singleton_iff.mp hzb ▸ hb
  by_cases h0 : f 0 = p
  · exact hpair h12 ⟨hf 1, fun h ↦ h01 (h0.trans h.symm)⟩
      ⟨hf 2, fun h ↦ h02 (h0.trans h.symm)⟩
  · by_cases h1 : f 1 = p
    · exact hpair h02 ⟨hf 0, h0⟩ ⟨hf 2, fun h ↦ h12 (h1.trans h.symm)⟩
    · exact hpair h01 ⟨hf 0, h0⟩ ⟨hf 1, h1⟩

private noncomputable def incidentColorCount {W K : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (c : H.EdgeLabeling K) (v : W) (k : K) : ℕ := by
  classical
  exact ((H.neighborFinset v).attach.filter
    fun u ↦ c.get v u.1 ((H.mem_neighborFinset v u.1).mp u.2) = k).card

private lemma incidentColorCount_map_eq {W K : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    {c : H.EdgeLabeling K} {φ : H ≃g H} (hpres : EdgePreserves c φ) (v : W) (k : K) :
    incidentColorCount c (φ v) k = incidentColorCount c v k := by
  classical
  dsimp only [incidentColorCount]
  let f : {u // u ∈ H.neighborFinset v} ↪ {u // u ∈ H.neighborFinset (φ v)} :=
    { toFun := fun u ↦ ⟨φ u.1,
        (H.mem_neighborFinset (φ v) (φ u.1)).mpr
          (φ.map_adj_iff.mpr ((H.mem_neighborFinset v u.1).mp u.2))⟩
      inj' := fun a b hab ↦ Subtype.ext (φ.injective (congrArg Subtype.val hab)) }
  have hsub : ((H.neighborFinset v).attach.filter
      fun u ↦ c.get v u.1 ((H.mem_neighborFinset v u.1).mp u.2) = k).map f =
      (H.neighborFinset (φ v)).attach.filter
        fun w ↦ c.get (φ v) w.1 ((H.mem_neighborFinset (φ v) w.1).mp w.2) = k := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨u, hu_col, rfl⟩
      exact (edgePreserves_iff_get.mp hpres ((H.mem_neighborFinset v u.1).mp u.2)).trans hu_col
    · intro hw_col
      have hadj_symm : H.Adj v (φ.symm w.1) := by
        have h1 : H.Adj (φ.symm (φ v)) (φ.symm w.1) :=
          φ.symm.map_adj_iff.mpr ((H.mem_neighborFinset (φ v) w.1).mp w.2)
        simpa using h1
      let u : {u // u ∈ H.neighborFinset v} :=
        ⟨φ.symm w.1, (H.mem_neighborFinset v (φ.symm w.1)).mpr hadj_symm⟩
      refine ⟨u, ?_, Subtype.ext (φ.apply_symm_apply w.1)⟩
      have hp := edgePreserves_iff_get.mp hpres hadj_symm
      have hget_eq : c.get (φ v) (φ (φ.symm w.1)) (φ.map_adj_iff.mpr hadj_symm) =
          c.get (φ v) w.1 ((H.mem_neighborFinset (φ v) w.1).mp w.2) := by
        change c ⟨s(φ v, φ (φ.symm w.1)), _⟩ = c ⟨s(φ v, w.1), _⟩
        exact congrArg c (Subtype.ext (by simp))
      exact hp.symm.trans (hget_eq.trans hw_col)
  rw [← hsub, Finset.card_map]

private lemma incidentColorCount_recolor_two {W K : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    {r x₀ y₀ : W} (hx₀ : H.Adj r x₀) (hy₀ : H.Adj r y₀) (hxy₀ : x₀ ≠ y₀)
    (c : H.EdgeLabeling K) (pink q k : K) (hpk : pink ≠ k) :
    let ex : H.edgeSet := ⟨s(r, x₀), hx₀⟩
    let ey : H.edgeSet := ⟨s(r, y₀), hy₀⟩
    let c' : H.EdgeLabeling K := by
      classical exact fun e ↦ if e = ex then pink else if e = ey then q else c e
    let rest_r := by classical exact ((H.neighborFinset r).erase x₀).erase y₀
    incidentColorCount c' r k =
      (by classical exact if q = k then 1 else 0) +
      (by classical exact (rest_r.attach.filter fun u ↦
        c.get r u.1 ((H.mem_neighborFinset r u.1).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u.2))) = k).card) := by
  classical
  intro ex ey c' rest_r
  have hex_ne_ey : ex ≠ ey := by
    intro heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy₀ h
    · exact hy₀.ne h
  have hrest_get {u : W} (hu : u ∈ rest_r) :
      c'.get r u ((H.mem_neighborFinset r u).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))) =
      c.get r u ((H.mem_neighborFinset r u).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))) := by
    obtain ⟨huy, hu'⟩ := Finset.mem_erase.mp hu
    obtain ⟨hux, hur⟩ := Finset.mem_erase.mp hu'
    have hadj : H.Adj r u := (H.mem_neighborFinset r u).mp hur
    have hne_ex : (⟨s(r, u), hadj⟩ : H.edgeSet) ≠ ex := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨-, h⟩ | ⟨-, h⟩
      · exact hux h
      · exact hadj.ne h.symm
    have hne_ey : (⟨s(r, u), hadj⟩ : H.edgeSet) ≠ ey := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨-, h⟩ | ⟨-, h⟩
      · exact huy h
      · exact hadj.ne h.symm
    change c' ⟨s(r, u), hadj⟩ = c ⟨s(r, u), hadj⟩
    simp [c', hne_ex, hne_ey]
  dsimp only [incidentColorCount]
  let y_att : {u // u ∈ H.neighborFinset r} := ⟨y₀, (H.mem_neighborFinset r y₀).mpr hy₀⟩
  let emb : {u // u ∈ rest_r} ↪ {u // u ∈ H.neighborFinset r} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u.2)⟩
      inj' := fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab) }
  let S := (rest_r.attach.filter fun u ↦
    c.get r u.1 ((H.mem_neighborFinset r u.1).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u.2))) = k).map emb
  have hy_notMem : y_att ∉ S := fun hm ↦ by
    obtain ⟨u, -, hu_eq⟩ := Finset.mem_map.mp hm
    have hu_val : u.1 = y₀ := congrArg Subtype.val hu_eq
    exact (Finset.mem_erase.mp (hu_val ▸ u.2)).1 rfl
  have hget_y : c'.get r y₀ hy₀ = q := by
    change c' ey = q
    simp [c', hex_ne_ey.symm]
  have hmem_iff (w : {u // u ∈ H.neighborFinset r}) :
      (c'.get r w.1 ((H.mem_neighborFinset r w.1).mp w.2) = k) ↔
        (w = y_att ∧ q = k) ∨ w ∈ S := by
    by_cases hwx : w.1 = x₀
    · have hget_x : c'.get r w.1 ((H.mem_neighborFinset r w.1).mp w.2) = pink := by
        change c' ⟨s(r, w.1), _⟩ = pink
        have heq : (⟨s(r, w.1), (H.mem_neighborFinset r w.1).mp w.2⟩ : H.edgeSet) = ex :=
          Subtype.ext (by simp [ex, hwx])
        rw [heq]; simp [c']
      have hwy : w ≠ y_att := fun h ↦ hxy₀ (hwx.symm.trans (congrArg Subtype.val h))
      have hnotS : w ∉ S := fun hm ↦ by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
        have ha_val : a.1 = x₀ := (congrArg Subtype.val ha).trans hwx
        have hx_er : x₀ ∈ (H.neighborFinset r).erase x₀ :=
          Finset.mem_of_mem_erase (ha_val ▸ a.2)
        exact (Finset.mem_erase.mp hx_er).1 rfl
      rw [hget_x]
      simp [hpk, hwy, hnotS]
    · by_cases hwy : w.1 = y₀
      · have hw_eq : w = y_att := Subtype.ext hwy
        rw [hw_eq]
        have hget_y' : c'.get r y_att.1 ((H.mem_neighborFinset r y_att.1).mp y_att.2) = q := hget_y
        simp [hy_notMem, hget_y']
      · have hw_rest : w.1 ∈ rest_r :=
          Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, w.2⟩⟩
        have hw_ne_y : w ≠ y_att := fun h ↦ hwy (congrArg Subtype.val h)
        rw [hrest_get hw_rest]
        simp only [hw_ne_y, false_and, false_or, S, Finset.mem_map, Finset.mem_filter,
          Finset.mem_attach, true_and]
        exact ⟨fun hcol ↦ ⟨⟨w.1, hw_rest⟩, hcol, Subtype.ext rfl⟩,
          fun ⟨a, ha_col, ha_eq⟩ ↦ by
            have ha_val : a.1 = w.1 := congrArg Subtype.val ha_eq
            simpa [ha_val] using ha_col⟩
  by_cases hqk : q = k
  · have hset_eq : ((H.neighborFinset r).attach.filter
        fun u ↦ c'.get r u.1 ((H.mem_neighborFinset r u.1).mp u.2) = k) = insert y_att S := by
      ext w
      simp [Finset.mem_filter, hmem_iff, hqk]
    rw [hset_eq, Finset.card_insert_of_notMem hy_notMem, Finset.card_map]
    simp only [hqk, ↓reduceIte, Nat.add_comm]
  · have hset_eq : ((H.neighborFinset r).attach.filter
        fun u ↦ c'.get r u.1 ((H.mem_neighborFinset r u.1).mp u.2) = k) = S := by
      ext w
      simp [Finset.mem_filter, hmem_iff, hqk]
    rw [hset_eq, Finset.card_map]
    simp only [hqk, ↓reduceIte, zero_add]

private lemma incidentColorCount_recolor_x₀ {W K : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    {r x₀ y₀ : W} (hx₀ : H.Adj r x₀) (hy₀ : H.Adj r y₀) (hxy₀ : x₀ ≠ y₀)
    (c : H.EdgeLabeling K) (pink q k : K) (hpk : pink ≠ k) :
    let ex : H.edgeSet := ⟨s(r, x₀), hx₀⟩
    let ey : H.edgeSet := ⟨s(r, y₀), hy₀⟩
    let c' : H.EdgeLabeling K := by
      classical exact fun e ↦ if e = ex then pink else if e = ey then q else c e
    let rest_x := by classical exact (H.neighborFinset x₀).erase r
    incidentColorCount c' x₀ k =
      (by classical exact (rest_x.attach.filter fun u ↦
        c.get x₀ u.1 ((H.mem_neighborFinset x₀ u.1).mp
          (Finset.mem_of_mem_erase u.2)) = k).card) := by
  classical
  intro ex ey c' rest_x
  have hrest_get {u : W} (hu : u ∈ rest_x) :
      c'.get x₀ u ((H.mem_neighborFinset x₀ u).mp (Finset.mem_of_mem_erase hu)) =
      c.get x₀ u ((H.mem_neighborFinset x₀ u).mp (Finset.mem_of_mem_erase hu)) := by
    obtain ⟨hur, hux⟩ := Finset.mem_erase.mp hu
    have hadj : H.Adj x₀ u := (H.mem_neighborFinset x₀ u).mp hux
    have hne_ex : (⟨s(x₀, u), hadj⟩ : H.edgeSet) ≠ ex := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, -⟩ | ⟨-, h⟩
      · exact hx₀.ne h.symm
      · exact hur h
    have hne_ey : (⟨s(x₀, u), hadj⟩ : H.edgeSet) ≠ ey := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hx₀.ne h.symm
      · exact hxy₀ h
    change c' ⟨s(x₀, u), hadj⟩ = c ⟨s(x₀, u), hadj⟩
    simp [c', hne_ex, hne_ey]
  dsimp only [incidentColorCount]
  let emb : {u // u ∈ rest_x} ↪ {u // u ∈ H.neighborFinset x₀} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
      inj' := fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab) }
  have hset_eq : ((H.neighborFinset x₀).attach.filter
      fun u ↦ c'.get x₀ u.1 ((H.mem_neighborFinset x₀ u.1).mp u.2) = k) =
      (rest_x.attach.filter fun u ↦
        c.get x₀ u.1 ((H.mem_neighborFinset x₀ u.1).mp
          (Finset.mem_of_mem_erase u.2)) = k).map emb := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map]
    by_cases hwr : w.1 = r
    · have hget_r : c'.get x₀ w.1 ((H.mem_neighborFinset x₀ w.1).mp w.2) = pink := by
        change c' ⟨s(x₀, w.1), _⟩ = pink
        have heq : (⟨s(x₀, w.1), (H.mem_neighborFinset x₀ w.1).mp w.2⟩ : H.edgeSet) = ex :=
          Subtype.ext (by simp [ex, hwr, Sym2.eq_swap])
        rw [heq]; simp [c']
      rw [hget_r]
      refine ⟨fun hp ↦ (hpk hp).elim, ?_⟩
      rintro ⟨a, -, ha⟩
      have ha_val : a.1 = r := (congrArg Subtype.val ha).trans hwr
      exact ((Finset.mem_erase.mp (ha_val ▸ a.2)).1 rfl).elim
    · have hw_rest : w.1 ∈ rest_x := Finset.mem_erase.mpr ⟨hwr, w.2⟩
      rw [hrest_get hw_rest]
      exact ⟨fun hcol ↦ ⟨⟨w.1, hw_rest⟩, hcol, Subtype.ext rfl⟩,
        fun ⟨a, ha_col, ha_eq⟩ ↦ by
          have ha_val : a.1 = w.1 := congrArg Subtype.val ha_eq
          simpa [ha_val] using ha_col⟩
  rw [hset_eq, Finset.card_map]

private lemma exists_edgeFromLists_breaksSmallAuts_of_connected_degree_ge_three
    {W K : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (hconn : H.Connected) {r : W} (hr : 3 ≤ H.degree r)
    {L : H.edgeSet → Set K} (hL : ∀ e : H.edgeSet, (3 : ℕ∞) ≤ (L e).encard) :
    ∃ c : H.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c := by
  classical
  have hr2 : 2 ≤ H.degree r := Nat.le_of_succ_le hr
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀, hexists⟩ :=
    exists_pinned_neighbors_for_rooted_extension H hconn hr2
  let ex : H.edgeSet := ⟨s(r, x₀), hx₀⟩
  let ey : H.edgeSet := ⟨s(r, y₀), hy₀⟩
  have hex_ne_ey : ex ≠ ey := by
    intro heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy₀ h
    · exact hy₀.ne h
  obtain ⟨f_ex, hf_ex⟩ := exists_embedding_fin_of_le_encard (hL ex)
  let pink : K := f_ex 0
  have hpink_mem : pink ∈ L ex := hf_ex 0
  let L' : H.edgeSet → Set K := fun e ↦ L e \ {pink}
  have hL' : ∀ e : H.edgeSet, (2 : ℕ∞) ≤ (L' e).encard := fun e ↦
    two_le_encard_sdiff_singleton_of_three_le (hL e) pink
  obtain ⟨c, hcL', -, hpin⟩ := hexists hL'
  have hc_mem : ∀ e : H.edgeSet, c e ∈ L e := fun e ↦ (edgeFromLists_iff.mp hcL' e).1
  have hc_ne_pink : ∀ e : H.edgeSet, c e ≠ pink := fun e ↦ (edgeFromLists_iff.mp hcL' e).2
  obtain ⟨fb, hfb⟩ := exists_embedding_fin_of_le_encard (hL' ey)
  let b₁ : K := fb 0
  let b₂ : K := fb 1
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ absurd (fb.injective h) (by decide)
  have hb₁_mem : b₁ ∈ L ey := (hfb 0).1
  have hb₁_ne_pink : b₁ ≠ pink := (hfb 0).2
  have hb₂_mem : b₂ ∈ L ey := (hfb 1).1
  have hb₂_ne_pink : b₂ ≠ pink := (hfb 1).2
  let recolor (q : K) : H.EdgeLabeling K := fun e ↦
    if e = ex then pink else if e = ey then q else c e
  have hex_choice : ∃ q : K, q ∈ L ey ∧ q ≠ pink ∧
      incidentColorCount (recolor q) r b₁ ≠ incidentColorCount (recolor q) x₀ b₁ := by
    by_cases h1 : incidentColorCount (recolor b₁) r b₁ ≠ incidentColorCount (recolor b₁) x₀ b₁
    · exact ⟨b₁, hb₁_mem, hb₁_ne_pink, h1⟩
    · push Not at h1
      refine ⟨b₂, hb₂_mem, hb₂_ne_pink, ?_⟩
      have hr_b₁ := incidentColorCount_recolor_two hx₀ hy₀ hxy₀ c pink b₁ b₁ hb₁_ne_pink.symm
      have hr_b₂ := incidentColorCount_recolor_two hx₀ hy₀ hxy₀ c pink b₂ b₁ hb₁_ne_pink.symm
      have hx_b₁ := incidentColorCount_recolor_x₀ hx₀ hy₀ hxy₀ c pink b₁ b₁ hb₁_ne_pink.symm
      have hx_b₂ := incidentColorCount_recolor_x₀ hx₀ hy₀ hxy₀ c pink b₂ b₁ hb₁_ne_pink.symm
      dsimp only at hr_b₁ hr_b₂ hx_b₁ hx_b₂
      simp only [↓reduceIte] at hr_b₁
      simp only [hb₁₂.symm, ↓reduceIte, zero_add] at hr_b₂
      intro h2
      have heq1 : 1 + incidentColorCount (recolor b₂) r b₁ =
          incidentColorCount (recolor b₁) r b₁ := by
        rw [hr_b₁, hr_b₂]
      have heq2 : incidentColorCount (recolor b₂) x₀ b₁ =
          incidentColorCount (recolor b₁) x₀ b₁ := hx_b₂.trans hx_b₁.symm
      omega
  obtain ⟨q, hq_mem, hq_ne_pink, hcount_ne⟩ := hex_choice
  have huniq_pink : ∀ e : H.edgeSet, recolor q e = pink ↔ e = ex := by
    intro e
    rcases eq_or_ne e ex with rfl | hne1
    · simp [recolor]
    · rcases eq_or_ne e ey with rfl | hne2
      · simp [recolor, hne1, hq_ne_pink]
      · simp [recolor, hne1, hne2, hc_ne_pink e]
  refine ⟨recolor q, edgeFromLists_iff.mpr fun e ↦ ?_, breaksSmallAuts_iff.mpr fun φ hsmall ↦ ?_⟩
  · rcases eq_or_ne e ex with rfl | hne1
    · simpa [recolor] using hpink_mem
    · rcases eq_or_ne e ey with rfl | hne2
      · simpa [recolor, hne1] using hq_mem
      · simpa [recolor, hne1, hne2] using hc_mem e
  · rw [edgeBreaks_iff]
    intro hpres
    have hp_eq : recolor q (φ.mapEdgeSet ex) = pink :=
      (edgePreserves_iff.mp hpres ex).trans ((huniq_pink ex).mpr rfl)
    have hmap_ex : φ.mapEdgeSet ex = ex := (huniq_pink (φ.mapEdgeSet ex)).mp hp_eq
    have hsym_ex : s(φ r, φ x₀) = s(r, x₀) := congrArg Subtype.val hmap_ex
    rcases Sym2.eq_iff.mp hsym_ex with ⟨hφr, hφx₀⟩ | ⟨hφr, _⟩
    · have hbreak := hpin (recolor q)
        (fun e hne1 hne2 ↦ by
          dsimp only [recolor, ex, ey]
          simp only [hne1, hne2, ↓reduceIte])
        φ (fixesRoot_iff.mpr hφr) (fixesRoot_iff.mpr hφx₀) hsmall
      exact edgeBreaks_iff.mp hbreak hpres
    · have hcnt := incidentColorCount_map_eq hpres r b₁
      rw [hφr] at hcnt
      exact hcount_ne hcnt.symm

private lemma admitsSmallListDistinguishingEdgeLabeling_three_of_connected
    {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (hconn : H.Connected) (hnotK2 : ¬ IsK2Graph H) :
    AdmitsSmallListDistinguishingEdgeLabeling H 3 := by
  by_cases hdeg2 : ∀ v : W, H.degree v ≤ 2
  · exact admitsSmallListDistinguishingEdgeLabeling_three_of_connected_degree_le_two
      hconn hnotK2 hdeg2
  · push Not at hdeg2
    obtain ⟨r, hr⟩ := hdeg2
    rw [admitsSmallListDistinguishingEdgeLabeling_iff]
    intro K L hL
    exact exists_edgeFromLists_breaksSmallAuts_of_connected_degree_ge_three hconn hr hL

end ConnectedExtension

/-! ### 2. Main $3$-List Edge-Colouring Theorems and $K_2$-Free Characterizations -/

section MainTheorems

/-- Every locally finite simple graph `G` with no $K_2$ connected component admits $3$-list
small-distinguishing edge colourings. -/
theorem admitsSmallListDistinguishingEdgeLabeling_three
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    AdmitsSmallListDistinguishingEdgeLabeling G 3 := by
  rw [admitsSmallListDistinguishingEdgeLabeling_iff]
  intro K L hL
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ cC : C.toSimpleGraph.EdgeLabeling K,
        EdgeFromLists cC (fun e ↦ L (C.toSimpleGraph_hom.mapEdgeSet e)) ∧
        BreaksSmallAuts cC := by
    intro C
    let _ : C.toSimpleGraph.LocallyFinite := locallyFiniteConnectedComponent C
    have hadmC := admitsSmallListDistinguishingEdgeLabeling_three_of_connected
      C.connected_toSimpleGraph (hasNoK2Component_iff.mp hnoK2 C)
    exact hadmC.exists_fromLists (fun e ↦ L (C.toSimpleGraph_hom.mapEdgeSet e))
      (fun e ↦ hL (C.toSimpleGraph_hom.mapEdgeSet e))
  choose cC hcCL hcCBreak using hcomp
  exact ⟨glueEdgeLabeling cC, fromLists_glueEdgeLabeling hcCL,
    breaksSmallAuts_glueEdgeLabeling hcCBreak⟩

/-- For every locally finite simple graph `G` without a $K_2$ connected component, the small list
distinguishing index satisfies $D'_{l,s}(G) \le 3$. -/
theorem smallListDistinguishingIndex_le_three
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    smallListDistinguishingIndex G ≤ 3 :=
  smallListDistinguishingIndex_le_iff.mpr (admitsSmallListDistinguishingEdgeLabeling_three hnoK2)

/-- Universe-polymorphic elimination of the $3$-list small-distinguishing edge-colouring theorem:
for any locally finite simple graph `G` without a $K_2$ component and any assignment of edge lists
`L` of extended cardinality at least $3$ in an arbitrary colour type `K`, there exists an edge
colouring from `L` breaking all small automorphisms of `G`. -/
theorem exists_edgeFromLists_breaksSmallAuts_of_three_lists
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (3 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c :=
  (admitsSmallListDistinguishingEdgeLabeling_three hnoK2).exists_fromLists L hL

/-- Finite-list (`Finset`) specialization of the $3$-list small-distinguishing edge-colouring
theorem for edge lists of exact cardinality $3$. -/
theorem exists_finset_breaksSmallAuts_of_card_three
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G)
    {L : G.edgeSet → Finset K} (hL : ∀ e : G.edgeSet, (L e).card = 3) :
    ∃ c : G.EdgeLabeling K, (∀ e : G.edgeSet, c e ∈ L e) ∧ BreaksSmallAuts c :=
  (admitsSmallListDistinguishingEdgeLabeling_three hnoK2).exists_finset_card_eq L hL

/-- For every locally finite simple graph `G` without a $K_2$ connected component, the non-list
small distinguishing index satisfies $D'_s(G) \le 3$. -/
theorem smallDistinguishingIndex_le_three
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    smallDistinguishingIndex G ≤ 3 :=
  (smallDistinguishingIndex_le_smallListDistinguishingIndex G).trans
    (smallListDistinguishingIndex_le_three hnoK2)

/-- Characterization of $D'_{l,s}(G) \le 3$ on locally finite graphs: a locally finite graph `G`
satisfies `smallListDistinguishingIndex G ≤ 3` if and only if `G` has no $K_2$ connected
component. -/
theorem smallListDistinguishingIndex_le_three_iff_hasNoK2Component
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    smallListDistinguishingIndex G ≤ 3 ↔ HasNoK2Component G := by
  refine ⟨fun hle ↦ ?_, smallListDistinguishingIndex_le_three⟩
  by_contra hnot
  rw [smallListDistinguishingIndex_eq_top_of_not_hasNoK2Component hnot] at hle
  exact absurd hle (by decide)

/-- Characterization of $D'_s(G) \le 3$ on locally finite graphs: a locally finite graph `G`
satisfies `smallDistinguishingIndex G ≤ 3` if and only if `G` has no $K_2$ connected component. -/
theorem smallDistinguishingIndex_le_three_iff_hasNoK2Component
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    smallDistinguishingIndex G ≤ 3 ↔ HasNoK2Component G := by
  refine ⟨fun hle ↦ ?_, smallDistinguishingIndex_le_three⟩
  by_contra hnot
  rw [smallDistinguishingIndex_eq_top_of_not_hasNoK2Component hnot] at hle
  exact absurd hle (by decide)

end MainTheorems

/-! ### 3. Exact Sharpness Evaluations on $K_3$, $K_4$, $K_5$, and $C_5$ -/

section SharpnessEvaluations

/-- Exact evaluation $D'_s(K_3) = 3$. -/
theorem smallDistinguishingIndex_complete_three :
    smallDistinguishingIndex (⊤ : SimpleGraph (Fin 3)) = 3 :=
  le_antisymm (smallDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallDistinguishingIndex_complete_three

/-- Exact evaluation $D'_{l,s}(K_3) = 3$. -/
theorem smallListDistinguishingIndex_complete_three :
    smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 3)) = 3 :=
  le_antisymm (smallListDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallListDistinguishingIndex_complete_three

/-- Exact evaluation $D'_s(K_4) = 3$. -/
theorem smallDistinguishingIndex_complete_four :
    smallDistinguishingIndex (⊤ : SimpleGraph (Fin 4)) = 3 :=
  le_antisymm (smallDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallDistinguishingIndex_complete_four

/-- Exact evaluation $D'_{l,s}(K_4) = 3$. -/
theorem smallListDistinguishingIndex_complete_four :
    smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 4)) = 3 :=
  le_antisymm (smallListDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallListDistinguishingIndex_complete_four

/-- Exact evaluation $D'_s(K_5) = 3$. -/
theorem smallDistinguishingIndex_complete_five :
    smallDistinguishingIndex (⊤ : SimpleGraph (Fin 5)) = 3 :=
  le_antisymm (smallDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallDistinguishingIndex_complete_five

/-- Exact evaluation $D'_{l,s}(K_5) = 3$. -/
theorem smallListDistinguishingIndex_complete_five :
    smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 5)) = 3 :=
  le_antisymm (smallListDistinguishingIndex_le_three (hasNoK2Component_complete_fin (by decide)))
    three_le_smallListDistinguishingIndex_complete_five

/-- Exact evaluation $D'_s(C_5) = 3$. -/
theorem smallDistinguishingIndex_cycleGraph_five :
    smallDistinguishingIndex (SimpleGraph.cycleGraph 5) = 3 :=
  le_antisymm (smallDistinguishingIndex_le_three (hasNoK2Component_cycleGraph (by decide)))
    three_le_smallDistinguishingIndex_cycleGraph_five

/-- Exact evaluation $D'_{l,s}(C_5) = 3$. -/
theorem smallListDistinguishingIndex_cycleGraph_five :
    smallListDistinguishingIndex (SimpleGraph.cycleGraph 5) = 3 :=
  le_antisymm (smallListDistinguishingIndex_le_three (hasNoK2Component_cycleGraph (by decide)))
    three_le_smallListDistinguishingIndex_cycleGraph_five

end SharpnessEvaluations

/-! ### 4. Infinite Locally Finite Unbounded-Degree Witness (`unboundedCliqueSpineGraph`) -/

section UnboundedDegreeWitness

/-- Infinite connected locally finite graph of unbounded vertex degree obtained by attaching a
complete graph $K_{n + 3}$ at each level $n \in \mathbb{N}$ and joining consecutive spine vertices
`⟨n, 0⟩` and `⟨n + 1, 0⟩`. -/
def unboundedCliqueSpineGraph : SimpleGraph (Σ n : ℕ, Fin (n + 3)) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.val ≠ v.2.val) ∨
      (u.2.val = 0 ∧ v.2.val = 0 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨-, hne⟩ | ⟨-, -, hstep⟩
    · exact hne rfl
    · omega⟩

lemma unboundedCliqueSpineGraph_def :
    unboundedCliqueSpineGraph.Adj =
      fun u v : Σ n : ℕ, Fin (n + 3) ↦
        (u.1 = v.1 ∧ u.2.val ≠ v.2.val) ∨
          (u.2.val = 0 ∧ v.2.val = 0 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) := rfl

@[simp, grind =]
theorem unboundedCliqueSpineGraph_adj {u v : Σ n : ℕ, Fin (n + 3)} :
    unboundedCliqueSpineGraph.Adj u v ↔
      (u.1 = v.1 ∧ u.2.val ≠ v.2.val) ∨
        (u.2.val = 0 ∧ v.2.val = 0 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) := Iff.rfl

/-- `unboundedCliqueSpineGraph` is locally finite: every vertex `⟨n, i⟩` has all neighbours inside
the finite set of levels `{n - 1, n, n + 1}`. -/
noncomputable instance instLocallyFiniteUnboundedCliqueSpineGraph :
    unboundedCliqueSpineGraph.LocallyFinite := fun u ↦ by
  classical
  let levels : Finset ℕ := {u.1 - 1, u.1, u.1 + 1}
  let cand : Finset (Σ n : ℕ, Fin (n + 3)) :=
    levels.sigma fun n ↦ Finset.univ
  have hsub : unboundedCliqueSpineGraph.neighborSet u ⊆ (cand : Set (Σ n : ℕ, Fin (n + 3))) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨?_, Finset.mem_univ _⟩
    simp only [levels, Finset.mem_insert, Finset.mem_singleton]
    rcases unboundedCliqueSpineGraph_adj.mp hv with ⟨h1, -⟩ | ⟨-, -, hstep⟩
    · exact Or.inr (Or.inl h1.symm)
    · rcases hstep with h | h <;> omega
  exact @Fintype.ofFinite _ (cand.finite_toSet.subset hsub)

/-- `unboundedCliqueSpineGraph` is connected: every vertex `⟨n, i⟩` reaches `⟨n, 0⟩` in at most one
clique edge and `⟨n, 0⟩` reaches `⟨0, 0⟩` along the spine. -/
theorem connected_unboundedCliqueSpineGraph : unboundedCliqueSpineGraph.Connected := by
  have hspine : ∀ n : ℕ,
      unboundedCliqueSpineGraph.Reachable ⟨0, 0⟩ ⟨n, 0⟩ := by
    intro n
    induction n with
    | zero => exact Reachable.refl _
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      exact unboundedCliqueSpineGraph_adj.mpr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
  have hlevel : ∀ (n : ℕ) (i : Fin (n + 3)),
      unboundedCliqueSpineGraph.Reachable ⟨n, 0⟩ ⟨n, i⟩ := by
    intro n i
    by_cases hi : i = 0
    · rw [hi]
    · refine Adj.reachable (unboundedCliqueSpineGraph_adj.mpr (Or.inl ⟨rfl, ?_⟩))
      exact fun hval ↦ hi (Fin.ext hval.symm)
  refine ⟨fun u v ↦ ?_⟩
  exact (hlevel u.1 u.2).symm.trans ((hspine u.1).symm.trans ((hspine v.1).trans (hlevel v.1 v.2)))

/-- `unboundedCliqueSpineGraph` has no $K_2$ connected component because it is connected and
infinite. -/
theorem hasNoK2Component_unboundedCliqueSpineGraph :
    HasNoK2Component unboundedCliqueSpineGraph := by
  refine HasNoK2Component.of_connected_not_isK2Graph connected_unboundedCliqueSpineGraph ?_
  intro hK2
  obtain ⟨u, v, -, hall⟩ := isK2Graph_iff_exists_two_adj.mp hK2
  let w : Σ n : ℕ, Fin (n + 3) := ⟨u.1 + v.1 + 1, 0⟩
  rcases hall w with hwu | hwv
  · have h1 : w.1 = u.1 := congrArg Sigma.fst hwu
    dsimp only [w] at h1
    omega
  · have h1 : w.1 = v.1 := congrArg Sigma.fst hwv
    dsimp only [w] at h1
    omega

/-- `unboundedCliqueSpineGraph` has unbounded vertex degrees: the vertex `⟨d, 0⟩` has degree at
least `d`. -/
theorem unbounded_degree_unboundedCliqueSpineGraph (d : ℕ) :
    ∃ v : Σ n : ℕ, Fin (n + 3), d ≤ unboundedCliqueSpineGraph.degree v := by
  classical
  let v : Σ n : ℕ, Fin (n + 3) := ⟨d, 0⟩
  refine ⟨v, ?_⟩
  let emb : Fin (d + 2) ↪ Σ n : ℕ, Fin (n + 3) :=
    { toFun := fun j ↦ ⟨d, j.succ⟩
      inj' := fun a b hab ↦ by
        have hval : a.succ.val = b.succ.val :=
          congrArg (fun x : Σ n : ℕ, Fin (n + 3) ↦ x.2.val) hab
        exact Fin.succ_injective _ (Fin.ext hval) }
  have hsub : Finset.univ.map emb ⊆ unboundedCliqueSpineGraph.neighborFinset v := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hw
    rw [unboundedCliqueSpineGraph.mem_neighborFinset, unboundedCliqueSpineGraph_adj]
    refine Or.inl ⟨rfl, ?_⟩
    change (0 : ℕ) ≠ j.val + 1
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
    unboundedCliqueSpineGraph.card_neighborFinset_eq_degree] at hcard
  omega

/-- At every level `n : ℕ`, swapping the non-spine clique vertices `⟨n, 1⟩` and `⟨n, 2⟩` yields a
genuine small automorphism of `unboundedCliqueSpineGraph`. -/
theorem exists_isSmallAut_unboundedCliqueSpineGraph (n : ℕ) :
    ∃ φ : unboundedCliqueSpineGraph ≃g unboundedCliqueSpineGraph,
      IsSmallAut unboundedCliqueSpineGraph φ := by
  classical
  let a : Σ m : ℕ, Fin (m + 3) := ⟨n, ⟨1, by omega⟩⟩
  let b : Σ m : ℕ, Fin (m + 3) := ⟨n, ⟨2, by omega⟩⟩
  let e := Equiv.swap a b
  have hfst : ∀ x : Σ m : ℕ, Fin (m + 3), (e x).1 = x.1 := fun x ↦ by
    by_cases hxa : x = a
    · rw [hxa, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hval_zero : ∀ x : Σ m : ℕ, Fin (m + 3), (e x).2.val = 0 ↔ x.2.val = 0 := fun x ↦ by
    by_cases hxa : x = a
    · rw [hxa, Equiv.swap_apply_left]
      change (2 : ℕ) = 0 ↔ (1 : ℕ) = 0
      omega
    · by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right]
        change (1 : ℕ) = 0 ↔ (2 : ℕ) = 0
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hval_ne : ∀ {x y : Σ m : ℕ, Fin (m + 3)},
      (e x).1 = (e y).1 → ((e x).2.val ≠ (e y).2.val ↔ x.2.val ≠ y.2.val) := by
    intro x y hlvl
    have hlvl' : x.1 = y.1 := (hfst x).symm.trans (hlvl.trans (hfst y))
    have hsigma_eq_iff : ∀ {p q : Σ m : ℕ, Fin (m + 3)}, p.1 = q.1 →
        (p = q ↔ p.2.val = q.2.val) := by
      rintro ⟨m₁, i₁⟩ ⟨m₂, i₂⟩ hm
      dsimp only at hm
      subst hm
      simp [Fin.ext_iff]
    rw [ne_eq, ← hsigma_eq_iff hlvl, e.injective.eq_iff, hsigma_eq_iff hlvl', ← ne_eq]
  let φ : unboundedCliqueSpineGraph ≃g unboundedCliqueSpineGraph :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change unboundedCliqueSpineGraph.Adj (e x) (e y) ↔ unboundedCliqueSpineGraph.Adj x y
        rw [unboundedCliqueSpineGraph_adj, unboundedCliqueSpineGraph_adj]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨(hfst x).symm.trans (h1.trans (hfst y)), (hval_ne h1).mp h2⟩
          · rw [hfst x, hfst y] at h3
            exact Or.inr ⟨(hval_zero x).mp h1, (hval_zero y).mp h2, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · have he1 : (e x).1 = (e y).1 := (hfst x).trans (h1.trans (hfst y).symm)
            exact Or.inl ⟨he1, (hval_ne he1).mpr h2⟩
          · rw [← hfst x, ← hfst y] at h3
            exact Or.inr ⟨(hval_zero x).mpr h1, (hval_zero y).mpr h2, h3⟩ }
  refine ⟨φ, isSmallAut_iff.mpr ⟨a, ?_⟩⟩
  change unboundedCliqueSpineGraph.Adj a (e a)
  rw [Equiv.swap_apply_left, unboundedCliqueSpineGraph_adj]
  refine Or.inl ⟨rfl, ?_⟩
  change (1 : ℕ) ≠ 2
  omega

/-- Specialization of `smallListDistinguishingIndex_le_three` to the infinite connected
unbounded-degree witness `unboundedCliqueSpineGraph`. -/
theorem smallListDistinguishingIndex_unboundedCliqueSpineGraph_le_three :
    smallListDistinguishingIndex unboundedCliqueSpineGraph ≤ 3 :=
  smallListDistinguishingIndex_le_three hasNoK2Component_unboundedCliqueSpineGraph

end UnboundedDegreeWitness

end Papers.arxiv_2306_12178
