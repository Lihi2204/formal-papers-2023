module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Defs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# $S$-Perfection and Imperfection of Paths and Cycles

Formalization of the path and cycle lemmas (`\ref{path}`, `\ref{lemma2.2}`, `\ref{forbidden}`)
in Section 2 of G. Ravindra, Sanghita Ghosh, and Abraham V. M.,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`).

## Main declarations

- **Paths and disjoint unions of paths (`\ref{path}`)**: `dominationNumber_pathGraph`,
  `sIndepNumber_pathGraph`, `isSPerfect_pathGraph`, `isStarPerfect_pathGraph`,
  `isStarPerfect_sum_pathGraph`, `isStarPerfect_sigmaGraph_pathGraph`.
- **Divisible cycles (`\ref{lemma2.2}`)**: `dominationNumber_cycleGraph_three_mul`,
  `sIndepNumber_cycleGraph_three_mul`, `isSPerfect_cycleGraph_three_mul_pos`,
  `isSPerfect_cycleGraph_three_mul`.
- **Forbidden minimal $S$-imperfect cycles (`\ref{forbidden}`)**:
  `sIndepNumber_cycleGraph_three_mul_add_one`, `dominationNumber_cycleGraph_three_mul_add_one`,
  `isMinimalSImperfect_cycleGraph_three_mul_add_one`,
  `sIndepNumber_cycleGraph_three_mul_add_two`, `dominationNumber_cycleGraph_three_mul_add_two`,
  `isMinimalSImperfect_cycleGraph_three_mul_add_two`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 2: `path`
(lines 137–143), `lemma2.2` (lines 145–147), and `forbidden` (lines 149–151).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Paths and Disjoint Unions of Paths -/

section Paths

private lemma cliqueFree_pathGraph_three (k : ℕ) : (pathGraph k).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := pathGraph_adj.mp (hs.isClique (by simp) (by simp) hab)
  have h2 := pathGraph_adj.mp (hs.isClique (by simp) (by simp) hac)
  have h3 := pathGraph_adj.mp (hs.isClique (by simp) (by simp) hbc)
  omega

private lemma cliqueFree_sum_three {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (G ⊕g H).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := hs.isClique (by simp) (by simp) hab
  have h2 := hs.isClique (by simp) (by simp) hac
  have h3 := hs.isClique (by simp) (by simp) hbc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact hG {a, b, c} (is3Clique_triple_iff.mpr ⟨sum_adj_inl.mp h1, sum_adj_inl.mp h2,
      sum_adj_inl.mp h3⟩)
  · simp at h2
  · simp at h1
  · simp at h1
  · simp at h1
  · simp at h1
  · simp at h2
  · exact hH {a, b, c} (is3Clique_triple_iff.mpr ⟨sum_adj_inr.mp h1, sum_adj_inr.mp h2,
      sum_adj_inr.mp h3⟩)

private lemma cliqueFree_sigmaGraph_three {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} (hG : ∀ i, (G i).CliqueFree 3) : (sigmaGraph G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨⟨i, a⟩, ⟨j, b⟩, ⟨k, c⟩, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := hs.isClique (by simp) (by simp) hab
  have h2 := hs.isClique (by simp) (by simp) hac
  have h3 := hs.isClique (by simp) (by simp) hbc
  obtain ⟨hij, h1'⟩ := (sigmaGraph_adj_mk G a b).mp h1
  obtain ⟨hik, h2'⟩ := (sigmaGraph_adj_mk G a c).mp h2
  subst hij hik
  obtain ⟨_, h3'⟩ := (sigmaGraph_adj_mk G b c).mp h3
  exact hG i {a, b, c} (is3Clique_triple_iff.mpr ⟨h1', h2', h3'⟩)

private lemma pathGraph_closedNeighbor_bounds {k : ℕ} {x z : Fin k}
    (hz : z ∈ (pathGraph k).closedNeighborSet x) :
    x.val ≤ z.val + 1 ∧ z.val ≤ x.val + 1 := by
  rw [mem_closedNeighborSet, pathGraph_adj] at hz
  rcases hz with rfl | h | h <;> omega

private lemma strideThreeEmb_inj {m n : ℕ} (hmn : 3 * m ≤ n + 2) :
    Function.Injective (fun j : Fin m ↦ (⟨3 * j.val, by have := j.isLt; omega⟩ : Fin n)) :=
  fun _ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide) (congrArg Fin.val h))

private lemma sIndepNumber_dominationNumber_pathGraph_aux (k : ℕ) :
    (pathGraph k).dominationNumber = (k + 2) / 3 ∧
      sIndepNumber (pathGraph k) = (k + 2) / 3 := by
  let q := (k + 2) / 3
  let emb : Fin q ↪ Fin k :=
    ⟨fun j ↦ ⟨3 * j.val, by have := j.isLt; omega⟩, strideThreeEmb_inj (by omega)⟩
  let T : Finset (Fin k) := (Finset.univ : Finset (Fin q)).map emb
  have hT_card : T.card = q := by simp [T]
  have hT_ind : IsSIndepSet (pathGraph k) (T : Set (Fin k)) := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hab : a.val ≠ b.val := fun h ↦ hxy (congrArg emb (Fin.ext h))
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hx := pathGraph_closedNeighbor_bounds hzx
    have hy := pathGraph_closedNeighbor_bounds hzy
    change 3 * a.val ≤ z.val + 1 ∧ z.val ≤ 3 * a.val + 1 at hx
    change 3 * b.val ≤ z.val + 1 ∧ z.val ≤ 3 * b.val + 1 at hy
    omega
  let D : Finset (Fin k) := (Finset.univ : Finset (Fin q)).image
    fun j ↦ ⟨min (k - 1) (3 * j.val + 1), by have := j.isLt; omega⟩
  have hD_card : D.card ≤ q := Finset.card_image_le.trans_eq (Finset.card_fin q)
  have hD_dom : (pathGraph k).IsDominatingSet (D : Set (Fin k)) := by
    intro u hu
    have hk : 1 ≤ k := Nat.succ_le_of_lt u.pos
    let j : Fin q := ⟨u.val / 3, by have := u.isLt; omega⟩
    let d : Fin k := ⟨min (k - 1) (3 * j.val + 1), by have := j.isLt; omega⟩
    have hdD : d ∈ D := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hud_ne : u.val ≠ d.val := fun h ↦ hu (Fin.ext h ▸ hdD)
    refine ⟨d, hdD, pathGraph_adj.mpr ?_⟩
    have hu_lt := u.isLt
    change u.val + 1 = min (k - 1) (3 * (u.val / 3) + 1) ∨
      min (k - 1) (3 * (u.val / 3) + 1) + 1 = u.val
    dsimp only [d, j] at hud_ne
    omega
  have hle_ind : q ≤ sIndepNumber (pathGraph k) :=
    hT_card ▸ card_le_sIndepNumber_of_isSIndepSet hT_ind
  have hle_dom : (pathGraph k).dominationNumber ≤ q :=
    ((pathGraph k).dominationNumber_le_of_isDominatingSet hD_dom).trans hD_card
  have hsand := sIndepNumber_le_dominationNumber (pathGraph k)
  exact ⟨by omega, by omega⟩

/-- The domination number of the path graph $P_k$ is
$\lceil k/3 \rceil = \lfloor (k + 2)/3 \rfloor$. -/
theorem dominationNumber_pathGraph (k : ℕ) : (pathGraph k).dominationNumber = (k + 2) / 3 :=
  (sIndepNumber_dominationNumber_pathGraph_aux k).1

/-- The $S$-independence number of the path graph $P_k$ is $\lceil k/3 \rceil$. -/
theorem sIndepNumber_pathGraph (k : ℕ) : sIndepNumber (pathGraph k) = (k + 2) / 3 :=
  (sIndepNumber_dominationNumber_pathGraph_aux k).2

private lemma degree_le_two_pathGraph (k : ℕ) (v : Fin k) : (pathGraph k).degree v ≤ 2 := by
  let S : Finset (Fin k) :=
    {⟨v.val - 1, by omega⟩, ⟨min (k - 1) (v.val + 1), by have := v.isLt; omega⟩}
  have hsub : (pathGraph k).neighborFinset v ⊆ S := by
    intro w hw
    rw [mem_neighborFinset, pathGraph_adj] at hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases hw with h | h
    · right; have := w.isLt; omega
    · left; omega
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Every path graph $P_k$ is $S$-perfect. -/
theorem isSPerfect_pathGraph (k : ℕ) : IsSPerfect (pathGraph k) := by
  classical
  intro S
  let H := (pathGraph k).induce (S : Set (Fin k))
  have hH_acyc : H.IsAcyclic :=
    (isAcyclic_pathGraph k).comap (Embedding.induce (G := pathGraph k) (S : Set (Fin k))).toHom
      (Embedding.induce (G := pathGraph k) (S : Set (Fin k))).injective
  rw [H.dominationNumber_eq_sum_connectedComponents, sIndepNumber_eq_sum_connectedComponents H]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have htree : c.toSimpleGraph.IsTree := hH_acyc.isTree_connectedComponent c
  let f : Copy c.toSimpleGraph (pathGraph k) :=
    (Embedding.induce (G := pathGraph k) (S : Set (Fin k))).toCopy.comp
      (c.toSimpleGraph_hom.toCopy Subtype.val_injective)
  have hdeg : ∀ x : c.supp, c.toSimpleGraph.degree x ≤ 2 := fun x ↦
    (f.degree_le x).trans (degree_le_two_pathGraph k (f x))
  obtain ⟨iso⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg
  let isoC : H.induce c.supp ≃g c.toSimpleGraph := ⟨Equiv.refl _, Iff.rfl⟩
  rw [isoC.dominationNumber_eq, iso_sIndepNumber_eq isoC, iso.dominationNumber_eq,
    iso_sIndepNumber_eq iso, dominationNumber_pathGraph, sIndepNumber_pathGraph]

/-- Every path graph $P_k$ is star-perfect. -/
theorem isStarPerfect_pathGraph (k : ℕ) : IsStarPerfect (pathGraph k) :=
  (isStarPerfect_iff_isSPerfect_of_cliqueFree_three (cliqueFree_pathGraph_three k)).mpr
    (isSPerfect_pathGraph k)

/-- The disjoint union of two path graphs $P_{k_1} \oplus P_{k_2}$ is star-perfect. -/
theorem isStarPerfect_sum_pathGraph (k₁ k₂ : ℕ) :
    IsStarPerfect (pathGraph k₁ ⊕g pathGraph k₂) :=
  (isStarPerfect_iff_isSPerfect_of_cliqueFree_three
    (cliqueFree_sum_three (cliqueFree_pathGraph_three k₁) (cliqueFree_pathGraph_three k₂))).mpr
    (isSPerfect_sum_iff.mpr ⟨isSPerfect_pathGraph k₁, isSPerfect_pathGraph k₂⟩)

/-- Any indexed disjoint union of path graphs $\bigsqcup_i P_{n_i}$ is star-perfect. -/
theorem isStarPerfect_sigmaGraph_pathGraph {ι : Type*} (n : ι → ℕ) :
    IsStarPerfect (sigmaGraph fun i ↦ pathGraph (n i)) :=
  (isStarPerfect_iff_isSPerfect_of_cliqueFree_three
    (cliqueFree_sigmaGraph_three fun i ↦ cliqueFree_pathGraph_three (n i))).mpr
    ((isSPerfect_sigmaGraph_iff fun i ↦ pathGraph (n i)).mpr fun i ↦ isSPerfect_pathGraph (n i))

end Paths

/-! ### 2. Cycles of Length $3k$, $3k+1$, and $3k+2$ -/

section Cycles

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have hsub {a b : Fin n} :
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    rcases le_or_gt b a with hle | hlt
    · rw [Fin.sub_val_of_le hle]; have := Fin.le_def.mp hle; omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt]; have := Fin.lt_def.mp hlt; have := b.isLt; omega
  rw [cycleGraph_adj', hsub, hsub]
  tauto

private lemma cycleGraph_closedNeighbor_val {n : ℕ} (hn : 2 ≤ n) {x z : Fin n}
    (hz : z ∈ (cycleGraph n).closedNeighborSet x) :
    z.val = x.val ∨ x.val + 1 = z.val ∨ z.val + 1 = x.val ∨
    (x.val = 0 ∧ z.val = n - 1) ∨ (z.val = 0 ∧ x.val = n - 1) := by
  rw [mem_closedNeighborSet, cycleGraph_adj_val_iff hn] at hz
  rcases hz with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h

private def cycleGraphDeleteVertexIso (n : ℕ) (hn : 2 ≤ n) (x : Fin n) :
    (cycleGraph n).deleteVertex x ≃g pathGraph (n - 1) :=
  have hpos : ∀ y : {v : Fin n // v ≠ x}, 0 < (y.1 - x).val := fun y ↦
    Nat.pos_of_ne_zero fun h ↦ y.2 <| by
      rcases le_or_gt x y.1 with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := x.isLt; omega
  let toPath (y : {v : Fin n // v ≠ x}) : Fin (n - 1) :=
    ⟨(y.1 - x).val - 1, by have := hpos y; have := (y.1 - x).isLt; omega⟩
  let ofPath (j : Fin (n - 1)) : {v : Fin n // v ≠ x} :=
    ⟨⟨(x.val + j.val + 1) % n, Nat.mod_lt _ (by omega)⟩, fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      by_cases hlt : x.val + j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hlt2 : x.val + j.val + 1 - n < n := by have := x.isLt; have := j.isLt; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv
        have := j.isLt; omega⟩
  { toEquiv :=
      { toFun := toPath
        invFun := ofPath
        left_inv := fun y ↦ Subtype.ext <| Fin.ext <| by
          dsimp [toPath, ofPath]
          have hp := hpos y
          rcases le_or_gt x y.1 with hle | hlt
          · rw [Fin.sub_val_of_le hle] at hp ⊢
            have hy_lt := y.1.isLt; have hle' := Fin.le_def.mp hle
            rw [show x.val + (y.1.val - x.val - 1) + 1 = y.1.val by omega, Nat.mod_eq_of_lt hy_lt]
          · rw [Fin.coe_sub_iff_lt.mpr hlt] at hp ⊢
            have hy_lt := y.1.isLt; have hlt' := Fin.lt_def.mp hlt
            rw [show x.val + (n + y.1.val - x.val - 1) + 1 = n + y.1.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hy_lt]
        right_inv := fun j ↦ Fin.ext <| by
          dsimp [toPath, ofPath]
          have hj_lt := j.isLt; have hx_lt := x.isLt
          let z : Fin n := ⟨(x.val + j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          change (z - x).val - 1 = j.val
          by_cases hlt : x.val + j.val + 1 < n
          · have hz_val : z.val = x.val + j.val + 1 := Nat.mod_eq_of_lt hlt
            have hle : x ≤ z := Fin.le_def.mpr (by omega)
            rw [Fin.sub_val_of_le hle, hz_val]; omega
          · have hz_val : z.val = x.val + j.val + 1 - n := by
              rw [show z.val = (x.val + j.val + 1) % n from rfl,
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hlt_zx : z < x := Fin.lt_def.mpr (by omega)
            rw [Fin.coe_sub_iff_lt.mpr hlt_zx, hz_val]; omega }
    map_rel_iff' := fun {y₁ y₂} ↦ by
      have hstep : ∀ a b : {v : Fin n // v ≠ x},
          (a.1 - b.1).val = 1 ↔ (b.1 - x).val + 1 = (a.1 - x).val := fun a b ↦ by
        have ha := hpos a; have hb := hpos b
        have hax_lt := a.1.isLt; have hbx_lt := b.1.isLt; have hx_lt := x.isLt
        rcases le_or_gt x a.1 with hxa | hxa <;> rcases le_or_gt x b.1 with hxb | hxb <;>
          rcases le_or_gt b.1 a.1 with hba | hba
        · rw [Fin.sub_val_of_le hba, Fin.sub_val_of_le hxb, Fin.sub_val_of_le hxa]
          have := Fin.le_def.mp hba; have := Fin.le_def.mp hxb; have := Fin.le_def.mp hxa; omega
        · rw [Fin.coe_sub_iff_lt.mpr hba, Fin.sub_val_of_le hxb, Fin.sub_val_of_le hxa]
          have := Fin.lt_def.mp hba; have := Fin.le_def.mp hxb; have := Fin.le_def.mp hxa
          rw [Fin.sub_val_of_le hxa] at ha; omega
        · rw [Fin.sub_val_of_le hba, Fin.coe_sub_iff_lt.mpr hxb, Fin.sub_val_of_le hxa]
          have := Fin.le_def.mp hxa; have := Fin.lt_def.mp hxb; have := Fin.le_def.mp hba
          rw [Fin.sub_val_of_le hxa] at ha; omega
        · rw [Fin.coe_sub_iff_lt.mpr hba, Fin.coe_sub_iff_lt.mpr hxb, Fin.sub_val_of_le hxa]
          have := Fin.lt_def.mp hba; have := Fin.lt_def.mp hxb; have := Fin.le_def.mp hxa
          rw [Fin.sub_val_of_le hxa] at ha; omega
        · rw [Fin.sub_val_of_le hba, Fin.sub_val_of_le hxb, Fin.coe_sub_iff_lt.mpr hxa]
          have := Fin.le_def.mp hba; have := Fin.le_def.mp hxb; have := Fin.lt_def.mp hxa; omega
        · rw [Fin.coe_sub_iff_lt.mpr hba, Fin.sub_val_of_le hxb, Fin.coe_sub_iff_lt.mpr hxa]
          have := Fin.lt_def.mp hba; have := Fin.le_def.mp hxb; have := Fin.lt_def.mp hxa; omega
        · rw [Fin.sub_val_of_le hba, Fin.coe_sub_iff_lt.mpr hxb, Fin.coe_sub_iff_lt.mpr hxa]
          have := Fin.le_def.mp hba; have := Fin.lt_def.mp hxb; have := Fin.lt_def.mp hxa; omega
        · rw [Fin.coe_sub_iff_lt.mpr hba, Fin.coe_sub_iff_lt.mpr hxb, Fin.coe_sub_iff_lt.mpr hxa]
          have := Fin.lt_def.mp hba; have := Fin.lt_def.mp hxb; have := Fin.lt_def.mp hxa; omega
      simp only [Equiv.coe_fn_mk, toPath, pathGraph_adj, deleteVertex_adj, cycleGraph_adj',
        hstep y₁ y₂, hstep y₂ y₁]
      have := hpos y₁; have := hpos y₂
      omega }

private lemma isSIndepSet_three_mul_stride {n k : ℕ} (hn : 3 * k ≤ n) (hk2 : 2 ≤ 3 * k → 3 ≤ n) :
    IsSIndepSet (cycleGraph n)
      (((Finset.univ : Finset (Fin k)).map
        ⟨fun j ↦ ⟨3 * j.val, by have := j.isLt; omega⟩, strideThreeEmb_inj (by omega)⟩ :
        Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : a.val ≠ b.val := fun h ↦ hxy (congrArg _ (Fin.ext h))
  have hk2' : 2 ≤ k := by have := a.isLt; have := b.isLt; omega
  have hn3 : 3 ≤ n := hk2 (by omega)
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hx := cycleGraph_closedNeighbor_val (by omega) hzx
  have hy := cycleGraph_closedNeighbor_val (by omega) hzy
  change z.val = 3 * a.val ∨ 3 * a.val + 1 = z.val ∨ z.val + 1 = 3 * a.val ∨
    (3 * a.val = 0 ∧ z.val = n - 1) ∨ (z.val = 0 ∧ 3 * a.val = n - 1) at hx
  change z.val = 3 * b.val ∨ 3 * b.val + 1 = z.val ∨ z.val + 1 = 3 * b.val ∨
    (3 * b.val = 0 ∧ z.val = n - 1) ∨ (z.val = 0 ∧ 3 * b.val = n - 1) at hy
  have := a.isLt; have := b.isLt
  omega

private lemma sIndepNumber_dominationNumber_cycleGraph_three_mul_aux (k : ℕ) :
    (cycleGraph (3 * k)).dominationNumber = k ∧ sIndepNumber (cycleGraph (3 * k)) = k := by
  rcases k with _ | k
  · simp
  · let m := k + 1
    let emb : Fin m ↪ Fin (3 * m) :=
      ⟨fun j ↦ ⟨3 * j.val, by have := j.isLt; omega⟩, strideThreeEmb_inj (by omega)⟩
    let T : Finset (Fin (3 * m)) := (Finset.univ : Finset (Fin m)).map emb
    have hT_card : T.card = m := by simp [T]
    have hT_ind : IsSIndepSet (cycleGraph (3 * m)) (T : Set (Fin (3 * m))) :=
      isSIndepSet_three_mul_stride le_rfl (fun _ ↦ by omega)
    have hT_dom : (cycleGraph (3 * m)).IsDominatingSet (T : Set (Fin (3 * m))) := fun u hu ↦ by
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hu_lt := u.isLt
      have hmod : u.val % 3 ≠ 0 := fun h0 ↦ hu <| by
        simp only [T, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨⟨u.val / 3, by omega⟩, Fin.ext (by change 3 * (u.val / 3) = u.val; omega)⟩
      rcases Nat.mod_lt u.val (by omega : 0 < 3) with hlt3
      rcases (by omega : u.val % 3 = 1 ∨ u.val % 3 = 2) with h1 | h2
      · let v : Fin (3 * m) := ⟨u.val - 1, by omega⟩
        have hvT : v ∈ T := Finset.mem_map.mpr ⟨⟨u.val / 3, by omega⟩, Finset.mem_univ _,
          Fin.ext (by change 3 * (u.val / 3) = u.val - 1; omega)⟩
        exact ⟨v, hvT,
          (cycleGraph_adj_val_iff (by omega)).mpr (Or.inr (Or.inl (by dsimp [v]; omega)))⟩
      · by_cases hlast : u.val + 1 < 3 * m
        · let v : Fin (3 * m) := ⟨u.val + 1, hlast⟩
          have hvT : v ∈ T := Finset.mem_map.mpr ⟨⟨u.val / 3 + 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by change 3 * (u.val / 3 + 1) = u.val + 1; omega)⟩
          exact ⟨v, hvT, (cycleGraph_adj_val_iff (by omega)).mpr (Or.inl rfl)⟩
        · let v : Fin (3 * m) := ⟨0, by omega⟩
          have hvT : v ∈ T := Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          exact ⟨v, hvT,
            (cycleGraph_adj_val_iff (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))⟩
    have hle_ind : m ≤ sIndepNumber (cycleGraph (3 * m)) :=
      (le_of_eq hT_card.symm).trans (card_le_sIndepNumber_of_isSIndepSet hT_ind)
    have hle_dom : (cycleGraph (3 * m)).dominationNumber ≤ m :=
      ((cycleGraph (3 * m)).dominationNumber_le_of_isDominatingSet hT_dom).trans (le_of_eq hT_card)
    have := sIndepNumber_le_dominationNumber (cycleGraph (3 * m))
    change (cycleGraph (3 * m)).dominationNumber = m ∧ sIndepNumber (cycleGraph (3 * m)) = m; omega

/-- The domination number of the cycle graph $C_{3k}$ is $k$. -/
theorem dominationNumber_cycleGraph_three_mul (k : ℕ) :
    (cycleGraph (3 * k)).dominationNumber = k :=
  (sIndepNumber_dominationNumber_cycleGraph_three_mul_aux k).1

/-- The $S$-independence number of the cycle graph $C_{3k}$ is $k$. -/
theorem sIndepNumber_cycleGraph_three_mul (k : ℕ) :
    sIndepNumber (cycleGraph (3 * k)) = k :=
  (sIndepNumber_dominationNumber_cycleGraph_three_mul_aux k).2

/-- Every cycle graph $C_{3k}$ with $k \ge 1$ is $S$-perfect. -/
theorem isSPerfect_cycleGraph_three_mul_pos {k : ℕ} (hk : 1 ≤ k) :
    IsSPerfect (cycleGraph (3 * k)) := fun S ↦ by
  by_cases hS : S = Finset.univ
  · subst hS
    have hiso : (cycleGraph (3 * k)).induce (Finset.univ : Finset (Fin (3 * k))) ≃g
        cycleGraph (3 * k) := by rw [Finset.coe_univ]; exact (cycleGraph (3 * k)).induceUnivIso
    rw [hiso.dominationNumber_eq, iso_sIndepNumber_eq hiso,
      dominationNumber_cycleGraph_three_mul, sIndepNumber_cycleGraph_three_mul]
  · obtain ⟨x, hx⟩ : ∃ x : Fin (3 * k), x ∉ S := by
      by_contra! hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)
    have hdel : IsSPerfect ((cycleGraph (3 * k)).deleteVertex x) :=
      (iso_isSPerfect_iff (cycleGraphDeleteVertexIso (3 * k) (by omega) x)).mpr
        (isSPerfect_pathGraph (3 * k - 1))
    let f : (cycleGraph (3 * k)).induce (S : Set (Fin (3 * k))) ↪g
        (cycleGraph (3 * k)).deleteVertex x :=
      ⟨⟨fun y ↦ ⟨y.1, fun h ↦ hx (h ▸ y.2)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
    exact (hdel.of_embedding f).dominationNumber_eq_sIndepNumber

/-- Every cycle graph $C_{3k}$ is $S$-perfect. -/
theorem isSPerfect_cycleGraph_three_mul (k : ℕ) : IsSPerfect (cycleGraph (3 * k)) := by
  rcases k with _ | k
  · exact isSPerfect_of_card_le_three (by simp)
  · exact isSPerfect_cycleGraph_three_mul_pos (Nat.succ_le_succ (Nat.zero_le k))

private lemma card_closedNeighborFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).closedNeighborFinset v).card = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (notMem_neighborFinset_self _ v),
    card_neighborFinset_eq_degree, cycleGraph_degree_three_le]

private lemma three_mul_card_le_of_isSIndepSet_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {T : Finset (Fin n)} (hT : IsSIndepSet (cycleGraph n) (T : Set (Fin n))) :
    3 * T.card ≤ n := by
  have hdisj : Set.Pairwise (T : Set (Fin n))
      (fun x y ↦ Disjoint ((cycleGraph n).closedNeighborFinset x)
        ((cycleGraph n).closedNeighborFinset y)) := fun x hx y hy hxy ↦ Finset.disjoint_coe.mp <| by
    rw [coe_closedNeighborFinset, coe_closedNeighborFinset]
    exact (isSIndepSet_iff _ _).mp hT hx hy hxy
  have hcard : (T.biUnion (cycleGraph n).closedNeighborFinset).card = 3 * T.card := by
    rw [Finset.card_biUnion hdisj]; simp [card_closedNeighborFinset_cycleGraph hn, mul_comm]
  have hle := Finset.card_le_univ (T.biUnion (cycleGraph n).closedNeighborFinset)
  rw [Fintype.card_fin] at hle; omega

private lemma le_three_mul_card_of_isDominatingSet_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {D : Finset (Fin n)} (hD : (cycleGraph n).IsDominatingSet (D : Set (Fin n))) :
    n ≤ 3 * D.card := by
  have huniv : D.biUnion (cycleGraph n).closedNeighborFinset = Finset.univ := by
    rw [← finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact (isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ _ _).mp hD
  have hcard := Finset.card_biUnion_le (s := D) (t := (cycleGraph n).closedNeighborFinset)
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  have hsum : ∑ d ∈ D, ((cycleGraph n).closedNeighborFinset d).card = 3 * D.card := by
    simp [card_closedNeighborFinset_cycleGraph hn, mul_comm]
  omega

private lemma cycleGraph_three_mul_add_numbers {n k : ℕ} (hk : 1 ≤ k)
    (hn1 : 3 * k + 1 ≤ n) (hn2 : n ≤ 3 * k + 2) :
    sIndepNumber (cycleGraph n) = k ∧ (cycleGraph n).dominationNumber = k + 1 := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun j ↦ ⟨3 * j.val, by have := j.isLt; omega⟩, strideThreeEmb_inj (by omega)⟩
  let T : Finset (Fin n) := (Finset.univ : Finset (Fin k)).map emb
  have hT_card : T.card = k := by simp [T]
  have hT_ind : IsSIndepSet (cycleGraph n) (T : Set (Fin n)) :=
    isSIndepSet_three_mul_stride (by omega) (fun _ ↦ by omega)
  have hs_ge : k ≤ sIndepNumber (cycleGraph n) :=
    hT_card ▸ card_le_sIndepNumber_of_isSIndepSet hT_ind
  have hs_le : sIndepNumber (cycleGraph n) ≤ k := by
    obtain ⟨T', hT', hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (cycleGraph n)
    have := three_mul_card_le_of_isSIndepSet_cycleGraph (by omega) hT'; omega
  let D : Finset (Fin n) := (Finset.univ : Finset (Fin (k + 1))).image
    fun j ↦ ⟨3 * j.val, by have := j.isLt; omega⟩
  have hD_card : D.card ≤ k + 1 := Finset.card_image_le.trans_eq (Finset.card_fin (k + 1))
  have hD_dom : (cycleGraph n).IsDominatingSet (D : Set (Fin n)) := fun u hu ↦ by
    have hu_lt := u.isLt
    have hmod : u.val % 3 ≠ 0 := fun h0 ↦ hu <| Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨⟨u.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    rcases Nat.mod_lt u.val (by omega : 0 < 3) with hlt3
    rcases (by omega : u.val % 3 = 1 ∨ u.val % 3 = 2) with h1 | h2
    · let v : Fin n := ⟨u.val - 1, by omega⟩
      have hvD : v ∈ D := Finset.mem_image.mpr
        ⟨⟨u.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [v]; omega)⟩
      exact ⟨v, hvD,
        (cycleGraph_adj_val_iff (by omega)).mpr (Or.inr (Or.inl (by dsimp [v]; omega)))⟩
    · let v : Fin n := ⟨u.val + 1, by omega⟩
      have hvD : v ∈ D := Finset.mem_image.mpr
        ⟨⟨u.val / 3 + 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [v]; omega)⟩
      exact ⟨v, hvD, (cycleGraph_adj_val_iff (by omega)).mpr (Or.inl rfl)⟩
  have hd_le : (cycleGraph n).dominationNumber ≤ k + 1 :=
    ((cycleGraph n).dominationNumber_le_of_isDominatingSet hD_dom).trans hD_card
  have hd_ge : k + 1 ≤ (cycleGraph n).dominationNumber := by
    obtain ⟨D', hD', hcard⟩ := (cycleGraph n).exists_isDominatingSet_card_eq_dominationNumber
    have := le_three_mul_card_of_isDominatingSet_cycleGraph (by omega) hD'; omega
  exact ⟨by omega, by omega⟩

/-- The $S$-independence number of $C_{3k+1}$ ($k \ge 1$) is $k$. -/
theorem sIndepNumber_cycleGraph_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    sIndepNumber (cycleGraph (3 * k + 1)) = k :=
  (cycleGraph_three_mul_add_numbers hk le_rfl (by omega)).1

/-- The domination number of $C_{3k+1}$ ($k \ge 1$) is $k + 1$. -/
theorem dominationNumber_cycleGraph_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (3 * k + 1)).dominationNumber = k + 1 :=
  (cycleGraph_three_mul_add_numbers hk le_rfl (by omega)).2

/-- Every cycle graph $C_{3k+1}$ ($k \ge 1$) is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_cycleGraph_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    IsMinimalSImperfect (cycleGraph (3 * k + 1)) :=
  (isMinimalSImperfect_iff _).mpr ⟨by
    rw [dominationNumber_cycleGraph_three_mul_add_one hk,
      sIndepNumber_cycleGraph_three_mul_add_one hk]; omega, fun v ↦
    (iso_isSPerfect_iff (cycleGraphDeleteVertexIso (3 * k + 1) (by omega) v)).mpr
      (isSPerfect_pathGraph (3 * k))⟩

/-- The $S$-independence number of $C_{3k+2}$ ($k \ge 1$) is $k$. -/
theorem sIndepNumber_cycleGraph_three_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    sIndepNumber (cycleGraph (3 * k + 2)) = k :=
  (cycleGraph_three_mul_add_numbers hk (by omega) le_rfl).1

/-- The domination number of $C_{3k+2}$ ($k \ge 1$) is $k + 1$. -/
theorem dominationNumber_cycleGraph_three_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (3 * k + 2)).dominationNumber = k + 1 :=
  (cycleGraph_three_mul_add_numbers hk (by omega) le_rfl).2

/-- Every cycle graph $C_{3k+2}$ ($k \ge 1$) is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_cycleGraph_three_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    IsMinimalSImperfect (cycleGraph (3 * k + 2)) :=
  (isMinimalSImperfect_iff _).mpr ⟨by
    rw [dominationNumber_cycleGraph_three_mul_add_two hk,
      sIndepNumber_cycleGraph_three_mul_add_two hk]; omega, fun v ↦
    (iso_isSPerfect_iff (cycleGraphDeleteVertexIso (3 * k + 2) (by omega) v)).mpr
      (isSPerfect_pathGraph (3 * k + 1))⟩

end Cycles

end Papers.arxiv_2305_03540
