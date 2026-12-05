module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v2, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06338.MatrixInvertibility

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Invertibility of the Eccentricity Matrix of Cartesian Products of Trees (Section 5B)

This module completes **Section 5** (*Invertibility of eccentricity matrix of the Cartesian
product of trees*, `Verson2.tex:2194-2268`) of Anita Arora and
Rajiv Mishra, *Eccentric graph of trees and their Cartesian products* (`arXiv:2309.06338v2`):

1. **Necessary and sufficient criterion for invertibility of `ℰ(T₁ □ ⋯ □ T_k)`** (**Theorem 6**,
`Verson2.tex:2194-2197`):
   - `isUnit_eccentMatrix_piBoxProd_trees_iff` over any characteristic-zero field `K`,
   - `isUnit_eccentMatrix_piBoxProd_trees_real_iff` over `ℝ`,
   - including the two-star product case `S_a □ S_b` (`a, b ≥ 2`) omitted in the prose converse at
     `Verson2.tex:2249`.
2. **Unconditional multi-regime witness** (`witness_nonvacuity_regimes`): concrete finite trees and
   tree products jointly inhabiting girths `0, 3, 4, 6` and invertible/singular eccentricity
   matrices over `ℝ`.

## Main declarations

- `Papers.arxiv_2309_06338.isUnit_eccentMatrix_piBoxProd_trees_iff`
- `Papers.arxiv_2309_06338.isUnit_eccentMatrix_piBoxProd_trees_real_iff`
- `Papers.arxiv_2309_06338.witness_nonvacuity_regimes`

## Source correspondence

Corresponds to `Verson2.tex`, Section 5, Theorem 6
(`\label{thm:Inv of prod of Trees}`, lines 2194–2268).

## Formalization Notes

None in the statement of Theorem 6 (the converse proof at `Verson2.tex:2249` assumes `T₁` is
neither a star nor `P₄` before analyzing products of two stars `S_a □ S_b` with `a, b ≥ 2`; we
supply the full singularity proof for all pairs of non-`P₂` trees below).
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph Matrix

section Theorem6

private lemma det_eq_zero_of_rat_row_dep {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → n → Prop) [∀ i j, Decidable (P i j)] (d : n → n → ℕ)
    (hdep : ∃ c : n → ℚ, (∃ i, c i ≠ 0) ∧
      (Matrix.of fun i j ↦ if P i j then (d i j : ℚ) else 0).vecMul c = 0)
    (R : Type*) [CommRing R] :
    (Matrix.of fun i j ↦ if P i j then (d i j : R) else 0).det = 0 := by
  let MQ : Matrix n n ℚ := Matrix.of fun i j ↦ if P i j then (d i j : ℚ) else 0
  let MZ : Matrix n n ℤ := Matrix.of fun i j ↦ if P i j then (d i j : ℤ) else 0
  let MR : Matrix n n R := Matrix.of fun i j ↦ if P i j then (d i j : R) else 0
  obtain ⟨c, ⟨i₀, hi₀⟩, hvec⟩ := hdep
  have hvec' : MQ.vecMul c = 0 := hvec
  have hne : c ≠ 0 := fun h0 ↦ hi₀ (by simp [h0])
  have hnot_inj : ¬ Function.Injective MQ.vecMul := fun hinj ↦
    hne (hinj (hvec'.trans (Matrix.zero_vecMul MQ).symm))
  have hnot_unit : ¬ IsUnit MQ := mt Matrix.vecMul_injective_iff_isUnit.mpr hnot_inj
  have hdet_q : MQ.det = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot_unit
    exact hnot_unit
  have hmap_q : (Int.castRingHom ℚ).mapMatrix MZ = MQ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MZ, MQ, Matrix.of_apply]
    split_ifs <;> simp
  have hdet_z : MZ.det = 0 := by
    have hcast : (MZ.det : ℚ) = 0 := by
      have hm := RingHom.map_det (Int.castRingHom ℚ) MZ
      rw [hmap_q, hdet_q] at hm
      simpa using hm
    exact Int.cast_eq_zero.mp hcast
  have hmap_r : (Int.castRingHom R).mapMatrix MZ = MR := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MZ, MR, Matrix.of_apply]
    split_ifs <;> simp
  have hm := RingHom.map_det (Int.castRingHom R) MZ
  rw [hmap_r, hdet_z, map_zero] at hm
  exact hm.symm

private def prodTwoRowCoef {n R : Type*} [DecidableEq n] [Zero R] [Neg R]
    (a b : n) (ra rb : R) : n → R :=
  fun w ↦ if w = a then ra else if w = b then -rb else 0

private lemma vecMul_prodTwoRowCoef_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {a b : n} (hab : a ≠ b) (ra rb : R) (y : n) :
    M.vecMul (prodTwoRowCoef a b ra rb) y = ra * M a y - rb * M b y := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have htail : (∑ x ∈ (Finset.univ.erase a).erase b, prodTwoRowCoef a b ra rb x * M x y) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
      simp [prodTwoRowCoef, hxa, hxb]
  rw [htail, add_zero]
  simp only [prodTwoRowCoef, ↓reduceIte, hab.symm, neg_mul]
  ring

private def prodFinsetSubCoef {n R : Type*} [DecidableEq n] [Zero R] [Neg R]
    (S : Finset n) (c : n) (ra rb : R) : n → R :=
  fun w ↦ if w = c then -rb else if w ∈ S then ra else 0

private lemma vecMul_prodFinsetSubCoef_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {S : Finset n} {c : n} (hc : c ∉ S) (ra rb : R) (y : n) :
    M.vecMul (prodFinsetSubCoef S c ra rb) y = (∑ q ∈ S, ra * M q y) - rb * M c y := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hsub_S : S ⊆ Finset.univ.erase c := fun q hq ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hc (h ▸ hq), Finset.mem_univ q⟩
  have hsum_eq : (∑ w ∈ Finset.univ.erase c, prodFinsetSubCoef S c ra rb w * M w y) =
      ∑ q ∈ S, ra * M q y := by
    rw [← Finset.sum_subset hsub_S]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqc : q ≠ c := fun h ↦ hc (h ▸ hq)
      simp [prodFinsetSubCoef, hqc, hq]
    · intro w hw hwnS
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      simp [prodFinsetSubCoef, hwc, hwnS]
  rw [hsum_eq]
  simp only [prodFinsetSubCoef, ↓reduceIte, neg_mul]
  ring

private lemma det_eccentMatrix_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Type*) [CommRing R] :
    (G.eccentMatrix R).det = (H.eccentMatrix R).det := by
  have hsub : G.eccentMatrix R =
      Matrix.reindex e.toEquiv.symm e.toEquiv.symm (H.eccentMatrix R) :=
    Matrix.ext fun u v ↦ by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      by_cases hadj : G.eccentricGraph.Adj u v
      · have h1 := G.eccentMatrix_apply_of_adj R hadj
        have h2 := H.eccentMatrix_apply_of_adj R (u := e u) (v := e v)
          (e.eccentricGraphIso.map_rel_iff.mpr hadj)
        exact h1.trans ((congrArg Nat.cast (e.dist_eq u v).symm).trans h2.symm)
      · have h1 := G.eccentMatrix_apply_of_not_adj R hadj
        have h2 := H.eccentMatrix_apply_of_not_adj R (u := e u) (v := e v)
          (mt e.eccentricGraphIso.map_rel_iff.mp hadj)
        exact h1.trans h2.symm
  rw [hsub, Matrix.det_reindex_self]

private lemma isUnit_shiftedEccentMatrix_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (m : ℕ) (R : Type*) [CommRing R] :
    IsUnit (shiftedEccentMatrix G m R) ↔ IsUnit (shiftedEccentMatrix H m R) := by
  have hsub : shiftedEccentMatrix G m R =
      Matrix.reindex e.toEquiv.symm e.toEquiv.symm (shiftedEccentMatrix H m R) :=
    Matrix.ext fun u v ↦ by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      by_cases hadj : G.eccentricGraph.Adj u v
      · have h1 := shiftedEccentMatrix_apply_of_adj hadj m R
        have h2 := shiftedEccentMatrix_apply_of_adj (u := e u) (v := e v)
          (e.eccentricGraphIso.map_rel_iff.mpr hadj) m R
        exact h1.trans ((congrArg (fun d : ℕ ↦ ((d + m : ℕ) : R)) (e.dist_eq u v).symm).trans
          h2.symm)
      · have h1 := shiftedEccentMatrix_apply_of_not_adj hadj m R
        have h2 := shiftedEccentMatrix_apply_of_not_adj (u := e u) (v := e v)
          (mt e.eccentricGraphIso.map_rel_iff.mp hadj) m R
        exact h1.trans h2.symm
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]

private lemma nonempty_piBoxProd_iso_boxProd_boxPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} (i₀ : ι)
    (hall : ∀ j : ι, j ≠ i₀ → Nonempty (G j ≃g pathGraph 2)) :
    Nonempty (piBoxProd G ≃g G i₀ □ boxPower (Fintype.card {j : ι // j ≠ i₀}) (pathGraph 2)) := by
  let m := Fintype.card {j : ι // j ≠ i₀}
  let σ : Fin m ≃ {j : ι // j ≠ i₀} := (Fintype.equivFin {j : ι // j ≠ i₀}).symm
  have he : ∀ s : {j : ι // j ≠ i₀}, ∃ φ : G s.1 ≃g pathGraph 2, True := fun s ↦ by
    cases hall s.1 s.2 with | intro φs => exact ⟨φs, trivial⟩
  choose φ _ using he
  refine ⟨{
    toFun := fun f ↦ (f i₀, fun r ↦ φ (σ r) (f (σ r).1))
    invFun := fun p j ↦
      if hj : j = i₀ then hj ▸ p.1 else (φ ⟨j, hj⟩).symm (p.2 (σ.symm ⟨j, hj⟩))
    left_inv := fun f ↦ funext fun j ↦ by
      dsimp
      by_cases hj : j = i₀
      · subst hj; simp
      · simp only [hj, ↓reduceDIte]
        rw [σ.apply_symm_apply]
        exact (φ ⟨j, hj⟩).symm_apply_apply (f j)
    right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by dsimp; simp [(σ r).2])
    map_rel_iff' := fun {f₁ f₂} ↦ by
      dsimp
      rw [boxProd_adj, boxPower_adj, piBoxProd_adj]
      constructor
      · rintro (⟨hadj₀, hfun_eq⟩ | ⟨⟨r, hadj_r, hfun_other⟩, hx₀_eq⟩)
        · refine ⟨i₀, hadj₀, fun j hj ↦ (φ ⟨j, hj⟩).injective ?_⟩
          have hr := congrFun hfun_eq (σ.symm ⟨j, hj⟩)
          dsimp at hr
          rwa [σ.apply_symm_apply] at hr
        · refine ⟨(σ r).1, (φ (σ r)).map_rel_iff.mp hadj_r, fun j hj ↦ ?_⟩
          by_cases hj₀ : j = i₀
          · subst hj₀; exact hx₀_eq
          · have hr_ne : σ.symm ⟨j, hj₀⟩ ≠ r := fun heq ↦
              hj (congrArg Subtype.val
                ((σ.apply_symm_apply ⟨j, hj₀⟩).symm.trans (congrArg σ heq)))
            refine (φ ⟨j, hj₀⟩).injective ?_
            have hr := hfun_other (σ.symm ⟨j, hj₀⟩) hr_ne
            dsimp at hr
            rwa [σ.apply_symm_apply] at hr
      · rintro ⟨i, hadj_i, hother⟩
        by_cases hi : i = i₀
        · subst hi
          exact Or.inl ⟨hadj_i, funext fun r ↦ congrArg (φ (σ r)) (hother (σ r).1 (σ r).2)⟩
        · refine Or.inr ⟨⟨σ.symm ⟨i, hi⟩,
            by dsimp; rw [σ.apply_symm_apply]; exact (φ ⟨i, hi⟩).map_rel_iff.mpr hadj_i,
            fun r hr ↦ ?_⟩, hother i₀ (fun h ↦ hi h.symm)⟩
          have hne : (σ r).1 ≠ i := fun hv ↦
            hr (σ.symm_apply_eq.mpr (Subtype.ext hv.symm)).symm
          exact congrArg (φ (σ r)) (hother (σ r).1 hne) }⟩

private lemma two_le_diam_of_isTree_of_not_iso_pathGraph_two {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) (hnot : ¬ Nonempty (T ≃g pathGraph 2)) :
    2 ≤ T.diam := by
  classical
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨u, v, huv⟩ := exists_pair_ne W
  have hex3 : ∃ w : W, w ≠ u ∧ w ≠ v := by
    by_contra hall_imp
    push Not at hall_imp
    have hall : ∀ w : W, w = u ∨ w = v := fun w ↦ or_iff_not_imp_left.mpr (hall_imp w)
    have hadj_uv : T.Adj u v := by
      obtain ⟨p⟩ := hT.connected u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ z _ huz _ =>
        obtain hz | hz := hall z <;> rw [hz] at huz
        · exact (T.loopless.irrefl u huz).elim
        · exact huz
    refine hnot ⟨{
      toFun := fun x ↦ if x = u then 0 else 1
      invFun := fun i ↦ if i.1 = 0 then u else v
      left_inv := fun x ↦ by
        obtain hx | hx := hall x <;> rw [hx] <;> [simp; simp [huv.symm]]
      right_inv := fun i ↦ by fin_cases i <;> [simp; simp [huv.symm]]
      map_rel_iff' := fun {x y} ↦ by
        obtain hx | hx := hall x <;> obtain hy | hy := hall y <;> rw [hx, hy]
        · simp
        · exact ⟨fun _ ↦ hadj_uv, fun _ ↦ by dsimp; simp only [↓reduceIte, huv.symm]; decide⟩
        · exact ⟨fun _ ↦ hadj_uv.symm,
            fun _ ↦ by dsimp; simp only [↓reduceIte, huv.symm]; decide⟩
        · simp }⟩
  obtain ⟨w, hwu, hwv⟩ := hex3
  by_contra hlt2
  have hd_uv : T.Adj u v := dist_eq_one_iff_adj.mp (by
    have := (hT.connected u v).pos_dist_of_ne huv
    have := dist_le_diam (G := T) (u := u) (v := v) hed; omega)
  have hd_vw : T.Adj v w := dist_eq_one_iff_adj.mp (by
    have := (hT.connected v w).pos_dist_of_ne hwv.symm
    have := dist_le_diam (G := T) (u := v) (v := w) hed; omega)
  have hd_wu : T.Adj w u := dist_eq_one_iff_adj.mp (by
    have := (hT.connected w u).pos_dist_of_ne hwu
    have := dist_le_diam (G := T) (u := w) (v := u) hed; omega)
  let cyc : T.Walk u u := Walk.cons hd_uv (Walk.cons hd_vw (Walk.cons hd_wu .nil))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [cyc]⟩
    rw [Walk.isPath_def]; simp [cyc, huv.symm, hwv.symm, hwu]
  exact hT.isAcyclic cyc hcyc

private lemma det_eccentMatrix_piBoxProd_eq_zero_of_two_non_p2 {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).IsTree)
    {s t : ι} (hst : s ≠ t) (hs : ¬ Nonempty (T s ≃g pathGraph 2))
    (ht : ¬ Nonempty (T t ≃g pathGraph 2)) (R : Type*) [CommRing R] :
    ((piBoxProd T).eccentMatrix R).det = 0 := by
  classical
  have : Nonempty ι := ⟨s⟩
  have hdt2 : 2 ≤ (T t).diam := two_le_diam_of_isTree_of_not_iso_pathGraph_two (hT t) ht
  have hds2 : 2 ≤ (T s).diam := two_le_diam_of_isTree_of_not_iso_pathGraph_two (hT s) hs
  obtain ⟨ut, vt, huv_t⟩ := (T t).exists_dist_eq_diam
  let pt := (hT t).uniquePath ut vt
  have hpt_len : pt.length = (T t).diam := ((hT t).uniquePath_length_eq_dist ut vt).trans huv_t
  let mt_v := pt.getVert 1
  have hmt_not_leaf : ¬ (T t).IsLeaf mt_v := fun hleaf ↦ by
    have hadj0 : (T t).Adj ut mt_v := by
      simpa [mt_v] using pt.adj_getVert_succ (i := 0) (by omega)
    have hadj1 : (T t).Adj mt_v (pt.getVert 2) := pt.adj_getVert_succ (i := 1) (by omega)
    have heq02 : ut = pt.getVert 2 := hleaf.eq_of_adj hadj0.symm hadj1
    have hd1 : (T t).dist ut (pt.getVert 2) ≤ 2 := by
      have h := dist_le (pt.take 2); rwa [Walk.take_length, min_eq_left (by omega)] at h
    have hd2 : (T t).dist (pt.getVert 2) vt ≤ pt.length - 2 := by
      have h := dist_le (pt.drop 2); rwa [Walk.drop_length] at h
    have htri := (hT t).connected.dist_triangle (u := ut) (v := pt.getVert 2) (w := vt)
    have hd0 : (T t).dist ut (pt.getVert 2) = 0 := by rw [← heq02, SimpleGraph.dist_self]
    omega
  have hmt_not_ecc : ∀ yt : V t, ¬ (T t).IsEccentricTo mt_v yt :=
    fun yt he ↦ hmt_not_leaf ((hT t).isLeaf_of_isEccentricTo he)
  have hex_base : ∀ i : ι, ∃ x : V i, True := fun i ↦ by
    obtain ⟨x, _, _⟩ := exists_pair_ne (V i); exact ⟨x, trivial⟩
  choose base _ using hex_base
  let z₀ := Function.update base t mt_v
  let emb : V s → ∀ i, V i := fun vs ↦ Function.update z₀ s vs
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    simpa [emb] using congrFun h s
  have hemb_t : ∀ vs : V s, emb vs t = mt_v := fun vs ↦ by
    simp [emb, z₀, hst.symm]
  let C : ℕ := ∑ j ∈ Finset.univ.erase s, (T j).natEccent (z₀ j)
  let OtherEcc : (∀ i, V i) → Prop := fun y ↦ ∀ j : ι, j ≠ s → (T j).IsEccentricTo (y j) (z₀ j)
  have hadj_emb : ∀ (vs : V s) (y : ∀ i, V i),
      (piBoxProd T).eccentricGraph.Adj (emb vs) y ↔
        (T s).IsEccentricTo (y s) vs ∧ OtherEcc y := fun vs y ↦ by
    rw [eccentricGraph_adj, isEccentricTo_piBoxProd_iff, isEccentricTo_piBoxProd_iff]
    constructor
    · rintro (hfwd | hbwd)
      · exact (hmt_not_ecc (y t) (hemb_t vs ▸ hfwd t)).elim
      · refine ⟨by simpa [emb] using hbwd s, fun j hj ↦ ?_⟩
        simpa [emb, hj] using hbwd j
    · rintro ⟨hys, hoth⟩
      refine Or.inr fun j ↦ ?_
      by_cases hj : j = s
      · subst hj; simpa [emb] using hys
      · simpa [emb, hj] using hoth j hj
  have hdist_emb : ∀ (vs : V s) (y : ∀ i, V i), (T s).IsEccentricTo (y s) vs → OtherEcc y →
      (piBoxProd T).dist (emb vs) y = (T s).natEccent vs + C := fun vs y hys hoth ↦ by
    rw [dist_piBoxProd_eq_sum (fun i ↦ (hT i).connected),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hs_d : (T s).dist (emb vs s) (y s) = (T s).natEccent vs := by
      dsimp only [emb]
      rw [Function.update_self, SimpleGraph.dist_comm]
      exact (hT s).connected.isEccentricTo_iff_dist_eq_natEccent.mp hys
    have hrest_d : ∑ j ∈ Finset.univ.erase s, (T j).dist (emb vs j) (y j) = C :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_ne : j ≠ s := (Finset.mem_erase.mp hj).1
        dsimp only [emb]
        rw [Function.update_of_ne hj_ne, SimpleGraph.dist_comm]
        exact (hT j).connected.isEccentricTo_iff_dist_eq_natEccent.mp (hoth j hj_ne)
    rw [hs_d, hrest_d]
  let MQ : Matrix (∀ i, V i) (∀ i, V i) ℚ := Matrix.of fun x y ↦
    if (piBoxProd T).eccentricGraph.Adj x y then (((piBoxProd T).dist x y : ℕ) : ℚ) else 0
  have hdep_rat : ∃ coef : (∀ i, V i) → ℚ, (∃ x, coef x ≠ 0) ∧ MQ.vecMul coef = 0 := by
    have hed_s : (T s).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp (hT s).connected
    rcases eq_or_ne (T s).diam 2 with hds_eq2 | hds_ne2
    · have hstar_s : (T s).IsStar := (isStar_iff_diam_le_two_of_isTree (hT s)).mpr hds_eq2.le
      obtain ⟨cs, hcs_adj⟩ := isStar_iff_exists_center_adj_iff.mp hstar_s
      obtain ⟨us, vs, huv_s⟩ := (T s).exists_dist_eq_diam
      rw [hds_eq2] at huv_s
      have hus_ne_cs : us ≠ cs := fun h ↦ by
        rw [h] at huv_s
        have hvc : vs ≠ cs := fun h2 ↦ by rw [h2, SimpleGraph.dist_self] at huv_s; omega
        have hd1 := dist_eq_one_iff_adj.mpr ((hcs_adj cs vs).mpr ⟨hvc.symm, Or.inl rfl⟩)
        omega
      have hvs_ne_cs : vs ≠ cs := fun h ↦ by
        rw [h] at huv_s
        have hd1 := dist_eq_one_iff_adj.mpr ((hcs_adj us cs).mpr ⟨hus_ne_cs, Or.inr rfl⟩)
        omega
      have hus_ne_vs : us ≠ vs := fun h ↦ by rw [h, SimpleGraph.dist_self] at huv_s; omega
      let L : Finset (V s) := Finset.univ.erase cs
      have hus_L : us ∈ L := Finset.mem_erase.mpr ⟨hus_ne_cs, Finset.mem_univ us⟩
      have hvs_L : vs ∈ L := Finset.mem_erase.mpr ⟨hvs_ne_cs, Finset.mem_univ vs⟩
      have hL_card : 2 ≤ L.card := Finset.one_lt_card.mpr ⟨us, hus_L, vs, hvs_L, hus_ne_vs⟩
      have hdist_star : ∀ a b : V s, (T s).dist a b =
          if a = b then 0 else if a = cs ∨ b = cs then 1 else 2 := fun a b ↦ by
        by_cases hab : a = b
        · simp [hab]
        · by_cases hc_ab : a = cs ∨ b = cs
          · simp [hab, hc_ab, dist_eq_one_iff_adj.mpr ((hcs_adj a b).mpr ⟨hab, hc_ab⟩)]
          · push Not at hc_ab
            have hn_adj : ¬ (T s).Adj a b := fun h ↦ by
              rcases (hcs_adj a b).mp h with ⟨_, rfl | rfl⟩ <;>
                [exact hc_ab.1 rfl; exact hc_ab.2 rfl]
            have hle2 : (T s).dist a b ≤ 2 := hds_eq2 ▸ dist_le_diam hed_s
            have hge1 := ((hT s).connected a b).pos_dist_of_ne hab
            have hne1 := mt dist_eq_one_iff_adj.mp hn_adj
            simp [hab, hc_ab.1, hc_ab.2]; omega
      have hcs_ecc : (T s).natEccent cs = 1 := by
        apply le_antisymm
        · obtain ⟨w, hw⟩ := (hT s).connected.exists_dist_eq_natEccent cs
          rw [← hw, hdist_star]
          simp only [or_true, ↓reduceIte]
          split_ifs <;> decide
        · have hd1 : (T s).dist cs us = 1 := by simp [hdist_star, hus_ne_cs.symm]
          exact hd1 ▸ (hT s).connected.dist_le_natEccent cs us
      have hℓ_ecc : ∀ ℓ ∈ L, (T s).natEccent ℓ = 2 := fun ℓ hℓ ↦ by
        have hℓ_ne : ℓ ≠ cs := (Finset.mem_erase.mp hℓ).1
        apply le_antisymm (hds_eq2 ▸ ENat.toNat_le_toNat eccent_le_ediam hed_s)
        obtain ⟨ℓ', hℓ'L, hℓ'_ne⟩ := Finset.exists_mem_ne hL_card ℓ
        have hℓ'c : ℓ' ≠ cs := (Finset.mem_erase.mp hℓ'L).1
        have hd2 : (T s).dist ℓ ℓ' = 2 := by simp [hdist_star, hℓ'_ne.symm, hℓ_ne, hℓ'c]
        exact hd2 ▸ (hT s).connected.dist_le_natEccent ℓ ℓ'
      let ra : ℚ := ((1 + C : ℕ) : ℚ)
      let rb : ℚ := ((L.card - 1 : ℕ) : ℚ) * ((2 + C : ℕ) : ℚ)
      let S_emb : Finset (∀ i, V i) := L.image emb
      have hcs_not_S : emb cs ∉ S_emb := by
        rw [Finset.mem_image]
        rintro ⟨ℓ, hℓ, heq⟩
        exact (Finset.mem_erase.mp hℓ).1 (hemb_inj heq)
      have hus_S : emb us ∈ S_emb := Finset.mem_image_of_mem emb hus_L
      have hus_ne_emb_c : emb us ≠ emb cs := hemb_inj.ne hus_ne_cs
      have hcoef_us : prodFinsetSubCoef S_emb (emb cs) ra rb (emb us) ≠ 0 := by
        simp only [prodFinsetSubCoef, hus_ne_emb_c, hus_S, ↓reduceIte]
        exact Nat.cast_ne_zero.mpr (by omega)
      refine ⟨prodFinsetSubCoef S_emb (emb cs) ra rb, ⟨emb us, hcoef_us⟩, ?_⟩
      ext y
      rw [vecMul_prodFinsetSubCoef_apply MQ hcs_not_S,
        Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), Pi.zero_apply]
      dsimp only [MQ, Matrix.of_apply]
      by_cases hoth : OtherEcc y
      · by_cases hyc : y s = cs
        · have hn_cs : ¬ (T s).IsEccentricTo (y s) cs := by
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent, hyc, SimpleGraph.dist_self,
              hcs_ecc]; decide
          have hn_ℓ : ∀ ℓ ∈ L, ¬ (T s).IsEccentricTo (y s) ℓ := fun ℓ hℓ ↦ by
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent, hℓ_ecc ℓ hℓ, hyc,
              hdist_star]
            simp [(Finset.mem_erase.mp hℓ).1.symm]
          have hsum0 : (∑ ℓ ∈ L, ra * if (piBoxProd T).eccentricGraph.Adj (emb ℓ) y then
              (((piBoxProd T).dist (emb ℓ) y : ℕ) : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun ℓ hℓ ↦ by
              have hn_adj : ¬ (piBoxProd T).eccentricGraph.Adj (emb ℓ) y :=
                fun h ↦ hn_ℓ ℓ hℓ ((hadj_emb ℓ y).mp h).1
              simp only [hn_adj, ↓reduceIte, mul_zero]
          have hn_adj_c : ¬ (piBoxProd T).eccentricGraph.Adj (emb cs) y :=
            fun h ↦ hn_cs ((hadj_emb cs y).mp h).1
          simp only [hsum0, hn_adj_c, ↓reduceIte, mul_zero, sub_self]
        · have hyL : y s ∈ L := Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ (y s)⟩
          have he_cs : (T s).IsEccentricTo (y s) cs := by
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent, hcs_ecc, hdist_star]
            simp [hyc]
          have hn_self : ¬ (T s).IsEccentricTo (y s) (y s) := fun h ↦ h.ne rfl
          have he_other : ∀ ℓ ∈ L.erase (y s), (T s).IsEccentricTo (y s) ℓ := fun ℓ hℓ ↦ by
            have hℓ_ne : ℓ ≠ y s := (Finset.mem_erase.mp hℓ).1
            have hℓ_c : ℓ ≠ cs := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hℓ)).1
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent,
              hℓ_ecc ℓ (Finset.mem_of_mem_erase hℓ), hdist_star]
            simp [hℓ_ne.symm, hyc, hℓ_c]
          rw [← Finset.add_sum_erase _ _ hyL]
          have hself0 : (ra * if (piBoxProd T).eccentricGraph.Adj (emb (y s)) y then
              (((piBoxProd T).dist (emb (y s)) y : ℕ) : ℚ) else 0) = 0 := by
            have hn_adj_s : ¬ (piBoxProd T).eccentricGraph.Adj (emb (y s)) y :=
              fun h ↦ hn_self ((hadj_emb (y s) y).mp h).1
            simp only [hn_adj_s, ↓reduceIte, mul_zero]
          rw [hself0, zero_add]
          have hsum_er : (∑ ℓ ∈ L.erase (y s),
              ra * if (piBoxProd T).eccentricGraph.Adj (emb ℓ) y then
                (((piBoxProd T).dist (emb ℓ) y : ℕ) : ℚ) else 0) =
              ((L.card - 1 : ℕ) : ℚ) * (ra * ((2 + C : ℕ) : ℚ)) := by
            have hcongr : (∑ ℓ ∈ L.erase (y s),
                ra * if (piBoxProd T).eccentricGraph.Adj (emb ℓ) y then
                  (((piBoxProd T).dist (emb ℓ) y : ℕ) : ℚ) else 0) =
                ∑ _ℓ ∈ L.erase (y s), ra * ((2 + C : ℕ) : ℚ) :=
              Finset.sum_congr rfl fun ℓ hℓ ↦ by
                have heℓ := he_other ℓ hℓ
                have hadjℓ : (piBoxProd T).eccentricGraph.Adj (emb ℓ) y :=
                  (hadj_emb ℓ y).mpr ⟨heℓ, hoth⟩
                simp only [hadjℓ, ↓reduceIte, hdist_emb ℓ y heℓ hoth,
                  hℓ_ecc ℓ (Finset.mem_of_mem_erase hℓ)]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hyL, nsmul_eq_mul]
          have hadj_cs : (piBoxProd T).eccentricGraph.Adj (emb cs) y :=
            (hadj_emb cs y).mpr ⟨he_cs, hoth⟩
          rw [hsum_er]
          simp only [hadj_cs, ↓reduceIte, hdist_emb cs y he_cs hoth, hcs_ecc, ra, rb]
          ring
      · have hsum0 : (∑ ℓ ∈ L, ra * if (piBoxProd T).eccentricGraph.Adj (emb ℓ) y then
            (((piBoxProd T).dist (emb ℓ) y : ℕ) : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun ℓ _ ↦ by
            have hn_adj : ¬ (piBoxProd T).eccentricGraph.Adj (emb ℓ) y :=
              fun h ↦ hoth ((hadj_emb ℓ y).mp h).2
            simp only [hn_adj, ↓reduceIte, mul_zero]
        have hn_adj_c : ¬ (piBoxProd T).eccentricGraph.Adj (emb cs) y :=
          fun h ↦ hoth ((hadj_emb cs y).mp h).2
        simp only [hsum0, hn_adj_c, ↓reduceIte, mul_zero, sub_self]
    · have hds3 : 3 ≤ (T s).diam := by omega
      obtain ⟨us, vs, huv_s⟩ := (T s).exists_dist_eq_diam
      let ps := (hT s).uniquePath us vs
      have hps_len : ps.length = (T s).diam :=
        ((hT s).uniquePath_length_eq_dist us vs).trans huv_s
      let a₁ := ps.getVert 1
      have hadj_ua : (T s).Adj us a₁ := by
        simpa [a₁] using ps.adj_getVert_succ (i := 0) (by omega)
      have hus_ecc : (T s).natEccent us = (T s).diam :=
        le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed_s)
          (huv_s ▸ (hT s).connected.dist_le_natEccent us vs)
      have ha₁_u : (T s).dist us a₁ = 1 := dist_eq_one_iff_adj.mpr hadj_ua
      have ha₁_v : (T s).dist a₁ vs = (T s).diam - 1 := by
        have h2 : (T s).dist a₁ vs ≤ ps.length - 1 := by
          have hd := dist_le (ps.drop 1); rwa [Walk.drop_length] at hd
        have htri := (hT s).connected.dist_triangle (u := us) (v := a₁) (w := vs)
        omega
      have ha₁_ecc : (T s).natEccent a₁ = (T s).diam - 1 := by
        rw [(hT s).natEccent_eq_max_dist_of_dist_eq_diam huv_s a₁,
          SimpleGraph.dist_comm (u := a₁) (v := us), ha₁_u, ha₁_v]
        omega
      have hus_leaf : (T s).IsLeaf us := by
        have hp_d : IsDiametricalPath (T s) ps :=
          ⟨(hT s).uniquePath_isPath us vs,
            fun h ↦ by rw [h, SimpleGraph.dist_self] at huv_s; omega,
            (hT s).uniquePath_length_eq_dist us vs, huv_s, hed_s⟩
        exact (hT s).isLeaf_of_isEccentricTo (hp_d.reverse.isEccentricPath (hT s).connected).2.1
      have hecc_iff : ∀ ys : V s, (T s).IsEccentricTo ys us ↔ (T s).IsEccentricTo ys a₁ := by
        intro ys
        by_cases hyu : ys = us
        · subst hyu
          have hn1 : ¬ (T s).IsEccentricTo ys ys := fun h ↦ h.ne rfl
          have hn2 : ¬ (T s).IsEccentricTo ys a₁ := by
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent, ha₁_u, ha₁_ecc]; omega
          exact iff_of_false hn1 hn2
        · cases hq_w : (hT s).uniquePath us ys with
          | nil => exact (hyu rfl).elim
          | @cons _ w _ huw rest =>
            have hw_eq : w = a₁ := hus_leaf.eq_of_adj huw hadj_ua
            subst hw_eq
            have hmem : a₁ ∈ ((hT s).uniquePath us ys).support := by
              rw [hq_w]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
            have hadd := (hT s).dist_add_dist_eq_of_mem_uniquePath_support hmem
            rw [(hT s).connected.isEccentricTo_iff_dist_eq_natEccent,
              (hT s).connected.isEccentricTo_iff_dist_eq_natEccent, hus_ecc, ha₁_ecc,
              SimpleGraph.dist_comm (u := ys) (v := us),
              SimpleGraph.dist_comm (u := ys) (v := a₁)]
            omega
      let r₁ : ℚ := (((T s).diam - 1 + C : ℕ) : ℚ)
      let r₂ : ℚ := (((T s).diam + C : ℕ) : ℚ)
      have hr₁_ne : r₁ ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨prodTwoRowCoef (emb us) (emb a₁) r₁ r₂,
        ⟨emb us, by simp [prodTwoRowCoef, hr₁_ne]⟩, ?_⟩
      ext y
      rw [vecMul_prodTwoRowCoef_apply MQ (hemb_inj.ne hadj_ua.ne), Pi.zero_apply]
      dsimp only [MQ, Matrix.of_apply]
      by_cases h : (T s).IsEccentricTo (y s) us ∧ OtherEcc y
      · have ha : (T s).IsEccentricTo (y s) a₁ := (hecc_iff (y s)).mp h.1
        have hadj1 : (piBoxProd T).eccentricGraph.Adj (emb us) y := (hadj_emb us y).mpr h
        have hadj2 : (piBoxProd T).eccentricGraph.Adj (emb a₁) y := (hadj_emb a₁ y).mpr ⟨ha, h.2⟩
        simp only [hadj1, hadj2, ↓reduceIte, hdist_emb us y h.1 h.2, hdist_emb a₁ y ha h.2,
          hus_ecc, ha₁_ecc, r₁, r₂]
        ring
      · have hn1 : ¬ (piBoxProd T).eccentricGraph.Adj (emb us) y := mt (hadj_emb us y).mp h
        have hn2 : ¬ (piBoxProd T).eccentricGraph.Adj (emb a₁) y := fun h2 ↦ by
          obtain ⟨ha, hoth⟩ := (hadj_emb a₁ y).mp h2
          exact h ⟨(hecc_iff (y s)).mpr ha, hoth⟩
        simp only [hn1, hn2, ↓reduceIte, mul_zero, sub_self]
  have heq_mat : (piBoxProd T).eccentMatrix R =
      Matrix.of fun x y ↦ if (piBoxProd T).eccentricGraph.Adj x y then
        (((piBoxProd T).dist x y : ℕ) : R) else 0 := by
    ext x y
    by_cases hadj : (piBoxProd T).eccentricGraph.Adj x y
    · rw [(piBoxProd T).eccentMatrix_apply_of_adj R hadj]
      simp only [Matrix.of_apply, hadj, ↓reduceIte]
    · rw [(piBoxProd T).eccentMatrix_apply_of_not_adj R hadj]
      simp only [Matrix.of_apply, hadj, ↓reduceIte]
  rw [heq_mat]
  exact det_eq_zero_of_rat_row_dep
    (fun x y ↦ (piBoxProd T).eccentricGraph.Adj x y) (fun x y ↦ (piBoxProd T).dist x y)
    hdep_rat R

/-- **Theorem 6** (`\label{thm:Inv of prod of Trees}`, `Verson2.tex:2194-2197`): over any
characteristic-zero field `K`, the eccentricity matrix `(piBoxProd T).eccentMatrix K` of the
Cartesian product of a finite nonempty family `(T i)` of nontrivial finite trees is invertible if
and only if there is an index `i₀` such that `T i₀` is either a star or isomorphic to `pathGraph 4`
and every remaining factor `T j` (`j ≠ i₀`) is isomorphic to `pathGraph 2`. -/
theorem isUnit_eccentMatrix_piBoxProd_trees_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).IsTree)
    (K : Type*) [Field K] [CharZero K] :
    IsUnit ((piBoxProd T).eccentMatrix K) ↔
      ∃ i₀ : ι, ((T i₀).IsStar ∨ Nonempty (T i₀ ≃g pathGraph 4)) ∧
        ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2) := by
  constructor
  · intro hunit
    by_contra hnot
    by_cases hall_p2 : ∀ i : ι, Nonempty (T i ≃g pathGraph 2)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      cases hall_p2 i₀ with
      | intro e₀ =>
        have hstar₀ : (T i₀).IsStar := by
          rw [isStar_iff_diam_le_two_of_isTree (hT i₀)]
          obtain ⟨u, v, huv⟩ := (T i₀).exists_dist_eq_diam
          have hd : (pathGraph 2).dist (e₀ u) (e₀ v) ≤ (pathGraph 2).diam :=
            dist_le_diam (connected_iff_ediam_ne_top.mp (connected_pathGraph_add_one 1))
          rw [e₀.dist_eq, diam_pathGraph] at hd
          omega
        exact hnot ⟨i₀, Or.inl hstar₀, fun j _ ↦ hall_p2 j⟩
    · obtain ⟨i₀, hi₀_not_p2⟩ := Classical.not_forall.mp hall_p2
      by_cases hrem_p2 : ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)
      · have hnot_star : ¬ (T i₀).IsStar := fun h ↦ hnot ⟨i₀, Or.inl h, hrem_p2⟩
        have hnot_p4 : ¬ Nonempty (T i₀ ≃g pathGraph 4) := fun h ↦ hnot ⟨i₀, Or.inr h, hrem_p2⟩
        cases nonempty_piBoxProd_iso_boxProd_boxPower i₀ hrem_p2 with
        | intro isoP =>
          have hdet := det_eccentMatrix_eq_of_iso isoP K
          rw [det_eccentMatrix_boxProd_boxPower_pathGraph_two_eq_zero (hT i₀)
            hnot_star hnot_p4 _ K] at hdet
          exact not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hunit)
      · obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hrem_p2
        obtain ⟨hj₀_ne, hj₀_not_p2⟩ := Classical.not_imp.mp hj₀
        have hdet0 := det_eccentMatrix_piBoxProd_eq_zero_of_two_non_p2 hT hj₀_ne.symm
          hi₀_not_p2 hj₀_not_p2 K
        exact not_isUnit_zero (hdet0 ▸ (Matrix.isUnit_iff_isUnit_det _).mp hunit)
  · rintro ⟨i₀, hsp4, hrem_p2⟩
    cases nonempty_piBoxProd_iso_boxProd_boxPower i₀ hrem_p2 with
    | intro isoP =>
      let m := Fintype.card {j : ι // j ≠ i₀}
      have hunit_rhs : IsUnit ((T i₀ □ boxPower m (pathGraph 2)).eccentMatrix K) := by
        rw [isUnit_eccentMatrix_boxProd_boxPower_iff (hT i₀).connected m K]
        rcases hsp4 with hstar | hp4
        · exact isUnit_shiftedEccentMatrix_of_isStar hstar m K
        · cases hp4 with
          | intro ep4 =>
            exact (isUnit_shiftedEccentMatrix_of_iso ep4 m K).mpr
              (isUnit_shiftedEccentMatrix_pathGraph_four m K)
      rw [Matrix.isUnit_iff_isUnit_det, det_eccentMatrix_eq_of_iso isoP K,
        ← Matrix.isUnit_iff_isUnit_det]
      exact hunit_rhs

/-- Real-entries specialization of **Theorem 6** (`\label{thm:Inv of prod of Trees}`,
`Verson2.tex:2194-2197`), matching the real symmetric eccentricity matrix setting of Section 1. -/
theorem isUnit_eccentMatrix_piBoxProd_trees_real_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).IsTree) :
    IsUnit ((piBoxProd T).eccentMatrix ℝ) ↔
      ∃ i₀ : ι, ((T i₀).IsStar ∨ Nonempty (T i₀ ≃g pathGraph 4)) ∧
        ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2) :=
  isUnit_eccentMatrix_piBoxProd_trees_iff hT ℝ

/-- **Unconditional multi-regime witness theorem**: concrete finite trees and Cartesian products of
trees simultaneously inhabiting all four eccentric-girth values `{0, 3, 4, 6}` of Theorems 2 and 5
together with both the invertible (`S₂ □ P₂`, `P₄ □ P₂`) and singular (`P₅ □ P₂`, `P₃ □ P₃`)
regimes of Lemma 3 and Theorem 6 over `ℝ`. -/
theorem witness_nonvacuity_regimes :
    ((pathGraph 4).IsTree ∧ (pathGraph 4).eccentricGraph.girth = 0) ∧
    ((pathGraph 3).IsTree ∧ (pathGraph 3).eccentricGraph.girth = 3) ∧
    (pathGraph 4 □ pathGraph 3).eccentricGraph.girth = 4 ∧
    (pathGraph 3 □ pathGraph 2).eccentricGraph.girth = 6 ∧
    IsUnit ((pathGraph 3 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) ∧
    IsUnit ((pathGraph 4 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) ∧
    ¬ IsUnit ((pathGraph 5 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) ∧
    ¬ IsUnit ((piBoxProd (fun _ : Fin 2 ↦ pathGraph 3)).eccentMatrix ℝ) := by
  have hT3 : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hT4 : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hT5 : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have hg4 : (pathGraph 4).eccentricGraph.girth = 0 := girth_eccentricGraph_pathGraph_four.1
  have hg3 : (pathGraph 3).eccentricGraph.girth = 3 :=
    hT3.girth_eccentricGraph_eq_three_of_even_diam (by rw [diam_pathGraph]; exact ⟨1, rfl⟩)
  have hg43 : (pathGraph 4 □ pathGraph 3).eccentricGraph.girth = 4 := by
    rw [girth_eccentricGraph_boxProd_pathGraph (by decide) (by decide)]
    split_ifs with h1 h2 h3
    · exfalso; revert h1; decide
    · exfalso; revert h2; decide
    · exfalso; revert h3; decide
    · rfl
  have hstar3 : (pathGraph 3).IsStar := by
    rw [isStar_iff_diam_le_two_of_isTree hT3, diam_pathGraph]
  have hu32 : IsUnit ((pathGraph 3 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) :=
    (isUnit_eccentMatrix_boxProd_boxPower_iff hT3.connected 1 ℝ).mpr
      (isUnit_shiftedEccentMatrix_of_isStar hstar3 1 ℝ)
  have hu42 : IsUnit ((pathGraph 4 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) :=
    (isUnit_eccentMatrix_boxProd_boxPower_iff hT4.connected 1 ℝ).mpr
      (isUnit_shiftedEccentMatrix_pathGraph_four 1 ℝ)
  have hnu52 : ¬ IsUnit ((pathGraph 5 □ boxPower 1 (pathGraph 2)).eccentMatrix ℝ) := by
    refine not_isUnit_eccentMatrix_boxProd_boxPower_pathGraph_two hT5 ?_ ?_ 1 ℝ
    · rw [isStar_iff_diam_le_two_of_isTree hT5, diam_pathGraph]
      decide
    · intro hp4
      cases hp4 with
      | intro e =>
        have hc := Fintype.card_eq.mpr ⟨e.toEquiv⟩
        simp at hc
  have hnu33 : ¬ IsUnit ((piBoxProd (fun _ : Fin 2 ↦ pathGraph 3)).eccentMatrix ℝ) := by
    rw [isUnit_eccentMatrix_piBoxProd_trees_real_iff (fun _ ↦ hT3)]
    rintro ⟨i₀, _, hrem⟩
    have hj : ∃ j : Fin 2, j ≠ i₀ := by
      fin_cases i₀ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨j, hj_ne⟩ := hj
    cases hrem j hj_ne with
    | intro e =>
      have hc := Fintype.card_eq.mpr ⟨e.toEquiv⟩
      simp at hc
  exact ⟨⟨hT4, hg4⟩, ⟨hT3, hg3⟩, hg43, counterexample_grid_eccentricGraph_girth_three_two.2.2.1,
    hu32, hu42, hnu52, hnu33⟩

end Theorem6

end Papers.arxiv_2309_06338
