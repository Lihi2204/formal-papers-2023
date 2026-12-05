module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.SubgraphTree.PerronFrobenius

/-!
# Block-Local `SU(N)` Symmetry and Flavor-Singlet Ground State on a Subgraph Tree

Completes Section III (, Eq. (15)) and Appendix B of Kim and Katsura (`arXiv:2307.09500v1`):
block-local
`SU(N)` raising/lowering operators `treeFlavorRaiseLower`, per-block flavor sectors
`SectorSubspace`/`sectorProj`, the unique `SU(N)` flavor-singlet covering ground state theorem
`subgraphTree_ground_state_fsc`, and the concrete `K_3` witness `exists_subgraphTree_K3`.

## Main declarations

* `treeFlavorRaiseLower`, `fockInner_treeFlavorRaiseLower`,
  `treeFlavorRaiseLower_comm_hubbardOp_singleHole`,
  `treeFlavorRaiseLower_flavorSingletCovering_eq_zero`: block-local `SU(N)` symmetry operators.
* `SectorSubspace`, `sectorProj`: per-block flavor count sectors and orthogonal projectors.
* `subgraphTree_ground_state_fsc`: unique `SU(N)` FSC ground state on a subgraph tree (Eq. (15)).
* `exists_subgraphTree_K3`: concrete `K_3` non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
   (Eq. (15)) and Appendix .

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2307_09500
section GroundState
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

/-- Block-local `SU(N)` flavor raising/lowering operator `∑_{v ∈ N_s(h)} c†_{v,a} c_{v,b}` on
`SingleHoleSubspace` (Section III, line 259 & Appendix B). -/
@[expose] noncomputable def treeFlavorRaiseLower (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) (a b : Fin N) : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦ @dite _ (IsSingleHoleConfig S) (Classical.propDecidable _)
    (fun hS ↦ let c := Classical.choose (existsUnique_singleHoleState_of_isSingleHoleConfig hS)
      ∑ v ∈ T.nMer c.hole s, createOp v a (annihilateOp v b (fockBasis S))) (fun _ ↦ 0)

/-- Action of `treeFlavorRaiseLower T s a b` on a single-hole basis state `fockBasis c.toModeSet`.
-/
theorem treeFlavorRaiseLower_fockBasis (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) (a b : Fin N) (c : SingleHoleState V N) :
    treeFlavorRaiseLower T s a b (fockBasis c.toModeSet) =
      ∑ v ∈ T.nMer c.hole s, createOp v a (annihilateOp v b (fockBasis c.toModeSet)) := by
  classical
  have hS := c.isSingleHoleConfig_toModeSet
  simp only [treeFlavorRaiseLower, Module.Basis.constr_basis, dite_eq_left hS]
  rw [(existsUnique_singleHoleState_of_isSingleHoleConfig hS).unique
    (Classical.choose_spec (existsUnique_singleHoleState_of_isSingleHoleConfig hS)).1 rfl]

private lemma span_singleHole_eq {p : FockSpace V N → Prop} (hp0 : p 0)
    (hpadd : ∀ x y, p x → p y → p (x + y)) (hpsmul : ∀ (r : ℝ) x, p x → p (r • x))
    (hpbasis : ∀ c : SingleHoleState V N, p (fockBasis c.toModeSet))
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) : p ψ :=
  Submodule.span_induction (fun _ ⟨_, hS', heq⟩ ↦ heq ▸ by
    obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS'; exact hpbasis c)
    hp0 (fun _ _ _ _ hx hy ↦ hpadd _ _ hx hy) (fun r _ _ hx ↦ hpsmul r _ hx) hψ

/-- Mutual adjointness of `treeFlavorRaiseLower T s a b` and `treeFlavorRaiseLower T s b a` on
`SingleHoleSubspace`. -/
theorem fockInner_treeFlavorRaiseLower (T : SubgraphTree G N) (s : Fin T.numSubgraphs)
    {a b : Fin N} (hab : a ≠ b) {ψ φ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N))
    (hφ : φ ∈ SingleHoleSubspace (V := V) (N := N)) :
    fockInner (treeFlavorRaiseLower T s a b ψ) φ =
      fockInner ψ (treeFlavorRaiseLower T s b a φ) := by
  classical
  have hne : ∀ (ca cb : SingleHoleState V N) {x y : Fin N}, x ≠ y → ca.hole ≠ cb.hole → ∀ v,
      fockInner (createOp v x (annihilateOp v y (fockBasis ca.toModeSet)))
        (fockBasis cb.toModeSet) = 0 := fun ca cb {x y} hxy hne v ↦ by
    rw [createOp_annihilateOp_same_site ca v hxy]; split_ifs
    · rw [fockInner_fockBasis, ite_eq_right]; exact fun heq ↦ hne
        ((SingleHoleState.hole_setFlavor ca _ x).symm.trans
          (congr_arg SingleHoleState.hole (SingleHoleState.toModeSet_injective heq)))
    · exact fockInner_zero_left _
  have h1 : ∀ c₂ : SingleHoleState V N, fockInner (treeFlavorRaiseLower T s a b ψ)
      (fockBasis c₂.toModeSet) =
      fockInner ψ (treeFlavorRaiseLower T s b a (fockBasis c₂.toModeSet)) := fun c₂ ↦
    span_singleHole_eq (p := fun x ↦ fockInner (treeFlavorRaiseLower T s a b x)
        (fockBasis c₂.toModeSet) =
        fockInner x (treeFlavorRaiseLower T s b a (fockBasis c₂.toModeSet)))
      (by simp) (fun _ _ ha hb ↦ by rw [map_add, fockInner_add_left, fockInner_add_left, ha, hb])
      (fun r _ ha ↦ by rw [map_smul, fockInner_smul_left, fockInner_smul_left, ha]) (fun c₁ ↦ by
        rw [treeFlavorRaiseLower_fockBasis, treeFlavorRaiseLower_fockBasis,
          fockInner_sum_left, fockInner_sum_right]
        by_cases hh : c₁.hole = c₂.hole
        · rw [hh]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [fockInner_createOp, fockInner_symm, ← fockInner_createOp, fockInner_symm]
        · rw [Finset.sum_eq_zero (fun v _ ↦ hne c₁ c₂ hab hh v),
            Finset.sum_eq_zero (fun v _ ↦ (fockInner_symm _ _).trans
              (hne c₂ c₁ hab.symm (Ne.symm hh) v))]) hψ
  exact span_singleHole_eq (p := fun y ↦ fockInner (treeFlavorRaiseLower T s a b ψ) y =
      fockInner ψ (treeFlavorRaiseLower T s b a y)) (by simp)
    (fun _ _ ha hb ↦ by rw [map_add, fockInner_add_right, fockInner_add_right, ha, hb])
    (fun r _ ha ↦ by rw [map_smul, fockInner_smul_right, fockInner_smul_right, ha]) h1 hφ

omit [LinearOrder V] in
private lemma card_toModeSet_filter (st : SingleHoleState V N) (S : Finset V) (hS : st.hole ∉ S)
    {P : V ×ₗ Fin N → Prop} [DecidablePred P]
    (hP : ∀ w d, st.occ w = some d → (P (modeIdx w d) ↔ w ∈ S)) :
    (st.toModeSet.filter P).card = S.card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (ofLex p).1)
    (fun p hp ↦ (hP _ _ ((SingleHoleState.mem_toModeSet st p).mp
      (Finset.mem_filter.mp hp).1)).mp (Finset.mem_filter.mp hp).2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ofLex_inj.mp (Prod.ext heq (Option.some.inj
      (((heq ▸ (SingleHoleState.mem_toModeSet st p₁).mp (Finset.mem_filter.mp hp₁).1)).symm.trans
        ((SingleHoleState.mem_toModeSet st p₂).mp (Finset.mem_filter.mp hp₂).1)))))
    (fun w hw ↦ by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (st.occ_ne_none_of_ne fun h ↦ hS (h ▸ hw))
      exact ⟨modeIdx w d, Finset.mem_filter.mpr
        ⟨(SingleHoleState.mem_toModeSet _ _).mpr hd, (hP w d hd).mpr hw⟩, rfl⟩)

private lemma hop_sign_setFlavor (c : SingleHoleState V N) {y v : V} (hxy : c.hole ≠ y)
    {a : Fin N} (hv_ne : v ≠ c.hole) :
    let cv := c.setFlavor hv_ne a; let hy := c.occ_ne_none_of_ne hxy.symm
    let hy_cv := cv.occ_ne_none_of_ne (i := y)
      (by rw [SingleHoleState.hole_setFlavor]; exact hxy.symm)
    let d := (c.occ y).get (Option.isSome_iff_ne_none.mpr hy)
    let d' := (cv.occ y).get (Option.isSome_iff_ne_none.mpr hy_cv)
    ((-1 : ℝ) ^ ((cv.toModeSet.filter (· < modeIdx y d')).card +
      ((cv.toModeSet.erase (modeIdx y d')).filter (· < modeIdx c.hole d')).card)) =
    ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx y d)).card +
      ((c.toModeSet.erase (modeIdx y d)).filter (· < modeIdx c.hole d)).card)) := by
  classical
  intro cv hy hy_cv d d'
  have hlt : ∀ (st : SingleHoleState V N) {z w : V} {g d₀ : Fin N},
      st.occ z = some g → st.occ w = some d₀ → (modeIdx w d₀ < modeIdx z g ↔ w < z) :=
    fun st {z w g d₀} hzg hw ↦ ⟨fun h ↦ (Prod.lex_iff.mp h).elim id fun ⟨hwz, hdg⟩ ↦ by
      change w = z at hwz; subst hwz; rw [hzg] at hw
      exact absurd (Option.some.inj hw.symm) (ne_of_lt hdg), fun h ↦ Prod.Lex.left _ _ h⟩
  have hc1 : ∀ (st : SingleHoleState V N), st.hole = c.hole → ∀ {g : Fin N}, st.occ y = some g →
      (st.toModeSet.filter (· < modeIdx y g)).card =
        ((Finset.univ.erase c.hole).filter (· < y)).card :=
    fun st hh {g} hg ↦ card_toModeSet_filter st _ (by rw [hh]; simp) fun w d₀ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ ⟨hh ▸ st.ne_hole_of_occ_eq_some hw, (hlt st hg hw).mp h⟩,
        fun h ↦ (hlt st hg hw).mpr h.2⟩
  have hc2 : ∀ (st : SingleHoleState V N), st.hole = c.hole → ∀ {g : Fin N}, st.occ y = some g →
      ((st.toModeSet.erase (modeIdx y g)).filter (· < modeIdx c.hole g)).card =
        (((Finset.univ.erase y).erase c.hole).filter (· < c.hole)).card := fun st hh {g} hg ↦ by
    rw [show (st.toModeSet.erase (modeIdx y g)).filter (· < modeIdx c.hole g) =
        st.toModeSet.filter (fun p ↦ p ≠ modeIdx y g ∧ p < modeIdx c.hole g) from by
      ext p; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
    refine card_toModeSet_filter st _ (by rw [hh]; simp) fun w d₀ hw ↦ ?_
    have hw_ne : w ≠ c.hole := hh ▸ st.ne_hole_of_occ_eq_some hw
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, and_assoc]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hw_ne, fun hwy ↦ hne (by
        subst hwy; rw [hg] at hw; exact congr_arg (modeIdx w) (Option.some.inj hw.symm)),
      (Prod.lex_iff.mp h).elim id fun h' ↦ absurd h'.1 hw_ne⟩,
      fun ⟨_, hwy, h⟩ ↦ ⟨fun heq ↦ hwy (congr_arg (fun q ↦ (ofLex q).1) heq),
        Prod.Lex.left _ _ h⟩⟩
  rw [hc1 cv (SingleHoleState.hole_setFlavor c hv_ne a) (Option.some_get _).symm,
    hc2 cv (SingleHoleState.hole_setFlavor c hv_ne a) (Option.some_get _).symm,
    hc1 c rfl (Option.some_get _).symm, hc2 c rfl (Option.some_get _).symm]

/-- `treeFlavorRaiseLower T s a b` (`a ≠ b`) commutes with `hubbardOp G params` on
`SingleHoleSubspace`. -/
theorem treeFlavorRaiseLower_comm_hubbardOp_singleHole (T : SubgraphTree G N)
    (params : HubbardParams G) (s : Fin T.numSubgraphs) {a b : Fin N} (hab : a ≠ b)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    treeFlavorRaiseLower T s a b (hubbardOp G params ψ) =
      hubbardOp G params (treeFlavorRaiseLower T s a b ψ) := by
  classical
  refine span_singleHole_eq (p := fun x ↦ treeFlavorRaiseLower T s a b (hubbardOp G params x) =
      hubbardOp G params (treeFlavorRaiseLower T s a b x))
    (by simp) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun r _ hx ↦ by simp only [map_smul, hx]) (fun c ↦ ?_) hψ
  have hsingle := c.isSingleHoleConfig_toModeSet.1
  have hocc : ∀ {v : V} (hv : v ≠ c.hole),
      occProfile (c.setFlavor hv a).toModeSet = occProfile c.toModeSet := fun {v} hv ↦ by
    ext w; change ((c.setFlavor hv a).toModeSet.filter (fun p ↦ (ofLex p).1 = w)).card =
      (c.toModeSet.filter (fun p ↦ (ofLex p).1 = w)).card
    let S : Finset V := if w = c.hole then ∅ else {w}
    have hc : ∀ (st : SingleHoleState V N), st.hole = c.hole →
        (st.toModeSet.filter (fun p ↦ (ofLex p).1 = w)).card = S.card := fun st hst ↦
      card_toModeSet_filter st S (by rw [hst]; dsimp [S]; split_ifs with h <;> simp [Ne.symm, h])
        fun u d hu ↦ by
          have huc : u ≠ c.hole := hst ▸ st.ne_hole_of_occ_eq_some hu
          dsimp [S]; split_ifs with hwc <;>
            simp [show (ofLex (modeIdx u d)).1 = u from rfl, hwc, huc]
    rw [hc _ (SingleHoleState.hole_setFlavor c hv a), hc _ rfl]
  have hmap : ∀ f : Module.End ℝ (FockSpace V N),
      f (treeFlavorRaiseLower T s a b (fockBasis c.toModeSet)) = ∑ v ∈ T.nMer c.hole s,
        if hv : c.occ v = some b then
          f (fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet) else 0 := fun f ↦ by
    rw [treeFlavorRaiseLower_fockBasis, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [createOp_annihilateOp_same_site c v hab]; split_ifs <;> simp
  have hhop : ∀ (x y : V) (hadj : G.Adj x y) (hx : c.hole = x),
      let hy := c.occ_ne_none_of_ne (hx ▸ (G.ne_of_adj hadj).symm)
      let d := (c.occ y).get (Option.isSome_iff_ne_none.mpr hy)
      let sgn := (-params.t x y) * ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx y d)).card +
        ((c.toModeSet.erase (modeIdx y d)).filter (· < modeIdx x d)).card))
      treeFlavorRaiseLower T s a b (sgn • fockBasis (c.hop hy hx).toModeSet) =
        ∑ v ∈ T.nMer c.hole s, if hv : c.occ v = some b then projHoppingOp params.t x y
          (fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet) else 0 := by
    intro x y hadj hx; subst hx; dsimp only; have hxy : c.hole ≠ y := G.ne_of_adj hadj
    have hy : c.occ y ≠ none := c.occ_ne_none_of_ne hxy.symm
    set d := (c.occ y).get (Option.isSome_iff_ne_none.mpr hy); set c' := c.hop hy rfl
    rw [map_smul, treeFlavorRaiseLower_fockBasis, c.hole_hop hy rfl]
    simp_rw [createOp_annihilateOp_same_site c' _ hab]
    obtain ⟨s₀, hs₀, huniq₀⟩ := T.edge_unique_block hadj
    have hy₀ : y ∈ T.nMer c.hole s₀ :=
      T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hs₀.1]; exact hxy.symm, hs₀.2⟩
    have hm : ∀ (v v' : V) (hv_ne : v ≠ c.hole) (hv'_ne : v' ≠ c'.hole)
        (_ : c'.occ v' = some b ↔ c.occ v = some b)
        (_ : (v = y ∧ v' = c.hole) ∨ (v = v' ∧ v ≠ c.hole ∧ v ≠ y)),
        ((-params.t c.hole y) * ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx y d)).card +
          ((c.toModeSet.erase (modeIdx y d)).filter (· < modeIdx c.hole d)).card))) •
          (if hv' : c'.occ v' = some b then
            fockBasis (c'.setFlavor (c'.ne_hole_of_occ_eq_some hv') a).toModeSet else 0) =
        (if hv : c.occ v = some b then projHoppingOp params.t c.hole y
          (fockBasis (c.setFlavor hv_ne a).toModeSet) else 0) := by
      intro v v' hv_ne hv'_ne hocc hcases; rw [smul_dite, smul_zero]; by_cases hv : c.occ v = some b
      · rw [dite_eq_left (hocc.mpr hv), dite_eq_left hv,
          projHoppingOp_fockBasis_singleHole params.t hxy (c.setFlavor hv_ne a),
          dite_eq_left (SingleHoleState.hole_setFlavor c hv_ne a)]
        dsimp only; rw [hop_sign_setFlavor c hxy hv_ne,
          SingleHoleState.toModeSet_setFlavor_hop c hxy hy hv_ne _ hcases]
      · rw [dite_eq_right (fun h ↦ hv (hocc.mp h)), dite_eq_right hv]
    have hs_eq : ∀ {v : V} (hvx : v ≠ c.hole) (hvy : v ≠ y), _ = _ := fun {v} hvx hvy ↦
      hm v v hvx (by rw [c.hole_hop hy rfl]; exact hvy)
        (by simp [c', SingleHoleState.occ_hop_of_ne c hy rfl hvx hvy]) (Or.inr ⟨rfl, hvx, hvy⟩)
    by_cases hs : s = s₀
    · subst hs; rw [T.nMer_eq_of_adj_self hadj hs₀,
        Finset.sum_insert (fun h ↦ T.hole_notMem_nMer c.hole s (Finset.mem_of_mem_erase h)),
        ← Finset.insert_erase hy₀, Finset.sum_insert (Finset.notMem_erase y _), smul_add,
        Finset.smul_sum, Finset.erase_insert (Finset.notMem_erase y _)]
      exact congr_arg₂ (· + ·) (hm y c.hole hxy.symm (by rw [c.hole_hop hy rfl]; exact hxy)
          (by simp [c', SingleHoleState.occ_hop_target]) (Or.inl ⟨rfl, rfl⟩))
        (Finset.sum_congr rfl fun v hv ↦ hs_eq (fun h ↦ T.hole_notMem_nMer _ s
          (h ▸ Finset.mem_of_mem_erase hv)) (Finset.mem_erase.mp hv).1)
    · have hnm := T.nMer_eq_of_adj_of_ne hadj (fun hm ↦ hs (huniq₀ s hm))
      rw [← hnm, Finset.smul_sum]; exact Finset.sum_congr rfl fun v hv ↦ hs_eq
        (fun h ↦ by rw [h] at hv; exact T.hole_notMem_nMer _ s hv)
        (fun h ↦ by rw [h] at hv; exact Finset.disjoint_left.mp (T.disjoint_nMer c.hole hs) hv hy₀)
  rw [hubbardOp_def, LinearMap.add_apply, LinearMap.add_apply, map_add]; congr 1
  · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]; congr 1
    simp only [LinearMap.sum_apply,
      apply_ite (fun f : Module.End ℝ (FockSpace V N) ↦ f (fockBasis c.toModeSet)),
      LinearMap.zero_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : G.Adj u w
    · have huw := G.ne_of_adj hadj
      rw [ite_eq_left hadj, ite_eq_left hadj, projHoppingOp_fockBasis_singleHole params.t huw c]
      by_cases hcu : c.hole = u
      · rw [dite_eq_left hcu, hhop u w hadj hcu, hmap]
      · rw [dite_eq_right hcu]; by_cases hcw : c.hole = w
        · rw [dite_eq_left hcw]; dsimp only; rw [projHoppingOp_comm params.t_symm u w]
          have h1 := hhop w u hadj.symm hcw; conv_lhs => rw [params.t_symm u w]
          rw [h1, hmap]
        · rw [dite_eq_right hcw, map_zero, hmap]; symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
          split_ifs with hv
          · rw [projHoppingOp_fockBasis_singleHole params.t huw _,
              dite_eq_right (fun h ↦ hcu ((SingleHoleState.hole_setFlavor c _ a).symm.trans h)),
              dite_eq_right (fun h ↦ hcw ((SingleHoleState.hole_setFlavor c _ a).symm.trans h))]
          · rfl
    · rw [ite_eq_right hadj, ite_eq_right hadj, LinearMap.zero_apply, map_zero]
  · rw [hmap (gutzwillerProj ∘ₗ densityInteractionOp params.Vpot ∘ₗ gutzwillerProj)]
    dsimp only [LinearMap.comp_apply]
    rw [gutzwillerProj_fockBasis, ite_eq_left hsingle, densityInteractionOp_fockBasis, map_smul,
      gutzwillerProj_fockBasis, ite_eq_left hsingle, map_smul,
      treeFlavorRaiseLower_fockBasis, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [createOp_annihilateOp_same_site c v hab]; split_ifs with hv
    · have hs1 := (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).isSingleHoleConfig_toModeSet.1
      rw [gutzwillerProj_fockBasis, ite_eq_left hs1, densityInteractionOp_fockBasis, map_smul,
        gutzwillerProj_fockBasis, ite_eq_left hs1, hocc]
    · simp

omit [Fintype V] in
private lemma permSingleHoleState_occ_particle {numSubgraphs : ℕ}
    (e : Fin (N * numSubgraphs + 1) ≃o V) (σ : Equiv.Perm (Fin (N * numSubgraphs + 1)))
    (s : Fin numSubgraphs) (d : Fin N) :
    (permSingleHoleState e (treeFlavor N numSubgraphs) σ).occ
      (e (σ.symm (treeParticleIdx s d))) = some d := by
  rw [permSingleHoleState_occ, e.symm_apply_apply, σ.apply_symm_apply,
    show treeParticleIdx s d = (treeParticlePred s d).succ from rfl, Fin.cases_succ]
  exact congr_arg some (treeFlavor_treeParticleIdx_pred s d)

/-- Every block-local raising/lowering operator `treeFlavorRaiseLower T s a b` (`a ≠ b`)
annihilates every `SU(N)` flavor-singlet covering state `flavorSingletCovering T e i`. -/
theorem treeFlavorRaiseLower_flavorSingletCovering_eq_zero (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1))
    (s : Fin T.numSubgraphs) {a b : Fin N} (hab : a ≠ b) :
    treeFlavorRaiseLower T s a b (flavorSingletCovering T e i) = 0 := by
  classical
  let F : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) → FockSpace V N := fun σ ↦
    treeFlavorRaiseLower T s a b (@ite _ (IsTreeBlockBalanced T e σ ∧ σ i = 0)
      (Classical.propDecidable _) (signedPermState e (treeFlavor N T.numSubgraphs) σ) 0)
  rw [flavorSingletCovering_def, map_smul, map_sum]
  let g := Equiv.swap (treeParticleIdx s a) (treeParticleIdx s b)
  have hinj : ∀ {s₁ s₂ : Fin T.numSubgraphs} {d₁ d₂ : Fin N},
      treeParticleIdx s₁ d₁ = treeParticleIdx s₂ d₂ → s₁ = s₂ ∧ d₁ = d₂ := fun h ↦
    Prod.ext_iff.mp (treeParticleIdx_injective (a₁ := (_, _)) (a₂ := (_, _)) h)
  have hg_part : ∀ s' d, g (treeParticleIdx s' d) =
      if s' = s then treeParticleIdx s (Equiv.swap a b d) else treeParticleIdx s' d := fun s' d ↦ by
    by_cases hs' : s' = s
    · subst hs'; rw [ite_eq_left rfl]; by_cases hda : d = a
      · subst hda; simp [g]
      · by_cases hdb : d = b
        · subst hdb; simp [g]
        · exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hda (hinj h).2)
            (fun h ↦ hdb (hinj h).2)).trans
            (congr_arg _ (Equiv.swap_apply_of_ne_of_ne hda hdb).symm)
    · rw [ite_eq_right hs',
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hs' (hinj h).1) (fun h ↦ hs' (hinj h).1)]
  have hg0 : g 0 = 0 := Equiv.swap_apply_of_ne_of_ne
    (treeParticleIdx_ne_zero s a).symm (treeParticleIdx_ne_zero s b).symm
  have hsigned : ∀ σ : TreePerm T e,
      let c := permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1
      treeFlavorRaiseLower T s a b (fockBasis c.toModeSet) = fockBasis (c.setFlavor (fun h ↦
        treeParticleIdx_ne_zero s b (σ.1.symm.injective (e.injective
          (permSingleHoleState_hole e _ σ.1 ▸ h)))) a).toModeSet := fun σ ↦ by
    dsimp only; set c := permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1
    let vb := e (σ.1.symm (treeParticleIdx s b))
    have hvb_mem : vb ∈ T.nMer c.hole s := by rw [permSingleHoleState_hole]; exact σ.2 s b
    have hvb_occ : c.occ vb = some b := permSingleHoleState_occ_particle e σ.1 s b
    rw [treeFlavorRaiseLower_fockBasis, Finset.sum_eq_single vb (fun w hw hne ↦ by
        rw [createOp_annihilateOp_same_site c w hab, dite_eq_right fun h ↦ hne
          ((isTreeBalancedConfig_permSingleHoleState T e σ s b).unique ⟨hw, h⟩ ⟨hvb_mem, hvb_occ⟩)])
      (fun h ↦ absurd hvb_mem h), createOp_annihilateOp_same_site c vb hab, dite_eq_left hvb_occ]
  have hterm : ∀ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)), F (g * σ) = - F σ := fun σ ↦ by
    have h0_eq : (g * σ).symm 0 = σ.symm 0 := by
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, hg0]
    have hm : ∀ s' d, (g * σ).symm (treeParticleIdx s' d) = σ.symm
        (if s' = s then treeParticleIdx s (Equiv.swap a b d) else treeParticleIdx s' d) :=
      fun s' d ↦ by rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, hg_part]
    have hbal_iff : IsTreeBlockBalanced T e (g * σ) ↔ IsTreeBlockBalanced T e σ := by
      refine ⟨fun h s' d ↦ ?_, fun h s' d ↦ ?_⟩ <;> [skip; rw [hm, h0_eq]] <;>
        by_cases hs' : s' = s <;> [subst hs'; skip; subst hs'; skip]
      · simpa [hm, h0_eq] using h s' (Equiv.swap a b d)
      · simpa [hm, h0_eq, hs'] using h s' d
      · simpa using h s' (Equiv.swap a b d)
      · simp [hs', h s' d]
    have hi_iff : (g * σ) i = 0 ↔ σ i = 0 := by
      rw [← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply, h0_eq]
    by_cases hc : IsTreeBlockBalanced T e σ ∧ σ i = 0
    · dsimp only [F]; rw [ite_eq_left ⟨hbal_iff.mpr hc.1, hi_iff.mpr hc.2⟩, ite_eq_left hc]
      have hsign_fac : permSignFactor (g * σ) = - permSignFactor σ := by
        rw [permSignFactor_def, permSignFactor_def, h0_eq, map_mul,
          Equiv.Perm.sign_swap (fun h ↦ hab (hinj h).2), neg_one_mul, Units.val_neg, Int.cast_neg]
        ring
      rw [signedPermState_def, signedPermState_def, hsign_fac, neg_smul, map_neg, map_smul,
        map_smul, hsigned ⟨g * σ, hbal_iff.mpr hc.1⟩, hsigned ⟨σ, hc.1⟩]
      congr 2; refine congr_arg fockBasis
        (congr_arg SingleHoleState.toModeSet (SingleHoleState.ext (funext fun w ↦ ?_)))
      let va := e (σ.symm (treeParticleIdx s a)); let vb := e (σ.symm (treeParticleIdx s b))
      have hva_eq : e ((g * σ).symm (treeParticleIdx s b)) = va := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
          show g (treeParticleIdx s b) = treeParticleIdx s a from Equiv.swap_apply_right _ _]
      have hvb_eq : e ((g * σ).symm (treeParticleIdx s a)) = vb := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
          show g (treeParticleIdx s a) = treeParticleIdx s b from Equiv.swap_apply_left _ _]
      have hvab : va ≠ vb := fun h ↦ hab (hinj (σ.symm.injective (e.injective h))).2
      by_cases hwa : w = va
      · subst hwa; rw [SingleHoleState.occ_setFlavor_of_ne _ _ hvab,
          permSingleHoleState_occ_particle e σ s a]
        change ((permSingleHoleState e _ (g * σ)).setFlavor _ a).occ va = _
        rw [← hva_eq, SingleHoleState.occ_setFlavor_self]
      · by_cases hwb : w = vb
        · subst hwb; rw [SingleHoleState.occ_setFlavor_of_ne _ _ (hva_eq ▸ hvab.symm),
            SingleHoleState.occ_setFlavor_self, ← hvb_eq,
            permSingleHoleState_occ_particle e (g * σ) s a]
        · have hne : ∀ x, w ≠ e (σ.symm x) → σ (e.symm w) ≠ x := fun x hx h ↦
            hx (by simpa using congr_arg (fun y ↦ e (σ.symm y)) h)
          rw [SingleHoleState.occ_setFlavor_of_ne _ _ (hva_eq ▸ hwa),
            SingleHoleState.occ_setFlavor_of_ne _ _ hwb, permSingleHoleState_occ,
            permSingleHoleState_occ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (hne _ hwa) (hne _ hwb)]
    · dsimp only [F]; rw [ite_eq_right (fun h ↦ hc ⟨hbal_iff.mp h.1, hi_iff.mp h.2⟩),
        ite_eq_right hc, map_zero, neg_zero]
  have hreindex : (∑ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)), F (g * σ)) =
      ∑ τ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)), F τ := Equiv.sum_comp (Equiv.mulLeft g) F
  simp_rw [hterm, Finset.sum_neg_distrib] at hreindex
  have h2 : (2 : ℝ) • ∑ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)), F σ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr hreindex
  change _ • ∑ σ, F σ = 0; rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, smul_zero]

/-- Subspace of single-hole states with prescribed per-block flavor counts
`κ : Fin T.numSubgraphs → Fin N → ℕ`. -/
@[expose] noncomputable def SectorSubspace (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ {fockBasis c.toModeSet | (c : SingleHoleState V N)
    (_ : ∀ s a, treeBlockFlavorCount T c s a = κ s a)}

/-- Definitional expansion of `SectorSubspace`. -/
theorem SectorSubspace_def (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) :
    SectorSubspace (V := V) T κ = Submodule.span ℝ {fockBasis c.toModeSet |
      (c : SingleHoleState V N) (_ : ∀ s a, treeBlockFlavorCount T c s a = κ s a)} := rfl

/-- Orthogonal projector onto `SectorSubspace T κ` in the Fock basis. -/
@[expose] noncomputable def sectorProj (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦ @ite _ (IsSingleHoleConfig S ∧ ∃ c : SingleHoleState V N,
    c.toModeSet = S ∧ ∀ s a, treeBlockFlavorCount T c s a = κ s a)
    (Classical.propDecidable _) (fockBasis S) 0

/-- Definitional expansion of `sectorProj`. -/
theorem sectorProj_def (T : SubgraphTree G N) (κ : Fin T.numSubgraphs → Fin N → ℕ) :
    sectorProj (V := V) T κ = fockBasis.constr ℝ fun S ↦
      @ite _ (IsSingleHoleConfig S ∧ ∃ c : SingleHoleState V N,
        c.toModeSet = S ∧ ∀ s a, treeBlockFlavorCount T c s a = κ s a)
        (Classical.propDecidable _) (fockBasis S) 0 := rfl

/-- Action of `sectorProj T κ` on a single-hole Fock basis vector `fockBasis c.toModeSet`. -/
theorem sectorProj_fockBasis_singleHole (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) (c : SingleHoleState V N) :
    sectorProj T κ (fockBasis c.toModeSet) = @ite _ (∀ s a, treeBlockFlavorCount T c s a = κ s a)
      (Classical.propDecidable _) (fockBasis c.toModeSet) 0 := by
  classical
  rw [sectorProj, fockBasis.constr_basis]; by_cases hκ : ∀ s a, treeBlockFlavorCount T c s a = κ s a
  · rw [ite_eq_left ⟨c.isSingleHoleConfig_toModeSet, ⟨c, rfl, hκ⟩⟩, ite_eq_left hκ]
  · exact (ite_eq_right fun ⟨_, c', hc', hκ'⟩ ↦
      hκ ((c.toModeSet_injective hc'.symm) ▸ hκ')).trans (ite_eq_right hκ).symm

/-- Every vector in the image of `sectorProj T κ` belongs to `SectorSubspace T κ`. -/
theorem sectorProj_mem_sectorSubspace (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) (ψ : FockSpace V N) :
    sectorProj T κ ψ ∈ SectorSubspace T κ := by
  classical
  rw [← fockBasis.sum_repr ψ, map_sum]; refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [map_smul, sectorProj, fockBasis.constr_basis]; split_ifs with h
  · obtain ⟨_, c, rfl, hκ⟩ := h; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hκ, rfl⟩)
  · simp

private lemma sectorSubspace_le_singleHoleSubspace (T : SubgraphTree G N)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) : SectorSubspace T κ ≤ SingleHoleSubspace :=
  Submodule.span_le.mpr fun _ ⟨c, _, heq⟩ ↦ heq ▸
    Submodule.subset_span ⟨c.toModeSet, c.isSingleHoleConfig_toModeSet, rfl⟩

private lemma treeBalanced_var (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    {v : TreePerm T e → ℝ} (hv_pos : ∀ σ, 0 < v σ) {E₀ : ℝ}
    (hHv : hubbardTreeMatrix T params e *ᵥ v = E₀ • v) :
    let ψ_tree : FockSpace V N :=
      ∑ σ : TreePerm T e, v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1
    ∀ φ ∈ TreeBalancedSubspace T,
      E₀ * fockInner φ φ ≤ fockInner φ (hubbardOp G params φ) ∧
      (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (hubbardOp G params φ) →
        ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree) := by
  intro ψ_tree φ hφ; have hMetz := neg_hubbardTreeMatrix_isMetzler T params e
  let w : TreePerm T e → ℝ := fun σ ↦ (treeBalancedBasis T e).repr ⟨φ, hφ⟩ σ
  have hφ_exp :
      φ = ∑ σ : TreePerm T e, w σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1 := by
    have h1 := congr_arg Subtype.val ((treeBalancedBasis T e).sum_repr ⟨φ, hφ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
    exact h1.symm
  have hnorm : fockInner φ φ = ∑ σ : TreePerm T e, w σ ^ 2 := by
    conv_lhs => rw [hφ_exp]; rw [fockInner_sum_left]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fockInner_smul_left, fockInner_sum_right, Finset.sum_eq_single σ (fun τ _ hne ↦ by
        rw [fockInner_smul_right, fockInner_signedPermState T e σ τ, ite_eq_right hne.symm,
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ σ) h),
      fockInner_smul_right, fockInner_signedPermState T e σ σ, ite_eq_left rfl, mul_one, sq]
  have hexp : fockInner φ (hubbardOp G params φ) =
      ∑ σ : TreePerm T e, ∑ τ : TreePerm T e, w σ * hubbardTreeMatrix T params e σ τ * w τ := by
    conv_lhs => rw [hφ_exp]; rw [fockInner_sum_left]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fockInner_smul_left, map_sum, fockInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, fockInner_smul_right, ← hubbardTreeMatrix_eq_fockInner T params e σ τ]; ring
  have hdir : fockInner φ (hubbardOp G params φ) - E₀ * fockInner φ φ =
      (1 / 2) * ∑ σ : TreePerm T e, ∑ τ : TreePerm T e,
        (-hubbardTreeMatrix T params e σ τ) * v σ * v τ * (w σ / v σ - w τ / v τ) ^ 2 := by
    rw [hexp, hnorm]; have hsymm := hubbardTreeMatrix_symm T params e
    have hexp1 : ∀ σ τ, (-hubbardTreeMatrix T params e σ τ) * v σ * v τ *
        (w σ / v σ - w τ / v τ) ^ 2 =
        (-hubbardTreeMatrix T params e σ τ * v τ / v σ) * w σ ^ 2 +
        (-hubbardTreeMatrix T params e τ σ * v σ / v τ) * w τ ^ 2 +
        2 * (w σ * hubbardTreeMatrix T params e σ τ * w τ) := fun σ τ ↦ by
      have h1 := (hv_pos σ).ne'; have h2 := (hv_pos τ).ne'; rw [hsymm τ σ]; field_simp; ring
    have hs1 : (∑ σ, ∑ τ, (-hubbardTreeMatrix T params e σ τ * v τ / v σ) * w σ ^ 2) =
        -E₀ * ∑ σ, w σ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
      have hrow := congr_fun hHv σ; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul] at hrow; have hvσ := (hv_pos σ).ne'
      rw [← Finset.sum_div, show (∑ τ, -hubbardTreeMatrix T params e σ τ * v τ) =
        -(∑ τ, hubbardTreeMatrix T params e σ τ * v τ) by
          simp [Finset.sum_neg_distrib, neg_mul], hrow]; field_simp
    have hs2 : (∑ σ, ∑ τ, (-hubbardTreeMatrix T params e τ σ * v σ / v τ) * w τ ^ 2) =
        -E₀ * ∑ τ, w τ ^ 2 := by rw [Finset.sum_comm]; exact hs1
    simp_rw [hexp1, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hs1, hs2]; ring
  have hnonneg : ∀ σ ∈ (Finset.univ : Finset (TreePerm T e)), 0 ≤ ∑ τ : TreePerm T e,
      (-hubbardTreeMatrix T params e σ τ) * v σ * v τ * (w σ / v σ - w τ / v τ) ^ 2 :=
    fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ by
      by_cases hστ : σ = τ
      · subst hστ; simp
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hMetz σ τ hστ) (hv_pos σ).le) (hv_pos τ).le)
          (sq_nonneg _)
  refine ⟨by have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Finset.sum_nonneg hnonneg)
             rw [← hdir] at hnn; linarith, fun hφ0 heq ↦ ?_⟩
  have hsub0 : fockInner φ (hubbardOp G params φ) - E₀ * fockInner φ φ = 0 := by linarith
  rw [hdir, mul_eq_zero] at hsub0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hsub0.resolve_left (by norm_num))
  have hstep_eq : ∀ {σ τ : TreePerm T e}, TreeHopStep T e σ τ → w σ / v σ = w τ / v τ := by
    intro σ τ hstep; have hne : σ ≠ τ := by
      rintro rfl; obtain ⟨u, hadj, hτ_eq⟩ := hstep
      have h1 := Equiv.congr_fun (mul_left_cancel (by simpa using hτ_eq.symm :
        σ.1 * 1 = σ.1 * Equiv.swap (e.symm u) (σ.1.symm 0))) (σ.1.symm 0)
      rw [Equiv.Perm.one_apply, Equiv.swap_apply_right] at h1
      exact G.ne_of_adj hadj (by simpa using congr_arg e h1)
    have hτ0 := (Finset.sum_eq_zero_iff_of_nonneg (fun τ' _ ↦ by
      by_cases h : σ = τ'
      · subst h; simp
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hMetz σ τ' h) (hv_pos σ).le) (hv_pos τ').le)
          (sq_nonneg _))).mp (hz σ (Finset.mem_univ σ)) τ (Finset.mem_univ τ)
    have hnegH : 0 < -hubbardTreeMatrix T params e σ τ := by
      rw [hubbardTreeMatrix_of_ne T params e hne, ite_eq_left hstep.symm, neg_neg]
      obtain ⟨u, hadj, hσ_eq⟩ := hstep.symm
      have hσ0 : e (σ.1.symm 0) = u := by rw [hσ_eq, Equiv.Perm.mul_def]; simp
      rw [hσ0]; exact params.t_pos hadj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hτ0).resolve_left
      (mul_pos (mul_pos hnegH (hv_pos σ)) (hv_pos τ)).ne'))
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (TreePerm T e)); let c : ℝ := w σ₀ / v σ₀
  have hw_eq : ∀ σ : TreePerm T e, w σ = c * v σ := fun σ ↦ (div_eq_iff (hv_pos σ).ne').mp (by
    induction treeHopStep_reflTransGen T e σ₀ σ with
    | refl => rfl
    | @tail _ _ _ hstep ih => exact (hstep_eq hstep).symm.trans ih)
  have hφ_c : φ = c • ψ_tree := by
    rw [hφ_exp]; simp_rw [hw_eq, mul_smul, ← Finset.smul_sum]; rfl
  exact ⟨c, fun h ↦ hφ0 (by rw [hφ_c, h, zero_smul]), hφ_c⟩

private lemma sector_var_ind (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (E₀ : ℝ) (A : Fin (N * T.numSubgraphs + 1) → ℝ)
    (ψ_tree : FockSpace V N) (hψ_eq : (∑ i, A i • flavorSingletCovering T e i) = ψ_tree)
    (hbal_var : ∀ φ ∈ TreeBalancedSubspace T,
      E₀ * fockInner φ φ ≤ fockInner φ (hubbardOp G params φ) ∧
      (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (hubbardOp G params φ) →
        ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree)) :
    let κ_bal : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun _ _ ↦
      ⟨1, by have := T.two_le_flavors; omega⟩
    ∀ (M : ℕ) (κ : Fin T.numSubgraphs → Fin N → Fin (N + 1)),
      (∑ s : Fin T.numSubgraphs, ∑ a : Fin N, (κ s a).val ^ 2) = M →
      ∀ φ ∈ SectorSubspace T (fun s a ↦ (κ s a).val),
        E₀ * fockInner φ φ ≤ fockInner φ (hubbardOp G params φ) ∧
        (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (hubbardOp G params φ) →
          κ = κ_bal ∧ ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree) := by
  intro κ_bal M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro κ hM φ hφ; by_cases hκ_bal : κ = κ_bal
    · subst hκ_bal
      have hbal : φ ∈ TreeBalancedSubspace T := (Submodule.span_le.mpr (by
        rintro _ ⟨c, hκ, rfl⟩
        exact Submodule.subset_span ⟨c, (isTreeBalancedConfig_iff_count T c).mpr hκ, rfl⟩)) hφ
      obtain ⟨hle, heq⟩ := hbal_var φ hbal; exact ⟨hle, fun hφ0 h0 ↦ ⟨rfl, heq hφ0 h0⟩⟩
    · by_cases hφ0 : φ = 0
      · subst hφ0; simp
      · obtain ⟨c₀, hc₀⟩ : ∃ c : SingleHoleState V N,
            ∀ s a, treeBlockFlavorCount T c s a = (κ s a).val := by
          by_contra hnone; push Not at hnone
          rw [SectorSubspace, show {fockBasis c.toModeSet | (c : SingleHoleState V N)
            (_ : ∀ s a, treeBlockFlavorCount T c s a = (κ s a).val)} = ∅ from
              Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ by
                obtain ⟨s, a, hsa⟩ := hnone c; exact hsa (hc s a),
            Submodule.span_empty, Submodule.mem_bot] at hφ; exact hφ0 hφ
        obtain ⟨s₀, a₀, ha₀⟩ : ∃ s₀ a₀, (κ s₀ a₀).val ≠ 1 := by
          by_contra hall; push Not at hall
          exact hκ_bal (funext fun s ↦ funext fun a ↦ Fin.ext (hall s a))
        have hsum := treeBlockFlavorCount_sum T c₀ s₀; simp_rw [hc₀ s₀] at hsum
        obtain ⟨a, ha0⟩ : ∃ a : Fin N, (κ s₀ a).val = 0 := by
          by_contra hall; push Not at hall
          have hlt := Finset.sum_lt_sum (f := fun _ : Fin N ↦ 1) (g := fun a ↦ (κ s₀ a).val)
            (fun a _ ↦ Nat.pos_of_ne_zero (hall a))
            ⟨a₀, Finset.mem_univ a₀, lt_of_le_of_ne (Nat.pos_of_ne_zero (hall a₀)) ha₀.symm⟩
          simp [hsum] at hlt
        obtain ⟨b, hb2⟩ : ∃ b : Fin N, 2 ≤ (κ s₀ b).val := by
          by_contra hall2; push Not at hall2
          have hle : ∑ b : Fin N, (κ s₀ b).val ≤ (Finset.univ.erase a : Finset (Fin N)).card := by
            rw [← Finset.insert_erase (Finset.mem_univ a),
              Finset.sum_insert (Finset.notMem_erase a _), ha0, zero_add]
            exact (Finset.sum_le_sum (g := fun _ : Fin N ↦ 1) fun b _ ↦ by
              have := hall2 b; omega).trans (by simp)
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin] at hle; have := Fin.pos a; omega
        have hab : a ≠ b := fun h ↦ by subst h; omega
        let κ' : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun s d ↦
          if s = s₀ ∧ d = a then ⟨1, by have := T.two_le_flavors; omega⟩
          else if s = s₀ ∧ d = b then ⟨(κ s d).val - 1, by omega⟩ else κ s d
        have hκ'_val : (fun s d ↦ (κ' s d).val) = fun s d ↦ if s = s₀ ∧ d = a then (κ s d).val + 1
            else if s = s₀ ∧ d = b then (κ s d).val - 1 else (κ s d).val := by
          ext s d; dsimp only [κ']; split_ifs with h1 _ <;> [rw [h1.1, h1.2, ha0]; rfl; rfl]
        let φ' := treeFlavorRaiseLower T s₀ a b φ
        have hφ'_mem : φ' ∈ SectorSubspace T (fun s d ↦ (κ' s d).val) := by
          rw [hκ'_val]
          refine Submodule.span_induction (p := fun x _ ↦
              treeFlavorRaiseLower T s₀ a b x ∈ SectorSubspace T (fun s d ↦
                if s = s₀ ∧ d = a then (κ s d).val + 1
                else if s = s₀ ∧ d = b then (κ s d).val - 1 else (κ s d).val)) ?_ (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
            (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hφ
          rintro _ ⟨c, hκ, rfl⟩; rw [treeFlavorRaiseLower_fockBasis]
          refine Submodule.sum_mem _ fun v hv_nmer ↦ ?_
          rw [createOp_annihilateOp_same_site c v hab]; split_ifs with hvb
          · refine Submodule.subset_span
              ⟨c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a, fun s d ↦ ?_, rfl⟩
            change _ = (if s = s₀ ∧ d = a then (κ s d).val + 1
              else if s = s₀ ∧ d = b then (κ s d).val - 1 else (κ s d).val)
            have hκsd : treeBlockFlavorCount T c s d = (κ s d).val := hκ s d
            rw [← hκsd]; let cv := c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a
            have hcv_hole : cv.hole = c.hole := SingleHoleState.hole_setFlavor c _ a
            by_cases hs : s = s₀
            · subst hs
              have hsp : ∀ st : SingleHoleState V N, st.hole = c.hole →
                  treeBlockFlavorCount T st s d = (if st.occ v = some d then 1 else 0) +
                    (((T.nMer c.hole s).erase v).filter (fun w ↦ st.occ w = some d)).card :=
                fun st hst ↦ by
                  change ((T.nMer st.hole s).filter _).card = _
                  rw [hst, ← Finset.insert_erase hv_nmer, Finset.filter_insert]
                  split_ifs <;> simp [add_comm]
              have hrest : (((T.nMer c.hole s).erase v).filter (fun w ↦ cv.occ w = some d)).card =
                  (((T.nMer c.hole s).erase v).filter (fun w ↦ c.occ w = some d)).card := by
                congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
                exact and_congr_right fun h ↦ by rw [SingleHoleState.occ_setFlavor_of_ne c _ h.1]
              rw [hsp cv hcv_hole, hsp c rfl, hrest, SingleHoleState.occ_setFlavor_self, hvb]
              by_cases hda : d = a <;> by_cases hdb : d = b <;>
                simp [hda, hdb, hab, Ne.symm, add_comm]
            · change ((T.nMer cv.hole s).filter _).card = _
              rw [hcv_hole, ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.1)]
              change _ = ((T.nMer c.hole s).filter _).card; congr 1; ext w
              simp only [Finset.mem_filter]; exact and_congr_right fun hwn ↦ by
                rw [SingleHoleState.occ_setFlavor_of_ne c _ fun h ↦ by
                  subst h; exact Finset.disjoint_left.mp (T.disjoint_nMer c.hole hs) hwn hv_nmer]
          · exact Submodule.zero_mem _
        have hstep : treeFlavorRaiseLower T s₀ b a φ' = ((κ s₀ b).val : ℝ) • φ := by
          refine Submodule.span_induction (p := fun x _ ↦
              treeFlavorRaiseLower T s₀ b a (treeFlavorRaiseLower T s₀ a b x) =
                ((κ s₀ b).val : ℝ) • x) ?_ (by simp)
            (fun _ _ _ _ hx hy ↦ by simp only [map_add, smul_add, hx, hy])
            (fun r _ _ hx ↦ by simp only [map_smul, hx, smul_comm r]) hφ
          rintro _ ⟨c, hκ, rfl⟩
          have hno_a : ∀ w ∈ T.nMer c.hole s₀, c.occ w ≠ some a := fun w hwn hwa ↦ by
            have hpos : 0 < ((T.nMer c.hole s₀).filter fun w ↦ c.occ w = some a).card :=
              Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwn, hwa⟩⟩
            change 0 < treeBlockFlavorCount T c s₀ a at hpos
            have hka : treeBlockFlavorCount T c s₀ a = (κ s₀ a).val := hκ s₀ a
            rw [hka, ha0] at hpos; omega
          rw [treeFlavorRaiseLower_fockBasis, map_sum]
          have hterm : ∀ v ∈ T.nMer c.hole s₀, treeFlavorRaiseLower T s₀ b a
              (createOp v a (annihilateOp v b (fockBasis c.toModeSet))) =
              if c.occ v = some b then fockBasis c.toModeSet else 0 := fun v hv_nmer ↦ by
            rw [createOp_annihilateOp_same_site c v hab]; by_cases hvb : c.occ v = some b
            · rw [dite_eq_left hvb, ite_eq_left hvb]
              set cv := c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a
              rw [treeFlavorRaiseLower_fockBasis, SingleHoleState.hole_setFlavor,
                ← Finset.insert_erase hv_nmer, Finset.sum_insert (Finset.notMem_erase v _),
                createOp_annihilateOp_same_site cv v hab.symm,
                dite_eq_left (SingleHoleState.occ_setFlavor_self c _ a),
                Finset.sum_eq_zero (fun w hw_er ↦ by
                  rw [createOp_annihilateOp_same_site cv w hab.symm, dite_eq_right (by
                    rw [SingleHoleState.occ_setFlavor_of_ne c _ (Finset.mem_erase.mp hw_er).1]
                    exact hno_a w (Finset.mem_of_mem_erase hw_er))]), add_zero]
              congr 2; ext w; by_cases hwv : w = v
              · subst hwv; rw [SingleHoleState.occ_setFlavor_self, hvb]
              · rw [SingleHoleState.occ_setFlavor_of_ne cv _ hwv,
                  SingleHoleState.occ_setFlavor_of_ne c _ hwv]
            · rw [dite_eq_right hvb, ite_eq_right hvb, map_zero]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul ℝ, show ((T.nMer c.hole s₀).filter _).card =
              (κ s₀ b).val from hκ s₀ b]
        have hκb_pos : (0 : ℝ) < ((κ s₀ b).val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hφ'_ne : φ' ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at hstep
          exact hφ0 ((smul_eq_zero.mp hstep.symm).resolve_left hκb_pos.ne')
        have hM'_lt : (∑ s : Fin T.numSubgraphs, ∑ d : Fin N, (κ' s d).val ^ 2) < M := by
          rw [← hM]
          have hlt₀ : ∑ d : Fin N, (κ' s₀ d).val ^ 2 < ∑ d : Fin N, (κ s₀ d).val ^ 2 := by
            have hb_er : b ∈ Finset.univ.erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            have hrest : ∑ d ∈ (Finset.univ.erase a).erase b, (κ' s₀ d).val ^ 2 =
                ∑ d ∈ (Finset.univ.erase a).erase b, (κ s₀ d).val ^ 2 :=
              Finset.sum_congr rfl fun d hd ↦ congr_arg (· ^ 2) (by
                have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1
                have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
                simp [κ', hda, hdb])
            rw [← Finset.insert_erase (Finset.mem_univ a),
              Finset.sum_insert (Finset.notMem_erase a _),
              Finset.sum_insert (Finset.notMem_erase a _), ← Finset.insert_erase hb_er,
              Finset.sum_insert (Finset.notMem_erase b _),
              Finset.sum_insert (Finset.notMem_erase b _), hrest, ha0]
            simp only [κ', and_self, ↓reduceIte, hab.symm, and_false]
            have hk : 1 ≤ (κ s₀ b).val := by omega
            have hk2 : (2 : ℤ) ≤ (κ s₀ b).val := Nat.cast_le.mpr hb2; zify [hk]; nlinarith
          refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, hlt₀⟩
          by_cases hs : s = s₀
          · subst hs; exact le_of_lt hlt₀
          · exact le_of_eq (Finset.sum_congr rfl fun d _ ↦ by simp [κ', hs])
        obtain ⟨hle', heq'⟩ := ih _ hM'_lt κ' rfl φ' hφ'_mem
        have hφ_s := sectorSubspace_le_singleHoleSubspace T _ hφ
        have hφ'_s := sectorSubspace_le_singleHoleSubspace T _ hφ'_mem
        have hnorm' : fockInner φ' φ' = ((κ s₀ b).val : ℝ) * fockInner φ φ := by
          rw [fockInner_treeFlavorRaiseLower T s₀ hab hφ_s hφ'_s, hstep, fockInner_smul_right]
        have hHmem : ∀ (κ₁ : Fin T.numSubgraphs → Fin N → ℕ) {x : FockSpace V N},
            x ∈ SectorSubspace T κ₁ → hubbardOp G params x ∈ SectorSubspace T κ₁ := by
          classical
          intro κ₁ x hx
          refine Submodule.span_induction (p := fun x _ ↦
              hubbardOp G params x ∈ SectorSubspace T κ₁) ?_ (by simp)
            (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
            (fun r _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h1) hx
          rintro _ ⟨c, hκ, rfl⟩; rw [hubbardOp_def, LinearMap.add_apply]
          refine Submodule.add_mem _ ?_ ?_
          · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
            rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
            split_ifs with hadj
            · rw [projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
              split_ifs with h1 h2
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h1, fun s d ↦ by
                  rw [treeBlockFlavorCount_hop T (h1 ▸ hadj) _ h1, hκ s d], rfl⟩)
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h2, fun s d ↦ by
                  rw [treeBlockFlavorCount_hop T (h2 ▸ hadj.symm) _ h2, hκ s d], rfl⟩)
              · exact Submodule.zero_mem _
            · exact Submodule.zero_mem _
          · dsimp only [LinearMap.comp_apply]; have hsingle := c.isSingleHoleConfig_toModeSet.1
            rw [gutzwillerProj_fockBasis, ite_eq_left hsingle, densityInteractionOp_fockBasis,
              map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hκ, rfl⟩)
        have hexp' : fockInner φ' (hubbardOp G params φ') =
            ((κ s₀ b).val : ℝ) * fockInner φ (hubbardOp G params φ) := by
          rw [fockInner_treeFlavorRaiseLower T s₀ hab hφ_s
              (sectorSubspace_le_singleHoleSubspace T _ (hHmem _ hφ'_mem)),
            treeFlavorRaiseLower_comm_hubbardOp_singleHole T params s₀ hab.symm hφ'_s,
            hstep, map_smul, fockInner_smul_right]
        rw [hnorm', hexp'] at hle'; refine ⟨by nlinarith, fun _ h0 ↦ ?_⟩
        obtain ⟨_, c, _, hφ'c⟩ := heq' hφ'_ne (by
          rw [hnorm', hexp', ← mul_assoc, mul_comm E₀, mul_assoc, h0])
        have hann : treeFlavorRaiseLower T s₀ b a φ' = 0 := by
          rw [hφ'c, map_smul, ← hψ_eq, map_sum, Finset.sum_eq_zero fun i _ ↦ by
            rw [map_smul, treeFlavorRaiseLower_flavorSingletCovering_eq_zero T e i s₀ hab.symm,
              smul_zero], smul_zero]
        rw [hstep] at hann; exact absurd ((smul_eq_zero.mp hann).resolve_left hκb_pos.ne') hφ0

/-- **Ground-state uniqueness and $SU(N)$ flavor-singlet covering theorem on a subgraph tree**
(Section III, Eq. (15)): for the infinite-$U$ $SU(N)$ Hubbard model (`hubbardOp G params`) on a
subgraph tree `T : SubgraphTree G N` (`1 ≤ T.numSubgraphs`, `2 ≤ N`) with positive hopping
`t_{ij} > 0`, the ground state in `SingleHoleSubspace` is unique and has the form
`|Ψ_GS⟩ = ∑_i A_i |i, FSC⟩` with strictly positive weights `A_i > 0`. Every state
`ψ ∈ SingleHoleSubspace` satisfies `E₀ * fockInner ψ ψ ≤ fockInner ψ (hubbardOp G params ψ)`,
and equality (or `hubbardOp G params ψ = E₀ • ψ`) holds if and only if `ψ` is a scalar multiple of
`∑_i A_i |i, FSC⟩`. -/
theorem subgraphTree_ground_state_fsc (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) :
    ∃ (E₀ : ℝ) (A : Fin (N * T.numSubgraphs + 1) → ℝ),
      (∀ i, 0 < A i) ∧
      (let ψ₀ := ∑ i, A i • flavorSingletCovering T e i
       ψ₀ ∈ TreeBalancedSubspace T ∧
       ψ₀ ∈ SingleHoleSubspace ∧
       ψ₀ ≠ 0 ∧
       hubbardOp G params ψ₀ = E₀ • ψ₀ ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ ≤ fockInner ψ (hubbardOp G params ψ)) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ = fockInner ψ (hubbardOp G params ψ) → ∃ c : ℝ, ψ = c • ψ₀) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         hubbardOp G params ψ = E₀ • ψ → ∃ c : ℝ, ψ = c • ψ₀)) := by
  classical
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  have hMetz := neg_hubbardTreeMatrix_isMetzler T params e
  have hIrr := neg_hubbardTreeMatrix_isBlockIrreducible T params e
  obtain ⟨_, _, v, hv_pos, hv_eig, _⟩ :=
    hMetz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hIrr
  let E₀ : ℝ := -(-hubbardTreeMatrix T params e).spectralBound
  have hHv : hubbardTreeMatrix T params e *ᵥ v = E₀ • v := by
    simpa [E₀, Matrix.neg_mulVec, neg_smul] using congr_arg Neg.neg hv_eig
  have hex_hole : ∀ i : Fin (N * T.numSubgraphs + 1), ∃ σ : TreePerm T e, σ.1 i = 0 := fun i ↦ by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (TreePerm T e))
    obtain ⟨p⟩ := T.incidence_isTree.connected (Sum.inr (e (τ₀.1.symm 0))) (Sum.inr (e i))
    obtain ⟨τ₁, _, hτ₁0, _⟩ := treeHopStep_walk_hole p rfl
    exact ⟨τ₁, by rw [← e.injective hτ₁0, τ₁.1.apply_symm_apply]⟩
  have hv_hole_eq : ∀ (i : Fin (N * T.numSubgraphs + 1)) (σ₁ σ₂ : TreePerm T e),
      σ₁.1 i = 0 → σ₂.1 i = 0 → v σ₁ = v σ₂ := fun i σ₁ σ₂ h1 h2 ↦ by
    have h1s : σ₁.1.symm 0 = i := (Equiv.symm_apply_eq _).mpr h1.symm
    have h2s : σ₂.1.symm 0 = i := (Equiv.symm_apply_eq _).mpr h2.symm
    have hnm : ∀ s, T.nMer (e (σ₁.1.symm 0)) s = T.nMer (e (σ₂.1.symm 0)) s := fun s ↦ by
      rw [h1s, h2s]
    let eNmer (s : Fin T.numSubgraphs) :
        T.nMer (e (σ₁.1.symm 0)) s ≃ T.nMer (e (σ₂.1.symm 0)) s :=
      ⟨fun x ↦ ⟨x.1, hnm s ▸ x.2⟩, fun x ↦ ⟨x.1, (hnm s).symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let p : Fin T.numSubgraphs → Equiv.Perm (Fin N) := fun s ↦
      (blockEquivOfTreePerm T e σ₁ s).trans ((eNmer s).trans (blockEquivOfTreePerm T e σ₂ s).symm)
    have hp : actTreePerm T e hN p σ₁ = σ₂ := Subtype.ext (Equiv.symm_bijective.injective
        (Equiv.ext fun j ↦ by
      obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective j
      rcases u with ⟨⟩ | ⟨s, a⟩
      · rw [treeIdxEquiv_inl, actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          (Equiv.symm_apply_eq _).mpr (multiBlockFlavorPerm_zero T hN p).symm, h1s, h2s]
      · have hmp : (multiBlockFlavorPerm T hN p).symm (treeParticleIdx s a) =
            treeParticleIdx s ((p s).symm a) := (Equiv.symm_apply_eq _).mpr (by
          rw [multiBlockFlavorPerm_particle, Equiv.apply_symm_apply])
        rw [treeIdxEquiv_inr, actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hmp]
        have h1v := congr_arg Subtype.val ((blockEquivOfTreePerm T e σ₁ s).apply_symm_apply
          ((eNmer s).symm (blockEquivOfTreePerm T e σ₂ s a)))
        change (blockEquivOfTreePerm T e σ₁ s ((p s).symm a)).1 = _ at h1v
        rw [blockEquivOfTreePerm_apply] at h1v
        exact e.injective (h1v.trans (blockEquivOfTreePerm_apply T e σ₂ s a))))
    let ep : TreePerm T e ≃ TreePerm T e := Equiv.ofBijective _ (actTreePerm_bijective T e hN p)
    have hw_eig : (-hubbardTreeMatrix T params e) *ᵥ (v ∘ ep) =
        (-hubbardTreeMatrix T params e).spectralBound • (v ∘ ep) := by
      ext σ'; simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]
      rw [Finset.sum_congr rfl (fun τ _ ↦ by
          change -(hubbardTreeMatrix T params e σ' τ) * v (ep τ) =
            -(hubbardTreeMatrix T params e (ep σ') (ep τ)) * v (ep τ)
          rw [show ep σ' = actTreePerm T e hN p σ' from rfl,
            show ep τ = actTreePerm T e hN p τ from rfl,
            hubbardTreeMatrix_actTreePerm T params e hN p]),
        ep.sum_comp (fun τ ↦ -(hubbardTreeMatrix T params e (ep σ') τ) * v τ)]
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv_eig (ep σ')
    obtain ⟨a, ha⟩ := hMetz.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible
      hIrr hv_pos hv_eig hw_eig
    have ha1 : a = 1 := mul_right_cancel₀
      (Finset.sum_pos (fun σ' _ ↦ hv_pos σ') Finset.univ_nonempty).ne' (by
        have hsum_a : (∑ σ' : TreePerm T e, v (ep σ')) = a * ∑ σ' : TreePerm T e, v σ' := by
          simp_rw [show ∀ σ', v (ep σ') = a * v σ' from fun σ' ↦ congr_fun ha σ',
            ← Finset.mul_sum]
        exact hsum_a.symm.trans ((ep.sum_comp v).trans (one_mul _).symm))
    have heq := congr_fun ha σ₁; dsimp [ep] at heq; rw [hp, ha1, one_mul] at heq; exact heq.symm
  let cHole : Fin (N * T.numSubgraphs + 1) → ℝ := fun i ↦ v (Classical.choose (hex_hole i))
  have hcHole_eq : ∀ i (σ : TreePerm T e), σ.1 i = 0 → v σ = cHole i := fun i σ hσ ↦
    hv_hole_eq i σ (Classical.choose (hex_hole i)) hσ (Classical.choose_spec (hex_hole i))
  let fac : ℝ := Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs)
  have hfac_pos : 0 < fac := Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) _)
  let A : Fin (N * T.numSubgraphs + 1) → ℝ := fun i ↦ cHole i * fac
  let ψ_tree : FockSpace V N :=
    ∑ σ : TreePerm T e, v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1
  have hψ_eq : (∑ i, A i • flavorSingletCovering T e i) = ψ_tree := by
    have hterm : ∀ i : Fin (N * T.numSubgraphs + 1), A i • flavorSingletCovering T e i =
        ∑ σ : TreePerm T e, if σ.1 i = 0 then
          v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1 else 0 := fun i ↦ by
      rw [flavorSingletCovering_def, smul_smul, show A i * fac⁻¹ = cHole i by
        simp only [A]; rw [mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one], Finset.smul_sum]
      simp_rw [smul_ite, smul_zero, ite_and]
      rw [← Finset.sum_filter (p := fun σ ↦ IsTreeBlockBalanced T e σ),
        Finset.sum_subtype (Finset.univ.filter (fun σ ↦ IsTreeBlockBalanced T e σ))
          (p := IsTreeBlockBalanced T e)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun σ ↦
            if σ i = 0 then cHole i • signedPermState e (treeFlavor N T.numSubgraphs) σ else 0)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσi : σ.1 i = 0
      · rw [ite_eq_left hσi, ite_eq_left hσi, hcHole_eq i σ hσi]
      · rw [ite_eq_right hσi, ite_eq_right hσi]
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single (σ.1.symm 0)
      (fun i _ hne ↦ ite_eq_right fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h.symm).symm)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left (σ.1.apply_symm_apply 0)]
  have hψ_bal : ψ_tree ∈ TreeBalancedSubspace T := Submodule.sum_mem _ fun σ _ ↦ by
    rw [signedPermState_def, smul_smul]; exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, isTreeBalancedConfig_permSingleHoleState T e σ, rfl⟩)
  have hψ_ne : ψ_tree ≠ 0 := fun h0 ↦ by
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (TreePerm T e))
    have hfin := congr_arg
      (fun x ↦ fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ₀.1) x) h0
    rw [fockInner_zero_right, fockInner_sum_right, Finset.sum_eq_single σ₀ (fun τ _ hne ↦ by
        rw [fockInner_smul_right, fockInner_signedPermState T e σ₀ τ,
          ite_eq_right hne.symm, mul_zero]) (fun hnot ↦ absurd (Finset.mem_univ σ₀) hnot),
      fockInner_smul_right, fockInner_signedPermState T e σ₀ σ₀, ite_eq_left rfl, mul_one] at hfin
    exact (hv_pos σ₀).ne' hfin
  have hψ_eig : hubbardOp G params ψ_tree = E₀ • ψ_tree := by
    have hbasis_act : ∀ τ : TreePerm T e,
        hubbardOp G params (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
          ∑ ρ : TreePerm T e, hubbardTreeMatrix T params e ρ τ •
            signedPermState e (treeFlavor N T.numSubgraphs) ρ.1 := fun τ ↦ by
      have h1 := congr_arg Subtype.val
        ((treeBalancedBasis T e).sum_repr (hubbardTreeOp T params (treeBalancedBasis T e τ)))
      rw [hubbardTreeOp_apply, treeBalancedBasis_apply] at h1
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun ρ _ ↦ by
        rw [hubbardTreeMatrix_def, LinearMap.toMatrix_apply]
    simp only [ψ_tree, map_sum, map_smul, hbasis_act, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_smul, mul_comm E₀]; have h := congr_fun hHv ρ
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [show (∑ σ : TreePerm T e, v σ * hubbardTreeMatrix T params e ρ σ) = v ρ * E₀ by
      simpa [mul_comm] using h]
  have hsector_ind :=
    sector_var_ind T params e E₀ A ψ_tree hψ_eq (treeBalanced_var T params e hv_pos hHv)
  let κ_bal : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun _ _ ↦
    ⟨1, by have := T.two_le_flavors; omega⟩
  have hdecomp : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace →
      let φ : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N := fun κ ↦
        sectorProj T (fun s a ↦ (κ s a).val) ψ
      ψ = ∑ κ, φ κ ∧ fockInner ψ ψ = ∑ κ, fockInner (φ κ) (φ κ) ∧
        fockInner ψ (hubbardOp G params ψ) = ∑ κ, fockInner (φ κ) (hubbardOp G params (φ κ)) := by
    intro ψ hψ φ
    have hsum : (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1), φ κ) = ψ :=
      span_singleHole_eq (p := fun x ↦ (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1),
          sectorProj T (fun s a ↦ (κ s a).val) x) = x) (by simp)
        (fun _ _ hx hy ↦ by simp_rw [map_add, Finset.sum_add_distrib, hx, hy])
        (fun r _ hx ↦ by simp_rw [map_smul, ← Finset.smul_sum, hx]) (fun c ↦ by
          let κ₀ : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun s a ↦
            ⟨treeBlockFlavorCount T c s a,
              Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (T.card_nMer c.hole s))⟩
          rw [Finset.sum_eq_single κ₀ (fun κ _ hne ↦ (sectorProj_fockBasis_singleHole _ _ _).trans
              (ite_eq_right fun h ↦ hne (funext fun s ↦ funext fun a ↦ Fin.ext (h s a).symm)))
            (fun hnot ↦ absurd (Finset.mem_univ κ₀) hnot), sectorProj_fockBasis_singleHole]
          exact ite_eq_left fun _ _ ↦ rfl) hψ
    have hdiag : ∀ (f : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N),
        (∀ κ, f κ ∈ SectorSubspace T (fun s a ↦ (κ s a).val)) →
        fockInner (∑ κ, φ κ) (∑ κ, f κ) = ∑ κ, fockInner (φ κ) (f κ) := fun f hf ↦ by
      rw [fockInner_sum_left]; refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
      rw [fockInner_sum_right]; refine Finset.sum_eq_single κ₁ (fun κ₂ _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ κ₁) hnot)
      have hsec : ∀ {x y : FockSpace V N}, x ∈ SectorSubspace T (fun s a ↦ (κ₁ s a).val) →
          y ∈ SectorSubspace T (fun s a ↦ (κ₂ s a).val) → fockInner x y = 0 := fun {x y} hx hy ↦
        Submodule.span_induction (p := fun x _ ↦ fockInner x y = 0) (fun x hx' ↦ by
            obtain ⟨c₁, hκ₁, rfl⟩ := hx'
            refine Submodule.span_induction (p := fun y _ ↦
                fockInner (fockBasis c₁.toModeSet) y = 0) (fun y hy' ↦ by
              obtain ⟨c₂, hκ₂, rfl⟩ := hy'
              rw [fockInner_fockBasis, ite_eq_right]; intro hset
              obtain rfl := c₁.toModeSet_injective hset
              exact hne (funext fun s ↦ funext fun a ↦ Fin.ext ((hκ₂ s a).symm.trans (hκ₁ s a))))
              (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [fockInner_add_right, h1, h2, add_zero])
              (fun r _ _ h1 ↦ by rw [fockInner_smul_right, h1, mul_zero]) hy)
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [fockInner_add_left, h1, h2, add_zero])
          (fun r _ _ h1 ↦ by rw [fockInner_smul_left, h1, mul_zero]) hx
      exact hsec (sectorProj_mem_sectorSubspace T _ ψ) (hf κ₂)
    refine ⟨hsum.symm, ?_, ?_⟩
    · conv_lhs => rw [← hsum]; exact hdiag φ (fun _ ↦ sectorProj_mem_sectorSubspace T _ ψ)
    · conv_lhs => rw [← hsum]; rw [map_sum]
      exact hdiag _ fun κ ↦ by
        refine Submodule.span_induction (p := fun x _ ↦
            hubbardOp G params x ∈ SectorSubspace T (fun s a ↦ (κ s a).val))
          (fun x hx ↦ by
            obtain ⟨c, hκ, rfl⟩ := hx
            rw [hubbardOp_def, LinearMap.add_apply]; refine Submodule.add_mem _ ?_ ?_
            · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
              refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
              rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
              split_ifs with hadj
              · rw [projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
                split_ifs with h1 h2
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h1, fun s a ↦ by
                    rw [treeBlockFlavorCount_hop T (h1 ▸ hadj) _ h1, hκ s a], rfl⟩)
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h2, fun s a ↦ by
                    rw [treeBlockFlavorCount_hop T (h2 ▸ hadj.symm) _ h2, hκ s a], rfl⟩)
                · exact Submodule.zero_mem _
              · exact Submodule.zero_mem _
            · dsimp only [LinearMap.comp_apply]; have hsingle := c.isSingleHoleConfig_toModeSet.1
              rw [gutzwillerProj_fockBasis, ite_eq_left hsingle, densityInteractionOp_fockBasis,
                map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hκ, rfl⟩))
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx)
          (sectorProj_mem_sectorSubspace T _ ψ)
  have huniq_of_diff : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace →
      (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1),
        (fockInner (sectorProj T (fun s a ↦ (κ s a).val) ψ)
          (hubbardOp G params (sectorProj T (fun s a ↦ (κ s a).val) ψ)) -
          E₀ * fockInner (sectorProj T (fun s a ↦ (κ s a).val) ψ)
            (sectorProj T (fun s a ↦ (κ s a).val) ψ))) = 0 →
      ∃ c : ℝ, ψ = c • ψ_tree := fun {ψ} hψ hdiff ↦ by
    obtain ⟨hψ_dec, _, _⟩ := hdecomp hψ
    set φ : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N := fun κ ↦
      sectorProj T (fun s a ↦ (κ s a).val) ψ
    have hterm_eq :
        ∀ κ, fockInner (φ κ) (hubbardOp G params (φ κ)) - E₀ * fockInner (φ κ) (φ κ) = 0 :=
      fun κ ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun κ' _ ↦
        sub_nonneg.mpr (hsector_ind _ κ' rfl (φ κ')
          (sectorProj_mem_sectorSubspace T _ ψ)).1)).mp hdiff κ (Finset.mem_univ κ)
    have hother0 : ∀ κ ≠ κ_bal, φ κ = 0 := fun κ hne ↦ by
      by_contra hφκ0
      exact hne ((hsector_ind _ κ rfl (φ κ) (sectorProj_mem_sectorSubspace T _ ψ)).2
        hφκ0 (sub_eq_zero.mp (hterm_eq κ)).symm).1
    rw [hψ_dec, Finset.sum_eq_single κ_bal (fun κ _ hne ↦ hother0 κ hne)
      (fun hnot ↦ absurd (Finset.mem_univ κ_bal) hnot)]
    by_cases hbal0 : φ κ_bal = 0
    · exact ⟨0, by rw [hbal0, zero_smul]⟩
    · obtain ⟨_, c, _, hc⟩ := (hsector_ind _ κ_bal rfl (φ κ_bal)
        (sectorProj_mem_sectorSubspace T _ ψ)).2 hbal0 (sub_eq_zero.mp (hterm_eq κ_bal)).symm
      exact ⟨c, hc⟩
  refine ⟨E₀, A, fun _ ↦ mul_pos (hv_pos _) hfac_pos, ?_⟩
  dsimp only; rw [hψ_eq]
  refine ⟨hψ_bal, TreeBalancedSubspace.le_singleHoleSubspace T hψ_bal, hψ_ne, hψ_eig, ?_, ?_, ?_⟩
  · intro ψ hψ; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    rw [hnorm_sum, hexp_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ ↦
      (hsector_ind _ κ rfl _ (sectorProj_mem_sectorSubspace T _ ψ)).1
  · intro ψ hψ heq; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    refine huniq_of_diff hψ ?_
    rw [Finset.sum_sub_distrib, ← hexp_sum, ← Finset.mul_sum, ← hnorm_sum, heq, sub_self]
  · intro ψ hψ heig; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    refine huniq_of_diff hψ ?_
    rw [Finset.sum_sub_distrib, ← hexp_sum, ← Finset.mul_sum, ← hnorm_sum, heig,
      fockInner_smul_right, sub_self]

/-- Non-vacuity witness: a single triangle (`K_3`, `V = Fin 3`, `N = 2` flavors, `1` subgraph)
instantiates `SubgraphTree` and `HubbardParams` with positive hopping. -/
theorem exists_subgraphTree_K3 :
    ∃ (T : SubgraphTree (⊤ : SimpleGraph (Fin 3)) 2)
      (params : HubbardParams (⊤ : SimpleGraph (Fin 3))),
      T.numSubgraphs = 1 ∧ params.t 0 1 = 1 := by
  let blk : Fin 1 → Finset (Fin 3) := fun _ ↦ Finset.univ
  have htree : (incidenceGraph blk).IsTree := by
    refine ⟨⟨fun x y ↦ ?_⟩, fun v p hp ↦ ?_⟩
    · have hreach : ∀ z : Fin 1 ⊕ Fin 3, (incidenceGraph blk).Reachable (Sum.inl 0) z := by
        rintro (s | u)
        · obtain rfl : s = 0 := Fin.ext (by omega); exact .refl _
        · exact SimpleGraph.Adj.reachable (by simp [blk])
      exact (hreach x).symm.trans (hreach y)
    · have hlen := hp.three_le_length; have hnd := hp.support_nodup
      rcases v with s | u
      · obtain rfl : s = 0 := Fin.ext (by omega)
        cases p with
        | nil => simp at hlen
        | @cons _ w₁ _ h₁ q₁ =>
          rcases w₁ with s₁ | u₁
          · simp at h₁
          · cases q₁ with
            | @cons _ w₂ _ h₂ q₂ =>
              rcases w₂ with s₂ | u₂
              · obtain rfl : s₂ = 0 := Fin.ext (by omega); cases q₂ with
                | nil => simp at hlen
                | @cons _ _ _ _ q₃ =>
                  exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 q₃.end_mem_support
              · simp at h₂
      · cases p with
        | nil => simp at hlen
        | @cons _ w₁ _ h₁ q₁ =>
          rcases w₁ with s₁ | u₁
          · obtain rfl : s₁ = 0 := Fin.ext (by omega); cases q₁ with
            | @cons _ w₂ _ h₂ q₂ =>
              rcases w₂ with s₂ | u₂
              · simp at h₂
              · cases q₂ with
                | nil => simp at hlen
                | @cons _ w₃ _ h₃ _ =>
                  rcases w₃ with s₃ | u₃
                  · obtain rfl : s₃ = 0 := Fin.ext (by omega)
                    exact (List.nodup_cons.mp hnd).1 (by simp)
                  · simp at h₃
          · simp at h₁
  have hconn : ∀ (s : Fin 1) (f g : Fin 3 ≃ blk s),
      Relation.ReflTransGen (BlockHopStep (⊤ : SimpleGraph (Fin 3)) 2 (blk s)) f g := by
    intro s f g; obtain rfl : s = 0 := Fin.ext (by omega)
    have hs0 : ∀ (h : Fin 3 ≃ blk 0) (a : Fin 2), Relation.ReflTransGen
        (BlockHopStep (⊤ : SimpleGraph (Fin 3)) 2 (blk 0)) h ((Equiv.swap 0 a.succ).trans h) :=
      fun h a ↦ Relation.ReflTransGen.single ⟨a, by
        simp only [SimpleGraph.top_adj, ne_eq]
        exact fun heq ↦ Fin.succ_ne_zero a (h.injective (Subtype.ext heq)).symm, rfl⟩
    have hw0 : ∀ (h : Fin 3 ≃ blk 0) (j : Fin 3), Relation.ReflTransGen
        (BlockHopStep (⊤ : SimpleGraph (Fin 3)) 2 (blk 0)) h ((Equiv.swap 0 j).trans h) :=
      fun h j ↦ by fin_cases j <;> [simpa using .refl; exact hs0 h 0; exact hs0 h 1]
    have hgen : ∀ q : Equiv.Perm (Fin 3), q = 1 ∨ q = Equiv.swap 0 1 ∨ q = Equiv.swap 0 2 ∨
        q = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ q = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
        q = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
    have hmul : ∀ (a b : Equiv.Perm (Fin 3)) (h : Fin 3 ≃ blk 0),
        (a * b).trans h = b.trans (a.trans h) := fun _ _ _ ↦ rfl
    rw [← show (g.trans f.symm).trans f = g from by ext x; simp]
    rcases hgen (g.trans f.symm) with h | h | h | h | h | h <;> rw [h]
    · exact .refl
    · exact hw0 f 1
    · exact hw0 f 2
    · rw [hmul]; exact (hw0 f 1).trans (hw0 _ 2)
    · rw [hmul]; exact (hw0 f 2).trans (hw0 _ 1)
    · rw [hmul, hmul]; exact ((hw0 f 1).trans (hw0 _ 2)).trans (hw0 _ 1)
  refine ⟨⟨1, le_rfl, le_rfl, blk, fun _ ↦ by simp [blk],
    fun _ ↦ ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun s _ ↦ Fin.ext (by omega)⟩,
    htree, hconn⟩,
    ⟨fun u v ↦ if u ≠ v then (1 : ℝ) else 0, fun i j ↦ by simp [ne_comm],
      fun {i j} h ↦ by simp at h; simp [h], fun {i j} h ↦ by simp at h; simp [h], fun _ ↦ 0⟩,
    rfl, by simp⟩

end GroundState

end Papers.arxiv_2307_09500
