module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.KempeEquivalence

import Papers.arxiv_2309_09999.CycleSeparation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Examples 10.7 / 10.9, Two Orbits, and $EP - \{e\}$ vs $EP - \{v_0\}$ (`RGB2_nolineno.tex`)

Formalizes Examples 10.7 and 10.9, the two-orbit classification under fixed `T_r`, Subsection 10.4
(`EP - {e}` vs `EP - {v₀}`), and the L165 typo refutation from Section 10 of `arXiv:2309.09999v1`:

* **Example 10.9 and 2 congruence/equivalence orbits (`RGB2_nolineno.tex:316-336`)**:
  `ecs_rCL12`, `ecs_rCL34`, `ecs_rCL12_rCL34`, and `deg5_two_orbits_of_fixed_redSet`.
* **Subsection 10.4 (`EP - {e}` vs `EP - {v₀}`, `RGB2_nolineno.tex:359-394`)**:
  `deg5_extend_color1_typeA`, `deg5_extend_color3_typeB`, `deg5_extend_color4_typeB`, and
  `deg5_extend_color2_double_abandoned`.
* **L165 typo refutation**: `not_reachable_green_v2_v3_after_vcs_v2`.

## Formalization notes

* In `arXiv:2309.09999v1`, line 165 of `RGB2_nolineno.tex` writes `K_g|_{v₂}^{v₃}` after VCS
  on `rC(v₂)`, whereas `K_g|_{v₃}^{v₅}` is created (`not_reachable_green_v2_v3_after_vcs_v2`).
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section KleinLocalHelpers
private lemma klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
private lemma klein_sub_eq_add (x y : ZMod 2 × ZMod 2) : x - y = x + y :=
  (sub_eq_add_neg _ _).trans <| congrArg (x + ·) (Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _))
private lemma klein_ne_of_ne {c d : EdgeColor} (h : c ≠ d) : c.toKlein ≠ d.toKlein :=
  fun heq ↦ h (EdgeColor.toKlein_injective heq)
private lemma klein_add_eq {a b c : EdgeColor} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    a.toKlein + b.toKlein = c.toKlein := by
  have h := (EdgeColor.toKlein_add_three_eq_zero_iff a b c).mpr ⟨hab, hbc, hac⟩
  rw [← add_zero (a.toKlein + b.toKlein), ← klein_add_self c.toKlein, ← add_assoc, h, zero_add]
private lemma krg : EdgeColor.red.toKlein + EdgeColor.green.toKlein = EdgeColor.blue.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kgr : EdgeColor.green.toKlein + EdgeColor.red.toKlein = EdgeColor.blue.toKlein :=
  (add_comm _ _).trans krg
private lemma krb : EdgeColor.red.toKlein + EdgeColor.blue.toKlein = EdgeColor.green.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kbr : EdgeColor.blue.toKlein + EdgeColor.red.toKlein = EdgeColor.green.toKlein :=
  (add_comm _ _).trans krb
private lemma kgb : EdgeColor.green.toKlein + EdgeColor.blue.toKlein = EdgeColor.red.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kbg : EdgeColor.blue.toKlein + EdgeColor.green.toKlein = EdgeColor.red.toKlein :=
  (add_comm _ _).trans kgb
private lemma fk1 : fin4EquivKlein kleinColor1 = 0 := fin4EquivKlein_kleinColor1
private lemma fk2 :
    fin4EquivKlein kleinColor2 = EdgeColor.blue.toKlein := fin4EquivKlein_kleinColor2
private lemma fk3 :
    fin4EquivKlein kleinColor3 = EdgeColor.red.toKlein := fin4EquivKlein_kleinColor3
private lemma fk4 :
    fin4EquivKlein kleinColor4 = EdgeColor.green.toKlein := fin4EquivKlein_kleinColor4
end KleinLocalHelpers

/-! ### 3. Example 10.9 and the Two Congruence/Equivalence Orbits (`RGB2_nolineno.tex:316-336`) -/

section Example109AndTwoOrbits
variable {V : Type*}

section Sec3Helpers1
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : PlanarMap G}
private lemma reachable_deg5_outer_of_colors (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4))
    (c : EdgeColor) (i₀ i₁ : Fin 5) (h1 : fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₁)) =
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₀)) + c.toKlein)
    (ho : ∀ j : Fin 5, j ≠ i₀ → j ≠ i₁ →
      C (deg5OuterVert hEP.isMPG d₁ j) ≠ C (deg5OuterVert hEP.isMPG d₁ i₀) ∧
      C (deg5OuterVert hEP.isMPG d₁ j) ≠ C (deg5OuterVert hEP.isMPG d₁ i₁)) :
    (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorGraph
      c).Reachable (deg5OuterVert hEP.isMPG d₁ i₀) (deg5OuterVert hEP.isMPG d₁ i₁) := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let T := hS.rgbTilingOfColoringFour C; let w := deg5OuterVert hEP.isMPG d₁
  by_contra hnot
  let K₀ := (edgeSubgraph (G.induce ({d₁.fst}ᶜ : Set V)) (T.colorSet c)).connectedComponentMk
    (w i₀)
  obtain ⟨j, hj⟩ := deg5_neighbors_surjective_of_ep hEP d₁ hdeg5 (vcsColoring hS C c K₀) (C (w i₀))
  change vcsColoring hS C c K₀ (w j) = C (w i₀) at hj
  by_cases hj0 : j = i₀
  · subst hj0; have hk := vcsColoring_toKlein_of_mem hS C c K₀ rfl
    change fin4EquivKlein (vcsColoring hS C c K₀ (w j)) = _ at hk; rw [hj] at hk
    exact EdgeColor.toKlein_ne_zero c (add_left_cancel (hk.symm.trans (add_zero _).symm))
  · by_cases hj1 : j = i₁
    · subst hj1; have hnm : (edgeSubgraph _ _).connectedComponentMk (w j) ≠ K₀ :=
        fun hm ↦ hnot ((edgeSubgraph_connectedComponentMk_eq_iff T c).mp hm.symm)
      have hk := congrArg fin4EquivKlein ((vcsColoring_apply_of_notMem hS C c K₀ hnm).symm.trans hj)
      rw [h1] at hk
      exact EdgeColor.toKlein_ne_zero c (add_left_cancel (hk.trans (add_zero _).symm))
    · obtain ⟨hn1, hn2⟩ := ho j hj0 hj1
      have hnj := not_mem_component_of_color_diff hS C c (u := w i₀) (z := w j)
        (fun h ↦ hn1 (fin4EquivKlein.injective h.symm))
        (fun h ↦ hn2 (fin4EquivKlein.injective (h.symm.trans h1.symm)))
      exact hn1 ((vcsColoring_apply_of_notMem hS C c K₀ hnj).symm.trans hj)
private lemma deleteVertexOuterDart_pow_fst (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5) (i : Fin 5) :
    (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i.1) (deleteVertexOuterDart hM d₁)).fst =
      deg5OuterVert hM d₁ i := by
  let M' := M.deleteVertex hM.2.1 d₁.fst; let d_out := deleteVertexOuterDart hM d₁
  have hstep (k : Fin 5) : ((M'.facePerm ^ (k.1 + 1)) d_out).fst = deg5OuterVert hM d₁ (k + 1) := by
    rw [pow_succ', Perm.mul_apply, M'.facePerm_fst]; exact deg5OuterDart_snd hM hcard4 d₁ hdeg5 k
  fin_cases i
  · have hS := isSemiMPG_deleteVertex hM hcard4 d₁
    rw [minimalPeriod_rot_eq_degree M d₁, hdeg5] at hS
    have h4 := hstep 4; have h5 := facePerm_pow_minimalPeriod M' d_out; rw [hS.2.2.1] at h5
    rw [show (4 : Fin 5) + 1 = 0 from rfl, show ((4 : Fin 5).1 + 1) = 5 from rfl, h5] at h4
    change ((M'.facePerm ^ 0) d_out).fst = _; rwa [pow_zero, Perm.one_apply]
  exacts [hstep 0, hstep 1, hstep 2, hstep 3]
private lemma not_reachable_of_four_verts_deg5 (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4))
    (c : EdgeColor) {i₀ i₁ i₂ i₃ : Fin 5} (h01 : i₀.1 < i₁.1) (h12 : i₁.1 < i₂.1)
    (h23 : i₂.1 < i₃.1) (hdiff : fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₀)) ≠
        fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₁)) ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₀)) ≠
        fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₁)) + c.toKlein)
    (hr1 : (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorGraph
      c).Reachable (deg5OuterVert hEP.isMPG d₁ i₀) (deg5OuterVert hEP.isMPG d₁ i₂))
    (hr2 : (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorGraph
      c).Reachable (deg5OuterVert hEP.isMPG d₁ i₁) (deg5OuterVert hEP.isMPG d₁ i₃)) : False := by
  have hpow := deleteVertexOuterDart_pow_fst hEP.isMPG (card4_of_ep hEP) d₁ hdeg5
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5; let T := hS.rgbTilingOfColoringFour C
  rw [← hpow i₀, ← hpow i₂] at hr1; rw [← hpow i₁, ← hpow i₃] at hr2
  obtain ⟨P⟩ := hr1; obtain ⟨Q⟩ := hr2
  let hom : T.colorGraph c →g (G.induce ({d₁.fst}ᶜ : Set V)) :=
    ⟨id, fun h ↦ (T.colorGraph_adj c _ _).mp h |>.1⟩
  refine not_disjoint_alternating_face_quad hS.2.1 _ _ h01 h12 h23
    (by rw [hS.2.2.1]; exact i₃.2) (P.map hom) (Q.map hom) (Set.disjoint_left.mpr ?_)
  rintro z ⟨⟨_, hxP⟩, rfl⟩ ⟨⟨_, hyQ⟩, hy_eq⟩; rw [Walk.support_map] at hxP hyQ
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxP; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hyQ
  rcases klein_eq_or_add_of_colorGraph_walk hS C c P ha with h1 | h1 <;>
    rcases klein_eq_or_add_of_colorGraph_walk hS C c Q hb with h2 | h2 <;>
    have hCab : C b = C a := congrArg C hy_eq <;> rw [hCab, hpow i₁] at h2 <;> rw [hpow i₀] at h1
  exacts [hdiff.1 (h1.symm.trans h2), hdiff.2 (h1.symm.trans h2),
    hdiff.2 (by
      simpa [add_assoc, klein_add_self] using congrArg (· + c.toKlein) (h1.symm.trans h2)),
    hdiff.1 (add_right_cancel (h1.symm.trans h2))]
end Sec3Helpers1

private lemma vcsSetColoring_compl_tiling {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    hM.rgbTilingOfColoringFour (vcsSetColoring hM C c Bᶜ) =
      hM.rgbTilingOfColoringFour (vcsSetColoring hM C c B) := by
  ext e he; induction e using Sym2.ind with | _ u v =>
  apply EdgeColor.toKlein_injective
  rw [hM.rgbTilingOfColoringFour_toKlein _ he, hM.rgbTilingOfColoringFour_toKlein _ he]
  have hs (x : V) : fin4EquivKlein (vcsSetColoring hM C c Bᶜ x) =
      fin4EquivKlein (vcsSetColoring hM C c B x) + c.toKlein := by
    by_cases hx : (edgeSubgraph G _).connectedComponentMk x ∈ B
    · rw [vcsSetColoring_toKlein_of_notMem hM C c Bᶜ (Set.notMem_compl_iff.mpr hx),
        vcsSetColoring_toKlein_of_mem hM C c B hx, add_assoc, klein_add_self, add_zero]
    · rw [vcsSetColoring_toKlein_of_mem hM C c Bᶜ hx,
        vcsSetColoring_toKlein_of_notMem hM C c B hx]
  rw [hs v, hs u, add_sub_add_right_eq_sub]
private lemma kleinColors_pairwise_ne :
    kleinColor1 ≠ kleinColor2 ∧ kleinColor1 ≠ kleinColor3 ∧ kleinColor1 ≠ kleinColor4 ∧
    kleinColor2 ≠ kleinColor3 ∧ kleinColor2 ≠ kleinColor4 ∧ kleinColor3 ≠ kleinColor4 :=
  let ne {a b : Fin 4} (h : fin4EquivKlein a ≠ fin4EquivKlein b) := mt (congrArg fin4EquivKlein) h
  ⟨ne (by rw [fk1, fk2]; exact (EdgeColor.toKlein_ne_zero _).symm),
   ne (by rw [fk1, fk3]; exact (EdgeColor.toKlein_ne_zero _).symm),
   ne (by rw [fk1, fk4]; exact (EdgeColor.toKlein_ne_zero _).symm),
   ne (by rw [fk2, fk3]; exact klein_ne_of_ne (by decide)),
   ne (by rw [fk2, fk4]; exact klein_ne_of_ne (by decide)),
   ne (by rw [fk3, fk4]; exact klein_ne_of_ne (by decide))⟩
private lemma eq_kleinColors (k : Fin 4) :
    k = kleinColor1 ∨ k = kleinColor2 ∨ k = kleinColor3 ∨ k = kleinColor4 := by
  obtain ⟨k12, k13, k14, k23, k24, k34⟩ := kleinColors_pairwise_ne
  have hs : ({kleinColor1, kleinColor2, kleinColor3, kleinColor4} : Finset (Fin 4)) =
      Finset.univ := Finset.eq_univ_of_card _
    (by simp [Finset.card_insert_of_notMem, k12, k13, k14, k23, k24, k34])
  have hk := Finset.mem_univ k; rw [← hs] at hk; simpa using hk
private lemma klein_swap24_diff (x y : Fin 4) (c : EdgeColor)
    (h : fin4EquivKlein y - fin4EquivKlein x = c.toKlein) :
    fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 y) -
      fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 x) =
        (EdgeColor.red.otherSwap c).toKlein := by
  let g := EdgeColor.red.grandProj; let L p := p + if g p = 0 then 0 else EdgeColor.red.toKlein
  have hgne (d : EdgeColor) (hd : d ≠ .red) : g d.toKlein = 1 :=
    (zmod2_or _).resolve_left (mt (EdgeColor.grandProj_eq_zero_iff .red d).mp hd)
  have hgR : g EdgeColor.red.toKlein = 0 := (EdgeColor.grandProj_eq_zero_iff .red .red).mpr rfl
  have hgB := hgne .blue (by decide); have hgG := hgne .green (by decide)
  have hL_add p q : L (p + q) = L p + L q := by
    dsimp only [L]; rw [map_add g p q]
    rcases zmod2_or (g p) with hp | hp <;> rcases zmod2_or (g q) with hq | hq <;>
      simp only [hp, hq, zero_add, add_zero, one_ne_zero, ↓reduceIte,
        show (1 : ZMod 2) + 1 = 0 from rfl] <;>
      first | exact add_assoc _ _ _ | exact add_right_comm _ _ _ |
        (rw [add_add_add_comm, klein_add_self, add_zero])
  obtain ⟨k12, _, k14, k23, _, k34⟩ := kleinColors_pairwise_ne
  have hL_sw (k : Fin 4) :
      fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 k) = L (fin4EquivKlein k) := by
    rcases eq_kleinColors k with rfl | rfl | rfl | rfl <;> dsimp only [L]
    · rw [Equiv.swap_apply_of_ne_of_ne k12 k14, fk1, map_zero]; simp
    · rw [Equiv.swap_apply_left, fk4, fk2, hgB]; simp [kbr.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne k23.symm k34, fk3, hgR]; simp
    · rw [Equiv.swap_apply_right, fk2, fk4, hgG]; simp [kgr.symm]
  have hL_edge : ∀ d : EdgeColor, L d.toKlein = (EdgeColor.red.otherSwap d).toKlein := by
    rintro (_ | _ | _) <;> simp [L, EdgeColor.otherSwap_self,
      EdgeColor.otherSwap_red_green, EdgeColor.otherSwap_red_blue, hgR, hgG, hgB, kgr, kbr]
  rw [klein_sub_eq_add, hL_sw y, hL_sw x, ← hL_add, ← klein_sub_eq_add, h, hL_edge]
private lemma klein_swap13_eq (k : Fin 4) :
    fin4EquivKlein (Equiv.swap kleinColor1 kleinColor3 k) =
      fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 k) + EdgeColor.red.toKlein := by
  obtain ⟨k12, _, k14, k23, _, k34⟩ := kleinColors_pairwise_ne
  rcases eq_kleinColors k with rfl | rfl | rfl | rfl
  · simp [Equiv.swap_apply_of_ne_of_ne k12 k14]
  · simp [Equiv.swap_apply_of_ne_of_ne k12.symm k23, kgr]
  · simp [Equiv.swap_apply_of_ne_of_ne k23.symm k34, klein_add_self]
  · simp [Equiv.swap_apply_of_ne_of_ne k14.symm k34.symm, kbr]

section Sec3SwapHelpers
variable {G : SimpleGraph V}
private def permColoring (C : G.Coloring (Fin 4)) (τ : Perm (Fin 4)) : G.Coloring (Fin 4) :=
  Coloring.mk (fun v ↦ τ (C v)) fun huv h ↦ C.valid huv (τ.injective h)
private lemma rgbTilingOfColoringFour_swap24 {M₀ : PlanarMap G} {d₀ : G.Dart} {n : ℕ}
    (hM₀ : IsSemiMPG M₀ d₀ n) (C : G.Coloring (Fin 4)) :
    (hM₀.rgbTilingOfColoringFour C).permute EdgeColor.red.otherSwap =
      hM₀.rgbTilingOfColoringFour (permColoring C (Equiv.swap kleinColor2 kleinColor4)) := by
  ext e he; induction e using Sym2.ind with | _ u v =>
  rw [RGBTiling.permute_color_of_mem _ _ he]; apply EdgeColor.toKlein_injective
  rw [hM₀.rgbTilingOfColoringFour_toKlein _ he]
  exact (klein_swap24_diff (C u) (C v) _ (hM₀.rgbTilingOfColoringFour_toKlein C he).symm).symm
private lemma rgbTilingOfColoringFour_swap13 {M₀ : PlanarMap G} {d₀ : G.Dart} {n : ℕ}
    (hM₀ : IsSemiMPG M₀ d₀ n) (C : G.Coloring (Fin 4)) :
    (hM₀.rgbTilingOfColoringFour C).permute EdgeColor.red.otherSwap =
      hM₀.rgbTilingOfColoringFour (permColoring C (Equiv.swap kleinColor1 kleinColor3)) := by
  rw [rgbTilingOfColoringFour_swap24]; ext e he; induction e using Sym2.ind with | _ u v =>
  apply EdgeColor.toKlein_injective
  rw [hM₀.rgbTilingOfColoringFour_toKlein _ he, hM₀.rgbTilingOfColoringFour_toKlein _ he]
  change fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 (C v)) -
      fin4EquivKlein (Equiv.swap kleinColor2 kleinColor4 (C u)) =
    fin4EquivKlein (Equiv.swap kleinColor1 kleinColor3 (C v)) -
      fin4EquivKlein (Equiv.swap kleinColor1 kleinColor3 (C u))
  simp only [klein_swap13_eq, klein_sub_eq_add]; abel_nf; rw [CharTwo.two_zsmul, add_zero]
private lemma vcs_mem_color_eq {M₀ : PlanarMap G} {d₀ : G.Dart} {n : ℕ}
    (hM₀ : IsSemiMPG M₀ d₀ n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    {K : (edgeSubgraph G ((hM₀.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent}
    {u : V} {k k' : Fin 4}
    (hm : (edgeSubgraph G
      ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk u = K)
    (hCu : C u = k) (hadd : fin4EquivKlein k + c.toKlein = fin4EquivKlein k') :
    vcsColoring hM₀ C c K u = k' :=
  fin4EquivKlein.injective <| by rw [vcsColoring_toKlein_of_mem hM₀ C c K hm, hCu, hadd]
end Sec3SwapHelpers

private lemma swap24_1 : Equiv.swap kleinColor2 kleinColor4 kleinColor1 = kleinColor1 :=
  Equiv.swap_apply_of_ne_of_ne kleinColors_pairwise_ne.1 kleinColors_pairwise_ne.2.2.1
private lemma swap24_3 : Equiv.swap kleinColor2 kleinColor4 kleinColor3 = kleinColor3 :=
  Equiv.swap_apply_of_ne_of_ne kleinColors_pairwise_ne.2.2.2.1.symm
    kleinColors_pairwise_ne.2.2.2.2.2

/-- Vertex coloring around degree-`5` vertex `d₁.fst` after VCS on `rC(v₂)`: `(1, 4, 3, 4, 2)`. -/
def Deg5V2SwitchedColoring [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) : Prop :=
  C (deg5OuterVert hM d₁ 0) = kleinColor1 ∧ C (deg5OuterVert hM d₁ 1) = kleinColor4 ∧
  C (deg5OuterVert hM d₁ 2) = kleinColor3 ∧ C (deg5OuterVert hM d₁ 3) = kleinColor4 ∧
  C (deg5OuterVert hM d₁ 4) = kleinColor2

@[simp]
theorem deg5V2SwitchedColoring_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    Deg5V2SwitchedColoring hM d₁ C ↔
      C (deg5OuterVert hM d₁ 0) = kleinColor1 ∧ C (deg5OuterVert hM d₁ 1) = kleinColor4 ∧
      C (deg5OuterVert hM d₁ 2) = kleinColor3 ∧ C (deg5OuterVert hM d₁ 3) = kleinColor4 ∧
      C (deg5OuterVert hM d₁ 4) = kleinColor2 := Iff.rfl

section Sec3Helpers2
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : PlanarMap G}
  (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5)
private lemma deg5_vcs_red_v2_outer {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) : Deg5V2SwitchedColoring hEP.isMPG d₁
      (vcsColoring (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5) C .red
        (majorRedBlockV2 hEP d₁ hdeg5 C)) := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5; let rC2 := majorRedBlockV2 hEP d₁ hdeg5 C
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff _ d₁ C).mp hC
  obtain ⟨hne1, _, hne2⟩ := majorRedBlocks_pairwise_ne hEP d₁ hdeg5 hC
  have hn (u : ({d₁.fst}ᶜ : Set V)) (hu : (edgeSubgraph _ _).connectedComponentMk u ≠ rC2)
      {k} (h : C u = k) := (vcsColoring_apply_of_notMem hS C .red rC2 hu).trans h
  exact ⟨hn _ (by rw [← majorRedBlockV13_def]; exact hne1.symm) hc0,
    vcs_mem_color_eq hS C .red (majorRedBlockV2_def _ _ _ _).symm hc1
      (by rw [fk2, fk4]; exact kbr),
    hn _ (by rw [w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC]; exact hne1.symm) hc2,
    hn _ (by rw [← majorRedBlockV45_def]; exact hne2.symm) hc3,
    hn _ (by rw [w4_mem_majorRedBlockV45 hEP d₁ hdeg5 hC]; exact hne2.symm) hc4⟩
private lemma deg5_v2Switched_outer_and_chains
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5V2SwitchedColoring hEP.isMPG d₁ C) :
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    let w := deg5OuterVert hEP.isMPG d₁
    (T_rgb.color s(w 0, w 1) = .green ∧ T_rgb.color s(w 1, w 2) = .blue ∧
     T_rgb.color s(w 2, w 3) = .blue ∧ T_rgb.color s(w 3, w 4) = .red ∧
     T_rgb.color s(w 4, w 0) = .blue) ∧ (T_rgb.colorGraph .red).Reachable (w 0) (w 2) ∧
    (T_rgb.colorGraph .green).Reachable (w 2) (w 4) ∧
    ¬ (T_rgb.colorGraph .green).Reachable (w 0) (w 3) := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5; intro T w; obtain ⟨c0, c1, c2, c3, c4⟩ := hC
  have he (i j : Fin 5) (hij : j = i + 1) (c : EdgeColor)
      (hd : fin4EquivKlein (C (w j)) - fin4EquivKlein (C (w i)) = c.toKlein) :
      T.color s(w i, w (i + 1)) = c := by
    subst hij; exact EdgeColor.toKlein_injective <| by
      rw [← hd]; exact hS.rgbTilingOfColoringFour_toKlein C
        (adj_deg5OuterVert_succ _ (card4_of_ep hEP) d₁ hdeg5 i)
  obtain ⟨k12, k13, k14, k23, k24, k34⟩ := kleinColors_pairwise_ne
  have hkg35 : (T.colorGraph .green).Reachable (w 2) (w 4) :=
    reachable_deg5_outer_of_colors hEP d₁ hdeg5 C .green 2 4
      (by rw [c4, c2, fk2, fk3]; exact krg.symm)
      fun | 0, _, _ => by rw [c0, c2, c4]; exact ⟨k13, k12⟩
          | 1, _, _ | 3, _, _ => by simp only [c1, c2, c3, c4]; exact ⟨k34.symm, k24.symm⟩
          | 2, h, _ | 4, _, h => (h rfl).elim
  exact ⟨⟨he 0 1 rfl .green (by rw [c0, c1, fk1, fk4, sub_zero]),
      he 1 2 rfl .blue (by rw [c1, c2, fk4, fk3, klein_sub_eq_add]; exact krg),
      he 2 3 rfl .blue (by rw [c2, c3, fk3, fk4, klein_sub_eq_add]; exact kgr),
      he 3 4 rfl .red (by rw [c3, c4, fk4, fk2, klein_sub_eq_add]; exact kbg),
      he 4 0 rfl .blue (by rw [c4, c0, fk2, fk1, klein_sub_eq_add, zero_add])⟩,
    reachable_deg5_outer_of_colors hEP d₁ hdeg5 C .red 0 2 (by rw [c2, c0, fk3, fk1, zero_add])
      (fun j h1 h2 ↦ match j, h1, h2 with
        | 0, h, _ | 2, _, h => (h rfl).elim
        | 1, _, _ | 3, _, _ => by simp only [c1, c3, c0, c2]; exact ⟨k14.symm, k34.symm⟩
        | 4, _, _ => by rw [c4, c0, c2]; exact ⟨k12.symm, k23⟩),
    hkg35, fun h03 ↦ not_reachable_of_four_verts_deg5 hEP d₁ hdeg5 C .green (i₀ := 0) (i₁ := 2)
      (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by decide)
      ⟨by rw [c0, c2, fk1, fk3]; exact (EdgeColor.toKlein_ne_zero _).symm,
       by rw [c0, c2, fk1, fk3, krg]; exact (EdgeColor.toKlein_ne_zero _).symm⟩ h03 hkg35⟩
private lemma deg5_skeleton_of_standard {C₁ C₂ : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC₁ : Deg5StandardColoring hEP.isMPG d₁ C₁) (hC₂ : Deg5StandardColoring hEP.isMPG d₁ C₂) :
    let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    Deg5IsSkeletonEquivalent hEP.isMPG d₁
      (hS.rgbTilingOfColoringFour C₁) (hS.rgbTilingOfColoringFour C₂) :=
  (deg5IsSkeletonEquivalent_iff _ _ _ _).mpr
    ⟨deg5_outer_edges_eq _ _ _ (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC₁)
        (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC₂),
      ⟨fun _ ↦ reachable_red_v1_v3 hEP d₁ hdeg5 hC₂, fun _ ↦ reachable_red_v1_v3 hEP d₁ hdeg5 hC₁⟩,
      ⟨fun _ ↦ reachable_green_v1_v4 hEP d₁ hdeg5 hC₂,
        fun _ ↦ reachable_green_v1_v4 hEP d₁ hdeg5 hC₁⟩⟩
private lemma deg5_skeleton_of_v2Switched
    {C₁ C₂ : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC₁ : Deg5V2SwitchedColoring hEP.isMPG d₁ C₁)
    (hC₂ : Deg5V2SwitchedColoring hEP.isMPG d₁ C₂) :
    let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    Deg5IsSkeletonEquivalent hEP.isMPG d₁
      (hS.rgbTilingOfColoringFour C₁) (hS.rgbTilingOfColoringFour C₂) := by
  obtain ⟨he1, hkr1, _, hng1⟩ := deg5_v2Switched_outer_and_chains hEP d₁ hdeg5 hC₁
  obtain ⟨he2, hkr2, _, hng2⟩ := deg5_v2Switched_outer_and_chains hEP d₁ hdeg5 hC₂
  exact (deg5IsSkeletonEquivalent_iff _ _ _ _).mpr
    ⟨deg5_outer_edges_eq _ _ _ he1 he2, ⟨fun _ ↦ hkr2, fun _ ↦ hkr1⟩,
      ⟨fun h ↦ (hng1 h).elim, fun h ↦ (hng2 h).elim⟩⟩
private lemma not_deg5IsSkeletonEquivalentModSyn_standard_v2Switched
    {C₁ C₂ : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC₁ : Deg5StandardColoring hEP.isMPG d₁ C₁) (hC₂ : Deg5V2SwitchedColoring hEP.isMPG d₁ C₂) :
    let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    ¬ Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁
      (hS.rgbTilingOfColoringFour C₁) (hS.rgbTilingOfColoringFour C₂) := by
  intro hS hmod
  obtain ⟨σ, _, hchain⟩ := (deg5IsSkeletonEquivalentModSyn_iff _ _ _ _).mp hmod
  have h1 := (hchain .green).2.mp (reachable_green_v1_v4 hEP d₁ hdeg5 hC₁)
  rw [colorGraph_permute_eq] at h1
  obtain ⟨_, _, _, hng2⟩ := deg5_v2Switched_outer_and_chains hEP d₁ hdeg5 hC₂
  have hnd c (hc : c ≠ .green) : ¬ ((hS.rgbTilingOfColoringFour C₂).colorGraph c).Reachable
      (deg5OuterVert hEP.isMPG d₁ 0) (deg5OuterVert hEP.isMPG d₁ 3) :=
    not_reachable_of_color_diff hS C₂ c
      (by rw [hC₂.1, hC₂.2.2.2.1, fk1, fk4]; exact (EdgeColor.toKlein_ne_zero _).symm)
      (by rw [hC₂.1, hC₂.2.2.2.1, fk1, fk4, zero_add]; exact klein_ne_of_ne hc)
  cases hc : σ⁻¹ .green <;> rw [hc] at h1
  exacts [hnd .red (by decide) h1, hng2 h1, hnd .blue (by decide) h1]
end Sec3Helpers2

private lemma deg5_modSyn_of_skeleton [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (σ : Perm EdgeColor)
    {T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)}
    {C₁ C₂ : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)} {n : ℕ}
    (hS : IsSemiMPG (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁) n)
    (hT₁ : T₁ = hS.rgbTilingOfColoringFour C₁)
    (hT₂ : T₂.permute σ = hS.rgbTilingOfColoringFour C₂)
    (hsk : Deg5IsSkeletonEquivalent hM d₁ T₁ (T₂.permute σ))
    (hC₁ : C₁ (deg5OuterVert hM d₁ 0) = kleinColor1 ∧
      C₁ (deg5OuterVert hM d₁ 2) = kleinColor3 ∧ C₁ (deg5OuterVert hM d₁ 3) = kleinColor4)
    (hC₂ : C₂ (deg5OuterVert hM d₁ 0) = kleinColor1 ∧
      C₂ (deg5OuterVert hM d₁ 2) = kleinColor3 ∧ C₂ (deg5OuterVert hM d₁ 3) = kleinColor4) :
    Deg5IsSkeletonEquivalentModSyn hM d₁ T₁ T₂ := by
  have hnr (c : EdgeColor) T C (hT : T = hS.rgbTilingOfColoringFour C)
      (h : C (deg5OuterVert hM d₁ 0) = kleinColor1 ∧
        C (deg5OuterVert hM d₁ 2) = kleinColor3 ∧ C (deg5OuterVert hM d₁ 3) = kleinColor4) :
      (c ≠ .red → ¬ (T.colorGraph c).Reachable (deg5OuterVert hM d₁ 0)
        (deg5OuterVert hM d₁ 2)) ∧
      (c ≠ .green → ¬ (T.colorGraph c).Reachable (deg5OuterVert hM d₁ 0)
        (deg5OuterVert hM d₁ 3)) := hT ▸ ⟨fun hc ↦ not_reachable_of_color_diff hS C c
      (by rw [h.1, h.2.1, fk1, fk3]; exact (EdgeColor.toKlein_ne_zero _).symm)
      (by rw [h.1, h.2.1, fk1, fk3, zero_add]; exact klein_ne_of_ne hc),
    fun hc ↦ not_reachable_of_color_diff hS C c
      (by rw [h.1, h.2.2, fk1, fk4]; exact (EdgeColor.toKlein_ne_zero _).symm)
      (by rw [h.1, h.2.2, fk1, fk4, zero_add]; exact klein_ne_of_ne hc)⟩
  have hr c (hcr : c ≠ .red) :=
    iff_of_false ((hnr c T₁ C₁ hT₁ hC₁).1 hcr) ((hnr c _ C₂ hT₂ hC₂).1 hcr)
  have hg c (hcg : c ≠ .green) :=
    iff_of_false ((hnr c T₁ C₁ hT₁ hC₁).2 hcg) ((hnr c _ C₂ hT₂ hC₂).2 hcg)
  have hsk' := (deg5IsSkeletonEquivalent_iff hM d₁ T₁ (T₂.permute σ)).mp hsk
  exact (deg5IsSkeletonEquivalentModSyn_iff hM d₁ T₁ T₂).mpr ⟨σ, hsk'.1, fun c ↦ match c with
    | .red => ⟨hsk'.2.1, hg .red (by decide)⟩
    | .green => ⟨hr .green (by decide), hsk'.2.2⟩
    | .blue => ⟨hr .blue (by decide), hg .blue (by decide)⟩⟩

private lemma eq_ecsSet_of_colorSet_eq [Finite V] {G : SimpleGraph V} {M₀ : PlanarMap G}
    {d₀ : G.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n) (T₁ T₂ : RGBTiling M₀ d₀) (c : EdgeColor)
    (hT : T₂.colorSet c = T₁.colorSet c) :
    ∃ f : CanalLine M₀ d₀ (T₁.colorSet c) → Bool, T₂ = T₁.ecsSet c {L | f L = true} := by
  classical
  obtain ⟨C₁, rfl⟩ := hM₀.exists_coloringFour_of_rgbTiling T₁
  obtain ⟨C₂, hC₂⟩ := hM₀.exists_coloringFour_of_rgbTiling T₂
  let Δ v := (fin4EquivKlein (C₂ v) - fin4EquivKlein (C₁ v)) -
    (fin4EquivKlein (C₂ d₀.fst) - fin4EquivKlein (C₁ d₀.fst))
  have hstep {u v : V} (huv : G.Adj u v) : Δ v - Δ u = (T₂.color s(u, v)).toKlein -
      ((hM₀.rgbTilingOfColoringFour C₁).color s(u, v)).toKlein := by
    rw [hM₀.rgbTilingOfColoringFour_toKlein C₁ huv, ← hC₂,
      hM₀.rgbTilingOfColoringFour_toKlein C₂ huv]
    dsimp only [Δ]; abel
  have hgp_edge {u v : V} (huv : G.Adj u v) : c.grandProj (Δ v) = c.grandProj (Δ u) := by
    have h := Set.ext_iff.mp hT s(u, v)
    rw [T₂.mem_colorSet, (hM₀.rgbTilingOfColoringFour C₁).mem_colorSet] at h
    rw [← sub_eq_zero, ← map_sub, hstep huv, map_sub, sub_eq_zero]
    exact zmod2_eq_of_iff (by simp only [EdgeColor.grandProj_eq_zero_iff]
                              exact ⟨fun hc ↦ (h.mp ⟨huv, hc⟩).2, fun hc ↦ (h.mpr ⟨huv, hc⟩).2⟩)
  have hgp0 (v : V) : c.grandProj (Δ v) = 0 := by
    obtain ⟨p⟩ := (hM₀.2.1.connected (by decide)) d₀.fst v
    have hw : ∀ {a b : V}, G.Walk a b → c.grandProj (Δ b) = c.grandProj (Δ a) := fun q ↦ by
      induction q with | nil => rfl | cons h _ ih => exact ih.trans (hgp_edge h)
    rw [hw p, show Δ d₀.fst = 0 from sub_self _, map_zero]
  have hΔ_or (v : V) : Δ v = 0 ∨ Δ v = c.toKlein := by
    by_cases h0 : Δ v = 0; · exact .inl h0
    have hgp := hgp0 v
    rw [← EdgeColor.toKlein_ofKlein (Δ v) h0, EdgeColor.grandProj_eq_zero_iff] at hgp
    exact .inr ((EdgeColor.toKlein_ofKlein (Δ v) h0).symm.trans (congrArg EdgeColor.toKlein hgp))
  let B : Set (edgeSubgraph G ((hM₀.rgbTilingOfColoringFour C₁).colorSet c)).ConnectedComponent :=
    {K | ∃ v, (edgeSubgraph G _).connectedComponentMk v = K ∧ Δ v = c.toKlein}
  have hB_iff (v : V) : (edgeSubgraph G _).connectedComponentMk v ∈ B ↔ Δ v = c.toKlein :=
    ⟨fun ⟨u, hu, hΔu⟩ ↦ by
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hu
      have hp : ∀ {a b : V}, (edgeSubgraph G
          ((hM₀.rgbTilingOfColoringFour C₁).colorSet c)).Walk a b → Δ a = Δ b := fun q ↦ by
        induction q with | nil => rfl | cons h _ ih =>
          obtain ⟨huv_G, huvm⟩ := edgeSubgraph_adj.mp h; have hd := hstep huv_G
          rw [((RGBTiling.mem_colorSet _ _ _).mp huvm).2,
            ((T₂.mem_colorSet _ _).mp (hT.symm ▸ huvm)).2, sub_self, sub_eq_zero] at hd
          exact hd.symm.trans ih
      exact (hp p).symm.trans hΔu, fun hv ↦ ⟨v, rfl, hv⟩⟩
  have hT₂_eq : hM₀.rgbTilingOfColoringFour (vcsSetColoring hM₀ C₁ c B) = T₂ := by
    ext e he; induction e using Sym2.ind with | _ u v =>
    apply EdgeColor.toKlein_injective; rw [hM₀.rgbTilingOfColoringFour_toKlein _ he]
    have hsh x : fin4EquivKlein (vcsSetColoring hM₀ C₁ c B x) = fin4EquivKlein (C₁ x) + Δ x := by
      by_cases hx : (edgeSubgraph G _).connectedComponentMk x ∈ B
      · rw [vcsSetColoring_toKlein_of_mem hM₀ C₁ c B hx, (hB_iff x).mp hx]
      · rw [vcsSetColoring_toKlein_of_notMem hM₀ C₁ c B hx,
          (hΔ_or x).resolve_right (mt (hB_iff x).mpr hx), add_zero]
    rw [hsh v, hsh u, show (fin4EquivKlein (C₁ v) + Δ v) - (fin4EquivKlein (C₁ u) + Δ u) =
      (fin4EquivKlein (C₁ v) - fin4EquivKlein (C₁ u)) + (Δ v - Δ u) by abel,
      ← hM₀.rgbTilingOfColoringFour_toKlein C₁ he, hstep he]; abel
  let hT₁ := (hM₀.rgbTilingOfColoringFour C₁).isRTiling_colorSet c
  let S := {L | ∃ C_a ∈ B, ∃ C_b ∉ B, CanalLine.bankPair hM₀ hT₁ L = s(C_a, C_b)}
  refine ⟨fun L ↦ decide (L ∈ S), ?_⟩
  rw [← hT₂_eq, rgbTilingOfColoringFour_vcsSetColoring]; congr 1; ext L; simp [S]

/-- **Examples 10.7 and 10.9 (`RGB2_nolineno.tex:291-299, 316-318`), part 1 (`ecs` on
`rCL(v₁v₂)`)**: performing ECS on `rCL(v₁v₂)` equals simultaneous VCS on the `rC(v₂)`-side of
`rCL(v₁v₂)`, produces a `Deg5V2SwitchedColoring` `(1, 4, 3, 4, 2)` with `K_g|_{v₃}^{v₅}`, is
skeleton-equivalent and congruent to VCS on `rC(v₂)`, and is congruent to `T_rgb`. -/
theorem ecs_rCL12 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet .red
    let rCL12 := majorRedCanal12 hEP d₁ hdeg5 hC
    let rC2 := majorRedBlockV2 hEP d₁ hdeg5 C
    let C_side12 := vcsSetColoring hSemi C .red
      {K | rCL12.blockPotential hSemi hT K = rCL12.blockPotential hSemi hT rC2}
    let T_12 := T_rgb.ecs .red rCL12
    let T_v2 := hSemi.rgbTilingOfColoringFour (vcsColoring hSemi C .red rC2)
    T_12 = hSemi.rgbTilingOfColoringFour C_side12 ∧
    Deg5V2SwitchedColoring hEP.isMPG d₁ C_side12 ∧
    Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_12 T_v2 ∧
    Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_12 T_v2 ∧
    RGBTiling.IsCongruent T_rgb T_12 := by
  classical
  intro hSemi T_rgb hT rCL12 rC2 C_side12 T_12 T_v2
  obtain ⟨hn13, h2, h45⟩ := deg5_side_potentials hEP d₁ hdeg5 hC {rCL12}
  have h2m := h2.mpr (Finset.mem_singleton_self _)
  have hcs := canalSideSet_singleton hSemi hT rCL12 _ h2m
  rw [hcs] at hn13 h2 h45
  obtain ⟨hv0, hv2, _, hv1m, hv34, _⟩ := vcsSet_deg5_outer_vals hEP d₁ hdeg5 hC _ hn13
  have h45n := mt h45.mp
    (Finset.notMem_singleton.mpr (majorRedCanal12_ne_majorRedCanal34 hEP d₁ hdeg5 hC).symm)
  have hC_side : T_12 = hSemi.rgbTilingOfColoringFour C_side12 :=
    (ecs_eq_vcsSet_side hSemi C .red rCL12 _).symm
  have hC_side' : Deg5V2SwitchedColoring hEP.isMPG d₁ C_side12 :=
    ⟨hv0, hv1m (h2.mpr (Finset.mem_singleton_self _)), hv2, (hv34 h45n).1, (hv34 h45n).2⟩
  have hC_v2 := deg5_vcs_red_v2_outer hEP d₁ hdeg5 hC
  have hsk : Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_12 T_v2 := by
    rw [hC_side]; exact deg5_skeleton_of_v2Switched hEP d₁ hdeg5 hC_side' hC_v2
  exact ⟨hC_side, hC_side', hsk, deg5_modSyn_of_skeleton hEP.isMPG d₁ 1 hSemi hC_side
      (permute_one_eq _) (by rw [permute_one_eq]; exact hsk)
      ⟨hC_side'.1, hC_side'.2.2.1, hC_side'.2.2.2.1⟩ ⟨hC_v2.1, hC_v2.2.2.1, hC_v2.2.2.2.1⟩,
    T_rgb.isCongruent_ecs .red rCL12⟩

private lemma ecs_all_cases_deg5 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) (F : Finset _) :
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    let rCL12 := majorRedCanal12 hEP d₁ hdeg5 hC; let rCL34 := majorRedCanal34 hEP d₁ hdeg5 hC
    (rCL12 ∉ F → rCL34 ∉ F →
      Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_rgb (T_rgb.ecsSet .red (↑F : Set _))) ∧
    (rCL12 ∈ F → rCL34 ∉ F → Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁
      (T_rgb.ecs .red rCL12) (T_rgb.ecsSet .red (↑F : Set _))) ∧
    (rCL12 ∈ F → rCL34 ∈ F → Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb
        ((T_rgb.ecsSet .red (↑F : Set _)).permute EdgeColor.red.otherSwap) ∧
      Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_rgb (T_rgb.ecsSet .red (↑F : Set _))) ∧
    (rCL12 ∉ F → rCL34 ∈ F → (∀ C_v2, Deg5V2SwitchedColoring hEP.isMPG d₁ C_v2 →
        Deg5IsSkeletonEquivalent hEP.isMPG d₁
          ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C_v2)
          ((T_rgb.ecsSet .red (↑F : Set _)).permute EdgeColor.red.otherSwap)) ∧
      Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁
        (T_rgb.ecs .red rCL12) (T_rgb.ecsSet .red (↑F : Set _))) := by
  classical
  intro T_rgb rCL12 rCL34; let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let hT := T_rgb.isRTiling_colorSet .red
  let C' := vcsSetColoring hS C .red
    (canalSideSet hS hT F fun L ↦ L.blockPotential hS hT (majorRedBlockV13 hEP d₁ hdeg5 C) + 1)
  have hecs : T_rgb.ecsSet .red (↑F : Set _) = hS.rgbTilingOfColoringFour C' :=
    (rgbTilingOfColoringFour_ecsSet_eq_vcsSet hS C .red F _).symm
  obtain ⟨h13, h2m, h45m⟩ := deg5_side_potentials hEP d₁ hdeg5 hC F
  obtain ⟨hC'0, hC'2, hC'1n, hC'1m, hC'34n, hC'34m⟩ := vcsSet_deg5_outer_vals hEP d₁ hdeg5 hC _ h13
  obtain ⟨hc0, _, hc2, hc3, _⟩ := (deg5StandardColoring_iff _ d₁ C).mp hC
  obtain ⟨h12_eq, hC12, _, _, _⟩ := ecs_rCL12 hEP d₁ hdeg5 hC
  let C_sw := permColoring C' (Equiv.swap kleinColor2 kleinColor4)
  have hperm : (T_rgb.ecsSet .red (↑F : Set _)).permute EdgeColor.red.otherSwap =
      hS.rgbTilingOfColoringFour C_sw := hecs ▸ rgbTilingOfColoringFour_swap24 hS C'
  have hsw x {k} (hx : C' x = k) := congrArg (Equiv.swap kleinColor2 kleinColor4) hx
  refine ⟨fun hf12 hf34 ↦ ?_, fun hf12 hf34 ↦ ?_, fun hf12 hf34 ↦ ?_, fun hf12 hf34 ↦ ?_⟩
  · obtain ⟨h3', h4'⟩ := hC'34n (mt h45m.mp hf34)
    have hC' : Deg5StandardColoring hEP.isMPG d₁ C' :=
      (deg5StandardColoring_iff _ _ _).mpr ⟨hC'0, hC'1n (mt h2m.mp hf12), hC'2, h3', h4'⟩
    exact deg5_modSyn_of_skeleton hEP.isMPG d₁ 1 hS rfl (hecs ▸ permute_one_eq _)
      (by rw [permute_one_eq, hecs]; exact deg5_skeleton_of_standard hEP d₁ hdeg5 hC hC')
      ⟨hc0, hc2, hc3⟩ ⟨hC'0, hC'2, h3'⟩
  · obtain ⟨h3', h4'⟩ := hC'34n (mt h45m.mp hf34)
    have hC' : Deg5V2SwitchedColoring hEP.isMPG d₁ C' :=
      ⟨hC'0, hC'1m (h2m.mpr hf12), hC'2, h3', h4'⟩
    exact deg5_modSyn_of_skeleton hEP.isMPG d₁ 1 hS h12_eq (hecs ▸ permute_one_eq _)
      (by rw [permute_one_eq, hecs, h12_eq]
          exact deg5_skeleton_of_v2Switched hEP d₁ hdeg5 hC12 hC')
      ⟨hC12.1, hC12.2.2.1, hC12.2.2.2.1⟩ ⟨hC'.1, hC'.2.2.1, hC'.2.2.2.1⟩
  · obtain ⟨h3', h4'⟩ := hC'34m (h45m.mpr hf34)
    have hC_sw : Deg5StandardColoring hEP.isMPG d₁ C_sw := (deg5StandardColoring_iff _ _ _).mpr
      ⟨(hsw _ hC'0).trans swap24_1,
       (hsw _ (hC'1m (h2m.mpr hf12))).trans (Equiv.swap_apply_right _ _),
       (hsw _ hC'2).trans swap24_3, (hsw _ h3').trans (Equiv.swap_apply_left _ _),
       (hsw _ h4').trans (Equiv.swap_apply_right _ _)⟩
    have hsk : Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb
        ((T_rgb.ecsSet .red (↑F : Set _)).permute EdgeColor.red.otherSwap) := by
      rw [hperm]; exact deg5_skeleton_of_standard hEP d₁ hdeg5 hC hC_sw
    obtain ⟨hs0, _, hs2, hs3, _⟩ := (deg5StandardColoring_iff _ _ _).mp hC_sw
    exact ⟨hsk, deg5_modSyn_of_skeleton hEP.isMPG d₁ EdgeColor.red.otherSwap hS rfl hperm hsk
      ⟨hc0, hc2, hc3⟩ ⟨hs0, hs2, hs3⟩⟩
  · obtain ⟨h3', h4'⟩ := hC'34m (h45m.mpr hf34)
    have hC_sw : Deg5V2SwitchedColoring hEP.isMPG d₁ C_sw :=
      ⟨(hsw _ hC'0).trans swap24_1,
       (hsw _ (hC'1n (mt h2m.mp hf12))).trans (Equiv.swap_apply_left _ _),
       (hsw _ hC'2).trans swap24_3, (hsw _ h3').trans (Equiv.swap_apply_left _ _),
       (hsw _ h4').trans (Equiv.swap_apply_right _ _)⟩
    have hsk C_v2 (hCv2 : Deg5V2SwitchedColoring hEP.isMPG d₁ C_v2) :
        Deg5IsSkeletonEquivalent hEP.isMPG d₁ (hS.rgbTilingOfColoringFour C_v2)
          ((T_rgb.ecsSet .red (↑F : Set _)).permute EdgeColor.red.otherSwap) := by
      rw [hperm]; exact deg5_skeleton_of_v2Switched hEP d₁ hdeg5 hCv2 hC_sw
    exact ⟨hsk, deg5_modSyn_of_skeleton hEP.isMPG d₁ EdgeColor.red.otherSwap hS h12_eq
      hperm (by rw [h12_eq]; exact hsk _ hC12)
      ⟨hC12.1, hC12.2.2.1, hC12.2.2.2.1⟩ ⟨hC_sw.1, hC_sw.2.2.1, hC_sw.2.2.2.1⟩⟩

/-- **Example 10.9 (`RGB2_nolineno.tex:318-319`), part 2 (`ecs` on `rCL(v₃v₄)`)**:
performing ECS on `rCL(v₃v₄)` equals simultaneous VCS on the `rC(v₄; v₅)`-side of `rCL(v₃v₄)`,
connects `v₃` and `v₅` by a `.blue` Kempe chain (which becomes `.green` after the synonym swap
`red.otherSwap`), is skeleton-equivalent to `T_v2` modulo `red.otherSwap`, and is congruent to
`T_rgb`. -/
theorem ecs_rCL34 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet .red
    let rCL12 := majorRedCanal12 hEP d₁ hdeg5 hC
    let rCL34 := majorRedCanal34 hEP d₁ hdeg5 hC
    let rC45 := majorRedBlockV45 hEP d₁ hdeg5 C
    let C_side34 := vcsSetColoring hSemi C .red
      {K | rCL34.blockPotential hSemi hT K = rCL34.blockPotential hSemi hT rC45}
    let T_34 := T_rgb.ecs .red rCL34
    let T_v2 := hSemi.rgbTilingOfColoringFour
      (vcsColoring hSemi C .red (majorRedBlockV2 hEP d₁ hdeg5 C))
    let w := deg5OuterVert hEP.isMPG d₁
    T_34 = hSemi.rgbTilingOfColoringFour C_side34 ∧
    (T_34.colorGraph .blue).Reachable (w 2) (w 4) ∧
    ((T_34.permute EdgeColor.red.otherSwap).colorGraph .green).Reachable (w 2) (w 4) ∧
    Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_v2 (T_34.permute EdgeColor.red.otherSwap) ∧
    Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ (T_rgb.ecs .red rCL12) T_34 ∧
    RGBTiling.IsCongruent T_rgb T_34 := by
  classical
  intro hSemi T_rgb hT rCL12 rCL34 rC45 C_side34 T_34 T_v2 w
  have hT_eq : T_34 = T_rgb.ecsSet .red (↑({rCL34} : Finset _) : Set _) := by
    rw [Finset.coe_singleton, ← RGBTiling.ecs_def]
  have hne := majorRedCanal12_ne_majorRedCanal34 hEP d₁ hdeg5 hC
  obtain ⟨hsk_all, hms⟩ := (ecs_all_cases_deg5 hEP d₁ hdeg5 hC {rCL34}).2.2.2
    (Finset.notMem_singleton.mpr hne) (Finset.mem_singleton_self _)
  obtain ⟨h13, h2m, h45m⟩ := deg5_side_potentials hEP d₁ hdeg5 hC {rCL34}
  have hC_side : T_34 = hSemi.rgbTilingOfColoringFour C_side34 :=
    (ecs_eq_vcsSet_side hSemi C .red rCL34 _).symm
  have h45mem := h45m.mpr (Finset.mem_singleton_self _)
  rw [canalSideSet_singleton hSemi hT rCL34 _ h45mem] at h13 h2m h45m
  obtain ⟨hv0, hv2, hv1n, _, _, hv34m⟩ := vcsSet_deg5_outer_vals hEP d₁ hdeg5 hC _ h13
  have hv1 := hv1n (mt h2m.mp (Finset.notMem_singleton.mpr hne))
  obtain ⟨hv3, hv4⟩ := hv34m (h45m.mpr (Finset.mem_singleton_self _))
  obtain ⟨_, k13, k14, k23, k24, _⟩ := kleinColors_pairwise_ne
  have hb35 : (T_34.colorGraph .blue).Reachable (w 2) (w 4) := by
    rw [hC_side]; exact reachable_deg5_outer_of_colors hEP d₁ hdeg5 C_side34 .blue 2 4
      (by rw [hv4, hv2, fk4, fk3]; exact krb.symm) fun
        | 0, _, _ => by rw [hv0, hv2, hv4]; exact ⟨k13, k14⟩
        | 1, _, _ => by rw [hv1, hv2, hv4]; exact ⟨k23, k24⟩
        | 3, _, _ => by rw [hv3, hv2, hv4]; exact ⟨k23, k24⟩
        | 2, h, _ | 4, _, h => (h rfl).elim
  have hg35 :
      ((T_34.permute EdgeColor.red.otherSwap).colorGraph .green).Reachable (w 2) (w 4) := by
    rw [colorGraph_permute_eq, show (EdgeColor.red.otherSwap)⁻¹ .green = .blue from by
      rw [Perm.inv_def, Equiv.symm_apply_eq]; exact EdgeColor.otherSwap_red_blue.symm]
    exact hb35
  exact ⟨hC_side, hb35, hg35, hT_eq ▸ hsk_all _ (deg5_vcs_red_v2_outer hEP d₁ hdeg5 hC),
    hT_eq ▸ hms, T_rgb.isCongruent_ecs .red rCL34⟩

/-- **Example 10.9 (`RGB2_nolineno.tex:319-320`), part 3 (`ecsSet` on `{rCL(v₁v₂), rCL(v₃v₄)}`)**:
performing ECS simultaneously on `{rCL(v₁v₂), rCL(v₃v₄)}` equals `vcsSetColoring` on the
complement of `rC(v₂) ∪ rC(v₄; v₅)` (up to minor attached subtrees, sharing the same skeleton
modulo `.red.otherSwap` with `T_rgb` and with `vcsColoring` on `rC(v₁; v₃)`), hence lies in
`[T_rgb]` modulo synonym and is congruent to `T_rgb`. -/
theorem ecs_rCL12_rCL34 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let rCL12 := majorRedCanal12 hEP d₁ hdeg5 hC
    let rCL34 := majorRedCanal34 hEP d₁ hdeg5 hC
    let rC13 := majorRedBlockV13 hEP d₁ hdeg5 C
    let T_1234 := T_rgb.ecsSet .red {rCL12, rCL34}
    let T_13 := hSemi.rgbTilingOfColoringFour (vcsColoring hSemi C .red rC13)
    (∃ B : Set (edgeSubgraph _ (T_rgb.colorSet .red)).ConnectedComponent,
      rC13 ∈ B ∧ majorRedBlockV2 hEP d₁ hdeg5 C ∉ B ∧ majorRedBlockV45 hEP d₁ hdeg5 C ∉ B ∧
      T_1234 = hSemi.rgbTilingOfColoringFour (vcsSetColoring hSemi C .red B)) ∧
    Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb (T_1234.permute EdgeColor.red.otherSwap) ∧
    Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_rgb T_1234 ∧
    Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb (T_13.permute EdgeColor.red.otherSwap) ∧
    Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_13 T_1234 ∧
    RGBTiling.IsCongruent T_rgb T_1234 := by
  classical
  intro hSemi T_rgb rCL12 rCL34 rC13 T_1234 T_13
  let hT := T_rgb.isRTiling_colorSet .red
  have hT_eq : T_1234 = T_rgb.ecsSet .red (↑({rCL12, rCL34} : Finset _) : Set _) := by
    rw [Finset.coe_insert, Finset.coe_singleton]
  let B₀ := canalSideSet hSemi hT {rCL12, rCL34} fun L ↦ L.blockPotential hSemi hT rC13 + 1
  obtain ⟨h13, h2m, h45m⟩ := deg5_side_potentials hEP d₁ hdeg5 hC {rCL12, rCL34}
  have hecs : T_rgb.ecsSet .red (↑({rCL12, rCL34} : Finset _) : Set _) =
      hSemi.rgbTilingOfColoringFour (vcsSetColoring hSemi C .red B₀) :=
    (rgbTilingOfColoringFour_ecsSet_eq_vcsSet hSemi C .red {rCL12, rCL34} _).symm
  obtain ⟨hsk1234, hms1234⟩ := (ecs_all_cases_deg5 hEP d₁ hdeg5 hC {rCL12, rCL34}).2.2.1
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let C_13 := vcsColoring hSemi C .red rC13
  let C_13_norm := permColoring C_13 (Equiv.swap kleinColor1 kleinColor3)
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff _ d₁ C).mp hC
  obtain ⟨hne12, hne13_45, _⟩ := majorRedBlocks_pairwise_ne hEP d₁ hdeg5 hC
  obtain ⟨k12, _, k14, k23, _, k34⟩ := kleinColors_pairwise_ne
  have hT13_norm : T_13.permute EdgeColor.red.otherSwap =
      hSemi.rgbTilingOfColoringFour C_13_norm := rgbTilingOfColoringFour_swap13 hSemi C_13
  have hn (u : ({d₁.fst}ᶜ : Set V)) (hu : (edgeSubgraph _ _).connectedComponentMk u ≠ rC13)
      {k} (h : C u = k) := (vcsColoring_apply_of_notMem hSemi C .red rC13 hu).trans h
  have hv0 : C_13 (deg5OuterVert hEP.isMPG d₁ 0) = kleinColor3 :=
    vcs_mem_color_eq hSemi C .red (majorRedBlockV13_def _ _ _ _).symm hc0
      (by rw [fk1, fk3, zero_add])
  have hv2 : C_13 (deg5OuterVert hEP.isMPG d₁ 2) = kleinColor1 :=
    vcs_mem_color_eq hSemi C .red (w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC) hc2
      (by rw [fk3, fk1, klein_add_self])
  have hC13_std : Deg5StandardColoring hEP.isMPG d₁ C_13_norm :=
    (deg5StandardColoring_iff _ _ _).mpr
      ⟨by change Equiv.swap _ _ (C_13 _) = _; rw [hv0, Equiv.swap_apply_right],
       by change Equiv.swap _ _ (C_13 _) = _
          rw [hn _ (by rw [← majorRedBlockV2_def]; exact hne12) hc1,
            Equiv.swap_apply_of_ne_of_ne k12.symm k23],
       by change Equiv.swap _ _ (C_13 _) = _; rw [hv2, Equiv.swap_apply_left],
       by change Equiv.swap _ _ (C_13 _) = _
          rw [hn _ (by rw [← majorRedBlockV45_def]; exact hne13_45.symm) hc3,
            Equiv.swap_apply_of_ne_of_ne k14.symm k34.symm],
       by change Equiv.swap _ _ (C_13 _) = _
          rw [hn _ (by rw [w4_mem_majorRedBlockV45 hEP d₁ hdeg5 hC]; exact hne13_45.symm) hc4,
            Equiv.swap_apply_of_ne_of_ne k12.symm k23]⟩
  have hsk13 : Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb
      (T_13.permute EdgeColor.red.otherSwap) := by
    rw [hT13_norm]; exact deg5_skeleton_of_standard hEP d₁ hdeg5 hC hC13_std
  obtain ⟨hn0, _, hn2, hn3, _⟩ := (deg5StandardColoring_iff _ _ _).mp hC13_std
  have hms13 := deg5_modSyn_of_skeleton hEP.isMPG d₁ EdgeColor.red.otherSwap hSemi rfl
    hT13_norm hsk13 ⟨hc0, hc2, hc3⟩ ⟨hn0, hn2, hn3⟩
  have heq_mod := deg5IsSkeletonEquivalentModSyn_equivalence hEP.isMPG (card4_of_ep hEP) d₁ hdeg5
  exact ⟨⟨B₀ᶜ, h13, Set.notMem_compl_iff.mpr (h2m.mpr (Finset.mem_insert_self _ _)),
      Set.notMem_compl_iff.mpr
        (h45m.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
      by rw [vcsSetColoring_compl_tiling, hT_eq, hecs]⟩,
    hT_eq ▸ hsk1234, hT_eq ▸ hms1234, hsk13, hT_eq ▸ heq_mod.trans (heq_mod.symm hms13) hms1234,
    T_rgb.isCongruent_ecsSet .red {rCL12, rCL34}⟩

/-- **Two Congruence/Equivalence Orbits under Fixed `T_r` (`RGB2_nolineno.tex:334-336`)**:
every `RGBTiling` `T` on `EP - {v₀}` with `T.colorSet .red = T_rgb.colorSet .red` is congruent to
`T_rgb` (`RGBTiling.IsCongruent`) and is obtained from `T_rgb` by simultaneous ECS `T_rgb.ecsSet
.red {L | f L = true}` (`2^N` tilings), collapsing modulo `Deg5IsSkeletonEquivalentModSyn` into
exactly two disjoint orbits `[T_rgb]` (`f rCL12 = f rCL34`) and `[T_rgb.ecs .red rCL12]`
(`f rCL12 ≠ f rCL34`). -/
theorem deg5_two_orbits_of_fixed_redSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let T_r := T_rgb.colorSet .red
    let rCL12 := majorRedCanal12 hEP d₁ hdeg5 hC
    let rCL34 := majorRedCanal34 hEP d₁ hdeg5 hC
    (∀ T : RGBTiling (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁),
      T.colorSet .red = T_r →
      RGBTiling.IsCongruent T_rgb T ∧
      ∃ f : CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁)
          T_r → Bool,
        T = T_rgb.ecsSet .red {L | f L = true} ∧
        (f rCL12 = f rCL34 → Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_rgb T) ∧
        (f rCL12 ≠ f rCL34 →
          Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ (T_rgb.ecs .red rCL12) T)) ∧
    ¬ Deg5IsSkeletonEquivalentModSyn hEP.isMPG d₁ T_rgb (T_rgb.ecs .red rCL12) := by
  classical
  intro hSemi T_rgb T_r rCL12 rCL34
  let _ := Fintype.ofFinite (CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
    (deleteVertexOuterDart hEP.isMPG d₁) T_r)
  obtain ⟨h12_eq, hC12, _, _, _⟩ := ecs_rCL12 hEP d₁ hdeg5 hC
  refine ⟨fun T hT_eq ↦ ?_, h12_eq ▸
    not_deg5IsSkeletonEquivalentModSyn_standard_v2Switched hEP d₁ hdeg5 hC hC12⟩
  obtain ⟨f, hf⟩ := eq_ecsSet_of_colorSet_eq hSemi T_rgb T .red hT_eq
  let F := ({L | f L = true} : Set _).toFinset
  have hnot L (hL : f L = false) : L ∉ F := fun h ↦ by
    rw [Set.mem_toFinset] at h; change f L = true at h; simp [hL] at h
  obtain ⟨hff, htf, htt, hft⟩ := ecs_all_cases_deg5 hEP d₁ hdeg5 hC F
  rw [Set.coe_toFinset] at hff htf htt hft
  refine ⟨hf ▸ T_rgb.isCongruent_ecsSet .red {L | f L = true}, f, hf, fun heq ↦ ?_, fun hne ↦ ?_⟩
  · cases h12 : f rCL12 <;> cases h34 : f rCL34 <;>
      try exact absurd (h12.symm.trans (heq.trans h34)) (by decide)
    · rw [hf]; exact hff (hnot _ h12) (hnot _ h34)
    · rw [hf]; exact (htt (Set.mem_toFinset.mpr h12) (Set.mem_toFinset.mpr h34)).2
  · cases h12 : f rCL12 <;> cases h34 : f rCL34 <;>
      try exact (hne (h12.trans h34.symm)).elim
    · rw [hf]; exact (hft (hnot _ h12) (Set.mem_toFinset.mpr h34)).2
    · rw [hf]; exact htf (Set.mem_toFinset.mpr h12) (hnot _ h34)

end Example109AndTwoOrbits

/-! ### 4. Subsection 10.4: $EP - \{e\}$ vs $EP - \{v_0\}$ (`RGB2_nolineno.tex:359-394`) -/

section Subsection104
variable {V : Type*}

private lemma walk_congr {U : Type*} {H : SimpleGraph U} {u₁ v₁ u₂ v₂ : U} (hu : u₁ = u₂)
    (hv : v₁ = v₂) (h : ∃ P : H.Walk u₁ v₁, P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) :
    ∃ P : H.Walk u₂ v₂, P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by subst hu hv; exact h

section Sec4Helpers
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : PlanarMap G}
private lemma deg5_dart_nb (hM : IsMPG M) (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5)
    (i : Fin 5) : let e := (M.rot⁻¹ ^ i.1) d₁; let w := deg5OuterVert hM d₁
    e.fst = d₁.fst ∧ e.snd = (w i).1 ∧
    (M.facePerm e).snd = (w (i + 1)).1 ∧ (M.facePerm e.symm).snd = (w (i - 1)).1 := by
  intro e w
  have hfst : ∀ n : ℕ, ((M.rot⁻¹ ^ n) d₁).fst = d₁.fst := Nat.rec rfl fun n ih ↦ by
    rw [pow_succ', Perm.mul_apply]; have h := M.rot_fst (M.rot⁻¹ ((M.rot⁻¹ ^ n) d₁))
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at h; exact h.symm.trans ih
  have hmin : Function.minimalPeriod (M.rot⁻¹ : Perm G.Dart) d₁ = 5 := by
    rw [← hdeg5, ← minimalPeriod_rot_eq_degree M d₁, Function.minimalPeriod_eq_minimalPeriod_iff]
    intro m; simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    exact ⟨fun h ↦ by
        have h' := congrArg (M.rot ^ m) h
        rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply] at h'; exact h'.symm,
      fun h ↦ by
        have h' := congrArg ((M.rot⁻¹ : Perm G.Dart) ^ m) h
        rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at h'; exact h'.symm⟩
  have hmod m : (M.rot⁻¹ ^ m) d₁ = (M.rot⁻¹ ^ (m % 5)) d₁ := by
    simpa only [Perm.coe_pow, ← hmin] using (Function.iterate_mod_minimalPeriod_eq
      (f := (M.rot⁻¹ : Perm G.Dart)) (x := d₁) (n := m)).symm
  have hfp2 x : M.facePerm (M.facePerm x) = (M.rot⁻¹ x).symm := M.facePerm.injective <| by
    have h1 : M.facePerm (M.facePerm (M.facePerm x)) = x := by
      have h := facePerm_pow_minimalPeriod M x; rw [hM.2.2 x] at h
      simpa [show 3 = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply] using h
    rw [h1, M.facePerm_apply, Dart.symm_symm]; simp only [Perm.inv_def, Equiv.apply_symm_apply]
  refine ⟨hfst i.1, (deg5OuterVert_val hM d₁ i).symm, ?_, ?_⟩
  · rw [← M.facePerm_fst (M.facePerm e), hfp2 e, ← Perm.mul_apply, ← pow_succ', hmod (i.1 + 1),
      show (i.1 + 1) % 5 = (i + 1).1 from by fin_cases i <;> rfl]
    exact (deg5OuterVert_val hM d₁ (i + 1)).symm
  · have h1 : M.rot⁻¹ ((M.rot⁻¹ ^ (i - 1).1) d₁) = e := by rw [← Perm.mul_apply, ← pow_succ',
      hmod ((i - 1).1 + 1), show ((i - 1).1 + 1) % 5 = i.1 from by fin_cases i <;> rfl]
    have hrot := congrArg M.rot h1; simp only [Perm.inv_def, Equiv.apply_symm_apply] at hrot
    rw [M.facePerm_apply, Dart.symm_symm, ← hrot]; exact (deg5OuterVert_val hM d₁ (i - 1)).symm
private lemma exists_extDeg5 (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4))
    (D : Set (Sym2 V)) (k₀ : Fin 4) (hk : ∀ i : Fin 5,
      s(d₁.fst, (deg5OuterVert hEP.isMPG d₁ i).1) ∉ D → k₀ ≠ C (deg5OuterVert hEP.isMPG d₁ i)) :
    ∃ C_ext : (G.deleteEdges D).Coloring (Fin 4),
      C_ext d₁.fst = k₀ ∧ ∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u := by
  classical
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ ({d₁.fst}ᶜ : Set V) then C ⟨x, hx⟩ else k₀)
      fun {x y} hxy ↦ ?_,
    by change (if hx : d₁.fst ∈ ({d₁.fst}ᶜ : Set V) then C ⟨d₁.fst, hx⟩ else k₀) = k₀
       exact dite_eq_right fun h ↦ absurd rfl h,
    fun u ↦ by change (if hx : u.1 ∈ ({d₁.fst}ᶜ : Set V) then C ⟨u.1, hx⟩ else k₀) = C u
               exact dite_eq_left u.2⟩
  rw [deleteEdges_adj] at hxy; split_ifs with hx hy hy2
  · exact C.valid hxy.1
  · have hy' := not_not.mp hy; subst hy'
    obtain ⟨i, hi⟩ := exists_deg5OuterVert_of_adj hEP.isMPG d₁ hdeg5 (u := ⟨x, hx⟩) hxy.1.symm
    rw [← hi]; exact (hk i (by simpa [hi, Sym2.eq_swap] using hxy.2)).symm
  · have hx' := not_not.mp hx; subst hx'
    obtain ⟨i, hi⟩ := exists_deg5OuterVert_of_adj hEP.isMPG d₁ hdeg5 (u := ⟨y, hy2⟩) hxy.1
    rw [← hi]; exact hk i (by simpa [hi] using hxy.2)
  · exact (hxy.1.ne ((not_not.mp hx).trans (not_not.mp hy2).symm)).elim
private lemma sym2_fst_outer_ne (hM : IsMPG M) (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5)
    {i j : Fin 5} (hne : i ≠ j) :
    s(d₁.fst, (deg5OuterVert hM d₁ i).1) ≠ s(d₁.fst, (deg5OuterVert hM d₁ j).1) := fun h ↦
  (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hne (deg5OuterVert_injective hM d₁ hdeg5
    (Subtype.ext h2))) fun ⟨h1, _⟩ ↦ (deg5OuterVert hM d₁ j).2 h1.symm
private lemma adj_del_outer_succ (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {D : Set (Sym2 V)} (hD : ∀ e ∈ D, d₁.fst ∈ e) (i j : Fin 5)
    (hij : j = i + 1) :
    (G.deleteEdges D).Adj (deg5OuterVert hM d₁ i).1 (deg5OuterVert hM d₁ j).1 := by
  subst hij; exact deleteEdges_adj.mpr ⟨adj_deg5OuterVert_succ hM hcard4 d₁ hdeg5 i, fun hm ↦
    (Sym2.mem_iff.mp (hD _ hm)).elim (fun h ↦ (deg5OuterVert hM d₁ i).2 h.symm)
      fun h ↦ (deg5OuterVert hM d₁ (i + 1)).2 h.symm⟩
private lemma epColFst (hEP : IsExtremumNon4ColorableMPG M) (d₁ d₀ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    {C_ext : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4)} {i₀ i : Fin 5}
    (hs : s(d₀.fst, d₀.snd) = s(d₁.fst, (deg5OuterVert hEP.isMPG d₁ i₀).1)) (hne : i ≠ i₀)
    {k : ℕ} (he : outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k =
      s(d₁.fst, (deg5OuterVert hEP.isMPG d₁ i).1)) {k₀ kᵢ : Fin 4} (hC0 : C_ext d₁.fst = k₀)
    (hCu : ∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u)
    (hCi : C (deg5OuterVert hEP.isMPG d₁ i) = kᵢ) {c : EdgeColor}
    (hd : fin4EquivKlein kᵢ - fin4EquivKlein k₀ = c.toKlein) :
    ((isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext).color
      (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k) = c :=
  EdgeColor.toKlein_injective <| by
    have hadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₁.fst (deg5OuterVert hEP.isMPG d₁ i).1 :=
      deleteEdges_adj.mpr ⟨adj_fst_deg5OuterVert hEP.isMPG d₁ i, fun hm ↦
        sym2_fst_outer_ne hEP.isMPG d₁ hdeg5 hne ((Set.mem_singleton_iff.mp hm).trans hs)⟩
    rw [he, (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour_toKlein C_ext hadj,
      hC0, hCu _, hCi, hd]
private lemma epColSucc (hEP : IsExtremumNon4ColorableMPG M) (d₁ d₀ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    {C_ext : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4)}
    (hs : d₁.fst ∈ s(d₀.fst, d₀.snd)) {k : ℕ} (i j : Fin 5) (hij : j = i + 1)
    (he : outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k =
      s((deg5OuterVert hEP.isMPG d₁ i).1, (deg5OuterVert hEP.isMPG d₁ j).1)) {kᵢ kⱼ : Fin 4}
    (hCu : ∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u)
    (hCi : C (deg5OuterVert hEP.isMPG d₁ i) = kᵢ)
    (hCj : C (deg5OuterVert hEP.isMPG d₁ j) = kⱼ) {c : EdgeColor}
    (hd : fin4EquivKlein kⱼ - fin4EquivKlein kᵢ = c.toKlein) :
    ((isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext).color
      (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k) = c :=
  EdgeColor.toKlein_injective <| by
    have hadj := adj_del_outer_succ hEP.isMPG (card4_of_ep hEP) d₁ hdeg5
      (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hs) i j hij
    rw [he, (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour_toKlein C_ext hadj,
      hCu _, hCu _, hCi, hCj, hd]
end Sec4Helpers

/-- **Subsection 10.4 (`RGB2_nolineno.tex:359-366`), Type A extension `Co[v₀ : 1]` on
`EP - {v₀v₁}`**: extending `Deg5StandardColoring` by `kleinColor1` at `v₀ = d₁.fst` yields a
proper `4`-coloring of `EP - {v₀v₁}` whose `RGBTiling` is Type A (all `4` outer diamond edges
`.blue`), exhibits dual simple even-length Kempe paths `(K_r|_{v₀}^{v₁}, K_g|_{v₀}^{v₁})`, and
satisfies `Deg5SigmaExtensionEquiv`. -/
theorem deg5_extend_color1_typeA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
    let Q := epDeleteEdge hEP d₁; let d_out := deleteEdgeOuterDart hEP.isMPG d₁
    let w := deg5OuterVert hEP.isMPG d₁
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    ∃ C_ext : (G.deleteEdges {s(d₁.fst, d₁.snd)}).Coloring (Fin 4),
      let T_edge := (isSemiMPG_epDeleteEdge hEP d₁).rgbTilingOfColoringFour C_ext
      C_ext d₁.fst = kleinColor1 ∧
      (∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u) ∧
      (∀ k : Fin 4, T_edge.color (outerEdge Q d_out k.1) = .blue) ∧
      T_edge.IsTypeA ∧
      (∃ P : (T_edge.colorGraph .red).Walk d₁.fst (w 0).1,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
      (∃ P : (T_edge.colorGraph .green).Walk d₁.fst (w 0).1,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
      Deg5SigmaExtensionEquiv hEP.isMPG hcard4 d₁ d₁ T_rgb T_edge := by
  classical
  intro hcard4 Q d_out w T_rgb; obtain ⟨k12, k13, k14, _, _, _⟩ := kleinColors_pairwise_ne
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff hEP.isMPG d₁ C).mp hC
  have hnb := deg5_dart_nb hEP.isMPG d₁ hdeg5 0; have hd0_snd : d₁.snd = (w 0).1 := hnb.2.1
  have hN : (M.facePerm d₁).snd = (w 1).1 := by simpa using hnb.2.2.1
  have hS : (M.facePerm d₁.symm).snd = (w 4).1 := by
    simpa using (show (0 - 1 : Fin 5) = 4 from rfl) ▸ hnb.2.2.2
  have hs_eq : s(d₁.fst, d₁.snd) = s(d₁.fst, (w 0).1) := by rw [hd0_snd]
  obtain ⟨C_ext, hC0, hCu⟩ := exists_extDeg5 hEP d₁ hdeg5 C {s(d₁.fst, d₁.snd)} kleinColor1
    fun i hn ↦ by fin_cases i; exacts [(hn (hs_eq ▸ Set.mem_singleton _)).elim,
      hc1.symm ▸ k12, hc2.symm ▸ k13, hc3.symm ▸ k14, hc4.symm ▸ k12]
  let T_edge := (isSemiMPG_epDeleteEdge hEP d₁).rgbTilingOfColoringFour C_ext
  obtain ⟨he0, he1, he2, he3⟩ := outerEdges_mpgDeleteEdge hEP.isMPG hcard4 d₁
  have hc0' := epColFst hEP d₁ d₁ hdeg5 hs_eq (by decide) (by rw [he0, hS]) hC0 hCu hc4
    (by rw [fk1, fk2, sub_zero])
  have hc1' := epColSucc hEP d₁ d₁ hdeg5 (Sym2.mem_mk_left _ _) 4 0 rfl (by rw [he1, hS, hd0_snd])
    hCu hc4 hc0 (by rw [fk2, fk1, klein_sub_eq_add, zero_add])
  have hc2' := epColSucc hEP d₁ d₁ hdeg5 (Sym2.mem_mk_left _ _) 0 1 rfl (by rw [he2, hd0_snd, hN])
    hCu hc0 hc1 (by rw [fk1, fk2, sub_zero])
  have hc3' := epColFst hEP d₁ d₁ hdeg5 hs_eq (by decide) (by rw [he3, hN, Sym2.eq_swap]) hC0 hCu
    hc1 (by rw [fk1, fk2, sub_zero])
  obtain ⟨Pr, hPr⟩ := ep_ediamond_typeA_chains hEP d₁ T_edge ⟨hc0', hc1', hc2', hc3'⟩
    (c := .red) (by decide)
  obtain ⟨Pg, hPg⟩ := ep_ediamond_typeA_chains hEP d₁ T_edge ⟨hc0', hc1', hc2', hc3'⟩
    (c := .green) (by decide)
  exact ⟨C_ext, hC0, hCu, fun | 0 => hc0' | 1 => hc1' | 2 => hc2' | 3 => hc3',
    (RGBTiling.isTypeA_iff _).mpr ⟨.blue, hc0', hc1', hc2', hc3'⟩,
    walk_congr rfl hd0_snd ⟨Pr, hPr.1, hPr.2.1, hPr.2.2.1⟩,
    walk_congr rfl hd0_snd ⟨Pg, hPg.1, hPg.2.1, hPg.2.2.1⟩,
    deg5SigmaExtensionEquiv_of_extends hEP.isMPG hcard4 d₁ d₁ (.inl rfl) _ C C_ext hCu⟩

/-- **Subsection 10.4 (`RGB2_nolineno.tex:361-370`), Type B extension `Co[v₀ : 3]` on
`EP - {v₀v₃}`**: extending `Deg5StandardColoring` by `kleinColor3` at `v₀ = d₁.fst` yields a
proper `4`-coloring of `EP - {v₀v₃}` whose `RGBTiling` is Type B (`2g` North `s(v₀, v₂),
s(v₂, v₃)` and `2b` South `s(v₃, v₄), s(v₄, v₀)`), exhibits the simple even-length red Kempe chain
`K_r|_{v₀}^{v₃}`, and satisfies `Deg5SigmaExtensionEquiv`. -/
theorem deg5_extend_color3_typeB [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
    let d₀ := ((M.rot⁻¹ ^ 2) d₁).symm; let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀; let w := deg5OuterVert hEP.isMPG d₁
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    ∃ C_ext : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4),
      let T_edge := (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext
      C_ext d₁.fst = kleinColor3 ∧ (∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u) ∧
      T_edge.color (outerEdge Q d_out 2) = .green ∧
      T_edge.color (outerEdge Q d_out 3) = .green ∧
      T_edge.color (outerEdge Q d_out 0) = .blue ∧
      T_edge.color (outerEdge Q d_out 1) = .blue ∧ T_edge.IsTypeB ∧
      (∃ P : (T_edge.colorGraph .red).Walk d₁.fst (w 2).1,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
      Deg5SigmaExtensionEquiv hEP.isMPG hcard4 d₁ d₀ T_rgb T_edge := by
  classical
  intro hcard4 d₀ Q d_out w T_rgb; obtain ⟨_, k13, _, k23, _, k34⟩ := kleinColors_pairwise_ne
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff hEP.isMPG d₁ C).mp hC
  have hnb := deg5_dart_nb hEP.isMPG d₁ hdeg5 2
  have hd0_fst : d₀.fst = (w 2).1 := hnb.2.1; have hd0_snd : d₀.snd = d₁.fst := hnb.1
  have hS : (M.facePerm d₀.symm).snd = (w 3).1 := by simpa [d₀] using hnb.2.2.1
  have hN : (M.facePerm d₀).snd = (w 1).1 := by simpa [d₀] using hnb.2.2.2
  have hs_eq : s(d₀.fst, d₀.snd) = s(d₁.fst, (w 2).1) := by rw [hd0_fst, hd0_snd, Sym2.eq_swap]
  obtain ⟨C_ext, hC0, hCu⟩ := exists_extDeg5 hEP d₁ hdeg5 C {s(d₀.fst, d₀.snd)} kleinColor3
    fun i hn ↦ by fin_cases i; exacts [hc0.symm ▸ k13.symm, hc1.symm ▸ k23.symm,
      (hn (hs_eq ▸ Set.mem_singleton _)).elim, hc3.symm ▸ k34, hc4.symm ▸ k23.symm]
  let T_edge := (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext
  obtain ⟨he0, he1, he2, he3⟩ := outerEdges_mpgDeleteEdge hEP.isMPG hcard4 d₀
  have hm : d₁.fst ∈ s(d₀.fst, d₀.snd) := hd0_snd ▸ Sym2.mem_mk_right _ _
  have hc0' := epColSucc hEP d₁ d₀ hdeg5 hm 2 3 rfl (by rw [he0, hd0_fst, hS]) hCu hc2 hc3
    (by rw [fk3, fk4, klein_sub_eq_add]; exact kgr)
  have hc1' := epColFst hEP d₁ d₀ hdeg5 hs_eq (by decide) (by rw [he1, hS, hd0_snd, Sym2.eq_swap])
    hC0 hCu hc3 (by rw [fk4, fk3, klein_sub_eq_add]; exact kgr)
  have hc2' := epColFst hEP d₁ d₀ hdeg5 hs_eq (by decide) (by rw [he2, hd0_snd, hN]) hC0 hCu hc1
    (by rw [fk3, fk2, klein_sub_eq_add]; exact kbr)
  have hc3' := epColSucc hEP d₁ d₀ hdeg5 hm 1 2 rfl (by rw [he3, hN, hd0_fst]) hCu hc1 hc2
    (by rw [fk2, fk3, klein_sub_eq_add]; exact krb)
  obtain ⟨Pr, hPr⟩ := ep_ediamond_typeB_chain hEP d₀ T_edge (c_N := .green) (c_S := .blue)
    (c := .red) ⟨by decide, hc2', hc3', hc0', hc1'⟩ (by decide) (by decide)
  exact ⟨C_ext, hC0, hCu, hc2', hc3', hc0', hc1',
    (RGBTiling.isTypeB_iff _).mpr ⟨.green, .blue, by decide, hc2', hc3', hc0', hc1'⟩,
    walk_congr hd0_snd hd0_fst ⟨Pr.reverse, hPr.1.reverse,
      (Walk.length_reverse Pr).symm ▸ hPr.2.1, (Walk.length_reverse Pr).symm ▸ hPr.2.2.1⟩,
    deg5SigmaExtensionEquiv_of_extends hEP.isMPG hcard4 d₁ d₀ (.inr hd0_snd.symm) _ C C_ext hCu⟩

/-- **Subsection 10.4 (`RGB2_nolineno.tex:361-370`), Type B extension `Co[v₀ : 4]` on
`EP - {v₀v₄}`**: extending `Deg5StandardColoring` by `kleinColor4` at `v₀ = d₁.fst` yields a
proper `4`-coloring of `EP - {v₀v₄}` whose `RGBTiling` is Type B (`2r` North `s(v₄, v₅),
s(v₅, v₀)` and `2b` South `s(v₀, v₃), s(v₃, v₄)`), exhibits the simple even-length green Kempe
chain `K_g|_{v₀}^{v₄}`, and satisfies `Deg5SigmaExtensionEquiv`. -/
theorem deg5_extend_color4_typeB [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
    let d₀ := (M.rot⁻¹ ^ 3) d₁; let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀; let w := deg5OuterVert hEP.isMPG d₁
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    ∃ C_ext : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4),
      let T_edge := (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext
      C_ext d₁.fst = kleinColor4 ∧ (∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u) ∧
      T_edge.color (outerEdge Q d_out 2) = .red ∧
      T_edge.color (outerEdge Q d_out 3) = .red ∧
      T_edge.color (outerEdge Q d_out 0) = .blue ∧
      T_edge.color (outerEdge Q d_out 1) = .blue ∧ T_edge.IsTypeB ∧
      (∃ P : (T_edge.colorGraph .green).Walk d₁.fst (w 3).1,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
      Deg5SigmaExtensionEquiv hEP.isMPG hcard4 d₁ d₀ T_rgb T_edge := by
  classical
  intro hcard4 d₀ Q d_out w T_rgb; obtain ⟨_, _, k14, _, k24, k34⟩ := kleinColors_pairwise_ne
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff hEP.isMPG d₁ C).mp hC
  have hnb := deg5_dart_nb hEP.isMPG d₁ hdeg5 3
  have hd0_fst : d₀.fst = d₁.fst := hnb.1; have hd0_snd : d₀.snd = (w 3).1 := hnb.2.1
  have hN : (M.facePerm d₀).snd = (w 4).1 := by simpa [d₀] using hnb.2.2.1
  have hS : (M.facePerm d₀.symm).snd = (w 2).1 := by simpa [d₀] using hnb.2.2.2
  have hs_eq : s(d₀.fst, d₀.snd) = s(d₁.fst, (w 3).1) := by rw [hd0_fst, hd0_snd]
  obtain ⟨C_ext, hC0, hCu⟩ := exists_extDeg5 hEP d₁ hdeg5 C {s(d₀.fst, d₀.snd)} kleinColor4
    fun i hn ↦ by fin_cases i; exacts [hc0.symm ▸ k14.symm, hc1.symm ▸ k24.symm,
      hc2.symm ▸ k34.symm, (hn (hs_eq ▸ Set.mem_singleton _)).elim, hc4.symm ▸ k24.symm]
  let T_edge := (isSemiMPG_epDeleteEdge hEP d₀).rgbTilingOfColoringFour C_ext
  obtain ⟨he0, he1, he2, he3⟩ := outerEdges_mpgDeleteEdge hEP.isMPG hcard4 d₀
  have hm : d₁.fst ∈ s(d₀.fst, d₀.snd) := hd0_fst ▸ Sym2.mem_mk_left _ _
  have hc0' := epColFst hEP d₁ d₀ hdeg5 hs_eq (by decide) (by rw [he0, hd0_fst, hS]) hC0 hCu hc2
    (by rw [fk4, fk3, klein_sub_eq_add]; exact krg)
  have hc1' := epColSucc hEP d₁ d₀ hdeg5 hm 2 3 rfl (by rw [he1, hS, hd0_snd]) hCu hc2 hc3
    (by rw [fk3, fk4, klein_sub_eq_add]; exact kgr)
  have hc2' := epColSucc hEP d₁ d₀ hdeg5 hm 3 4 rfl (by rw [he2, hd0_snd, hN]) hCu hc3 hc4
    (by rw [fk4, fk2, klein_sub_eq_add]; exact kbg)
  have hc3' := epColFst hEP d₁ d₀ hdeg5 hs_eq (by decide) (by rw [he3, hN, hd0_fst, Sym2.eq_swap])
    hC0 hCu hc4 (by rw [fk2, fk4, klein_sub_eq_add]; exact kbg)
  obtain ⟨Pg, hPg⟩ := ep_ediamond_typeB_chain hEP d₀ T_edge (c_N := .red) (c_S := .blue)
    (c := .green) ⟨by decide, hc2', hc3', hc0', hc1'⟩ (by decide) (by decide)
  exact ⟨C_ext, hC0, hCu, hc2', hc3', hc0', hc1',
    (RGBTiling.isTypeB_iff _).mpr ⟨.red, .blue, by decide, hc2', hc3', hc0', hc1'⟩,
    walk_congr hd0_fst hd0_snd ⟨Pg, hPg.1, hPg.2.1, hPg.2.2.1⟩,
    deg5SigmaExtensionEquiv_of_extends hEP.isMPG hcard4 d₁ d₀ (.inl hd0_fst.symm) _ C C_ext hCu⟩

/-- **Subsection 10.4 (`RGB2_nolineno.tex:384-394`), `Co[v₀ : 2]` double-abandoned extension**:
extending `Deg5StandardColoring` by `kleinColor2` at `v₀ = d₁.fst` yields a proper `4`-coloring of
`EP - {v₀v₂, v₀v₅}` preserving all `EP - {v₀}` edge colors of `T_rgb`, such that the surrounding
edges of the `v₀v₂`- and `v₀v₅`-diamonds exhibit all three edge colors `.red`, `.green`, and
`.blue`. -/
theorem deg5_extend_color2_double_abandoned [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C; let w := deg5OuterVert hEP.isMPG d₁
    let D : Set (Sym2 V) := {s(d₁.fst, (w 1).1), s(d₁.fst, (w 4).1)}
    ∃ C_ext : (G.deleteEdges D).Coloring (Fin 4),
      C_ext d₁.fst = kleinColor2 ∧ (∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u) ∧
      (∀ u v : ({d₁.fst}ᶜ : Set V), (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v →
        fin4EquivKlein (C_ext v.1) - fin4EquivKlein (C_ext u.1) =
          (T_rgb.color s(u, v)).toKlein) ∧
      (∀ c : EdgeColor, ∃ u v : V, (G.deleteEdges D).Adj u v ∧
        (u = d₁.fst ∨ u ∈ Set.range (fun i : Fin 5 ↦ (w i).1)) ∧
        (v = d₁.fst ∨ v ∈ Set.range (fun i : Fin 5 ↦ (w i).1)) ∧
        fin4EquivKlein (C_ext v) - fin4EquivKlein (C_ext u) = c.toKlein) := by
  classical
  intro hSemi T_rgb w D; obtain ⟨k12, _, _, k23, k24, _⟩ := kleinColors_pairwise_ne
  obtain ⟨hc0, hc1, hc2, hc3, _⟩ := (deg5StandardColoring_iff hEP.isMPG d₁ C).mp hC
  obtain ⟨C_ext, hC0, hCu⟩ := exists_extDeg5 hEP d₁ hdeg5 C D kleinColor2 fun
    | 0, _ => hc0.symm ▸ k12.symm | 1, h => (h (.inl rfl)).elim | 2, _ => hc2.symm ▸ k23
    | 3, _ => hc3.symm ▸ k24 | 4, h => (h (.inr rfl)).elim
  have hnot (i : Fin 5) h1 h4 (hm : s(d₁.fst, (w i).1) ∈ D) :=
    hm.elim (sym2_fst_outer_ne hEP.isMPG d₁ hdeg5 h1) (sym2_fst_outer_ne hEP.isMPG d₁ hdeg5 h4)
  refine ⟨C_ext, hC0, hCu, fun u v huv ↦ by
      rw [hCu u, hCu v, hSemi.rgbTilingOfColoringFour_toKlein C huv], fun
    | .red => ⟨d₁.fst, (w 3).1, deleteEdges_adj.mpr ⟨adj_fst_deg5OuterVert hEP.isMPG d₁ 3,
        hnot 3 (by decide) (by decide)⟩, .inl rfl, .inr ⟨3, rfl⟩,
        by rw [hC0, hCu (w 3), hc3, fk2, fk4, klein_sub_eq_add]; exact kgb⟩
    | .green => ⟨(w 1).1, (w 2).1, adj_del_outer_succ hEP.isMPG (card4_of_ep hEP) d₁ hdeg5
        (fun _ hm ↦ by rcases hm with rfl | rfl <;> exact Sym2.mem_mk_left _ _) 1 2 rfl,
        .inr ⟨1, rfl⟩, .inr ⟨2, rfl⟩,
        by rw [hCu (w 1), hCu (w 2), hc1, hc2, fk2, fk3, klein_sub_eq_add]; exact krb⟩
    | .blue => ⟨d₁.fst, (w 0).1, deleteEdges_adj.mpr ⟨adj_fst_deg5OuterVert hEP.isMPG d₁ 0,
        hnot 0 (by decide) (by decide)⟩, .inl rfl, .inr ⟨0, rfl⟩,
        by rw [hC0, hCu (w 0), hc0, fk2, fk1, klein_sub_eq_add, zero_add]⟩⟩

end Subsection104

/-! ### 5. L165 Typo Refutation (`RGB2_nolineno.tex:165`) -/

section L165TypoRefutation
variable {V : Type*}

/-- **L165 Typo Refutation (`RGB2_nolineno.tex:165`)**: on any finite MPG `M` with `4 ≤ |V|`,
degree-`5` vertex `d₁.fst`, and standard neighbor `4`-coloring `C`, performing VCS on the red
block `rC(v₂)` gives `v₂` (`w 1`) color `kleinColor4` while keeping `v₃` (`w 2`) at color
`kleinColor3`, so edge `s(v₂, v₃)` receives `.blue` and `v₂` and `v₃` are NEVER `.green`-reachable
(refuting the `K_g|_{v₂}^{v₃}` typo at line 165; in `EP`, the created green chain is
`K_g|_{v₃}^{v₅}` by `deg5_tanglingProperty_of_ep`). -/
theorem not_reachable_green_v2_v3_after_vcs_v2 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hM d₁ C) :
    let hSemi := isSemiMPG_deleteVertex hM hcard4 d₁
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let w := deg5OuterVert hM d₁
    let rC2 := (edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 1)
    let C' := vcsColoring hSemi C .red rC2
    let T_rgb' := hSemi.rgbTilingOfColoringFour C'
    C' (w 1) = kleinColor4 ∧ C' (w 2) = kleinColor3 ∧ T_rgb'.color s(w 1, w 2) = .blue ∧
    ¬ (T_rgb'.colorGraph .green).Reachable (w 1) (w 2) := by
  intro hSemi T_rgb w rC2 C' T_rgb'
  obtain ⟨_, hc1, hc2, _, _⟩ := (deg5StandardColoring_iff hM d₁ C).mp hC
  have hC'1 : C' (w 1) = kleinColor4 :=
    vcs_mem_color_eq hSemi C .red rfl hc1 (by rw [fk2, fk4]; exact kbr)
  have hn2 : (edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 2) ≠ rC2 :=
    not_mem_component_of_color_diff hSemi C .red
      (by rw [hc1, hc2, fk2, fk3]; exact klein_ne_of_ne (by decide))
      (by rw [hc1, hc2, fk2, fk3, kbr]; exact klein_ne_of_ne (by decide))
  have hC'2 : C' (w 2) = kleinColor3 :=
    (vcsColoring_apply_of_notMem hSemi C .red rC2 hn2).trans hc2
  have hadj12 : (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 1) (w 2) :=
    adj_deg5OuterVert_succ hM hcard4 d₁ hdeg5 1
  have hcol12 : T_rgb'.color s(w 1, w 2) = .blue := EdgeColor.toKlein_injective <| by
    dsimp only [T_rgb']
    rw [hSemi.rgbTilingOfColoringFour_toKlein C' hadj12, hC'1, hC'2, fk4, fk3, klein_sub_eq_add]
    exact krg
  refine ⟨hC'1, hC'2, hcol12, not_reachable_of_color_diff hSemi C' .green
    (by rw [hC'1, hC'2, fk4, fk3]; exact klein_ne_of_ne (by decide))
    (by rw [hC'1, hC'2, fk4, fk3, klein_add_self]; exact (EdgeColor.toKlein_ne_zero _).symm)⟩

end L165TypoRefutation

end Papers.arxiv_2309_09999
