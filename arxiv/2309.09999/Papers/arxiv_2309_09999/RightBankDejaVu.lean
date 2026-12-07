module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.RightBankSwitching

import Papers.arxiv_2309_09999.Exactness
import Mathlib.Data.ZMod.Basic

/-!
# Right-Bank Déjà-Vu Shortcut Switching (`RGB2_nolineno.tex:799-801`)

Formalizes part `(2)` (`rDJV(EP; e; T)`) of the right-bank decomposition and the final remark of
Subsection 12.2 (`RGB2_nolineno.tex:799-801`) of `arXiv:2309.09999v1`:

1. **Déjà-vu Dual-Arc Cochain (`dejaVu_arc_cochain`)**: every déjà-vu edge `e_djv ∈ dejaVuEdges`
   on a canal line `L` of `T_rgb ∈ RGBT0 (EP - {e₀}) .red` has both adjacent faces touching `L`
   (and `e_djv ≠ e₀`), yielding a `ZMod 2`-1-cochain `α_djv` supported inside `L ∩ E(EP - {e₀})`
   and a vertex potential `f_djv : V → ZMod 2` whose coboundary equals `α_djv + 𝟙_{e_djv}`.
2. **Déjà-vu Shortcut Bridge (`dejaVu_bridge_and_double_ediamond`)**: swapping along `α_djv`
   across `e_djv` yields a proper `4`-coloring of `EP - {e₀, e_djv}` turning `e_djv` into a
   simultaneous second `e`-diamond alongside `e₀` while swapping `.green ↔ .blue` along `S ⊆ L`.
3. **Crossing a Déjà-vu Edge During `rNS`-Switching (`switch_cross_dejaVu_two_ediamonds`)**:
   combining the `(1)` switching cochain of `switch_edge_of_mem_rightBankNS` for `e' ∈ rNS \ {e₀}`
   with the shortcut `dejaVu_arc_cochain` for any `e_djv ∈ rDJV(EP; e₀; T)` restores `e₀` to
   `.red`, performs `.green ↔ .blue` ECS along `S_N ∪ S_S` off `{e₀, e', e_djv}`, and produces
   a proper `4`-coloring of `EP - {e', e_djv}` exhibiting **two simultaneous new `e`-diamonds**
   `e'` and `e_djv`.

## Source correspondence

* Remark on `(2)` / déjà-vu shortcut (`RGB2_nolineno.tex:799-801`):
  `dejaVu_arc_cochain`, `dejaVu_bridge_and_double_ediamond`, `switch_cross_dejaVu_two_ediamonds`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section DejaVuShortcuts

variable {V : Type*}

private lemma zmod2_cases_djv (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma klein_neg_djv (k : ZMod 2 × ZMod 2) : -k = k :=
  Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _)

private lemma zmod2_ite_sub_djv (a b : ZMod 2) (k : ZMod 2 × ZMod 2) :
    (if b = 1 then k else 0) - (if a = 1 then k else 0) =
      if b - a = 1 then k else 0 := by
  rcases zmod2_cases_djv a with rfl | rfl <;> rcases zmod2_cases_djv b with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte, sub_self]
  · simp only [zero_ne_one, ↓reduceIte, sub_zero]
  · rw [show (0 : ZMod 2) - 1 = 1 by decide]
    simp only [zero_ne_one, ↓reduceIte, zero_sub, klein_neg_djv]
  · simp only [↓reduceIte, sub_self, zero_ne_one]

private lemma klein_add_self_djv (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2)

private lemma dart_pair_of_sym2_eq_djv {G : SimpleGraph V} {d d₁ : G.Dart}
    (h : s(d₁.fst, d₁.snd) = s(d.fst, d.snd)) : d₁ = d ∨ d₁ = d.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
  · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))

private lemma dartEdge_eq_djv {G : SimpleGraph V} (d : G.Dart) :
    dartEdge d = s(d.fst, d.snd) := by
  rcases d with ⟨⟨u, v⟩, h⟩
  exact dartEdge_mk h

private lemma dejaVu_ne_d0_of_rgbT0 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {d_djv : G.Dart} (h1 : IsRightBankDart hEP d₀ T_rgb L d_djv)
    (h2 : IsRightBankDart hEP d₀ T_rgb L d_djv.symm) :
    s(d_djv.fst, d_djv.snd) ≠ s(d₀.fst, d₀.snd) := by
  intro heq
  have h1_L := ((isRightBankDart_iff _ _ _ _ _).mp h1).2.2
  have h2_L := ((isRightBankDart_iff _ _ _ _ _).mp h2).2.2
  have h_both : L.memEdges (dartEdge (M.facePerm d₀)) ∧
      L.memEdges (dartEdge (M.facePerm d₀.symm)) := by
    rcases dart_pair_of_sym2_eq_djv heq with rfl | rfl
    · exact ⟨h1_L, h2_L⟩
    · simpa only [Dart.symm_symm] using ⟨h2_L, h1_L⟩
  have hbN := (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.1
  have haS := southRedCanal_memEdges_aS hEP d₀ T_rgb hT0
  have hN_L : L.memEdges s(d₀.snd, (M.facePerm d₀).snd) := by
    have hmem := h_both.1
    rwa [dartEdge_eq_djv, M.facePerm_fst] at hmem
  have hS_L : L.memEdges s(d₀.fst, (M.facePerm d₀.symm).snd) := by
    have hmem := h_both.2
    rwa [dartEdge_eq_djv, M.facePerm_fst] at hmem
  have hL_Nr := CanalLine.eq_of_memEdges hN_L hbN
  have hL_Sr := CanalLine.eq_of_memEdges hS_L haS
  exact (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.2.2 (hL_Nr.symm.trans hL_Sr)

/-- **Déjà-vu Dual-Arc Cochain (`RGB2_nolineno.tex:799-801`)**: any déjà-vu edge
`e_djv ∈ dejaVuEdges hEP d₀ T_rgb L` on a canal line `L` of `T_rgb ∈ RGBT0 (EP - {e₀}) .red` is
distinct from `e₀`, belongs to `T_rgb.colorSet .red`, and admits a `ZMod 2`-1-cochain `α_djv`
supported inside `(G - {e₀}).edgeSet ∩ L` together with a potential `f_djv : V → ZMod 2` such that
`∂f_djv = α_djv + 𝟙_{e_djv}`. -/
theorem dejaVu_arc_cochain [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {e_djv : Sym2 V} (hdjv : e_djv ∈ dejaVuEdges hEP d₀ T_rgb L) :
    ∃ (d_djv : G.Dart) (α_djv : Sym2 V → ZMod 2) (f_djv : V → ZMod 2),
      s(d_djv.fst, d_djv.snd) = e_djv ∧
      e_djv ∈ T_rgb.colorSet .red ∧
      e_djv ≠ s(d₀.fst, d₀.snd) ∧
      (∀ e : Sym2 V, α_djv e ≠ 0 →
        e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧ L.memEdges e) ∧
      (∀ d : G.Dart,
        let _ := Classical.propDecidable
        f_djv d.snd - f_djv d.fst =
          α_djv s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0)) := by
  classical
  rw [mem_dejaVuEdges_iff] at hdjv
  obtain ⟨d_djv, hd_djv, hr_1, hr_2⟩ := hdjv
  have hne0 : e_djv ≠ s(d₀.fst, d₀.snd) :=
    hd_djv ▸ dejaVu_ne_d0_of_rgbT0 hEP d₀ T_rgb hT0 L hr_1 hr_2
  have he_red : e_djv ∈ T_rgb.colorSet .red := by
    have hmem := ((isRightBankDart_iff _ _ _ _ _).mp hr_1).1
    rw [hd_djv] at hmem
    exact (Set.mem_insert_iff.mp hmem).resolve_left hne0
  have h₁ : ∃ e₁, (∃ z : G.Dart, M.SameFace z d_djv ∧ s(z.fst, z.snd) = e₁) ∧ L.memEdges e₁ :=
    ⟨dartEdge (M.facePerm d_djv),
      ⟨M.facePerm d_djv, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, (dartEdge_eq_djv _).symm⟩,
      ((isRightBankDart_iff _ _ _ _ _).mp hr_1).2.2⟩
  have h₂ : ∃ e₂,
      (∃ z : G.Dart, M.SameFace z d_djv.symm ∧ s(z.fst, z.snd) = e₂) ∧ L.memEdges e₂ :=
    ⟨dartEdge (M.facePerm d_djv.symm),
      ⟨M.facePerm d_djv.symm, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, (dartEdge_eq_djv _).symm⟩,
      ((isRightBankDart_iff _ _ _ _ _).mp hr_2).2.2⟩
  obtain ⟨α_djv, hα_sup, hα_sum⟩ := exists_canal_arc_faceSum hEP d₀ T_rgb L h₁ h₂
  let ω : G.Dart → ZMod 2 := fun d ↦
    α_djv s(d.fst, d.snd) + (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0)
  have hω_symm : ∀ d : G.Dart, ω d.symm = -ω d := fun d ↦ by
    have hs : s(d.symm.fst, d.symm.snd) = s(d.fst, d.snd) := Sym2.eq_swap
    rw [CharTwo.neg_eq]
    dsimp only [ω]
    rw [hs]
  have hω_face : ∀ x : G.Dart,
      ∑ i : Fin (Function.minimalPeriod M.facePerm x), ω ((M.facePerm ^ i.1) x) = 0 := by
    intro x
    simp only [ω, Finset.sum_add_distrib]
    rw [hα_sum x]
    have hs' : (∑ i : Fin (Function.minimalPeriod M.facePerm x),
          (if s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
              e_djv then (1 : ZMod 2) else 0)) =
        (if M.SameFace x d_djv then (1 : ZMod 2) else 0) +
          (if M.SameFace x d_djv.symm then 1 else 0) := by
      have hs := faceSum_single_edge_zmod2 hEP.isMPG d_djv x
      dsimp only at hs
      rw [hd_djv] at hs
      convert hs
    rw [hs']
    by_cases ha : M.SameFace x d_djv <;> by_cases hb : M.SameFace x d_djv.symm <;>
      simp only [ha, hb, ↓reduceIte] <;> decide
  obtain ⟨f_djv, hf_djv⟩ := exact_of_faceSum_eq_zero hEP.isMPG.2.1 M ω hω_symm hω_face
  exact ⟨d_djv, α_djv, f_djv, hd_djv, he_red, hne0, hα_sup, fun d ↦ by
    dsimp only
    convert (hf_djv d).symm⟩

/-- **Déjà-vu Shortcut Bridge (`RGB2_nolineno.tex:799-801`)**: swapping along the shortcut arc
`S ⊆ L` bridging the two sides of a déjà-vu edge `e_djv ∈ dejaVuEdges hEP d₀ T_rgb L` produces
a proper `4`-coloring `C_djv` of `EP - {e₀, e_djv}` that keeps `e₀` monochromatic (the original
`e`-diamond), turns `e_djv` monochromatic (creating a simultaneous second `e`-diamond), and swaps
`.green ↔ .blue` along `S` while fixing all remaining edge colors. -/
theorem dejaVu_bridge_and_double_ediamond [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {e_djv : Sym2 V} (hdjv : e_djv ∈ dejaVuEdges hEP d₀ T_rgb L) :
    ∃ (d_djv : G.Dart) (S : Set (Sym2 V))
      (C_djv : (G.deleteEdges {s(d₀.fst, d₀.snd), e_djv}).Coloring (Fin 4)),
      s(d_djv.fst, d_djv.snd) = e_djv ∧
      e_djv ≠ s(d₀.fst, d₀.snd) ∧
      S ⊆ {e : Sym2 V | L.memEdges e} ∧
      C_djv d₀.fst = C_djv d₀.snd ∧
      C_djv d_djv.fst = C_djv d_djv.snd ∧
      (∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd), e_djv}).Adj u v →
        let _ := Classical.propDecidable (s(u, v) ∈ S)
        fin4EquivKlein (C_djv v) - fin4EquivKlein (C_djv u) =
          (if s(u, v) ∈ S then EdgeColor.red.otherSwap (T_rgb.color s(u, v))
            else T_rgb.color s(u, v)).toKlein) := by
  classical
  obtain ⟨d_djv, α_djv, f_djv, hd_djv, he_red, hne0, hα_sup, hf_djv⟩ :=
    dejaVu_arc_cochain hEP d₀ T_rgb hT0 L hdjv
  obtain ⟨φ, hφ, hφ_ab⟩ := klein_coloring_of_rgbT0 hEP d₀ T_rgb
  let S : Set (Sym2 V) := {e | α_djv e = 1}
  have hS_sub : S ⊆ {e | L.memEdges e} := fun e he ↦ (hα_sup e (by rw [he]; decide)).2
  have h_not_e0 : s(d₀.fst, d₀.snd) ∉ S := fun h ↦ by
    have hm := (hα_sup _ (by rw [h]; decide)).1
    rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hm
    exact hm.2 rfl
  have h_not_edjv : e_djv ∉ S := fun h ↦
    CanalLine.notMem_of_memEdges (hS_sub h) he_red
  let φ' : V → ZMod 2 × ZMod 2 := fun v ↦
    φ v + (if f_djv v = 1 then EdgeColor.red.toKlein else 0)
  have hdiff_dart : ∀ d : G.Dart,
      φ' d.snd - φ' d.fst =
        (φ d.snd - φ d.fst) +
          (if α_djv s(d.fst, d.snd) +
              (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0) = 1
            then EdgeColor.red.toKlein else 0) := by
    intro d
    dsimp only [φ']
    have hfd : f_djv d.snd - f_djv d.fst =
        α_djv s(d.fst, d.snd) +
          (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0) := by
      have h := hf_djv d
      dsimp only at h
      convert h
    have h_ite : (if f_djv d.snd - f_djv d.fst = 1 then EdgeColor.red.toKlein else 0) =
        (if α_djv s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0) = 1
          then EdgeColor.red.toKlein else 0) := by
      by_cases h1 : f_djv d.snd - f_djv d.fst = 1
      · have h2 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : α_djv s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0) ≠ 1 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
    calc (φ d.snd + (if f_djv d.snd = 1 then EdgeColor.red.toKlein else 0)) -
          (φ d.fst + (if f_djv d.fst = 1 then EdgeColor.red.toKlein else 0))
        = (φ d.snd - φ d.fst) +
          ((if f_djv d.snd = 1 then EdgeColor.red.toKlein else 0) -
           (if f_djv d.fst = 1 then EdgeColor.red.toKlein else 0)) := by abel
      _ = (φ d.snd - φ d.fst) +
          (if f_djv d.snd - f_djv d.fst = 1 then EdgeColor.red.toKlein else 0) := by
          rw [zmod2_ite_sub_djv]
      _ = _ := by rw [h_ite]
  have hω_e0 : α_djv s(d₀.fst, d₀.snd) +
      (if s(d₀.fst, d₀.snd) = e_djv then (1 : ZMod 2) else 0) = 0 := by
    have hα0 : α_djv s(d₀.fst, d₀.snd) = 0 := by
      by_contra hnz
      exact h_not_e0 ((zmod2_cases_djv _).resolve_left hnz)
    rw [hα0, zero_add]
    simp only [hne0.symm, ↓reduceIte]
  have hω_edjv : α_djv s(d_djv.fst, d_djv.snd) +
      (if s(d_djv.fst, d_djv.snd) = e_djv then (1 : ZMod 2) else 0) = 1 := by
    have hα0 : α_djv s(d_djv.fst, d_djv.snd) = 0 := by
      by_contra hnz
      exact h_not_edjv (hd_djv ▸ (zmod2_cases_djv _).resolve_left hnz)
    rw [hα0, zero_add, hd_djv]
    simp only [↓reduceIte]
  have hω_other : ∀ {u v : V}, s(u, v) ≠ e_djv →
      α_djv s(u, v) + (if s(u, v) = e_djv then (1 : ZMod 2) else 0) =
        if s(u, v) ∈ S then 1 else 0 := by
    intro u v hud
    simp only [hud, ↓reduceIte, add_zero]
    by_cases hm : s(u, v) ∈ S
    · have h1 : α_djv s(u, v) = 1 := hm
      simp only [hm, ↓reduceIte, h1]
    · have h0 : α_djv s(u, v) = 0 := by
        by_contra hnz; exact hm ((zmod2_cases_djv _).resolve_left hnz)
      simp only [hm, ↓reduceIte, h0]
  have hdiff_uv : ∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd), e_djv}).Adj u v →
      φ' v - φ' u =
        (if s(u, v) ∈ S then EdgeColor.red.otherSwap (T_rgb.color s(u, v))
          else T_rgb.color s(u, v)).toKlein := by
    intro u v huv
    rw [deleteEdges_adj] at huv
    have hu0 : s(u, v) ≠ s(d₀.fst, d₀.snd) := fun h ↦ huv.2 (Or.inl h)
    have hud : s(u, v) ≠ e_djv := fun h ↦ huv.2 (Or.inr h)
    have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
      deleteEdges_adj.mpr ⟨huv.1, hu0⟩
    have hd := hdiff_dart ⟨(u, v), huv.1⟩
    dsimp only at hd
    rw [hd, hφ hQadj, hω_other hud]
    by_cases hm : s(u, v) ∈ S
    · have hne_red : T_rgb.color s(u, v) ≠ .red := fun hc ↦
        CanalLine.notMem_of_memEdges (hS_sub hm) ((T_rgb.mem_colorSet .red _).mpr ⟨hQadj, hc⟩)
      simp only [hm, ↓reduceIte, EdgeColor.otherSwap_toKlein_of_ne hne_red]
    · simp only [hm, ↓reduceIte, zero_ne_one, add_zero]
  have hvalid : ∀ {u v : V}, (G.deleteEdges {s(d₀.fst, d₀.snd), e_djv}).Adj u v →
      φ' u ≠ φ' v := by
    intro u v huv heq
    have hd := hdiff_uv huv
    rw [heq, sub_self] at hd
    exact EdgeColor.toKlein_ne_zero _ hd.symm
  let C_djv : (G.deleteEdges {s(d₀.fst, d₀.snd), e_djv}).Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ' v))
      fun hxy h ↦ hvalid hxy (fin4EquivKlein.symm.injective h)
  have hC_app : ∀ v : V, C_djv v = fin4EquivKlein.symm (φ' v) := fun _ ↦ rfl
  have hC_e0 : C_djv d₀.fst = C_djv d₀.snd := by
    have hd := hdiff_dart d₀
    rw [hφ_ab, sub_self, zero_add, hω_e0] at hd
    simp only [zero_ne_one, ↓reduceIte, sub_eq_zero] at hd
    exact fin4EquivKlein.injective (by
      rw [hC_app, hC_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply,
        hd.symm])
  have hC_edjv : C_djv d_djv.fst = C_djv d_djv.snd := by
    have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d_djv.fst d_djv.snd :=
      deleteEdges_adj.mpr ⟨d_djv.adj, hd_djv.symm ▸ hne0⟩
    have hred_col : T_rgb.color s(d_djv.fst, d_djv.snd) = .red :=
      ((T_rgb.mem_colorSet .red _).mp (hd_djv.symm ▸ he_red)).2
    have hd := hdiff_dart d_djv
    rw [hφ hQadj, hred_col, hω_edjv] at hd
    simp only [↓reduceIte, klein_add_self_djv, sub_eq_zero] at hd
    exact fin4EquivKlein.injective (by
      rw [hC_app, hC_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply,
        hd.symm])
  refine ⟨d_djv, S, C_djv, hd_djv, hne0, hS_sub, hC_e0, hC_edjv, fun u v huv ↦ ?_⟩
  rw [hC_app, hC_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
  convert hdiff_uv huv

private lemma switch_cross_dejaVu_aux [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {e' e_djv : Sym2 V} (he' : e' ∈ rightBankNS hEP d₀ T_rgb hT0) (hne0' : e' ≠ s(d₀.fst, d₀.snd))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    (hL : L = northRedCanal hEP d₀ T_rgb hT0 ∨ L = southRedCanal hEP d₀ T_rgb hT0)
    (hdjv : e_djv ∈ dejaVuEdges hEP d₀ T_rgb L) (hne'_djv : e' ≠ e_djv) :
    ∃ (d₁ d_djv : G.Dart) (S_N S_S : Set (Sym2 V))
      (C₂ : (G.deleteEdges {e', e_djv}).Coloring (Fin 4)),
      s(d₁.fst, d₁.snd) = e' ∧
      s(d_djv.fst, d_djv.snd) = e_djv ∧
      e_djv ≠ s(d₀.fst, d₀.snd) ∧
      S_N ⊆ {e : Sym2 V | (northRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      S_S ⊆ {e : Sym2 V | (southRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      C₂ d₁.fst = C₂ d₁.snd ∧
      C₂ d_djv.fst = C₂ d_djv.snd ∧
      fin4EquivKlein (C₂ d₀.snd) - fin4EquivKlein (C₂ d₀.fst) = EdgeColor.red.toKlein ∧
      (∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd), e', e_djv}).Adj u v →
        let _ := Classical.propDecidable (s(u, v) ∈ S_N ∪ S_S)
        fin4EquivKlein (C₂ v) - fin4EquivKlein (C₂ u) =
          (if s(u, v) ∈ S_N ∪ S_S then EdgeColor.red.otherSwap (T_rgb.color s(u, v))
            else T_rgb.color s(u, v)).toKlein) := by
  classical
  let Nr := northRedCanal hEP d₀ T_rgb hT0
  let Sr := southRedCanal hEP d₀ T_rgb hT0
  have hNS : Nr ≠ Sr := (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.2.2
  obtain ⟨d₁, α_N, α_S, f, hd₁, he'_red, hN_sup, hS_sup, hf⟩ :=
    rns_red_arc_cochain hEP d₀ T_rgb hT0 he' hne0'
  obtain ⟨d_djv, α_djv, f_djv, hd_djv, hdjv_red, hne0_djv, hdjv_sup, hf_djv⟩ :=
    dejaVu_arc_cochain hEP d₀ T_rgb hT0 L hdjv
  obtain ⟨φ, hφ, hφ_ab⟩ := klein_coloring_of_rgbT0 hEP d₀ T_rgb
  let α'_N : Sym2 V → ZMod 2 := fun e ↦ if L = Nr then α_N e + α_djv e else α_N e
  let α'_S : Sym2 V → ZMod 2 := fun e ↦ if L = Sr then α_S e + α_djv e else α_S e
  let S_N : Set (Sym2 V) := {e | α'_N e = 1}
  let S_S : Set (Sym2 V) := {e | α'_S e = 1}
  have hN'_sup : ∀ e : Sym2 V, α'_N e ≠ 0 →
      e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧ Nr.memEdges e := by
    intro e he
    dsimp only [α'_N] at he
    split_ifs at he with hLN
    · by_cases h1 : α_N e = 0
      · rw [h1, zero_add] at he
        exact hLN ▸ hdjv_sup e he
      · exact hN_sup e h1
    · exact hN_sup e he
  have hS'_sup : ∀ e : Sym2 V, α'_S e ≠ 0 →
      e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧ Sr.memEdges e := by
    intro e he
    dsimp only [α'_S] at he
    split_ifs at he with hLS
    · by_cases h1 : α_S e = 0
      · rw [h1, zero_add] at he
        exact hLS ▸ hdjv_sup e he
      · exact hS_sup e h1
    · exact hS_sup e he
  have hS_N_sub : S_N ⊆ {e | Nr.memEdges e} := fun e he ↦ (hN'_sup e (by rw [he]; decide)).2
  have hS_S_sub : S_S ⊆ {e | Sr.memEdges e} := fun e he ↦ (hS'_sup e (by rw [he]; decide)).2
  have hS_disj : Disjoint S_N S_S := by
    rw [Set.disjoint_iff]
    intro e ⟨h1, h2⟩
    exact hNS (CanalLine.eq_of_memEdges (hS_N_sub h1) (hS_S_sub h2))
  have h_not_e0 : s(d₀.fst, d₀.snd) ∉ S_N ∧ s(d₀.fst, d₀.snd) ∉ S_S := by
    constructor
    · intro h
      have hm := (hN'_sup _ (by rw [h]; decide)).1
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hm
      exact hm.2 rfl
    · intro h
      have hm := (hS'_sup _ (by rw [h]; decide)).1
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hm
      exact hm.2 rfl
  have h_not_e' : e' ∉ S_N ∧ e' ∉ S_S :=
    ⟨fun h ↦ CanalLine.notMem_of_memEdges (hS_N_sub h) he'_red,
     fun h ↦ CanalLine.notMem_of_memEdges (hS_S_sub h) he'_red⟩
  have h_not_edjv : e_djv ∉ S_N ∧ e_djv ∉ S_S :=
    ⟨fun h ↦ CanalLine.notMem_of_memEdges (hS_N_sub h) hdjv_red,
     fun h ↦ CanalLine.notMem_of_memEdges (hS_S_sub h) hdjv_red⟩
  have hα_comb : ∀ e : Sym2 V, α'_N e + α'_S e = α_N e + α_S e + α_djv e := fun e ↦ by
    dsimp only [α'_N, α'_S, Nr, Sr]
    rcases hL with rfl | rfl
    · have hne_NS : northRedCanal hEP d₀ T_rgb hT0 ≠ southRedCanal hEP d₀ T_rgb hT0 := hNS
      simp only [hne_NS, ↓reduceIte]; ring
    · have hne_SN : southRedCanal hEP d₀ T_rgb hT0 ≠ northRedCanal hEP d₀ T_rgb hT0 := hNS.symm
      simp only [hne_SN, ↓reduceIte]; ring
  let f₂ : V → ZMod 2 := fun v ↦ f v + f_djv v
  have hf2 : ∀ d : G.Dart,
      f₂ d.snd - f₂ d.fst =
        α'_N s(d.fst, d.snd) + α'_S s(d.fst, d.snd) +
          (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
          (if s(d.fst, d.snd) = e' then 1 else 0) +
          (if s(d.fst, d.snd) = e_djv then 1 else 0) := by
    intro d
    have h1 : f d.snd - f d.fst =
        α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
          (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
          (if s(d.fst, d.snd) = e' then 1 else 0) := by
      have h := hf d; dsimp only at h; convert h
    have h2 : f_djv d.snd - f_djv d.fst =
        α_djv s(d.fst, d.snd) +
          (if s(d.fst, d.snd) = e_djv then (1 : ZMod 2) else 0) := by
      have h := hf_djv d; dsimp only at h; convert h
    calc f₂ d.snd - f₂ d.fst
        = (f d.snd - f d.fst) + (f_djv d.snd - f_djv d.fst) := by dsimp only [f₂]; ring
      _ = α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) + α_djv s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0) +
            (if s(d.fst, d.snd) = e_djv then 1 else 0) := by rw [h1, h2]; ring
      _ = _ := by rw [← hα_comb]
  let φ₂ : V → ZMod 2 × ZMod 2 := fun v ↦
    φ v + (if f₂ v = 1 then EdgeColor.red.toKlein else 0)
  have hdiff_dart : ∀ d : G.Dart,
      φ₂ d.snd - φ₂ d.fst =
        (φ d.snd - φ d.fst) +
          (if α'_N s(d.fst, d.snd) + α'_S s(d.fst, d.snd) +
              (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
              (if s(d.fst, d.snd) = e' then 1 else 0) +
              (if s(d.fst, d.snd) = e_djv then 1 else 0) = 1
            then EdgeColor.red.toKlein else 0) := by
    intro d
    dsimp only [φ₂]
    have hfd := hf2 d
    have h_ite : (if f₂ d.snd - f₂ d.fst = 1 then EdgeColor.red.toKlein else 0) =
        (if α'_N s(d.fst, d.snd) + α'_S s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0) +
            (if s(d.fst, d.snd) = e_djv then 1 else 0) = 1
          then EdgeColor.red.toKlein else 0) := by
      by_cases h1 : f₂ d.snd - f₂ d.fst = 1
      · have h2 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : α'_N s(d.fst, d.snd) + α'_S s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0) +
            (if s(d.fst, d.snd) = e_djv then 1 else 0) ≠ 1 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
    calc (φ d.snd + (if f₂ d.snd = 1 then EdgeColor.red.toKlein else 0)) -
          (φ d.fst + (if f₂ d.fst = 1 then EdgeColor.red.toKlein else 0))
        = (φ d.snd - φ d.fst) +
          ((if f₂ d.snd = 1 then EdgeColor.red.toKlein else 0) -
           (if f₂ d.fst = 1 then EdgeColor.red.toKlein else 0)) := by abel
      _ = (φ d.snd - φ d.fst) +
          (if f₂ d.snd - f₂ d.fst = 1 then EdgeColor.red.toKlein else 0) := by
          rw [zmod2_ite_sub_djv]
      _ = _ := by rw [h_ite]
  have hω_e0 : α'_N s(d₀.fst, d₀.snd) + α'_S s(d₀.fst, d₀.snd) +
      (if s(d₀.fst, d₀.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
      (if s(d₀.fst, d₀.snd) = e' then 1 else 0) +
      (if s(d₀.fst, d₀.snd) = e_djv then 1 else 0) = 1 := by
    have hN0 : α'_N s(d₀.fst, d₀.snd) = 0 := by
      by_contra hnz; exact h_not_e0.1 ((zmod2_cases_djv _).resolve_left hnz)
    have hS0 : α'_S s(d₀.fst, d₀.snd) = 0 := by
      by_contra hnz; exact h_not_e0.2 ((zmod2_cases_djv _).resolve_left hnz)
    rw [hN0, hS0]
    simp only [zero_add, ↓reduceIte, hne0'.symm, hne0_djv.symm, add_zero]
  have hω_e' : α'_N s(d₁.fst, d₁.snd) + α'_S s(d₁.fst, d₁.snd) +
      (if s(d₁.fst, d₁.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
      (if s(d₁.fst, d₁.snd) = e' then 1 else 0) +
      (if s(d₁.fst, d₁.snd) = e_djv then 1 else 0) = 1 := by
    rw [hd₁]
    have hN0 : α'_N e' = 0 := by
      by_contra hnz; exact h_not_e'.1 ((zmod2_cases_djv _).resolve_left hnz)
    have hS0 : α'_S e' = 0 := by
      by_contra hnz; exact h_not_e'.2 ((zmod2_cases_djv _).resolve_left hnz)
    rw [hN0, hS0]
    simp only [zero_add, hne0', hne'_djv, ↓reduceIte, add_zero]
  have hω_edjv : α'_N s(d_djv.fst, d_djv.snd) + α'_S s(d_djv.fst, d_djv.snd) +
      (if s(d_djv.fst, d_djv.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
      (if s(d_djv.fst, d_djv.snd) = e' then 1 else 0) +
      (if s(d_djv.fst, d_djv.snd) = e_djv then 1 else 0) = 1 := by
    rw [hd_djv]
    have hN0 : α'_N e_djv = 0 := by
      by_contra hnz; exact h_not_edjv.1 ((zmod2_cases_djv _).resolve_left hnz)
    have hS0 : α'_S e_djv = 0 := by
      by_contra hnz; exact h_not_edjv.2 ((zmod2_cases_djv _).resolve_left hnz)
    rw [hN0, hS0]
    simp only [zero_add, hne0_djv, hne'_djv.symm, ↓reduceIte]
  have hω_other : ∀ {u v : V}, s(u, v) ≠ s(d₀.fst, d₀.snd) → s(u, v) ≠ e' →
      s(u, v) ≠ e_djv →
      α'_N s(u, v) + α'_S s(u, v) +
        (if s(u, v) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
        (if s(u, v) = e' then 1 else 0) +
        (if s(u, v) = e_djv then 1 else 0) = if s(u, v) ∈ S_N ∪ S_S then 1 else 0 := by
    intro u v hu0 hue' hud
    simp only [hu0, hue', hud, ↓reduceIte, add_zero]
    by_cases h1 : s(u, v) ∈ S_N <;> by_cases h2 : s(u, v) ∈ S_S
    · exact (hS_disj.notMem_of_mem_left h1 h2).elim
    · have hS0 : α'_S s(u, v) = 0 := by
        by_contra hnz; exact h2 ((zmod2_cases_djv _).resolve_left hnz)
      have hN1 : α'_N s(u, v) = 1 := h1
      have hmem : s(u, v) ∈ S_N ∪ S_S := Or.inl h1
      simp only [hmem, ↓reduceIte, hN1, hS0, add_zero]
    · have hN0 : α'_N s(u, v) = 0 := by
        by_contra hnz; exact h1 ((zmod2_cases_djv _).resolve_left hnz)
      have hS1 : α'_S s(u, v) = 1 := h2
      have hmem : s(u, v) ∈ S_N ∪ S_S := Or.inr h2
      simp only [hmem, ↓reduceIte, hN0, hS1, zero_add]
    · have hN0 : α'_N s(u, v) = 0 := by
        by_contra hnz; exact h1 ((zmod2_cases_djv _).resolve_left hnz)
      have hS0 : α'_S s(u, v) = 0 := by
        by_contra hnz; exact h2 ((zmod2_cases_djv _).resolve_left hnz)
      have hnmem : s(u, v) ∉ S_N ∪ S_S := fun hm ↦ hm.elim h1 h2
      simp only [hnmem, ↓reduceIte, hN0, hS0, add_zero]
  have hvalid : ∀ {u v : V}, (G.deleteEdges {e', e_djv}).Adj u v → φ₂ u ≠ φ₂ v := by
    intro u v huv heq
    rw [deleteEdges_adj] at huv
    have hue' : s(u, v) ≠ e' := fun h ↦ huv.2 (Or.inl h)
    have hud : s(u, v) ≠ e_djv := fun h ↦ huv.2 (Or.inr h)
    have hd_sub : φ₂ v - φ₂ u = 0 := by rw [heq, sub_self]
    have hd_dart := hdiff_dart ⟨(u, v), huv.1⟩
    rw [hd_sub] at hd_dart
    dsimp only at hd_dart
    by_cases hu0 : s(u, v) = s(d₀.fst, d₀.snd)
    · have hφ_uv : φ v - φ u = 0 := by
        rcases Sym2.eq_iff.mp hu0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hφ_ab, sub_self]
        · rw [h1, h2, hφ_ab, sub_self]
      have hω1 : α'_N s(u, v) + α'_S s(u, v) +
          (if s(u, v) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
          (if s(u, v) = e' then 1 else 0) +
          (if s(u, v) = e_djv then 1 else 0) = 1 := hu0 ▸ hω_e0
      rw [hφ_uv, zero_add, hω1] at hd_dart
      simp only [↓reduceIte] at hd_dart
      exact EdgeColor.toKlein_ne_zero .red hd_dart.symm
    · have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
        deleteEdges_adj.mpr ⟨huv.1, hu0⟩
      rw [hφ hQadj, hω_other hu0 hue' hud] at hd_dart
      by_cases hmem : s(u, v) ∈ S_N ∪ S_S
      · have hne_red : T_rgb.color s(u, v) ≠ .red := fun hc ↦ by
          have hred_mem : s(u, v) ∈ T_rgb.colorSet .red :=
            (T_rgb.mem_colorSet .red _).mpr ⟨hQadj, hc⟩
          rcases hmem with hN | hS
          · exact CanalLine.notMem_of_memEdges (hS_N_sub hN) hred_mem
          · exact CanalLine.notMem_of_memEdges (hS_S_sub hS) hred_mem
        simp only [hmem, ↓reduceIte, ← EdgeColor.otherSwap_toKlein_of_ne hne_red] at hd_dart
        exact EdgeColor.toKlein_ne_zero _ hd_dart.symm
      · simp only [hmem, ↓reduceIte, zero_ne_one, add_zero] at hd_dart
        exact EdgeColor.toKlein_ne_zero _ hd_dart.symm
  let C₂ : (G.deleteEdges {e', e_djv}).Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ₂ v))
      fun hxy h ↦ hvalid hxy (fin4EquivKlein.symm.injective h)
  have hC2_app : ∀ v : V, C₂ v = fin4EquivKlein.symm (φ₂ v) := fun _ ↦ rfl
  have hC_e' : C₂ d₁.fst = C₂ d₁.snd := by
    have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₁.fst d₁.snd :=
      deleteEdges_adj.mpr ⟨d₁.adj, hd₁.symm ▸ hne0'⟩
    have hred_col : T_rgb.color s(d₁.fst, d₁.snd) = .red :=
      ((T_rgb.mem_colorSet .red _).mp (hd₁.symm ▸ he'_red)).2
    have hd := hdiff_dart d₁
    rw [hφ hQadj, hred_col, hω_e'] at hd
    simp only [↓reduceIte, klein_add_self_djv, sub_eq_zero] at hd
    exact fin4EquivKlein.injective (by
      rw [hC2_app, hC2_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply,
        hd.symm])
  have hC_edjv : C₂ d_djv.fst = C₂ d_djv.snd := by
    have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d_djv.fst d_djv.snd :=
      deleteEdges_adj.mpr ⟨d_djv.adj, hd_djv.symm ▸ hne0_djv⟩
    have hred_col : T_rgb.color s(d_djv.fst, d_djv.snd) = .red :=
      ((T_rgb.mem_colorSet .red _).mp (hd_djv.symm ▸ hdjv_red)).2
    have hd := hdiff_dart d_djv
    rw [hφ hQadj, hred_col, hω_edjv] at hd
    simp only [↓reduceIte, klein_add_self_djv, sub_eq_zero] at hd
    exact fin4EquivKlein.injective (by
      rw [hC2_app, hC2_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply,
        hd.symm])
  have hC_e0 : fin4EquivKlein (C₂ d₀.snd) - fin4EquivKlein (C₂ d₀.fst) =
      EdgeColor.red.toKlein := by
    have hd := hdiff_dart d₀
    rw [hφ_ab, sub_self, zero_add, hω_e0] at hd
    simp only [↓reduceIte] at hd
    rwa [hC2_app, hC2_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
  refine ⟨d₁, d_djv, S_N, S_S, C₂, hd₁, hd_djv, hne0_djv, hS_N_sub, hS_S_sub,
    hC_e', hC_edjv, hC_e0, fun u v huv ↦ ?_⟩
  rw [deleteEdges_adj] at huv
  have hu0 : s(u, v) ≠ s(d₀.fst, d₀.snd) := fun h ↦ huv.2 (Or.inl h)
  have hue' : s(u, v) ≠ e' := fun h ↦ huv.2 (Or.inr (Or.inl h))
  have hud : s(u, v) ≠ e_djv := fun h ↦ huv.2 (Or.inr (Or.inr h))
  have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
    deleteEdges_adj.mpr ⟨huv.1, hu0⟩
  rw [hC2_app, hC2_app, fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
  have hd := hdiff_dart ⟨(u, v), huv.1⟩
  dsimp only at hd
  rw [hd, hφ hQadj, hω_other hu0 hue' hud]
  by_cases hmem : s(u, v) ∈ S_N ∪ S_S
  · have hne_red : T_rgb.color s(u, v) ≠ .red := fun hc ↦ by
      have hred_mem : s(u, v) ∈ T_rgb.colorSet .red :=
        (T_rgb.mem_colorSet .red _).mpr ⟨hQadj, hc⟩
      rcases hmem with hN | hS
      · exact CanalLine.notMem_of_memEdges (hS_N_sub hN) hred_mem
      · exact CanalLine.notMem_of_memEdges (hS_S_sub hS) hred_mem
    simp only [hmem, ↓reduceIte, ← EdgeColor.otherSwap_toKlein_of_ne hne_red]
  · simp only [hmem, ↓reduceIte, zero_ne_one, add_zero]

/-- **Remark on `(2)` (`RGB2_nolineno.tex:799-801`)**: if we cross a red déjà-vu edge
`e_djv ∈ rDJV(EP; e; T)` while performing the partial ECS of Remark `re:eToAnothere` between
`e₀` and `e' ∈ rNS(EP; e₀; T) \ {e₀}`, we restore `e₀` to `.red`, swap `.green ↔ .blue` along
`S_N ∪ S_S` off `{e₀, e', e_djv}`, and obtain a proper `4`-coloring `C₂` of `EP - {e', e_djv}`
creating **two simultaneous new `e`-diamonds** `e'` and `e_djv`. -/
theorem switch_cross_dejaVu_two_ediamonds [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {e' e_djv : Sym2 V} (he' : e' ∈ rightBankNS hEP d₀ T_rgb hT0) (hne0' : e' ≠ s(d₀.fst, d₀.snd))
    (hdjv : e_djv ∈ rightBankDJV hEP d₀ T_rgb hT0) :
    ∃ (d₁ d_djv : G.Dart) (S_N S_S : Set (Sym2 V))
      (C₂ : (G.deleteEdges {e', e_djv}).Coloring (Fin 4)),
      s(d₁.fst, d₁.snd) = e' ∧
      s(d_djv.fst, d_djv.snd) = e_djv ∧
      e' ≠ e_djv ∧
      e_djv ≠ s(d₀.fst, d₀.snd) ∧
      S_N ⊆ {e : Sym2 V | (northRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      S_S ⊆ {e : Sym2 V | (southRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      C₂ d₁.fst = C₂ d₁.snd ∧
      C₂ d_djv.fst = C₂ d_djv.snd ∧
      fin4EquivKlein (C₂ d₀.snd) - fin4EquivKlein (C₂ d₀.fst) = EdgeColor.red.toKlein ∧
      (∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd), e', e_djv}).Adj u v →
        let _ := Classical.propDecidable (s(u, v) ∈ S_N ∪ S_S)
        fin4EquivKlein (C₂ v) - fin4EquivKlein (C₂ u) =
          (if s(u, v) ∈ S_N ∪ S_S then EdgeColor.red.otherSwap (T_rgb.color s(u, v))
            else T_rgb.color s(u, v)).toKlein) := by
  have hne'_djv : e' ≠ e_djv :=
    (rightBankEdges_partition hEP d₀ T_rgb hT0).1.ne_of_mem he' hdjv
  rw [mem_rightBankDJV_iff] at hdjv
  rcases hdjv with hN | hS
  · obtain ⟨d₁, d_djv, S_N, S_S, C₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      switch_cross_dejaVu_aux hEP d₀ T_rgb hT0 he' hne0' (northRedCanal hEP d₀ T_rgb hT0)
        (.inl rfl) hN hne'_djv
    exact ⟨d₁, d_djv, S_N, S_S, C₂, h1, h2, hne'_djv, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨d₁, d_djv, S_N, S_S, C₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      switch_cross_dejaVu_aux hEP d₀ T_rgb hT0 he' hne0' (southRedCanal hEP d₀ T_rgb hT0)
        (.inr rfl) hS hne'_djv
    exact ⟨d₁, d_djv, S_N, S_S, C₂, h1, h2, hne'_djv, h3, h4, h5, h6, h7, h8, h9⟩

end DejaVuShortcuts

end Papers.arxiv_2309_09999
