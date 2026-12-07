module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.RightBankDecomposition

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_09999.Exactness
import Papers.arxiv_2309_09999.CycleSeparation

/-!
# Right-Bank Switching and Interior Canal Rings (`RGB2_nolineno.tex:791-797`)

Formalizes the first two switching remarks at the end of Subsection 12.2
(`RGB2_nolineno.tex:791-797`) of `arXiv:2309.09999v1` on top of `RightBankDecomposition.lean` (the
`(2)` déjà-vu shortcut remark at `RGB2_nolineno.tex:799-801` continues in `RightBankDejaVu.lean`):

1. **Dual-Arc Telescoping (`exists_canal_arc_faceSum`)**: along any canal line `L` of `T_rgb` on
   `Q = EP - {e}`, any two `EP`-faces touching `L` are joined by a `ZMod 2`-1-cochain supported
   inside `(G - {e}).edgeSet ∩ L` whose face-sum vanishes away from those two faces.
2. **Switching `e ↔ e'` on `rNS(EP; e; T)` (`switch_edge_of_mem_rightBankNS`, Remark
   `re:eToAnothere`)**: for every `e' ∈ rNS \ {e}`, performing partial ECS along `NrCL_e` and
   `SrCL_e` turns `e` from yellow to red and `e'` from red to yellow, producing an `RGBTiling`
   `T'_rgb` on `EP - {e'}` of Type A or Type B (and when Type A, an odd cycle `P ∪ {e'}` for
   every non-outer color `c`).
3. **Interior Canal Rings of `(3)` and Skeleton Invariance
   (`even_red_cycle_encloses_interior_canal_ring`, `interior_ecs_preserves_skeleton`)**: every
   independent red cycle `C ⊆ T_r` (in particular, every cycle of part `(3)`) encloses an interior
   canal ring avoiding all four outer quad edges; simultaneous ECS on such interior canal rings
   preserves `K_r`, outer boundary colors, Type A/B classification, and Kempe-chain endpoint
   skeleton connectivity while changing `.green ↔ .blue` inside the enclosed rings.

## Source correspondence

* Remark `re:eToAnothere` (`RGB2_nolineno.tex:791-793`): `switch_edge_of_mem_rightBankNS`
* Remark on `(3)` (`RGB2_nolineno.tex:795-797`):
  `even_red_cycle_encloses_interior_canal_ring`,
  `rightBankRest_cycles_enclose_interior_canal_rings`, `interior_ecs_preserves_skeleton`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Dual-Arc Telescoping Along a Canal Line -/

section CanalArcTelescoping

variable {V : Type*}

private lemma ep_card4_sw [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : 4 ≤ Nat.card V :=
  le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)

private lemma klein_add_self_sw (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2)

private lemma klein_sub_eq_add_sw (x y : ZMod 2 × ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg]; exact congrArg (x + ·) (Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _))

private lemma zmod2_cases_sw (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma klein_neg_sw (k : ZMod 2 × ZMod 2) : -k = k :=
  Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _)

private lemma zmod2_ite_sub (a b : ZMod 2) (k : ZMod 2 × ZMod 2) :
    (if b = 1 then k else 0) - (if a = 1 then k else 0) =
      if b - a = 1 then k else 0 := by
  rcases zmod2_cases_sw a with rfl | rfl <;> rcases zmod2_cases_sw b with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte, sub_self]
  · simp only [zero_ne_one, ↓reduceIte, sub_zero]
  · rw [show (0 : ZMod 2) - 1 = 1 by decide]
    simp only [zero_ne_one, ↓reduceIte, zero_sub, klein_neg_sw]
  · simp only [↓reduceIte, sub_self, zero_ne_one]

private lemma dart_pair_of_sym2_eq_sw {G : SimpleGraph V} {d d₁ : G.Dart}
    (h : s(d₁.fst, d₁.snd) = s(d.fst, d.snd)) : d₁ = d ∨ d₁ = d.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
  · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))

private lemma dartEdge_eq_sw {G : SimpleGraph V} (d : G.Dart) : dartEdge d = s(d.fst, d.snd) := by
  rcases d with ⟨⟨u, v⟩, h⟩
  exact dartEdge_mk h

/-- Face-sum of the `ZMod 2` indicator of a single undirected edge `s(d_e.fst, d_e.snd)` around
a triangular face `x` of an MPG `M`. -/
theorem faceSum_single_edge_zmod2 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d_e x : G.Dart) :
    let _ := Classical.propDecidable
    ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
            s(d_e.fst, d_e.snd) then (1 : ZMod 2) else 0) =
      (if M.SameFace x d_e then (1 : ZMod 2) else 0) +
        (if M.SameFace x d_e.symm then 1 else 0) := by
  classical
  dsimp only
  have hper : Function.minimalPeriod M.facePerm x = 3 := hM.2.2 x
  have hinj : Function.Injective (fun i : Fin (Function.minimalPeriod M.facePerm x) ↦
      (M.facePerm ^ i.1) x) := fun i j hij ↦
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hij))
  have huniq : ∀ y : G.Dart, M.SameFace x y →
      ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if (M.facePerm ^ i.1) x = y then (1 : ZMod 2) else 0) = 1 := by
    intro y hxy
    obtain ⟨k, hk, hky⟩ := (sameFace_iff_exists_lt_minimalPeriod M x y).mp hxy
    let kFin : Fin (Function.minimalPeriod M.facePerm x) := ⟨k, hk⟩
    have hsum : ∀ i ∈ Finset.univ, i ≠ kFin →
        (if (M.facePerm ^ i.1) x = y then (1 : ZMod 2) else 0) = 0 := by
      intro i _ hik
      have hne : (M.facePerm ^ i.1) x ≠ y := fun h ↦
        hik (hinj (h.trans hky.symm))
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_eq_single kFin hsum (fun h ↦ (h (Finset.mem_univ kFin)).elim), hky]
    simp
  have hdisj : ¬ (M.SameFace x d_e ∧ M.SameFace x d_e.symm) := fun ⟨h1, h2⟩ ↦
    not_sameFace_symm hM.2.1 M d_e (h1.symm.trans h2)
  have hterm : ∀ i : Fin (Function.minimalPeriod M.facePerm x),
      (if s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
          s(d_e.fst, d_e.snd) then (1 : ZMod 2) else 0) =
      (if (M.facePerm ^ i.1) x = d_e then (1 : ZMod 2) else 0) +
        (if (M.facePerm ^ i.1) x = d_e.symm then 1 else 0) := by
    intro i
    have hne_symm : d_e ≠ d_e.symm := fun h ↦
      d_e.fst_ne_snd (congrArg (fun z : G.Dart ↦ z.fst) h)
    by_cases h1 : (M.facePerm ^ i.1) x = d_e
    · have h2 : (M.facePerm ^ i.1) x ≠ d_e.symm := h1 ▸ hne_symm
      rw [h1]
      simp only [↓reduceIte, hne_symm, add_zero]
    · by_cases h2 : (M.facePerm ^ i.1) x = d_e.symm
      · have heq_sw : s(d_e.symm.fst, d_e.symm.snd) = s(d_e.fst, d_e.snd) := Sym2.eq_swap
        rw [h2, heq_sw]
        simp only [↓reduceIte, hne_symm.symm, zero_add]
      · have hs : s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) ≠
            s(d_e.fst, d_e.snd) := fun heq ↦
          (dart_pair_of_sym2_eq_sw heq).elim h1 h2
        simp only [hs, h1, h2, ↓reduceIte, add_zero]
  trans (∑ i : Fin (Function.minimalPeriod M.facePerm x),
        ((if (M.facePerm ^ i.1) x = d_e then (1 : ZMod 2) else 0) +
          (if (M.facePerm ^ i.1) x = d_e.symm then 1 else 0))) + 0
  · rw [add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by convert hterm i
  rw [add_zero, Finset.sum_add_distrib]
  by_cases h1 : M.SameFace x d_e <;> by_cases h2 : M.SameFace x d_e.symm
  · exact (hdisj ⟨h1, h2⟩).elim
  · have hzero : ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if (M.facePerm ^ i.1) x = d_e.symm then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (M.facePerm ^ i.1) x ≠ d_e.symm := fun h ↦
          h2 (h ▸ ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩)
        simp only [hne, ↓reduceIte]
    rw [huniq d_e h1, hzero]
    simp [h1, h2]
  · have hzero : ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if (M.facePerm ^ i.1) x = d_e then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (M.facePerm ^ i.1) x ≠ d_e := fun h ↦
          h1 (h ▸ ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩)
        simp only [hne, ↓reduceIte]
    rw [hzero, huniq d_e.symm h2]
    simp [h1, h2]
  · have hzero₁ : ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if (M.facePerm ^ i.1) x = d_e then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (M.facePerm ^ i.1) x ≠ d_e := fun h ↦
          h1 (h ▸ ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩)
        simp only [hne, ↓reduceIte]
    have hzero₂ : ∑ i : Fin (Function.minimalPeriod M.facePerm x),
        (if (M.facePerm ^ i.1) x = d_e.symm then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (M.facePerm ^ i.1) x ≠ d_e.symm := fun h ↦
          h2 (h ▸ ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩)
        simp only [hne, ↓reduceIte]
    rw [hzero₁, hzero₂]
    simp [h1, h2]

private lemma dartInclDeleteEdge_pow_inner [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {d_Q : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart}
    (hnot_out : ¬ (epDeleteEdge hEP d₀).SameFace d_Q (deleteEdgeOuterDart hEP.isMPG d₀)) :
    ¬ M.SameFace (dartInclDeleteEdge d₀ d_Q) d₀ ∧
      ¬ M.SameFace (dartInclDeleteEdge d₀ d_Q) d₀.symm ∧
      ∀ k : ℕ, dartInclDeleteEdge d₀ (((epDeleteEdge hEP d₀).facePerm ^ k) d_Q) =
        (M.facePerm ^ k) (dartInclDeleteEdge d₀ d_Q) := by
  have hQeq := epDeleteEdge_def hEP d₀
  let Q' := deleteEdge hEP.isMPG.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4_sw hEP)) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hnot_out' : ¬ Q'.SameFace d_Q d_out := by dsimp only [Q']; rw [← hQeq]; exact hnot_out
  obtain ⟨hi0, hi1, hi2, hi3⟩ := deleteEdge_step0 hEP.isMPG (ep_card4_sw hEP) d₀
  have hnot_d0 : ¬ M.SameFace (dartInclDeleteEdge d₀ d_Q) d₀ := by
    intro hsf
    obtain ⟨k, hk, hkeq⟩ :=
      (sameFace_iff_exists_lt_minimalPeriod M d₀ (dartInclDeleteEdge d₀ d_Q)).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀] at hk
    rcases k with _ | _ | _ | k
    · rw [pow_zero, Perm.one_apply] at hkeq
      exact (dartInclDeleteEdge_ne d₀ d_Q).1 hkeq.symm
    · rw [pow_one, ← hi2] at hkeq
      exact hnot_out' ((dartInclDeleteEdge_injective d₀ hkeq.symm) ▸
        (Q'.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩))
    · rw [← hi3] at hkeq
      exact hnot_out' ((dartInclDeleteEdge_injective d₀ hkeq.symm) ▸
        (Q'.sameFace_symm ⟨((3 : ℕ) : ℤ), by rw [zpow_natCast]⟩))
    · omega
  have hnot_d0s : ¬ M.SameFace (dartInclDeleteEdge d₀ d_Q) d₀.symm := by
    intro hsf
    obtain ⟨k, hk, hkeq⟩ :=
      (sameFace_iff_exists_lt_minimalPeriod M d₀.symm (dartInclDeleteEdge d₀ d_Q)).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀.symm] at hk
    rcases k with _ | _ | _ | k
    · rw [pow_zero, Perm.one_apply] at hkeq
      exact (dartInclDeleteEdge_ne d₀ d_Q).2 hkeq.symm
    · rw [pow_one, ← hi0] at hkeq
      exact hnot_out' ((dartInclDeleteEdge_injective d₀ hkeq.symm) ▸ Q'.sameFace_refl d_out)
    · rw [← hi1] at hkeq
      exact hnot_out' ((dartInclDeleteEdge_injective d₀ hkeq.symm) ▸
        (Q'.sameFace_symm ⟨1, by rw [zpow_one]⟩))
    · omega
  refine ⟨hnot_d0, hnot_d0s, fun k ↦ ?_⟩
  rw [hQeq]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_ne]
    · rw [ih, ← Perm.mul_apply, ← pow_succ']
    · rw [ih, ← Perm.mul_apply, ← pow_succ']
      exact fun h ↦ hnot_d0 ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩
    · rw [ih, ← Perm.mul_apply, ← pow_succ']
      exact fun h ↦ hnot_d0s ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩

private lemma exists_arc_faceSum_walk [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {x y : NonTEdge (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red)}
    (p : (canalEdgeGraph (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)).Walk x y)
    (hxL : L.memEdges x.1) :
    ∀ (d₁ d₂ : G.Dart),
      (∃ z : G.Dart, M.SameFace z d₁ ∧ s(z.fst, z.snd) = x.1) →
      (∃ z : G.Dart, M.SameFace z d₂ ∧ s(z.fst, z.snd) = y.1) →
      ∃ α : Sym2 V → ZMod 2,
        (∀ e : Sym2 V, α e ≠ 0 →
          e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧ L.memEdges e) ∧
        (∀ d : G.Dart,
          let _ := Classical.propDecidable
          ∑ i : Fin (Function.minimalPeriod M.facePerm d),
            α s(((M.facePerm ^ i.1) d).fst, ((M.facePerm ^ i.1) d).snd) =
          (if M.SameFace d d₁ then (1 : ZMod 2) else 0) +
            (if M.SameFace d d₂ then 1 else 0)) := by
  classical
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hsingle : ∀ (e_d : G.Dart) (ha hb : G.Dart),
      (∃ z : G.Dart, M.SameFace z ha ∧ s(z.fst, z.snd) = s(e_d.fst, e_d.snd)) →
      (∃ z : G.Dart, M.SameFace z hb ∧ s(z.fst, z.snd) = s(e_d.fst, e_d.snd)) →
      ∃ δ : Sym2 V → ZMod 2,
        (∀ e : Sym2 V, δ e ≠ 0 → e = s(e_d.fst, e_d.snd)) ∧
        (∀ d : G.Dart,
          let _ := Classical.propDecidable
          ∑ i : Fin (Function.minimalPeriod M.facePerm d),
            δ s(((M.facePerm ^ i.1) d).fst, ((M.facePerm ^ i.1) d).snd) =
          (if M.SameFace d ha then (1 : ZMod 2) else 0) +
            (if M.SameFace d hb then 1 else 0)) := by
    intro e_d ha hb ⟨za, hza, haz⟩ ⟨zb, hzb, hbz⟩
    have ha_or : M.SameFace ha e_d ∨ M.SameFace ha e_d.symm :=
      (dart_pair_of_sym2_eq_sw haz).elim (fun h ↦ .inl (h ▸ hza.symm))
        (fun h ↦ .inr (h ▸ hza.symm))
    have hb_or : M.SameFace hb e_d ∨ M.SameFace hb e_d.symm :=
      (dart_pair_of_sym2_eq_sw hbz).elim (fun h ↦ .inl (h ▸ hzb.symm))
        (fun h ↦ .inr (h ▸ hzb.symm))
    by_cases hsf : M.SameFace ha hb
    · refine ⟨fun _ ↦ 0, fun _ h ↦ (h rfl).elim, fun d ↦ ?_⟩
      simp only [Finset.sum_const_zero]
      have hiff : M.SameFace d ha ↔ M.SameFace d hb :=
        ⟨fun h ↦ h.trans hsf, fun h ↦ h.trans hsf.symm⟩
      by_cases hd : M.SameFace d ha
      · simp only [hd, hiff.mp hd, ↓reduceIte]; decide
      · simp only [hd, mt hiff.mpr hd, ↓reduceIte, add_zero]
    · refine ⟨fun e ↦ if e = s(e_d.fst, e_d.snd) then 1 else 0, fun e he ↦ ?_, fun d ↦ ?_⟩
      · by_contra hne; simp only [hne, ↓reduceIte] at he; exact he rfl
      · dsimp only
        have hfs' : (∑ i : Fin (Function.minimalPeriod M.facePerm d),
              (if s(((M.facePerm ^ i.1) d).fst, ((M.facePerm ^ i.1) d).snd) =
                  s(e_d.fst, e_d.snd) then (1 : ZMod 2) else 0)) =
            (if M.SameFace d e_d then (1 : ZMod 2) else 0) +
              (if M.SameFace d e_d.symm then 1 else 0) := by
          have hfs := faceSum_single_edge_zmod2 hEP.isMPG e_d d
          dsimp only at hfs
          convert hfs
        rw [hfs']
        rcases ha_or with ha1 | ha2 <;> rcases hb_or with hb1 | hb2
        · exact (hsf (ha1.trans hb1.symm)).elim
        · have h1 : M.SameFace d ha ↔ M.SameFace d e_d :=
            ⟨(·.trans ha1), (·.trans ha1.symm)⟩
          have h2 : M.SameFace d hb ↔ M.SameFace d e_d.symm :=
            ⟨(·.trans hb2), (·.trans hb2.symm)⟩
          simp only [h1, h2]
        · have h1 : M.SameFace d ha ↔ M.SameFace d e_d.symm :=
            ⟨(·.trans ha2), (·.trans ha2.symm)⟩
          have h2 : M.SameFace d hb ↔ M.SameFace d e_d :=
            ⟨(·.trans hb1), (·.trans hb1.symm)⟩
          simp only [h1, h2, add_comm]
        · exact (hsf (ha2.trans hb2.symm)).elim
  induction p with
  | @nil x₀ =>
    intro d₁ d₂ h1 h2
    obtain ⟨⟨u, v⟩, h_eq⟩ := Quot.exists_rep x₀.1
    change s(u, v) = x₀.1 at h_eq
    have huv : G.Adj u v := (deleteEdges_adj.mp (h_eq.symm ▸ x₀.2.1)).1
    let e_d : G.Dart := ⟨(u, v), huv⟩
    rw [← h_eq] at h1 h2
    obtain ⟨δ, hδ_sup, hδ_sum⟩ := hsingle e_d d₁ d₂ h1 h2
    refine ⟨δ, fun e he ↦ ?_, hδ_sum⟩
    have he_eq := hδ_sup e he
    rw [show s(e_d.fst, e_d.snd) = x₀.1 from h_eq] at he_eq
    exact he_eq ▸ ⟨x₀.2.1, hxL⟩
  | @cons a b c hab q ih =>
    intro d₁ d₂ h1 h2
    have hL_ab : (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk a =
        (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk b :=
      ConnectedComponent.sound hab.reachable
    have hbL : L.memEdges b.1 :=
      (CanalLine.memEdges_iff L b.1).mpr ⟨b.2, hL_ab.symm.trans ((CanalLine.memEdges_iff L a.1).mp
        hxL).choose_spec⟩
    rw [canalEdgeGraph_adj] at hab
    obtain ⟨_, d_Q, hnot_out, hfa, hfb⟩ := hab
    have hpow := (dartInclDeleteEdge_pow_inner hEP d₀ hnot_out).2.2
    let d_mid := dartInclDeleteEdge d₀ d_Q
    have hon : ∀ e : Sym2 V, IsFaceTriangleEdge Q d_Q e →
        ∃ z : G.Dart, M.SameFace z d_mid ∧ s(z.fst, z.snd) = e := by
      intro e he
      rw [isFaceTriangleEdge_iff] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨d_mid, M.sameFace_refl _,
          by rw [dartEdge_eq_sw, dartInclDeleteEdge_fst, dartInclDeleteEdge_snd]⟩
      · refine ⟨M.facePerm d_mid, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, ?_⟩
        have h1' := hpow 1
        simp only [pow_one] at h1'
        rw [dartEdge_eq_sw, ← h1', dartInclDeleteEdge_fst, dartInclDeleteEdge_snd]
      · refine ⟨(M.facePerm ^ 2) d_mid, M.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, ?_⟩
        rw [dartEdge_eq_sw, ← hpow 2, dartInclDeleteEdge_fst, dartInclDeleteEdge_snd]
    obtain ⟨α_q, hα_sup, hα_sum⟩ := ih hbL d_mid d₂ (hon b.1 hfb) h2
    induction h_eq : a.1 using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := (deleteEdges_adj.mp (h_eq ▸ a.2.1)).1
    let e_d : G.Dart := ⟨(u, v), huv⟩
    have h1' : ∃ z : G.Dart, M.SameFace z d₁ ∧ s(z.fst, z.snd) = s(u, v) := h_eq ▸ h1
    have hmid' : ∃ z : G.Dart, M.SameFace z d_mid ∧ s(z.fst, z.snd) = s(u, v) :=
      h_eq ▸ hon a.1 hfa
    obtain ⟨δ, hδ_sup, hδ_sum⟩ := hsingle e_d d₁ d_mid h1' hmid'
    refine ⟨fun e ↦ δ e + α_q e, fun e he ↦ ?_, fun d ↦ ?_⟩
    · dsimp only at he
      by_cases h0 : δ e = 0
      · rw [h0, zero_add] at he; exact hα_sup e he
      · have he_eq := hδ_sup e h0
        rw [show s(e_d.fst, e_d.snd) = a.1 from h_eq.symm] at he_eq
        exact he_eq ▸ ⟨a.2.1, hxL⟩
    · simp only [Finset.sum_add_distrib, hδ_sum d, hα_sum d]
      by_cases hA : M.SameFace d d₁ <;> by_cases hB : M.SameFace d d_mid <;>
        by_cases hC : M.SameFace d d₂ <;> simp only [hA, hB, hC, ↓reduceIte] <;> decide

/-- **Dual-Arc Telescoping Lemma**: given a canal line `L` of `(EP - {e₀}, T_rgb.colorSet .red)`
and two faces `d₁, d₂` in `EP` that both touch `L`, there exists a `ZMod 2`-1-cochain `α` supported
on `{e | e ∈ (G - {e₀}).edgeSet ∧ L.memEdges e}` whose `M`-face-sum around every dart `x` equals
`(if M.SameFace x d₁ then 1 else 0) + (if M.SameFace x d₂ then 1 else 0)`. -/
theorem exists_canal_arc_faceSum [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {d₁ d₂ : G.Dart}
    (h₁ : ∃ e₁ : Sym2 V,
      (∃ z : G.Dart, M.SameFace z d₁ ∧ s(z.fst, z.snd) = e₁) ∧ L.memEdges e₁)
    (h₂ : ∃ e₂ : Sym2 V,
      (∃ z : G.Dart, M.SameFace z d₂ ∧ s(z.fst, z.snd) = e₂) ∧ L.memEdges e₂) :
    ∃ α : Sym2 V → ZMod 2,
      (∀ e : Sym2 V, α e ≠ 0 →
        e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧ L.memEdges e) ∧
      (∀ x : G.Dart,
        let _ := Classical.propDecidable
        ∑ i : Fin (Function.minimalPeriod M.facePerm x),
          α s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
        (if M.SameFace x d₁ then (1 : ZMod 2) else 0) +
          (if M.SameFace x d₂ then 1 else 0)) := by
  obtain ⟨e₁, hz₁, hL₁⟩ := h₁
  obtain ⟨e₂, hz₂, hL₂⟩ := h₂
  obtain ⟨hx₁, hcc₁⟩ := (CanalLine.memEdges_iff L e₁).mp hL₁
  obtain ⟨hx₂, hcc₂⟩ := (CanalLine.memEdges_iff L e₂).mp hL₂
  let x₁ : NonTEdge (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red) := ⟨e₁, hx₁⟩
  let x₂ : NonTEdge (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red) := ⟨e₂, hx₂⟩
  have hreach : (canalEdgeGraph (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)).Reachable x₁ x₂ :=
    ConnectedComponent.exact (hcc₁.trans hcc₂.symm)
  obtain ⟨p⟩ := hreach
  exact exists_arc_faceSum_walk hEP d₀ T_rgb L p hL₁ d₁ d₂ hz₁ hz₂

end CanalArcTelescoping

/-! ### 2. Remark `re:eToAnothere`: Switching `e ↔ e'` on `rNS(EP; e; T)`
(`RGB2_nolineno.tex:791-793`) -/

section SwitchOnRightBankNS

variable {V : Type*}

/-- Klein `4`-group vertex potential `φ : V → ZMod 2 × ZMod 2` realized by `T_rgb` on
`Q = EP - {e}`, giving the same color at the endpoints `d₀.fst` and `d₀.snd` of `e`. -/
theorem klein_coloring_of_rgbT0 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)) :
    ∃ φ : V → ZMod 2 × ZMod 2,
      (∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v →
        φ v - φ u = (T_rgb.color s(u, v)).toKlein) ∧
      φ d₀.fst = φ d₀.snd := by
  let hsemi := isSemiMPG_epDeleteEdge hEP d₀
  obtain ⟨CQ, hCQ⟩ := hsemi.exists_coloringFour_of_rgbTiling T_rgb
  obtain ⟨h0, _, h2, _⟩ := mpgDeleteEdge_outer_verts hEP.isMPG (ep_card4_sw hEP) d₀
  obtain ⟨hA_iff, hB_iff, _, _⟩ := hsemi.rgbTilingOfColoringFour_type_iff CQ
  rw [h0, h2, hCQ] at hA_iff hB_iff
  have hCa_eq_Cb : CQ d₀.fst = CQ d₀.snd :=
    (ep_ediamond_typeA_or_typeB hEP d₀ T_rgb).elim (fun h ↦ (hA_iff.mp h.1).1)
      (fun h ↦ (hB_iff.mp h.1).1)
  refine ⟨fun v ↦ fin4EquivKlein (CQ v), fun {u v} huv ↦ ?_, congrArg fin4EquivKlein hCa_eq_Cb⟩
  rw [← hCQ, hsemi.rgbTilingOfColoringFour_toKlein CQ huv]

private lemma red_in_face_iff_eq_d0_sw [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    let T_r_EP := insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red)
    (∀ d : G.Dart, M.SameFace d d₀ → s(d.fst, d.snd) ∈ T_r_EP → d = d₀) ∧
    (∀ d : G.Dart, M.SameFace d d₀.symm → s(d.fst, d.snd) ∈ T_r_EP → d = d₀.symm) := by
  intro T_r_EP
  have hT_mpg : IsMPGRTiling M T_r_EP := by
    have h_helper : ∀ (Q : PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)}))
        (T : RGBTiling Q (deleteEdgeOuterDart hEP.isMPG d₀)),
        Q = deleteEdge hEP.isMPG.2.1 M d₀
          (isVertexConnected_two_deleteEdge_of_three
            (isVertexConnected_three_of_isMPG hEP.isMPG
              (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP))) d₀.fst d₀.snd) →
        (∀ k : Fin 4, outerQuadEdge Q (deleteEdgeOuterDart hEP.isMPG d₀) k ∉ T.colorSet .red) →
        IsMPGRTiling M (insert s(d₀.fst, d₀.snd) (T.colorSet .red)) := by
      rintro Q T rfl h_out
      exact mpgRTiling_insert_deleteEdge hEP.isMPG (ep_card4_sw hEP) d₀
        (T.isRTiling_colorSet .red) h_out
    exact h_helper _ T_rgb (epDeleteEdge_def hEP d₀)
      (outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0)
  have ht_d0 : s((M.facePerm d₀).fst, (M.facePerm d₀).snd) ∉ T_r_EP ∧
      s(((M.facePerm ^ 2) d₀).fst, ((M.facePerm ^ 2) d₀).snd) ∉ T_r_EP := by
    rcases hT_mpg.2 d₀ with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd (Set.mem_insert _ _) h0
    · exact absurd (Set.mem_insert _ _) h0
  have ht_d0s : s((M.facePerm d₀.symm).fst, (M.facePerm d₀.symm).snd) ∉ T_r_EP ∧
      s(((M.facePerm ^ 2) d₀.symm).fst, ((M.facePerm ^ 2) d₀.symm).snd) ∉ T_r_EP := by
    have hmem : s(d₀.symm.fst, d₀.symm.snd) ∈ T_r_EP := by
      rw [show s(d₀.symm.fst, d₀.symm.snd) = s(d₀.fst, d₀.snd) from Sym2.eq_swap]
      exact Set.mem_insert _ _
    rcases hT_mpg.2 d₀.symm with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd hmem h0
    · exact absurd hmem h0
  refine ⟨fun d hsf hmem ↦ ?_, fun d hsf hmem ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀ d).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀] at hk
    rcases k with _ | _ | k
    · rfl
    · exact absurd hmem (by rw [pow_one]; exact ht_d0.1)
    · have hk2 : k = 0 := by omega
      subst hk2; exact absurd hmem ht_d0.2
  · obtain ⟨k, hk, rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀.symm d).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀.symm] at hk
    rcases k with _ | _ | k
    · rfl
    · exact absurd hmem (by rw [pow_one]; exact ht_d0s.1)
    · have hk2 : k = 0 := by omega
      subst hk2; exact absurd hmem ht_d0s.2

/-- Right-bank `(1)` switching `ZMod 2`-1-cochain on `(NrCL_e, SrCL_e)` connecting `e₀` and
`e' ∈ rNS \ {e₀}` across `M`. -/
theorem rns_red_arc_cochain [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {e' : Sym2 V} (he' : e' ∈ rightBankNS hEP d₀ T_rgb hT0) (hne : e' ≠ s(d₀.fst, d₀.snd)) :
    ∃ (d₁ : G.Dart) (α_N α_S : Sym2 V → ZMod 2) (f : V → ZMod 2),
      s(d₁.fst, d₁.snd) = e' ∧
      e' ∈ T_rgb.colorSet .red ∧
      (∀ e : Sym2 V, α_N e ≠ 0 →
        e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧
          (northRedCanal hEP d₀ T_rgb hT0).memEdges e) ∧
      (∀ e : Sym2 V, α_S e ≠ 0 →
        e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧
          (southRedCanal hEP d₀ T_rgb hT0).memEdges e) ∧
      (∀ d : G.Dart,
        let _ := Classical.propDecidable
        f d.snd - f d.fst =
          α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0)) := by
  classical
  let Nr := northRedCanal hEP d₀ T_rgb hT0
  let Sr := southRedCanal hEP d₀ T_rgb hT0
  rw [mem_rightBankNS_iff, mem_rightBankEdges_iff, mem_rightBankEdges_iff] at he'
  obtain ⟨⟨d_N, hd_N, hr_N⟩, ⟨d_S, hd_S, hr_S⟩⟩ := he'
  have hd_NS : d_N ≠ d_S := fun h ↦
    isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0 ⟨hr_N, h ▸ hr_S⟩
  have hS_eq : d_S = d_N.symm :=
    (dart_pair_of_sym2_eq_sw (hd_S.trans hd_N.symm)).resolve_left hd_NS.symm
  subst hS_eq
  have he'_red : e' ∈ T_rgb.colorSet .red := by
    have hmem := ((isRightBankDart_iff _ _ _ _ _).mp hr_N).1
    rw [hd_N] at hmem
    exact (Set.mem_insert_iff.mp hmem).resolve_left hne
  have hbN := (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.1
  have haS := southRedCanal_memEdges_aS hEP d₀ T_rgb hT0
  have h_d0N : ∃ e₁, (∃ z : G.Dart, M.SameFace z d₀ ∧ s(z.fst, z.snd) = e₁) ∧ Nr.memEdges e₁ :=
    ⟨s(d₀.snd, (M.facePerm d₀).snd),
      ⟨M.facePerm d₀, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, by rw [M.facePerm_fst]⟩, hbN⟩
  have h_d1N : ∃ e₁, (∃ z : G.Dart, M.SameFace z d_N ∧ s(z.fst, z.snd) = e₁) ∧ Nr.memEdges e₁ :=
    ⟨dartEdge (M.facePerm d_N),
      ⟨M.facePerm d_N, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, (dartEdge_eq_sw _).symm⟩,
      ((isRightBankDart_iff _ _ _ _ _).mp hr_N).2.2⟩
  have h_d0S : ∃ e₁, (∃ z : G.Dart, M.SameFace z d₀.symm ∧ s(z.fst, z.snd) = e₁) ∧
      Sr.memEdges e₁ :=
    ⟨s(d₀.fst, (M.facePerm d₀.symm).snd),
      ⟨M.facePerm d₀.symm, M.sameFace_symm ⟨1, by rw [zpow_one]⟩,
        by rw [M.facePerm_fst]; rfl⟩, haS⟩
  have h_d1S : ∃ e₁, (∃ z : G.Dart, M.SameFace z d_N.symm ∧ s(z.fst, z.snd) = e₁) ∧
      Sr.memEdges e₁ :=
    ⟨dartEdge (M.facePerm d_N.symm),
      ⟨M.facePerm d_N.symm, M.sameFace_symm ⟨1, by rw [zpow_one]⟩, (dartEdge_eq_sw _).symm⟩,
      ((isRightBankDart_iff _ _ _ _ _).mp hr_S).2.2⟩
  obtain ⟨α_N, hN_sup, hN_sum⟩ := exists_canal_arc_faceSum hEP d₀ T_rgb Nr h_d0N h_d1N
  obtain ⟨α_S, hS_sup, hS_sum⟩ := exists_canal_arc_faceSum hEP d₀ T_rgb Sr h_d0S h_d1S
  let ω : G.Dart → ZMod 2 := fun d ↦
    α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
      (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
      (if s(d.fst, d.snd) = e' then 1 else 0)
  have hω_symm : ∀ d : G.Dart, ω d.symm = -ω d := fun d ↦ by
    have hs : s(d.symm.fst, d.symm.snd) = s(d.fst, d.snd) := Sym2.eq_swap
    rw [CharTwo.neg_eq]
    dsimp only [ω]
    rw [hs]
  have hω_face : ∀ x : G.Dart,
      ∑ i : Fin (Function.minimalPeriod M.facePerm x), ω ((M.facePerm ^ i.1) x) = 0 := by
    intro x
    simp only [ω, Finset.sum_add_distrib]
    rw [hN_sum x, hS_sum x]
    have hs0' : (∑ i : Fin (Function.minimalPeriod M.facePerm x),
          (if s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
              s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0)) =
        (if M.SameFace x d₀ then (1 : ZMod 2) else 0) +
          (if M.SameFace x d₀.symm then 1 else 0) := by
      have hs0 := faceSum_single_edge_zmod2 hEP.isMPG d₀ x
      dsimp only at hs0
      convert hs0
    have hs1' : (∑ i : Fin (Function.minimalPeriod M.facePerm x),
          (if s(((M.facePerm ^ i.1) x).fst, ((M.facePerm ^ i.1) x).snd) =
              e' then (1 : ZMod 2) else 0)) =
        (if M.SameFace x d_N then (1 : ZMod 2) else 0) +
          (if M.SameFace x d_N.symm then 1 else 0) := by
      have hs1 := faceSum_single_edge_zmod2 hEP.isMPG d_N x
      dsimp only at hs1
      rw [hd_N] at hs1
      convert hs1
    rw [hs0', hs1']
    by_cases ha : M.SameFace x d₀ <;> by_cases hb : M.SameFace x d_N <;>
      by_cases hc : M.SameFace x d₀.symm <;> by_cases hd : M.SameFace x d_N.symm <;>
      simp only [ha, hb, hc, hd, ↓reduceIte] <;> decide
  obtain ⟨f, hf⟩ := exact_of_faceSum_eq_zero hEP.isMPG.2.1 M ω hω_symm hω_face
  exact ⟨d_N, α_N, α_S, f, hd_N, he'_red, hN_sup, hS_sup, fun d ↦ by
    dsimp only
    convert (hf d).symm⟩

/-- **Remark `re:eToAnothere` (`RGB2_nolineno.tex:791-793`)**: for every edge `e' ∈ rNS(EP; e; T)`
with `e' ≠ e`, partial ECS along `NrCL_e` and `SrCL_e` turns `e` from yellow to red and turns `e'`
from red to yellow, producing an `RGBTiling` `T'_rgb` on `EP - {e'}` of Type A or Type B.
When `T'_rgb` is Type A with outer color `c_out`, every `c ≠ c_out` furnishes a simple even
Kempe path `P` in `EP - {e'}` whose union with `{e'}` is an odd simple cycle in `EP` (in
particular, a new green chain `K'_g` when `c_out ≠ .green`). -/
theorem switch_edge_of_mem_rightBankNS [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {e' : Sym2 V} (he' : e' ∈ rightBankNS hEP d₀ T_rgb hT0) (hne : e' ≠ s(d₀.fst, d₀.snd)) :
    ∃ (d₁ : G.Dart)
      (T'_rgb : RGBTiling (epDeleteEdge hEP d₁) (deleteEdgeOuterDart hEP.isMPG d₁))
      (S_N S_S : Set (Sym2 V)),
      s(d₁.fst, d₁.snd) = e' ∧
      S_N ⊆ {e : Sym2 V | (northRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      S_S ⊆ {e : Sym2 V | (southRedCanal hEP d₀ T_rgb hT0).memEdges e} ∧
      T'_rgb.color s(d₀.fst, d₀.snd) = .red ∧
      (∀ e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd), e'}).edgeSet,
        let _ := Classical.propDecidable (e ∈ S_N ∪ S_S)
        T'_rgb.color e =
          if e ∈ S_N ∪ S_S then EdgeColor.red.otherSwap (T_rgb.color e) else T_rgb.color e) ∧
      T'_rgb.colorSet .red = insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red) \ {e'} ∧
      (T'_rgb.IsTypeA ∨ T'_rgb.IsTypeB) ∧
      (T'_rgb.IsTypeA →
        ∃ c_out : EdgeColor,
          (∀ k : Fin 4, T'_rgb.color (outerEdge (epDeleteEdge hEP d₁)
            (deleteEdgeOuterDart hEP.isMPG d₁) k.1) = c_out) ∧
          ∀ c : EdgeColor, c ≠ c_out →
            ∃ (P : (T'_rgb.colorGraph c).Walk d₁.fst d₁.snd) (C_cyc : G.Walk d₁.fst d₁.fst),
              P.IsPath ∧ Even P.length ∧ 2 ≤ P.length ∧
              C_cyc.IsCycle ∧ Odd C_cyc.length ∧
              {x | x ∈ C_cyc.edges} = insert e'
                {x | x ∈ (P.map ⟨id, fun h ↦
                  (deleteEdges_adj.mp ((T'_rgb.colorGraph_adj c _ _).mp h).1).1⟩).edges}) := by
  classical
  let Nr := northRedCanal hEP d₀ T_rgb hT0
  let Sr := southRedCanal hEP d₀ T_rgb hT0
  obtain ⟨d₁, α_N, α_S, f, hd₁, he'_red, hN_sup, hS_sup, hf⟩ :=
    rns_red_arc_cochain hEP d₀ T_rgb hT0 he' hne
  obtain ⟨φ, hφ, hφ_ab⟩ := klein_coloring_of_rgbT0 hEP d₀ T_rgb
  let S_N : Set (Sym2 V) := {e | α_N e = 1}
  let S_S : Set (Sym2 V) := {e | α_S e = 1}
  have hS_N_sub : S_N ⊆ {e | Nr.memEdges e} := fun e he ↦
    (hN_sup e (by rw [he]; decide)).2
  have hS_S_sub : S_S ⊆ {e | Sr.memEdges e} := fun e he ↦
    (hS_sup e (by rw [he]; decide)).2
  let φ' : V → ZMod 2 × ZMod 2 := fun v ↦
    φ v + (if f v = 1 then EdgeColor.red.toKlein else 0)
  have hdiff_dart : ∀ d : G.Dart,
      φ' d.snd - φ' d.fst =
        (φ d.snd - φ d.fst) +
          (if α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
              (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
              (if s(d.fst, d.snd) = e' then 1 else 0) = 1
            then EdgeColor.red.toKlein else 0) := by
    intro d
    dsimp only [φ']
    have hfd : f d.snd - f d.fst =
        α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
          (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
          (if s(d.fst, d.snd) = e' then 1 else 0) := by
      have h := hf d
      dsimp only at h
      convert h
    have h_ite : (if f d.snd - f d.fst = 1 then EdgeColor.red.toKlein else 0) =
        (if α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0) = 1
          then EdgeColor.red.toKlein else 0) := by
      by_cases h1 : f d.snd - f d.fst = 1
      · have h2 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : α_N s(d.fst, d.snd) + α_S s(d.fst, d.snd) +
            (if s(d.fst, d.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
            (if s(d.fst, d.snd) = e' then 1 else 0) ≠ 1 := hfd ▸ h1
        simp only [h1, h2, ↓reduceIte]
    calc (φ d.snd + (if f d.snd = 1 then EdgeColor.red.toKlein else 0)) -
          (φ d.fst + (if f d.fst = 1 then EdgeColor.red.toKlein else 0))
        = (φ d.snd - φ d.fst) +
          ((if f d.snd = 1 then EdgeColor.red.toKlein else 0) -
           (if f d.fst = 1 then EdgeColor.red.toKlein else 0)) := by abel
      _ = (φ d.snd - φ d.fst) +
          (if f d.snd - f d.fst = 1 then EdgeColor.red.toKlein else 0) := by
          rw [zmod2_ite_sub]
      _ = _ := by rw [h_ite]
  have hS_disj : Disjoint S_N S_S := by
    rw [Set.disjoint_iff]
    intro e ⟨h1, h2⟩
    exact (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.2.2
      (CanalLine.eq_of_memEdges (hS_N_sub h1) (hS_S_sub h2))
  have h_not_e0 : s(d₀.fst, d₀.snd) ∉ S_N ∧ s(d₀.fst, d₀.snd) ∉ S_S := by
    constructor
    · intro h
      have hm := (hN_sup _ (by rw [h]; decide)).1
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hm
      exact hm.2 rfl
    · intro h
      have hm := (hS_sup _ (by rw [h]; decide)).1
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hm
      exact hm.2 rfl
  have h_not_e' : e' ∉ S_N ∧ e' ∉ S_S :=
    ⟨fun h ↦ CanalLine.notMem_of_memEdges (hS_N_sub h) he'_red,
     fun h ↦ CanalLine.notMem_of_memEdges (hS_S_sub h) he'_red⟩
  have hω_e0 : α_N s(d₀.fst, d₀.snd) + α_S s(d₀.fst, d₀.snd) +
      (if s(d₀.fst, d₀.snd) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
      (if s(d₀.fst, d₀.snd) = e' then 1 else 0) = 1 := by
    have hN0 : α_N s(d₀.fst, d₀.snd) = 0 := by
      by_contra hnz
      exact h_not_e0.1 ((zmod2_cases_sw _).resolve_left hnz)
    have hS0 : α_S s(d₀.fst, d₀.snd) = 0 := by
      by_contra hnz
      exact h_not_e0.2 ((zmod2_cases_sw _).resolve_left hnz)
    rw [hN0, hS0]
    simp only [zero_add, ↓reduceIte, show s(d₀.fst, d₀.snd) ≠ e' from hne.symm, add_zero]
  have hω_other : ∀ {u v : V}, s(u, v) ≠ s(d₀.fst, d₀.snd) → s(u, v) ≠ e' →
      α_N s(u, v) + α_S s(u, v) +
        (if s(u, v) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
        (if s(u, v) = e' then 1 else 0) = if s(u, v) ∈ S_N ∪ S_S then 1 else 0 := by
    intro u v hu0 hue'
    simp only [hu0, hue', ↓reduceIte, add_zero]
    by_cases h1 : s(u, v) ∈ S_N <;> by_cases h2 : s(u, v) ∈ S_S
    · exact (hS_disj.notMem_of_mem_left h1 h2).elim
    · have hS0 : α_S s(u, v) = 0 := by
        by_contra hnz; exact h2 ((zmod2_cases_sw _).resolve_left hnz)
      have hN1 : α_N s(u, v) = 1 := h1
      split_ifs with hmem
      · rw [hN1, hS0, add_zero]
      · exact (hmem (Or.inl h1)).elim
    · have hN0 : α_N s(u, v) = 0 := by
        by_contra hnz; exact h1 ((zmod2_cases_sw _).resolve_left hnz)
      have hS1 : α_S s(u, v) = 1 := h2
      split_ifs with hmem
      · rw [hN0, hS1, zero_add]
      · exact (hmem (Or.inr h2)).elim
    · have hN0 : α_N s(u, v) = 0 := by
        by_contra hnz; exact h1 ((zmod2_cases_sw _).resolve_left hnz)
      have hS0 : α_S s(u, v) = 0 := by
        by_contra hnz; exact h2 ((zmod2_cases_sw _).resolve_left hnz)
      split_ifs with hmem
      · exact hmem.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)
      · rw [hN0, hS0, add_zero]
  have hvalid : ∀ {u v : V}, (G.deleteEdges {e'}).Adj u v → φ' u ≠ φ' v := by
    intro u v huv heq
    rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
    have hd_sub : φ' v - φ' u = 0 := by rw [heq, sub_self]
    have hd_dart := hdiff_dart ⟨(u, v), huv.1⟩
    rw [hd_sub] at hd_dart
    dsimp only at hd_dart
    by_cases hu0 : s(u, v) = s(d₀.fst, d₀.snd)
    · have hφ_uv : φ v - φ u = 0 := by
        rcases Sym2.eq_iff.mp hu0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hφ_ab, sub_self]
        · rw [h1, h2, hφ_ab, sub_self]
      have hω1 : α_N s(u, v) + α_S s(u, v) +
          (if s(u, v) = s(d₀.fst, d₀.snd) then (1 : ZMod 2) else 0) +
          (if s(u, v) = e' then 1 else 0) = 1 := hu0 ▸ hω_e0
      rw [hφ_uv, zero_add, hω1] at hd_dart
      simp only [↓reduceIte] at hd_dart
      exact EdgeColor.toKlein_ne_zero .red hd_dart.symm
    · have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
        deleteEdges_adj.mpr ⟨huv.1, hu0⟩
      have hφ_uv := hφ hQadj
      have hω := hω_other hu0 huv.2
      rw [hφ_uv, hω] at hd_dart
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
  let C' : (G.deleteEdges {e'}).Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ' v))
      fun hxy h ↦ hvalid hxy (fin4EquivKlein.symm.injective h)
  let C₁ : (G.deleteEdges {s(d₁.fst, d₁.snd)}).Coloring (Fin 4) := hd₁ ▸ C'
  let hsemi₁ := isSemiMPG_epDeleteEdge hEP d₁
  let T'_rgb := hsemi₁.rgbTilingOfColoringFour C₁
  have hT'_klein : ∀ {u v : V}, (G.deleteEdges {e'}).Adj u v →
      (T'_rgb.color s(u, v)).toKlein = φ' v - φ' u := by
    intro u v huv
    have hc1 : C₁ u = fin4EquivKlein.symm (φ' u) := by subst hd₁; rfl
    have hc2 : C₁ v = fin4EquivKlein.symm (φ' v) := by subst hd₁; rfl
    have huv₁ : (G.deleteEdges {s(d₁.fst, d₁.snd)}).Adj u v := hd₁ ▸ huv
    rw [hsemi₁.rgbTilingOfColoringFour_toKlein C₁ huv₁, hc1, hc2,
      fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
  have h_e0_adj : (G.deleteEdges {e'}).Adj d₀.fst d₀.snd :=
    deleteEdges_adj.mpr ⟨d₀.adj, hne.symm⟩
  have hcol_e0 : T'_rgb.color s(d₀.fst, d₀.snd) = .red := by
    apply EdgeColor.toKlein_injective
    rw [hT'_klein h_e0_adj, hdiff_dart d₀, hφ_ab, sub_self, zero_add, hω_e0]
    simp only [↓reduceIte]
  have hcol_other : ∀ e ∈ (G.deleteEdges {s(d₀.fst, d₀.snd), e'}).edgeSet,
      T'_rgb.color e =
        if e ∈ S_N ∪ S_S then EdgeColor.red.otherSwap (T_rgb.color e) else T_rgb.color e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, deleteEdges_adj] at he
    have hu0 : s(u, v) ≠ s(d₀.fst, d₀.snd) := fun h ↦ he.2 (Or.inl h)
    have hue' : s(u, v) ≠ e' := fun h ↦ he.2 (Or.inr h)
    have hQadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
      deleteEdges_adj.mpr ⟨he.1, hu0⟩
    have hQ'adj : (G.deleteEdges {e'}).Adj u v :=
      deleteEdges_adj.mpr ⟨he.1, hue'⟩
    apply EdgeColor.toKlein_injective
    rw [hT'_klein hQ'adj, hdiff_dart ⟨(u, v), he.1⟩, hφ hQadj]
    dsimp only
    rw [hω_other hu0 hue']
    by_cases hmem : s(u, v) ∈ S_N ∪ S_S
    · have hne_red : T_rgb.color s(u, v) ≠ .red := fun hc ↦ by
        have hred_mem : s(u, v) ∈ T_rgb.colorSet .red :=
          (T_rgb.mem_colorSet .red _).mpr ⟨hQadj, hc⟩
        rcases hmem with hN | hS
        · exact CanalLine.notMem_of_memEdges (hS_N_sub hN) hred_mem
        · exact CanalLine.notMem_of_memEdges (hS_S_sub hS) hred_mem
      simp only [hmem, ↓reduceIte, EdgeColor.otherSwap_toKlein_of_ne hne_red]
    · simp only [hmem, ↓reduceIte, zero_ne_one, add_zero]
  have hredSet_eq :
      T'_rgb.colorSet .red = insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red) \ {e'} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [RGBTiling.mem_colorSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases he'e : s(a, b) = e'
    · subst he'e
      simp only [not_true_eq_false, and_false, iff_false, not_and]
      intro hmem
      rw [hd₁, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hmem
      exact (hmem.2 rfl).elim
    · by_cases he0 : s(a, b) = s(d₀.fst, d₀.snd)
      · rw [he0]
        have he_edge : s(d₀.fst, d₀.snd) ∈ (G.deleteEdges {s(d₁.fst, d₁.snd)}).edgeSet := by
          rw [hd₁, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨d₀.adj, hne.symm⟩
        simp only [he_edge, hcol_e0, true_or, hne.symm, and_true, not_false_eq_true]
      · have h_in_iff : s(a, b) ∈ (G.deleteEdges {s(d₁.fst, d₁.snd)}).edgeSet ↔
            s(a, b) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
          rw [hd₁, mem_edgeSet, mem_edgeSet, deleteEdges_adj, deleteEdges_adj,
            Set.mem_singleton_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h, _⟩ ↦ ⟨h, he0⟩, fun ⟨h, _⟩ ↦ ⟨h, he'e⟩⟩
        by_cases heG : s(a, b) ∈ G.edgeSet
        · have h2edge : s(a, b) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd), e'}).edgeSet := by
            rw [mem_edgeSet, deleteEdges_adj]
            exact ⟨heG, fun h ↦ h.elim he0 he'e⟩
          have hcol_e := hcol_other s(a, b) h2edge
          have he1 : s(a, b) ∈ (G.deleteEdges {s(d₁.fst, d₁.snd)}).edgeSet := h_in_iff.mpr (by
            rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨heG, he0⟩)
          have he0' : s(a, b) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := h_in_iff.mp he1
          simp only [he1, he0', true_and, he0, false_or, he'e, not_false_eq_true, and_true]
          rw [hcol_e]
          by_cases hmem : s(a, b) ∈ S_N ∪ S_S
          · have hne_red : T_rgb.color s(a, b) ≠ .red := fun hc ↦ by
              have hred_mem : s(a, b) ∈ T_rgb.colorSet .red :=
                (T_rgb.mem_colorSet .red _).mpr ⟨he0', hc⟩
              rcases hmem with hN | hS
              · exact CanalLine.notMem_of_memEdges (hS_N_sub hN) hred_mem
              · exact CanalLine.notMem_of_memEdges (hS_S_sub hS) hred_mem
            have hne_swap : EdgeColor.red.otherSwap (T_rgb.color s(a, b)) ≠ .red := fun h ↦
              hne_red (by simpa using congrArg EdgeColor.red.otherSwap h)
            simp only [hmem, ↓reduceIte, hne_swap, hne_red]
          · simp only [hmem, ↓reduceIte]
        · have hn1 : s(a, b) ∉ (G.deleteEdges {s(d₁.fst, d₁.snd)}).edgeSet := fun h ↦
            heG (edgeSet_mono (deleteEdges_le _) h)
          have hn0 : s(a, b) ∉ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := fun h ↦
            heG (edgeSet_mono (deleteEdges_le _) h)
          exact ⟨fun ⟨h, _⟩ ↦ (hn1 h).elim,
            fun h ↦ (h.1.elim (fun ha ↦ (he0 ha).elim) (fun h0 ↦ (hn0 h0.1).elim))⟩
  have hAB : T'_rgb.IsTypeA ∨ T'_rgb.IsTypeB :=
    (ep_ediamond_typeA_or_typeB hEP d₁ T'_rgb).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)
  refine ⟨d₁, T'_rgb, S_N, S_S, hd₁, hS_N_sub, hS_S_sub, hcol_e0, ?_, hredSet_eq, hAB, ?_⟩
  · intro e he
    convert hcol_other e he
  · intro hA
    obtain ⟨c_out, h0, h1, h2, h3⟩ := (RGBTiling.isTypeA_iff T'_rgb).mp hA
    refine ⟨c_out, fun k ↦ ?_, fun c hc ↦ ?_⟩
    · fin_cases k <;> assumption
    · obtain ⟨P, hP_path, hP_even, hP_ge2, _⟩ :=
        ep_ediamond_typeA_chains hEP d₁ T'_rgb ⟨h0, h1, h2, h3⟩ hc
      let hom : T'_rgb.colorGraph c →g G :=
        ⟨id, fun h ↦ (deleteEdges_adj.mp ((T'_rgb.colorGraph_adj c _ _).mp h).1).1⟩
      let P_G : G.Walk d₁.fst d₁.snd := P.map hom
      have hP_G_path : P_G.IsPath := hP_path.map (fun _ _ h ↦ h)
      have hnot_e' : s(d₁.fst, d₁.snd) ∉ P_G.reverse.edges := by
        intro hmem
        rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_map, List.mem_map] at hmem
        obtain ⟨x, hx, hxe⟩ := hmem
        induction x using Sym2.ind with | _ a b =>
        have hadj := (T'_rgb.colorGraph_adj c a b).mp (P.adj_of_mem_edges hx)
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
        have hxe' : s(a, b) = s(d₁.fst, d₁.snd) := hxe
        exact hadj.1.2 hxe'
      let C_cyc : G.Walk d₁.fst d₁.fst := Walk.cons d₁.adj P_G.reverse
      have hC_cyc : C_cyc.IsCycle :=
        (Walk.cons_isCycle_iff P_G.reverse d₁.adj).mpr ⟨hP_G_path.reverse, hnot_e'⟩
      have hC_odd : Odd C_cyc.length := by
        rw [show C_cyc.length = 1 + P.length from by
          dsimp only [C_cyc, P_G]
          rw [Walk.length_cons, Walk.length_reverse, Walk.length_map, add_comm]]
        obtain ⟨m, hm⟩ := hP_even
        exact ⟨m, by omega⟩
      have hC_edges : {x | x ∈ C_cyc.edges} = insert e' {x | x ∈ P_G.edges} := by
        ext x
        simp only [C_cyc, Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Walk.edges_reverse, List.mem_reverse, hd₁]
      exact ⟨P, C_cyc, hP_path, hP_even, hP_ge2, hC_cyc, hC_odd, hC_edges⟩

end SwitchOnRightBankNS

/-! ### 3. Remark on `(3)`: Interior Canal Rings and Skeleton Invariance
(`RGB2_nolineno.tex:795-797`) -/

section InteriorCanalRingsAndSkeleton

variable {V : Type*}

private lemma walk_cons_of_pos_sw {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v), 1 ≤ p.length →
      ∃ (w : V) (h : H.Adj u w) (r : H.Walk w v), p = .cons h r
  | _, _, .nil, h => by simp at h
  | _, _, .cons h r, _ => ⟨_, h, r, rfl⟩

private lemma exists_two_neighbors_of_isCycle_sw {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) {v : V} (hv : v ∈ p.support) :
    ∃ w y : V, w ≠ y ∧ H.Adj v w ∧ H.Adj v y ∧
      ∀ z : V, s(v, z) ∈ p.edges ↔ z = w ∨ z = y := by
  classical
  have hq := hp.rotate hv; have h3 := hq.three_le_length
  obtain ⟨w, hvw, r, hqr⟩ := walk_cons_of_pos_sw (p.rotate v hv) (by omega)
  have hr_p : r.IsPath := ((Walk.cons_isCycle_iff r hvw).mp (hqr ▸ hq)).1
  rw [hqr, Walk.length_cons] at h3
  obtain ⟨y, hvy, t, hrr⟩ := walk_cons_of_pos_sw r.reverse (by rw [Walk.length_reverse]; omega)
  have hrr_p : (Walk.cons hvy t).IsPath := hrr ▸ hr_p.reverse
  have hwy : w ≠ y := by
    rintro rfl; cases t with
    | nil =>
      have := congrArg Walk.length hrr; rw [Walk.length_reverse] at this; simp at this; omega
    | cons _ t' => exact (List.nodup_cons.mp
        (Walk.support_cons _ _ ▸ hrr_p.of_cons.support_nodup)).1 t'.end_mem_support
  refine ⟨w, y, hwy, hvw, hvy, fun z ↦ ?_⟩
  rw [← (p.rotate_edges v hv).mem_iff, hqr, Walk.edges_cons, List.mem_cons]
  have hm : ∀ e, e ∈ r.edges ↔ e = s(v, y) ∨ e ∈ t.edges := fun e ↦ by
    rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons, List.mem_cons]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with heq | hr
    · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
      · exact .inl hz
      · exact (hvw.ne h').elim
    · rcases (hm _).mp hr with heq | ht
      · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
        · exact .inr hz
        · exact (hvy.ne h').elim
      · exact ((List.nodup_cons.mp (Walk.support_cons _ _ ▸ hrr_p.support_nodup)).1
          (Walk.fst_mem_support_of_mem_edges t ht)).elim
  · exact h.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr ((hm _).mpr (.inl (h ▸ rfl))))

/-- Every independent red cycle `C ⊆ T_r` on `Q = EP - {e}` (such as each component cycle of
`rightBankRest_cycle_decomposition`) encloses an interior canal ring `L` avoiding all four outer
quad edges of `Q`, strictly adjacent to an edge of `C` on its interior side, and distinct from both
`NrCL_e` and `SrCL_e` (`RGB2_nolineno.tex:795-797`). -/
theorem even_red_cycle_encloses_interior_canal_ring [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {C : Set (Sym2 V)} (hC_ind : IsIndependentCycle (G := G) C)
    (hC_sub : C ⊆ T_rgb.colorSet .red) :
    let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    ∃ L : CanalLine Q d_out (T_rgb.colorSet .red),
      (∀ k : Fin 4, ¬ L.memEdges (outerQuadEdge Q d_out k)) ∧
      L ≠ northRedCanal hEP d₀ T_rgb hT0 ∧
      L ≠ southRedCanal hEP d₀ T_rgb hT0 ∧
      (∃ d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart,
        s(d.fst, d.snd) ∈ C ∧ ¬ Q.SameFace d d_out ∧
        L.memEdges (dartEdge (Q.facePerm d)) ∧
        L.memEdges (dartEdge ((Q.facePerm ^ 2) d))) := by
  classical
  intro Q d_out
  let G_Q := G.deleteEdges {s(d₀.fst, d₀.snd)}
  have hQ : IsSemiMPG Q d_out 4 := isSemiMPG_epDeleteEdge hEP d₀
  have hC_sub_Q : C ⊆ G_Q.edgeSet := hC_sub.trans (T_rgb.isRTiling_colorSet .red).subset_edgeSet
  obtain ⟨u₀, p, hp, hC_eq⟩ := (isIndependentCycle_iff_exists_isCycle C).mp hC_ind
  let pQ : G_Q.Walk u₀ u₀ := p.transfer _ fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact hC_sub_Q (hC_eq ▸ he)
  have hpQ : pQ.IsCycle := hp.transfer _
  have hC_eq_Q : C = {e | e ∈ pQ.edges} := by
    rw [hC_eq]; ext e; simp [pQ]
  let c : Sym2 V → ZMod 2 := fun e ↦ if e ∈ C then 1 else 0
  have hvertex : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G_Q.Dart := Q.finite_dart
      let _ : Fintype G_Q.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v), c s(d.fst, d.snd)) = 0 := by
    intro v _ _ _ _
    let _ : Fintype G_Q.Dart := Fintype.ofFinite _
    have hc_sum : (∑ d ∈ Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v), c s(d.fst, d.snd)) =
        (((Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v)).filter
          (fun d ↦ s(d.fst, d.snd) ∈ C)).card : ZMod 2) := by
      dsimp only [c]
      rw [← Finset.sum_boole]
    rw [hc_sum, ZMod.natCast_eq_zero_iff_even]
    by_cases hv : v ∈ pQ.support
    · have hcard2 : ((Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v)).filter
          (fun d ↦ s(d.fst, d.snd) ∈ C)).card = 2 := by
        obtain ⟨w₁, y₁, hwy, hw₁, hy₁, hmem_iff⟩ := exists_two_neighbors_of_isCycle_sw hpQ hv
        have hflt_eq : (Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v)).filter
            (fun d ↦ s(d.fst, d.snd) ∈ C) =
            {⟨(v, w₁), hw₁⟩, ⟨(v, y₁), hy₁⟩} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC_eq_Q, Set.mem_ofPred_eq,
            Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨hfst, hm⟩ ↦ ?_, ?_⟩
          · rcases d with ⟨⟨a, b⟩, hab⟩
            dsimp only at hfst; subst hfst
            rcases (hmem_iff b).mp hm with rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
          · rintro (rfl | rfl)
            · exact ⟨rfl, (hmem_iff w₁).mpr (.inl rfl)⟩
            · exact ⟨rfl, (hmem_iff y₁).mpr (.inr rfl)⟩
        rw [hflt_eq, Finset.card_pair (fun h ↦ hwy (congrArg (fun x : G_Q.Dart ↦ x.snd) h))]
      rw [hcard2]; exact even_two
    · have hem : (Finset.univ.filter (fun x : G_Q.Dart ↦ x.fst = v)).filter
          (fun d ↦ s(d.fst, d.snd) ∈ C) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [Finset.mem_filter, Finset.mem_filter, hC_eq_Q, Set.mem_ofPred_eq] at hd
        exact hv (hd.1.2 ▸ pQ.fst_mem_support_of_mem_edges hd.2)
      rw [hem, Finset.card_empty]; exact Even.zero
  have hne_c : ∃ d : G_Q.Dart, c s(d.fst, d.snd) = 1 := by
    obtain ⟨w, hw, _, hp_eq⟩ := walk_cons_of_pos_sw pQ (by
      have := hpQ.three_le_length; omega)
    have he₀ : s(u₀, w) ∈ pQ.edges := by rw [hp_eq, Walk.edges_cons]; exact List.mem_cons_self
    exact ⟨⟨(u₀, w), hw⟩, by dsimp only [c]; rw [hC_eq_Q]; simp [he₀]⟩
  obtain ⟨R, hdiff, _, _⟩ := cycle_face_bipartition hQ.2.1 Q c hvertex hne_c
  let q_out := Quotient.mk (SameCycle.setoid Q.facePerm) d_out
  obtain ⟨d_e₀, hd_e₀⟩ := hne_c
  have hdiff₀ := (hdiff d_e₀).mp hd_e₀
  have hex_in : ∃ d_C : G_Q.Dart, s(d_C.fst, d_C.snd) ∈ C ∧ R (Quotient.mk _ d_C) ≠ R q_out := by
    have he_C : s(d_e₀.fst, d_e₀.snd) ∈ C := by
      by_contra hnot
      simp only [c, hnot, ↓reduceIte] at hd_e₀
      exact absurd hd_e₀ (by decide)
    by_cases h1 : R (Quotient.mk _ d_e₀) = R q_out
    · exact ⟨d_e₀.symm, by rwa [Sym2.eq_swap], fun h ↦ hdiff₀ (h.trans h1.symm)⟩
    · exact ⟨d_e₀, he_C, h1⟩
  obtain ⟨d_C, hdC_mem, hdC_side⟩ := hex_in
  have hdC_not_out : ¬ Q.SameFace d_C d_out := fun hsf ↦
    hdC_side (congrArg R (Quotient.sound hsf))
  have hT := T_rgb.isRTiling_colorSet .red
  have htri_C := hT.inner_unique d_C hdC_not_out
  have hdC_red : s(d_C.fst, d_C.snd) ∈ T_rgb.colorSet .red := hC_sub hdC_mem
  obtain ⟨_, h1_not, h2_not⟩ := htri_C.resolve_right (Or.elim · (fun h ↦ (h.1 hdC_red).elim)
    (fun h ↦ (h.1 hdC_red).elim))
  let y₁ : NonTEdge G_Q (T_rgb.colorSet .red) :=
    ⟨dartEdge (Q.facePerm d_C), dartEdge_mem_edgeSet _,
      by rw [dartEdge_eq_sw]; exact h1_not⟩
  let y₂ : NonTEdge G_Q (T_rgb.colorSet .red) :=
    ⟨dartEdge ((Q.facePerm ^ 2) d_C), dartEdge_mem_edgeSet _,
      by rw [dartEdge_eq_sw]; exact h2_not⟩
  let L : CanalLine Q d_out (T_rgb.colorSet .red) :=
    (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk y₁
  have hL_y1 : L.memEdges y₁.1 := (CanalLine.memEdges_iff L y₁.1).mpr ⟨y₁.2, rfl⟩
  have hL_y2 : L.memEdges y₂.1 := by
    have hsum := L.inner_faceSum_zmod2_eq_zero hQ hT hdC_not_out
    dsimp only at hsum
    have hn0 : ¬ L.memEdges (dartEdge d_C) := fun hm ↦
      CanalLine.notMem_of_memEdges hm (by rw [dartEdge_eq_sw]; exact hdC_red)
    simp only [hn0, ↓reduceIte, zero_add] at hsum
    have h1' : L.memEdges (dartEdge (Q.facePerm d_C)) := hL_y1
    by_cases h2' : L.memEdges (dartEdge ((Q.facePerm ^ 2) d_C))
    · exact h2'
    · simp only [h1', h2', ↓reduceIte, add_zero] at hsum
      exact absurd hsum (by decide)
  have h_inv_R : ∀ (x : NonTEdge G_Q (T_rgb.colorSet .red)),
      L.memEdges x.1 →
      ∀ z : G_Q.Dart, s(z.fst, z.snd) = x.1 → R (Quotient.mk _ z) = R (Quotient.mk _ d_C) := by
    intro x hxL
    have hreach : (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).Reachable y₁ x :=
      ConnectedComponent.exact ((CanalLine.memEdges_iff L x.1).mp hxL).choose_spec.symm
    obtain ⟨w⟩ := hreach
    have hface_inv : ∀ {a b : NonTEdge G_Q (T_rgb.colorSet .red)}
        (q : (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).Walk a b),
        (∀ z : G_Q.Dart, s(z.fst, z.snd) = a.1 → R (Quotient.mk _ z) = R (Quotient.mk _ d_C)) →
        ∀ z : G_Q.Dart, s(z.fst, z.snd) = b.1 → R (Quotient.mk _ z) = R (Quotient.mk _ d_C) := by
      intro a b q ha_inv
      induction q with
      | nil => exact ha_inv
      | @cons a₁ b₁ _ hab₁ q' ih =>
        apply ih
        rw [canalEdgeGraph_adj] at hab₁
        obtain ⟨_, d_m, _, hfa₁, hfb₁⟩ := hab₁
        have h_same_z : ∀ (e_t : NonTEdge G_Q (T_rgb.colorSet .red)) (d_m' : G_Q.Dart),
            IsFaceTriangleEdge Q d_m' e_t.1 →
            R (Quotient.mk _ d_m') = R (Quotient.mk _ d_C) →
            ∀ z : G_Q.Dart, s(z.fst, z.snd) = e_t.1 →
              R (Quotient.mk _ z) = R (Quotient.mk _ d_C) := by
          intro e_t d_m' hfe hdm' z hz
          have hmem_z : ∃ z₀ : G_Q.Dart, Q.SameFace z₀ d_m' ∧ s(z₀.fst, z₀.snd) = e_t.1 := by
            rw [isFaceTriangleEdge_iff] at hfe
            rcases hfe with h | h | h
            · exact ⟨d_m', Q.sameFace_refl _, h.symm ▸ (dartEdge_eq_sw d_m').symm⟩
            · exact ⟨Q.facePerm d_m', Q.sameFace_symm ⟨1, by rw [zpow_one]⟩,
                h.symm ▸ (dartEdge_eq_sw (Q.facePerm d_m')).symm⟩
            · exact ⟨(Q.facePerm ^ 2) d_m',
                Q.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩,
                h.symm ▸ (dartEdge_eq_sw ((Q.facePerm ^ 2) d_m')).symm⟩
          obtain ⟨z₀, hz₀_sf, hz₀_eq⟩ := hmem_z
          have hz₀_R : R (Quotient.mk _ z₀) = R (Quotient.mk _ d_C) :=
            (congrArg R (Quotient.sound hz₀_sf)).trans hdm'
          have hnot_C' : s(z₀.fst, z₀.snd) ∉ C := fun h ↦ e_t.2.2 (hC_sub (hz₀_eq ▸ h))
          have hc0 : c s(z₀.fst, z₀.snd) = 0 := by simp only [c, hnot_C', ↓reduceIte]
          have hsame_side : R (Quotient.mk _ z₀.symm) = R (Quotient.mk _ z₀) := by
            by_contra hne
            exact absurd ((hdiff z₀).mpr hne) (by rw [hc0]; decide)
          rcases dart_pair_of_sym2_eq_sw (hz.trans hz₀_eq.symm) with rfl | rfl
          · exact hz₀_R
          · exact hsame_side.trans hz₀_R
        have hdm_R : R (Quotient.mk _ d_m) = R (Quotient.mk _ d_C) := by
          rw [isFaceTriangleEdge_iff] at hfa₁
          rcases hfa₁ with h | h | h
          · exact ha_inv d_m ((dartEdge_eq_sw _).symm.trans h.symm)
          · exact (congrArg R (Quotient.sound (Q.sameFace_symm ⟨1, by rw [zpow_one]⟩))).symm.trans
              (ha_inv (Q.facePerm d_m) ((dartEdge_eq_sw _).symm.trans h.symm))
          · exact (congrArg R (Quotient.sound
              (Q.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩))).symm.trans
              (ha_inv ((Q.facePerm ^ 2) d_m) ((dartEdge_eq_sw _).symm.trans h.symm))
        exact h_same_z b₁ d_m hfb₁ hdm_R
    apply hface_inv w
    intro z hz
    have hnot_C : s((Q.facePerm d_C).fst, (Q.facePerm d_C).snd) ∉ C :=
      fun h ↦ h1_not (hC_sub h)
    have hc0 : c s((Q.facePerm d_C).fst, (Q.facePerm d_C).snd) = 0 := by
      simp only [c, hnot_C, ↓reduceIte]
    have hsame_side : R (Quotient.mk _ (Q.facePerm d_C).symm) =
        R (Quotient.mk _ (Q.facePerm d_C)) := by
      by_contra hne
      exact absurd ((hdiff (Q.facePerm d_C)).mpr hne) (by rw [hc0]; decide)
    have hfp_R : R (Quotient.mk _ (Q.facePerm d_C)) = R (Quotient.mk _ d_C) :=
      congrArg R (Quotient.sound (Q.sameFace_symm ⟨1, by rw [zpow_one]⟩))
    rcases dart_pair_of_sym2_eq_sw (hz.trans (dartEdge_eq_sw _)) with rfl | rfl
    · exact hfp_R
    · exact hsame_side.trans hfp_R
  have hno_out : ∀ k : Fin 4, ¬ L.memEdges (outerQuadEdge Q d_out k) := by
    intro k hm
    obtain ⟨hk_mem, _⟩ := (CanalLine.memEdges_iff L _).mp hm
    let xk : NonTEdge G_Q (T_rgb.colorSet .red) := ⟨outerQuadEdge Q d_out k, hk_mem⟩
    have hR_eq := h_inv_R xk hm ((Q.facePerm ^ k.1) d_out) (by
      dsimp only [xk]; rw [outerQuadEdge_def])
    have hq_out_eq : Quotient.mk (SameCycle.setoid Q.facePerm) ((Q.facePerm ^ k.1) d_out) = q_out :=
      Quotient.sound (Q.sameFace_symm ⟨(k.1 : ℤ), by rw [zpow_natCast]⟩)
    rw [hq_out_eq] at hR_eq
    exact hdC_side hR_eq.symm
  have hne_Nr : L ≠ northRedCanal hEP d₀ T_rgb hT0 := fun h ↦
    hno_out 3 (h ▸ by
      have haN := northRedCanal_memEdges_aN hEP d₀ T_rgb hT0
      have hquad := deleteEdge_outerQuadEdge_eq hEP.isMPG (ep_card4_sw hEP) d₀
      dsimp only at hquad; rw [← epDeleteEdge_def hEP d₀] at hquad
      rw [hquad.2.2.2, Sym2.eq_swap (a := (M.facePerm d₀).snd) (b := d₀.fst)]
      exact haN)
  have hne_Sr : L ≠ southRedCanal hEP d₀ T_rgb hT0 := fun h ↦
    hno_out 0 (h ▸ by
      have haS := southRedCanal_memEdges_aS hEP d₀ T_rgb hT0
      have hquad := deleteEdge_outerQuadEdge_eq hEP.isMPG (ep_card4_sw hEP) d₀
      dsimp only at hquad; rw [← epDeleteEdge_def hEP d₀] at hquad
      rw [hquad.1]
      exact haS)
  exact ⟨L, hno_out, hne_Nr, hne_Sr, d_C, hdC_mem, hdC_not_out, hL_y1, hL_y2⟩

/-- Every cycle in the `(3)` decomposition (`rightBankRest_cycle_decomposition`) encloses an
interior canal ring avoiding all four outer quad edges (`RGB2_nolineno.tex:795-797`). -/
theorem rightBankRest_cycles_enclose_interior_canal_rings [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    ∃ Cs : Finset (Set (Sym2 V)),
      (⋃ C ∈ Cs, C) = rightBankRest hEP d₀ T_rgb hT0 ∧
      (Cs : Set (Set (Sym2 V))).PairwiseDisjoint id ∧
      ∀ C ∈ Cs,
        ∃ L : CanalLine Q d_out (T_rgb.colorSet .red),
          (∀ k : Fin 4, ¬ L.memEdges (outerQuadEdge Q d_out k)) ∧
          L ≠ northRedCanal hEP d₀ T_rgb hT0 ∧
          L ≠ southRedCanal hEP d₀ T_rgb hT0 ∧
          (∃ d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart,
            s(d.fst, d.snd) ∈ C ∧ ¬ Q.SameFace d d_out ∧
            L.memEdges (dartEdge (Q.facePerm d)) ∧
            L.memEdges (dartEdge ((Q.facePerm ^ 2) d))) := by
  intro Q d_out
  obtain ⟨Cs, hU, hdisj, hCs⟩ := rightBankRest_cycle_decomposition hEP d₀ T_rgb hT0
  have hpart := rightBankEdges_partition hEP d₀ T_rgb hT0
  refine ⟨Cs, hU, hdisj, fun C hC ↦ ?_⟩
  have hC_sub : C ⊆ T_rgb.colorSet .red := by
    intro e he
    exact hpart.2.2.2.2.2.2 (hU ▸ Set.mem_biUnion hC he)
  exact even_red_cycle_encloses_interior_canal_ring hEP d₀ T_rgb hT0 (hCs C hC).1 hC_sub

/-- **Remark on `(3)` (`RGB2_nolineno.tex:795-797`)**: simultaneous ECS `T'_rgb := T_rgb.ecsSet
.red S` along any set `S` of outer-edge-disjoint canal rings (in particular, any subset of the
interior canal rings enclosed by part `(3)`):
1. is congruent to `T_rgb` (`RGBTiling.IsCongruent`);
2. leaves `K_r` (`colorSet .red`, `colorGraph .red`) identically unchanged;
3. whenever `S` is nonempty, changes `.green ↔ .blue` along `⋃ L ∈ S` (changing the actual
   green/blue subgraphs `T'_rgb.colorSet .green ≠ T_rgb.colorSet .green`, `.blue`);
4. fixes all four outer quad edges, preserves `RGBT0` and Type A/B classification, and preserves
   the Type A / Type B Kempe-chain endpoint skeleton connectivity (`a`–`b` connected in non-outer
   colors and `N`–`S` disconnected in red). -/
theorem interior_ecs_preserves_skeleton [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (S : Set (CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)))
    (hS_no_out : ∀ L ∈ S, ∀ k : Fin 4,
      ¬ L.memEdges (outerQuadEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k)) :
    let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    let T'_rgb := T_rgb.ecsSet .red S
    T_rgb.IsCongruent T'_rgb ∧
    T'_rgb.colorSet .red = T_rgb.colorSet .red ∧
    T'_rgb.colorGraph .red = T_rgb.colorGraph .red ∧
    (S.Nonempty →
      T'_rgb ≠ T_rgb ∧
      T'_rgb.colorSet .green ≠ T_rgb.colorSet .green ∧
      T'_rgb.colorSet .blue ≠ T_rgb.colorSet .blue) ∧
    (∀ k : Fin 4, T'_rgb.color (outerQuadEdge Q d_out k) =
      T_rgb.color (outerQuadEdge Q d_out k)) ∧
    T'_rgb ∈ RGBT0 Q d_out .red ∧
    (T'_rgb.IsTypeA ↔ T_rgb.IsTypeA) ∧
    (T'_rgb.IsTypeB ↔ T_rgb.IsTypeB) ∧
    (T_rgb.IsTypeA → ∀ c_out : EdgeColor,
      (∀ k : Fin 4, T_rgb.color (outerEdge Q d_out k.1) = c_out) →
      ∀ c : EdgeColor, c ≠ c_out →
        ∃ P : (T'_rgb.colorGraph c).Walk d₀.fst d₀.snd,
          P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
    (T_rgb.IsTypeB → ∀ c_N c_S c : EdgeColor, c_N ≠ c_S →
      T_rgb.color (outerEdge Q d_out 2) = c_N →
      T_rgb.color (outerEdge Q d_out 3) = c_N →
      T_rgb.color (outerEdge Q d_out 0) = c_S →
      T_rgb.color (outerEdge Q d_out 1) = c_S →
      c ≠ c_N → c ≠ c_S →
        ∃ P : (T'_rgb.colorGraph c).Walk d₀.fst d₀.snd,
          P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
    ¬ (T'_rgb.colorGraph .red).Reachable (M.facePerm d₀).snd (M.facePerm d₀.symm).snd := by
  intro Q d_out T'_rgb
  have hcong : T_rgb.IsCongruent T'_rgb := T_rgb.isCongruent_ecsSet .red S
  have hred_set : T'_rgb.colorSet .red = T_rgb.colorSet .red := T_rgb.ecsSet_colorSet_self .red S
  have hred_graph : T'_rgb.colorGraph .red = T_rgb.colorGraph .red := by
    ext u v
    rw [RGBTiling.colorGraph_adj, RGBTiling.colorGraph_adj]
    refine and_congr_right fun huv ↦ ?_
    have hm_iff : s(u, v) ∈ T'_rgb.colorSet .red ↔ s(u, v) ∈ T_rgb.colorSet .red := by
      rw [hred_set]
    simp only [RGBTiling.mem_colorSet, show s(u, v) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet
      from huv, true_and] at hm_iff
    exact hm_iff
  have hout : ∀ k : Fin 4,
      T'_rgb.color (outerQuadEdge Q d_out k) = T_rgb.color (outerQuadEdge Q d_out k) := fun k ↦
    T_rgb.ecsSet_color_of_not_exists .red S fun ⟨L, hLS, hm⟩ ↦ hS_no_out L hLS k hm
  have hT'0 : T'_rgb ∈ RGBT0 Q d_out .red := by
    rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      at hT0
    intro k hk hc
    rw [hout k] at hc
    exact hT0 hk hc
  have ho_eq : ∀ k : Fin 4,
      T'_rgb.color (outerEdge Q d_out k.1) = T_rgb.color (outerEdge Q d_out k.1) := fun k ↦ by
    have h := hout k
    rwa [outerQuadEdge_def, ← outerEdge_def] at h
  have ho0 : T'_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) =
      T_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) :=
    ho_eq 0
  have ho1 : T'_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 1) =
      T_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 1) :=
    ho_eq 1
  have ho2 : T'_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 2) =
      T_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 2) :=
    ho_eq 2
  have ho3 : T'_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 3) =
      T_rgb.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 3) :=
    ho_eq 3
  have hA_iff : T'_rgb.IsTypeA ↔ T_rgb.IsTypeA := by
    simp only [RGBTiling.isTypeA_iff, ho0, ho1, ho2, ho3]
  have hB_iff : T'_rgb.IsTypeB ↔ T_rgb.IsTypeB := by
    simp only [RGBTiling.isTypeB_iff, ho0, ho1, ho2, ho3]
  have hnonempty : S.Nonempty → T'_rgb ≠ T_rgb ∧
      T'_rgb.colorSet .green ≠ T_rgb.colorSet .green ∧
      T'_rgb.colorSet .blue ≠ T_rgb.colorSet .blue := by
    rintro ⟨L, hLS⟩
    obtain ⟨x, hxL⟩ : ∃ x : NonTEdge (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red),
        L.memEdges x.1 := by
      obtain ⟨x, rfl⟩ := Quot.exists_rep L
      exact ⟨x, (CanalLine.memEdges_iff _ _).mpr ⟨x.2, rfl⟩⟩
    have hcol_x : T'_rgb.color x.1 = EdgeColor.red.otherSwap (T_rgb.color x.1) :=
      T_rgb.ecsSet_color_of_exists .red S ⟨L, hLS, hxL⟩
    have hne_r : T_rgb.color x.1 ≠ .red := fun hc ↦
      x.2.2 ((T_rgb.mem_colorSet .red _).mpr ⟨x.2.1, hc⟩)
    have hne_col : T'_rgb.color x.1 ≠ T_rgb.color x.1 := by
      rw [hcol_x]
      cases hc : T_rgb.color x.1
      · exact (hne_r hc).elim
      · rw [EdgeColor.otherSwap_red_green]; decide
      · rw [EdgeColor.otherSwap_red_blue]; decide
    have hne_T : T'_rgb ≠ T_rgb := fun h ↦ hne_col (congrArg (fun T ↦ T.color x.1) h)
    have hne_gb : T'_rgb.colorSet .green ≠ T_rgb.colorSet .green ∧
        T'_rgb.colorSet .blue ≠ T_rgb.colorSet .blue := by
      cases hc : T_rgb.color x.1
      · exact (hne_r hc).elim
      · have h_blue : T'_rgb.color x.1 = .blue := by
          rw [hcol_x, hc, EdgeColor.otherSwap_red_green]
        constructor
        · intro heq
          have hx_in : x.1 ∈ T_rgb.colorSet .green :=
            (T_rgb.mem_colorSet .green _).mpr ⟨x.2.1, hc⟩
          rw [← heq, RGBTiling.mem_colorSet, h_blue] at hx_in
          cases hx_in.2
        · intro heq
          have hx_in : x.1 ∈ T'_rgb.colorSet .blue :=
            (T'_rgb.mem_colorSet .blue _).mpr ⟨x.2.1, h_blue⟩
          rw [heq, RGBTiling.mem_colorSet, hc] at hx_in
          cases hx_in.2
      · have h_green : T'_rgb.color x.1 = .green := by
          rw [hcol_x, hc, EdgeColor.otherSwap_red_blue]
        constructor
        · intro heq
          have hx_in : x.1 ∈ T'_rgb.colorSet .green :=
            (T'_rgb.mem_colorSet .green _).mpr ⟨x.2.1, h_green⟩
          rw [heq, RGBTiling.mem_colorSet, hc] at hx_in
          cases hx_in.2
        · intro heq
          have hx_in : x.1 ∈ T_rgb.colorSet .blue :=
            (T_rgb.mem_colorSet .blue _).mpr ⟨x.2.1, hc⟩
          rw [← heq, RGBTiling.mem_colorSet, h_green] at hx_in
          cases hx_in.2
    exact ⟨hne_T, hne_gb⟩
  refine ⟨hcong, hred_set, hred_graph, hnonempty, hout, hT'0, hA_iff, hB_iff, ?_, ?_, ?_⟩
  · intro _ c_out h_out c hc
    obtain ⟨P, hP_path, hP_even, hP_ge2, _⟩ := ep_ediamond_typeA_chains hEP d₀ T'_rgb
      ⟨(ho_eq 0).trans (h_out 0), (ho_eq 1).trans (h_out 1),
       (ho_eq 2).trans (h_out 2), (ho_eq 3).trans (h_out 3)⟩ hc
    exact ⟨P, hP_path, hP_even, hP_ge2⟩
  · intro _ c_N c_S c hNS h2 h3 h0 h1 hcN hcS
    obtain ⟨P, hP_path, hP_even, hP_ge2, _⟩ := ep_ediamond_typeB_chain hEP d₀ T'_rgb
      ⟨hNS, (ho_eq 2).trans h2, (ho_eq 3).trans h3,
        (ho_eq 0).trans h0, (ho_eq 1).trans h1⟩ hcN hcS
    exact ⟨P, hP_path, hP_even, hP_ge2⟩
  · rw [hred_graph]
    exact (reachable_ab_and_not_reachable_NS_of_ep hEP d₀ hT0).2

end InteriorCanalRingsAndSkeleton

end Papers.arxiv_2309_09999
