module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.SecondFundamentalV2

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Existence of $\mathcal{RT}_{0r}(Q)$ and $\mathcal{GT}_{2g}(Q)$ (`thm:R0exist`, `ex:BT4bempty`)

Formalizes Lemma `thm:R0exist` (`RGB2_nolineno.tex:657-666`) and Example `ex:BT4bempty`
(`RGB2_nolineno.tex:672-674`) from Section 12 of `arXiv:2309.09999v1`:

* `Papers.«arxiv-2309.09999».rt0r_and_gt2g_nonempty_of_le_ep`: every `4`-semi-MPG `Q` on at most
  `|V₀|` vertices (where `M₀ ∈ eMPGN4`) admits both a perfect R-tiling$^\ast$ in `RT0r Q d_out`
  and a `2g` tiling$^\ast$ in `GT2g Q d_out`.
* `Papers.«arxiv-2309.09999».k4_deleteEdge_bt4b_empty`: on `K₄ - {e}`, `RT0r` and `GT2g` are
  nonempty whereas `BT4b = ∅`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Existence of $\mathcal{RT}_{0r}(Q)$ and $\mathcal{GT}_{2g}(Q)$ (`thm:R0exist`) -/

section R0Exist

variable {V : Type*}

private lemma isMPG_addChord_four [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) {p₁ : G.Dart} (hp₁ : Q.SameFace p₁ d_out)
    (hne : p₁.fst ≠ ((Q.facePerm ^ 2) p₁).fst)
    (hnadj : ¬ G.Adj p₁.fst ((Q.facePerm ^ 2) p₁).fst) :
    let p₂ := (Q.facePerm ^ 2) p₁
    let hface : Q.SameFace p₁ p₂ := ⟨2, rfl⟩
    IsMPG (Q.addChord hface hne hnadj) := by
  intro p₂ hface
  let H := addEdgeGraph G p₁.fst p₂.fst
  let M' := Q.addChord hface hne hnadj
  have h2_H : H.IsVertexConnected 2 := isVertexConnected_two_of_le (le_addEdgeGraph _ _ _) hQ.2.1
  have hper_p₁ : Function.minimalPeriod Q.facePerm p₁ = 4 :=
    (minimalPeriod_facePerm_congr Q hp₁).trans hQ.2.2.1
  have hfix4 : (Q.facePerm ^ 4) p₁ = p₁ := by
    have h := facePerm_pow_minimalPeriod Q p₁; rwa [hper_p₁] at h
  let p₁' := Q.facePerm p₁
  let p₂' := Q.facePerm p₂
  have hstep3 : Q.facePerm p₂' = p₁ := by
    have h4 : (Q.facePerm ^ 4) p₁ = Q.facePerm p₂' := by
      rw [show (4 : ℕ) = 1 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; rfl
    exact h4.symm.trans hfix4
  have hdisj : p₁ ≠ p₂ ∧ p₁ ≠ p₁' ∧ p₁ ≠ p₂' ∧ p₂ ≠ p₁' ∧ p₂ ≠ p₂' ∧ p₁' ≠ p₂' := by
    have hinj : Function.Injective (fun i : Fin 4 ↦ (Q.facePerm ^ i.1) p₁) := fun i j hij ↦
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
        (by rw [hper_p₁]; exact i.2) (by rw [hper_p₁]; exact j.2)
        (by simpa only [Perm.coe_pow] using hij))
    have h02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have h01 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h03 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have h21 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h23 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have h13 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    exact ⟨fun h ↦ h02 (hinj (by simpa [p₂] using h)),
      fun h ↦ h01 (hinj (by simpa [p₁'] using h)),
      fun h ↦ h03 (hinj (by simpa [p₂', p₂, pow_succ', Perm.mul_apply] using h)),
      fun h ↦ h21 (hinj (by simpa [p₂, p₁'] using h)),
      fun h ↦ h23 (hinj (by simpa [p₂', p₂, pow_succ', Perm.mul_apply] using h)),
      fun h ↦ h13 (hinj (by simpa [p₁', p₂', p₂, pow_succ', Perm.mul_apply] using h))⟩
  let e := dartEquivAddEdge G hne hnadj
  have hfp_inl : ∀ d : G.Dart, Q.facePerm d ≠ p₁ → Q.facePerm d ≠ p₂ →
      M'.facePerm (e (Sum.inl d)) = e (Sum.inl (Q.facePerm d)) := by
    intro d h1 h2
    let _ := Classical.decEq G.Dart
    have hrot : M'.rot = e.permCongr (addChordSumRot Q p₁ p₂) := rfl
    have hfp : M'.facePerm = e.permCongr (addChordSumRot Q p₁ p₂ * addEdgeSumSymm G) := by
      rw [PlanarMap.facePerm_def, hrot, ← addEdgeSumSymm_permCongr (G := G) hne hnadj,
        ← Equiv.permCongr_mul]
    rw [hfp, Equiv.permCongr_apply, Equiv.symm_apply_apply, addChordSumFace_inl_of_ne Q h1 h2]
  have hfp_p₁ : M'.facePerm (e (Sum.inl p₁)) = e (Sum.inl p₁') :=
    hfp_inl p₁ hdisj.2.1.symm hdisj.2.2.2.1.symm
  have hfp_p₂ : M'.facePerm (e (Sum.inl p₂)) = e (Sum.inl p₂') :=
    hfp_inl p₂ hdisj.2.2.1.symm hdisj.2.2.2.2.1.symm
  have hfp_p₁' : M'.facePerm (e (Sum.inl p₁')) = e (Sum.inr true) := by
    let _ := Classical.decEq G.Dart
    have hrot : M'.rot = e.permCongr (addChordSumRot Q p₁ p₂) := rfl
    have hfp : M'.facePerm = e.permCongr (addChordSumRot Q p₁ p₂ * addEdgeSumSymm G) := by
      rw [PlanarMap.facePerm_def, hrot, ← addEdgeSumSymm_permCongr (G := G) hne hnadj,
        ← Equiv.permCongr_mul]
    rw [hfp, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_eq_second Q (by rfl)]
  have hfp_p₂' : M'.facePerm (e (Sum.inl p₂')) = e (Sum.inr false) :=
    Q.addChord_facePerm_prev_eq_false hface hne hnadj hstep3
  have h3_false : (M'.facePerm ^ 3) (e (Sum.inr false)) = e (Sum.inr false) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
      Q.addChord_facePerm_false hface hne hnadj, hfp_p₂, hfp_p₂']
  have h3_true : (M'.facePerm ^ 3) (e (Sum.inr true)) = e (Sum.inr true) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
      Q.addChord_facePerm_true hface hne hnadj, hfp_p₁, hfp_p₁']
  have h3_inl : ∀ d : G.Dart, (M'.facePerm ^ 3) (e (Sum.inl d)) = e (Sum.inl d) := by
    intro d
    by_cases hsf : Q.SameFace d p₁
    · obtain ⟨k, hk4, hkd⟩ := (sameFace_iff_exists_lt_minimalPeriod Q p₁ d).mp hsf.symm
      rw [hper_p₁] at hk4
      subst hkd
      rcases k with _ | _ | _ | _ | k
      · simp only [pow_zero, Perm.one_apply]
        calc (M'.facePerm ^ 3) (e (Sum.inl p₁))
          _ = (M'.facePerm ^ 2) (M'.facePerm (e (Sum.inl p₁))) := by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Perm.mul_apply]
          _ = (M'.facePerm ^ 2) (e (Sum.inl p₁')) := by rw [hfp_p₁]
          _ = M'.facePerm (e (Sum.inr true)) := by
              rw [pow_two, Perm.mul_apply, hfp_p₁']
          _ = e (Sum.inl p₁) := Q.addChord_facePerm_true hface hne hnadj
      · change (M'.facePerm ^ 3) (e (Sum.inl p₁')) = e (Sum.inl p₁')
        calc (M'.facePerm ^ 3) (e (Sum.inl p₁'))
          _ = (M'.facePerm ^ 2) (M'.facePerm (e (Sum.inl p₁'))) := by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Perm.mul_apply]
          _ = (M'.facePerm ^ 2) (e (Sum.inr true)) := by rw [hfp_p₁']
          _ = M'.facePerm (e (Sum.inl p₁)) := by
              rw [pow_two, Perm.mul_apply, Q.addChord_facePerm_true hface hne hnadj]
          _ = e (Sum.inl p₁') := hfp_p₁
      · change (M'.facePerm ^ 3) (e (Sum.inl p₂)) = e (Sum.inl p₂)
        calc (M'.facePerm ^ 3) (e (Sum.inl p₂))
          _ = (M'.facePerm ^ 2) (M'.facePerm (e (Sum.inl p₂))) := by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Perm.mul_apply]
          _ = (M'.facePerm ^ 2) (e (Sum.inl p₂')) := by rw [hfp_p₂]
          _ = M'.facePerm (e (Sum.inr false)) := by
              rw [pow_two, Perm.mul_apply, hfp_p₂']
          _ = e (Sum.inl p₂) := Q.addChord_facePerm_false hface hne hnadj
      · change (M'.facePerm ^ 3) (e (Sum.inl p₂')) = e (Sum.inl p₂')
        calc (M'.facePerm ^ 3) (e (Sum.inl p₂'))
          _ = (M'.facePerm ^ 2) (M'.facePerm (e (Sum.inl p₂'))) := by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Perm.mul_apply]
          _ = (M'.facePerm ^ 2) (e (Sum.inr false)) := by rw [hfp_p₂']
          _ = M'.facePerm (e (Sum.inl p₂)) := by
              rw [pow_two, Perm.mul_apply, Q.addChord_facePerm_false hface hne hnadj]
          _ = e (Sum.inl p₂') := hfp_p₂
      · omega
    · have hnot_out : ¬ Q.SameFace d d_out := fun h ↦ hsf (h.trans hp₁.symm)
      rw [Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hsf 3]
      have hfix := facePerm_pow_minimalPeriod Q d
      rw [hQ.2.2.2 d hnot_out] at hfix
      rw [hfix]
  refine ⟨hQ.1, h2_H, fun d' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective d'
  have hpow3 : (M'.facePerm ^ 3) (e x) = e x := by
    rcases x with d | (_ | _)
    · exact h3_inl d
    · exact h3_false
    · exact h3_true
  have hper3 : Function.IsPeriodicPt M'.facePerm 3 (e x) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    exact hpow3
  have hle3 : Function.minimalPeriod M'.facePerm (e x) ≤ 3 := hper3.minimalPeriod_le (by decide)
  have hge3 : 3 ≤ Function.minimalPeriod M'.facePerm (e x) :=
    three_le_minimalPeriod_facePerm h2_H M' (e x)
  exact le_antisymm hle3 hge3

/-- **Lemma `thm:R0exist` (`RGB2_nolineno.tex:657-666`)**: for any `4`-semi-MPG `(Q, d_out)` with
`|V| ≤ |V₀|` (where `M₀` is an extremum non-`4`-colorable MPG), both $\mathcal{RT}_{0r}(Q)$ and
$\mathcal{GT}_{2g}(Q)$ are nonempty. -/
theorem rt0r_and_gt2g_nonempty_of_le_ep [Finite V] {V₀ : Type*} {G₀ : SimpleGraph V₀}
    {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀) {G : SimpleGraph V}
    {Q : PlanarMap G} {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (hle : Nat.card V ≤ Nat.card V₀) :
    (RT0r Q d_out).Nonempty ∧ (GT2g Q d_out).Nonempty := by
  let _ := Fintype.ofFinite V
  classical
  have hcard4 : 4 ≤ Nat.card V := by
    have hinj : Function.Injective (fun i : Fin 4 ↦ ((Q.facePerm ^ i.1) d_out).fst) := by
      obtain ⟨m, _, hper, _, hc_inj, _, _⟩ := Q.exists_faceCycle_enum hQ.2.1 d_out
      have hm : m = 4 := by
        have hle_m : Function.minimalPeriod Q.facePerm d_out ≤ m := by
          have hp : Function.IsPeriodicPt Q.facePerm m d_out := by
            rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hper
          exact hp.minimalPeriod_le (by omega)
        have h4_le : m ≤ 4 := by
          by_contra hlt
          have hi : ((Q.facePerm ^ 4) d_out).fst = ((Q.facePerm ^ 0) d_out).fst := by
            have h4 : (Q.facePerm ^ 4) d_out = d_out := by
              have h := facePerm_pow_minimalPeriod Q d_out; rwa [hQ.2.2.1] at h
            rw [h4, pow_zero, Perm.one_apply]
          have hEq := hc_inj (a₁ := ⟨4, by omega⟩) (a₂ := ⟨0, by omega⟩) hi
          have h40 := congrArg Fin.val hEq; simp at h40
        rw [hQ.2.2.1] at hle_m; omega
      subst hm
      intro i j hij; exact hc_inj hij
    have h := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card] at h
  have hne3 : (Q.facePerm ^ 3) d_out ≠ d_out := fun h3 ↦ by
    have hp : Function.IsPeriodicPt Q.facePerm 3 d_out := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact h3
    have := hp.minimalPeriod_le (by decide)
    rw [hQ.2.2.1] at this; omega
  have hdistinct : ∀ i j : Fin 4, i ≠ j →
      ((Q.facePerm ^ i.1) d_out).fst ≠ ((Q.facePerm ^ j.1) d_out).fst := by
    intro i j hij heq
    have hsf : Q.SameFace ((Q.facePerm ^ i.1) d_out) ((Q.facePerm ^ j.1) d_out) :=
      (SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩).trans ⟨j.1, by rw [zpow_natCast]⟩
    have hdeq := Q.eq_of_sameFace_of_fst_eq hQ.2.1 hsf heq
    exact hij (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
      (by rw [hQ.2.2.1]; exact i.2) (by rw [hQ.2.2.1]; exact j.2)
      (by simpa only [Perm.coe_pow] using hdeq)))
  have hchoice : ∃ (k₀ : Fin 4) (p₁ : G.Dart), p₁ = (Q.facePerm ^ k₀.1) d_out ∧
      (k₀ = 0 ∨ k₀ = 1) ∧ p₁.fst ≠ ((Q.facePerm ^ 2) p₁).fst ∧
      ¬ G.Adj p₁.fst ((Q.facePerm ^ 2) p₁).fst := by
    by_cases h02 : G.Adj d_out.fst ((Q.facePerm ^ 2) d_out).fst
    · refine ⟨1, Q.facePerm d_out, by simp, Or.inr rfl, ?_, ?_⟩
      · have h3 : (Q.facePerm ^ 2) (Q.facePerm d_out) = (Q.facePerm ^ 3) d_out := by
          rw [← Perm.mul_apply, ← pow_succ]
        rw [h3]
        exact hdistinct 1 3 (by decide)
      · have h3 : (Q.facePerm ^ 2) (Q.facePerm d_out) = (Q.facePerm ^ 3) d_out := by
          rw [← Perm.mul_apply, ← pow_succ]
        rw [h3]
        exact Q.not_adj_of_face_quad hQ.2.1 hne3 h02
    · exact ⟨0, d_out, rfl, Or.inl rfl, hdistinct 0 2 (by decide), h02⟩
  obtain ⟨k₀, p₁, hp₁_def, hk₀, hne, hnadj⟩ := hchoice
  have hp₁_sf : Q.SameFace p₁ d_out := by
    rw [hp₁_def]; exact SameCycle.symm ⟨k₀.1, by rw [zpow_natCast]⟩
  let p₂ := (Q.facePerm ^ 2) p₁
  have hface : Q.SameFace p₁ p₂ := ⟨2, rfl⟩
  let H := addEdgeGraph G p₁.fst p₂.fst
  let M' := Q.addChord hface hne hnadj
  have hM' : IsMPG M' := isMPG_addChord_four hQ hp₁_sf hne hnadj
  by_cases hcol : H.Colorable 4
  · obtain ⟨C₀⟩ := hcol
    obtain ⟨C_H, hCp₁, hCp₂⟩ :=
      exists_klein_recolor_two C₀ (C₀.valid (addEdgeGraph_adj_of_ne G hne)) .red
    let C : G.Coloring (Fin 4) := C_H.comap (Hom.ofLE (le_addEdgeGraph G p₁.fst p₂.fst))
    let T_rgb := hQ.rgbTilingOfColoringFour C
    have hf4_p : (Q.facePerm ^ 4) p₁ = p₁ := by
      have h := facePerm_pow_minimalPeriod Q p₁
      rwa [(minimalPeriod_facePerm_congr Q hp₁_sf).trans hQ.2.2.1] at h
    let p₁' := Q.facePerm p₁
    let p₂' := Q.facePerm p₂
    have hkp₁ : fin4EquivKlein (C p₁.fst) = 0 := hCp₁ _ rfl
    have hkp₂ : fin4EquivKlein (C p₂.fst) = EdgeColor.red.toKlein := hCp₂ _ rfl
    have h_other : ∀ v : V, G.Adj p₁.fst v → G.Adj p₂.fst v →
        T_rgb.color s(p₁.fst, v) ≠ .red ∧ T_rgb.color s(p₂.fst, v) ≠ .red ∧
        (T_rgb.color s(p₁.fst, v) = .green ↔ T_rgb.color s(p₂.fst, v) ≠ .green) := by
      intro v h1v h2v
      have hv0 : fin4EquivKlein (C v) ≠ 0 := fun h ↦
        (C_H.valid (le_addEdgeGraph G p₁.fst p₂.fst h1v))
          (fin4EquivKlein.injective (h.trans hkp₁.symm)).symm
      have hvR : fin4EquivKlein (C v) ≠ EdgeColor.red.toKlein := fun h ↦
        (C_H.valid (le_addEdgeGraph G p₁.fst p₂.fst h2v))
          (fin4EquivKlein.injective (h.trans hkp₂.symm)).symm
      have hk1 : (T_rgb.color s(p₁.fst, v)).toKlein = fin4EquivKlein (C v) := by
        rw [hQ.rgbTilingOfColoringFour_toKlein C h1v, hkp₁, sub_zero]
      have hk2 : (T_rgb.color s(p₂.fst, v)).toKlein =
          fin4EquivKlein (C v) + EdgeColor.red.toKlein := by
        rw [hQ.rgbTilingOfColoringFour_toKlein C h2v, hkp₂, klein_sub_comm, sub_eq_add_neg,
          klein_neg_self, add_comm]
      have hc1_ne : T_rgb.color s(p₁.fst, v) ≠ .red := fun h ↦
        hvR (hk1.symm.trans (by rw [h]))
      have hc2_ne : T_rgb.color s(p₂.fst, v) ≠ .red := fun h ↦ by
        rw [h] at hk2
        have h0 := congrArg (· + EdgeColor.red.toKlein) hk2
        rw [add_assoc, klein_add_self_zero, add_zero] at h0
        exact hv0 h0.symm
      refine ⟨hc1_ne, hc2_ne, ?_⟩
      cases hc1 : T_rgb.color s(p₁.fst, v) <;> cases hc2 : T_rgb.color s(p₂.fst, v)
      · exact (hc1_ne hc1).elim
      · exact (hc1_ne hc1).elim
      · exact (hc1_ne hc1).elim
      · exact (hc2_ne hc2).elim
      · have hsub : EdgeColor.green.toKlein + EdgeColor.red.toKlein = EdgeColor.blue.toKlein := by
          rw [add_comm]; exact klein_add_colors.1
        rw [← hk1, hc1, hsub] at hk2
        exact absurd (EdgeColor.toKlein_injective (hk2.symm.trans (by rw [hc2]))) (by decide)
      · exact ⟨(fun _ h ↦ by cases h), (fun _ ↦ rfl)⟩
      · exact (hc2_ne hc2).elim
      · exact ⟨(fun h _ ↦ by cases h), (fun hn ↦ absurd rfl hn)⟩
      · have hsub : EdgeColor.blue.toKlein + EdgeColor.red.toKlein = EdgeColor.green.toKlein :=
          klein_add_colors.2.2
        rw [← hk1, hc1, hsub] at hk2
        exact absurd (EdgeColor.toKlein_injective (hk2.symm.trans (by rw [hc2]))) (by decide)
    have h_p₁_p₁' : G.Adj p₁.fst p₁'.fst := by
      have hadj := p₁.adj
      rwa [← Q.facePerm_fst p₁] at hadj
    have h_p₁'_p₂ : G.Adj p₂.fst p₁'.fst := by
      have hadj := p₁'.adj.symm
      have hf : p₁'.snd = p₂.fst := by
        change (Q.facePerm p₁).snd = ((Q.facePerm ^ 2) p₁).fst
        rw [pow_two, Perm.mul_apply, Q.facePerm_fst]
      rwa [hf] at hadj
    have h_p₂_p₂' : G.Adj p₂.fst p₂'.fst := by
      have hadj := p₂.adj
      rwa [← Q.facePerm_fst p₂] at hadj
    have hp₂'_snd : p₂'.snd = p₁.fst := by
      have h23 : Q.facePerm ((Q.facePerm ^ 2) p₁) = (Q.facePerm ^ 3) p₁ := by
        rw [← Perm.mul_apply, ← pow_succ']
      have h34 : Q.facePerm ((Q.facePerm ^ 3) p₁) = (Q.facePerm ^ 4) p₁ := by
        rw [← Perm.mul_apply, ← pow_succ']
      rw [← Q.facePerm_fst p₂']
      change (Q.facePerm (Q.facePerm ((Q.facePerm ^ 2) p₁))).fst = p₁.fst
      rw [h23, h34, hf4_p]
    have h_p₂'_p₁ : G.Adj p₁.fst p₂'.fst := by
      have hadj := p₂'.adj.symm
      rwa [hp₂'_snd] at hadj
    have ho1 := h_other p₁'.fst h_p₁_p₁' h_p₁'_p₂
    have ho2 := h_other p₂'.fst h_p₂'_p₁ h_p₂_p₂'
    have hedge_shift : ∀ i : Fin 4, outerQuadEdge Q d_out (i + k₀) =
        s(((Q.facePerm ^ i.1) p₁).fst, ((Q.facePerm ^ i.1) p₁).snd) := fun i ↦ by
      rw [outerQuadEdge_def, hp₁_def]
      have hpow_mod : ∀ m : ℕ, (Q.facePerm ^ m) d_out = (Q.facePerm ^ (m % 4)) d_out := fun m ↦ by
        have hper : Function.minimalPeriod Q.facePerm d_out = 4 := hQ.2.2.1
        simpa only [Perm.coe_pow, hper] using
          (Function.iterate_mod_minimalPeriod_eq (f := Q.facePerm) (x := d_out) (n := m)).symm
      have hL := hpow_mod (i + k₀).1
      have hR : (Q.facePerm ^ i.1) ((Q.facePerm ^ k₀.1) d_out) =
          (Q.facePerm ^ ((i.1 + k₀.1) % 4)) d_out := by
        rw [← Perm.mul_apply, ← pow_add, hpow_mod]
      rw [hL, hR, Fin.val_add, Nat.mod_mod]
    have e0 : outerQuadEdge Q d_out (0 + k₀) = s(p₁.fst, p₁'.fst) := by
      rw [hedge_shift 0]
      change s(((Q.facePerm ^ 0) p₁).fst, ((Q.facePerm ^ 0) p₁).snd) = _
      rw [pow_zero, Perm.one_apply, ← Q.facePerm_fst p₁]
    have e1 : outerQuadEdge Q d_out (1 + k₀) = s(p₂.fst, p₁'.fst) := by
      rw [hedge_shift 1]
      change s(((Q.facePerm ^ 1) p₁).fst, ((Q.facePerm ^ 1) p₁).snd) = _
      rw [pow_one]
      change s(p₁'.fst, p₁'.snd) = s(p₂.fst, p₁'.fst)
      have hf : p₁'.snd = p₂.fst := by
        change (Q.facePerm p₁).snd = ((Q.facePerm ^ 2) p₁).fst
        rw [pow_two, Perm.mul_apply, Q.facePerm_fst]
      rw [hf, Sym2.eq_swap]
    have e2 : outerQuadEdge Q d_out (2 + k₀) = s(p₂.fst, p₂'.fst) := by
      rw [hedge_shift 2]
      change s(p₂.fst, p₂.snd) = _
      rw [← Q.facePerm_fst p₂]
    have e3 : outerQuadEdge Q d_out (3 + k₀) = s(p₁.fst, p₂'.fst) := by
      rw [hedge_shift 3]
      change s(((Q.facePerm ^ 3) p₁).fst, ((Q.facePerm ^ 3) p₁).snd) = _
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply]
      change s(p₂'.fst, p₂'.snd) = s(p₁.fst, p₂'.fst)
      rw [hp₂'_snd, Sym2.eq_swap]
    refine ⟨⟨T_rgb.colorSet .red, mem_rt0r_iff.mpr
        ⟨hQ.isRTilingStar_colorSet T_rgb .red, fun k hk ↦ ?_⟩⟩,
      ⟨T_rgb.colorSet .green, mem_gt2g_iff.mpr
        ⟨hQ.isRTilingStar_colorSet T_rgb .green, ?_⟩⟩⟩
    · set k' := k - k₀
      have hk' : k = k' + k₀ := (sub_add_cancel k k₀).symm
      rw [hk'] at hk
      have hc := ((RGBTiling.mem_colorSet T_rgb .red _).mp hk).2
      rcases k' with ⟨_ | _ | _ | _ | m, hm⟩
      · rw [show (⟨0, hm⟩ : Fin 4) = 0 from rfl, e0] at hc; exact ho1.1 hc
      · rw [show (⟨1, hm⟩ : Fin 4) = 1 from rfl, e1] at hc; exact ho1.2.1 hc
      · rw [show (⟨2, hm⟩ : Fin 4) = 2 from rfl, e2] at hc; exact ho2.2.1 hc
      · rw [show (⟨3, hm⟩ : Fin 4) = 3 from rfl, e3] at hc; exact ho2.1 hc
      · omega
    · have hsum : (Finset.univ.filter fun k : Fin 4 ↦
          outerQuadEdge Q d_out k ∈ T_rgb.colorSet .green).card =
          ∑ k : Fin 4, if outerQuadEdge Q d_out k ∈ T_rgb.colorSet .green then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hsum]
      let fshift : Fin 4 ≃ Fin 4 := Equiv.addRight k₀
      rw [← Equiv.sum_comp fshift, Fin.sum_univ_four]
      simp only [fshift, Equiv.coe_addRight, e0, e1, e2, e3, RGBTiling.mem_colorSet]
      have ha1 : G.Adj p₁.fst p₁'.fst := h_p₁_p₁'
      have ha2 : G.Adj p₂.fst p₁'.fst := h_p₁'_p₂
      have ha3 : G.Adj p₂.fst p₂'.fst := h_p₂_p₂'
      have ha4 : G.Adj p₁.fst p₂'.fst := h_p₂'_p₁
      by_cases hg1 : T_rgb.color s(p₁.fst, p₁'.fst) = .green <;>
        by_cases hg2 : T_rgb.color s(p₁.fst, p₂'.fst) = .green
      · have hb1 : T_rgb.color s(p₂.fst, p₁'.fst) ≠ .green := (ho1.2.2).mp hg1
        have hb2 : T_rgb.color s(p₂.fst, p₂'.fst) ≠ .green := (ho2.2.2).mp hg2
        simp [ha1, ha2, ha3, ha4, hg1, hg2, hb1, hb2]
      · have hb1 : T_rgb.color s(p₂.fst, p₁'.fst) ≠ .green := (ho1.2.2).mp hg1
        have hb2 : T_rgb.color s(p₂.fst, p₂'.fst) = .green := by
          by_contra hn; exact hg2 ((ho2.2.2).mpr hn)
        simp [ha1, ha2, ha3, ha4, hg1, hg2, hb1, hb2]
      · have hb1 : T_rgb.color s(p₂.fst, p₁'.fst) = .green := by
          by_contra hn; exact hg1 ((ho1.2.2).mpr hn)
        have hb2 : T_rgb.color s(p₂.fst, p₂'.fst) ≠ .green := (ho2.2.2).mp hg2
        simp [ha1, ha2, ha3, ha4, hg1, hg2, hb1, hb2]
      · have hb1 : T_rgb.color s(p₂.fst, p₁'.fst) = .green := by
          by_contra hn; exact hg1 ((ho1.2.2).mpr hn)
        have hb2 : T_rgb.color s(p₂.fst, p₂'.fst) = .green := by
          by_contra hn; exact hg2 ((ho2.2.2).mpr hn)
        simp [ha1, ha2, ha3, ha4, hg1, hg2, hb1, hb2]
  · have hEP' : IsExtremumNon4ColorableMPG M' := by
      have heq : Nat.card V = Nat.card V₀ := by
        by_contra hlt
        exact hcol (hEP₀.colorable_four_of_lt M' hM' (by omega))
      refine ⟨hM', hcol, fun n K MK hMK hlt ↦ ?_⟩
      rw [heq] at hlt
      exact hEP₀.colorable_four_of_lt MK hMK (by simpa [Nat.card_fin] using hlt)
    let d_new : H.Dart := dartEquivAddEdge G hne hnadj (Sum.inr false)
    let h3' := isVertexConnected_three_of_isMPG hM' hcard4
    let h2_del' := isVertexConnected_two_deleteEdge_of_three h3' d_new.fst d_new.snd
    let Q' := deleteEdge hM'.2.1 M' d_new h2_del'
    let d_out' := deleteEdgeOuterDart hM' d_new
    obtain ⟨⟨⟨T_r, hTr_mem⟩, hGN_ne, _, _, _⟩, _, _, _⟩ := second_fundamental_v2 hEP' d_new
    obtain ⟨T_g, hTg_mem⟩ := hGN_ne
    have hHdel_eq : H.deleteEdges {s(d_new.fst, d_new.snd)} = G := by
      ext x y
      rw [deleteEdges_adj, Set.mem_singleton_iff, addEdgeGraph_adj]
      change (G.Adj x y ∨ (x ≠ y ∧ ((x = p₁.fst ∧ y = p₂.fst) ∨ (x = p₂.fst ∧ y = p₁.fst)))) ∧
        s(x, y) ≠ s(p₁.fst, p₂.fst) ↔ G.Adj x y
      simp only [ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy | ⟨_, heq⟩, hne'⟩
        · exact hxy
        · exact (hne' heq).elim
      · intro hxy
        refine ⟨Or.inl hxy, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj hxy
        · exact hnadj hxy.symm
    have hQ_inner : ∀ T : Set (Sym2 V), IsRTilingStar Q' d_out' T → IsRTilingStar Q d_out T := by
      intro T hT
      rw [isRTilingStar_iff] at hT ⊢
      obtain ⟨hR', hbip'⟩ := hT
      have hbip : (edgeSubgraph G T).Colorable 2 := by rwa [← hHdel_eq]
      refine ⟨⟨fun e he ↦ hHdel_eq ▸ hR'.subset_edgeSet he, fun d hnot_out ↦ ?_⟩, hbip⟩
      have hd_not_p₁ : ¬ Q.SameFace d p₁ := fun h ↦ hnot_out (h.trans hp₁_sf)
      let e := dartEquivAddEdge G hne hnadj
      let d_H : H.Dart := e (Sum.inl d)
      have hd_ne_new : d_H ≠ d_new ∧ d_H ≠ d_new.symm := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h' := e.injective h; cases h'
        · have hs : d_new.symm = e (Sum.inr true) := rfl
          rw [hs] at h
          have h' := e.injective h
          cases h'
      let d_Q' : (H.deleteEdges {s(d_new.fst, d_new.snd)}).Dart :=
        dartLiftDeleteEdge d_new d_H hd_ne_new.1 hd_ne_new.2
      have hd_Q'_inc : dartInclDeleteEdge d_new d_Q' = d_H :=
        dartInclDeleteEdge_dartLiftDeleteEdge d_new d_H hd_ne_new.1 hd_ne_new.2
      have hnot_sf_new : ¬ M'.SameFace d_H d_new ∧ ¬ M'.SameFace d_H d_new.symm := by
        have hstep_f : M'.facePerm (e (Sum.inr false)) = e (Sum.inl p₂) :=
          Q.addChord_facePerm_false hface hne hnadj
        have hstep_t : M'.facePerm (e (Sum.inr true)) = e (Sum.inl p₁) :=
          Q.addChord_facePerm_true hface hne hnadj
        have hnot_inl : ∀ k : ℕ, (M'.facePerm ^ k) d_H = e (Sum.inl ((Q.facePerm ^ k) d)) :=
          fun k ↦ Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ k
        refine ⟨fun hsf ↦ ?_, fun hsf ↦ ?_⟩
        · obtain ⟨k, hk⟩ := hsf.exists_nat_pow_eq
          rw [hnot_inl k] at hk
          have h1 := congrArg M'.facePerm hk
          rw [show M'.facePerm d_new = e (Sum.inl p₂) from hstep_f] at h1
          have h2 : M'.facePerm (e (Sum.inl ((Q.facePerm ^ k) d))) =
              e (Sum.inl ((Q.facePerm ^ (k + 1)) d)) := by
            rw [← hnot_inl k, ← Perm.mul_apply, ← pow_succ', hnot_inl (k + 1)]
          rw [h2] at h1
          have h3 := Sum.inl.inj (e.injective h1)
          exact hd_not_p₁ (SameCycle.trans ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h3]⟩
            hface.symm)
        · obtain ⟨k, hk⟩ := hsf.exists_nat_pow_eq
          rw [hnot_inl k] at hk
          have h1 := congrArg M'.facePerm hk
          have ht : d_new.symm = e (Sum.inr true) := by rfl
          rw [ht, hstep_t] at h1
          have h2 : M'.facePerm (e (Sum.inl ((Q.facePerm ^ k) d))) =
              e (Sum.inl ((Q.facePerm ^ (k + 1)) d)) := by
            rw [← hnot_inl k, ← Perm.mul_apply, ← pow_succ', hnot_inl (k + 1)]
          rw [h2] at h1
          have h3 := Sum.inl.inj (e.injective h1)
          exact hd_not_p₁ ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h3]⟩
      have hQ'_not_out : ¬ Q'.SameFace d_Q' d_out' := by
        intro hsf
        obtain ⟨k, hk4, hkd⟩ := (sameFace_iff_exists_lt_minimalPeriod Q' d_out' d_Q').mp hsf.symm
        rw [(isSemiMPG_deleteEdge hM' hcard4 d_new).1.2.2.1] at hk4
        have hinc : dartInclDeleteEdge d_new ((Q'.facePerm ^ k) d_out') = d_H := by
          rw [hkd, hd_Q'_inc]
        obtain ⟨hi0, hi1, hi2, hi3⟩ := deleteEdge_step0 hM' hcard4 d_new
        rcases k with _ | _ | _ | _ | k
        · simp only [pow_zero, Perm.one_apply] at hinc; rw [hi0] at hinc
          exact hnot_sf_new.2 (hinc ▸ M'.sameFace_symm ⟨1, by rw [zpow_one]⟩)
        · change dartInclDeleteEdge d_new (Q'.facePerm d_out') = d_H at hinc; rw [hi1] at hinc
          exact hnot_sf_new.2 (hinc ▸ M'.sameFace_symm ⟨2, rfl⟩)
        · change dartInclDeleteEdge d_new ((Q'.facePerm ^ 2) d_out') = d_H at hinc
          rw [hi2] at hinc
          exact hnot_sf_new.1 (hinc ▸ M'.sameFace_symm ⟨1, by rw [zpow_one]⟩)
        · change dartInclDeleteEdge d_new ((Q'.facePerm ^ 3) d_out') = d_H at hinc
          rw [hi3] at hinc
          exact hnot_sf_new.1 (hinc ▸ M'.sameFace_symm ⟨2, rfl⟩)
        · omega
      have huniq := hR'.inner_unique d_Q' hQ'_not_out
      have hpow_Q' : ∀ k : ℕ,
          s(((Q'.facePerm ^ k) d_Q').fst, ((Q'.facePerm ^ k) d_Q').snd) =
            s(((Q.facePerm ^ k) d).fst, ((Q.facePerm ^ k) d).snd) := fun k ↦ by
        have h1 : ∀ j : ℕ, dartInclDeleteEdge d_new ((Q'.facePerm ^ j) d_Q') =
            (M'.facePerm ^ j) d_H := by
          intro j
          induction j with
          | zero => rw [pow_zero, Perm.one_apply, pow_zero, Perm.one_apply, hd_Q'_inc]
          | succ j ih =>
            rw [pow_succ', Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_ne]
            · rw [ih, ← Perm.mul_apply, ← pow_succ']
            · rw [ih, Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ j,
                show M'.facePerm (e (Sum.inl ((Q.facePerm ^ j) d))) =
                  e (Sum.inl ((Q.facePerm ^ (j + 1)) d)) from by
                  have := Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ (j + 1)
                  rwa [pow_succ', Perm.mul_apply,
                    Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ j] at this]
              intro heq; have h' := e.injective heq; cases h'
            · rw [ih, Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ j,
                show M'.facePerm (e (Sum.inl ((Q.facePerm ^ j) d))) =
                  e (Sum.inl ((Q.facePerm ^ (j + 1)) d)) from by
                  have := Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ (j + 1)
                  rwa [pow_succ', Perm.mul_apply,
                    Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ j] at this]
              intro heq
              have h' : Sum.inl ((Q.facePerm ^ (j + 1)) d) = Sum.inr true :=
                e.injective (by simpa [d_new, e] using heq)
              cases h'
        have hk := h1 k
        rw [Q.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hd_not_p₁ k] at hk
        rw [← dartInclDeleteEdge_fst d_new ((Q'.facePerm ^ k) d_Q'),
          ← dartInclDeleteEdge_snd d_new ((Q'.facePerm ^ k) d_Q'), hk]; rfl
      have h0 := hpow_Q' 0; simp only [pow_zero, Perm.one_apply] at h0
      have h1 := hpow_Q' 1; simp only [pow_one] at h1
      have h2 := hpow_Q' 2
      rwa [h0, h1, h2] at huniq
    have houter_shift :
        ∀ i : Fin 4, outerQuadEdge Q' d_out' i = outerQuadEdge Q d_out (i + k₀) := by
      have hq' := deleteEdge_outerQuadEdge_eq hM' hcard4 d_new
      have hf4_p : (Q.facePerm ^ 4) p₁ = p₁ := by
        have h := facePerm_pow_minimalPeriod Q p₁
        rwa [(minimalPeriod_facePerm_congr Q hp₁_sf).trans hQ.2.2.1] at h
      have hS' : (M'.facePerm d_new.symm).snd = (Q.facePerm p₁).fst := by
        have ht : d_new.symm = dartEquivAddEdge G hne hnadj (Sum.inr true) := rfl
        rw [ht, Q.addChord_facePerm_true hface hne hnadj]
        change p₁.snd = (Q.facePerm p₁).fst
        exact (Q.facePerm_fst p₁).symm
      have hN' : (M'.facePerm d_new).snd = (Q.facePerm p₂).fst := by
        change (M'.facePerm (dartEquivAddEdge G hne hnadj (Sum.inr false))).snd = _
        rw [Q.addChord_facePerm_false hface hne hnadj]
        change p₂.snd = (Q.facePerm p₂).fst
        exact (Q.facePerm_fst p₂).symm
      have hedge_shift : ∀ i : Fin 4, outerQuadEdge Q d_out (i + k₀) =
          s(((Q.facePerm ^ i.1) p₁).fst, ((Q.facePerm ^ i.1) p₁).snd) := fun i ↦ by
        rw [outerQuadEdge_def, hp₁_def]
        have hpow_mod : ∀ m : ℕ, (Q.facePerm ^ m) d_out = (Q.facePerm ^ (m % 4)) d_out := fun m ↦ by
          have hper : Function.minimalPeriod Q.facePerm d_out = 4 := hQ.2.2.1
          simpa only [Perm.coe_pow, hper] using
            (Function.iterate_mod_minimalPeriod_eq (f := Q.facePerm) (x := d_out) (n := m)).symm
        have hL := hpow_mod (i + k₀).1
        have hR : (Q.facePerm ^ i.1) ((Q.facePerm ^ k₀.1) d_out) =
            (Q.facePerm ^ ((i.1 + k₀.1) % 4)) d_out := by
          rw [← Perm.mul_apply, ← pow_add, hpow_mod]
        rw [hL, hR, Fin.val_add, Nat.mod_mod]
      intro i
      rcases i with ⟨_ | _ | _ | _ | i, hi⟩
      · rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, hq'.1, hS', hedge_shift 0]
        change s(d_new.fst, (Q.facePerm p₁).fst) =
          s(((Q.facePerm ^ 0) p₁).fst, ((Q.facePerm ^ 0) p₁).snd)
        have hf0 : d_new.fst = p₁.fst := rfl
        rw [hf0, pow_zero, Perm.one_apply, ← Q.facePerm_fst p₁]
      · rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, hq'.2.1, hS', hedge_shift 1]
        change s((Q.facePerm p₁).fst, d_new.snd) =
          s(((Q.facePerm ^ 1) p₁).fst, ((Q.facePerm ^ 1) p₁).snd)
        have hf : (Q.facePerm p₁).snd = d_new.snd := by
          change (Q.facePerm p₁).snd = ((Q.facePerm ^ 2) p₁).fst
          rw [pow_two, Perm.mul_apply, Q.facePerm_fst]
        rw [pow_one, hf]
      · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, hq'.2.2.1, hN', hedge_shift 2]
        change s(d_new.snd, (Q.facePerm p₂).fst) = s(p₂.fst, p₂.snd)
        have hd_snd : d_new.snd = p₂.fst := rfl
        rw [hd_snd, ← Q.facePerm_fst p₂]
      · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, hq'.2.2.2, hN', hedge_shift 3]
        change s((Q.facePerm p₂).fst, d_new.fst) =
          s(((Q.facePerm ^ 3) p₁).fst, ((Q.facePerm ^ 3) p₁).snd)
        have hp3 : Q.facePerm p₂ = (Q.facePerm ^ 3) p₁ := by
          dsimp only [p₂]; rw [← Perm.mul_apply, ← pow_succ']
        have hs : ((Q.facePerm ^ 3) p₁).snd = d_new.fst := by
          have h := Q.facePerm_fst ((Q.facePerm ^ 3) p₁)
          rw [← Perm.mul_apply, ← pow_succ', hf4_p] at h
          exact h.symm
        rw [hp3, ← hs]
      · omega
    refine ⟨⟨T_r, mem_rt0r_iff.mpr ⟨hQ_inner T_r (mem_rt0r_iff.mp hTr_mem).1, fun k ↦ ?_⟩⟩,
      ⟨T_g, mem_gt2g_iff.mpr ?_⟩⟩
    · rw [← sub_add_cancel k k₀, ← houter_shift (k - k₀)]
      exact (mem_rt0r_iff.mp hTr_mem).2 (k - k₀)
    · rw [mem_gt2gDir_iff] at hTg_mem
      refine ⟨hQ_inner T_g hTg_mem.1, ?_⟩
      let fshift : Fin 4 ≃ Fin 4 := Equiv.addRight k₀
      have hsum_dir : (∑ i : Fin 4, if PairDir.north.memIndex i then (1 : ℕ) else 0) = 2 := by
        decide
      rw [Finset.card_filter, ← Equiv.sum_comp fshift]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_dir
      by_cases hi : PairDir.north.memIndex i
      · have h1 : outerQuadEdge Q d_out (fshift i) ∈ T_g := by
          change outerQuadEdge Q d_out (i + k₀) ∈ T_g
          rw [← houter_shift i]
          exact (hTg_mem.2 i).mpr hi
        rw [ite_eq_left h1, ite_eq_left hi]
      · have h1 : outerQuadEdge Q d_out (fshift i) ∉ T_g := by
          change outerQuadEdge Q d_out (i + k₀) ∉ T_g
          rw [← houter_shift i]
          exact fun hm ↦ hi ((hTg_mem.2 i).mp hm)
        rw [ite_eq_right h1, ite_eq_right hi]

end R0Exist

/-! ### 2. Empty $\mathcal{BT}_{4b}(K_4 - \{e\})$ Example (`ex:BT4bempty`) -/

section BT4bEmpty

private lemma isMPG_of_completeGraph_fin4 (M : PlanarMap (completeGraph (Fin 4))) : IsMPG M := by
  classical
  have h2 : (completeGraph (Fin 4)).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by rw [Fintype.card_fin]; decide, fun v ↦ ?_⟩
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ?_⟩
    · by_cases hxy : x = y
      · subst hxy; exact .refl _
      · exact Adj.reachable
          (show ((completeGraph (Fin 4)).induce _).Adj x y from Subtype.coe_ne_coe.mpr hxy)
    · obtain ⟨u, hu⟩ : ∃ u : Fin 4, u ≠ v := by fin_cases v <;> [exact ⟨1, by decide⟩;
        exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      exact ⟨⟨u, hu⟩⟩
  have heu := euler_formula M (h2.connected (by decide))
  have hE : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← (completeGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hF : TauCeti.orbitCount M.facePerm = 4 := by
    rw [Nat.card_fin] at heu; rw [hE] at heu; omega
  have hD0 : Fintype.card (completeGraph (Fin 4)).Dart = 12 := by decide
  refine ⟨by rw [Nat.card_fin]; decide, h2, fun d₀ ↦ ?_⟩
  let _ : Finite (completeGraph (Fin 4)).Dart := M.finite_dart
  let instFintypeDart : Fintype (completeGraph (Fin 4)).Dart := Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid M.facePerm))
    (s := (Finset.univ : Finset (completeGraph (Fin 4)).Dart))
    (t := (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))))
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ d : (completeGraph (Fin 4)).Dart,
      (Finset.univ.filter fun x : (completeGraph (Fin 4)).Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = ⟦d⟧).card =
        Function.minimalPeriod M.facePerm d := by
    intro d
    set m := Function.minimalPeriod M.facePerm d
    have hinj : Function.Injective (fun i : Fin m ↦ (M.facePerm ^ i.1) d) := fun i j hij ↦
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij))
    have himg : Finset.univ.image (fun i : Fin m ↦ (M.facePerm ^ i.1) d) =
        Finset.univ.filter fun x : (completeGraph (Fin 4)).Dart ↦
          Quotient.mk (SameCycle.setoid M.facePerm) x = ⟦d⟧ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Quotient.eq]
      constructor
      · rintro ⟨i, rfl⟩; exact M.sameFace_symm ⟨i.1, by rw [zpow_natCast]⟩
      · intro hsc
        obtain ⟨k, hk, hkx⟩ := (sameFace_iff_exists_lt_minimalPeriod M d x).mp hsc.symm
        exact ⟨⟨k, hk⟩, hkx⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hq0_ge3 : 3 ≤ Function.minimalPeriod M.facePerm d₀ := three_le_minimalPeriod_facePerm h2 M d₀
  have hge3 : ∀ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))).erase ⟦d₀⟧,
      3 ≤ (Finset.univ.filter fun x : (completeGraph (Fin 4)).Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = q).card := by
    intro q _
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    rw [hfib d]
    exact three_le_minimalPeriod_facePerm h2 M d
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun q : Quotient (SameCycle.setoid M.facePerm) ↦
      (Finset.univ.filter fun x : (completeGraph (Fin 4)).Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = q).card)
    (Finset.mem_univ (⟦d₀⟧ : Quotient (SameCycle.setoid M.facePerm)))
  have hsum_erase : 9 ≤ ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))).erase
      ⟦d₀⟧, (Finset.univ.filter fun x : (completeGraph (Fin 4)).Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) x = q).card := by
    have hcard_er : ((Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))).erase
        ⟦d₀⟧).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card] at hF; omega
    calc 9 = ∑ _ ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))).erase ⟦d₀⟧,
          (3 : ℕ) := by rw [Finset.sum_const, hcard_er]; decide
      _ ≤ _ := Finset.sum_le_sum hge3
  have hD : (Finset.univ : Finset (completeGraph (Fin 4)).Dart).card = 12 := by
    rw [Finset.card_univ]; convert hD0
  rw [hD, ← hsplit, hfib d₀] at hsum
  omega

/-- **Example `ex:BT4bempty` (`RGB2_nolineno.tex:672-674`)**: on $Q := K_4 - \{01\}$, both
$\mathcal{RT}_{0r}(Q)$ and $\mathcal{GT}_{2g}(Q)$ are nonempty,
whereas $\mathcal{BT}_{4b}(Q) = \emptyset$. -/
theorem k4_deleteEdge_bt4b_empty :
    ∃ (M : PlanarMap (completeGraph (Fin 4))) (hM : IsMPG M) (d₀ : (completeGraph (Fin 4)).Dart),
      let h3 := isVertexConnected_three_of_isMPG hM (by rw [Nat.card_fin])
      let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
      let Q := deleteEdge hM.2.1 M d₀ h2_del
      let d_out := deleteEdgeOuterDart hM d₀
      (RT0r Q d_out).Nonempty ∧ (GT2g Q d_out).Nonempty ∧ BT4b Q d_out = ∅ := by
  classical
  obtain ⟨M⟩ := SimpleGraph.exists_planarMap_completeGraph_fin4
  have hM : IsMPG M := isMPG_of_completeGraph_fin4 M
  let d₀ : (completeGraph (Fin 4)).Dart := ⟨(0, 1), by decide⟩
  have hcard4 : 4 ≤ Nat.card (Fin 4) := by rw [Nat.card_fin]
  let h3 := isVertexConnected_three_of_isMPG hM hcard4
  let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
  let Q := deleteEdge hM.2.1 M d₀ h2_del
  let d_out := deleteEdgeOuterDart hM d₀
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  let N := (M.facePerm d₀).snd
  let S := (M.facePerm d₀.symm).snd
  have h0_ne_1 : d₀.fst ≠ d₀.snd := d₀.adj.ne
  have hN_ne_0 : N ≠ d₀.fst := (ediamond_outer_adjs hM d₀).2.2.2.2.ne
  have hN_ne_1 : N ≠ d₀.snd := (ediamond_outer_adjs hM d₀).2.2.2.1.ne'
  have hS_ne_0 : S ≠ d₀.fst := (ediamond_outer_adjs hM d₀).2.1.ne'
  have hS_ne_1 : S ≠ d₀.snd := (ediamond_outer_adjs hM d₀).2.2.1.ne
  have hNS_ne : N ≠ S := fun heq ↦ by
    have h1 : S = ((Q.facePerm ^ 1) d_out).fst := by
      rw [pow_one]; exact ((isSemiMPG_deleteEdge hM hcard4 d₀).2.1).symm
    have h3' : N = ((Q.facePerm ^ 3) d_out).fst :=
      ((isSemiMPG_deleteEdge hM hcard4 d₀).2.2.2).symm
    have hsf : Q.SameFace ((Q.facePerm ^ 1) d_out) ((Q.facePerm ^ 3) d_out) :=
      (Q.sameFace_symm ⟨1, by rw [zpow_one, pow_one]⟩).trans
        ⟨((3 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hdeq := Q.eq_of_sameFace_of_fst_eq h2_del hsf (h1.symm.trans (heq.symm.trans h3'))
    have h1m : (1 : ℕ) ∈ Set.Iio (Function.minimalPeriod Q.facePerm d_out) := by
      rw [hQ.2.2.1]; decide
    have h3m : (3 : ℕ) ∈ Set.Iio (Function.minimalPeriod Q.facePerm d_out) := by
      rw [hQ.2.2.1]; decide
    have hinj := (Function.iterate_injOn_Iio_minimalPeriod (f := Q.facePerm) (x := d_out))
      h1m h3m (by simpa only [Perm.coe_pow] using hdeq)
    omega
  have hQ_NS : ((completeGraph (Fin 4)).deleteEdges {s(d₀.fst, d₀.snd)}).Adj N S := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hNS_ne, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hN_ne_0 h1
    · exact hN_ne_1 h1
  let φ₀ : Fin 4 → ZMod 2 × ZMod 2 := fun v ↦
    if v = d₀.fst then 0
    else if v = d₀.snd then EdgeColor.red.toKlein
    else if v = S then EdgeColor.green.toKlein
    else EdgeColor.blue.toKlein
  have hφ₀_inj : Function.Injective φ₀ := by
    intro u v huv
    have h0 : d₀.fst = 0 := rfl
    have h1 : d₀.snd = 1 := rfl
    dsimp only [φ₀] at huv
    rw [h0, h1] at huv
    have hne : ∀ c₁ c₂ : EdgeColor, c₁ ≠ c₂ → c₁.toKlein ≠ c₂.toKlein :=
      fun _ _ h heq ↦ h (EdgeColor.toKlein_injective heq)
    have h0r : (0 : ZMod 2 × ZMod 2) ≠ EdgeColor.red.toKlein :=
      (EdgeColor.toKlein_ne_zero .red).symm
    have h0g : (0 : ZMod 2 × ZMod 2) ≠ EdgeColor.green.toKlein :=
      (EdgeColor.toKlein_ne_zero .green).symm
    have h0b : (0 : ZMod 2 × ZMod 2) ≠ EdgeColor.blue.toKlein :=
      (EdgeColor.toKlein_ne_zero .blue).symm
    have hrg := hne .red .green (by decide)
    have hrb := hne .red .blue (by decide)
    have hgb := hne .green .blue (by decide)
    have hS23 : S = 2 ∨ S = 3 := by
      have hS0 := hS_ne_0
      have hS1 := hS_ne_1
      revert hS0 hS1
      exact (by decide : ∀ s : Fin 4, s ≠ 0 → s ≠ 1 → s = 2 ∨ s = 3) S
    rcases hS23 with hS2 | hS2 <;> rw [hS2] at huv <;>
      fin_cases u <;> fin_cases v <;> simp_all
  let C₀ : (completeGraph (Fin 4) |>.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ₀ v)) fun {u v} huv heq ↦
      huv.ne (hφ₀_inj (fin4EquivKlein.symm.injective heq))
  let T₀ := hQ.rgbTilingOfColoringFour C₀
  have hQ_aS : ((completeGraph (Fin 4)).deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.fst S :=
    deleteEdge_adj_of_ne d₀ (ediamond_outer_adjs hM d₀).2.1
      (ne_edge_of_adj_third (ediamond_outer_adjs hM d₀).2.1
        (ediamond_outer_adjs hM d₀).2.2.1.symm).1
  have hQ_Sb : ((completeGraph (Fin 4)).deleteEdges {s(d₀.fst, d₀.snd)}).Adj S d₀.snd :=
    deleteEdge_adj_of_ne d₀ (ediamond_outer_adjs hM d₀).2.2.1
      (ne_edge_of_adj_third (ediamond_outer_adjs hM d₀).2.1
        (ediamond_outer_adjs hM d₀).2.2.1.symm).2
  have hQ_bN : ((completeGraph (Fin 4)).deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.snd N :=
    deleteEdge_adj_of_ne d₀ (ediamond_outer_adjs hM d₀).2.2.2.1 (by
      rw [Sym2.eq_swap]
      exact (ne_edge_of_adj_third (ediamond_outer_adjs hM d₀).2.2.2.2.symm
        (ediamond_outer_adjs hM d₀).2.2.2.1).2)
  have hQ_Na : ((completeGraph (Fin 4)).deleteEdges {s(d₀.fst, d₀.snd)}).Adj N d₀.fst :=
    deleteEdge_adj_of_ne d₀ (ediamond_outer_adjs hM d₀).2.2.2.2 (by
      rw [Sym2.eq_swap]
      exact (ne_edge_of_adj_third (ediamond_outer_adjs hM d₀).2.2.2.2.symm
        (ediamond_outer_adjs hM d₀).2.2.2.1).1)
  have hφ_a : fin4EquivKlein (C₀ d₀.fst) = 0 := by
    change fin4EquivKlein (fin4EquivKlein.symm (φ₀ d₀.fst)) = _
    rw [Equiv.apply_symm_apply]; dsimp only [φ₀]; simp
  have hφ_b : fin4EquivKlein (C₀ d₀.snd) = EdgeColor.red.toKlein := by
    change fin4EquivKlein (fin4EquivKlein.symm (φ₀ d₀.snd)) = _
    rw [Equiv.apply_symm_apply]; dsimp only [φ₀]; simp [h0_ne_1.symm]
  have hφ_S : fin4EquivKlein (C₀ S) = EdgeColor.green.toKlein := by
    change fin4EquivKlein (fin4EquivKlein.symm (φ₀ S)) = _
    rw [Equiv.apply_symm_apply]; dsimp only [φ₀]; simp [hS_ne_0, hS_ne_1]
  have hφ_N : fin4EquivKlein (C₀ N) = EdgeColor.blue.toKlein := by
    change fin4EquivKlein (fin4EquivKlein.symm (φ₀ N)) = _
    rw [Equiv.apply_symm_apply]; dsimp only [φ₀]; simp [hN_ne_0, hN_ne_1, hNS_ne]
  have hc0 : T₀.color (outerQuadEdge Q d_out 0) = .green := by
    rw [hquad.1]; apply EdgeColor.toKlein_injective
    rw [hQ.rgbTilingOfColoringFour_toKlein C₀ hQ_aS, hφ_S, hφ_a, sub_zero]
  have hc1 : T₀.color (outerQuadEdge Q d_out 1) = .blue := by
    rw [hquad.2.1]; apply EdgeColor.toKlein_injective
    rw [hQ.rgbTilingOfColoringFour_toKlein C₀ hQ_Sb, hφ_b, hφ_S, sub_eq_add_neg,
      klein_neg_self, klein_add_colors.1]
  have hc2 : T₀.color (outerQuadEdge Q d_out 2) = .green := by
    rw [hquad.2.2.1]; apply EdgeColor.toKlein_injective
    rw [hQ.rgbTilingOfColoringFour_toKlein C₀ hQ_bN, hφ_N, hφ_b, sub_eq_add_neg,
      klein_neg_self, klein_add_colors.2.2]
  have hc3 : T₀.color (outerQuadEdge Q d_out 3) = .blue := by
    rw [hquad.2.2.2]; apply EdgeColor.toKlein_injective
    rw [hQ.rgbTilingOfColoringFour_toKlein C₀ hQ_Na, hφ_a, hφ_N, zero_sub, klein_neg_self]
  refine ⟨M, hM, d₀, ⟨T₀.colorSet .red, mem_rt0r_iff.mpr
      ⟨hQ.isRTilingStar_colorSet T₀ .red, fun k hk ↦ ?_⟩⟩,
    ⟨T₀.colorSet .green, mem_gt2g_iff.mpr
      ⟨hQ.isRTilingStar_colorSet T₀ .green, ?_⟩⟩, ?_⟩
  · have hc := ((RGBTiling.mem_colorSet T₀ .red _).mp hk).2
    rcases k with ⟨_ | _ | _ | _ | k, hk'⟩
    · rw [show (⟨0, hk'⟩ : Fin 4) = 0 from rfl, hc0] at hc; cases hc
    · rw [show (⟨1, hk'⟩ : Fin 4) = 1 from rfl, hc1] at hc; cases hc
    · rw [show (⟨2, hk'⟩ : Fin 4) = 2 from rfl, hc2] at hc; cases hc
    · rw [show (⟨3, hk'⟩ : Fin 4) = 3 from rfl, hc3] at hc; cases hc
    · omega
  · have huniv : Finset.univ.filter (fun k : Fin 4 ↦
        outerQuadEdge Q d_out k ∈ T₀.colorSet .green) = {0, 2} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RGBTiling.mem_colorSet,
        Finset.mem_insert, Finset.mem_singleton]
      rcases k with ⟨_ | _ | _ | _ | k, hk'⟩
      · rw [show (⟨0, hk'⟩ : Fin 4) = 0 from rfl]
        refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨?_, hc0⟩⟩
        rw [hquad.1]; exact hQ_aS
      · rw [show (⟨1, hk'⟩ : Fin 4) = 1 from rfl]
        refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rw [hc1] at hc; cases hc
      · rw [show (⟨2, hk'⟩ : Fin 4) = 2 from rfl]
        refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨?_, hc2⟩⟩
        rw [hquad.2.2.1]; exact hQ_bN
      · rw [show (⟨3, hk'⟩ : Fin 4) = 3 from rfl]
        refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rw [hc3] at hc; cases hc
      · omega
    rw [huniv]; decide
  · rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨T_b, hTb⟩
    obtain ⟨T_rgb, hT4, _⟩ := (mem_bt4b_iff_exists_rgbT4 hQ T_b).mp hTb
    rw [mem_rgbT4_iff, outerQuadColorCount_def] at hT4
    have hall := Finset.eq_univ_of_card _ (hT4.trans (Fintype.card_fin 4).symm)
    have h0b : T_rgb.color (outerQuadEdge Q d_out 0) = .blue := by
      have hm := Finset.mem_univ (0 : Fin 4)
      rw [← hall, Finset.mem_filter] at hm
      exact hm.2
    have h3b : T_rgb.color (outerQuadEdge Q d_out 3) = .blue := by
      have hm := Finset.mem_univ (3 : Fin 4)
      rw [← hall, Finset.mem_filter] at hm
      exact hm.2
    obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
    have hS_eq : φ S - φ d₀.fst = EdgeColor.blue.toKlein := by
      rw [hφ hQ_aS, ← hquad.1, h0b]
    have hN_eq : φ N - φ d₀.fst = EdgeColor.blue.toKlein := by
      have h := hφ hQ_Na
      rw [← hquad.2.2.2, h3b, klein_sub_comm] at h
      exact h
    have hNS0 : φ S - φ N = 0 := by
      calc φ S - φ N = (φ S - φ d₀.fst) - (φ N - φ d₀.fst) := by abel
        _ = 0 := by rw [hS_eq, hN_eq, sub_self]
    rw [hφ hQ_NS] at hNS0
    exact (EdgeColor.toKlein_ne_zero _) hNS0

end BT4bEmpty

end Papers.arxiv_2309_09999
