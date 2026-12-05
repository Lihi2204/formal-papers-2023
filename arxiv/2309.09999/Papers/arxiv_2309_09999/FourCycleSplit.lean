module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.ExtremumMPG

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import Papers.arxiv_2309_09999.CycleSeparation
import Papers.arxiv_2309_09999.FourCyclePre

/-!
# Combinatorial `4`-Cycle Jordan Split (`arXiv:2309.09999v1`)

Internal helper module splitting `EP` along a chordless `4`-cycle `a-b-c-d-a` into two strictly
smaller `2`-connected `4`-semi-MPGs (`FourCycleSplitMaps`), supporting
`Papers.«arxiv-2309.09999».FourCycles`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section FourCycleSplit

variable {V : Type*}

private lemma single_edge_sum {G : SimpleGraph V}
    [Fintype G.Dart] {u w : V} (huw : G.Adj u w) (v : V)
    [dF : DecidablePred (fun x : G.Dart ↦ x.fst = v)]
    [DecidableEq V] (g : G.Dart → ZMod 2)
    (hg1 : ∀ d : G.Dart, s(d.fst, d.snd) = s(u, w) → g d = 1)
    (hg0 : ∀ d : G.Dart, s(d.fst, d.snd) ≠ s(u, w) → g d = 0) :
    (@Finset.sum G.Dart (ZMod 2) _
      (@Finset.filter G.Dart (fun x : G.Dart ↦ x.fst = v) dF Finset.univ) g) =
    (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  classical
  have hfeq : @Finset.filter G.Dart (fun x : G.Dart ↦ x.fst = v) dF Finset.univ =
      Finset.univ.filter (fun x : G.Dart ↦ x.fst = v) := by
    congr 1
  rw [hfeq]
  have hne : u ≠ w := huw.ne
  by_cases hvu : v = u
  · subst hvu
    have hfilt : (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d : G.Dart ↦ s(d.fst, d.snd) = s(v, w)) = {⟨(v, w), huw⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨_, hs2⟩ | ⟨hs1, _⟩
        · exact Dart.ext _ _ (Prod.ext hf hs2)
        · exact (hne (hf.symm.trans hs1)).elim
      · rintro rfl; exact ⟨rfl, rfl⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v))
      (fun d : G.Dart ↦ s(d.fst, d.snd) = s(v, w)) g
    have h1 : (∑ d ∈ (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d : G.Dart ↦ s(d.fst, d.snd) = s(v, w)), g d) = 1 := by
      rw [hfilt, Finset.sum_singleton]; exact hg1 _ rfl
    have h0 : (∑ d ∈ (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d : G.Dart ↦ ¬ s(d.fst, d.snd) = s(v, w)), g d) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      exact hg0 d hd.2
    rw [← hsplit, h1, h0, add_zero]
    simp [hne]
  · by_cases hvw : v = w
    · subst hvw
      have hfilt : (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d : G.Dart ↦ s(d.fst, d.snd) = s(u, v)) = {⟨(v, u), huw.symm⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hf, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨hs1, _⟩ | ⟨_, hs2⟩
          · exact (hvu (hf.symm.trans hs1)).elim
          · exact Dart.ext _ _ (Prod.ext hf hs2)
        · rintro rfl; exact ⟨rfl, Sym2.eq_swap⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v))
        (fun d : G.Dart ↦ s(d.fst, d.snd) = s(u, v)) g
      have h1 : (∑ d ∈ (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d : G.Dart ↦ s(d.fst, d.snd) = s(u, v)), g d) = 1 := by
        rw [hfilt, Finset.sum_singleton]; exact hg1 _ Sym2.eq_swap
      have h0 : (∑ d ∈ (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d : G.Dart ↦ ¬ s(d.fst, d.snd) = s(u, v)), g d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Finset.mem_filter] at hd
        exact hg0 d hd.2
      rw [← hsplit, h1, h0, add_zero]
      simp [hvu]
    · rw [Finset.sum_eq_zero]
      · simp [hvu, hvw]
      · intro d hd
        rw [Finset.mem_filter] at hd
        have hnot : s(d.fst, d.snd) ≠ s(u, w) := fun hs ↦ by
          rcases Sym2.eq_iff.mp hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
          · exact hvu (hd.2.symm.trans hs1)
          · exact hvw (hd.2.symm.trans hs1)
        exact hg0 d hnot


private lemma preSide_dartEulerChar_le_two [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2} {a b c d : V}
    (S : FourCyclePreSide M R a b c d)
    [Fintype (G.induce S.V_side).Dart] :
    TauCeti.dartEulerChar S.rot (G.induce S.V_side).dartSymmPerm ≤ 2 := by
  let G₁ := G.induce S.V_side
  let H := Subgroup.closure ({S.rot, G₁.dartSymmPerm} : Set (Perm G₁.Dart))
  have hrot_mem : S.rot ∈ H := Subgroup.subset_closure (by simp)
  have hsymm_mem : G₁.dartSymmPerm ∈ H := Subgroup.subset_closure (by simp)
  let _ : Nontrivial S.V_side := ⟨⟨S.d_ab.fst, S.d_ab.snd, S.d_ab.fst_ne_snd⟩⟩
  have hconn : G₁.Connected := S.conn2.connected (by decide)
  have hpre : MulAction.IsPretransitive H G₁.Dart := by
    have hreach_fst : ∀ {u v : S.V_side} (q : G₁.Walk u v) (dx dy : G₁.Dart),
        dx.fst = u → dy.fst = v → ∃ g : H, g • dx = dy := by
      intro u v q
      induction q with
      | @nil u_nil =>
        intro dx dy hx hy
        obtain ⟨k, hk⟩ := S.sameCycle_of_fst_eq dx dy (hx.trans hy.symm)
        exact ⟨⟨S.rot ^ k, zpow_mem hrot_mem k⟩, hk⟩
      | @cons u₁ w _ hstep _ ih =>
        intro dx dy hx hy
        let d_step : G₁.Dart := ⟨(u₁, w), hstep⟩
        obtain ⟨k, hk⟩ := S.sameCycle_of_fst_eq dx d_step hx
        let g₁ : H := ⟨S.rot ^ k, zpow_mem hrot_mem k⟩
        let g₂ : H := ⟨G₁.dartSymmPerm, hsymm_mem⟩
        obtain ⟨g₃, hg₃⟩ := ih d_step.symm dy rfl hy
        refine ⟨g₃ * g₂ * g₁, ?_⟩
        rw [mul_smul, mul_smul]
        change g₃ • (G₁.dartSymmPerm ((S.rot ^ k) dx)) = dy
        rw [hk]; exact hg₃
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨wlk⟩ := hconn.preconnected x.fst y.fst
    exact hreach_fst wlk x y rfl rfl
  have hle := TauCeti.dartEulerChar_le_two_mul_orbits S.rot G₁.dartSymmPerm
  have h1 : Nat.card (MulAction.orbitRel.Quotient H G₁.Dart) = 1 := by
    let _ : Nonempty (MulAction.orbitRel.Quotient H G₁.Dart) := ⟨Quotient.mk _ S.d_ab⟩
    let _ : Subsingleton (MulAction.orbitRel.Quotient H G₁.Dart) :=
      ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ x =>
        induction q₂ using Quotient.inductionOn with | _ y =>
        exact Quotient.sound (hpre.exists_smul_eq y x)⟩
    exact Nat.card_unique
  rw [h1] at hle; norm_num at hle; exact hle

/-- Pair of smaller `4`-semi-MPGs obtained by splitting along a separating `4`-cycle `a-b-c-d`. -/
structure FourCycleSplitMaps [Finite V] (G : SimpleGraph V) (a b c d : V) where
  /-- First side vertex set (including `{a, b, c, d}`). -/
  V₁ : Set V
  /-- Second side vertex set (including `{a, b, c, d}`). -/
  V₂ : Set V
  /-- Planar map structure on the first side `G.induce V₁`. -/
  M₁ : PlanarMap (G.induce V₁)
  /-- Planar map structure on the second side `G.induce V₂`. -/
  M₂ : PlanarMap (G.induce V₂)
  conn₁ : (G.induce V₁).IsVertexConnected 2
  conn₂ : (G.induce V₂).IsVertexConnected 2
  ha₁ : a ∈ V₁
  hb₁ : b ∈ V₁
  hc₁ : c ∈ V₁
  hd₁ : d ∈ V₁
  ha₂ : a ∈ V₂
  hb₂ : b ∈ V₂
  hc₂ : c ∈ V₂
  hd₂ : d ∈ V₂
  /-- Outer boundary dart `a → b` of `M₁`. -/
  d₁ : (G.induce V₁).Dart
  /-- Outer boundary dart `a → d` of `M₂`. -/
  d₂ : (G.induce V₂).Dart
  d₁_fst : d₁.fst = ⟨a, ha₁⟩
  d₁_snd : d₁.snd = ⟨b, hb₁⟩
  fp₁_1 : (M₁.facePerm d₁).fst = ⟨b, hb₁⟩
  fp₁_2 : ((M₁.facePerm ^ 2) d₁).fst = ⟨c, hc₁⟩
  fp₁_3 : ((M₁.facePerm ^ 3) d₁).fst = ⟨d, hd₁⟩
  semi₁ : IsSemiMPG M₁ d₁ 4
  d₂_fst : d₂.fst = ⟨a, ha₂⟩
  d₂_snd : d₂.snd = ⟨d, hd₂⟩
  fp₂_1 : (M₂.facePerm d₂).fst = ⟨d, hd₂⟩
  fp₂_2 : ((M₂.facePerm ^ 2) d₂).fst = ⟨c, hc₂⟩
  fp₂_3 : ((M₂.facePerm ^ 3) d₂).fst = ⟨b, hb₂⟩
  semi₂ : IsSemiMPG M₂ d₂ 4
  hunion : V₁ ∪ V₂ = Set.univ
  hinter : V₁ ∩ V₂ = {a, b, c, d}
  hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)
  hlt₁ : Nat.card V₁ < Nat.card V
  hlt₂ : Nat.card V₂ < Nat.card V

private lemma preSide_isSemiMPG [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2} {a b c d : V}
    (had_ne : a ≠ d) (S : FourCyclePreSide M R a b c d)
    [Fintype (G.induce S.V_side).Dart]
    (heul : TauCeti.dartEulerChar S.rot (G.induce S.V_side).dartSymmPerm = 2) :
    ∃ (M_S : PlanarMap (G.induce S.V_side)),
      M_S.facePerm = S.facePerm ∧ IsSemiMPG M_S S.d_ab 4 := by
  let G₁ := G.induce S.V_side
  let M_S : PlanarMap G₁ := PlanarMap.ofDartEulerChar S.rot S.rot_fst S.sameCycle_of_fst_eq heul
  have hfp_eq : M_S.facePerm = S.facePerm := S.facePerm_eq.symm
  have hcard3 : 3 ≤ Nat.card S.V_side := by
    let _ := Fintype.ofFinite V
    let _ := Fintype.ofFinite S.V_side
    rw [Nat.card_eq_fintype_card]; exact ((isVertexConnected_two_iff_card G₁).mp S.conn2).1
  have hmin4 : Function.minimalPeriod M_S.facePerm S.d_ab = 4 := by
    rw [hfp_eq]
    have hpow4 : (S.facePerm ^ 4) S.d_ab = S.d_ab := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', Perm.mul_apply,
        show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Perm.mul_apply, pow_two, Perm.mul_apply,
        S.fp1, S.fp2, S.fp3, S.fp4]
    have hper4 : Function.IsPeriodicPt S.facePerm 4 S.d_ab := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hpow4
    have hle4 := hper4.minimalPeriod_le (by decide)
    have hge3 : 3 ≤ Function.minimalPeriod S.facePerm S.d_ab := by
      rw [← hfp_eq]; exact three_le_minimalPeriod_facePerm S.conn2 M_S S.d_ab
    have hne3 : Function.minimalPeriod S.facePerm S.d_ab ≠ 3 := fun h3 ↦ by
      have hfix := Function.iterate_minimalPeriod (f := S.facePerm) (x := S.d_ab)
      rw [h3, ← Perm.coe_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Perm.mul_apply, pow_two,
        Perm.mul_apply, S.fp1, S.fp2, S.fp3] at hfix
      exact (had_ne (S.d_ab_fst.symm.trans ((congrArg (fun x : G₁.Dart ↦ x.fst.1) hfix.symm).trans
        S.d_da_fst))).elim
    omega
  have hinner3 : ∀ u : G₁.Dart, ¬ M_S.SameFace u S.d_ab →
      Function.minimalPeriod M_S.facePerm u = 3 := by
    intro u hnot; rw [hfp_eq]
    have hpow3 : (S.facePerm ^ 3) u = u := S.inner_pow3 u (by rwa [← hfp_eq])
    have hper3 : Function.IsPeriodicPt S.facePerm 3 u := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hpow3
    have hle3 := hper3.minimalPeriod_le (by decide)
    have hge3 : 3 ≤ Function.minimalPeriod S.facePerm u := by
      rw [← hfp_eq]; exact three_le_minimalPeriod_facePerm S.conn2 M_S u
    omega
  exact ⟨M_S, hfp_eq, hcard3, S.conn2, hmin4, hinner3⟩

lemma build_four_cycle_sides [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M)
    {a b c d : V} (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) :
    Nonempty (FourCycleSplitMaps G a b c d) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  have hM := hEP.isMPG; have h2 := hM.2.1
  let c₁ : Sym2 V → ZMod 2 := fun e ↦ if e = s(a, b) then 1 else 0
  let c₂ : Sym2 V → ZMod 2 := fun e ↦ if e = s(b, c) then 1 else 0
  let c₃ : Sym2 V → ZMod 2 := fun e ↦ if e = s(c, d) then 1 else 0
  let c₄ : Sym2 V → ZMod 2 := fun e ↦ if e = s(d, a) then 1 else 0
  let cQ : Sym2 V → ZMod 2 := fun e ↦ c₁ e + c₂ e + c₃ e + c₄ e
  have hp_ne : s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(c, d) ∧ s(a, b) ≠ s(d, a) ∧
      s(b, c) ≠ s(c, d) ∧ s(b, c) ≠ s(d, a) ∧ s(c, d) ≠ s(d, a) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab_ne h1
      · exact hac_ne h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac_ne h1
      · exact had_ne h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2'⟩
      · exact had_ne h1
      · exact hbd_ne h2'
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc_ne h1
      · exact hbd_ne h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, _⟩
      · exact hbd_ne h1
      · exact hab_ne h1.symm
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hcd_ne h1
      · exact hac_ne h1.symm
  have hcQ_iff : ∀ e : Sym2 V,
      cQ e = 1 ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a) := fun e ↦ by
    dsimp only [cQ, c₁, c₂, c₃, c₄]
    by_cases e1 : e = s(a, b)
    · rw [e1]
      simp only [hp_ne.1, hp_ne.2.1, hp_ne.2.2.1, ↓reduceIte, true_or, iff_true]
      decide
    · by_cases e2 : e = s(b, c)
      · rw [e2]
        simp only [hp_ne.1.symm, hp_ne.2.2.2.1, hp_ne.2.2.2.2.1, ↓reduceIte,
          true_or, or_true, iff_true]
        decide
      · by_cases e3 : e = s(c, d)
        · rw [e3]
          simp only [hp_ne.2.1.symm, hp_ne.2.2.2.1.symm, hp_ne.2.2.2.2.2, ↓reduceIte,
            true_or, or_true, iff_true]
          decide
        · by_cases e4 : e = s(d, a)
          · rw [e4]
            simp only [hp_ne.2.2.1.symm, hp_ne.2.2.2.2.1.symm, hp_ne.2.2.2.2.2.symm,
              ↓reduceIte, or_true, iff_true]
            decide
          · simp only [e1, e2, e3, e4, ↓reduceIte, or_self, iff_false]
            decide
  have hcQ_vert : ∀ v : V, ∀ _ : DecidableEq V,
      (∑ x ∈ Finset.univ.filter (fun u : G.Dart ↦ u.fst = v), cQ s(x.fst, x.snd)) = 0 := by
    intro v _
    simp only [cQ, Finset.sum_add_distrib]
    have h1 := single_edge_sum hab v (fun x ↦ c₁ s(x.fst, x.snd))
      (fun _ h ↦ by dsimp only [c₁]; split_ifs; rfl)
      (fun _ h ↦ by dsimp only [c₁]; split_ifs <;> first | rfl | contradiction)
    have h2' := single_edge_sum hbc v (fun x ↦ c₂ s(x.fst, x.snd))
      (fun _ h ↦ by dsimp only [c₂]; split_ifs; rfl)
      (fun _ h ↦ by dsimp only [c₂]; split_ifs <;> first | rfl | contradiction)
    have h3 := single_edge_sum hcd v (fun x ↦ c₃ s(x.fst, x.snd))
      (fun _ h ↦ by dsimp only [c₃]; split_ifs; rfl)
      (fun _ h ↦ by dsimp only [c₃]; split_ifs <;> first | rfl | contradiction)
    have h4 := single_edge_sum hda v (fun x ↦ c₄ s(x.fst, x.snd))
      (fun _ h ↦ by dsimp only [c₄]; split_ifs; rfl)
      (fun _ h ↦ by dsimp only [c₄]; split_ifs <;> first | rfl | contradiction)
    rw [h1, h2', h3, h4]
    have hsum2 : ∀ x y z w : ZMod 2, (x + y) + (y + z) + (z + w) + (w + x) = 0 := fun x y z w ↦ by
      calc (x + y) + (y + z) + (z + w) + (w + x)
        _ = (x + x) + (y + y) + (z + z) + (w + w) := by ring
        _ = 0 := by simp [CharTwo.add_self_eq_zero]
    exact hsum2 _ _ _ _
  let d_ab : G.Dart := ⟨(a, b), hab⟩; let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  let d_bc : G.Dart := ⟨(b, c), hbc⟩; let d_cb : G.Dart := ⟨(c, b), hbc.symm⟩
  let d_cd : G.Dart := ⟨(c, d), hcd⟩; let d_dc : G.Dart := ⟨(d, c), hcd.symm⟩
  let d_da : G.Dart := ⟨(d, a), hda⟩; let d_ad : G.Dart := ⟨(a, d), hda.symm⟩
  obtain ⟨R_raw, hR_raw, _, _⟩ :=
    cycle_face_bipartition h2 M cQ (fun v decV ↦ hcQ_vert v decV)
      ⟨d_ab, (hcQ_iff _).mpr (Or.inl rfl)⟩
  have hflip_iff : ∀ u : G.Dart, (R_raw (Quotient.mk _ u.symm) ≠ R_raw (Quotient.mk _ u)) ↔
      (s(u.fst, u.snd) = s(a, b) ∨ s(u.fst, u.snd) = s(b, c) ∨
       s(u.fst, u.snd) = s(c, d) ∨ s(u.fst, u.snd) = s(d, a)) := fun u ↦ by
    rw [← hR_raw u, hcQ_iff]
  have hcorner : ∀ (x y : G.Dart), x.fst = y.fst →
      (R_raw (Quotient.mk _ x.symm) ≠ R_raw (Quotient.mk _ x)) →
      (R_raw (Quotient.mk _ y.symm) ≠ R_raw (Quotient.mk _ y)) →
      (∀ z : G.Dart, z.fst = x.fst →
        (R_raw (Quotient.mk _ z.symm) ≠ R_raw (Quotient.mk _ z)) → z = x ∨ z = y) →
      x ≠ y → R_raw (Quotient.mk _ x) ≠ R_raw (Quotient.mk _ y) := by
    intro x y hxy hxf hyf hall hne_xy
    have hflip : ∀ u : G.Dart, u.fst = x.fst →
        (R_raw (Quotient.mk _ (M.rot u)) ≠ R_raw (Quotient.mk _ u) ↔ u = x ∨ u = y) := by
      intro u hu
      have hfr : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot u) = Quotient.mk _ u.symm :=
        Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
      rw [hfr]
      refine ⟨fun hne ↦ hall u hu hne, fun hxyu ↦ ?_⟩
      rcases hxyu with rfl | rfl <;> assumption
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq x y hxy).exists_nat_pow_eq
    have hn_pos : 0 < n := by
      by_contra h0; have hn0 : n = 0 := by omega
      rw [hn0, pow_zero, Perm.one_apply] at hn; exact hne_xy hn
    let S : Set ℕ := {k : ℕ | 0 < k ∧ (M.rot ^ k) x = y}
    have hSne : S.Nonempty := ⟨n, hn_pos, hn⟩
    let k := Nat.find hSne; have hk_spec : 0 < k ∧ (M.rot ^ k) x = y := Nat.find_spec hSne
    have hk_arc : ∀ j, 1 ≤ j → j ≤ k →
        R_raw (Quotient.mk _ ((M.rot ^ j) x)) = R_raw (Quotient.mk _ x.symm) := by
      intro j hj1 hjk
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0; rw [pow_one]
          exact congrArg R_raw (Quotient.sound (SameCycle.symm ⟨1, by
            rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩))
        · have hj_lt : j < k := by omega
          have hne_x : (M.rot ^ j) x ≠ x := fun heq ↦ by
            have hrem : (M.rot ^ (k - j)) x = y := by
              have h : (M.rot ^ k) x = y := hk_spec.2
              rw [show k = (k - j) + j by omega, pow_add, Perm.mul_apply, heq] at h; exact h
            exact Nat.find_min hSne (show k - j < k by omega) ⟨by omega, hrem⟩
          have hne_y : (M.rot ^ j) x ≠ y := fun heq ↦
            Nat.find_min hSne hj_lt ⟨by omega, heq⟩
          have hsame : R_raw (Quotient.mk _ (M.rot ((M.rot ^ j) x))) =
              R_raw (Quotient.mk _ ((M.rot ^ j) x)) := by
            by_contra hne
            rcases (hflip _ (rot_pow_fst M x j)).mp hne with h1 | h2'
            · exact hne_x h1
            · exact hne_y h2'
          rw [pow_succ', Perm.mul_apply, hsame]; exact ih (by omega) (by omega)
    rw [← hk_spec.2, hk_arc k hk_spec.1 le_rfl]; exact hxf.symm
  have hstep_adj : ∀ {x₀ x₁ x₂ : V} (hx01 : G.Adj x₀ x₁) (hx12 : G.Adj x₁ x₂) (hne02 : x₀ ≠ x₂)
      (h01_c : s(x₀, x₁) = s(a, b) ∨ s(x₀, x₁) = s(b, c) ∨
        s(x₀, x₁) = s(c, d) ∨ s(x₀, x₁) = s(d, a))
      (h12_c : s(x₁, x₂) = s(a, b) ∨ s(x₁, x₂) = s(b, c) ∨
        s(x₁, x₂) = s(c, d) ∨ s(x₁, x₂) = s(d, a))
      (honly : ∀ z : G.Dart, z.fst = x₁ →
        (s(z.fst, z.snd) = s(a, b) ∨ s(z.fst, z.snd) = s(b, c) ∨
          s(z.fst, z.snd) = s(c, d) ∨ s(z.fst, z.snd) = s(d, a)) →
        z = ⟨(x₁, x₀), hx01.symm⟩ ∨ z = ⟨(x₁, x₂), hx12⟩),
      R_raw (Quotient.mk _ (⟨(x₀, x₁), hx01⟩ : G.Dart)) =
        R_raw (Quotient.mk _ (⟨(x₁, x₂), hx12⟩ : G.Dart)) := by
    intro x₀ x₁ x₂ hx01 hx12 hne02 h01_c h12_c honly
    let d01 : G.Dart := ⟨(x₀, x₁), hx01⟩; let d10 : G.Dart := ⟨(x₁, x₀), hx01.symm⟩
    let d12 : G.Dart := ⟨(x₁, x₂), hx12⟩
    have hdiff01 : R_raw (Quotient.mk _ d10) ≠ R_raw (Quotient.mk _ d01) :=
      (hflip_iff d01).mpr h01_c
    have hne : R_raw (Quotient.mk _ d10) ≠ R_raw (Quotient.mk _ d12) :=
      hcorner d10 d12 rfl ((hflip_iff d10).mpr (by simpa [d10, Sym2.eq_swap] using h01_c))
        ((hflip_iff d12).mpr h12_c) (fun z hz hfz ↦ honly z hz ((hflip_iff z).mp hfz))
        (fun h ↦ hne02 (congrArg (fun u : G.Dart ↦ u.snd) h))
    rcases zmod2_or_split (R_raw (Quotient.mk _ d01)) with h0 | h1 <;>
      rcases zmod2_or_split (R_raw (Quotient.mk _ d10)) with hb0 | hb1 <;>
      rcases zmod2_or_split (R_raw (Quotient.mk _ d12)) with hc0 | hc1
    · exact absurd (hb0.trans h0.symm) hdiff01
    · exact absurd (hb0.trans h0.symm) hdiff01
    · exact h0.trans hc0.symm
    · exact absurd (hb1.trans hc1.symm) hne
    · exact absurd (hb0.trans hc0.symm) hne
    · exact h1.trans hc1.symm
    · exact absurd (hb1.trans h1.symm) hdiff01
    · exact absurd (hb1.trans h1.symm) hdiff01
  have honly_dart : ∀ {x₁ u w : V} (hu : G.Adj x₁ u) (hw : G.Adj x₁ w),
      (∀ z : G.Dart, z.fst = x₁ → (s(z.fst, z.snd) = s(a, b) ∨ s(z.fst, z.snd) = s(b, c) ∨
        s(z.fst, z.snd) = s(c, d) ∨ s(z.fst, z.snd) = s(d, a)) → z.snd = u ∨ z.snd = w) →
      ∀ z : G.Dart, z.fst = x₁ → (s(z.fst, z.snd) = s(a, b) ∨ s(z.fst, z.snd) = s(b, c) ∨
        s(z.fst, z.snd) = s(c, d) ∨ s(z.fst, z.snd) = s(d, a)) →
        z = ⟨(x₁, u), hu⟩ ∨ z = ⟨(x₁, w), hw⟩ := by
    intro x₁ u w hu hw h z hz hzc
    rcases h z hz hzc with hs | hs
    · exact Or.inl (Dart.ext _ _ (Prod.ext hz hs))
    · exact Or.inr (Dart.ext _ _ (Prod.ext hz hs))
  have heq_b : R_raw (Quotient.mk _ d_ab) = R_raw (Quotient.mk _ d_bc) :=
    hstep_adj hab hbc hac_ne (Or.inl rfl) (Or.inr (Or.inl rfl))
      (honly_dart hab.symm hbc fun z hz h ↦ by
        rcases h with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact absurd (hz.symm.trans h1) hab_ne.symm
        · exact Or.inl h2'
        · exact Or.inr h2'
        · exact absurd (hz.symm.trans h1) hbc_ne
        · exact absurd (hz.symm.trans h1) hbc_ne
        · exact absurd (hz.symm.trans h1) hbd_ne
        · exact absurd (hz.symm.trans h1) hbd_ne
        · exact absurd (hz.symm.trans h1) hab_ne.symm)
  have heq_c : R_raw (Quotient.mk _ d_bc) = R_raw (Quotient.mk _ d_cd) :=
    hstep_adj hbc hcd hbd_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      (honly_dart hbc.symm hcd fun z hz h ↦ by
        rcases h with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact absurd (hz.symm.trans h1) hac_ne.symm
        · exact absurd (hz.symm.trans h1) hbc_ne.symm
        · exact absurd (hz.symm.trans h1) hbc_ne.symm
        · exact Or.inl h2'
        · exact Or.inr h2'
        · exact absurd (hz.symm.trans h1) hcd_ne
        · exact absurd (hz.symm.trans h1) hcd_ne
        · exact absurd (hz.symm.trans h1) hac_ne.symm)
  have heq_d : R_raw (Quotient.mk _ d_cd) = R_raw (Quotient.mk _ d_da) :=
    hstep_adj hcd hda hac_ne.symm (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      (honly_dart hcd.symm hda fun z hz h ↦ by
        rcases h with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact absurd (hz.symm.trans h1) had_ne.symm
        · exact absurd (hz.symm.trans h1) hbd_ne.symm
        · exact absurd (hz.symm.trans h1) hbd_ne.symm
        · exact absurd (hz.symm.trans h1) hcd_ne.symm
        · exact absurd (hz.symm.trans h1) hcd_ne.symm
        · exact Or.inl h2'
        · exact Or.inr h2'
        · exact absurd (hz.symm.trans h1) had_ne.symm)
  let R₁ : Quotient (SameCycle.setoid M.facePerm) → ZMod 2 :=
    fun q ↦ if R_raw (Quotient.mk _ d_ab) = 1 then R_raw q else R_raw q + 1
  let R₂ : Quotient (SameCycle.setoid M.facePerm) → ZMod 2 := fun q ↦ R₁ q + 1
  have hR₁_ab : R₁ (Quotient.mk _ d_ab) = 1 := by
    dsimp only [R₁]; split_ifs with h
    · exact h
    · rw [(zmod2_or_split _).resolve_right h]; decide
  have hR₁_bc : R₁ (Quotient.mk _ d_bc) = 1 := by
    dsimp only [R₁]; rw [← heq_b]; split_ifs with h
    · exact h
    · rw [(zmod2_or_split _).resolve_right h]; decide
  have hR₁_cd : R₁ (Quotient.mk _ d_cd) = 1 := by
    dsimp only [R₁]; rw [← heq_c, ← heq_b]; split_ifs with h
    · exact h
    · rw [(zmod2_or_split _).resolve_right h]; decide
  have hR₁_da : R₁ (Quotient.mk _ d_da) = 1 := by
    dsimp only [R₁]; rw [← heq_d, ← heq_c, ← heq_b]; split_ifs with h
    · exact h
    · rw [(zmod2_or_split _).resolve_right h]; decide
  have hR₁_diff : ∀ x : G.Dart,
      (s(x.fst, x.snd) = s(a, b) ∨ s(x.fst, x.snd) = s(b, c) ∨
        s(x.fst, x.snd) = s(c, d) ∨ s(x.fst, x.snd) = s(d, a)) ↔
        R₁ (Quotient.mk _ x.symm) ≠ R₁ (Quotient.mk _ x) := fun x ↦ by
    rw [← hflip_iff x]; dsimp only [R₁]; split_ifs <;> simp
  have hopp : ∀ {z : G.Dart}, R₁ (Quotient.mk _ z) = 1 →
      R₁ (Quotient.mk _ z.symm) ≠ R₁ (Quotient.mk _ z) → R₁ (Quotient.mk _ z.symm) = 0 := by
    intro z hz1 hne; rw [hz1] at hne; exact (zmod2_or_split _).resolve_right hne
  have hR₁_ba : R₁ (Quotient.mk _ d_ba) = 0 :=
    hopp hR₁_ab ((hR₁_diff d_ab).mp (Or.inl rfl))
  have hR₁_cb : R₁ (Quotient.mk _ d_cb) = 0 :=
    hopp hR₁_bc ((hR₁_diff d_bc).mp (Or.inr (Or.inl rfl)))
  have hR₁_dc : R₁ (Quotient.mk _ d_dc) = 0 :=
    hopp hR₁_cd ((hR₁_diff d_cd).mp (Or.inr (Or.inr (Or.inl rfl))))
  have hR₁_ad : R₁ (Quotient.mk _ d_ad) = 0 :=
    hopp hR₁_da ((hR₁_diff d_da).mp (Or.inr (Or.inr (Or.inr rfl))))
  have hR₂_diff : ∀ x : G.Dart,
      (s(x.fst, x.snd) = s(a, d) ∨ s(x.fst, x.snd) = s(d, c) ∨
        s(x.fst, x.snd) = s(c, b) ∨ s(x.fst, x.snd) = s(b, a)) ↔
        R₂ (Quotient.mk _ x.symm) ≠ R₂ (Quotient.mk _ x) := by
    intro x
    have hsym_or : (s(x.fst, x.snd) = s(a, d) ∨ s(x.fst, x.snd) = s(d, c) ∨
          s(x.fst, x.snd) = s(c, b) ∨ s(x.fst, x.snd) = s(b, a)) ↔
        (s(x.fst, x.snd) = s(a, b) ∨ s(x.fst, x.snd) = s(b, c) ∨
          s(x.fst, x.snd) = s(c, d) ∨ s(x.fst, x.snd) = s(d, a)) := by
      simp only [Sym2.eq_swap]; tauto
    have hdiff2 : R₂ (Quotient.mk _ x.symm) ≠ R₂ (Quotient.mk _ x) ↔
        R₁ (Quotient.mk _ x.symm) ≠ R₁ (Quotient.mk _ x) := by dsimp only [R₂]; simp
    rw [hdiff2, hsym_or, hR₁_diff x]
  have hR₂_ad : R₂ (Quotient.mk _ d_ad) = 1 := by dsimp only [R₂]; rw [hR₁_ad]; decide
  have hR₂_dc : R₂ (Quotient.mk _ d_dc) = 1 := by dsimp only [R₂]; rw [hR₁_dc]; decide
  have hR₂_cb : R₂ (Quotient.mk _ d_cb) = 1 := by dsimp only [R₂]; rw [hR₁_cb]; decide
  have hR₂_ba : R₂ (Quotient.mk _ d_ba) = 1 := by dsimp only [R₂]; rw [hR₁_ba]; decide
  have hR₂_da : R₂ (Quotient.mk _ d_da) = 0 := by dsimp only [R₂]; rw [hR₁_da]; decide
  have hR₂_cd : R₂ (Quotient.mk _ d_cd) = 0 := by dsimp only [R₂]; rw [hR₁_cd]; decide
  have hR₂_bc : R₂ (Quotient.mk _ d_bc) = 0 := by dsimp only [R₂]; rw [hR₁_bc]; decide
  have hR₂_ab : R₂ (Quotient.mk _ d_ab) = 0 := by dsimp only [R₂]; rw [hR₁_ab]; decide
  obtain ⟨S₁⟩ := build_four_cycle_pre hEP hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
    hab hbc hcd hda hnac hnbd R₁ hR₁_diff hR₁_ab hR₁_bc hR₁_cd hR₁_da
    hR₁_ba hR₁_cb hR₁_dc hR₁_ad
  obtain ⟨S₂⟩ := build_four_cycle_pre hEP had_ne hac_ne hab_ne
    hcd_ne.symm hbd_ne.symm hbc_ne.symm
    hda.symm hcd.symm hbc.symm hab.symm hnac (fun h ↦ hnbd h.symm)
    R₂ hR₂_diff hR₂_ad hR₂_dc hR₂_cb hR₂_ba hR₂_da hR₂_cd hR₂_bc hR₂_ab
  let _ : Finite (G.induce S₁.V_side).Dart :=
    Finite.of_injective (dartIncl G S₁.V_side) (dartIncl_injective G S₁.V_side)
  let _ := Fintype.ofFinite (G.induce S₁.V_side).Dart
  let _ : Finite (G.induce S₂.V_side).Dart :=
    Finite.of_injective (dartIncl G S₂.V_side) (dartIncl_injective G S₂.V_side)
  let _ := Fintype.ofFinite (G.induce S₂.V_side).Dart
  have hle1 := preSide_dartEulerChar_le_two S₁
  have hle2 := preSide_dartEulerChar_le_two S₂
  have hT_eq : ({a, d, c, b} : Set V) = {a, b, c, d} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hR2_iff : ∀ q : Quotient (SameCycle.setoid M.facePerm), R₂ q = 0 ↔ R₁ q = 1 := by
    intro q; dsimp only [R₂]
    rcases zmod2_or_split (R₁ q) with hq0 | hq1
    · rw [hq0]; decide
    · rw [hq1]; decide
  have hR2_dart_iff : ∀ z : G.Dart, R₂ (Quotient.mk _ z) = 0 ↔ R₁ (Quotient.mk _ z) = 1 :=
    fun z ↦ hR2_iff _
  have hunion : S₁.V_side ∪ S₂.V_side = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rw [S₁.V_side_eq, S₂.V_side_eq, hT_eq]
    by_cases hxT : x ∈ ({a, b, c, d} : Set V)
    · exact Or.inl (Or.inl hxT)
    · have hnt : Nontrivial V := ⟨⟨a, b, hab_ne⟩⟩
      obtain ⟨y, hxy⟩ := no_isolated_of_connected (h2.connected (by decide)) x
      let dx : G.Dart := ⟨(x, y), hxy⟩
      rcases zmod2_or_split (R₁ (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl (Or.inr ⟨hxT, dx, rfl, h0⟩)
      · exact Or.inr (Or.inr ⟨hxT, dx, rfl, (hR2_dart_iff dx).mpr h1⟩)
  have hinter : S₁.V_side ∩ S₂.V_side = {a, b, c, d} := by
    ext x; simp only [Set.mem_inter_iff]; rw [S₁.V_side_eq, S₂.V_side_eq, hT_eq]
    constructor
    · rintro ⟨hx1 | ⟨hxnot, d₁, hd₁, hR1⟩, hx2 | ⟨_, d₂, hd₂, hR2⟩⟩
      · exact hx1
      · exact hx1
      · exact hx2
      · have heq : R₁ (Quotient.mk _ d₁) = R₁ (Quotient.mk _ d₂) := by
          have hstep : ∀ u : G.Dart, u.fst = x →
              R₁ (Quotient.mk _ (M.rot u)) = R₁ (Quotient.mk _ u) := by
            intro u hu
            have hnotc : ¬ (s(u.fst, u.snd) = s(a, b) ∨ s(u.fst, u.snd) = s(b, c) ∨
                s(u.fst, u.snd) = s(c, d) ∨ s(u.fst, u.snd) = s(d, a)) := fun hc ↦ by
              rcases hc with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                exact hxnot (by rw [← hu, h1]; simp)
            have hsame : R₁ (Quotient.mk _ u.symm) = R₁ (Quotient.mk _ u) := by
              by_contra hne
              exact hnotc ((hR₁_diff u).mpr hne)
            have hfr : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot u) =
                Quotient.mk _ u.symm :=
              Quotient.sound (SameCycle.symm ⟨1, by
                rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
            rw [hfr, hsame]
          obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)).exists_nat_pow_eq
          have hpow_eq : ∀ k : ℕ,
              R₁ (Quotient.mk _ ((M.rot ^ k) d₁)) = R₁ (Quotient.mk _ d₁) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply, hstep ((M.rot ^ k) d₁)
                ((rot_pow_fst M d₁ k).trans hd₁), ih]
          exact (hpow_eq n).symm.trans (congrArg (fun z ↦ R₁ (Quotient.mk _ z)) hn)
        rw [hR1, (hR2_dart_iff d₂).mp hR2] at heq; exact absurd heq (by decide)
    · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
  have hV_sum : Nat.card S₁.V_side + Nat.card S₂.V_side = Nat.card V + 4 := by
    let F₁ := Finset.univ.filter (· ∈ S₁.V_side); let F₂ := Finset.univ.filter (· ∈ S₂.V_side)
    have hfun : F₁ ∪ F₂ = Finset.univ := by
      ext x; have hx := Set.ext_iff.mp hunion x; simpa [F₁, F₂] using hx
    have hfint : F₁ ∩ F₂ = {a, b, c, d} := by
      ext x; have hx := Set.ext_iff.mp hinter x; simpa [F₁, F₂] using hx
    have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hcd_ne
      · simp [hbc_ne, hbd_ne]
      · simp [hab_ne, hac_ne, had_ne]
    have hsum := Finset.card_union_add_card_inter F₁ F₂
    rw [hfun, hfint, Finset.card_univ, hcard4] at hsum
    have h1 : F₁.card = Nat.card S₁.V_side := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2' : F₂.card = Nat.card S₂.V_side := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← h1, ← h2', Nat.card_eq_fintype_card]; exact hsum.symm
  have hF_sum : TauCeti.orbitCount S₁.facePerm + TauCeti.orbitCount S₂.facePerm =
      TauCeti.orbitCount M.facePerm + 2 := by
    rw [S₁.card_face_eq, S₂.card_face_eq]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Quotient (SameCycle.setoid M.facePerm))))
      (p := fun q ↦ R₁ q = 0)
    have h0 : (Finset.univ.filter fun q ↦ R₁ q = 0).card =
        Nat.card {q : Quotient (SameCycle.setoid M.facePerm) | R₁ q = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp only [Set.mem_ofPred_eq]
    have h1 : (Finset.univ.filter fun q ↦ ¬ R₁ q = 0).card =
        Nat.card {q : Quotient (SameCycle.setoid M.facePerm) | R₂ q = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hR2_iff]
      rcases zmod2_or_split (R₁ q) with hq0 | hq1
      · simp [hq0]
      · simp [hq1]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h0, h1, ← TauCeti.orbitCount_def] at hpart
    omega
  have hD_sum : Nat.card (G.induce S₁.V_side).Dart + Nat.card (G.induce S₂.V_side).Dart =
      Nat.card G.Dart + 8 := by
    rw [S₁.dart_eq_add, S₂.dart_eq_add]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.Dart)) (p := fun z ↦ R₁ (Quotient.mk _ z) = 0)
    have h0 : (Finset.univ.filter fun z ↦ R₁ (Quotient.mk _ z) = 0).card =
        Nat.card {z : G.Dart | R₁ (Quotient.mk _ z) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp only [Set.mem_ofPred_eq]
    have h1 : (Finset.univ.filter fun z ↦ ¬ R₁ (Quotient.mk _ z) = 0).card =
        Nat.card {z : G.Dart | R₂ (Quotient.mk _ z) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hR2_dart_iff]
      rcases zmod2_or_split (R₁ (Quotient.mk _ z)) with hz0 | hz1
      · simp [hz0]
      · simp [hz1]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h0, h1] at hpart; omega
  have heul_sum :
      TauCeti.dartEulerChar S₁.rot (G.induce S₁.V_side).dartSymmPerm +
      TauCeti.dartEulerChar S₂.rot (G.induce S₂.V_side).dartSymmPerm = 4 := by
    rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.dartEulerChar_eq_sum_sub_card,
      TauCeti.orbitCount_mul_comm _ S₁.rot, TauCeti.orbitCount_mul_comm _ S₂.rot,
      ← S₁.facePerm_eq, ← S₂.facePerm_eq, S₁.card_rot, S₂.card_rot]
    have hpm1 := (G.induce S₁.V_side).isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    have hpm2 := (G.induce S₂.V_side).isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    have heulM := M.dartEulerChar_eq_two
    rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.orbitCount_mul_comm _ M.rot,
      ← M.facePerm_def] at heulM
    have hpmM := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    have hV_M : TauCeti.orbitCount M.rot = Nat.card V := by
      let _ : Nontrivial V := ⟨⟨a, b, hab_ne⟩⟩
      rw [M.orbitCount_rot_eq_card (no_isolated_of_connected (h2.connected (by decide))),
        Nat.card_eq_fintype_card]
    simp only [← Nat.card_eq_fintype_card] at *; omega
  have heul1 : TauCeti.dartEulerChar S₁.rot (G.induce S₁.V_side).dartSymmPerm = 2 := by omega
  have heul2 : TauCeti.dartEulerChar S₂.rot (G.induce S₂.V_side).dartSymmPerm = 2 := by omega
  obtain ⟨M₁, hfp₁_eq, hsemi₁⟩ := preSide_isSemiMPG had_ne S₁ heul1
  obtain ⟨M₂, hfp₂_eq, hsemi₂⟩ := preSide_isSemiMPG hab_ne S₂ heul2
  have ha₁ : a ∈ S₁.V_side := by rw [S₁.V_side_eq]; exact Or.inl (Or.inl rfl)
  have hb₁ : b ∈ S₁.V_side := by rw [S₁.V_side_eq]; exact Or.inl (Or.inr (Or.inl rfl))
  have hc₁ : c ∈ S₁.V_side := by rw [S₁.V_side_eq]; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have hd₁ : d ∈ S₁.V_side := by rw [S₁.V_side_eq]; exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have ha₂ : a ∈ S₂.V_side := by rw [S₂.V_side_eq]; exact Or.inl (Or.inl rfl)
  have hb₂ : b ∈ S₂.V_side := by
    rw [S₂.V_side_eq]; exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have hc₂ : c ∈ S₂.V_side := by
    rw [S₂.V_side_eq]; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have hd₂ : d ∈ S₂.V_side := by rw [S₂.V_side_eq]; exact Or.inl (Or.inr (Or.inl rfl))
  have hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y →
      (x ∈ S₁.V_side ∧ y ∈ S₁.V_side) ∨ (x ∈ S₂.V_side ∧ y ∈ S₂.V_side) := by
    intro x y hxy; rw [S₁.V_side_eq, S₂.V_side_eq, hT_eq]
    by_cases hxT : x ∈ ({a, b, c, d} : Set V) <;> by_cases hyT : y ∈ ({a, b, c, d} : Set V)
    · exact Or.inl ⟨Or.inl hxT, Or.inl hyT⟩
    · let dy : G.Dart := ⟨(y, x), hxy.symm⟩
      rcases zmod2_or_split (R₁ (Quotient.mk _ dy)) with h0 | h1
      · exact Or.inl ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, h0⟩⟩
      · exact Or.inr ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, (hR2_dart_iff dy).mpr h1⟩⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      rcases zmod2_or_split (R₁ (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inl hyT⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, (hR2_dart_iff dx).mpr h1⟩, Or.inl hyT⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      have hdx_fst : dx.fst = x := rfl
      have hnotc : ¬ (s(dx.fst, dx.snd) = s(a, b) ∨ s(dx.fst, dx.snd) = s(b, c) ∨
          s(dx.fst, dx.snd) = s(c, d) ∨ s(dx.fst, dx.snd) = s(d, a)) := fun hc ↦ by
        rcases hc with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact hxT (by rw [← hdx_fst, h1]; simp)
      have hsame : R₁ (Quotient.mk _ dx.symm) = R₁ (Quotient.mk _ dx) := by
        by_contra hne
        exact hnotc ((hR₁_diff dx).mpr hne)
      rcases zmod2_or_split (R₁ (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inr ⟨hyT, dx.symm, rfl, hsame.trans h0⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, (hR2_dart_iff dx).mpr h1⟩,
          Or.inr ⟨hyT, dx.symm, rfl, (hR2_dart_iff dx.symm).mpr (hsame.trans h1)⟩⟩
  exact ⟨{
    V₁ := S₁.V_side, V₂ := S₂.V_side, M₁ := M₁, M₂ := M₂, conn₁ := S₁.conn2, conn₂ := S₂.conn2,
    ha₁ := ha₁, hb₁ := hb₁, hc₁ := hc₁, hd₁ := hd₁,
    ha₂ := ha₂, hb₂ := hb₂, hc₂ := hc₂, hd₂ := hd₂,
    d₁ := S₁.d_ab, d₂ := S₂.d_ab,
    d₁_fst := Subtype.ext S₁.d_ab_fst, d₁_snd := Subtype.ext S₁.d_ab_snd,
    fp₁_1 := Subtype.ext (by rw [hfp₁_eq, S₁.fp1, S₁.d_bc_fst]),
    fp₁_2 := Subtype.ext (by rw [pow_two, Perm.mul_apply, hfp₁_eq, S₁.fp1, S₁.fp2, S₁.d_cd_fst]),
    fp₁_3 := Subtype.ext (by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Perm.mul_apply, pow_two, Perm.mul_apply,
        hfp₁_eq, S₁.fp1, S₁.fp2, S₁.fp3, S₁.d_da_fst]),
    semi₁ := hsemi₁,
    d₂_fst := Subtype.ext S₂.d_ab_fst, d₂_snd := Subtype.ext S₂.d_ab_snd,
    fp₂_1 := Subtype.ext (by rw [hfp₂_eq, S₂.fp1, S₂.d_bc_fst]),
    fp₂_2 := Subtype.ext (by rw [pow_two, Perm.mul_apply, hfp₂_eq, S₂.fp1, S₂.fp2, S₂.d_cd_fst]),
    fp₂_3 := Subtype.ext (by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Perm.mul_apply, pow_two, Perm.mul_apply,
        hfp₂_eq, S₂.fp1, S₂.fp2, S₂.fp3, S₂.d_da_fst]),
    semi₂ := hsemi₂,
    hunion := hunion, hinter := hinter, hadj_sub := hadj_sub,
    hlt₁ := S₁.lt_card, hlt₂ := S₂.lt_card }⟩


end FourCycleSplit

end Papers.arxiv_2309_09999
