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

/-!
# Combinatorial Jordan Side Construction for Chordless `4`-Cycles (`arXiv:2309.09999v1`)

Internal helper module constructing the induced rotation system `FourCyclePreSide` for one side of
a chordless `4`-cycle `a-b-c-d-a` in `EP`, supporting `Papers.«arxiv-2309.09999».FourCycleSplit`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section FourCyclePre

variable {V : Type*}

lemma zmod2_or_split (z : ZMod 2) : z = 0 ∨ z = 1 := by
  match z with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Induced planar rotation data on one side of a separating `4`-cycle. -/
structure FourCyclePreSide [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    (R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2) (a b c d : V) where
  /-- Vertex subset lying on this side (including the `4`-cycle boundary). -/
  V_side : Set V
  /-- Vertex rotation permutation on darts of the induced subgraph `G.induce V_side`. -/
  rot : Perm (G.induce V_side).Dart
  /-- Face permutation on darts of the induced subgraph `G.induce V_side`. -/
  facePerm : Perm (G.induce V_side).Dart
  facePerm_eq : facePerm = rot * (G.induce V_side).dartSymmPerm
  rot_fst : ∀ u : (G.induce V_side).Dart, (rot u).fst = u.fst
  sameCycle_of_fst_eq : ∀ u₁ u₂ : (G.induce V_side).Dart,
    u₁.fst = u₂.fst → rot.SameCycle u₁ u₂
  conn2 : (G.induce V_side).IsVertexConnected 2
  /-- Boundary dart `a → b` along the separating `4`-cycle. -/
  d_ab : (G.induce V_side).Dart
  /-- Boundary dart `b → c` along the separating `4`-cycle. -/
  d_bc : (G.induce V_side).Dart
  /-- Boundary dart `c → d` along the separating `4`-cycle. -/
  d_cd : (G.induce V_side).Dart
  /-- Boundary dart `d → a` along the separating `4`-cycle. -/
  d_da : (G.induce V_side).Dart
  d_ab_fst : d_ab.fst.1 = a
  d_ab_snd : d_ab.snd.1 = b
  d_bc_fst : d_bc.fst.1 = b
  d_bc_snd : d_bc.snd.1 = c
  d_cd_fst : d_cd.fst.1 = c
  d_cd_snd : d_cd.snd.1 = d
  d_da_fst : d_da.fst.1 = d
  d_da_snd : d_da.snd.1 = a
  fp1 : facePerm d_ab = d_bc
  fp2 : facePerm d_bc = d_cd
  fp3 : facePerm d_cd = d_da
  fp4 : facePerm d_da = d_ab
  inner_pow3 : ∀ u : (G.induce V_side).Dart, ¬ facePerm.SameCycle u d_ab → (facePerm ^ 3) u = u
  lt_card : Nat.card V_side < Nat.card V
  V_side_eq : V_side = {a, b, c, d} ∪
    {x : V | x ∉ ({a, b, c, d} : Set V) ∧ ∃ u : G.Dart, u.fst = x ∧ R (Quotient.mk _ u) = 0}
  card_rot : TauCeti.orbitCount rot = Nat.card V_side
  card_face_eq : TauCeti.orbitCount facePerm =
    Nat.card {q : Quotient (SameCycle.setoid M.facePerm) | R q = 0} + 1
  dart_eq_add : Nat.card (G.induce V_side).Dart =
    Nat.card {z : G.Dart | R (Quotient.mk _ z) = 0} + 4

lemma build_four_cycle_pre [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M)
    {a b c d : V} (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2)
    (hR_diff : ∀ x : G.Dart,
      (s(x.fst, x.snd) = s(a, b) ∨ s(x.fst, x.snd) = s(b, c) ∨
        s(x.fst, x.snd) = s(c, d) ∨ s(x.fst, x.snd) = s(d, a)) ↔
        R (Quotient.mk _ x.symm) ≠ R (Quotient.mk _ x))
    (hR_ab : R (Quotient.mk _ (⟨(a, b), hab⟩ : G.Dart)) = 1)
    (hR_bc : R (Quotient.mk _ (⟨(b, c), hbc⟩ : G.Dart)) = 1)
    (hR_cd : R (Quotient.mk _ (⟨(c, d), hcd⟩ : G.Dart)) = 1)
    (hR_da : R (Quotient.mk _ (⟨(d, a), hda⟩ : G.Dart)) = 1)
    (hR_ba : R (Quotient.mk _ (⟨(b, a), hab.symm⟩ : G.Dart)) = 0)
    (hR_cb : R (Quotient.mk _ (⟨(c, b), hbc.symm⟩ : G.Dart)) = 0)
    (hR_dc : R (Quotient.mk _ (⟨(d, c), hcd.symm⟩ : G.Dart)) = 0)
    (hR_ad : R (Quotient.mk _ (⟨(a, d), hda.symm⟩ : G.Dart)) = 0) :
    Nonempty (FourCyclePreSide M R a b c d) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  have hM := hEP.isMPG
  have h2 := hM.2.1
  let Tset : Set V := {a, b, c, d}
  let cQ : Sym2 V → Prop := fun e ↦
    e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)
  have hR_same_of_not_cQ : ∀ u : G.Dart, ¬ cQ s(u.fst, u.snd) →
      R (Quotient.mk _ u.symm) = R (Quotient.mk _ u) := by
    intro u hnot_c
    by_contra hne
    exact hnot_c ((hR_diff u).mpr hne)
  have hcQ_not : ∀ {x y : V}, x ∉ Tset → ¬ cQ s(x, y) := fun hx h ↦ by
    rcases h with heq | heq | heq | heq <;>
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact hx (by simp [Tset, h1])
  have hR_const_outside : ∀ {x : V}, x ∉ Tset → ∀ d₁ d₂ : G.Dart,
      d₁.fst = x → d₂.fst = x → R (Quotient.mk _ d₁) = R (Quotient.mk _ d₂) := by
    intro x hx d₁ d₂ hd₁ hd₂
    have hstep : ∀ u : G.Dart, u.fst = x → R (Quotient.mk _ (M.rot u)) = R (Quotient.mk _ u) := by
      intro u hu
      have hsame_R := hR_same_of_not_cQ u (hcQ_not (hu ▸ hx))
      have hface_rot : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot u) =
          Quotient.mk (SameCycle.setoid M.facePerm) u.symm :=
        Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
      rw [hface_rot, hsame_R]
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)).exists_nat_pow_eq
    rw [← hn]; clear hn d₂ hd₂
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hstep ((M.rot ^ n) d₁) ((rot_pow_fst M d₁ n).trans hd₁), ih]
  let V₁ : Set V :=
    Tset ∪ {x : V | x ∉ Tset ∧ ∃ u : G.Dart, u.fst = x ∧ R (Quotient.mk _ u) = 0}
  let V₂ : Set V :=
    Tset ∪ {x : V | x ∉ Tset ∧ ∃ u : G.Dart, u.fst = x ∧ R (Quotient.mk _ u) = 1}
  have hinter : V₁ ∩ V₂ = Tset := by
    ext x; simp only [V₁, V₂, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx1 | ⟨hxnot, d₁, hd₁, hR1⟩, hx2 | ⟨_, d₂, hd₂, hR2⟩⟩
      · exact hx1
      · exact hx1
      · exact hx2
      · have heq := hR_const_outside hxnot d₁ d₂ hd₁ hd₂
        rw [hR1, hR2] at heq; exact absurd heq (by decide)
    · intro hxT; exact ⟨Or.inl hxT, Or.inl hxT⟩
  have hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hxy
    by_cases hxT : x ∈ Tset <;> by_cases hyT : y ∈ Tset
    · exact Or.inl ⟨Or.inl hxT, Or.inl hyT⟩
    · let dy : G.Dart := ⟨(y, x), hxy.symm⟩
      rcases zmod2_or_split (R (Quotient.mk _ dy)) with h0 | h1
      · exact Or.inl ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, h0⟩⟩
      · exact Or.inr ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, h1⟩⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      rcases zmod2_or_split (R (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inl hyT⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, h1⟩, Or.inl hyT⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      have hsame_R := hR_same_of_not_cQ dx (hcQ_not hxT)
      rcases zmod2_or_split (R (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inr ⟨hyT, dx.symm, rfl, hsame_R.trans h0⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, h1⟩, Or.inr ⟨hyT, dx.symm, rfl, hsame_R.trans h1⟩⟩
  let d_abG : G.Dart := ⟨(a, b), hab⟩
  let d_baG : G.Dart := ⟨(b, a), hab.symm⟩
  let d_bcG : G.Dart := ⟨(b, c), hbc⟩
  let d_cbG : G.Dart := ⟨(c, b), hbc.symm⟩
  let d_cdG : G.Dart := ⟨(c, d), hcd⟩
  let d_dcG : G.Dart := ⟨(d, c), hcd.symm⟩
  let d_daG : G.Dart := ⟨(d, a), hda⟩
  let d_adG : G.Dart := ⟨(a, d), hda.symm⟩
  let N₁ := (M.facePerm d_abG).snd
  let N₂ := (M.facePerm d_baG).snd
  have hN₁_not_T : N₁ ∉ Tset := by
    have htri : (M.facePerm ^ 3) d_abG = d_abG := by
      have h := facePerm_pow_minimalPeriod M d_abG; rwa [hM.2.2 d_abG] at h
    have hNa : G.Adj N₁ a := by
      have hfst : ((M.facePerm ^ 2) d_abG).fst = N₁ := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hsnd : ((M.facePerm ^ 2) d_abG).snd = a := by
        rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri]
      rw [← hfst, ← hsnd]; exact ((M.facePerm ^ 2) d_abG).adj
    have hbN : G.Adj b N₁ := by
      have hfst : (M.facePerm d_abG).fst = b := M.facePerm_fst d_abG
      rw [← hfst]; exact (M.facePerm d_abG).adj
    simp only [Tset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hNa.ne, hbN.ne', fun h ↦ hnac (h ▸ hNa.symm), fun h ↦ hnbd (h ▸ hbN)⟩
  have hN₂_not_T : N₂ ∉ Tset := by
    have htri : (M.facePerm ^ 3) d_baG = d_baG := by
      have h := facePerm_pow_minimalPeriod M d_baG; rwa [hM.2.2 d_baG] at h
    have hNb : G.Adj N₂ b := by
      have hfst : ((M.facePerm ^ 2) d_baG).fst = N₂ := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hsnd : ((M.facePerm ^ 2) d_baG).snd = b := by
        rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri]
      rw [← hfst, ← hsnd]; exact ((M.facePerm ^ 2) d_baG).adj
    have haN : G.Adj a N₂ := by
      have hfst : (M.facePerm d_baG).fst = a := M.facePerm_fst d_baG
      rw [← hfst]; exact (M.facePerm d_baG).adj
    simp only [Tset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨haN.ne', hNb.ne, fun h ↦ hnac (h ▸ haN), fun h ↦ hnbd (h ▸ hNb.symm)⟩
  have hN₁_mem₂ : N₁ ∈ V₂ ∧ N₁ ∉ V₁ := by
    have hdN₁ : ((M.facePerm ^ 2) d_abG).fst = N₁ := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hR1 : R (Quotient.mk _ ((M.facePerm ^ 2) d_abG)) = 1 := by
      rw [show Quotient.mk (SameCycle.setoid M.facePerm) ((M.facePerm ^ 2) d_abG) =
        Quotient.mk _ d_abG from Quotient.sound (SameCycle.symm
          ⟨(2 : ℕ), by rw [zpow_natCast]⟩), hR_ab]
    refine ⟨Or.inr ⟨hN₁_not_T, _, hdN₁, hR1⟩, fun h1 ↦ ?_⟩
    have hm : N₁ ∈ V₁ ∩ V₂ := ⟨h1, Or.inr ⟨hN₁_not_T, _, hdN₁, hR1⟩⟩
    rw [hinter] at hm; exact hN₁_not_T hm
  have hN₂_mem₁ : N₂ ∈ V₁ ∧ N₂ ∉ V₂ := by
    have hdN₂ : ((M.facePerm ^ 2) d_baG).fst = N₂ := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hR0 : R (Quotient.mk _ ((M.facePerm ^ 2) d_baG)) = 0 := by
      rw [show Quotient.mk (SameCycle.setoid M.facePerm) ((M.facePerm ^ 2) d_baG) =
        Quotient.mk _ d_baG from Quotient.sound (SameCycle.symm
          ⟨(2 : ℕ), by rw [zpow_natCast]⟩), hR_ba]
    refine ⟨Or.inr ⟨hN₂_not_T, _, hdN₂, hR0⟩, fun h2' ↦ ?_⟩
    have hm : N₂ ∈ V₁ ∩ V₂ := ⟨Or.inr ⟨hN₂_not_T, _, hdN₂, hR0⟩, h2'⟩
    rw [hinter] at hm; exact hN₂_not_T hm
  have ha₁ : a ∈ V₁ := Or.inl (Or.inl rfl)
  have hb₁ : b ∈ V₁ := Or.inl (Or.inr (Or.inl rfl))
  have hc₁ : c ∈ V₁ := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have hd₁ : d ∈ V₁ := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have hT_sub_V₁ : Tset ⊆ V₁ := fun _ hx ↦ Or.inl hx
  have hlt₁ : Nat.card V₁ < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_lt_univ_of_notMem (x := N₁) (by simp [hN₁_mem₂.2])
  have h2_V₁ : (G.induce V₁).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    have hcard3 : 3 ≤ Fintype.card V₁ := by
      let F3 : Finset V := {a, b, c}
      have hF3_card : F3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hbc_ne
        · simp [hab_ne, hac_ne]
      have hsub : F3 ⊆ Finset.univ.filter (· ∈ V₁) := by
        intro x hx; simp only [F3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> exact hT_sub_V₁ (by simp [Tset])
      rw [Fintype.card_subtype]; exact hF3_card ▸ Finset.card_le_card hsub
    refine ⟨hcard3, fun p ↦ ?_⟩
    have ht₀_ex : ∃ t₀ ∈ Tset, t₀ ≠ p.1 := by
      rcases eq_or_ne p.1 a with hpa | hpa
      · exact ⟨b, Or.inr (Or.inl rfl), hpa ▸ hab_ne.symm⟩
      · exact ⟨a, Or.inl rfl, hpa.symm⟩
    obtain ⟨t₀, ht₀T, ht₀p⟩ := ht₀_ex
    let t₀S : ({p}ᶜ : Set V₁) := ⟨⟨t₀, hT_sub_V₁ ht₀T⟩, fun h ↦ ht₀p (congrArg Subtype.val h)⟩
    have hT_conn : ∀ z : ({p}ᶜ : Set V₁), z.1.1 ∈ Tset →
        ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable z t₀S := by
      have hsub_reach : ∀ x y : V, x ∈ Tset → x ≠ p.1 → y ∈ Tset → y ≠ p.1 →
          ∀ (hx : x ∈ V₁) (hy : y ∈ V₁) (hx' : (⟨x, hx⟩ : V₁) ≠ p) (hy' : (⟨y, hy⟩ : V₁) ≠ p),
          ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable ⟨⟨x, hx⟩, hx'⟩ ⟨⟨y, hy⟩, hy'⟩ := by
        intro x y hxT hxp hyT hyp hxS hyS hx' hy'
        have hadj_a_b : ∀ (ha' : a ≠ p.1) (hb' : b ≠ p.1),
            ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable
              ⟨⟨a, ha₁⟩, fun h ↦ ha' (congrArg Subtype.val h)⟩
              ⟨⟨b, hb₁⟩, fun h ↦ hb' (congrArg Subtype.val h)⟩ :=
          fun _ _ ↦ Adj.reachable hab
        have hadj_b_c : ∀ (hb' : b ≠ p.1) (hc' : c ≠ p.1),
            ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable
              ⟨⟨b, hb₁⟩, fun h ↦ hb' (congrArg Subtype.val h)⟩
              ⟨⟨c, hc₁⟩, fun h ↦ hc' (congrArg Subtype.val h)⟩ :=
          fun _ _ ↦ Adj.reachable hbc
        have hadj_c_d : ∀ (hc' : c ≠ p.1) (hd' : d ≠ p.1),
            ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable
              ⟨⟨c, hc₁⟩, fun h ↦ hc' (congrArg Subtype.val h)⟩
              ⟨⟨d, hd₁⟩, fun h ↦ hd' (congrArg Subtype.val h)⟩ :=
          fun _ _ ↦ Adj.reachable hcd
        have hadj_d_a : ∀ (hd' : d ≠ p.1) (ha' : a ≠ p.1),
            ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable
              ⟨⟨d, hd₁⟩, fun h ↦ hd' (congrArg Subtype.val h)⟩
              ⟨⟨a, ha₁⟩, fun h ↦ ha' (congrArg Subtype.val h)⟩ :=
          fun _ _ ↦ Adj.reachable hda
        rcases hxT with rfl | rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl | rfl
        · exact .refl _
        · exact hadj_a_b hxp hyp
        · by_cases hbp : b = p.1
          · have hdp : d ≠ p.1 := fun h ↦ hbd_ne (hbp.trans h.symm)
            exact (hadj_d_a hdp hxp).symm.trans (hadj_c_d hyp hdp).symm
          · exact (hadj_a_b hxp hbp).trans (hadj_b_c hbp hyp)
        · exact (hadj_d_a hyp hxp).symm
        · exact (hadj_a_b hyp hxp).symm
        · exact .refl _
        · exact hadj_b_c hxp hyp
        · by_cases hcp : c = p.1
          · have hap : a ≠ p.1 := fun h ↦ hac_ne (h.trans hcp.symm)
            exact (hadj_a_b hap hxp).symm.trans (hadj_d_a hyp hap).symm
          · exact (hadj_b_c hxp hcp).trans (hadj_c_d hcp hyp)
        · by_cases hbp : b = p.1
          · have hdp : d ≠ p.1 := fun h ↦ hbd_ne (hbp.trans h.symm)
            exact (hadj_c_d hxp hdp).trans (hadj_d_a hdp hyp)
          · exact (hadj_b_c hbp hxp).symm.trans (hadj_a_b hyp hbp).symm
        · exact (hadj_b_c hyp hxp).symm
        · exact .refl _
        · exact hadj_c_d hxp hyp
        · exact hadj_d_a hxp hyp
        · by_cases hcp : c = p.1
          · have hap : a ≠ p.1 := fun h ↦ hac_ne (h.trans hcp.symm)
            exact (hadj_d_a hxp hap).trans (hadj_a_b hap hyp)
          · exact (hadj_c_d hcp hxp).symm.trans (hadj_b_c hyp hcp).symm
        · exact (hadj_c_d hyp hxp).symm
        · exact .refl _
      intro z hzT
      have hzp : z.1.1 ≠ p.1 := fun h ↦ z.2 (Subtype.ext h)
      exact hsub_reach z.1.1 t₀ hzT hzp ht₀T ht₀p z.1.2 (hT_sub_V₁ ht₀T) z.2 t₀S.2
    have hconn_Gp := ((isVertexConnected_two_iff_card G).mp h2).2 p.1
    have hto_t₀ : ∀ x : ({p}ᶜ : Set V₁),
        ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable x t₀S := by
      intro x
      have hx_p : x.1.1 ∈ ({p.1}ᶜ : Set V) := fun h ↦ x.2 (Subtype.ext h)
      have ht₀_p : t₀ ∈ ({p.1}ᶜ : Set V) := ht₀p
      obtain ⟨wlk⟩ := hconn_Gp.preconnected ⟨x.1.1, hx_p⟩ ⟨t₀, ht₀_p⟩
      suffices hwalk : ∀ {r s : ({p.1}ᶜ : Set V)}, (G.induce ({p.1}ᶜ : Set V)).Walk r s →
          ∀ (hrS : r.1 ∈ V₁), s.1 = t₀ →
          ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Reachable
            ⟨⟨r.1, hrS⟩, fun h ↦ r.2 (congrArg Subtype.val h)⟩ t₀S from
        hwalk wlk x.1.2 rfl
      intro r s wr
      induction wr with
      | @nil u_nil =>
        intro hrS hs; apply hT_conn; change u_nil.1 ∈ Tset; rwa [hs]
      | @cons r₁ r₂ _ h12 wr' ih =>
        intro hr₁S hs
        by_cases hr₁T : r₁.1 ∈ Tset
        · exact hT_conn _ hr₁T
        · have hr₂S : r₂.1 ∈ V₁ := by
            by_contra hr₂_notS
            rcases hadj_sub h12.symm with ⟨hr2, _⟩ | ⟨_, hr1⟩
            · exact hr₂_notS hr2
            · exact hr₁T (by have hm : r₁.1 ∈ V₁ ∩ V₂ := ⟨hr₁S, hr1⟩; rwa [hinter] at hm)
          let r₁_sub : ({p}ᶜ : Set V₁) :=
            ⟨⟨r₁.1, hr₁S⟩, fun h ↦ r₁.2 (congrArg Subtype.val h)⟩
          let r₂_sub : ({p}ᶜ : Set V₁) :=
            ⟨⟨r₂.1, hr₂S⟩, fun h ↦ r₂.2 (congrArg Subtype.val h)⟩
          exact (Adj.reachable (show ((G.induce V₁).induce ({p}ᶜ : Set V₁)).Adj r₁_sub r₂_sub
            from h12)).trans (ih hr₂S hs)
    rw [connected_iff]
    exact ⟨fun x y ↦ (hto_t₀ x).trans (hto_t₀ y).symm, ⟨t₀S⟩⟩
  let G₁ := G.induce V₁
  let d_ab₁ : G₁.Dart := ⟨(⟨a, ha₁⟩, ⟨b, hb₁⟩), hab⟩
  let d_bc₁ : G₁.Dart := ⟨(⟨b, hb₁⟩, ⟨c, hc₁⟩), hbc⟩
  let d_cd₁ : G₁.Dart := ⟨(⟨c, hc₁⟩, ⟨d, hd₁⟩), hcd⟩
  let d_da₁ : G₁.Dart := ⟨(⟨d, hd₁⟩, ⟨a, ha₁⟩), hda⟩
  have hR_G₁_iff : ∀ u : G₁.Dart,
      (R (Quotient.mk _ (dartIncl G V₁ u)) = 1 ↔
        (u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁)) ∧
      (R (Quotient.mk _ (dartIncl G V₁ u)) = 0 ↔
        ¬ (u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁)) := by
    intro u
    have hc_or : ∀ z : G.Dart, R (Quotient.mk _ z) = 1 →
        (z.fst ∈ V₁ ∧ z.snd ∈ V₁) →
        z = d_abG ∨ z = d_bcG ∨ z = d_cdG ∨ z = d_daG := by
      intro z hzR ⟨hf1, hs1⟩
      by_cases hfc : cQ s(z.fst, z.snd)
      · rcases hfc with h | h | h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · left; exact Dart.ext _ _ (Prod.ext h1 h2')
        · exfalso
          have hzd : z = d_baG := Dart.ext _ _ (Prod.ext h1 h2')
          rw [hzd, hR_ba] at hzR; exact absurd hzR (by decide)
        · right; left; exact Dart.ext _ _ (Prod.ext h1 h2')
        · exfalso
          have hzd : z = d_cbG := Dart.ext _ _ (Prod.ext h1 h2')
          rw [hzd, hR_cb] at hzR; exact absurd hzR (by decide)
        · right; right; left; exact Dart.ext _ _ (Prod.ext h1 h2')
        · exfalso
          have hzd : z = d_dcG := Dart.ext _ _ (Prod.ext h1 h2')
          rw [hzd, hR_dc] at hzR; exact absurd hzR (by decide)
        · right; right; right; exact Dart.ext _ _ (Prod.ext h1 h2')
        · exfalso
          have hzd : z = d_adG := Dart.ext _ _ (Prod.ext h1 h2')
          rw [hzd, hR_ad] at hzR; exact absurd hzR (by decide)
      · exfalso
        have hnot_T : z.fst ∉ Tset ∨ z.snd ∉ Tset := by
          by_contra hboth; push Not at hboth
          have hfT : z.fst = a ∨ z.fst = b ∨ z.fst = c ∨ z.fst = d := hboth.1
          have hsT : z.snd = a ∨ z.snd = b ∨ z.snd = c ∨ z.snd = d := hboth.2
          rcases hfT with ha' | hb' | hc' | hd' <;> rcases hsT with ha'' | hb'' | hc'' | hd''
          · exact z.fst_ne_snd (ha'.trans ha''.symm)
          · exact hfc (Or.inl (by rw [ha', hb'']))
          · exact hnac (ha' ▸ hc'' ▸ z.adj)
          · exact hfc (Or.inr (Or.inr (Or.inr (by rw [ha', hd'', Sym2.eq_swap]))))
          · exact hfc (Or.inl (by rw [hb', ha'', Sym2.eq_swap]))
          · exact z.fst_ne_snd (hb'.trans hb''.symm)
          · exact hfc (Or.inr (Or.inl (by rw [hb', hc''])))
          · exact hnbd (hb' ▸ hd'' ▸ z.adj)
          · exact hnac (hc' ▸ ha'' ▸ z.adj.symm)
          · exact hfc (Or.inr (Or.inl (by rw [hc', hb'', Sym2.eq_swap])))
          · exact z.fst_ne_snd (hc'.trans hc''.symm)
          · exact hfc (Or.inr (Or.inr (Or.inl (by rw [hc', hd'']))))
          · exact hfc (Or.inr (Or.inr (Or.inr (by rw [hd', ha'']))))
          · exact hnbd (hd' ▸ hb'' ▸ z.adj.symm)
          · exact hfc (Or.inr (Or.inr (Or.inl (by rw [hd', hc'', Sym2.eq_swap]))))
          · exact z.fst_ne_snd (hd'.trans hd''.symm)
        rcases hnot_T with hfn | hsn
        · rcases hf1 with hfT | ⟨_, w, hw, hRw⟩
          · exact (hfn hfT).elim
          · have heq := hR_const_outside hfn z w rfl hw
            rw [hzR, hRw] at heq; exact absurd heq (by decide)
        · have hsym := hR_same_of_not_cQ z hfc
          rcases hs1 with hsT | ⟨_, w, hw, hRw⟩
          · exact (hsn hsT).elim
          · have heq := hR_const_outside hsn z.symm w rfl hw
            rw [hsym, hzR, hRw] at heq; exact absurd heq (by decide)
    have h1_iff : R (Quotient.mk _ (dartIncl G V₁ u)) = 1 ↔
        (u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁) := by
      constructor
      · intro h1
        rcases hc_or (dartIncl G V₁ u) h1 ⟨u.fst.2, u.snd.2⟩ with h | h | h | h
        · left; exact dartIncl_injective G V₁ h
        · right; left; exact dartIncl_injective G V₁ h
        · right; right; left; exact dartIncl_injective G V₁ h
        · right; right; right; exact dartIncl_injective G V₁ h
      · rintro (rfl | rfl | rfl | rfl)
        · exact hR_ab
        · exact hR_bc
        · exact hR_cd
        · exact hR_da
    refine ⟨h1_iff, ?_⟩
    rw [← h1_iff]
    rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u))) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hmem_V₁_of_R0 : ∀ z : G.Dart, R (Quotient.mk _ z) = 0 → z.fst ∈ V₁ ∧ z.snd ∈ V₁ := by
    intro z hz0
    have hfst₁ : z.fst ∈ V₁ := by
      by_cases hT : z.fst ∈ Tset
      · exact Or.inl hT
      · exact Or.inr ⟨hT, z, rfl, hz0⟩
    have hsnd₁ : z.snd ∈ V₁ := by
      by_cases hT : z.snd ∈ Tset
      · exact Or.inl hT
      · have hnot_c : ¬ cQ s(z.fst, z.snd) := fun hc ↦ by
          rcases hc with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
            exact hT (by simp [Tset, h2'])
        have hsym := hR_same_of_not_cQ z hnot_c
        exact Or.inr ⟨hT, z.symm, rfl, hsym.trans hz0⟩
    exact ⟨hfst₁, hsnd₁⟩
  let lift₁ : ∀ z : G.Dart, R (Quotient.mk _ z) = 0 → G₁.Dart := fun z hz0 ↦
    ⟨(⟨z.fst, (hmem_V₁_of_R0 z hz0).1⟩, ⟨z.snd, (hmem_V₁_of_R0 z hz0).2⟩), z.adj⟩
  have hd_ab_bc : d_ab₁ ≠ d_bc₁ := fun h ↦ hab_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  have hd_ab_cd : d_ab₁ ≠ d_cd₁ := fun h ↦ hac_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  have hd_ab_da : d_ab₁ ≠ d_da₁ := fun h ↦ had_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  have hd_bc_cd : d_bc₁ ≠ d_cd₁ := fun h ↦ hbc_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  have hd_bc_da : d_bc₁ ≠ d_da₁ := fun h ↦ hbd_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  have hd_cd_da : d_cd₁ ≠ d_da₁ := fun h ↦ hcd_ne (congrArg (fun x : G₁.Dart ↦ x.fst.1) h)
  let next₁ : G₁.Dart → G₁.Dart := fun u ↦
    if h1 : u = d_ab₁ then d_bc₁
    else if h2' : u = d_bc₁ then d_cd₁
    else if h3' : u = d_cd₁ then d_da₁
    else if h4' : u = d_da₁ then d_ab₁
    else
      have h0 : R (Quotient.mk _ (M.facePerm (dartIncl G V₁ u))) = 0 := by
        have hne_c : ¬ (u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁) := by
          rintro (rfl | rfl | rfl | rfl)
          · exact h1 rfl
          · exact h2' rfl
          · exact h3' rfl
          · exact h4' rfl
        have hu0 : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 := (hR_G₁_iff u).2.mpr hne_c
        rwa [← Quotient.sound (SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]⟩)] at hu0
      lift₁ (M.facePerm (dartIncl G V₁ u)) h0
  let prev₁ : G₁.Dart → G₁.Dart := fun u ↦
    if h1 : u = d_ab₁ then d_da₁
    else if h2' : u = d_bc₁ then d_ab₁
    else if h3' : u = d_cd₁ then d_bc₁
    else if h4' : u = d_da₁ then d_cd₁
    else
      have h0 : R (Quotient.mk _ (M.facePerm⁻¹ (dartIncl G V₁ u))) = 0 := by
        have hne_c : ¬ (u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁) := by
          rintro (rfl | rfl | rfl | rfl)
          · exact h1 rfl
          · exact h2' rfl
          · exact h3' rfl
          · exact h4' rfl
        have hu0 : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 := (hR_G₁_iff u).2.mpr hne_c
        have hsf : Quotient.mk (SameCycle.setoid M.facePerm)
            (M.facePerm⁻¹ (dartIncl G V₁ u)) = Quotient.mk _ (dartIncl G V₁ u) :=
          Quotient.sound ⟨(1 : ℤ), by rw [zpow_one]; exact Equiv.apply_symm_apply M.facePerm _⟩
        rwa [hsf]
      lift₁ (M.facePerm⁻¹ (dartIncl G V₁ u)) h0
  have hnext₁_R0 : ∀ {u : G₁.Dart} (hu : R (Quotient.mk _ (dartIncl G V₁ u)) = 0),
      dartIncl G V₁ (next₁ u) = M.facePerm (dartIncl G V₁ u) := by
    intro u hu
    have hnot := (hR_G₁_iff u).2.mp hu
    push Not at hnot
    simp only [next₁, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ↓reduceDIte]
    rfl
  have hprev₁_R0 : ∀ {u : G₁.Dart} (hu : R (Quotient.mk _ (dartIncl G V₁ u)) = 0),
      dartIncl G V₁ (prev₁ u) = M.facePerm⁻¹ (dartIncl G V₁ u) := by
    intro u hu
    have hnot := (hR_G₁_iff u).2.mp hu
    push Not at hnot
    simp only [prev₁, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ↓reduceDIte]
    rfl
  have hnext₁_ab : next₁ d_ab₁ = d_bc₁ := by simp [next₁]
  have hnext₁_bc : next₁ d_bc₁ = d_cd₁ := by simp [next₁, hd_ab_bc.symm]
  have hnext₁_cd : next₁ d_cd₁ = d_da₁ := by simp [next₁, hd_ab_cd.symm, hd_bc_cd.symm]
  have hnext₁_da : next₁ d_da₁ = d_ab₁ := by
    simp [next₁, hd_ab_da.symm, hd_bc_da.symm, hd_cd_da.symm]
  let φ₁ : Perm G₁.Dart :=
    { toFun := next₁
      invFun := prev₁
      left_inv := fun u ↦ by
        by_cases hu : u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁
        · rcases hu with rfl | rfl | rfl | rfl
          · simp [next₁, prev₁, hd_ab_bc.symm]
          · simp [next₁, prev₁, hd_ab_bc.symm, hd_ab_cd.symm, hd_bc_cd.symm]
          · simp [next₁, prev₁, hd_ab_cd.symm, hd_bc_cd.symm, hd_ab_da.symm, hd_bc_da.symm,
              hd_cd_da.symm]
          · simp [next₁, prev₁, hd_ab_da.symm, hd_bc_da.symm, hd_cd_da.symm]
        · have hu0 : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 := (hR_G₁_iff u).2.mpr hu
          have hn0 : R (Quotient.mk _ (dartIncl G V₁ (next₁ u))) = 0 := by
            rw [hnext₁_R0 hu0]
            have hsf := congrArg R (Quotient.sound
              (⟨(1 : ℤ), by rw [zpow_one]⟩ :
                SameCycle M.facePerm (dartIncl G V₁ u) (M.facePerm (dartIncl G V₁ u))))
            exact hsf.symm.trans hu0
          apply dartIncl_injective G V₁
          rw [hprev₁_R0 hn0, hnext₁_R0 hu0]
          exact Equiv.symm_apply_apply M.facePerm _
      right_inv := fun u ↦ by
        by_cases hu : u = d_ab₁ ∨ u = d_bc₁ ∨ u = d_cd₁ ∨ u = d_da₁
        · rcases hu with rfl | rfl | rfl | rfl
          · simp [next₁, prev₁, hd_ab_da.symm, hd_bc_da.symm, hd_cd_da.symm]
          · simp [next₁, prev₁, hd_ab_bc.symm]
          · simp [next₁, prev₁, hd_ab_bc.symm, hd_ab_cd.symm, hd_bc_cd.symm]
          · simp [next₁, prev₁, hd_ab_cd.symm, hd_bc_cd.symm, hd_ab_da.symm, hd_bc_da.symm,
              hd_cd_da.symm]
        · have hu0 : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 := (hR_G₁_iff u).2.mpr hu
          have hp0 : R (Quotient.mk _ (dartIncl G V₁ (prev₁ u))) = 0 := by
            rw [hprev₁_R0 hu0]
            have hsf := congrArg R
              (Quotient.sound (⟨(1 : ℤ), by
                rw [zpow_one]; exact Equiv.apply_symm_apply M.facePerm _⟩ :
                SameCycle M.facePerm (M.facePerm⁻¹ (dartIncl G V₁ u)) (dartIncl G V₁ u)))
            exact hsf.trans hu0
          apply dartIncl_injective G V₁
          rw [hnext₁_R0 hp0, hprev₁_R0 hu0]
          exact Equiv.apply_symm_apply M.facePerm _ }
  let ρ₁ : Perm G₁.Dart := φ₁ * G₁.dartSymmPerm
  have hface_eq : φ₁ = ρ₁ * G₁.dartSymmPerm := by
    apply Equiv.ext; intro u; simp [ρ₁]
  have hρ₁_fst : ∀ u : G₁.Dart, (ρ₁ u).fst = u.fst := by
    intro u; change (φ₁ u.symm).fst = u.fst
    rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u.symm))) with h0 | h1
    · have hinc := hnext₁_R0 h0
      have hfst : (dartIncl G V₁ (φ₁ u.symm)).fst =
          (M.facePerm (dartIncl G V₁ u).symm).fst := by
        change (dartIncl G V₁ (next₁ u.symm)).fst = _
        rw [hinc, dartIncl_symm]
      rw [dartIncl_fst, M.facePerm_apply, Dart.symm_symm, M.rot_fst, dartIncl_fst] at hfst
      exact Subtype.ext hfst
    · rcases (hR_G₁_iff u.symm).1.mp h1 with h | h | h | h
      · have hus : u.symm = d_ab₁ := h
        change (next₁ u.symm).fst = u.fst; rw [hus, hnext₁_ab]
        apply Subtype.ext; have hu' : u = d_ab₁.symm := by rw [← u.symm_symm, hus]
        rw [hu']; rfl
      · have hus : u.symm = d_bc₁ := h
        change (next₁ u.symm).fst = u.fst; rw [hus, hnext₁_bc]
        apply Subtype.ext; have hu' : u = d_bc₁.symm := by rw [← u.symm_symm, hus]
        rw [hu']; rfl
      · have hus : u.symm = d_cd₁ := h
        change (next₁ u.symm).fst = u.fst; rw [hus, hnext₁_cd]
        apply Subtype.ext; have hu' : u = d_cd₁.symm := by rw [← u.symm_symm, hus]
        rw [hu']; rfl
      · have hus : u.symm = d_da₁ := h
        change (next₁ u.symm).fst = u.fst; rw [hus, hnext₁_da]
        apply Subtype.ext; have hu' : u = d_da₁.symm := by rw [← u.symm_symm, hus]
        rw [hu']; rfl
  have hρ₁_R0_apply : ∀ u : G₁.Dart,
      R (Quotient.mk _ (dartIncl G V₁ u.symm)) = 0 →
      dartIncl G V₁ (ρ₁ u) = M.rot (dartIncl G V₁ u) := by
    intro u hs0
    change dartIncl G V₁ (next₁ u.symm) = M.rot (dartIncl G V₁ u)
    rw [hnext₁_R0 hs0, ← dartIncl_symm, M.facePerm_apply, Dart.symm_symm]
  have hρ₁_skip : ρ₁ d_ab₁.symm = d_bc₁ ∧ ρ₁ d_bc₁.symm = d_cd₁ ∧
      ρ₁ d_cd₁.symm = d_da₁ ∧ ρ₁ d_da₁.symm = d_ab₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change next₁ d_ab₁.symm.symm = d_bc₁; simp [next₁]
    · change next₁ d_bc₁.symm.symm = d_cd₁; simp [next₁, hd_ab_bc.symm]
    · change next₁ d_cd₁.symm.symm = d_da₁; simp [next₁, hd_ab_cd.symm, hd_bc_cd.symm]
    · change next₁ d_da₁.symm.symm = d_ab₁
      simp [next₁, hd_ab_da.symm, hd_bc_da.symm, hd_cd_da.symm]
  have hR_symm_eq_0 : ∀ {u : G₁.Dart}, R (Quotient.mk _ (dartIncl G V₁ u)) = 1 →
      R (Quotient.mk _ (dartIncl G V₁ u.symm)) = 0 := by
    intro u hu1
    rcases (hR_G₁_iff u).1.mp hu1 with rfl | rfl | rfl | rfl
    · exact hR_ba
    · exact hR_cb
    · exact hR_dc
    · exact hR_ad
  have hρ₁_sameCycle : ∀ u₁ u₂ : G₁.Dart, u₁.fst = u₂.fst → ρ₁.SameCycle u₁ u₂ := by
    let _ : Finite G₁.Dart := Finite.of_injective (dartIncl G V₁) (dartIncl_injective G V₁)
    have hrot_flip : ∀ z : G.Dart, R (Quotient.mk _ (M.rot z)) ≠ R (Quotient.mk _ z) ↔
        cQ s(z.fst, z.snd) := by
      intro z
      have hface_rot : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot z) =
          Quotient.mk _ z.symm :=
        Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
      rw [hface_rot]
      exact (hR_diff z).symm
    have hskip_step : ∀ {w : G₁.Dart},
        (w = d_ab₁.symm ∨ w = d_bc₁.symm ∨ w = d_cd₁.symm ∨ w = d_da₁.symm) →
        ∃ (k : ℕ) (w' : G₁.Dart), 1 ≤ k ∧
          (M.rot ^ k) (dartIncl G V₁ w) = dartIncl G V₁ w' ∧ w' = ρ₁ w ∧
          ∀ j : ℕ, 0 < j → j < k →
            R (Quotient.mk _ ((M.rot ^ j) (dartIncl G V₁ w))) = 1 := by
      intro w hw
      let d_nxt := ρ₁ w
      have hd_nxt : (d_nxt = d_bc₁ ∧ w = d_ab₁.symm) ∨ (d_nxt = d_cd₁ ∧ w = d_bc₁.symm) ∨
          (d_nxt = d_da₁ ∧ w = d_cd₁.symm) ∨ (d_nxt = d_ab₁ ∧ w = d_da₁.symm) := by
        rcases hw with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hρ₁_skip.1, rfl⟩
        · exact Or.inr (Or.inl ⟨hρ₁_skip.2.1, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hρ₁_skip.2.2.1, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hρ₁_skip.2.2.2, rfl⟩))
      have hsc := M.sameCycle_of_fst_eq (dartIncl G V₁ w) (dartIncl G V₁ d_nxt) (by
        rcases hd_nxt with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
          rw [h1, h2'] <;> rfl)
      have hne_wd : dartIncl G V₁ w ≠ dartIncl G V₁ d_nxt := fun heq ↦ by
        rcases hd_nxt with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [h2', h1] at heq
          exact absurd (hR_ba ▸ hR_bc ▸ congrArg (fun d ↦ R (Quotient.mk _ d)) heq) (by decide)
        · rw [h2', h1] at heq
          exact absurd (hR_cb ▸ hR_cd ▸ congrArg (fun d ↦ R (Quotient.mk _ d)) heq) (by decide)
        · rw [h2', h1] at heq
          exact absurd (hR_dc ▸ hR_da ▸ congrArg (fun d ↦ R (Quotient.mk _ d)) heq) (by decide)
        · rw [h2', h1] at heq
          exact absurd (hR_ad ▸ hR_ab ▸ congrArg (fun d ↦ R (Quotient.mk _ d)) heq) (by decide)
      have hk_pos : ∃ k : ℕ, 1 ≤ k ∧ (M.rot ^ k) (dartIncl G V₁ w) = dartIncl G V₁ d_nxt ∧
          ∀ j : ℕ, 0 < j → j < k → (M.rot ^ j) (dartIncl G V₁ w) ≠ dartIncl G V₁ d_nxt := by
        let S : Set ℕ := {k : ℕ | 0 < k ∧ (M.rot ^ k) (dartIncl G V₁ w) = dartIncl G V₁ d_nxt}
        have hSne : S.Nonempty := by
          obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
          refine ⟨n, ?_, hn⟩
          by_contra hn0; have hn' : n = 0 := by omega
          rw [hn', pow_zero, Perm.one_apply] at hn; exact hne_wd hn
        let k := Nat.find hSne; have hk_spec := Nat.find_spec hSne
        exact ⟨k, hk_spec.1, hk_spec.2, fun j hj0 hjk hjeq ↦ Nat.find_min hSne hjk ⟨hj0, hjeq⟩⟩
      obtain ⟨k, hk1, hkeq, hkmin⟩ := hk_pos
      refine ⟨k, d_nxt, hk1, hkeq, rfl, fun j hj0 hjk ↦ ?_⟩
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hjz : j = 0
        · subst hjz; rw [pow_one]
          have hw0 : R (Quotient.mk _ (dartIncl G V₁ w)) = 0 := by
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          have hcw : cQ s((dartIncl G V₁ w).fst, (dartIncl G V₁ w).snd) := by
            rcases hw with rfl | rfl | rfl | rfl
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          have hne := (hrot_flip (dartIncl G V₁ w)).mpr hcw
          rw [hw0] at hne; exact (zmod2_or_split _).resolve_left hne
        · have hj_IH : R (Quotient.mk _ ((M.rot ^ j) (dartIncl G V₁ w))) = 1 :=
            ih (by omega) (by omega)
          have hnot_c : ¬ cQ s(((M.rot ^ j) (dartIncl G V₁ w)).fst,
              ((M.rot ^ j) (dartIncl G V₁ w)).snd) := by
            intro hcj
            have hfst_j : ((M.rot ^ j) (dartIncl G V₁ w)).fst = (dartIncl G V₁ w).fst :=
              rot_pow_fst M (dartIncl G V₁ w) j
            have hj_eq_or : (M.rot ^ j) (dartIncl G V₁ w) = dartIncl G V₁ w ∨
                (M.rot ^ j) (dartIncl G V₁ w) = dartIncl G V₁ d_nxt := by
              have hof : ∀ {u₁ u₂ : G.Dart}, u₁.fst = u₂.fst →
                  s(u₁.fst, u₁.snd) = s(u₂.fst, u₂.snd) → u₁ = u₂ := fun {u₁} {u₂} hf hs ↦ by
                rcases Sym2.eq_iff.mp hs with ⟨h1, h2'⟩ | ⟨h1, _⟩
                · exact Dart.ext _ _ (Prod.ext h1 h2')
                · exact absurd (hf.symm.trans h1) u₂.adj.ne
              rcases hd_nxt with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rw [h1]
              · have hf : ((M.rot ^ j) (dartIncl G V₁ d_ab₁.symm)).fst = b := hfst_j
                rcases hcj with h | h | h | h
                · exact Or.inl (hof hfst_j (h.trans Sym2.eq_swap))
                · exact Or.inr (hof hfst_j h)
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hbc_ne
                  · exact absurd (hf.symm.trans h3') hbd_ne
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hbd_ne
                  · exact absurd (hf.symm.trans h3') hab_ne.symm
              · have hf : ((M.rot ^ j) (dartIncl G V₁ d_bc₁.symm)).fst = c := hfst_j
                rcases hcj with h | h | h | h
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hac_ne.symm
                  · exact absurd (hf.symm.trans h3') hbc_ne.symm
                · exact Or.inl (hof hfst_j (h.trans Sym2.eq_swap))
                · exact Or.inr (hof hfst_j h)
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hcd_ne
                  · exact absurd (hf.symm.trans h3') hac_ne.symm
              · have hf : ((M.rot ^ j) (dartIncl G V₁ d_cd₁.symm)).fst = d := hfst_j
                rcases hcj with h | h | h | h
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') had_ne.symm
                  · exact absurd (hf.symm.trans h3') hbd_ne.symm
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hbd_ne.symm
                  · exact absurd (hf.symm.trans h3') hcd_ne.symm
                · exact Or.inl (hof hfst_j (h.trans Sym2.eq_swap))
                · exact Or.inr (hof hfst_j h)
              · have hf : ((M.rot ^ j) (dartIncl G V₁ d_da₁.symm)).fst = a := hfst_j
                rcases hcj with h | h | h | h
                · exact Or.inr (hof hfst_j h)
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hab_ne
                  · exact absurd (hf.symm.trans h3') hac_ne
                · rcases Sym2.eq_iff.mp h with ⟨h3', _⟩ | ⟨h3', _⟩
                  · exact absurd (hf.symm.trans h3') hac_ne
                  · exact absurd (hf.symm.trans h3') had_ne
                · exact Or.inl (hof hfst_j (h.trans Sym2.eq_swap))
            rcases hj_eq_or with heq | heq
            · have hw0 : R (Quotient.mk _ (dartIncl G V₁ w)) = 0 := by
                rcases hw with rfl | rfl | rfl | rfl <;> assumption
              rw [heq, hw0] at hj_IH; exact absurd hj_IH (by decide)
            · exact hkmin j (by omega) (by omega) heq
          have heq_prev : R (Quotient.mk _ (M.rot ((M.rot ^ j) (dartIncl G V₁ w)))) =
              R (Quotient.mk _ ((M.rot ^ j) (dartIncl G V₁ w))) := by
            by_contra hne; exact hnot_c ((hrot_flip _).mp hne)
          rw [pow_succ', Perm.mul_apply, heq_prev, hj_IH]
    have hto_R0 : ∀ u : G₁.Dart, ∃ v : G₁.Dart, v.fst = u.fst ∧
        R (Quotient.mk _ (dartIncl G V₁ v)) = 0 ∧ ρ₁.SameCycle u v := by
      intro u
      rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u))) with h0 | h1
      · exact ⟨u, rfl, h0, SameCycle.refl ρ₁ u⟩
      · have hinc := hρ₁_R0_apply u (hR_symm_eq_0 h1)
        exact ⟨ρ₁ u, hρ₁_fst u, by
          have hc_u : cQ s((dartIncl G V₁ u).fst, (dartIncl G V₁ u).snd) := by
            rcases (hR_G₁_iff u).1.mp h1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hne := (hrot_flip (dartIncl G V₁ u)).mpr hc_u
          rw [hinc]; rw [h1] at hne; exact (zmod2_or_split _).resolve_right hne,
          ⟨1, by rw [zpow_one]⟩⟩
    have hcyc_R0 : ∀ u₁ u₂ : G₁.Dart, u₁.fst = u₂.fst →
        R (Quotient.mk _ (dartIncl G V₁ u₁)) = 0 →
        R (Quotient.mk _ (dartIncl G V₁ u₂)) = 0 →
        ρ₁.SameCycle u₁ u₂ := by
      intro u₁ u₂ hfst hu₁0 hu₂0
      have hsc := M.sameCycle_of_fst_eq (dartIncl G V₁ u₁) (dartIncl G V₁ u₂) (by simp [hfst])
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      suffices h : ∀ (m : ℕ) (w : G₁.Dart),
          R (Quotient.mk _ (dartIncl G V₁ w)) = 0 →
          (M.rot ^ m) (dartIncl G V₁ w) = dartIncl G V₁ u₂ →
          ρ₁.SameCycle w u₂ from h n u₁ hu₁0 hn
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro w hw0 hw
        rcases m with _ | m
        · rw [pow_zero, Perm.one_apply] at hw; rw [dartIncl_injective G V₁ hw]
        · by_cases hskip : w = d_ab₁.symm ∨ w = d_bc₁.symm ∨ w = d_cd₁.symm ∨ w = d_da₁.symm
          · obtain ⟨k, w', hk1, hkeq, hw'_eq, hR1_arc⟩ := hskip_step hskip
            have hkle : k ≤ m + 1 := by
              by_contra hlt
              have hR1 := hR1_arc (m + 1) (by omega) (by omega)
              rw [hw, hu₂0] at hR1; exact absurd hR1 (by decide)
            have hrem : (M.rot ^ (m + 1 - k)) (dartIncl G V₁ w') = dartIncl G V₁ u₂ := by
              rw [← hkeq, ← Perm.mul_apply, ← pow_add, show m + 1 - k + k = m + 1 by omega]
              exact hw
            have hsc_w' : ρ₁.SameCycle w w' := by rw [hw'_eq]; exact ⟨1, by rw [zpow_one]⟩
            rcases Nat.eq_zero_or_pos (m + 1 - k) with hzero | hpos
            · rw [hzero, pow_zero, Perm.one_apply] at hrem
              rw [dartIncl_injective G V₁ hrem] at hsc_w'; exact hsc_w'
            · have hw'1 : R (Quotient.mk _ (dartIncl G V₁ w')) = 1 := by
                rw [hw'_eq]
                rcases hskip with rfl | rfl | rfl | rfl
                · rw [hρ₁_skip.1]; exact hR_bc
                · rw [hρ₁_skip.2.1]; exact hR_cd
                · rw [hρ₁_skip.2.2.1]; exact hR_da
                · rw [hρ₁_skip.2.2.2]; exact hR_ab
              have hstep_w' : dartIncl G V₁ (ρ₁ w') = M.rot (dartIncl G V₁ w') := by
                change dartIncl G V₁ (next₁ w'.symm) = M.rot (dartIncl G V₁ w')
                rw [hnext₁_R0 (hR_symm_eq_0 hw'1), ← dartIncl_symm, M.facePerm_apply,
                  Dart.symm_symm]
              have hR_step : R (Quotient.mk _ (dartIncl G V₁ (ρ₁ w'))) = 0 := by
                have hc_w' : cQ s((dartIncl G V₁ w').fst, (dartIncl G V₁ w').snd) := by
                  rw [hw'_eq]
                  rcases hskip with rfl | rfl | rfl | rfl
                  · rw [hρ₁_skip.1]; exact Or.inr (Or.inl rfl)
                  · rw [hρ₁_skip.2.1]; exact Or.inr (Or.inr (Or.inl rfl))
                  · rw [hρ₁_skip.2.2.1]; exact Or.inr (Or.inr (Or.inr rfl))
                  · rw [hρ₁_skip.2.2.2]; exact Or.inl rfl
                have hne := (hrot_flip _).mpr hc_w'
                rw [← hstep_w', hw'1] at hne; exact (zmod2_or_split _).resolve_right hne
              have hrem' : (M.rot ^ (m + 1 - k - 1)) (dartIncl G V₁ (ρ₁ w')) =
                  dartIncl G V₁ u₂ := by
                rw [hstep_w', ← Perm.mul_apply, ← pow_succ,
                  show m + 1 - k - 1 + 1 = m + 1 - k by omega]
                exact hrem
              have hrec := ih (m + 1 - k - 1) (by omega) (ρ₁ w') hR_step hrem'
              exact hsc_w'.trans (Perm.SameCycle.trans ⟨(1 : ℤ), by rw [zpow_one]⟩ hrec)
          · push Not at hskip
            have hs0 : R (Quotient.mk _ (dartIncl G V₁ w.symm)) = 0 :=
              (hR_G₁_iff w.symm).2.mpr fun h ↦ by
                rcases h with h | h | h | h
                · exact hskip.1 (by rw [← w.symm_symm, h])
                · exact hskip.2.1 (by rw [← w.symm_symm, h])
                · exact hskip.2.2.1 (by rw [← w.symm_symm, h])
                · exact hskip.2.2.2 (by rw [← w.symm_symm, h])
            have hstep := hρ₁_R0_apply w hs0
            have hnxt0 : R (Quotient.mk _ (dartIncl G V₁ (ρ₁ w))) = 0 := by
              rw [hstep]
              have hface_rot : Quotient.mk (SameCycle.setoid M.facePerm)
                  (M.rot (dartIncl G V₁ w)) = Quotient.mk _ (dartIncl G V₁ w).symm :=
                Quotient.sound
                  (SameCycle.symm ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
              rw [hface_rot]
              have hnot_w := (hR_G₁_iff w).2.mp hw0
              have hnot_c : ¬ cQ s((dartIncl G V₁ w).fst, (dartIncl G V₁ w).snd) := by
                rintro (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · exact hnot_w (Or.inl (dartIncl_injective G V₁ (Dart.ext _ _ (Prod.ext h1 h2'))))
                · exact hskip.1 (dartIncl_injective G V₁ (Dart.ext _ _ (Prod.ext h1 h2')))
                · exact hnot_w (Or.inr (Or.inl (dartIncl_injective G V₁
                    (Dart.ext _ _ (Prod.ext h1 h2')))))
                · exact hskip.2.1 (dartIncl_injective G V₁ (Dart.ext _ _ (Prod.ext h1 h2')))
                · exact hnot_w (Or.inr (Or.inr (Or.inl (dartIncl_injective G V₁
                    (Dart.ext _ _ (Prod.ext h1 h2'))))))
                · exact hskip.2.2.1 (dartIncl_injective G V₁ (Dart.ext _ _ (Prod.ext h1 h2')))
                · exact hnot_w (Or.inr (Or.inr (Or.inr (dartIncl_injective G V₁
                    (Dart.ext _ _ (Prod.ext h1 h2'))))))
                · exact hskip.2.2.2 (dartIncl_injective G V₁ (Dart.ext _ _ (Prod.ext h1 h2')))
              exact (hR_same_of_not_cQ (dartIncl G V₁ w) hnot_c).trans hw0
            have hrem : (M.rot ^ m) (dartIncl G V₁ (ρ₁ w)) = dartIncl G V₁ u₂ := by
              rw [hstep, ← Perm.mul_apply, ← pow_succ]; exact hw
            exact (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩).symm.trans
              (ih m (by omega) (ρ₁ w) hnxt0 hrem)
    intro u₁ u₂ hfst
    obtain ⟨v₁, hv₁_fst, hv₁0, hsc₁⟩ := hto_R0 u₁
    obtain ⟨v₂, hv₂_fst, hv₂0, hsc₂⟩ := hto_R0 u₂
    exact hsc₁.trans ((hcyc_R0 v₁ v₂ (hv₁_fst.trans (hfst.trans hv₂_fst.symm)) hv₁0 hv₂0).trans
      hsc₂.symm)
  have hcard_rot : TauCeti.orbitCount ρ₁ = Nat.card V₁ := by
    have hz : ∀ (m : ℤ) (u : G₁.Dart), ((ρ₁ ^ m) u).fst = u.fst := fun m ↦
      Int.induction_on m (fun _ ↦ rfl)
        (fun n ih u ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hρ₁_fst])
        (fun n ih u ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          have h := hρ₁_fst (ρ₁⁻¹ u)
          have hinv : ρ₁ (ρ₁⁻¹ u) = u := by simp
          rw [hinv] at h; exact h.symm)
    let φV : Quotient (SameCycle.setoid ρ₁) → V₁ :=
      Quotient.lift (fun u : G₁.Dart ↦ u.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hz]
    have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact Quotient.sound (hρ₁_sameCycle x y h)
    have hsurj : Function.Surjective φV := fun v ↦ by
      let _ : Nontrivial V₁ := ⟨⟨⟨a, ha₁⟩, ⟨b, hb₁⟩, fun h ↦ hab_ne (congrArg Subtype.val h)⟩⟩
      obtain ⟨w, hvw⟩ := no_isolated_of_connected (h2_V₁.connected (by decide)) v
      exact ⟨Quotient.mk _ ⟨(v, w), hvw⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩)]
  have hφ₁_R0 : ∀ {z : G₁.Dart}, R (Quotient.mk _ (dartIncl G V₁ z)) = 0 → ∀ k : ℕ,
      dartIncl G V₁ ((φ₁ ^ k) z) = (M.facePerm ^ k) (dartIncl G V₁ z) ∧
      R (Quotient.mk _ (dartIncl G V₁ ((φ₁ ^ k) z))) = 0 := by
    intro z hz k
    induction k with
    | zero => exact ⟨rfl, hz⟩
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      have hinc : dartIncl G V₁ (φ₁ ((φ₁ ^ k) z)) =
          M.facePerm ((M.facePerm ^ k) (dartIncl G V₁ z)) := by
        change dartIncl G V₁ (next₁ ((φ₁ ^ k) z)) = _
        rw [hnext₁_R0 ih.2, ih.1]
      refine ⟨hinc, ?_⟩
      rw [hinc]
      have hsc : Quotient.mk (SameCycle.setoid M.facePerm)
          (M.facePerm ((M.facePerm ^ k) (dartIncl G V₁ z))) =
          Quotient.mk _ (dartIncl G V₁ ((φ₁ ^ k) z)) := by
        rw [ih.1]; exact Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one]⟩)
      rw [hsc]; exact ih.2
  have hψ_none : ∀ {u : G₁.Dart}, R (Quotient.mk _ (dartIncl G V₁ u)) = 1 →
      Quotient.mk (SameCycle.setoid φ₁) u = Quotient.mk _ d_ab₁ := by
    intro u hu
    rcases (hR_G₁_iff u).1.mp hu with rfl | rfl | rfl | rfl
    · rfl
    · exact Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one]; exact hnext₁_ab⟩)
    · exact Quotient.sound (SameCycle.symm
        ⟨(2 : ℕ), by
          rw [zpow_natCast, pow_two, Perm.mul_apply]
          change next₁ (next₁ d_ab₁) = d_cd₁; rw [hnext₁_ab, hnext₁_bc]⟩)
    · exact Quotient.sound ⟨1, by rw [zpow_one]; exact hnext₁_da⟩
  have hcard_face_eq : TauCeti.orbitCount φ₁ =
      Nat.card {q : Quotient (SameCycle.setoid M.facePerm) | R q = 0} + 1 := by
    let F0 := {q : Quotient (SameCycle.setoid M.facePerm) | R q = 0}
    let ψ : Option F0 → Quotient (SameCycle.setoid φ₁) := fun o ↦
      match o with
      | none => Quotient.mk _ d_ab₁
      | some ⟨q, _⟩ => Quotient.liftOn q
          (fun z ↦ if h : R (Quotient.mk _ z) = 0 then Quotient.mk _ (lift₁ z h)
                   else Quotient.mk _ d_ab₁)
          (fun z₁ z₂ hsc ↦ by
            have hz12 : Quotient.mk (SameCycle.setoid M.facePerm) z₁ = Quotient.mk _ z₂ :=
              Quotient.sound hsc
            by_cases h1 : R (Quotient.mk _ z₁) = 0 <;> by_cases h2'' : R (Quotient.mk _ z₂) = 0 <;>
              simp only [h1, h2'', ↓reduceDIte]
            · apply Quotient.sound
              obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
              refine ⟨(n : ℤ), ?_⟩
              rw [zpow_natCast]
              apply dartIncl_injective G V₁
              rw [(hφ₁_R0 (show R (Quotient.mk _ (dartIncl G V₁ (lift₁ z₁ h1))) = 0
                from h1) n).1]
              exact hn
            · exact (h2'' (hz12 ▸ h1)).elim
            · exact (h1 (hz12.symm ▸ h2'')).elim)
    have hsurj : Function.Surjective ψ := fun p ↦ by
      induction p using Quotient.inductionOn with | _ u =>
      rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u))) with h0 | h1
      · refine ⟨some ⟨Quotient.mk _ (dartIncl G V₁ u), h0⟩, ?_⟩
        change (if h : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 then
          Quotient.mk _ (lift₁ (dartIncl G V₁ u) h) else _) = _
        simp only [h0, ↓reduceDIte]
        have hu_lift : lift₁ (dartIncl G V₁ u) h0 = u := dartIncl_injective G V₁ rfl
        rw [hu_lift]
      · exact ⟨none, (hψ_none h1).symm⟩
    have hinj : Function.Injective ψ := by
      intro x y hxy
      rcases x with _ | ⟨qx, hqx⟩ <;> rcases y with _ | ⟨qy, hqy⟩
      · rfl
      · exfalso
        induction qy using Quotient.inductionOn with | _ z =>
        have hqz : R (Quotient.mk _ z) = 0 := hqy
        have hxy' : Quotient.mk (SameCycle.setoid φ₁) d_ab₁ =
            Quotient.mk (SameCycle.setoid φ₁) (lift₁ z hqz) := by
          change Quotient.mk _ d_ab₁ =
            (if h : R (Quotient.mk _ z) = 0 then Quotient.mk _ (lift₁ z h) else _) at hxy
          simpa [hqz] using hxy
        let h_ex := (Quotient.exact hxy'.symm).exists_nat_pow_eq
        have hbad := (hφ₁_R0 (show R (Quotient.mk _ (dartIncl G V₁ (lift₁ z hqz))) = 0
          from hqz) h_ex.choose).2
        rw [h_ex.choose_spec] at hbad
        change R (Quotient.mk _ d_abG) = 0 at hbad
        rw [hR_ab] at hbad; exact absurd hbad (by decide)
      · exfalso
        induction qx using Quotient.inductionOn with | _ z =>
        have hqz : R (Quotient.mk _ z) = 0 := hqx
        have hxy' : Quotient.mk (SameCycle.setoid φ₁) (lift₁ z hqz) =
            Quotient.mk (SameCycle.setoid φ₁) d_ab₁ := by
          change (if h : R (Quotient.mk _ z) = 0 then Quotient.mk _ (lift₁ z h) else _) =
            Quotient.mk _ d_ab₁ at hxy
          simpa [hqz] using hxy
        obtain ⟨n, hn⟩ := (Quotient.exact hxy').exists_nat_pow_eq
        have hbad := (hφ₁_R0 (show R (Quotient.mk _ (dartIncl G V₁ (lift₁ z hqz))) = 0
          from hqz) n).2
        rw [hn] at hbad
        change R (Quotient.mk _ d_abG) = 0 at hbad
        rw [hR_ab] at hbad; exact absurd hbad (by decide)
      · congr 1; apply Subtype.ext
        induction qx using Quotient.inductionOn with | _ zx =>
        induction qy using Quotient.inductionOn with | _ zy =>
        have hqzx : R (Quotient.mk _ zx) = 0 := hqx
        have hqzy : R (Quotient.mk _ zy) = 0 := hqy
        have hxy' : Quotient.mk (SameCycle.setoid φ₁) (lift₁ zx hqzx) =
            Quotient.mk (SameCycle.setoid φ₁) (lift₁ zy hqzy) := by
          change (if h : R (Quotient.mk _ zx) = 0 then Quotient.mk _ (lift₁ zx h) else _) =
            (if h : R (Quotient.mk _ zy) = 0 then Quotient.mk _ (lift₁ zy h) else _) at hxy
          simpa [hqzx, hqzy] using hxy
        obtain ⟨n, hn⟩ := (Quotient.exact hxy').exists_nat_pow_eq
        apply Quotient.sound; refine ⟨(n : ℤ), ?_⟩
        have hstep := (hφ₁_R0 (show R (Quotient.mk _ (dartIncl G V₁ (lift₁ zx hqzx))) = 0
          from hqzx) n).1
        rw [hn] at hstep
        exact zpow_natCast M.facePerm n ▸ hstep.symm
    have hcard := Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)
    let eOpt : Option F0 ≃ F0 ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit F0
    have hopt : Nat.card (Option F0) = Nat.card F0 + 1 := by
      rw [Nat.card_congr eOpt, Nat.card_sum]; simp
    rw [TauCeti.orbitCount_def, ← hcard, hopt]
  have hinner_pow3 : ∀ u : G₁.Dart, ¬ φ₁.SameCycle u d_ab₁ → (φ₁ ^ 3) u = u := by
    intro u hu
    have hu0 : R (Quotient.mk _ (dartIncl G V₁ u)) = 0 := by
      rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u))) with h0 | h1
      · exact h0
      · exfalso; apply hu; exact Quotient.exact (hψ_none h1)
    apply dartIncl_injective G V₁
    rw [(hφ₁_R0 hu0 3).1]
    have h3 := facePerm_pow_minimalPeriod M (dartIncl G V₁ u)
    rwa [hM.2.2 _] at h3
  have hdart_eq_add : Nat.card G₁.Dart =
      Nat.card {z : G.Dart | R (Quotient.mk _ z) = 0} + 4 := by
    let D0 := {z : G.Dart | R (Quotient.mk _ z) = 0}
    let f4 : Fin 4 → G₁.Dart := fun i ↦
      match i with | 0 => d_ab₁ | 1 => d_bc₁ | 2 => d_cd₁ | 3 => d_da₁
    have hf4_R1 : ∀ i : Fin 4, R (Quotient.mk _ (dartIncl G V₁ (f4 i))) = 1 := fun i ↦ by
      fin_cases i
      · exact hR_ab
      · exact hR_bc
      · exact hR_cd
      · exact hR_da
    have hf4_inj : Function.Injective f4 := fun i₁ i₂ h ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> first
        | rfl
        | exact absurd h hd_ab_bc | exact absurd h hd_ab_cd | exact absurd h hd_ab_da
        | exact absurd h hd_ab_bc.symm | exact absurd h hd_bc_cd | exact absurd h hd_bc_da
        | exact absurd h hd_ab_cd.symm | exact absurd h hd_bc_cd.symm | exact absurd h hd_cd_da
        | exact absurd h hd_ab_da.symm | exact absurd h hd_bc_da.symm | exact absurd h hd_cd_da.symm
    let χ : D0 ⊕ Fin 4 → G₁.Dart := Sum.elim (fun ⟨z, hz⟩ ↦ lift₁ z hz) f4
    have hinj : Function.Injective χ := by
      rintro (⟨z₁, hz₁⟩ | i₁) (⟨z₂, hz₂⟩ | i₂) h
      · congr 1; apply Subtype.ext; exact congrArg (dartIncl G V₁) h
      · exfalso
        have hz' := congrArg (fun u : G₁.Dart ↦ R (Quotient.mk _ (dartIncl G V₁ u))) h
        change R (Quotient.mk _ z₁) = R (Quotient.mk _ (dartIncl G V₁ (f4 i₂))) at hz'
        rw [hz₁, hf4_R1 i₂] at hz'; exact absurd hz' (by decide)
      · exfalso
        have hz' := congrArg (fun u : G₁.Dart ↦ R (Quotient.mk _ (dartIncl G V₁ u))) h
        change R (Quotient.mk _ (dartIncl G V₁ (f4 i₁))) = R (Quotient.mk _ z₂) at hz'
        rw [hz₂, hf4_R1 i₁] at hz'; exact absurd hz' (by decide)
      · exact congrArg Sum.inr (hf4_inj h)
    have hsurj : Function.Surjective χ := fun u ↦ by
      rcases zmod2_or_split (R (Quotient.mk _ (dartIncl G V₁ u))) with h0 | h1
      · exact ⟨Sum.inl ⟨dartIncl G V₁ u, h0⟩, dartIncl_injective G V₁ rfl⟩
      · rcases (hR_G₁_iff u).1.mp h1 with rfl | rfl | rfl | rfl
        · exact ⟨Sum.inr 0, rfl⟩
        · exact ⟨Sum.inr 1, rfl⟩
        · exact ⟨Sum.inr 2, rfl⟩
        · exact ⟨Sum.inr 3, rfl⟩
    have hcard := Nat.card_congr (Equiv.ofBijective χ ⟨hinj, hsurj⟩)
    rw [Nat.card_sum, Nat.card_fin] at hcard; exact hcard.symm
  exact ⟨{
    V_side := V₁, rot := ρ₁, facePerm := φ₁, facePerm_eq := hface_eq, rot_fst := hρ₁_fst,
    sameCycle_of_fst_eq := hρ₁_sameCycle, conn2 := h2_V₁, d_ab := d_ab₁, d_bc := d_bc₁,
    d_cd := d_cd₁, d_da := d_da₁, d_ab_fst := rfl, d_ab_snd := rfl, d_bc_fst := rfl,
    d_bc_snd := rfl, d_cd_fst := rfl, d_cd_snd := rfl, d_da_fst := rfl, d_da_snd := rfl,
    fp1 := hnext₁_ab, fp2 := hnext₁_bc, fp3 := hnext₁_cd, fp4 := hnext₁_da,
    inner_pow3 := hinner_pow3, lt_card := hlt₁, V_side_eq := rfl, card_rot := hcard_rot,
    card_face_eq := hcard_face_eq, dart_eq_add := hdart_eq_add }⟩


end FourCyclePre

end Papers.arxiv_2309_09999
