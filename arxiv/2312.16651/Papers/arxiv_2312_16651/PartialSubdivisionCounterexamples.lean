module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.PartialSubdivision

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Boundary Counterexamples for Partial and Full $H$-Subdivision Statements

This module formalizes genuine-carrier counterexamples for three boundary omissions in Section 2 of
`arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I. Hoekstra-Mendoza,
Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean axioms. The
corresponding repaired theorems live in `PartialSubdivision`.

## Main declarations

- `Papers.arxiv_2312_16651.exists_counterexample_no_admitsHKernelSubdivision_bot`
- `Papers.arxiv_2312_16651.exists_counterexample_literal_fullHSubdivision`
- `Papers.arxiv_2312_16651.exists_counterexample_literal_lemma5`

## Source correspondence

- `\label{HRRsub}` (lines 820–822): `exists_counterexample_no_admitsHKernelSubdivision_bot`
  (repaired in `hKernelSubdivisionNumber_le_arcCount_of_exists_adj`).
- `\label{Hsubdivision}` (lines 816–818): `exists_counterexample_literal_fullHSubdivision`
  (repaired in `FullHSubdivision.hasHKernel`).
- `\label{5}` (lines 910–946): `exists_counterexample_literal_lemma5`
  (repaired in `PartialHSubdivision.exists_repaired_step_of_asym_seq`).
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Boundary Counterexamples -/

section BoundaryCounterexamples
variable {V C : Type*}

/-- **Counterexample when $A(H) = \emptyset$**: on the directed $3$-cycle $C_3$ (`Fin 3`) with the
empty color digraph $H = \bot$, no arc subset $\Lambda \subseteq A(C_3)$ admits an $H$-subdivision
with an $H$-kernel by walks (`¬ ∃ Λ, AdmitsHKernelSubdivision ⊥ Dc Λ`). -/
theorem exists_counterexample_no_admitsHKernelSubdivision_bot :
    ∃ Dc : HColoredDigraph (Fin 3) Unit, Dc.digraph.IsLoopless ∧
      ¬ ∃ Λ : Set (Fin 3 × Fin 3), AdmitsHKernelSubdivision (⊥ : Digraph Unit) Dc Λ := by
  let Dc : HColoredDigraph (Fin 3) Unit := ⟨⟨fun u v ↦ v = u + 1⟩, fun _ _ ↦ ()⟩
  have hloop : Dc.digraph.IsLoopless := fun u hu ↦ by fin_cases u <;> simp [Dc] at hu
  refine ⟨Dc, hloop, fun ⟨Λ, hadm⟩ ↦ ?_⟩
  rw [admitsHKernelSubdivision_def] at hadm
  obtain ⟨c₁, c₂, hcol_adj, hK⟩ := hadm
  by_cases hne : Nonempty ↥(Λ ∩ Dc.digraph.arcSet)
  · obtain ⟨e⟩ := hne; exact hcol_adj e
  · have hempty : IsEmpty ↥(Λ ∩ Dc.digraph.arcSet) := not_nonempty_iff.mp hne
    let eV : Fin 3 ≃ Fin 3 ⊕ ↥(Λ ∩ Dc.digraph.arcSet) :=
      ⟨Sum.inl, fun x ↦ match x with | .inl u => u | .inr e => hempty.elim e,
        fun _ ↦ rfl, fun x ↦ match x with | .inl _ => rfl | .inr e => hempty.elim e⟩
    have hadj_eq : ∀ u v : Fin 3, Dc.digraph.Adj u v ↔
        (subdivideArcs Dc.digraph Λ).Adj (eV u) (eV v) := fun u v ↦ by
      change Dc.digraph.Adj u v ↔ (subdivideArcs Dc.digraph Λ).Adj (.inl u) (.inl v)
      rw [subdivideArcs_adj_inl_inl]
      exact ⟨fun huv ↦ ⟨huv, fun hΛ ↦ hempty.false ⟨(u, v), hΛ, huv⟩⟩, fun h ↦ h.1⟩
    obtain ⟨N, hN⟩ :=
      hasHKernel_iff.mp ((hasHKernel_congr_equiv eV hadj_eq fun _ _ _ ↦ rfl).mpr hK)
    obtain ⟨hind, habs⟩ := Dc.digraph.isKernelSet_iff_sdiff.mp ((isHKernel_bot_iff hloop).mp hN)
    have hind' := Dc.digraph.isIndepSet_iff.mp hind
    by_cases h0 : (0 : Fin 3) ∈ N
    · have h1 : (1 : Fin 3) ∉ N := fun h1 ↦ hind' h0 h1 (rfl : (1 : Fin 3) = 0 + 1)
      have h2 : (2 : Fin 3) ∉ N := fun h2 ↦ hind' h2 h0 (rfl : (0 : Fin 3) = 2 + 1)
      obtain ⟨w, hwN, h1w⟩ := habs _ h1
      change w = 2 at h1w; subst h1w; exact h2 hwN
    · obtain ⟨w, hwN, h0w⟩ := habs _ h0
      change w = 1 at h0w; subst h0w
      have h2 : (2 : Fin 3) ∉ N := fun h2 ↦ hind' hwN h2 (rfl : (2 : Fin 3) = 1 + 1)
      obtain ⟨z, hzN, h2z⟩ := habs _ h2
      change z = 0 at h2z; subst h2z; exact h0 hzN

private lemma exists_first_last_color_le {W : Type*} [Preorder C] {H : Digraph C}
    (hmono : ∀ c₁ c₂ : C, H.Adj c₁ c₂ → c₁ ≤ c₂) {Dc : HColoredDigraph W C}
    {L : List W} {u v : W} (hL : IsHWalkFromTo H Dc L u v) :
    ∃ w p : W, Dc.digraph.Adj u w ∧ Dc.digraph.Adj p v ∧ Dc.color u w ≤ Dc.color p v := by
  have haux : ∀ (x y : W) (rest : List W), (x :: y :: rest).IsChain Dc.digraph.Adj →
      IsHColorChain H Dc.color (x :: y :: rest) → (x :: y :: rest).getLast? = some v →
      ∃ p : W, Dc.digraph.Adj x y ∧ Dc.digraph.Adj p v ∧ Dc.color x y ≤ Dc.color p v := by
    intro x y rest; induction rest generalizing x y with
    | nil =>
      intro hch _ hlt
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      exact ⟨x, (List.isChain_cons_cons.mp hch).1, (List.isChain_cons_cons.mp hch).1, le_rfl⟩
    | cons z tl ih =>
      intro hch hcol hlt
      obtain ⟨hc, hcol'⟩ := isHColorChain_cons_cons_cons H Dc.color x y z tl |>.mp hcol
      obtain ⟨p, _, hpv, hle⟩ :=
        ih y z (List.isChain_cons_cons.mp hch).2 hcol' (by simpa using hlt)
      exact ⟨p, (List.isChain_cons_cons.mp hch).1, hpv, (hmono _ _ hc).trans hle⟩
  obtain ⟨w, rest, heq, hlt⟩ := exists_second_tail_of_isHWalkFromTo hL
  obtain ⟨_, hch, hcol⟩ := isHWalk_iff.mp (heq ▸ (isHWalkFromTo_iff.mp hL).1)
  obtain ⟨p, huw, hpv, hle⟩ := haux u w rest hch hcol hlt
  exact ⟨w, p, huw, hpv, hle⟩

private lemma isHWalkFromTo_three {W : Type*} {H : Digraph C} {Dc : HColoredDigraph W C}
    {x y z : W} (hxy : Dc.digraph.Adj x y) (hyz : Dc.digraph.Adj y z)
    (hcol : H.Adj (Dc.color x y) (Dc.color y z)) : IsHWalkFromTo H Dc [x, y, z] x z :=
  isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp,
    List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hyz, List.isChain_singleton z⟩⟩,
    isHColorChain_cons_cons_cons H Dc.color x y z [] |>.mpr
      ⟨hcol, isHColorChain_pair H Dc.color y z⟩⟩, rfl, rfl⟩

/-- **Counterexample when outgoing colors are bounded only on $D$ rather than $S_H(D)$**: there
exist a color digraph `H`, an infinite loopless $H$-colored digraph `Dc` without infinite outward
paths satisfying `|(outColorSet Dc v)| ≤ 1` for every vertex `v`, and a full $H$-subdivision
`S : FullHSubdivision H Dc` such that `S.toHColoredDigraph` admits no $H$-kernel by walks. -/
theorem exists_counterexample_literal_fullHSubdivision :
    ∃ (H : Digraph ℕ) (Dc : HColoredDigraph (Option (Option ℕ)) ℕ)
      (S : FullHSubdivision H Dc),
      Dc.digraph.IsLoopless ∧ ¬ HasInfiniteOutwardPath Dc.digraph ∧
      Set.Infinite (Set.univ : Set (Option (Option ℕ))) ∧
      (∀ v : Option (Option ℕ), (outColorSet Dc v).Finite ∧ (outColorSet Dc v).ncard ≤ 1) ∧
      ¬ HasHKernel H S.toHColoredDigraph := by
  let H : Digraph ℕ := ⟨(· < ·)⟩
  let Dc : HColoredDigraph (Option (Option ℕ)) ℕ :=
    ⟨⟨fun u v ↦ (u = none ∧ v ≠ none) ∨ ∃ n : ℕ, u = some (some n) ∧ v = none⟩, fun _ _ ↦ 0⟩
  let S : FullHSubdivision H Dc :=
    { firstColor := fun e ↦ match e.1.1 with
        | none => match e.1.2 with | some (some n) => 4 * n + 2 | _ => 0
        | some none => 0
        | some (some n) => 4 * n + 4
      secondColor := fun e ↦ match e.1.1 with
        | none => match e.1.2 with | some (some n) => 4 * n + 3 | _ => 1
        | some none => 1
        | some (some n) => 4 * n + 5
      adj_color := fun e ↦ by
        rcases e with ⟨⟨_ | _ | n, _ | _ | m⟩, _⟩ <;> dsimp [H] <;> omega }
  have hloop : Dc.digraph.IsLoopless := by
    rintro u (⟨rfl, h⟩ | ⟨_, rfl, h⟩); · exact h rfl
    · nomatch h
  have hnoRay : ¬ HasInfiniteOutwardPath Dc.digraph := fun hray ↦ by
    obtain ⟨f, hinj, hadj⟩ := hasInfiniteOutwardPath_iff.mp hray
    have hnot_sn : ∀ i : ℕ, f i ≠ some none := fun i h ↦ by
      rcases hadj i with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h] at h1
    have hstep0 : ∀ i : ℕ, f i = none → ∃ n : ℕ, f (i + 1) = some (some n) := fun i hi ↦ by
      rcases hadj i with ⟨_, hv⟩ | ⟨_, h1, _⟩
      · rcases hf1 : f (i + 1) with _ | _ | n
        · exact (hv hf1).elim
        · exact (hnot_sn (i + 1) hf1).elim
        · exact ⟨n, rfl⟩
      · simp [hi] at h1
    have hstep2 : ∀ (i n : ℕ), f i = some (some n) → f (i + 1) = none := fun i n hi ↦ by
      rcases hadj i with ⟨h1, _⟩ | ⟨_, _, hv⟩ <;> [simp [hi] at h1; exact hv]
    rcases hf0 : f 0 with _ | _ | n
    · obtain ⟨m, hf1⟩ := hstep0 0 hf0
      exact absurd (hinj (hf0.trans (hstep2 1 m hf1).symm)) (by decide)
    · exact hnot_sn 0 hf0
    · have hf1 := hstep2 0 n hf0
      obtain ⟨m, hf2⟩ := hstep0 1 hf1
      exact absurd (hinj (hf1.trans (hstep2 2 m hf2).symm)) (by decide)
  have hinf : Set.Infinite (Set.univ : Set (Option (Option ℕ))) := by
    have : Infinite (Option (Option ℕ)) :=
      Infinite.of_injective (fun n : ℕ ↦ some (some n)) fun _ _ h ↦ by
        injection h with h'; injection h'
    exact Set.infinite_univ
  have hout : ∀ v : Option (Option ℕ), (outColorSet Dc v).Finite ∧ (outColorSet Dc v).ncard ≤ 1 :=
    fun v ↦ by
      have hsub : outColorSet Dc v ⊆ ({0} : Set ℕ) := fun b hb ↦ by
        obtain ⟨_, _, rfl⟩ := mem_outColorSet_iff.mp hb; rfl
      exact ⟨(Set.finite_singleton 0).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)⟩
  refine ⟨H, Dc, S, hloop, hnoRay, hinf, hout, fun hK ↦ ?_⟩
  let R := S.toPartialHSubdivision
  let gArc : ↥Dc.digraph.arcSet := ⟨(none, some none), Or.inl ⟨rfl, by simp⟩⟩
  let eArc : ℕ → ↥Dc.digraph.arcSet := fun n ↦ ⟨(none, some (some n)), Or.inl ⟨rfl, by simp⟩⟩
  let fArc : ℕ → ↥Dc.digraph.arcSet := fun n ↦ ⟨(some (some n), none), Or.inr ⟨n, rfl, rfl⟩⟩
  let inY : ℕ → R.Vertex → Prop :=
    fun n z ↦ z = .inr (eArc n) ∨ z = .inl (some (some n)) ∨ z = .inr (fArc n)
  have he_y : ∀ k : ℕ, HReach H R.toHColoredDigraph (.inr (eArc k)) (.inl (some (some k))) :=
    fun k ↦ HReach.of_adj H (R.adj_inr_inl (eArc k) _ |>.mpr rfl)
  have hy_f : ∀ k : ℕ, HReach H R.toHColoredDigraph (.inl (some (some k))) (.inr (fArc k)) :=
    fun k ↦ HReach.of_adj H (R.adj_inl_inr _ (fArc k) |>.mpr rfl)
  have he_f : ∀ k : ℕ, HReach H R.toHColoredDigraph (.inr (eArc k)) (.inr (fArc k)) := fun k ↦
    hReach_iff.mpr ⟨_, isHWalkFromTo_three (R.adj_inr_inl (eArc k) _ |>.mpr rfl)
      (R.adj_inl_inr _ (fArc k) |>.mpr rfl)
      (by rw [R.color_inr_inl, R.color_inl_inr]; dsimp [R, S, eArc, fArc, H]; omega)⟩
  have hf_e : ∀ {n m : ℕ}, n < m → HReach H R.toHColoredDigraph (.inr (fArc n)) (.inr (eArc m)) :=
    fun {n m} hnm ↦ hReach_iff.mpr ⟨_, isHWalkFromTo_three (R.adj_inr_inl (fArc n) _ |>.mpr rfl)
      (R.adj_inl_inr _ (eArc m) |>.mpr rfl)
      (by rw [R.color_inr_inl, R.color_inl_inr]; dsimp [R, S, fArc, eArc, H]; omega)⟩
  have hreach_Y : ∀ {n m : ℕ}, n < m → ∀ {z w : R.Vertex},
      inY n z → inY m w → HReach H R.toHColoredDigraph z w := by
    intro n m hnm z w hz hw
    have hze : HReach H R.toHColoredDigraph z (.inr (eArc m)) := by
      rcases hz with rfl | rfl | rfl
      · exact R.hReach_trans_inr (he_f n) (hf_e hnm)
      · exact R.hReach_trans_inr (hy_f n) (hf_e hnm)
      · exact hf_e hnm
    rcases hw with rfl | rfl | rfl
    · exact hze
    · exact R.hReach_trans_inr hze (he_y m)
    · exact R.hReach_trans_inr hze (he_f m)
  have hne_Y : ∀ {n m : ℕ}, n < m → ∀ {z w : R.Vertex}, inY n z → inY m w → z ≠ w := by
    rintro n m hnm z w (rfl | rfl | rfl) (rfl | rfl | rfl) heq
    · have := congrArg (fun x : ↥Dc.digraph.arcSet ↦ x.1.2) (Sum.inr.inj heq)
      dsimp [eArc] at this; injection this with h'; injection h'; omega
    · nomatch heq
    · have := congrArg (fun x : ↥Dc.digraph.arcSet ↦ x.1.1) (Sum.inr.inj heq)
      dsimp [eArc, fArc] at this; nomatch this
    · nomatch heq
    · injection heq with h'; injection h' with h''; injection h''; omega
    · nomatch heq
    · have := congrArg (fun x : ↥Dc.digraph.arcSet ↦ x.1.1) (Sum.inr.inj heq)
      dsimp [eArc, fArc] at this; nomatch this
    · nomatch heq
    · have := congrArg (fun x : ↥Dc.digraph.arcSet ↦ x.1.1) (Sum.inr.inj heq)
      dsimp [fArc] at this; injection this with h'; injection h'; omega
  have hf_reach : ∀ {n : ℕ} {v : R.Vertex},
      HReach H R.toHColoredDigraph (.inr (fArc n)) v → v = .inl none ∨ ∃ m > n, inY m v := by
    intro n v hr
    obtain ⟨L, hL⟩ := hReach_iff.mp hr
    obtain ⟨w, p, huw, hpv, hle⟩ := exists_first_last_color_le (fun _ _ h ↦ le_of_lt h) hL
    have hc_start : R.toHColoredDigraph.color (.inr (fArc n)) w = 4 * n + 5 := by
      rcases w with u | e; · exact R.color_inr_inl (fArc n) u
      exact (R.adj_inr_inr (fArc n) e huw).elim
    rw [hc_start] at hle; clear huw hc_start hL hr
    rcases v with (_ | _ | m) | e
    · exact Or.inl rfl
    · rcases p with u | e
      · exact ((R.adj_inl_inl u _ |>.mp hpv).2 (R.adj_inl_inl u _ |>.mp hpv).1).elim
      · have he2 : e.1.2 = some none := (R.adj_inr_inl e (some none) |>.mp hpv).symm
        rw [R.color_inr_inl] at hle; dsimp [R, S] at hle
        rcases e.2 with ⟨ha, _⟩ | ⟨_, _, hb⟩
        · rw [ha, he2] at hle; dsimp at hle; omega
        · rw [he2] at hb; nomatch hb
    · rcases p with u | e
      · exact ((R.adj_inl_inl u _ |>.mp hpv).2 (R.adj_inl_inl u _ |>.mp hpv).1).elim
      · have he2 : e.1.2 = some (some m) := (R.adj_inr_inl e (some (some m)) |>.mp hpv).symm
        rw [R.color_inr_inl] at hle; dsimp [R, S] at hle
        rcases e.2 with ⟨ha, _⟩ | ⟨_, _, hb⟩
        · rw [ha, he2] at hle; dsimp at hle
          exact Or.inr ⟨m, by omega, Or.inr (Or.inl rfl)⟩
        · rw [he2] at hb; nomatch hb
    · rcases p with u | e'
      · rw [R.color_inl_inr] at hle; dsimp [R, S] at hle
        rcases e.2 with ⟨ha, hb⟩ | ⟨m, ha, hb⟩
        · rcases hbe : e.1.2 with _ | _ | m
          · exact (hb hbe).elim
          · rw [ha, hbe] at hle; dsimp at hle; omega
          · rw [ha, hbe] at hle; dsimp at hle
            exact Or.inr ⟨m, by omega, Or.inl (congrArg Sum.inr (Subtype.ext (Prod.ext ha hbe)))⟩
        · rw [ha] at hle; dsimp at hle
          exact Or.inr
            ⟨m, by omega, Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext (Prod.ext ha hb))))⟩
      · exact (R.adj_inr_inr e' e hpv).elim
  obtain ⟨N, hN⟩ := hasHKernel_iff.mp hK
  obtain ⟨hind, habs⟩ := isHKernel_iff.mp hN
  have hind' := isHIndependent_iff.mp hind
  have habs' := isHAbsorbent_iff.mp habs
  have hs_in : (.inl (some none) : R.Vertex) ∈ N := by
    by_contra hs
    obtain ⟨y, _, hsy⟩ := habs' hs
    obtain ⟨L, hL⟩ := hReach_iff.mp hsy
    obtain ⟨d, _, heq, _⟩ := exists_second_tail_of_isHWalkFromTo hL
    have hch := (isHWalk_iff.mp (heq ▸ (isHWalkFromTo_iff.mp hL).1)).2.1
    rcases d with u | e
    · exact ((R.adj_inl_inl _ u |>.mp (List.isChain_cons_cons.mp hch).1).2
        (R.adj_inl_inl _ u |>.mp (List.isChain_cons_cons.mp hch).1).1).elim
    · have he1 := R.adj_inl_inr (some none) e |>.mp (List.isChain_cons_cons.mp hch).1
      clear hch heq hL hsy
      rcases e with ⟨⟨a, b⟩, hab⟩; dsimp at he1; subst he1
      rcases hab with ⟨ha, _⟩ | ⟨_, ha, _⟩ <;> nomatch ha
  have hx_not : (.inl none : R.Vertex) ∉ N := fun hx ↦ hind' hx hs_in (by simp)
    (hReach_iff.mpr ⟨_, isHWalkFromTo_three (R.adj_inl_inr none gArc |>.mpr rfl)
      (R.adj_inr_inl gArc (some none) |>.mpr rfl)
      (by rw [R.color_inl_inr, R.color_inr_inl]; exact Nat.zero_lt_one)⟩)
  have hex_Y : ∃ (n : ℕ) (u : R.Vertex), u ∈ N ∧ inY n u := by
    by_cases hf0 : (.inr (fArc 0) : R.Vertex) ∈ N
    · exact ⟨0, .inr (fArc 0), hf0, Or.inr (Or.inr rfl)⟩
    · obtain ⟨v, hvN, hfv⟩ := habs' hf0
      rcases hf_reach hfv with rfl | ⟨m, _, hm⟩
      · exact (hx_not hvN).elim
      · exact ⟨m, v, hvN, hm⟩
  obtain ⟨n, u, huN, huY⟩ := hex_Y
  have hfn1_not : (.inr (fArc (n + 1)) : R.Vertex) ∉ N := fun hf1 ↦
    hind' huN hf1 (hne_Y (Nat.lt_succ_self n) huY (Or.inr (Or.inr rfl)))
      (hreach_Y (Nat.lt_succ_self n) huY (Or.inr (Or.inr rfl)))
  obtain ⟨w, hwN, hfw⟩ := habs' hfn1_not
  rcases hf_reach hfw with rfl | ⟨m, hmn, hwY⟩
  · exact hx_not hwN
  · exact hind' huN hwN (hne_Y (by omega) huY hwY) (hreach_Y (by omega) huY hwY)

/-- **Counterexample to the literal Item V / Item IX statement of the asymmetric-step lemma**:
there exist a color digraph `H`, a loopless $H$-colored digraph `Dc`, a partial $H$-subdivision `R`
with infinite vertex set and `|(outColorSet R.toHColoredDigraph v)| ≤ 2`, an injective arc sequence
`a`, and consecutive $H$-walks `W i` without backward $H$-reachability `a (i + 1) →ᴴ a i`, for
which no tuple `(y, P, W_hat, lam, x)` can simultaneously satisfy `a (lam + 1) ↛ᴴ x` (literal
Item V) and disjointness of `P` from `W (lam + n)` for all `n ≥ 2` (literal Item IX). -/
theorem exists_counterexample_literal_lemma5 :
    ∃ (H : Digraph (Fin 2)) (Dc : HColoredDigraph (Option ℕ) (Fin 2))
      (R : PartialHSubdivision H Dc) (a : ℕ → ↥R.subdigraph.arcSet) (W : ℕ → List R.Vertex),
      Dc.digraph.IsLoopless ∧ Set.Infinite (Set.univ : Set R.Vertex) ∧
      (∀ v : R.Vertex, (outColorSet R.toHColoredDigraph v).Finite ∧
        (outColorSet R.toHColoredDigraph v).ncard ≤ 2) ∧
      Function.Injective a ∧
      (∀ i : ℕ, IsHWalkFromTo H R.toHColoredDigraph (W i) (.inr (a i)) (.inr (a (i + 1)))) ∧
      (∀ i : ℕ, ¬ HReach H R.toHColoredDigraph (.inr (a (i + 1))) (.inr (a i))) ∧
      ¬ ∃ (y : R.Vertex) (P W_hat : List R.Vertex) (lam : ℕ) (x : ↥R.subdigraph.arcSet),
        1 ≤ lam ∧ y ∈ W 0 ∧ y ∈ W lam ∧
        IsHWalkFromTo H R.toHColoredDigraph W_hat y (.inr (a (lam + 1))) ∧
        (∀ z ∈ W_hat, z ∈ W lam) ∧ (.inr x : R.Vertex) ∈ W_hat ∧
        P.IsChain R.toHColoredDigraph.digraph.Adj ∧
        P.head? = some (.inr (a 0)) ∧ P.getLast? = some (.inr x) ∧
        ¬ HReach H R.toHColoredDigraph (.inr (a (lam + 1))) (.inr x) ∧
        (∀ n : ℕ, 2 ≤ n → ∀ z ∈ P, z ∉ W (lam + n)) := by
  let H : Digraph (Fin 2) := ⟨(· ≤ ·)⟩
  let isArc : Option ℕ → Option ℕ → Prop := fun u v ↦
    (u = some 0 ∧ v = none) ∨ (u = none ∧ v = some 1) ∨ (u = some 1 ∧ v = some 2) ∨
      (u = some 2 ∧ v = none) ∨ (u = none ∧ v = some 4) ∨ (u = some 4 ∧ v = none) ∨
      ∃ m : ℕ, 4 ≤ m ∧ u = some m ∧ v = some (m + 1)
  let Dc : HColoredDigraph (Option ℕ) (Fin 2) := ⟨⟨isArc⟩, fun _ _ ↦ 0⟩
  let arcCol : ↥Dc.digraph.arcSet → Fin 2 := fun e ↦
    if e.1 = (some 0, none) ∨ e.1 = (none, some 1) then 0 else 1
  let S : FullHSubdivision H Dc := ⟨arcCol, arcCol, fun _ ↦ le_rfl⟩
  let R := S.toPartialHSubdivision
  let a : ℕ → ↥R.subdigraph.arcSet := fun i ↦ match i with
    | 0 => ⟨(some 0, none), Or.inl ⟨rfl, rfl⟩⟩
    | 1 => ⟨(none, some 1), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | 2 => ⟨(some 1, some 2), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | 3 => ⟨(some 2, none), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    | 4 => ⟨(none, some 4), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    | m + 5 => ⟨(some (m + 4), some (m + 5)),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m + 4, by omega, rfl, rfl⟩)))))⟩
  let gArc : ↥R.subdigraph.arcSet :=
    ⟨(some 4, none), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  let W : ℕ → List R.Vertex := fun i ↦ [.inr (a i), .inl (a i).1.2, .inr (a (i + 1))]
  have hloop : Dc.digraph.IsLoopless := by
    rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨m, _, rfl, h⟩) <;>
      simp at h
  have hinf : Set.Infinite (Set.univ : Set R.Vertex) := by
    have : Infinite R.Vertex :=
      Infinite.of_injective (fun n : ℕ ↦ (Sum.inl (some n) : R.Vertex))
        fun _ _ h ↦ by injection h with h'; injection h'
    exact Set.infinite_univ
  have hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ 2 :=
    fun v ↦ ⟨Set.toFinite _, (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])⟩
  have ha_inj : Function.Injective a := by
    intro i j hij
    have h1 : (a i).1 = (a j).1 := congrArg Subtype.val hij
    rcases i with _ | _ | _ | _ | _ | i' <;> rcases j with _ | _ | _ | _ | _ | j' <;>
      simp [a] at h1 <;> omega
  have hW_walk : ∀ i : ℕ,
      IsHWalkFromTo H R.toHColoredDigraph (W i) (.inr (a i)) (.inr (a (i + 1))) := fun i ↦ by
    have hmid : (a i).1.2 = (a (i + 1)).1.1 := by
      rcases i with _ | _ | _ | _ | _ | m <;> rfl
    refine isHWalkFromTo_three (R.adj_inr_inl (a i) _ |>.mpr rfl)
      (R.adj_inl_inr _ (a (i + 1)) |>.mpr hmid) ?_
    rw [R.color_inr_inl, R.color_inl_inr]
    rcases i with _ | _ | _ | _ | _ | m
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [H, R, S, arcCol, a]
  let rk : R.Vertex → ℕ := fun z ↦ match z with
    | .inl none => 6
    | .inl (some 0) => 0
    | .inl (some 1) => 2
    | .inl (some 2) => 4
    | .inl (some 4) => 6
    | .inl (some m) => 2 * m + 1
    | .inr e =>
      if e.1 = (some 0, none) then 0
      else if e.1 = (none, some 1) then 1
      else if e.1 = (some 1, some 2) then 3
      else if e.1 = (some 2, none) then 5
      else if e.1 = (none, some 4) ∨ e.1 = (some 4, none) then 6
      else match e.1.1 with | some m => 2 * m + 2 | none => 0
  have hrk_step : ∀ {x y : R.Vertex}, R.toHColoredDigraph.digraph.Adj x y →
      R.toHColoredDigraph.color x y = 1 → rk x ≤ rk y := by
    rintro (u | e) (v | f) hadj hcol
    · exact ((R.adj_inl_inl u v |>.mp hadj).2 (R.adj_inl_inl u v |>.mp hadj).1).elim
    · have hu := R.adj_inl_inr u f |>.mp hadj; subst hu
      rw [R.color_inl_inr] at hcol; dsimp [R, S, arcCol, rk] at hcol ⊢
      rcases f.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨m, hm, ha, hb⟩
      · rw [show f.1 = (some 0, none) from Prod.ext ha hb] at hcol; simp at hcol
      · rw [show f.1 = (none, some 1) from Prod.ext ha hb] at hcol; simp at hcol
      · rw [show f.1 = (some 1, some 2) from Prod.ext ha hb]; decide
      · rw [show f.1 = (some 2, none) from Prod.ext ha hb]; decide
      · rw [show f.1 = (none, some 4) from Prod.ext ha hb]; decide
      · rw [show f.1 = (some 4, none) from Prod.ext ha hb]; decide
      · rw [show f.1 = (some m, some (m + 1)) from Prod.ext ha hb]
        rcases m with _ | _ | _ | _ | _ | m'
        · omega
        · omega
        · omega
        · omega
        · decide
        · simp
    · have hv := (R.adj_inr_inl e v |>.mp hadj).symm; subst hv
      rw [R.color_inr_inl] at hcol; dsimp [R, S, arcCol, rk] at hcol ⊢
      rcases e.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨m, hm, ha, hb⟩
      · rw [show e.1 = (some 0, none) from Prod.ext ha hb] at hcol; simp at hcol
      · rw [show e.1 = (none, some 1) from Prod.ext ha hb] at hcol; simp at hcol
      · rw [show e.1 = (some 1, some 2) from Prod.ext ha hb]; decide
      · rw [show e.1 = (some 2, none) from Prod.ext ha hb]; decide
      · rw [show e.1 = (none, some 4) from Prod.ext ha hb]; decide
      · rw [show e.1 = (some 4, none) from Prod.ext ha hb]; decide
      · rw [show e.1 = (some m, some (m + 1)) from Prod.ext ha hb]
        rcases m with _ | _ | _ | _ | m'
        · omega
        · omega
        · omega
        · omega
        · simp
    · exact (R.adj_inr_inr e f hadj).elim
  have hrk_walk : ∀ {L : List R.Vertex} {u v : R.Vertex},
      IsHWalkFromTo H R.toHColoredDigraph L u v →
      (∀ w : R.Vertex, R.toHColoredDigraph.digraph.Adj u w → R.toHColoredDigraph.color u w = 1) →
      rk u ≤ rk v := by
    intro L u v hL hu1
    obtain ⟨hw, hhd, hlt⟩ := isHWalkFromTo_iff.mp hL
    obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hw
    have haux : ∀ (x y : R.Vertex) (rest : List R.Vertex),
        (x :: y :: rest).IsChain R.toHColoredDigraph.digraph.Adj →
        IsHColorChain H R.toHColoredDigraph.color (x :: y :: rest) →
        (x :: y :: rest).getLast? = some v → R.toHColoredDigraph.color x y = 1 → rk x ≤ rk v := by
      intro x y rest; induction rest generalizing x y with
      | nil =>
        intro hch' _ hlt' hc1
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt'
        subst hlt'; exact hrk_step (List.isChain_cons_cons.mp hch').1 hc1
      | cons z tl ih =>
        intro hch' hcol' hlt' hc1
        have hxy := (List.isChain_cons_cons.mp hch').1
        obtain ⟨h12, hcol''⟩ := isHColorChain_cons_cons_cons H _ x y z tl |>.mp hcol'
        have hyz1 : R.toHColoredDigraph.color y z = 1 :=
          le_antisymm (Fin.le_last _) (hc1 ▸ h12)
        exact (hrk_step hxy hc1).trans (ih y z (List.isChain_cons_cons.mp hch').2 hcol''
          (by simpa using hlt') hyz1)
    obtain ⟨w, rest, heq, hlt'⟩ := exists_second_tail_of_isHWalkFromTo hL
    subst heq
    exact haux u w rest hch hcol hlt' (hu1 w (List.isChain_cons_cons.mp hch).1)
  have hno_back : ∀ i : ℕ, ¬ HReach H R.toHColoredDigraph (.inr (a (i + 1))) (.inr (a i)) := by
    intro i hr
    obtain ⟨L, hL⟩ := hReach_iff.mp hr
    rcases i with _ | k
    · let rk0 : R.Vertex → ℕ := fun z ↦ match z with
        | .inl none => 2
        | .inl (some 0) => 0
        | .inl (some (_ + 1)) => 2
        | .inr e => if e.1 = (some 0, none) then 1 else 2
      have hrk0 : ∀ {x y : R.Vertex}, R.toHColoredDigraph.digraph.Adj x y → rk0 x ≤ rk0 y := by
        rintro (u | e) (v | f) hadj
        · exact ((R.adj_inl_inl u v |>.mp hadj).2 (R.adj_inl_inl u v |>.mp hadj).1).elim
        · have hu := R.adj_inl_inr u f |>.mp hadj; subst hu
          dsimp [rk0]
          split_ifs with heq
          · rw [congrArg Prod.fst heq]; decide
          · rcases f.1.1 with _ | _ | u' <;> exact Nat.le_of_ble_eq_true rfl
        · have hv := (R.adj_inr_inl e v |>.mp hadj).symm; subst hv
          rcases e.2 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ |
            ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨m, _, _, hb⟩ <;> rw [hb] <;> dsimp [rk0] <;> split_ifs <;> decide
        · exact (R.adj_inr_inr e f hadj).elim
      have htg : ∀ {x y : R.Vertex},
          Relation.TransGen R.toHColoredDigraph.digraph.Adj x y → rk0 x ≤ rk0 y := by
        intro x y h; induction h with
        | single h1 => exact hrk0 h1
        | tail _ h2 ih => exact ih.trans (hrk0 h2)
      have hle := htg (transGen_of_isHWalkFromTo hL)
      simp [rk0, a] at hle
    · have h1 : ∀ w : R.Vertex, R.toHColoredDigraph.digraph.Adj (.inr (a (k + 2))) w →
          R.toHColoredDigraph.color (.inr (a (k + 2))) w = 1 := by
        rintro (u | e) hadj
        · rw [R.color_inr_inl]
          rcases k with _ | _ | _ | k' <;> simp [R, S, arcCol, a]
        · exact (R.adj_inr_inr _ e hadj).elim
      have hle := hrk_walk hL h1
      rcases k with _ | _ | _ | _ | k' <;> simp [rk, a] at hle
  have hW_mem : ∀ (i : ℕ) (z : R.Vertex),
      z ∈ W i ↔ z = .inr (a i) ∨ z = .inl (a i).1.2 ∨ z = .inr (a (i + 1)) :=
    fun _ _ ↦ by simp only [W, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨H, Dc, R, a, W, hloop, hinf, hout, ha_inj, hW_walk, hno_back, ?_⟩
  rintro ⟨y, P, W_hat, lam, x, hlam_ge, hy0, hylam, hw_hat, hhat_sub, hx_hat,
    hP_ch, hP_hd, hP_lt, hlit5, hlit9⟩
  have hinr_a : ∀ (i j : ℕ), (Sum.inr (a i) : R.Vertex) = Sum.inr (a j) → i = j :=
    fun _ _ h ↦ ha_inj (by injection h)
  have hlam_cases : lam = 1 ∨ lam = 3 := by
    have hy0' := (hW_mem 0 y).mp hy0
    have hylam' := (hW_mem lam y).mp hylam
    rcases hy0' with rfl | hy0' | rfl
    · rcases hylam' with h | h | h
      · have := hinr_a 0 lam h; omega
      · nomatch h
      · have := hinr_a 0 (lam + 1) h; omega
    · have ha0 : (a 0).1.2 = none := rfl
      rw [ha0] at hy0'; subst hy0'
      rcases hylam' with h | h | h
      · nomatch h
      · have hl : none = (a lam).1.2 := by injection h
        rcases lam with _ | _ | _ | _ | _ | m
        · omega
        · simp [a] at hl
        · simp [a] at hl
        · exact Or.inr rfl
        · simp [a] at hl
        · simp [a] at hl
      · nomatch h
    · rcases hylam' with h | h | h
      · have := hinr_a 1 lam h; exact Or.inl (by omega)
      · nomatch h
      · have := hinr_a 1 (lam + 1) h; omega
  rcases hlam_cases with rfl | rfl
  · have hx_mem1 := (hW_mem 1 (.inr x)).mp (hhat_sub (.inr x) hx_hat)
    have hxa0 : (.inr (a 0) : R.Vertex) ≠ .inr x := by
      rintro ⟨rfl⟩
      rcases hx_mem1 with h | h | h
      · have := hinr_a 0 1 h; omega
      · nomatch h
      · have := hinr_a 0 2 h; omega
    rcases P with _ | ⟨p₀, _ | ⟨p₁, prest⟩⟩
    · simp at hP_hd
    · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hP_hd hP_lt
      exact hxa0 (hP_hd.symm.trans hP_lt)
    · simp only [List.head?_cons, Option.some.injEq] at hP_hd; subst hP_hd
      have hadj0 : R.toHColoredDigraph.digraph.Adj (.inr (a 0)) p₁ :=
        (List.isChain_cons_cons.mp hP_ch).1
      have hp1 : p₁ = .inl none := by
        rcases p₁ with u | e
        · exact congrArg Sum.inl (R.adj_inr_inl (a 0) u |>.mp hadj0)
        · exact (R.adj_inr_inr (a 0) e hadj0).elim
      subst hp1
      exact hlit9 2 le_rfl (.inl none) (by simp) (by simp [W, a])
  · have hy_eq : y = .inl none := by
      have hy0' := (hW_mem 0 y).mp hy0
      have hylam' := (hW_mem 3 y).mp hylam
      rcases hy0' with rfl | hy0' | rfl
      · rcases hylam' with h | h | h
        · have := hinr_a 0 3 h; omega
        · nomatch h
        · have := hinr_a 0 4 h; omega
      · exact hy0'
      · rcases hylam' with h | h | h
        · have := hinr_a 1 3 h; omega
        · nomatch h
        · have := hinr_a 1 4 h; omega
    subst hy_eq
    have hx_mem3 := (hW_mem 3 (.inr x)).mp (hhat_sub (.inr x) hx_hat)
    have hx_eq4 : x = a 4 := by
      rcases hx_mem3 with h | h | h
      · have hxa3 := Sum.inr.inj h; subst hxa3
        obtain ⟨_, pref_a3, suff_a3, heq_hat3, rfl, hw_ya3, _⟩ :=
          exists_prefix_first_of_isHWalkFromTo hw_hat (Q := fun z ↦ z = .inr (a 3))
            (by simp) ⟨.inr (a 3), hx_hat, rfl⟩
        obtain ⟨init3, q3, heq3, _, hqa3⟩ := exists_init_penult_of_isHWalkFromTo hw_ya3
        have hq3_eq : q3 = .inl (some 2) := by
          rcases q3 with u | e
          · exact congrArg Sum.inl (R.adj_inl_inr u (a 3) |>.mp hqa3)
          · exact (R.adj_inr_inr e (a 3) hqa3).elim
        subst hq3_eq
        have hmem_app : (.inl (some 2) : R.Vertex) ∈ pref_a3 ++ [.inr (a 3)] := by
          rw [heq3]; simp
        have hmem_pref : (.inl (some 2) : R.Vertex) ∈ pref_a3 :=
          (List.mem_append.mp hmem_app).resolve_right (by simp)
        have hmem_W3 : (.inl (some 2) : R.Vertex) ∈ W 3 :=
          hhat_sub _ (by rw [heq_hat3]; exact List.mem_append_left _ hmem_pref)
        simp [W, a] at hmem_W3
      · nomatch h
      · exact Sum.inr.inj h
    subst hx_eq4
    have h1 : HReach H R.toHColoredDigraph (.inr (a 4)) (.inr gArc) :=
      hReach_iff.mpr ⟨_, isHWalkFromTo_three (R.adj_inr_inl (a 4) (some 4) |>.mpr rfl)
        (R.adj_inl_inr (some 4) gArc |>.mpr rfl)
        (by rw [R.color_inr_inl, R.color_inl_inr]; decide)⟩
    have h2 : HReach H R.toHColoredDigraph (.inr gArc) (.inr (a 4)) :=
      hReach_iff.mpr ⟨_, isHWalkFromTo_three (R.adj_inr_inl gArc none |>.mpr rfl)
        (R.adj_inl_inr none (a 4) |>.mpr rfl)
        (by rw [R.color_inr_inl, R.color_inl_inr]; decide)⟩
    exact hlit5 (R.hReach_trans_inr h1 h2)

end BoundaryCounterexamples

end Papers.arxiv_2312_16651
