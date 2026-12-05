module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17814.Defs
public import Papers.arxiv_2305_17814.ThetaFamilyGeneral

/-!
# Special Parameterized Theta Graph Constructions ($\ell = 5$ and $\Theta\langle 3, 4, \ell\rangle$)

This module formalizes the remaining infinite and $\ell = 5$ parameterized complement seed graph
constructions and realizability lemmas from Sections 5.2--5.4 of Brewster--Mynhardt--Teshima
(`arXiv:2305.17814`):
- $\Theta\langle 2, 2, 5\rangle$ and the unified $\Theta\langle 2, 2, \ell\rangle$ ($\ell \ge 5$)
  $i$-graph realizability lemma,
- $\Theta\langle 2, 3, 5\rangle$ and the unified $\Theta\langle 2, 3, \ell\rangle$ ($\ell \ge 5$)
  $i$-graph realizability lemma,
- $\Theta\langle 2, k, 5\rangle$ for $k \ge 4$ (in particular $4 \le k \le 5$),
- $\Theta\langle 3, 4, \ell\rangle$ for $\ell \ge 4$ (in particular $\ell \ge 5$).

All results are proved under standard Lean axioms using the helpers and general $\ell \ge 6$
constructions from `Papers.arxiv_2305_17814.ThetaFamilyGeneral`.
-/

namespace Papers.arxiv_2305_17814

open SimpleGraph

public section

/-! ## Unified $\ell = 5$ Family (`con:c:thet22k:5`, `con:c:thet23k:5`, `cons:c:thet2k5`) -/

/-- Vertex type for the $\ell = 5$ wheel-plus-$P_2$ base graph: hub `w₀`, rim `w₁, …, w_{k+2}`,
and path vertices `v₁, v₂`. -/
inductive WheelTwoPathVert (k : ℕ) where
  | hub | rim (i : Fin (k + 2)) | v1 | v2
  deriving DecidableEq

instance instNonemptyWheelTwoPathVert (k : ℕ) : Nonempty (WheelTwoPathVert k) := ⟨.hub⟩

instance instFintypeWheelTwoPathVert (k : ℕ) : Fintype (WheelTwoPathVert k) :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin (k + 2))
    { toFun := fun | .inl 0 => .hub | .inl 1 => .v1 | .inl 2 => .v2 | .inr i => .rim i
      invFun := fun | .hub => .inl 0 | .v1 => .inl 1 | .v2 => .inl 2 | .rim i => .inr i
      left_inv := fun | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inr _ => rfl
      right_inv := fun | .hub | .v1 | .v2 | .rim _ => rfl }

/-- Base complement graph (before adding eliminators `z₂` and, for `k = 2`, `z₁`) for
$\Theta\langle 2, k, 5\rangle$ ($k \ge 2$). -/
def wheelTwoPathBase (k : ℕ) : SimpleGraph (WheelTwoPathVert k) where
  Adj u v := match u, v with
    | .hub, .rim _ | .rim _, .hub | .v1, .v2 | .v2, .v1 => True
    | .rim a, .rim b => a ≠ b ∧ cycleAdj (k + 2) a b
    | .rim a, .v1 | .v1, .rim a => a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3
    | .rim a, .v2 | .v2, .rim a => a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3
    | _, _ => False
  symm := ⟨by rintro (_ | a | _ | _) (_ | b | _ | _) h <;>
    first | exact h | exact ⟨h.1.symm, cycleAdj_symm h.2⟩⟩
  loopless := ⟨by rintro (_ | a | _ | _) h <;> first | exact h | exact h.1 rfl⟩

private def w2pS1 (k : ℕ) (hk : 2 ≤ k) : Finset (WheelTwoPathVert k) :=
  {.rim ⟨1, by omega⟩, .rim ⟨2, by omega⟩, .v2}

private def w2pS2 (k : ℕ) (hk : 2 ≤ k) : Finset (WheelTwoPathVert k) :=
  {.rim ⟨0, by omega⟩, .rim ⟨3, by omega⟩, .v1}

/-- Complement seed graph $\overline{G_{2,k,5}}$ (with eliminator `z₂` on `{w₂, w₃, v₂}`)
for Constructions `con:c:thet23k:5` ($k = 3$) and `cons:c:thet2k5` ($k = 4, 5$). -/
def seedCompl2k5 (k : ℕ) (hk : 2 ≤ k) : SimpleGraph (Option (WheelTwoPathVert k)) :=
  addElimVertex (wheelTwoPathBase k) (w2pS1 k hk)

/-- Complement seed graph $\overline{G_{2,2,5}}$ (with eliminators `z₂` on `{w₂, w₃, v₂}` and
`z₁` on `{w₁, w₄, v₁}`) for Construction `con:c:thet22k:5`. -/
def seedCompl225 : SimpleGraph (Option (Option (WheelTwoPathVert 2))) :=
  addElimVertex (seedCompl2k5 2 (by omega)) ((w2pS2 2 (by omega)).map (someEmb _))

private lemma w2p_cliqueFree_four {k : ℕ} (hk : 2 ≤ k) : (wheelTwoPathBase k).CliqueFree 4 := by
  classical
  intro S ⟨hScl, hS4⟩
  by_cases hhub : WheelTwoPathVert.hub ∈ S
  · refine no_three_cycle_rim (by omega) (C := wheelTwoPathBase k) .rim (fun _ _ h ↦ h.2) hScl
      (Finset.erase_subset .hub S) (by rw [Finset.card_erase_of_mem hhub, hS4]) fun u hu ↦ ?_
    rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
    have hadj := hScl hhub huS hne.symm
    cases u with
    | rim a => exact ⟨a, rfl⟩ | hub => exact (hne rfl).elim | v1 | v2 => exact hadj.elim
  · let R := S.filter (fun u ↦ match u with | .rim _ => True | _ => False)
    have hmemR : ∀ {u}, u ∈ R → u ∈ S ∧ ∃ a, u = .rim a := fun {u} hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨h1, h2⟩
      cases u with | rim a => exact ⟨h1, a, rfl⟩ | hub | v1 | v2 => exact False.elim h2
    have hsub : S ⊆ R ∪ {.v1, .v2} := fun u hu ↦ by
      cases u with | hub => exact (hhub hu).elim | rim _ => simp [R, hu] | v1 | v2 => simp
    have hle4 : 4 ≤ R.card + 2 := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le R {.v1, .v2})
      have h2 : ({WheelTwoPathVert.v1, .v2} : Finset (WheelTwoPathVert k)).card = 2 := by simp
      omega
    by_cases hR3 : 3 ≤ R.card
    · obtain ⟨T, hTR, hT3⟩ := Finset.exists_subset_card_eq hR3
      exact no_three_cycle_rim (by omega) (C := wheelTwoPathBase k) .rim (fun _ _ h ↦ h.2) hScl
        (hTR.trans (Finset.filter_subset _ _)) hT3 fun u hu ↦ (hmemR (hTR hu)).2
    · have hR2 : R.card = 2 := by omega
      have hv1 : WheelTwoPathVert.v1 ∈ S := by
        by_contra h1
        have hsub' : S ⊆ R ∪ {.v2} := fun u hu ↦ by
          cases u with
          | hub => exact (hhub hu).elim | v1 => exact (h1 hu).elim
          | rim _ => simp [R, hu] | v2 => simp
        have := (Finset.card_le_card hsub').trans (Finset.card_union_le R {.v2})
        simp at this; omega
      have hv2 : WheelTwoPathVert.v2 ∈ S := by
        by_contra h2
        have hsub' : S ⊆ R ∪ {.v1} := fun u hu ↦ by
          cases u with
          | hub => exact (hhub hu).elim | v2 => exact (h2 hu).elim
          | rim _ => simp [R, hu] | v1 => simp
        have := (Finset.card_le_card hsub').trans (Finset.card_union_le R {.v1})
        simp at this; omega
      obtain ⟨u₁, u₂, h12, hR⟩ := Finset.card_eq_two.mp hR2
      obtain ⟨hu1S, a, rfl⟩ := hmemR (by rw [hR]; simp : u₁ ∈ R)
      obtain ⟨hu2S, b, rfl⟩ := hmemR (by rw [hR]; simp : u₂ ∈ R)
      have hcyc := (cycleAdj_iff a b).mp (hScl hu1S hu2S h12).2
      have ha1 : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3 := hScl hu1S hv1 (by simp)
      have ha2 : a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := hScl hu1S hv2 (by simp)
      have hb1 : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 3 := hScl hu2S hv1 (by simp)
      have hb2 : b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := hScl hu2S hv2 (by simp)
      have : a.1 ≠ b.1 := fun h ↦ h12 (congrArg WheelTwoPathVert.rim (Fin.ext h))
      omega

private lemma w2p_cov_v {k : ℕ} (hk : 2 ≤ k) (u : WheelTwoPathVert k) :
    ∃ v, (wheelTwoPathBase k).Adj u v := by
  cases u with
  | hub => exact ⟨.rim ⟨0, by omega⟩, trivial⟩
  | rim _ => exact ⟨.hub, trivial⟩ | v1 => exact ⟨.v2, trivial⟩ | v2 => exact ⟨.v1, trivial⟩

private lemma w2p_cov_e {k : ℕ} (hk : 2 ≤ k) (u v : WheelTwoPathVert k)
    (huv : (wheelTwoPathBase k).Adj u v) :
    ∃ w, (wheelTwoPathBase k).Adj u w ∧ (wheelTwoPathBase k).Adj v w := by
  have hr1 : ∀ a : Fin (k + 2), (a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3) →
      ∃ w, (wheelTwoPathBase k).Adj (.rim a) w ∧ (wheelTwoPathBase k).Adj .v1 w := by
    rintro a (h | h | h)
    · refine ⟨.rim ⟨1, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; change a.1 = 1 at this; omega, ?_⟩,
        Or.inr (Or.inl rfl)⟩
      rw [cycleAdj_iff]; left; left; change a.1 + 1 = 1; omega
    · exact ⟨.v2, Or.inl h, trivial⟩
    · exact ⟨.v2, Or.inr (Or.inr h), trivial⟩
  have hr2 : ∀ a : Fin (k + 2), (a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3) →
      ∃ w, (wheelTwoPathBase k).Adj (.rim a) w ∧ (wheelTwoPathBase k).Adj .v2 w := by
    rintro a (h | h | h)
    · exact ⟨.v1, Or.inr (Or.inl h), trivial⟩
    · refine ⟨.rim ⟨1, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; change a.1 = 1 at this; omega, ?_⟩, Or.inl rfl⟩
      rw [cycleAdj_iff]; right; left; change 1 + 1 = a.1; omega
    · exact ⟨.v1, Or.inr (Or.inr h), trivial⟩
  cases u with
  | hub => cases v with
    | hub | v1 | v2 => exact huv.elim
    | rim a => exact ⟨.rim _, trivial, cycleAdj_next (by omega) a⟩
  | rim a => cases v with
    | hub => exact ⟨.rim _, cycleAdj_next (by omega) a, trivial⟩
    | rim _ => exact ⟨.hub, trivial, trivial⟩
    | v1 => exact hr1 a huv | v2 => exact hr2 a huv
  | v1 => cases v with
    | hub | v1 => exact huv.elim
    | rim a => obtain ⟨w, h1, h2⟩ := hr1 a huv; exact ⟨w, h2, h1⟩
    | v2 => exact ⟨.rim ⟨1, by omega⟩, Or.inr (Or.inl rfl), Or.inl rfl⟩
  | v2 => cases v with
    | hub | v2 => exact huv.elim
    | rim a => obtain ⟨w, h1, h2⟩ := hr2 a huv; exact ⟨w, h2, h1⟩
    | v1 => exact ⟨.rim ⟨1, by omega⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩

private def w2pTriFn (k : ℕ) (hk : 2 ≤ k) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin ((![2, k, 5] : Fin 3 → ℕ) e - 1)) → Finset (WheelTwoPathVert k)
  | .inl ⟨0, _⟩ => {.hub, .rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩}
  | .inl ⟨1, _⟩ => {.hub, .rim ⟨2, by omega⟩, .rim ⟨3, by omega⟩}
  | .inr ⟨⟨0, _⟩, _⟩ => {.hub, .rim ⟨1, by omega⟩, .rim ⟨2, by omega⟩}
  | .inr ⟨⟨1, _⟩, i⟩ =>
      if _ : i.1 = 0 then {.hub, .rim ⟨k + 1, by omega⟩, .rim ⟨0, by omega⟩}
      else {.hub, .rim ⟨k + 1 - i.1, by have := i.2; dsimp at this; omega⟩,
        .rim ⟨k + 2 - i.1, by have := i.2; dsimp at this; omega⟩}
  | .inr ⟨⟨2, _⟩, i⟩ => match i.1 with
      | 0 => {.rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩, .v1}
      | 1 => {.rim ⟨1, by omega⟩, .v1, .v2}
      | 2 => {.rim ⟨3, by omega⟩, .v1, .v2}
      | _ => {.rim ⟨2, by omega⟩, .rim ⟨3, by omega⟩, .v2}

private lemma w2pTriFn_card {k : ℕ} (hk : 2 ≤ k) (u) : (w2pTriFn k hk u).card = 3 := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;> (simp only [w2pTriFn]; apply card_triple <;> simp [Fin.ext_iff])
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · simp only [w2pTriFn]; apply card_triple <;> simp [Fin.ext_iff]
    · simp only [w2pTriFn]; split_ifs <;>
      · apply card_triple <;> first | (simp; done) | (simp [Fin.ext_iff]; omega)
    · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
      · simp only [w2pTriFn]; apply card_triple <;> simp

private lemma w2pTriFn_isClique {k : ℕ} (hk : 2 ≤ k) (u) :
    (wheelTwoPathBase k).IsClique (w2pTriFn k hk u : Set _) := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;>
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
    · simp only [w2pTriFn]; split_ifs
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], ?_⟩
        rw [cycleAdj_iff]; left; right; exact ⟨rfl, rfl⟩
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff]; omega, ?_⟩
        rw [cycleAdj_iff]; left; left; dsimp; omega
    · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i
      · refine isClique_triple ⟨by simp, ?_⟩ (Or.inl rfl) (Or.inr (Or.inl rfl))
        rw [cycleAdj_iff]; left; left; rfl
      · exact isClique_triple (Or.inr (Or.inl rfl)) (Or.inl rfl) trivial
      · exact isClique_triple (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) trivial
      · refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        rw [cycleAdj_iff]; left; left; rfl

private lemma w2pTriFn_complete {k : ℕ} (hk : 2 ≤ k) (T : Finset (WheelTwoPathVert k))
    (hTcl : (wheelTwoPathBase k).IsClique (T : Set _)) (hT3 : T.card = 3) :
    T = w2pS1 k hk ∨ (k = 2 ∧ T = w2pS2 k hk) ∨ ∃ u, w2pTriFn k hk u = T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hrx, hry, rfl⟩ := triple_card_three_sorted
    (fun | WheelTwoPathVert.hub => 0 | .rim _ => 1 | .v1 => 2 | .v2 => 3) hT3
  have h1 : (wheelTwoPathBase k).Adj x y := hTcl (by simp) (by simp) hxy
  have h2 : (wheelTwoPathBase k).Adj x z := hTcl (by simp) (by simp) hxz
  have h3 : (wheelTwoPathBase k).Adj y z := hTcl (by simp) (by simp) hyz
  cases x with
  | hub => cases y with
    | hub => exact (hxy rfl).elim | v1 | v2 => exact h1.elim
    | rim a => cases z with
      | hub | v1 | v2 => first | exact (hxz rfl).elim | exact h2.elim
      | rim b =>
        refine Or.inr (Or.inr (wheel_hub_complete (n := k + 2) (j := 2) (by omega) (by omega)
          .hub .rim (w2pTriFn k hk) ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩
          (fun m hm ↦ ⟨.inr ⟨0, ⟨0, by dsimp; omega⟩⟩, by
            have hm0 : m = 0 := by omega
            subst hm0; rfl⟩)
          ⟨.inr ⟨1, ⟨0, by dsimp; omega⟩⟩, by simp [w2pTriFn]⟩
          (fun m hm0 hm ↦ ⟨.inr ⟨1, ⟨m, by dsimp; omega⟩⟩, by simp [w2pTriFn, hm0]⟩) h3.2))
  | rim a => cases y with
    | hub => simp at hrx
    | rim b => cases z with
      | hub => simp at hry
      | rim c => exact (cycleAdj_triangle_free (by omega) h1.2 h3.2 h2.2).elim
      | v1 =>
        have hord : ∀ c d : Fin (k + 2), c.1 < d.1 → cycleAdj (k + 2) c d →
            (wheelTwoPathBase k).Adj (.rim c) .v1 → (wheelTwoPathBase k).Adj (.rim d) .v1 →
            ({WheelTwoPathVert.rim c, .rim d, .v1} : Finset _) = w2pS1 k hk ∨
              (k = 2 ∧ ({WheelTwoPathVert.rim c, .rim d, .v1} : Finset _) = w2pS2 k hk) ∨
              ∃ u, w2pTriFn k hk u = {.rim c, .rim d, .v1} := fun c d hcd hcyc hc hd ↦ by
          rw [cycleAdj_iff] at hcyc; dsimp [wheelTwoPathBase] at hc hd
          rcases (by omega : (c.1 = 0 ∧ d.1 = 1) ∨ (k = 2 ∧ c.1 = 0 ∧ d.1 = 3)) with
            ⟨hca, hdb⟩ | ⟨hk2, hca, hdb⟩
          · right; right; refine ⟨.inr ⟨2, ⟨0, by dsimp; omega⟩⟩, ?_⟩
            dsimp only [w2pTriFn]
            rw [show (⟨0, by omega⟩ : Fin (k + 2)) = c from Fin.ext hca.symm,
              show (⟨1, by omega⟩ : Fin (k + 2)) = d from Fin.ext hdb.symm]; rfl
          · right; left; refine ⟨hk2, ?_⟩
            rw [show c = ⟨0, by omega⟩ from Fin.ext hca, show d = ⟨3, by omega⟩ from Fin.ext hdb]
            rfl
        rcases lt_or_gt_of_ne (fun h ↦ h1.1 (Fin.ext h)) with h | h
        · exact hord a b h h1.2 h2 h3
        · rw [Finset.insert_comm]; exact hord b a h (cycleAdj_symm h1.2) h3 h2
      | v2 =>
        have hord : ∀ c d : Fin (k + 2), c.1 < d.1 → cycleAdj (k + 2) c d →
            (wheelTwoPathBase k).Adj (.rim c) .v2 → (wheelTwoPathBase k).Adj (.rim d) .v2 →
            ({WheelTwoPathVert.rim c, .rim d, .v2} : Finset _) = w2pS1 k hk ∨
              (k = 2 ∧ ({WheelTwoPathVert.rim c, .rim d, .v2} : Finset _) = w2pS2 k hk) ∨
              ∃ u, w2pTriFn k hk u = {.rim c, .rim d, .v2} := fun c d hcd hcyc hc hd ↦ by
          rw [cycleAdj_iff] at hcyc; dsimp [wheelTwoPathBase] at hc hd
          rcases (by omega : (c.1 = 1 ∧ d.1 = 2) ∨ (c.1 = 2 ∧ d.1 = 3)) with
            ⟨hca, hdb⟩ | ⟨hca, hdb⟩
          · left; rw [show c = ⟨1, by omega⟩ from Fin.ext hca,
              show d = ⟨2, by omega⟩ from Fin.ext hdb]; rfl
          · right; right; refine ⟨.inr ⟨2, ⟨3, by dsimp; omega⟩⟩, ?_⟩
            dsimp only [w2pTriFn]
            rw [show (⟨2, by omega⟩ : Fin (k + 2)) = c from Fin.ext hca.symm,
              show (⟨3, by omega⟩ : Fin (k + 2)) = d from Fin.ext hdb.symm]; rfl
        rcases lt_or_gt_of_ne (fun h ↦ h1.1 (Fin.ext h)) with h | h
        · exact hord a b h h1.2 h2 h3
        · rw [Finset.insert_comm]; exact hord b a h (cycleAdj_symm h1.2) h3 h2
    | v1 => cases z with
      | hub | rim _ => simp at hry
      | v1 => exact (hyz rfl).elim
      | v2 =>
        right; right; dsimp [wheelTwoPathBase] at h1 h2
        rcases (by omega : a.1 = 1 ∨ a.1 = 3) with ha | ha
        · refine ⟨.inr ⟨2, ⟨1, by dsimp; omega⟩⟩, ?_⟩
          dsimp only [w2pTriFn]
          rw [show (⟨1, by omega⟩ : Fin (k + 2)) = a from Fin.ext ha.symm]; rfl
        · refine ⟨.inr ⟨2, ⟨2, by dsimp; omega⟩⟩, ?_⟩
          dsimp only [w2pTriFn]
          rw [show (⟨3, by omega⟩ : Fin (k + 2)) = a from Fin.ext ha.symm]; rfl
    | v2 => cases z with
      | hub | rim _ | v1 => simp at hry
      | v2 => exact (hyz rfl).elim
  | v1 | v2 => cases y with
    | hub | rim _ => simp at hrx
    | v1 => cases z with
      | hub | rim _ => simp at hry
      | v1 => exact (hyz rfl).elim
      | v2 => first | exact (hxy rfl).elim | simp at hrx
    | v2 => cases z with
      | hub | rim _ | v1 => simp at hry
      | v2 => exact (hyz rfl).elim

private lemma w2pTriFn_adj_iff {k : ℕ} (hk : 2 ≤ k) :
    ∀ u v, (theta3 2 k 5).Adj u v ↔ (w2pTriFn k hk u ∩ w2pTriFn k hk v).card = 2 :=
  theta3_adj_iff_of_cases (by omega) hk (by omega) (fun _ _ ↦ by rw [Finset.inter_comm])
    (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      interval_cases a <;> interval_cases b <;>
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff])
    (fun ⟨a, ha⟩ ⟨e, he⟩ i ↦ by
      have hi := i.2; interval_cases a <;> interval_cases e <;> dsimp at hi
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]; omega
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
        · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff]
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]; omega
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
        · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff])
    (fun ⟨c, hc⟩ ⟨c', hc'⟩ x y hcc' ↦ by
      have hx := x.2; have hy := y.2
      interval_cases c <;> interval_cases c' <;> dsimp at hx hy
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]; omega
      · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · rcases y with ⟨y, _⟩; dsimp at hy; interval_cases y <;>
        · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff]
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 1) hcc').elim
      · simp only [w2pTriFn]; split_ifs <;>
        · rw [card_inter_triple_eq_two_iff (by simp) (by simp)
            (by first | (simp; done) | (simp [Fin.ext_iff]; omega))]
          simp [Fin.ext_iff]; omega
      · rcases y with ⟨y, _⟩; dsimp at hy; interval_cases y <;>
        · simp only [w2pTriFn]; split_ifs <;>
          · rw [card_inter_triple_eq_two_iff (by simp) (by simp)
              (by first | (simp; done) | (simp [Fin.ext_iff]; omega))]
            first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 2) hcc').elim
      · exact (not_le_of_gt (by decide : (1 : Fin 3) < 2) hcc').elim
      · rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩; dsimp at hx hy
        interval_cases x <;> interval_cases y <;>
        · simp only [w2pTriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff])

private lemma w2pTriFn_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (w2pTriFn k hk) :=
  theta3_injective_of_adj_iff (by omega) hk (by omega) (w2pTriFn_adj_iff hk) fun _ _ hEq ↦ by
    have := ((Finset.ext_iff.mp hEq) (.rim ⟨1, by omega⟩)).mp (by simp [w2pTriFn])
    simp [w2pTriFn, Fin.ext_iff] at this; omega

private lemma w2pTriFn_ne_S1 {k : ℕ} (hk : 2 ≤ k) (u) : w2pTriFn k hk u ≠ w2pS1 k hk := by
  intro heq; have hmem := Finset.ext_iff.mp heq
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;> (have := (hmem .hub).mp (by simp [w2pTriFn]); simp [w2pS1] at this)
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · have := (hmem .hub).mp (by simp [w2pTriFn]); simp [w2pS1] at this
    · have := (hmem .hub).mp (by simp [w2pTriFn]; split_ifs <;> simp); simp [w2pS1] at this
    · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i
      · have := (hmem .v1).mp (by simp [w2pTriFn]); simp [w2pS1] at this
      · have := (hmem .v1).mp (by simp [w2pTriFn]); simp [w2pS1] at this
      · have := (hmem .v1).mp (by simp [w2pTriFn]); simp [w2pS1] at this
      · have := (hmem (.rim ⟨3, by omega⟩)).mp (by simp [w2pTriFn])
        simp [w2pS1, Fin.ext_iff] at this

/-- Unified isomorphism theorem for `seedCompl2k5 k`: for all `k ≥ 3`,
$\Theta\langle 2, k, 5\rangle \cong i((\overline{G_{2,k,5}})^c)$. -/
theorem theta3IsoSeedCompl2k5 {k : ℕ} (hk : 3 ≤ k) :
    Nonempty (theta3 2 k 5 ≃g iGraph (seedCompl2k5 k (by omega))ᶜ) := by
  have hk2 : 2 ≤ k := by omega
  let φ : _ ↪ Finset (WheelTwoPathVert k) := ⟨w2pTriFn k hk2, w2pTriFn_injective hk2⟩
  have hS1cl : (wheelTwoPathBase k).IsClique (w2pS1 k hk2 : Set _) := by
    refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩ (Or.inl rfl) (Or.inr (Or.inl rfl))
    rw [cycleAdj_iff]; left; left; rfl
  have hS13 : (w2pS1 k hk2).card = 3 := by apply card_triple <;> simp [Fin.ext_iff]
  refine ⟨iGraphComplIsoAddElim (wheelTwoPathBase k) (theta3 2 k 5) (w2pS1 k hk2) φ
    (w2p_cliqueFree_four hk2) (w2p_cov_v hk2) (w2p_cov_e hk2) hS1cl hS13
    (w2pTriFn_isClique hk2) (w2pTriFn_card hk2) (w2pTriFn_ne_S1 hk2) (fun T hTcl hT3 ↦ ?_)
    (w2pTriFn_adj_iff hk2)⟩
  rcases w2pTriFn_complete hk2 T hTcl hT3 with h1 | ⟨hk', _⟩ | h3
  · exact Or.inl h1
  · omega
  · exact Or.inr h3

/-- Lemma `lem:c:thet22l` (case $\ell = 5$): $\overline{G_{2,2,5}}$ realizes
$\Theta\langle 2, 2, 5\rangle$ as an $i$-graph. -/
theorem lem_c_thet22l_five : Nonempty (theta3 2 2 5 ≃g iGraph seedCompl225ᶜ) := by
  let φ : _ ↪ Finset (WheelTwoPathVert 2) := ⟨w2pTriFn 2 (by omega), w2pTriFn_injective (by omega)⟩
  have hS1cl : (wheelTwoPathBase 2).IsClique (w2pS1 2 (by omega) : Set _) := by
    refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩ (Or.inl rfl) (Or.inr (Or.inl rfl))
    rw [cycleAdj_iff]; left; left; rfl
  have hS2cl : (wheelTwoPathBase 2).IsClique (w2pS2 2 (by omega) : Set _) := by
    refine isClique_triple ⟨by simp [Fin.ext_iff], ?_⟩ (Or.inl rfl) (Or.inr (Or.inr rfl))
    rw [cycleAdj_iff]; right; right; decide
  have hS13 : (w2pS1 2 (by omega)).card = 3 := by apply card_triple <;> simp [Fin.ext_iff]
  have hS23 : (w2pS2 2 (by omega)).card = 3 := by apply card_triple <;> simp [Fin.ext_iff]
  have hneS2 : ∀ u, φ u ≠ w2pS2 2 (by omega) := fun u heq ↦ by
    have hmem := Finset.ext_iff.mp heq
    rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
    · interval_cases u <;> (have := (hmem .hub).mp (by simp [φ, w2pTriFn]); simp [w2pS2] at this)
    · have hi := i.2; interval_cases e <;> dsimp at hi
      · have := (hmem .hub).mp (by simp [φ, w2pTriFn]); simp [w2pS2] at this
      · have := (hmem .hub).mp (by simp [φ, w2pTriFn]; split_ifs <;> simp); simp [w2pS2] at this
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i
        · have := (hmem (.rim ⟨1, by omega⟩)).mp (by simp [φ, w2pTriFn])
          simp [w2pS2, Fin.ext_iff] at this
        · have := (hmem .v2).mp (by simp [φ, w2pTriFn]); simp [w2pS2] at this
        · have := (hmem .v2).mp (by simp [φ, w2pTriFn]); simp [w2pS2] at this
        · have := (hmem .v2).mp (by simp [φ, w2pTriFn]); simp [w2pS2] at this
  refine ⟨iGraphComplIsoAddElimTwo (wheelTwoPathBase 2) (theta3 2 2 5) (w2pS1 2 (by omega))
    (w2pS2 2 (by omega)) φ (w2p_cliqueFree_four (by omega)) (w2p_cov_v (by omega))
    (w2p_cov_e (by omega)) hS1cl hS13 hS2cl hS23 (w2pTriFn_isClique (by omega))
    (w2pTriFn_card (by omega)) (w2pTriFn_ne_S1 (by omega)) hneS2 (fun T hTcl hT3 ↦ ?_)
    (w2pTriFn_adj_iff (by omega))⟩
  rcases w2pTriFn_complete (by omega) T hTcl hT3 with h1 | ⟨_, h2⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Lemma `lem:c:thet22l`: for all $\ell \ge 5$, $\Theta\langle 2, 2, \ell\rangle$ is an
$i$-graph. -/
theorem lem_c_thet22l {l : ℕ} (hl : 5 ≤ l) : IsIGraph (theta3 2 2 l) := by
  by_cases h5 : l = 5
  · subst h5; obtain ⟨e⟩ := lem_c_thet22l_five; exact isIGraph_of_finite_seed seedCompl225ᶜ e
  · obtain ⟨e⟩ := lem_c_thet22l_ge_six (l := l) (by omega)
    exact isIGraph_of_finite_seed (seedCompl22l l (by omega))ᶜ e

/-- Lemma `lem:c:thet23k` (case $\ell = 5$): $\overline{G_{2,3,5}}$ realizes
$\Theta\langle 2, 3, 5\rangle$ as an $i$-graph. -/
theorem lem_c_thet235 : Nonempty (theta3 2 3 5 ≃g iGraph (seedCompl2k5 3 (by omega))ᶜ) :=
  theta3IsoSeedCompl2k5 (by omega)

/-- Lemma `lem:c:thet23k`: for all $\ell \ge 5$, $\Theta\langle 2, 3, \ell\rangle$ is an
$i$-graph (and for $\ell \ge 6$, also an $\alpha$-graph via `lem_c_thet23l_ge_six`). -/
theorem lem_c_thet23k {l : ℕ} (hl : 5 ≤ l) : IsIGraph (theta3 2 3 l) := by
  by_cases h5 : l = 5
  · subst h5; obtain ⟨e⟩ := lem_c_thet235
    exact isIGraph_of_finite_seed (seedCompl2k5 3 (by omega))ᶜ e
  · obtain ⟨⟨e⟩, _⟩ := lem_c_thet23l_ge_six (l := l) (by omega)
    exact isIGraph_of_finite_seed (wheelPathCompl 2 3 l)ᶜ e

/-- Lemma `lem:c:thet2k5`: for $4 \le k$ (in particular $4 \le k \le 5$), $\overline{G_{2,k,5}}$
realizes $\Theta\langle 2, k, 5\rangle$ as an $i$-graph. -/
theorem lem_c_thet2k5 {k : ℕ} (hk : 4 ≤ k) :
    Nonempty (theta3 2 k 5 ≃g iGraph (seedCompl2k5 k (by omega))ᶜ) :=
  theta3IsoSeedCompl2k5 (by omega)

/-- Convenience corollary: for $4 \le k$, $\Theta\langle 2, k, 5\rangle$ is an $i$-graph. -/
theorem isIGraph_theta3_2_k_5 {k : ℕ} (hk : 4 ≤ k) : IsIGraph (theta3 2 k 5) := by
  obtain ⟨e⟩ := lem_c_thet2k5 hk
  exact isIGraph_of_finite_seed (seedCompl2k5 k (by omega))ᶜ e

/-! ## $\Theta(3, 4, \ell)$ Family (`cons:c:thet34k` / `lem:c:thet34k`) -/

/-- Vertex type for the $\Theta\langle 3, 4, \ell\rangle$ ($\ell \ge 4$) base graph: hub `w₀`,
rim `w₁, w₂, u₁, w₃, w₄, …, w_{l+2}` (length `l + 3`), and apex `v`. -/
inductive Seed34lVert (l : ℕ) where
  | hub | rim (i : Fin (l + 3)) | apex
  deriving DecidableEq

instance instNonemptySeed34lVert (l : ℕ) : Nonempty (Seed34lVert l) := ⟨.hub⟩

instance instFintypeSeed34lVert (l : ℕ) : Fintype (Seed34lVert l) :=
  Fintype.ofEquiv (Bool ⊕ Fin (l + 3))
    { toFun := fun | .inl false => .hub | .inl true => .apex | .inr i => .rim i
      invFun := fun | .hub => .inl false | .apex => .inl true | .rim i => .inr i
      left_inv := fun | .inl false | .inl true | .inr _ => rfl
      right_inv := fun | .hub | .apex | .rim _ => rfl }

private def s34RimAdj (l : ℕ) (a b : Fin (l + 3)) : Prop :=
  cycleAdj (l + 3) a b ∨ (a.1 = 0 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 0)

private lemma s34RimAdj_symm {l : ℕ} {a b : Fin (l + 3)} (h : s34RimAdj l a b) :
    s34RimAdj l b a := by
  rcases h with h | h | h
  · exact Or.inl (cycleAdj_symm h)
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)

private lemma s34RimAdj_tri_free {l : ℕ} (hl : 4 ≤ l) {a b c : Fin (l + 3)}
    (h1 : s34RimAdj l a b) (h2 : s34RimAdj l b c) (h3 : s34RimAdj l a c) : False := by
  simp only [s34RimAdj, cycleAdj_iff] at h1 h2 h3; omega

/-- Base complement graph (before adding eliminator `z'` on `{w₀, w₁, w₄}`) for
Construction `cons:c:thet34k` ($\ell \ge 4$). -/
def seedCompl34lBase (l : ℕ) : SimpleGraph (Seed34lVert l) where
  Adj u v := match u, v with
    | .hub, .rim _ | .rim _, .hub => True
    | .rim a, .rim b => a ≠ b ∧ s34RimAdj l a b
    | .rim a, .apex | .apex, .rim a => a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3 ∨ a.1 = 4
    | _, _ => False
  symm := ⟨by rintro (_ | a | _) (_ | b | _) h <;>
    first | exact h | exact ⟨h.1.symm, s34RimAdj_symm h.2⟩⟩
  loopless := ⟨by rintro (_ | a | _) h <;> first | exact h | exact h.1 rfl⟩

private def s34S (l : ℕ) (hl : 4 ≤ l) : Finset (Seed34lVert l) :=
  {.hub, .rim ⟨0, by omega⟩, .rim ⟨4, by omega⟩}

/-- Complement seed graph $\overline{G_{3,4,\ell}}$ for Construction `cons:c:thet34k`
($\ell \ge 4$, adding eliminator `z'` on `{w₀, w₁, w₄}`). -/
def seedCompl34l (l : ℕ) (hl : 4 ≤ l) : SimpleGraph (Option (Seed34lVert l)) :=
  addElimVertex (seedCompl34lBase l) (s34S l hl)

private lemma s34_cliqueFree_four {l : ℕ} (hl : 4 ≤ l) : (seedCompl34lBase l).CliqueFree 4 := by
  classical
  intro S ⟨hScl, hS4⟩
  have hno3r : ∀ T : Finset (Seed34lVert l), T ⊆ S → T.card = 3 →
      (∀ u ∈ T, ∃ a, u = .rim a) → False := fun T hTS hT3 hTr ↦ by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT3
    obtain ⟨a, rfl⟩ := hTr x (by simp); obtain ⟨b, rfl⟩ := hTr y (by simp)
    obtain ⟨c, rfl⟩ := hTr z (by simp)
    exact s34RimAdj_tri_free hl (hScl (hTS (by simp)) (hTS (by simp)) hxy).2
      (hScl (hTS (by simp)) (hTS (by simp)) hyz).2 (hScl (hTS (by simp)) (hTS (by simp)) hxz).2
  by_cases hhub : Seed34lVert.hub ∈ S
  · refine hno3r (S.erase .hub) (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hhub, hS4]) fun u hu ↦ ?_
    rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
    have hadj := hScl hhub huS hne.symm
    cases u with
    | rim a => exact ⟨a, rfl⟩ | hub => exact (hne rfl).elim | apex => exact hadj.elim
  · by_cases hap : Seed34lVert.apex ∈ S
    · refine hno3r (S.erase .apex) (Finset.erase_subset _ _)
        (by rw [Finset.card_erase_of_mem hap, hS4]) fun u hu ↦ ?_
      rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
      have hadj := hScl hap huS hne.symm
      cases u with
      | rim a => exact ⟨a, rfl⟩ | apex => exact (hne rfl).elim | hub => exact hadj.elim
    · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
      refine hno3r T hTS hT3 fun u hu ↦ ?_
      cases u with
      | rim a => exact ⟨a, rfl⟩
      | hub => exact (hhub (hTS hu)).elim | apex => exact (hap (hTS hu)).elim

private lemma s34_cov_v {l : ℕ} (hl : 4 ≤ l) (u : Seed34lVert l) :
    ∃ v, (seedCompl34lBase l).Adj u v := by
  cases u with
  | hub => exact ⟨.rim ⟨0, by omega⟩, trivial⟩
  | rim _ => exact ⟨.hub, trivial⟩ | apex => exact ⟨.rim ⟨0, by omega⟩, Or.inl rfl⟩

private lemma s34_cov_e {l : ℕ} (hl : 4 ≤ l) (u v : Seed34lVert l)
    (huv : (seedCompl34lBase l).Adj u v) :
    ∃ w, (seedCompl34lBase l).Adj u w ∧ (seedCompl34lBase l).Adj v w := by
  have hrap : ∀ a : Fin (l + 3), (a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3 ∨ a.1 = 4) →
      ∃ w, (seedCompl34lBase l).Adj (.rim a) w ∧ (seedCompl34lBase l).Adj .apex w := by
    rintro a (h | h | h | h)
    · refine ⟨.rim ⟨1, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; change a.1 = 1 at this; omega, Or.inl ?_⟩,
        Or.inr (Or.inl rfl)⟩
      rw [cycleAdj_iff]; left; left; change a.1 + 1 = 1; omega
    · refine ⟨.rim ⟨0, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, Or.inl ?_⟩, Or.inl rfl⟩
      rw [cycleAdj_iff]; right; left; dsimp; omega
    · refine ⟨.rim ⟨4, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, Or.inl ?_⟩,
        Or.inr (Or.inr (Or.inr rfl))⟩
      rw [cycleAdj_iff]; left; left; dsimp; omega
    · refine ⟨.rim ⟨3, by omega⟩,
        ⟨fun hE ↦ by have := congrArg Fin.val hE; dsimp at this; omega, Or.inl ?_⟩,
        Or.inr (Or.inr (Or.inl rfl))⟩
      rw [cycleAdj_iff]; right; left; dsimp; omega
  cases u with
  | hub => cases v with
    | hub | apex => exact huv.elim
    | rim a =>
      have h := cycleAdj_next (by omega : 2 ≤ l + 3) a
      exact ⟨.rim _, trivial, ⟨h.1, Or.inl h.2⟩⟩
  | rim a => cases v with
    | hub =>
      have h := cycleAdj_next (by omega : 2 ≤ l + 3) a
      exact ⟨.rim _, ⟨h.1, Or.inl h.2⟩, trivial⟩
    | rim _ => exact ⟨.hub, trivial, trivial⟩
    | apex => exact hrap a huv
  | apex => cases v with
    | hub | apex => exact huv.elim
    | rim a => obtain ⟨w, h1, h2⟩ := hrap a huv; exact ⟨w, h2, h1⟩

private def s34TriFn (l : ℕ) (hl : 4 ≤ l) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin ((![3, 4, l] : Fin 3 → ℕ) e - 1)) → Finset (Seed34lVert l)
  | .inl ⟨0, _⟩ => {.hub, .rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩}
  | .inl ⟨1, _⟩ => {.hub, .rim ⟨3, by omega⟩, .rim ⟨4, by omega⟩}
  | .inr ⟨⟨0, _⟩, i⟩ => {.hub, .rim ⟨i.1 + 1, by have := i.2; dsimp at this; omega⟩,
      .rim ⟨i.1 + 2, by have := i.2; dsimp at this; omega⟩}
  | .inr ⟨⟨1, _⟩, i⟩ => match i.1 with
      | 0 => {.apex, .rim ⟨0, by omega⟩, .rim ⟨1, by omega⟩}
      | 1 => {.apex, .rim ⟨0, by omega⟩, .rim ⟨4, by omega⟩}
      | _ => {.apex, .rim ⟨3, by omega⟩, .rim ⟨4, by omega⟩}
  | .inr ⟨⟨2, _⟩, i⟩ =>
      if _ : i.1 = 0 then {.hub, .rim ⟨l + 2, by omega⟩, .rim ⟨0, by omega⟩}
      else {.hub, .rim ⟨l + 2 - i.1, by have := i.2; dsimp at this; omega⟩,
        .rim ⟨l + 3 - i.1, by have := i.2; dsimp at this; omega⟩}

private lemma s34TriFn_card {l : ℕ} (hl : 4 ≤ l) (u) : (s34TriFn l hl u).card = 3 := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;> (simp only [s34TriFn]; apply card_triple <;> simp [Fin.ext_iff])
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · simp only [s34TriFn]; apply card_triple <;> simp [Fin.ext_iff]
    · rcases i with ⟨i, _⟩; dsimp at hi
      interval_cases i <;> (simp only [s34TriFn]; apply card_triple <;> simp [Fin.ext_iff])
    · simp only [s34TriFn]; split_ifs <;>
      · apply card_triple <;> first | (simp; done) | (simp [Fin.ext_iff]; omega)

private lemma s34TriFn_isClique {l : ℕ} (hl : 4 ≤ l) (u) :
    (seedCompl34lBase l).IsClique (s34TriFn l hl u : Set _) := by
  rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
  · interval_cases u <;>
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
  · have hi := i.2; interval_cases e <;> dsimp at hi
    · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
      rw [cycleAdj_iff]; left; left; rfl
    · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i
      · refine isClique_triple (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨by simp, Or.inl ?_⟩
        rw [cycleAdj_iff]; left; left; rfl
      · exact isClique_triple (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
          ⟨by simp [Fin.ext_iff], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · refine isClique_triple (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
        rw [cycleAdj_iff]; left; left; rfl
    · simp only [s34TriFn]; split_ifs
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
        rw [cycleAdj_iff]; left; right; exact ⟨rfl, rfl⟩
      · refine isClique_triple trivial trivial ⟨by simp [Fin.ext_iff]; omega, Or.inl ?_⟩
        rw [cycleAdj_iff]; left; left; dsimp; omega

private lemma s34TriFn_complete {l : ℕ} (hl : 4 ≤ l) (T : Finset (Seed34lVert l))
    (hTcl : (seedCompl34lBase l).IsClique (T : Set _)) (hT3 : T.card = 3) :
    T = s34S l hl ∨ ∃ u, s34TriFn l hl u = T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hrx, hry, rfl⟩ := triple_card_three_sorted
    (fun | Seed34lVert.hub => 0 | .apex => 1 | .rim _ => 2) hT3
  have h1 : (seedCompl34lBase l).Adj x y := hTcl (by simp) (by simp) hxy
  have h2 : (seedCompl34lBase l).Adj x z := hTcl (by simp) (by simp) hxz
  have h3 : (seedCompl34lBase l).Adj y z := hTcl (by simp) (by simp) hyz
  cases x with
  | hub => cases y with
    | hub => exact (hxy rfl).elim | apex => exact h1.elim
    | rim a => cases z with
      | hub | apex => first | exact (hxz rfl).elim | exact h2.elim
      | rim b =>
        rcases h3.2 with hcyc | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr (wheel_hub_complete (n := l + 3) (j := 3) (by omega) (by omega)
            .hub .rim (s34TriFn l hl) ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩
            (fun m hm ↦ ⟨.inr ⟨0, ⟨m, by dsimp; omega⟩⟩, rfl⟩)
            ⟨.inr ⟨2, ⟨0, by dsimp; omega⟩⟩, by simp [s34TriFn]⟩
            (fun m hm0 hm ↦ ⟨.inr ⟨2, ⟨m, by dsimp; omega⟩⟩, by simp [s34TriFn, hm0]⟩) hcyc)
        · left; rw [show a = ⟨0, by omega⟩ from Fin.ext ha,
            show b = ⟨4, by omega⟩ from Fin.ext hb]; rfl
        · left; rw [show a = ⟨4, by omega⟩ from Fin.ext ha,
            show b = ⟨0, by omega⟩ from Fin.ext hb, Finset.pair_comm]; rfl
  | apex => cases y with
    | hub => simp at hrx | apex => exact (hxy rfl).elim
    | rim a => cases z with
      | hub | apex => simp at hry
      | rim b =>
        right
        have hord : ∀ c d : Fin (l + 3), c.1 < d.1 → s34RimAdj l c d →
            (seedCompl34lBase l).Adj .apex (.rim c) → (seedCompl34lBase l).Adj .apex (.rim d) →
            ∃ u, s34TriFn l hl u = {.apex, .rim c, .rim d} := fun c d hcd hrim hc hd ↦ by
          simp only [s34RimAdj, cycleAdj_iff] at hrim; dsimp [seedCompl34lBase] at hc hd
          rcases (by omega : (c.1 = 0 ∧ d.1 = 1) ∨ (c.1 = 0 ∧ d.1 = 4) ∨ (c.1 = 3 ∧ d.1 = 4)) with
            ⟨hca, hdb⟩ | ⟨hca, hdb⟩ | ⟨hca, hdb⟩
          · refine ⟨.inr ⟨1, ⟨0, by dsimp; omega⟩⟩, ?_⟩
            dsimp only [s34TriFn]
            rw [show (⟨0, by omega⟩ : Fin (l + 3)) = c from Fin.ext hca.symm,
              show (⟨1, by omega⟩ : Fin (l + 3)) = d from Fin.ext hdb.symm]; rfl
          · refine ⟨.inr ⟨1, ⟨1, by dsimp; omega⟩⟩, ?_⟩
            dsimp only [s34TriFn]
            rw [show (⟨0, by omega⟩ : Fin (l + 3)) = c from Fin.ext hca.symm,
              show (⟨4, by omega⟩ : Fin (l + 3)) = d from Fin.ext hdb.symm]; rfl
          · refine ⟨.inr ⟨1, ⟨2, by dsimp; omega⟩⟩, ?_⟩
            dsimp only [s34TriFn]
            rw [show (⟨3, by omega⟩ : Fin (l + 3)) = c from Fin.ext hca.symm,
              show (⟨4, by omega⟩ : Fin (l + 3)) = d from Fin.ext hdb.symm]; rfl
        rcases lt_or_gt_of_ne (fun h ↦ h3.1 (Fin.ext h)) with h | h
        · exact hord a b h h3.2 h1 h2
        · rw [Finset.pair_comm]; exact hord b a h (s34RimAdj_symm h3.2) h2 h1
  | rim a => cases y with
    | hub | apex => simp at hrx
    | rim b => cases z with
      | hub | apex => simp at hry
      | rim c => exact (s34RimAdj_tri_free hl h1.2 h3.2 h2.2).elim

private lemma s34TriFn_adj_iff {l : ℕ} (hl : 4 ≤ l) :
    ∀ u v, (theta3 3 4 l).Adj u v ↔ (s34TriFn l hl u ∩ s34TriFn l hl v).card = 2 :=
  theta3_adj_iff_of_cases (by omega) (by omega) (by omega) (fun _ _ ↦ by rw [Finset.inter_comm])
    (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      interval_cases a <;> interval_cases b <;>
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff])
    (fun ⟨a, ha⟩ ⟨e, he⟩ i ↦ by
      have hi := i.2; interval_cases a <;> interval_cases e <;> dsimp at hi
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
        · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff]
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]; omega
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
        · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff]
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega))
    (fun ⟨c, hc⟩ ⟨c', hc'⟩ x y hcc' ↦ by
      have hx := x.2; have hy := y.2
      interval_cases c <;> interval_cases c' <;> dsimp at hx hy
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        simp [Fin.ext_iff]; omega
      · rcases y with ⟨y, _⟩; dsimp at hy; interval_cases y <;>
        · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)
      · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
        split_ifs <;> (simp [Fin.ext_iff]; omega)
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 1) hcc').elim
      · rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩; dsimp at hx hy
        interval_cases x <;> interval_cases y <;>
        · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          simp [Fin.ext_iff]
      · rcases x with ⟨x, _⟩; dsimp at hx; interval_cases x <;>
        · simp only [s34TriFn]; rw [card_inter_triple_eq_two_iff (by simp) (by simp) (by simp)]
          split_ifs <;> first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)
      · exact (not_le_of_gt (by decide : (0 : Fin 3) < 2) hcc').elim
      · exact (not_le_of_gt (by decide : (1 : Fin 3) < 2) hcc').elim
      · simp only [s34TriFn]; split_ifs <;>
        · rw [card_inter_triple_eq_two_iff (by simp) (by simp)
            (by first | (simp; done) | (simp [Fin.ext_iff]; omega))]
          simp [Fin.ext_iff]; omega)

private lemma s34TriFn_injective {l : ℕ} (hl : 4 ≤ l) : Function.Injective (s34TriFn l hl) :=
  theta3_injective_of_adj_iff (by omega) (by omega) (by omega) (s34TriFn_adj_iff hl)
    (fun h ↦ by omega)

/-- Isomorphism theorem for `seedCompl34l l` ($\ell \ge 4$):
$\Theta\langle 3, 4, \ell\rangle \cong i((\overline{G_{3,4,\ell}})^c)$. -/
theorem theta34lIso {l : ℕ} (hl : 4 ≤ l) :
    Nonempty (theta3 3 4 l ≃g iGraph (seedCompl34l l hl)ᶜ) := by
  let φ : _ ↪ Finset (Seed34lVert l) := ⟨s34TriFn l hl, s34TriFn_injective hl⟩
  have hScl : (seedCompl34lBase l).IsClique (s34S l hl : Set _) :=
    isClique_triple trivial trivial ⟨by simp [Fin.ext_iff], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hS3 : (s34S l hl).card = 3 := by apply card_triple <;> simp [Fin.ext_iff]
  have hneS : ∀ u, φ u ≠ s34S l hl := fun u heq ↦ by
    have hmem := Finset.ext_iff.mp heq
    rcases u with ⟨u, hu⟩ | ⟨⟨e, he⟩, i⟩
    · interval_cases u
      · have := (hmem (.rim ⟨4, by omega⟩)).mpr (by simp [s34S])
        simp [φ, s34TriFn, Fin.ext_iff] at this
      · have := (hmem (.rim ⟨0, by omega⟩)).mpr (by simp [s34S])
        simp [φ, s34TriFn, Fin.ext_iff] at this
    · have hi := i.2; interval_cases e <;> dsimp at hi
      · have := (hmem (.rim ⟨0, by omega⟩)).mpr (by simp [s34S])
        simp [φ, s34TriFn, Fin.ext_iff] at this
      · rcases i with ⟨i, _⟩; dsimp at hi; interval_cases i <;>
        · have := (hmem .hub).mpr (by simp [s34S]); simp [φ, s34TriFn] at this
      · have h0 := (hmem (.rim ⟨0, by omega⟩)).mpr (by simp [s34S])
        have h4 := (hmem (.rim ⟨4, by omega⟩)).mpr (by simp [s34S])
        simp only [φ, Function.Embedding.coeFn_mk, s34TriFn] at h0 h4
        split_ifs at h0 h4 <;> (simp [Fin.ext_iff] at h0 h4; omega)
  exact ⟨iGraphComplIsoAddElim (seedCompl34lBase l) (theta3 3 4 l) (s34S l hl) φ
    (s34_cliqueFree_four hl) (s34_cov_v hl) (s34_cov_e hl) hScl hS3 (s34TriFn_isClique hl)
    (s34TriFn_card hl) hneS (s34TriFn_complete hl) (s34TriFn_adj_iff hl)⟩

/-- Lemma `lem:c:thet34k`: for $\ell \ge 5$, $\overline{G_{3,4,\ell}}$ realizes
$\Theta\langle 3, 4, \ell\rangle$ as an $i$-graph. -/
theorem lem_c_thet34k {l : ℕ} (hl : 5 ≤ l) :
    Nonempty (theta3 3 4 l ≃g iGraph (seedCompl34l l (by omega))ᶜ) :=
  theta34lIso (by omega)

/-- Convenience corollary: for $\ell \ge 5$, $\Theta\langle 3, 4, \ell\rangle$ is an $i$-graph. -/
theorem isIGraph_theta3_3_4_l {l : ℕ} (hl : 5 ≤ l) : IsIGraph (theta3 3 4 l) := by
  obtain ⟨e⟩ := lem_c_thet34k hl
  exact isIGraph_of_finite_seed (seedCompl34l l (by omega))ᶜ e

end

end Papers.arxiv_2305_17814
