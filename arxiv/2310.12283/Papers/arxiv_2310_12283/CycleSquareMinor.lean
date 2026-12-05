module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.CycleSquarePlanarity

/-!
# $(K_{3,3}+v)$-Minor-Freeness of All Cycle Squares

This module proves that every cycle square `cyclePowerGraph n 2` (`5 ≤ n`) excludes
`SimpleGraph.k33PlusV` as a minor under standard Lean axioms:

1. **`not_isMinor_k33PlusV_cyclePowerGraph`**: shifting any hypothetical $K_{3,3}+v$ minor model
   so that vertex `n - 2` lies in the apex branch set reduces to a $K_{2,3}$ minor inside the
   path square $P_{n-2}^2$, which is impossible by induction on path length.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

private def pathSquare (m : ℕ) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ x.val ≤ y.val + 2 ∧ y.val ≤ x.val + 2
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

private lemma pathSquare_adj_last_iff {m : ℕ} (hm : 4 ≤ m) {y : Fin (m + 1)} :
    (pathSquare (m + 1)).Adj (Fin.last m) y ↔
      y = ⟨m - 1, by omega⟩ ∨ y = ⟨m - 2, by omega⟩ := by
  have := y.isLt; change (Fin.last m ≠ y ∧ m ≤ y.val + 2 ∧ y.val ≤ m + 2) ↔ _
  refine ⟨fun ⟨hne, h1, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvy : y.val ≠ m := fun h ↦ hne (Fin.ext h.symm)
    rcases (by omega : y.val = m - 1 ∨ y.val = m - 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  · rcases h with rfl | rfl <;>
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
        by simp; omega, by simp; omega⟩

private lemma pathSquare_adj_penult_iff {m : ℕ} (hm : 4 ≤ m) {y : Fin (m + 1)} :
    (pathSquare (m + 1)).Adj ⟨m - 1, by omega⟩ y ↔
      y = Fin.last m ∨ y = ⟨m - 2, by omega⟩ ∨ y = ⟨m - 3, by omega⟩ := by
  have := y.isLt
  change ((⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ y ∧ m - 1 ≤ y.val + 2 ∧ y.val ≤ (m - 1) + 2) ↔ _
  refine ⟨fun ⟨hne, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvy : y.val ≠ m - 1 := fun h ↦ hne (Fin.ext h.symm)
    rcases (by omega : y.val = m ∨ y.val = m - 2 ∨ y.val = m - 3) with h | h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
       exact Or.inr (Or.inr (Fin.ext h))]
  · rcases h with rfl | rfl | rfl <;>
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
        by simp; omega, by simp; omega⟩

private lemma induce_diff_singleton_connected {V : Type*} {G : SimpleGraph V}
    {S : Set V} {v₀ : V} (hne : (S \ {v₀}).Nonempty) (hconn : (G.induce S).Connected)
    (hbypass : ∀ x ∈ S \ {v₀}, ∀ y ∈ S \ {v₀}, G.Adj x v₀ → G.Adj v₀ y → x = y ∨ G.Adj x y) :
    (G.induce (S \ {v₀})).Connected := by
  obtain ⟨z₀, hz₀⟩ := hne; rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨z₀, hz₀⟩⟩⟩
  have hbS : b ∈ S := hb.1
  obtain ⟨p₀⟩ := hconn.preconnected ⟨a, ha.1⟩ ⟨b, hbS⟩
  have hwalk : ∀ (k : ℕ) (u : S) (hu : u.1 ≠ v₀) (p : (G.induce S).Walk u ⟨b, hbS⟩),
      p.length ≤ k → (G.induce (S \ {v₀})).Reachable ⟨u.1, u.2, hu⟩ ⟨b, hb⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro u hu p hlen
      cases p with | nil => exact Reachable.refl _ | cons _ _ => simp at hlen
    | succ k ih =>
      intro u hu p hlen; cases p with
      | nil => exact Reachable.refl _
      | @cons _ w _ h1 q =>
        by_cases hw : w.1 = v₀
        · cases q with
          | nil => exact (hb.2 hw).elim
          | @cons _ z _ h2 q' =>
            change G.Adj u.1 w.1 at h1; change G.Adj w.1 z.1 at h2; rw [hw] at h1 h2
            have hz : z.1 ≠ v₀ := (G.ne_of_adj h2).symm
            have hq' : q'.length ≤ k := by
              have h' : q'.length + 1 + 1 ≤ k + 1 := hlen
              omega
            rcases hbypass u.1 ⟨u.2, hu⟩ z.1 ⟨z.2, hz⟩ h1 h2 with heq | hadj
            · rw [show (⟨u.1, u.2, hu⟩ : ↥(S \ {v₀})) = ⟨z.1, z.2, hz⟩ from Subtype.ext heq]
              exact ih z hz q' hq'
            · exact (Adj.reachable (G := G.induce (S \ {v₀}))
                (u := ⟨u.1, u.2, hu⟩) (v := ⟨z.1, z.2, hz⟩) hadj).trans (ih z hz q' hq')
        · have hq : q.length ≤ k := by
            have h' : q.length + 1 ≤ k + 1 := hlen
            omega
          exact (Adj.reachable (G := G.induce (S \ {v₀}))
            (u := ⟨u.1, u.2, hu⟩) (v := ⟨w.1, w.2, hw⟩) h1).trans (ih w hw q hq)
  exact hwalk p₀.length ⟨a, ha.1⟩ ha.2 p₀ le_rfl

private lemma exists_adj_in_diff_of_connected {V : Type*} {G : SimpleGraph V}
    {S : Set V} {v₀ : V} (hv₀ : v₀ ∈ S) (hne : (S \ {v₀}).Nonempty)
    (hconn : (G.induce S).Connected) : ∃ z ∈ S \ {v₀}, G.Adj v₀ z := by
  obtain ⟨x, hxS, hxv⟩ := hne
  obtain ⟨⟨z, hzS⟩, hadj⟩ := (hconn.preconnected ⟨v₀, hv₀⟩ ⟨x, hxS⟩).nonempty_neighborSet_left
    (fun h ↦ hxv (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm))
  exact ⟨z, ⟨hzS, (show G.Adj v₀ z from hadj).ne.symm⟩, hadj⟩

private lemma isMinor_pathSquare_of_avoid_last {W : Type*} {H : SimpleGraph W} {m : ℕ}
    {B : W → Set (Fin (m + 1))} (hB : IsMinorModel H (pathSquare (m + 1)) B)
    (havoid : ∀ w, Fin.last m ∉ B w) : IsMinor H (pathSquare m) := by
  let B₀ : W → Set (Fin m) := fun w ↦ Fin.castSucc ⁻¹' B w
  have hlt : ∀ {w} {x : Fin (m + 1)}, x ∈ B w → x.val < m := fun {w x} hx ↦ by
    have hne : x ≠ Fin.last m := fun h ↦ havoid w (h ▸ hx)
    have := x.isLt; have hval : x.val ≠ m := fun h ↦ hne (Fin.ext h); omega
  refine (isMinor_iff H (pathSquare m)).mpr ⟨B₀, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w; obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨x.val, hlt hx⟩, by simp [B₀, hx]⟩
  · intro w
    let iso : (pathSquare (m + 1)).induce (B w) ≃g (pathSquare m).induce (B₀ w) :=
      { toFun := fun x ↦ ⟨⟨x.1.val, hlt x.2⟩, by simp [B₀]⟩
        invFun := fun y ↦ ⟨y.1.castSucc, y.2⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp
        map_rel_iff' := fun {x₁ x₂} ↦ by
          change (pathSquare m).Adj ⟨x₁.1.val, _⟩ ⟨x₂.1.val, _⟩ ↔ (pathSquare (m + 1)).Adj x₁.1 x₂.1
          simp [pathSquare, Fin.ext_iff] }
    exact iso.connected_iff.mp (hB.connected w)
  · exact fun _ _ huv ↦ Set.disjoint_left.mpr fun _ hiu hiv ↦
      Set.disjoint_left.mp (hB.disjoint huv) hiu hiv
  · intro u v huv; obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    exact ⟨⟨x.val, hlt hx⟩, by simp [B₀, hx], ⟨y.val, hlt hy⟩, by simp [B₀, hy],
      ⟨fun h ↦ hxy.1 (Fin.ext (congrArg (Fin.val (n := m)) h)), hxy.2⟩⟩

private lemma not_isMinor_completeBipartiteGraph_two_three_pathSquare :
    ∀ m : ℕ, ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) (pathSquare m) := fun m ↦ by
  induction m with
  | zero => intro h; have hle := h.card_le; simp at hle
  | succ m ih =>
    intro hmin
    by_cases hm4 : m < 4
    · have hle := hmin.card_le
      have hc : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
      rw [hc, Fintype.card_fin] at hle; omega
    · push Not at hm4
      classical
      obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
      let last : Fin (m + 1) := Fin.last m
      let v₁ : Fin (m + 1) := ⟨m - 1, by omega⟩
      let v₂ : Fin (m + 1) := ⟨m - 2, by omega⟩
      let v₃ : Fin (m + 1) := ⟨m - 3, by omega⟩
      have hadj_12 : (pathSquare (m + 1)).Adj v₁ v₂ :=
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [v₁, v₂] at this; omega,
          by simp [v₁, v₂]; omega, by simp [v₁, v₂]; omega⟩
      have hadj_13 : (pathSquare (m + 1)).Adj v₁ v₃ :=
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [v₁, v₃] at this; omega,
          by simp [v₁, v₃]; omega, by simp [v₁, v₃]; omega⟩
      by_cases hex : ∃ u, last ∈ B u
      · obtain ⟨u₀, hu₀⟩ := hex
        have hnot_other : ∀ {w}, w ≠ u₀ → last ∉ B w := fun hne hm_in ↦
          Set.disjoint_left.mp (hB.disjoint hne) hm_in hu₀
        by_cases hne_diff : (B u₀ \ {last}).Nonempty
        · obtain ⟨z₀, hz₀, hlast_z₀⟩ :=
            exists_adj_in_diff_of_connected hu₀ hne_diff (hB.connected u₀)
          let B' : Fin 2 ⊕ Fin 3 → Set (Fin (m + 1)) :=
            fun w ↦ if w = u₀ then B u₀ \ {last} else B w
          have hmodel' : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3))
              (pathSquare (m + 1)) B' := by
            rw [isMinorModel_iff]
            refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun w₁ w₂ hadj ↦ ?_⟩
            · dsimp only [B']
              split_ifs
              · exact hne_diff
              · exact hB.nonempty w
            · dsimp only [B']; by_cases hw : w = u₀
              · rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
                exact induce_diff_singleton_connected hne_diff (hB.connected u₀)
                  fun x _ y _ hxl hly ↦ by
                    rcases (pathSquare_adj_last_iff hm4).mp hxl.symm with rfl | rfl <;>
                      rcases (pathSquare_adj_last_iff hm4).mp hly with rfl | rfl <;>
                      [exact Or.inl rfl; exact Or.inr hadj_12;
                       exact Or.inr hadj_12.symm; exact Or.inl rfl]
              · rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]
                exact hB.connected w
            · dsimp only [B']; refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
              have hx₁' : x ∈ B w₁ := by
                split_ifs at hx₁ with h1 <;> [exact h1 ▸ hx₁.1; exact hx₁]
              have hx₂' : x ∈ B w₂ := by
                split_ifs at hx₂ with h2 <;> [exact h2 ▸ hx₂.1; exact hx₂]
              exact Set.disjoint_left.mp (hB.disjoint hne) hx₁' hx₂'
            · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
              by_cases hw₁ : w₁ = u₀
              · have hw₂ : w₂ ≠ u₀ := fun h ↦ hadj.ne (hw₁.trans h.symm)
                by_cases hxl : x = last
                · subst hxl
                  have hne_yz : z₀ ≠ y := fun h ↦
                    Set.disjoint_left.mp (hB.disjoint hw₂.symm) hz₀.1 (h ▸ hy)
                  refine ⟨z₀, ?_, y, ?_, ?_⟩
                  · dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw₁).elim]; exact hz₀
                  · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₂ h).elim]; exact hy
                  · rcases (pathSquare_adj_last_iff hm4).mp hlast_z₀ with hz | hz <;>
                      rcases (pathSquare_adj_last_iff hm4).mp hxy with hy' | hy' <;>
                      rw [hz, hy'] at hne_yz ⊢ <;>
                      [exact (hne_yz rfl).elim; exact hadj_12;
                       exact hadj_12.symm; exact (hne_yz rfl).elim]
                · refine ⟨x, ?_, y, ?_, hxy⟩
                  · dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw₁).elim]
                    exact ⟨hw₁ ▸ hx, hxl⟩
                  · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₂ h).elim]; exact hy
              · by_cases hw₂ : w₂ = u₀
                · by_cases hyl : y = last
                  · subst hyl
                    have hne_xz : x ≠ z₀ := fun h ↦
                      Set.disjoint_left.mp (hB.disjoint hw₁) hx (h ▸ hz₀.1)
                    refine ⟨x, ?_, z₀, ?_, ?_⟩
                    · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₁ h).elim]; exact hx
                    · dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw₂).elim]; exact hz₀
                    · rcases (pathSquare_adj_last_iff hm4).mp hxy.symm with hx' | hx' <;>
                        rcases (pathSquare_adj_last_iff hm4).mp hlast_z₀ with hz | hz <;>
                        rw [hx', hz] at hne_xz ⊢ <;>
                        [exact (hne_xz rfl).elim; exact hadj_12;
                         exact hadj_12.symm; exact (hne_xz rfl).elim]
                  · refine ⟨x, ?_, y, ?_, hxy⟩
                    · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₁ h).elim]; exact hx
                    · dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw₂).elim]
                      exact ⟨hw₂ ▸ hy, hyl⟩
                · refine ⟨x, ?_, y, ?_, hxy⟩
                  · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₁ h).elim]; exact hx
                  · dsimp only [B']; rw [ite_eq_right_iff.mpr fun h ↦ (hw₂ h).elim]; exact hy
          exact ih (isMinor_pathSquare_of_avoid_last hmodel' fun w ↦ by
            dsimp only [B']
            split_ifs with hw
            · exact fun h ↦ h.2 rfl
            · exact hnot_other hw)
        · have hsing : ∀ x ∈ B u₀, x = last := fun x hx ↦
            by_contra fun hne ↦ hne_diff ⟨x, hx, hne⟩
          rcases u₀ with i₀ | j₀
          · have hex_j : ∀ j : Fin 3,
                ∃ y ∈ B (.inr j), (pathSquare (m + 1)).Adj last y := fun j ↦ by
              obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj
                (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i₀) (.inr j) by simp)
              exact ⟨y, hy, hsing x hx ▸ hxy⟩
            choose f hf_mem hf_adj using hex_j
            have hfinj : Function.Injective f := fun j₁ j₂ h12 ↦ by
              by_contra hne
              exact Set.disjoint_left.mp (hB.disjoint (Sum.inr_injective.ne hne))
                (hf_mem j₁) (h12 ▸ hf_mem j₂)
            have h0 := (pathSquare_adj_last_iff hm4).mp (hf_adj 0)
            have h1 := (pathSquare_adj_last_iff hm4).mp (hf_adj 1)
            have h2 := (pathSquare_adj_last_iff hm4).mp (hf_adj 2)
            have hn01 : f 0 ≠ f 1 := hfinj.ne (by decide)
            have hn02 : f 0 ≠ f 2 := hfinj.ne (by decide)
            have hn12 : f 1 ≠ f 2 := hfinj.ne (by decide)
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
              rcases h2 with h2 | h2 <;> simp_all
          · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hB.exists_adj
              (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j₀) (.inl 0) by simp)
            obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hB.exists_adj
              (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j₀) (.inl 1) by simp)
            rw [hsing x₀ hx₀] at hxy₀; rw [hsing x₁ hx₁] at hxy₁
            have hy_ne : y₀ ≠ y₁ := fun h ↦ Set.disjoint_left.mp
              (hB.disjoint (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)) hy₀ (h ▸ hy₁)
            have hex_lr : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ v₁ ∈ B (.inl i₀) ∧ v₂ ∈ B (.inl i₁) := by
              rcases (pathSquare_adj_last_iff hm4).mp hxy₀ with rfl | rfl <;>
                rcases (pathSquare_adj_last_iff hm4).mp hxy₁ with rfl | rfl <;>
                [exact (hy_ne rfl).elim; exact ⟨0, 1, by decide, hy₀, hy₁⟩;
                 exact ⟨1, 0, by decide, hy₁, hy₀⟩; exact (hy_ne rfl).elim]
            obtain ⟨a₀, a₁, ha01, hv₁_mem, hv₂_mem⟩ := hex_lr
            have hcov_a : ∀ a : Fin 2, a = a₀ ∨ a = a₁ := fun a ↦ by
              fin_cases a <;> fin_cases a₀ <;> fin_cases a₁ <;> simp_all
            by_cases hv₃_mem : v₃ ∈ B (.inl a₀)
            · let B' : Fin 2 ⊕ Fin 3 → Set (Fin (m + 1)) := fun w ↦
                if w = .inr j₀ then {v₁} else if w = .inl a₀ then B (.inl a₀) \ {v₁} else B w
              have hne_a₀ : (B (.inl a₀) \ {v₁}).Nonempty := ⟨v₃, hv₃_mem, fun h ↦ by
                have := congrArg Fin.val h; simp [v₁, v₃] at this; omega⟩
              have hv₁_only : ∀ z ∈ B (.inl a₀) \ {v₁},
                  (pathSquare (m + 1)).Adj v₁ z → z = v₃ := fun z hz hadj ↦ by
                rcases (pathSquare_adj_penult_iff hm4).mp hadj with rfl | rfl | rfl
                · exact (Set.disjoint_left.mp (hB.disjoint (by simp)) hz.1 hu₀).elim
                · exact (Set.disjoint_left.mp (hB.disjoint (Sum.inl_injective.ne ha01))
                    hz.1 hv₂_mem).elim
                · rfl
              have hmodel' : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3))
                  (pathSquare (m + 1)) B' := by
                rw [isMinorModel_iff]
                refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun w₁ w₂ hadj ↦ ?_⟩
                · dsimp only [B']
                  split_ifs
                  · exact Set.singleton_nonempty v₁
                  · exact hne_a₀
                  · exact hB.nonempty w
                · dsimp only [B']; by_cases h1 : w = .inr j₀
                  · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
                    have : Nonempty ({v₁} : Set (Fin (m + 1))) := ⟨⟨v₁, rfl⟩⟩
                    exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
                      rw [Set.mem_singleton_iff] at hx hy; subst hx hy; exact Reachable.refl _⟩
                  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
                    by_cases h2 : w = .inl a₀
                    · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
                      exact induce_diff_singleton_connected hne_a₀ (hB.connected (.inl a₀))
                        fun x hx y hy hxv hyv ↦
                          Or.inl ((hv₁_only x hx hxv.symm).trans (hv₁_only y hy hyv).symm)
                    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
                      exact hB.connected w
                · dsimp only [B']; refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
                  split_ifs at hx₁ with h1a h1b <;> split_ifs at hx₂ with h2a h2b
                  · exact hne (h1a.trans h2a.symm)
                  · rw [Set.mem_singleton_iff] at hx₁; exact hx₂.2 hx₁
                  · rw [Set.mem_singleton_iff] at hx₁; subst hx₁
                    exact Set.disjoint_left.mp (hB.disjoint (Ne.symm h2b)) hv₁_mem hx₂
                  · rw [Set.mem_singleton_iff] at hx₂; exact hx₁.2 hx₂
                  · exact hne (h1b.trans h2b.symm)
                  · exact Set.disjoint_left.mp (hB.disjoint (h1b ▸ hne)) hx₁.1 hx₂
                  · rw [Set.mem_singleton_iff] at hx₂; subst hx₂
                    exact Set.disjoint_left.mp (hB.disjoint h1b) hx₁ hv₁_mem
                  · exact Set.disjoint_left.mp (hB.disjoint (h2b ▸ hne)) hx₁ hx₂.1
                  · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
                · have hlr : ∀ (a : Fin 2) (j : Fin 3), ∃ x ∈ B' (.inl a), ∃ y ∈ B' (.inr j),
                      (pathSquare (m + 1)).Adj x y := fun a j ↦ by
                    by_cases hj : j = j₀
                    · subst hj; rcases hcov_a a with rfl | rfl
                      · exact ⟨v₃, by simp [B', hv₃_mem, hadj_13.ne.symm],
                          v₁, by simp [B'], hadj_13.symm⟩
                      · exact ⟨v₂, by simp [B', ha01.symm, hv₂_mem],
                          v₁, by simp [B'], hadj_12.symm⟩
                    · by_cases ha : a = a₀
                      · rcases ha with rfl; obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj
                          (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl a) (.inr j)
                            by simp)
                        have hxv₁ : x ≠ v₁ := fun h ↦ by
                          rw [h] at hxy
                          rcases (pathSquare_adj_penult_iff hm4).mp hxy with rfl | rfl | rfl
                          · exact Set.disjoint_left.mp
                              (hB.disjoint (Sum.inr_injective.ne hj)) hy hu₀
                          · exact Set.disjoint_left.mp (hB.disjoint (by simp)) hy hv₂_mem
                          · exact Set.disjoint_left.mp (hB.disjoint (by simp)) hy hv₃_mem
                        exact ⟨x, by simp [B', hx, hxv₁], y, by simp [B', hj, hy], hxy⟩
                      · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj
                          (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl a) (.inr j)
                            by simp)
                        exact ⟨x, by simp [B', ha, hx], y, by simp [B', hj, hy], hxy⟩
                  rcases w₁ with a | j <;> rcases w₂ with a' | j'
                  · simp at hadj
                  · exact hlr a j'
                  · obtain ⟨x, hx, y, hy, hxy⟩ := hlr a' j; exact ⟨y, hy, x, hx, hxy.symm⟩
                  · simp at hadj
              exact ih (isMinor_pathSquare_of_avoid_last hmodel' fun w ↦ by
                dsimp only [B']; split_ifs with h1 h2
                · rw [Set.mem_singleton_iff]; intro h
                  have := congrArg Fin.val h; simp [v₁] at this; omega
                · exact fun h ↦ hnot_other (by simp) h.1
                · exact hnot_other h1)
            · have hv₁_sing : ∀ x ∈ B (.inl a₀), x = v₁ := fun x hx ↦ by
                by_contra hne
                obtain ⟨z, hz, hadj_z⟩ := exists_adj_in_diff_of_connected hv₁_mem
                  ⟨x, hx, hne⟩ (hB.connected (.inl a₀))
                rcases (pathSquare_adj_penult_iff hm4).mp hadj_z with rfl | rfl | rfl
                · exact Set.disjoint_left.mp (hB.disjoint (by simp)) hz.1 hu₀
                · exact Set.disjoint_left.mp (hB.disjoint (Sum.inl_injective.ne ha01)) hz.1 hv₂_mem
                · exact hv₃_mem hz.1
              obtain ⟨j₁, j₂, hj12, hj10, hj20⟩ :
                  ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ j₀ ∧ j₂ ≠ j₀ := by
                fin_cases j₀ <;> [exact ⟨1, 2, by decide, by decide, by decide⟩;
                  exact ⟨0, 2, by decide, by decide, by decide⟩;
                  exact ⟨0, 1, by decide, by decide, by decide⟩]
              have hforce_v₃ : ∀ {j : Fin 3}, j ≠ j₀ → v₃ ∈ B (.inr j) := fun {j} hj ↦ by
                obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj
                  (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl a₀) (.inr j) by simp)
                rw [hv₁_sing x hx] at hxy
                rcases (pathSquare_adj_penult_iff hm4).mp hxy with rfl | rfl | rfl
                · exact (Set.disjoint_left.mp (hB.disjoint (Sum.inr_injective.ne hj)) hy hu₀).elim
                · exact (Set.disjoint_left.mp (hB.disjoint (by simp)) hy hv₂_mem).elim
                · exact hy
              exact Set.disjoint_left.mp (hB.disjoint (Sum.inr_injective.ne hj12))
                (hforce_v₃ hj10) (hforce_v₃ hj20)
      · push Not at hex; exact ih (isMinor_pathSquare_of_avoid_last hB hex)

/-- Every cycle square `cyclePowerGraph n 2` with `5 ≤ n` excludes $K_{3,3}+v$ as a minor. -/
theorem not_isMinor_k33PlusV_cyclePowerGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsMinor k33PlusV (cyclePowerGraph n 2) := by
  intro hmin
  by_cases hn6 : n ≤ 6
  · have hle := hmin.card_le
    have hc : Fintype.card (Option (Fin 3 ⊕ Fin 3)) = 7 := by decide
    rw [hc, Fintype.card_fin] at hle; omega
  · have hn7 : 7 ≤ n := by omega
    classical
    obtain ⟨B₀, hB₀⟩ := (isMinor_iff _ _).mp hmin
    obtain ⟨x₀, hx₀⟩ := hB₀.nonempty none
    let φ := cyclePowerShiftIso n (n - 2 + n - x₀.val)
    have hφx₀ : φ x₀ = ⟨n - 2, by omega⟩ := by
      ext; rw [cyclePowerShiftIso_val]; have := x₀.isLt
      rw [show x₀.val + (n - 2 + n - x₀.val) = (n - 2) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let B : Option (Fin 3 ⊕ Fin 3) → Set (Fin n) := fun w ↦ φ '' B₀ w
    have hn2_none : (⟨n - 2, by omega⟩ : Fin n) ∈ B none := ⟨x₀, hx₀, hφx₀⟩
    let u₀ : Fin 3 ⊕ Fin 3 :=
      if hex : ∃ u : Fin 3 ⊕ Fin 3, (⟨n - 1, by omega⟩ : Fin n) ∈ B (some u) then hex.choose
      else .inl 0
    have havoid_two : ∀ {u : Fin 3 ⊕ Fin 3}, u ≠ u₀ →
        ∀ z ∈ B (some u), z.val < n - 2 := fun {u} hu z hz ↦ by
      have hne_n2 : z ≠ ⟨n - 2, by omega⟩ := fun h ↦
        Set.disjoint_left.mp (Set.disjoint_image_of_injective φ.injective
          (hB₀.disjoint (by simp))) hz (h ▸ hn2_none)
      have hne_n1 : z ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ B (some u) := h ▸ hz
        have hex : ∃ w : Fin 3 ⊕ Fin 3, (⟨n - 1, by omega⟩ : Fin n) ∈ B (some w) := ⟨u, hmem⟩
        have hmem_u₀ : (⟨n - 1, by omega⟩ : Fin n) ∈ B (some u₀) := by
          dsimp only [u₀]; split_ifs with h'
          · exact h'.choose_spec
          · exact (h' hex).elim
        exact Set.disjoint_left.mp (Set.disjoint_image_of_injective φ.injective
          (hB₀.disjoint (Option.some_injective _ |>.ne hu))) hmem hmem_u₀
      have := z.isLt
      have hv2 : z.val ≠ n - 2 := fun h ↦ hne_n2 (Fin.ext h)
      have hv1 : z.val ≠ n - 1 := fun h ↦ hne_n1 (Fin.ext h)
      omega
    have hex_emb : ∃ g : Fin 2 ⊕ Fin 3 → Fin 3 ⊕ Fin 3, Function.Injective g ∧ (∀ v, g v ≠ u₀) ∧
        ∀ v₁ v₂, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v₁ v₂ →
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (g v₁) (g v₂) := by
      rcases u₀ with i₀ | j₀
      · let others : Fin 2 → Fin 3 :=
          if i₀ = 0 then ![1, 2] else if i₀ = 1 then ![0, 2] else ![0, 1]
        refine ⟨Sum.map others id, ?_, ?_, fun v₁ v₂ hadj ↦ ?_⟩
        · fin_cases i₀ <;> decide
        · fin_cases i₀ <;> decide
        · rcases v₁ with a | b <;> rcases v₂ with a' | b' <;> simp_all
      · let others : Fin 2 → Fin 3 :=
          if j₀ = 0 then ![1, 2] else if j₀ = 1 then ![0, 2] else ![0, 1]
        let g : Fin 2 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 | .inl a => .inr (others a) | .inr b => .inl b
        refine ⟨g, ?_, ?_, fun v₁ v₂ hadj ↦ ?_⟩
        · fin_cases j₀ <;> decide
        · fin_cases j₀ <;> decide
        · rcases v₁ with a | b <;> rcases v₂ with a' | b' <;> simp_all [g]
    obtain ⟨g, hginj, hg_ne, hg_adj⟩ := hex_emb
    let Bp : Fin 2 ⊕ Fin 3 → Set (Fin (n - 2)) :=
      fun v ↦ {y : Fin (n - 2) | (⟨y.val, by omega⟩ : Fin n) ∈ B (some (g v))}
    have hadj_restrict : ∀ {x y : Fin n} (hx : x.val < n - 2) (hy : y.val < n - 2),
        ((cyclePowerGraph n 2).Adj x y ↔
          (pathSquare (n - 2)).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) := by
      intro x y hx hy; rw [cyclePowerGraph_two_adj_iff hn]
      change _ ↔
        (⟨x.val, hx⟩ : Fin (n - 2)) ≠ ⟨y.val, hy⟩ ∧ x.val ≤ y.val + 2 ∧ y.val ≤ x.val + 2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ne_eq, Fin.ext_iff]
      simp only; omega
    refine not_isMinor_completeBipartiteGraph_two_three_pathSquare (n - 2)
      ((isMinor_iff _ _).mpr ⟨Bp, (isMinorModel_iff _ _ _).mpr ⟨fun v ↦ ?_, fun v ↦ ?_,
        fun v₁ v₂ hv ↦ ?_, fun v₁ v₂ hadj ↦ ?_⟩⟩)
    · obtain ⟨z₀, hz₀⟩ := hB₀.nonempty (some (g v))
      have hz : φ z₀ ∈ B (some (g v)) := ⟨z₀, hz₀, rfl⟩
      exact ⟨⟨(φ z₀).val, havoid_two (hg_ne v) (φ z₀) hz⟩, by simpa [Bp] using hz⟩
    · let iso :
          (cyclePowerGraph n 2).induce (B₀ (some (g v))) ≃g (pathSquare (n - 2)).induce (Bp v) :=
        { toFun := fun z ↦
            have hz : φ z.1 ∈ B (some (g v)) := ⟨z.1, z.2, rfl⟩
            ⟨⟨(φ z.1).val, havoid_two (hg_ne v) (φ z.1) hz⟩, by simpa [Bp] using hz⟩
          invFun := fun y ↦ ⟨φ.symm ⟨y.1.val, by omega⟩, by
            obtain ⟨z, hz, hφz⟩ := y.2
            exact (φ.injective (hφz.trans (φ.apply_symm_apply _).symm)) ▸ hz⟩
          left_inv := fun z ↦ by ext; change (φ.symm (φ z.1)).val = z.1.val; simp
          right_inv := fun y ↦ by ext; change (φ (φ.symm ⟨y.1.val, _⟩)).val = y.1.val; simp
          map_rel_iff' := fun {z₁ z₂} ↦ by
            have hz₁ := havoid_two (hg_ne v) _ ⟨z₁.1, z₁.2, rfl⟩
            have hz₂ := havoid_two (hg_ne v) _ ⟨z₂.1, z₂.2, rfl⟩
            change (pathSquare (n - 2)).Adj ⟨(φ z₁.1).val, hz₁⟩ ⟨(φ z₂.1).val, hz₂⟩ ↔
              (cyclePowerGraph n 2).Adj z₁.1 z₂.1
            rw [← hadj_restrict hz₁ hz₂]; exact φ.map_rel_iff }
      exact iso.connected_iff.mp (hB₀.connected (some (g v)))
    · exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ Set.disjoint_left.mp
        (Set.disjoint_image_of_injective φ.injective
          (hB₀.disjoint (Option.some_injective _ |>.ne (hginj.ne hv)))) hy₁ hy₂
    · obtain ⟨z₁, hz₁, z₂, hz₂, hz_adj⟩ :=
        hB₀.exists_adj (k33PlusV_adj_some_some.mpr (hg_adj v₁ v₂ hadj))
      have h1lt := havoid_two (hg_ne v₁) _ ⟨z₁, hz₁, rfl⟩
      have h2lt := havoid_two (hg_ne v₂) _ ⟨z₂, hz₂, rfl⟩
      exact ⟨⟨(φ z₁).val, h1lt⟩, ⟨z₁, hz₁, rfl⟩, ⟨(φ z₂).val, h2lt⟩, ⟨z₂, hz₂, rfl⟩,
        (hadj_restrict h1lt h2lt).mp (φ.map_rel_iff.mpr hz_adj)⟩

end Papers.arxiv_2310_12283
