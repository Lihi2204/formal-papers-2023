module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13587.CycleHubInvariants

/-!
# Cobase-Change Obstructions for Non-Injective and Non-Induced Weak Equivalences

Formalizes Proposition 3.2 and Corollary 3.3 of Goyal and Santhanam,
*Cofibration category structures on the category of graphs* (`arXiv:2301.13587v1`).

## Main Results

- `FinSymGraph.exists_pushout_not_isXHomotopyEquiv_of_not_injective` and
  `FinSymGraph.acyclicCofibration_injective` (Proposition 3.2): any `×`-homotopy equivalence that
  is not injective admits a cobase change that is not a `×`-homotopy equivalence.
- `FinSymGraph.exists_pushout_not_isXHomotopyEquiv_of_not_isInducedEmbedding` and
  `FinSymGraph.acyclicCofibration_isInducedEmbedding` (Corollary 3.3): cofibrations in any
  cofibration category structure on `(FinSymGraph, W_×)` must be induced embeddings.
-/

@[expose] public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

namespace FinSymGraph

private theorem closed_cycle_walk_left {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ}
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₁)
    (p : (t : ℕ) → t < 2 * N → Fin (2 * N))
    (hp0 : ∀ h0 : 0 < 2 * N, g ⟨1, by omega⟩ = .inr (.inl (p 0 h0)))
    (hp_nbr : ∀ t (ht1 : t + 1 < 2 * N) (y : Fin (2 * N)),
      (p t (by omega)).1 + 1 = y.1 ∨ y.1 + 1 = (p t (by omega)).1 →
      y = p (t + 1) ht1 ∨ ∃ (ht' : t - 1 < 2 * N), 1 ≤ t ∧ y = p (t - 1) ht')
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inl (p t ht)) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => intro ht _; exact hp0 ht
    | succ t =>
      intro ht htM
      have hprev := ih t (by omega) (by omega) (by omega)
      have hstep : (attachTwoCycles H a₁ a₂ N).Adj (.inr (.inl (p t (by omega))))
          (g ⟨t + 2, by omega⟩) := by
        have := hadj ⟨t + 1, by omega⟩
        rwa [hprev] at this
      cases hcur : g ⟨t + 2, by omega⟩ with
      | inl a =>
        rw [hcur] at hstep
        rcases hstep with ⟨rfl, _⟩
        have h0eq : (⟨t + 2, by omega⟩ : Fin (M + 1)) = 0 := hinj (hcur.trans hg0.symm)
        have hval := congrArg Fin.val h0eq; dsimp at hval; omega
      | inr y =>
        cases y with
        | inl idx =>
          rw [hcur] at hstep
          rcases hp_nbr t ht idx hstep with rfl | ⟨ht', ht1, rfl⟩
          · rfl
          · exfalso
            have hback := ih (t - 1) (by omega) ht' (by omega)
            have hsub : (t - 1) + 1 = t := by omega
            have hidx_eq : (⟨(t - 1) + 1, by omega⟩ : Fin (M + 1)) = ⟨t, by omega⟩ :=
              Fin.ext hsub
            rw [hidx_eq] at hback
            have heq : (⟨t + 2, by omega⟩ : Fin (M + 1)) = ⟨t, by omega⟩ :=
              hinj (hcur.trans hback.symm)
            have hval := congrArg Fin.val heq; dsimp at hval; omega
        | inr jdx => rw [hcur] at hstep; exact False.elim hstep

private theorem closed_cycle_walk_left_fwd {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ} (_hN : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₁)
    (hg1 : g ⟨1, by omega⟩ = .inr (.inl ⟨0, by omega⟩))
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inl ⟨t, ht⟩) :=
  closed_cycle_walk_left hM g hinj hg0 (fun t ht ↦ ⟨t, ht⟩) (fun _ ↦ hg1)
    (fun t ht1 y hy ↦ by
      have hy_lt := y.2
      rcases hy with h1 | h2
      · exact Or.inl (Fin.ext (by dsimp at h1 ⊢; omega))
      · exact Or.inr ⟨by omega, by dsimp at h2; omega, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
    hadj

private theorem closed_cycle_walk_left_bwd {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ} (_hN : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₁)
    (hg1 : g ⟨1, by omega⟩ = .inr (.inl ⟨2 * N - 1, by omega⟩))
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inl ⟨2 * N - 1 - t, by omega⟩) :=
  closed_cycle_walk_left hM g hinj hg0 (fun t _ ↦ ⟨2 * N - 1 - t, by omega⟩)
    (fun _ ↦ by simpa using hg1)
    (fun t ht1 y hy ↦ by
      have hy_lt := y.2
      rcases hy with h1 | h2
      · exact Or.inr ⟨by omega, by dsimp at h1; omega, Fin.ext (by dsimp at h1 ⊢; omega)⟩
      · exact Or.inl (Fin.ext (by dsimp at h2 ⊢; omega)))
    hadj

private theorem closed_cycle_walk_right {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ}
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₂)
    (p : (t : ℕ) → t < 2 * N + 2 → Fin (2 * N + 2))
    (hp0 : ∀ h0 : 0 < 2 * N + 2, g ⟨1, by omega⟩ = .inr (.inr (p 0 h0)))
    (hp_nbr : ∀ t (ht1 : t + 1 < 2 * N + 2) (y : Fin (2 * N + 2)),
      (p t (by omega)).1 + 1 = y.1 ∨ y.1 + 1 = (p t (by omega)).1 →
      y = p (t + 1) ht1 ∨ ∃ (ht' : t - 1 < 2 * N + 2), 1 ≤ t ∧ y = p (t - 1) ht')
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N + 2) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inr (p t ht)) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => intro ht _; exact hp0 ht
    | succ t =>
      intro ht htM
      have hprev := ih t (by omega) (by omega) (by omega)
      have hstep : (attachTwoCycles H a₁ a₂ N).Adj (.inr (.inr (p t (by omega))))
          (g ⟨t + 2, by omega⟩) := by
        have := hadj ⟨t + 1, by omega⟩
        rwa [hprev] at this
      cases hcur : g ⟨t + 2, by omega⟩ with
      | inl a =>
        rw [hcur] at hstep
        rcases hstep with ⟨rfl, _⟩
        have h0eq : (⟨t + 2, by omega⟩ : Fin (M + 1)) = 0 := hinj (hcur.trans hg0.symm)
        have hval := congrArg Fin.val h0eq; dsimp at hval; omega
      | inr y =>
        cases y with
        | inl idx => rw [hcur] at hstep; exact False.elim hstep
        | inr jdx =>
          rw [hcur] at hstep
          rcases hp_nbr t ht jdx hstep with rfl | ⟨ht', ht1, rfl⟩
          · rfl
          · exfalso
            have hback := ih (t - 1) (by omega) ht' (by omega)
            have hsub : (t - 1) + 1 = t := by omega
            have hidx_eq : (⟨(t - 1) + 1, by omega⟩ : Fin (M + 1)) = ⟨t, by omega⟩ :=
              Fin.ext hsub
            rw [hidx_eq] at hback
            have heq : (⟨t + 2, by omega⟩ : Fin (M + 1)) = ⟨t, by omega⟩ :=
              hinj (hcur.trans hback.symm)
            have hval := congrArg Fin.val heq; dsimp at hval; omega

private theorem closed_cycle_walk_right_fwd {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ}
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₂)
    (hg1 : g ⟨1, by omega⟩ = .inr (.inr ⟨0, by omega⟩))
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N + 2) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inr ⟨t, ht⟩) :=
  closed_cycle_walk_right hM g hinj hg0 (fun t ht ↦ ⟨t, ht⟩) (fun _ ↦ hg1)
    (fun t ht1 y hy ↦ by
      have hy_lt := y.2
      rcases hy with h1 | h2
      · exact Or.inl (Fin.ext (by dsimp at h1 ⊢; omega))
      · exact Or.inr ⟨by omega, by dsimp at h2; omega, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
    hadj

private theorem closed_cycle_walk_right_bwd {H : FinSymGraph} {a₁ a₂ : H.V} {N : ℕ}
    {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → (attachTwoCycles H a₁ a₂ N).V)
    (hinj : Function.Injective g)
    (hg0 : g 0 = .inl a₂)
    (hg1 : g ⟨1, by omega⟩ = .inr (.inr ⟨2 * N + 1, by omega⟩))
    (hadj : ∀ t : Fin M,
      (attachTwoCycles H a₁ a₂ N).Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩)) :
    ∀ t (ht : t < 2 * N + 2) (htM : t + 1 ≤ M),
      g ⟨t + 1, by omega⟩ = .inr (.inr ⟨2 * N + 1 - t, by omega⟩) :=
  closed_cycle_walk_right hM g hinj hg0 (fun t _ ↦ ⟨2 * N + 1 - t, by omega⟩)
    (fun _ ↦ by simpa using hg1)
    (fun t ht1 y hy ↦ by
      have hy_lt := y.2
      rcases hy with h1 | h2
      · exact Or.inr ⟨by omega, by dsimp at h1; omega, Fin.ext (by dsimp at h1 ⊢; omega)⟩
      · exact Or.inl (Fin.ext (by dsimp at h2 ⊢; omega)))
    hadj

private theorem hasAttachedCycle_region (H : FinSymGraph) {a₁ a₂ : H.V}
    {N : ℕ} (hN : 4 ≤ N) (hcard : Fintype.card H.V + 2 ≤ N)
    {S : Set (attachTwoCycles H a₁ a₂ N).V} [Fintype S]
    {u : S} {L : ℕ} (hL_cases : L = 2 * N ∨ L = 2 * N + 2)
    (hc : HasAttachedCycle ((attachTwoCycles H a₁ a₂ N).induce S) L u) :
    (L = 2 * N ∧ (u.1 = .inl a₁ ∨ ∃ i, u.1 = .inr (.inl i))) ∨
    (L = 2 * N + 2 ∧ (u.1 = .inl a₂ ∨ ∃ j, u.1 = .inr (.inr j))) := by
  let G := attachTwoCycles H a₁ a₂ N
  obtain ⟨hL, f, hinj, hdeg, hadj, hu0, hulast⟩ := hc
  have hu_notin : ∀ idx : Fin L, u ≠ f idx := by
    intro idx heq
    by_cases hi0 : idx.1 = 0
    · have h0 : idx = ⟨0, by omega⟩ := Fin.ext hi0
      rw [heq, h0] at hu0
      exact (hdeg ⟨0, by omega⟩).1 hu0
    · by_cases hilast : idx.1 = L - 1
      · have hlast : idx = ⟨L - 1, by omega⟩ := Fin.ext hilast
        rw [heq, hlast] at hulast
        exact (hdeg ⟨L - 1, by omega⟩).1 hulast
      · obtain ⟨_, x, y, _, hnbr⟩ := hdeg idx
        have hadj_a : (G.induce S).Adj (f idx) (f ⟨idx.1 - 1, by omega⟩) := by
          have := hadj ⟨idx.1 - 1, by omega⟩
          have heq1 : (⟨idx.1 - 1 + 1, by omega⟩ : Fin L) = idx := Fin.ext (by dsimp; omega)
          rw [heq1] at this
          exact (G.induce S).symm this
        have hadj_b : (G.induce S).Adj (f idx) (f ⟨idx.1 + 1, by omega⟩) :=
          hadj ⟨idx.1, by omega⟩
        have hadj_0 : (G.induce S).Adj (f idx) (f ⟨0, by omega⟩) := heq ▸ hu0
        have hadj_l : (G.induce S).Adj (f idx) (f ⟨L - 1, by omega⟩) := heq ▸ hulast
        have hab : f ⟨idx.1 - 1, by omega⟩ ≠ f ⟨idx.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val (hinj h); dsimp at this; omega
        have h0l : f ⟨0, by omega⟩ ≠ f ⟨L - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val (hinj h); dsimp at this; omega
        rcases (hnbr _).mp hadj_a with ha | ha <;>
          rcases (hnbr _).mp hadj_b with hb | hb <;>
          rcases (hnbr _).mp hadj_0 with h0 | h0 <;>
          rcases (hnbr _).mp hadj_l with hl | hl <;>
          first
          | exact absurd (ha.trans hb.symm) hab
          | exact absurd (h0.trans hl.symm) h0l
          | (have h1' := congrArg Fin.val (hinj (h0.trans ha.symm));
             have h2' := congrArg Fin.val (hinj (hl.trans hb.symm));
             dsimp at h1' h2'; omega)
          | (have h1' := congrArg Fin.val (hinj (hl.trans ha.symm));
             dsimp at h1'; omega)
  let g : Fin (L + 1) → G.V := fun t ↦ if ht : t.1 = 0 then u.1 else (f ⟨t.1 - 1, by omega⟩).1
  have hginj : Function.Injective g := by
    intro t₁ t₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exact absurd (Subtype.ext heq) (hu_notin _)
    · exact absurd (Subtype.ext heq.symm) (hu_notin _)
    · have := congrArg Fin.val (hinj (Subtype.ext heq))
      dsimp at this; exact Fin.ext (by omega)
  have hg_cycle : ∀ t : Fin (L + 1),
      G.Adj (g t) (g ⟨(t.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hlt1 : t.1 + 1 < L + 1 := by omega
      have hmod : (t.1 + 1) % (L + 1) = 1 := by
        rw [Nat.mod_eq_of_lt hlt1]; omega
      have hg_t : g t = u.1 := dite_eq_left ht0
      have hg_next : g ⟨(t.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ = (f ⟨0, by omega⟩).1 := by
        dsimp only [g]
        rw [dite_eq_right (by omega)]
        congr 2; exact Fin.ext (by simp only; omega)
      rw [hg_t, hg_next]
      exact (induce_adj _ _ _ _).mp hu0
    · by_cases htL : t.1 = L
      · have hmod : (t.1 + 1) % (L + 1) = 0 := by rw [htL, Nat.mod_self]
        have hg_t : g t = (f ⟨L - 1, by omega⟩).1 := by
          dsimp only [g]
          rw [dite_eq_right ht0]
          congr 2; exact Fin.ext (by simp only; omega)
        have hg_next : g ⟨(t.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ = u.1 :=
          dite_eq_left (by simp only; omega)
        rw [hg_t, hg_next]
        exact G.symm ((induce_adj _ _ _ _).mp hulast)
      · have hlt1 : t.1 + 1 < L + 1 := by omega
        have hmod : (t.1 + 1) % (L + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlt1
        have hg_t : g t = (f ⟨t.1 - 1, by omega⟩).1 := dite_eq_right ht0
        have hg_next : g ⟨(t.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ =
            (f ⟨t.1 - 1 + 1, by omega⟩).1 := by
          dsimp only [g]
          rw [dite_eq_right (by omega)]
          congr 2; exact Fin.ext (by simp only; omega)
        rw [hg_t, hg_next]
        exact (induce_adj _ _ _ _).mp (hadj ⟨t.1 - 1, by omega⟩)
  have hex_inr : ∃ t₀ : Fin (L + 1), ∀ a : H.V, g t₀ ≠ .inl a := by
    by_contra! hall
    choose q hq using hall
    have hqinj : Function.Injective q := fun t₁ t₂ h ↦ hginj (by rw [hq t₁, hq t₂, h])
    have := Fintype.card_le_of_injective q hqinj
    simp at this; omega
  have hex_inl : ∃ t₁ : Fin (L + 1), ∃ a : H.V, g t₁ = .inl a := by
    by_contra! hall_inr
    cases hg0' : g 0 with
    | inl a => exact hall_inr 0 a hg0'
    | inr y₀ =>
      cases y₀ with
      | inl i₀ =>
        have hall_left : ∀ m (hm : m < L + 1),
            ∃ idx : Fin (2 * N), g ⟨m, hm⟩ = .inr (.inl idx) := by
          intro m
          induction m with
          | zero => intro _; exact ⟨i₀, hg0'⟩
          | succ m ih =>
            intro hm
            obtain ⟨idx, hidx⟩ := ih (by omega)
            have hadj_m : G.Adj (.inr (.inl idx)) (g ⟨m + 1, hm⟩) := by
              have := hg_cycle ⟨m, by omega⟩
              have hmod : (m + 1) % (L + 1) = m + 1 := Nat.mod_eq_of_lt hm
              simpa [hidx, hmod] using this
            cases hcur : g ⟨m + 1, hm⟩ with
            | inl a => exact absurd hcur (hall_inr _ a)
            | inr y =>
              cases y with
              | inl idx' => exact ⟨idx', rfl⟩
              | inr jdx' => rw [hcur] at hadj_m; exact False.elim hadj_m
        choose q hq using fun t : Fin (L + 1) ↦ hall_left t.1 t.2
        have hqinj : Function.Injective q := fun t₁ t₂ h ↦ hginj (by rw [hq t₁, hq t₂, h])
        have := Fintype.card_le_of_injective q hqinj
        simp at this; omega
      | inr j₀ =>
        have hall_right : ∀ m (hm : m < L + 1),
            ∃ jdx : Fin (2 * N + 2), g ⟨m, hm⟩ = .inr (.inr jdx) ∧
              jdx.1 % 2 = (j₀.1 + m) % 2 := by
          intro m
          induction m with
          | zero => intro _; exact ⟨j₀, hg0', by simp⟩
          | succ m ih =>
            intro hm
            obtain ⟨jdx, hjdx, hpar⟩ := ih (by omega)
            have hadj_m : G.Adj (.inr (.inr jdx)) (g ⟨m + 1, hm⟩) := by
              have := hg_cycle ⟨m, by omega⟩
              have hmod : (m + 1) % (L + 1) = m + 1 := Nat.mod_eq_of_lt hm
              simpa [hjdx, hmod] using this
            cases hcur : g ⟨m + 1, hm⟩ with
            | inl a => exact absurd hcur (hall_inr _ a)
            | inr y =>
              cases y with
              | inl idx' => rw [hcur] at hadj_m; exact False.elim hadj_m
              | inr jdx' =>
                rw [hcur] at hadj_m
                refine ⟨jdx', rfl, ?_⟩
                rcases hadj_m with hup | hdn <;> omega
        rcases hL_cases with rfl | rfl
        · obtain ⟨jL, hjL, hparL⟩ := hall_right (2 * N) (by omega)
          have hadj_wrap : G.Adj (.inr (.inr jL)) (.inr (.inr j₀)) := by
            have := hg_cycle ⟨2 * N, by omega⟩
            have hmod : (2 * N + 1) % (2 * N + 1) = 0 := Nat.mod_self _
            simpa [hjL, hg0', hmod] using this
          rcases hadj_wrap with hup | hdn <;> omega
        · choose q hq using fun t : Fin (2 * N + 2 + 1) ↦ hall_right t.1 t.2
          have hqinj : Function.Injective q := fun t₁ t₂ h ↦
            hginj (by rw [(hq t₁).1, (hq t₂).1, h])
          have := Fintype.card_le_of_injective q hqinj
          simp at this
  have hex_step : ∃ r : Fin (L + 1),
      (∃ c : H.V, g r = .inl c) ∧
      (∀ a : H.V, g ⟨(r.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ ≠ .inl a) := by
    by_contra! hnostep
    obtain ⟨t₀, ht₀⟩ := hex_inr
    obtain ⟨t₁, a₁, ht₁⟩ := hex_inl
    have hreach : ∀ k : ℕ,
        ∃ c : H.V, g ⟨(t₁.1 + k) % (L + 1), Nat.mod_lt _ (by omega)⟩ = .inl c := by
      intro k
      induction k with
      | zero =>
        have hmod0 : (t₁.1 + 0) % (L + 1) = t₁.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt t₁.2]
        have hidx0 : (⟨(t₁.1 + 0) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = t₁ :=
          Fin.ext hmod0
        rw [hidx0]
        exact ⟨a₁, ht₁⟩
      | succ k ih =>
        obtain ⟨c, hc⟩ := ih
        have hstep := hnostep ⟨(t₁.1 + k) % (L + 1), Nat.mod_lt _ (by omega)⟩ ⟨c, hc⟩
        have hmod : ((t₁.1 + k) % (L + 1) + 1) % (L + 1) = (t₁.1 + (k + 1)) % (L + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hidx : (⟨((t₁.1 + k) % (L + 1) + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (L + 1)) = ⟨(t₁.1 + (k + 1)) % (L + 1), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hmod
        rwa [hidx] at hstep
    obtain ⟨c, hc⟩ := hreach ((L + 1 - t₁.1) + t₀.1)
    have hmod : (t₁.1 + ((L + 1 - t₁.1) + t₀.1)) % (L + 1) = t₀.1 := by
      have : t₁.1 + ((L + 1 - t₁.1) + t₀.1) = (L + 1) + t₀.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt t₀.2]
    have hidx : (⟨(t₁.1 + ((L + 1 - t₁.1) + t₀.1)) % (L + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (L + 1)) = t₀ := Fin.ext hmod
    rw [hidx] at hc
    exact ht₀ c hc
  obtain ⟨r, ⟨c, hgr⟩, hgr1⟩ := hex_step
  let g' : Fin (L + 1) → G.V := fun t ↦ g ⟨(r.1 + t.1) % (L + 1), Nat.mod_lt _ (by omega)⟩
  have hg'inj : Function.Injective g' := by
    intro t₁ t₂ heq
    have h1 := congrArg Fin.val (hginj heq)
    dsimp at h1
    exact Fin.ext ((Nat.ModEq.add_left_cancel' r.1 h1).eq_of_lt_of_lt t₁.2 t₂.2)
  have hg'0 : g' 0 = .inl c := by
    have hmod : (r.1 + (0 : Fin (L + 1)).1) % (L + 1) = r.1 := by
      change (r.1 + 0) % (L + 1) = r.1
      rw [Nat.add_zero, Nat.mod_eq_of_lt r.2]
    have hidx : (⟨(r.1 + (0 : Fin (L + 1)).1) % (L + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (L + 1)) = r := Fin.ext hmod
    dsimp only [g']
    rwa [hidx]
  have hg'adj : ∀ t : Fin L, G.Adj (g' ⟨t.1, by omega⟩) (g' ⟨t.1 + 1, by omega⟩) := by
    intro t
    have := hg_cycle ⟨(r.1 + t.1) % (L + 1), Nat.mod_lt _ (by omega)⟩
    have hmod : ((r.1 + t.1) % (L + 1) + 1) % (L + 1) = (r.1 + (t.1 + 1)) % (L + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hidx : (⟨((r.1 + t.1) % (L + 1) + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (L + 1)) = ⟨(r.1 + (t.1 + 1)) % (L + 1), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hmod
    dsimp only [g']
    rwa [hidx] at this
  have hg'wrap : G.Adj (g' ⟨L, by omega⟩) (g' 0) := by
    have := hg_cycle ⟨(r.1 + L) % (L + 1), Nat.mod_lt _ (by omega)⟩
    have hmod1 : ((r.1 + L) % (L + 1) + 1) % (L + 1) = (r.1 + (0 : Fin (L + 1)).1) % (L + 1) := by
      have hsum : r.1 + L + 1 = (L + 1) + r.1 := by omega
      change ((r.1 + L) % (L + 1) + 1) % (L + 1) = (r.1 + 0) % (L + 1)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum]
      simp
    have hidx : (⟨((r.1 + L) % (L + 1) + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (L + 1)) = ⟨(r.1 + (0 : Fin (L + 1)).1) % (L + 1), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hmod1
    dsimp only [g']
    rwa [hidx] at this
  have hu_in_g' : ∃ t₀ : Fin (L + 1), g' t₀ = u.1 := by
    refine ⟨⟨(L + 1 - r.1) % (L + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp only [g']
    have hmod : (r.1 + (L + 1 - r.1) % (L + 1)) % (L + 1) = 0 := by
      by_cases hr0 : r.1 = 0
      · simp [hr0]
      · have hlt : L + 1 - r.1 < L + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : r.1 + (L + 1 - r.1) = L + 1 := by omega
        rw [this, Nat.mod_self]
    simp [g, hmod]
  have hadj01 : G.Adj (.inl c) (g' ⟨1, by omega⟩) := hg'0 ▸ hg'adj ⟨0, by omega⟩
  cases hg1' : g' ⟨1, by omega⟩ with
  | inl a => exact absurd hg1' (hgr1 a)
  | inr y =>
    rw [hg1'] at hadj01
    cases y with
    | inl idx =>
      rcases hadj01 with ⟨hc1, h0 | hlast⟩
      · have hg'0' : g' 0 = .inl a₁ := hg'0.trans (congrArg Sum.inl hc1)
        have hw := closed_cycle_walk_left_fwd (by omega) (by omega) g' hg'inj hg'0'
          (hg1'.trans (congrArg Sum.inr (congrArg Sum.inl (Fin.ext h0)))) hg'adj
        rcases hL_cases with rfl | rfl
        · obtain ⟨t₀, ht₀⟩ := hu_in_g'
          left; refine ⟨rfl, ?_⟩
          by_cases ht0z : t₀.1 = 0
          · left; have : t₀ = 0 := Fin.ext ht0z; rw [← ht₀, this, hg'0']
          · right; refine ⟨⟨t₀.1 - 1, by omega⟩, ?_⟩
            have h1 := hw (t₀.1 - 1) (by omega) (by omega)
            have heq : (⟨t₀.1 - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = t₀ :=
              Fin.ext (by dsimp; omega)
            rw [heq, ht₀] at h1; exact h1
        · exfalso
          have h2N := hw (2 * N - 1) (by omega) (by omega)
          have hstep2N := hg'adj ⟨2 * N, by omega⟩
          have hidx2N : (⟨2 * N, by omega⟩ : Fin (2 * N + 2 + 1)) =
              ⟨2 * N - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx2N, h2N] at hstep2N
          cases hcur : g' ⟨2 * N + 1, by omega⟩ with
          | inl a =>
            rw [hcur] at hstep2N
            rcases hstep2N with ⟨rfl, _⟩
            have : (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 2 + 1)) = 0 :=
              hg'inj (hcur.trans hg'0'.symm)
            have := congrArg Fin.val this; dsimp at this; omega
          | inr y' =>
            cases y' with
            | inl idx' =>
              have := idx'.2
              rw [hcur] at hstep2N
              rcases hstep2N with hup | hdn
              · simp at hup; omega
              · have hlt : 2 * N - 2 < 2 * N := by omega
                have hidx_eq : idx' = ⟨2 * N - 2, hlt⟩ := Fin.ext (by simp at hdn; dsimp; omega)
                have h2N2 := hw (2 * N - 2) hlt (by omega)
                have hidx2N2 : (⟨2 * N - 2 + 1, by omega⟩ : Fin (2 * N + 2 + 1)) =
                    ⟨2 * N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx2N2] at h2N2
                have heq : (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 2 + 1)) =
                    ⟨2 * N - 1, by omega⟩ :=
                  hg'inj (hcur.trans ((congrArg Sum.inr (congrArg Sum.inl hidx_eq)).trans
                    h2N2.symm))
                have := congrArg Fin.val heq; dsimp at this; omega
            | inr jdx' => rw [hcur] at hstep2N; exact False.elim hstep2N
      · have hg'0' : g' 0 = .inl a₁ := hg'0.trans (congrArg Sum.inl hc1)
        have hw := closed_cycle_walk_left_bwd (by omega) (by omega) g' hg'inj hg'0'
          (hg1'.trans (congrArg Sum.inr (congrArg Sum.inl
            (Fin.ext (by simp at hlast ⊢; omega)))))
          hg'adj
        rcases hL_cases with rfl | rfl
        · obtain ⟨t₀, ht₀⟩ := hu_in_g'
          left; refine ⟨rfl, ?_⟩
          by_cases ht0z : t₀.1 = 0
          · left; have : t₀ = 0 := Fin.ext ht0z; rw [← ht₀, this, hg'0']
          · right; refine ⟨⟨2 * N - 1 - (t₀.1 - 1), by omega⟩, ?_⟩
            have h1 := hw (t₀.1 - 1) (by omega) (by omega)
            have heq : (⟨t₀.1 - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = t₀ :=
              Fin.ext (by dsimp; omega)
            rw [heq, ht₀] at h1; exact h1
        · exfalso
          have h2N := hw (2 * N - 1) (by omega) (by omega)
          have hstep2N := hg'adj ⟨2 * N, by omega⟩
          have hidx2N : (⟨2 * N, by omega⟩ : Fin (2 * N + 2 + 1)) =
              ⟨2 * N - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h0eq : (⟨2 * N - 1 - (2 * N - 1), by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ :=
            Fin.ext (by simp)
          rw [hidx2N, h2N, h0eq] at hstep2N
          cases hcur : g' ⟨2 * N + 1, by omega⟩ with
          | inl a =>
            rw [hcur] at hstep2N
            rcases hstep2N with ⟨rfl, _⟩
            have : (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 2 + 1)) = 0 :=
              hg'inj (hcur.trans hg'0'.symm)
            have := congrArg Fin.val this; dsimp at this; omega
          | inr y' =>
            cases y' with
            | inl idx' =>
              have := idx'.2
              rw [hcur] at hstep2N
              rcases hstep2N with hup | hdn
              · have hlt : 2 * N - 1 - (2 * N - 2) < 2 * N := by omega
                have hidx_eq : idx' = ⟨2 * N - 1 - (2 * N - 2), hlt⟩ :=
                  Fin.ext (by simp at hup; dsimp; omega)
                have h2N2 := hw (2 * N - 2) (by omega) (by omega)
                have hidx2N2 : (⟨2 * N - 2 + 1, by omega⟩ : Fin (2 * N + 2 + 1)) =
                    ⟨2 * N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx2N2] at h2N2
                have heq : (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 2 + 1)) =
                    ⟨2 * N - 1, by omega⟩ :=
                  hg'inj (hcur.trans ((congrArg Sum.inr (congrArg Sum.inl hidx_eq)).trans
                    h2N2.symm))
                have := congrArg Fin.val heq; dsimp at this; omega
              · simp at hdn
            | inr jdx' => rw [hcur] at hstep2N; exact False.elim hstep2N
    | inr jdx =>
      rcases hadj01 with ⟨hc2, h0 | hlast⟩
      · have hg'0' : g' 0 = .inl a₂ := hg'0.trans (congrArg Sum.inl hc2)
        have hw := closed_cycle_walk_right_fwd (by omega) g' hg'inj hg'0'
          (hg1'.trans (congrArg Sum.inr (congrArg Sum.inr (Fin.ext h0)))) hg'adj
        rcases hL_cases with rfl | rfl
        · exfalso
          have h2N := hw (2 * N - 1) (by omega) (by omega)
          have hwrap := hg'wrap
          have hidx2N : (⟨2 * N, by omega⟩ : Fin (2 * N + 1)) =
              ⟨2 * N - 1 + 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hidx2N, h2N, hg'0'] at hwrap
          rcases hwrap with ⟨_, h0' | hlast'⟩
          · simp at h0'; omega
          · simp at hlast'
        · obtain ⟨t₀, ht₀⟩ := hu_in_g'
          right; refine ⟨rfl, ?_⟩
          by_cases ht0z : t₀.1 = 0
          · left; have : t₀ = 0 := Fin.ext ht0z; rw [← ht₀, this, hg'0']
          · right; refine ⟨⟨t₀.1 - 1, by omega⟩, ?_⟩
            have h1 := hw (t₀.1 - 1) (by omega) (by omega)
            have heq : (⟨t₀.1 - 1 + 1, by omega⟩ : Fin (2 * N + 2 + 1)) = t₀ :=
              Fin.ext (by dsimp; omega)
            rw [heq, ht₀] at h1; exact h1
      · have hg'0' : g' 0 = .inl a₂ := hg'0.trans (congrArg Sum.inl hc2)
        have hw := closed_cycle_walk_right_bwd (by omega) g' hg'inj hg'0'
          (hg1'.trans (congrArg Sum.inr (congrArg Sum.inr
            (Fin.ext (by simp at hlast ⊢; omega)))))
          hg'adj
        rcases hL_cases with rfl | rfl
        · exfalso
          have h2N := hw (2 * N - 1) (by omega) (by omega)
          have hwrap := hg'wrap
          have hidx2N : (⟨2 * N, by omega⟩ : Fin (2 * N + 1)) =
              ⟨2 * N - 1 + 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hidx2N, h2N, hg'0'] at hwrap
          rcases hwrap with ⟨_, h0' | hlast'⟩
          · simp at h0'; omega
          · simp at hlast'; omega
        · obtain ⟨t₀, ht₀⟩ := hu_in_g'
          right; refine ⟨rfl, ?_⟩
          by_cases ht0z : t₀.1 = 0
          · left; have : t₀ = 0 := Fin.ext ht0z; rw [← ht₀, this, hg'0']
          · right; refine ⟨⟨2 * N + 1 - (t₀.1 - 1), by omega⟩, ?_⟩
            have h1 := hw (t₀.1 - 1) (by omega) (by omega)
            have heq : (⟨t₀.1 - 1 + 1, by omega⟩ : Fin (2 * N + 2 + 1)) = t₀ :=
              Fin.ext (by dsimp; omega)
            rw [heq, ht₀] at h1; exact h1

/-- When `a₁ ≠ a₂`, `¬ H.Adj a₁ a₂`, and `Fintype.card H.V + 2 ≤ N`, no induced subgraph of
`attachTwoCycles H a₁ a₂ N` satisfies `HasAdjacentAttachedCycles`. -/
theorem not_hasAdjacentAttachedCycles_attachTwoCycles (H : FinSymGraph) {a₁ a₂ : H.V}
    (hne : a₁ ≠ a₂) (hnadj : ¬ H.Adj a₁ a₂) {N : ℕ} (hN : 4 ≤ N)
    (hcard : Fintype.card H.V + 2 ≤ N)
    (S : Set (attachTwoCycles H a₁ a₂ N).V) [Fintype S] :
    ¬ HasAdjacentAttachedCycles ((attachTwoCycles H a₁ a₂ N).induce S) N := by
  rintro ⟨u, v, hadj, hcu, hcv⟩
  have hu_reg := hasAttachedCycle_region H hN hcard (Or.inl rfl) hcu
  have hv_reg := hasAttachedCycle_region H hN hcard (Or.inr rfl) hcv
  have hu' : u.1 = .inl a₁ ∨ ∃ i, u.1 = .inr (.inl i) := by
    rcases hu_reg with ⟨_, h⟩ | ⟨h2, _⟩
    · exact h
    · omega
  have hv' : v.1 = .inl a₂ ∨ ∃ j, v.1 = .inr (.inr j) := by
    rcases hv_reg with ⟨h1, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  have hadjG : (attachTwoCycles H a₁ a₂ N).Adj u.1 v.1 := (induce_adj _ _ _ _).mp hadj
  rcases hu' with hu1 | ⟨i, hui⟩ <;> rcases hv' with hv2 | ⟨j, hvj⟩
  · rw [hu1, hv2] at hadjG; exact hnadj hadjG
  · rw [hu1, hvj] at hadjG; exact hne hadjG.1
  · rw [hui, hv2] at hadjG; exact hne hadjG.1.symm
  · rw [hui, hvj] at hadjG; exact False.elim hadjG

/-! ### Proposition 3.2 and Corollary 3.3 -/

/-- **Proposition 3.2 (`arXiv:2301.13587`, Proposition 3.2)**:
If `f : A ⟶ B` is a `×`-homotopy equivalence that is not injective, there exist a graph `C`,
a morphism `g : A ⟶ C`, and a pushout `P` of `B \xleftarrow{f} A \xrightarrow{g} C` such that
the cobase change `C ⟶ P` is not a `×`-homotopy equivalence. -/
theorem exists_pushout_not_isXHomotopyEquiv_of_not_injective {A B : FinSymGraph}
    (f : A ⟶ B) (hf : IsXHomotopyEquiv f) (hninj : ¬ Function.Injective f) :
    ∃ (C P : FinSymGraph) (g : A ⟶ C) (inlP : B ⟶ P) (inrP : C ⟶ P),
      IsPushout f g inlP inrP ∧ ¬ IsXHomotopyEquiv inrP := by
  have hex : ∃ a₁ a₂ : A.V, a₁ ≠ a₂ ∧ f a₁ = f a₂ := by
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨a₁, a₂, heq, hne⟩ := hninj
    exact ⟨a₁, a₂, hne, heq⟩
  obtain ⟨a₁, a₂, hne, hfeq⟩ := hex
  by_cases hA_simple : A.IsSimple
  · have hB_simple : B.IsSimple := by
      obtain ⟨g, _, _⟩ := hf
      exact fun b hbb ↦ hA_simple (g b) (map_adj g hbb)
    refine ⟨addEdgeGraph A a₁ a₂, pushout f (addEdgeHom A a₁ a₂),
      addEdgeHom A a₁ a₂, pushoutInl f (addEdgeHom A a₁ a₂),
      pushoutInr f (addEdgeHom A a₁ a₂), isPushout_pushout f (addEdgeHom A a₁ a₂), ?_⟩
    intro hinr
    have hC_simple : (addEdgeGraph A a₁ a₂).IsSimple := isSimple_addEdgeGraph hA_simple hne
    have hP_loop : (pushout f (addEdgeHom A a₁ a₂)).IsLoopedAt
        (pushoutInr f (addEdgeHom A a₁ a₂) a₁) := by
      have hadjC : (addEdgeGraph A a₁ a₂).Adj a₁ a₂ := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hadjP := map_adj (pushoutInr f (addEdgeHom A a₁ a₂)) hadjC
      have hcomm : pushoutInr f (addEdgeHom A a₁ a₂) a₂ =
          pushoutInr f (addEdgeHom A a₁ a₂) a₁ := by
        have h1 : pushoutInr f (addEdgeHom A a₁ a₂) a₂ =
            pushoutInl f (addEdgeHom A a₁ a₂) (f a₂) :=
          congrArg (fun k : A ⟶ pushout f (addEdgeHom A a₁ a₂) ↦ k a₂)
            (pushout_comm f (addEdgeHom A a₁ a₂)).symm
        have h2 : pushoutInr f (addEdgeHom A a₁ a₂) a₁ =
            pushoutInl f (addEdgeHom A a₁ a₂) (f a₁) :=
          congrArg (fun k : A ⟶ pushout f (addEdgeHom A a₁ a₂) ↦ k a₁)
            (pushout_comm f (addEdgeHom A a₁ a₂)).symm
        rw [hfeq] at h2
        exact h1.trans h2.symm
      rwa [hcomm] at hadjP
    obtain ⟨k, _, _⟩ := hinr
    exact not_isSimple_of_hom k (fun hP ↦ hP _ hP_loop) hC_simple
  · let N := Fintype.card A.V + Fintype.card B.V + 4
    have hN : 4 ≤ N := by omega
    have hcardA : Fintype.card A.V + 2 ≤ N := by omega
    refine ⟨attachTwoCycles A a₁ a₂ N, attachTwoCycles B (f a₁) (f a₂) N,
      attachTwoCyclesInl A a₁ a₂ N, attachTwoCyclesInl B (f a₁) (f a₂) N,
      attachTwoCyclesMap f a₁ a₂ N, isPushout_attachTwoCycles f a₁ a₂ N, ?_⟩
    intro hinr
    obtain ⟨S, instS, hSstiff⟩ := exists_isStiffSubgraph (attachTwoCycles A a₁ a₂ N)
    obtain ⟨T, instT, hTstiff, hThub⟩ :
        ∃ (T : Set (attachTwoCycles B (f a₁) (f a₂) N).V) (_ : Fintype T),
          (attachTwoCycles B (f a₁) (f a₂) N).IsStiffSubgraph T ∧
          HasLongCycleHub4 ((attachTwoCycles B (f a₁) (f a₂) N).induce T) N := by
      rw [← hfeq]
      obtain ⟨T₀, instT₀, hT₀stiff, hT₀hub, _⟩ :=
        exists_stiffSubgraph_hasLongCycleHub4 B (f a₁) hN
      exact ⟨T₀, instT₀, hT₀stiff, hT₀hub⟩
    obtain ⟨e⟩ := stiffSubgraph_iso_of_isXHomotopyEquiv hinr hSstiff hTstiff
    exact not_hasLongCycleHub4_attachTwoCycles A hne hN hcardA S
      ((hasLongCycleHub4_iff_of_iso e N).mpr hThub)

/-- Corollary of Proposition 3.2: in any cofibration category structure on
`(FinSymGraph, xHomotopyEquivProperty)`, every acyclic cofibration is injective. -/
theorem acyclicCofibration_injective
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = xHomotopyEquivProperty)
    {A B : FinSymGraph} (f : A ⟶ B)
    (hcof : S.cofibrations f) (hweq : IsXHomotopyEquiv f) :
    Function.Injective f := by
  by_contra hninj
  obtain ⟨C, P, g, inlP, inrP, hpo, hninr⟩ :=
    exists_pushout_not_isXHomotopyEquiv_of_not_injective f hweq hninj
  have hcobase := S.pushout_acyclicCofibration hpo (hW ▸ hweq) hcof
  rw [hW] at hcobase
  exact hninr hcobase.1

/-- **Corollary 3.3 (`arXiv:2301.13587`, Corollary 3.3 / Goyal–Santhanam 2021, Remark 3.2)**:
If `f : A ⟶ B` is a `×`-homotopy equivalence that is not an induced embedding, there exist
`g : A ⟶ C` and a pushout `P` such that the cobase change `C ⟶ P` is not a
`×`-homotopy equivalence. -/
theorem exists_pushout_not_isXHomotopyEquiv_of_not_isInducedEmbedding {A B : FinSymGraph}
    (f : A ⟶ B) (hf : IsXHomotopyEquiv f) (hnemb : ¬ IsInducedEmbedding f) :
    ∃ (C P : FinSymGraph) (g : A ⟶ C) (inlP : B ⟶ P) (inrP : C ⟶ P),
      IsPushout f g inlP inrP ∧ ¬ IsXHomotopyEquiv inrP := by
  by_cases hinj : Function.Injective f
  · have hex : ∃ a₁ a₂ : A.V, B.Adj (f a₁) (f a₂) ∧ ¬ A.Adj a₁ a₂ := by
      rw [isInducedEmbedding_iff] at hnemb
      push Not at hnemb
      exact hnemb hinj
    obtain ⟨a₁, a₂, hBadj, hnAadj⟩ := hex
    let N := Fintype.card A.V + Fintype.card B.V + 4
    have hN : 4 ≤ N := by omega
    have hcardA : Fintype.card A.V + 2 ≤ N := by omega
    have hcardB : Fintype.card B.V + 2 ≤ N := by omega
    let C := attachTwoCycles A a₁ a₂ N
    let P := attachTwoCycles B (f a₁) (f a₂) N
    refine ⟨C, P, attachTwoCyclesInl A a₁ a₂ N, attachTwoCyclesInl B (f a₁) (f a₂) N,
      attachTwoCyclesMap f a₁ a₂ N, isPushout_attachTwoCycles f a₁ a₂ N, ?_⟩
    intro hinr
    by_cases haeq : a₁ = a₂
    · subst haeq
      obtain ⟨S, instS, hSstiff, _, hShub⟩ :=
        exists_stiffSubgraph_hasLongCycleHub4 A a₁ hN
      obtain ⟨T, instT, hTstiff⟩ := exists_isStiffSubgraph P
      obtain ⟨e⟩ := stiffSubgraph_iso_of_isXHomotopyEquiv hinr hSstiff hTstiff
      exact not_hasLooplessLongCycleHub4_attachTwoCycles_self_looped B hBadj hN hcardB T
        ((hasLooplessLongCycleHub4_iff_of_iso e N).mp (hShub hnAadj))
    · obtain ⟨S, instS, hSstiff⟩ := exists_isStiffSubgraph C
      obtain ⟨T, instT, hTstiff, hThub⟩ :=
        exists_stiffSubgraph_hasAdjacentAttachedCycles B hN hBadj
      obtain ⟨e⟩ := stiffSubgraph_iso_of_isXHomotopyEquiv hinr hSstiff hTstiff
      exact not_hasAdjacentAttachedCycles_attachTwoCycles A haeq hnAadj hN hcardA S
        ((hasAdjacentAttachedCycles_iff_of_iso e N).mpr hThub)
  · exact exists_pushout_not_isXHomotopyEquiv_of_not_injective f hf hinj

/-- Corollary 3.3 (`arXiv:2301.13587`, Corollary 3.3): in any cofibration category structure on
`(FinSymGraph, xHomotopyEquivProperty)`, every acyclic cofibration is an induced embedding. -/
theorem acyclicCofibration_isInducedEmbedding
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = xHomotopyEquivProperty)
    {A B : FinSymGraph} (f : A ⟶ B)
    (hcof : S.cofibrations f) (hweq : IsXHomotopyEquiv f) :
    IsInducedEmbedding f := by
  by_contra hnemb
  obtain ⟨C, P, g, inlP, inrP, hpo, hninr⟩ :=
    exists_pushout_not_isXHomotopyEquiv_of_not_isInducedEmbedding f hweq hnemb
  have hcobase := S.pushout_acyclicCofibration hpo (hW ▸ hweq) hcof
  rw [hW] at hcobase
  exact hninr hcobase.1

end FinSymGraph

end Papers.arxiv_2301_13587
