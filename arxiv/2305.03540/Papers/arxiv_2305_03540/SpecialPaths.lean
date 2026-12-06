module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Defs

/-!
# $S$-Perfection of Special Paths

Formalization of Lemma `\ref{specialpath}` in Section 2 of G. Ravindra, Sanghita Ghosh, and
Abraham V. M., *Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`):
every special path is $S$-perfect (`IsSpecialPath.isSPerfect`).

## Main declarations

- `IsSpecialPath.isSPerfect`: every special path is $S$-perfect.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 2: `specialpath`
(lines 216–221).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### Special Paths -/

section SpecialPaths

private def IsSpecialPathOf {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (p : Fin (n + 1) → V) (S : Set (Fin n)) (u : S → V),
    Function.Injective p ∧ Function.Injective u ∧
    Disjoint (Set.range p) (Set.range u) ∧ Set.range p ∪ Set.range u = Set.univ ∧
    (∀ i j : Fin (n + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ

private lemma isSpecialPath_iff_exists {V : Type*} {G : SimpleGraph V} :
    IsSpecialPath G ↔ ∃ n : ℕ, IsSpecialPathOf G n :=
  isSpecialPath_iff G

private lemma isSpecialPathOf_disjoint_apply {V : Type*} {n : ℕ} {p : Fin (n + 1) → V}
    {S : Set (Fin n)} {u : S → V} (hdisj : Disjoint (Set.range p) (Set.range u))
    (i : Fin (n + 1)) (e : S) : p i ≠ u e :=
  fun h ↦ Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨e, h.symm⟩

private lemma not_adj_specialPath_u_u {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {p : Fin (n + 1) → V} {S : Set (Fin n)} {u : S → V}
    (hdisj : Disjoint (Set.range p) (Set.range u))
    (huadj : ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ)
    (e₁ e₂ : S) : ¬ G.Adj (u e₁) (u e₂) := by
  rw [huadj e₁ (u e₂)]
  rintro (h | h) <;> exact isSpecialPathOf_disjoint_apply hdisj _ _ h.symm

private lemma specialPath_walk_crossing {V : Type*} {G : SimpleGraph V} {A : Set V}
    {n : ℕ} {p : Fin (n + 1) → V} {S : Set (Fin n)} {u : S → V}
    (hpinj : Function.Injective p) (hdisj : Disjoint (Set.range p) (Set.range u))
    (huniv : Set.range p ∪ Set.range u = Set.univ)
    (hpadj : ∀ i j : Fin (n + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (huadj : ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ)
    (idx : V → ℕ)
    (hidx_p : ∀ i : Fin (n + 1), idx (p i) = 2 * i.val)
    (hidx_u : ∀ e : S, idx (u e) = 2 * e.1.val + 1)
    {a b : A} (w : (G.induce A).Walk a b) (j : Fin (n + 1))
    (ha : idx a.1 ≤ 2 * j.val) (hb : 2 * j.val ≤ idx b.1) :
    ∃ hj : p j ∈ A, ⟨p j, hj⟩ ∈ w.support := by
  induction w with
  | @nil a =>
    rcases Set.eq_univ_iff_forall.mp huniv a.1 with ⟨i, hi⟩ | ⟨e, he⟩
    · rw [← hi, hidx_p] at ha hb
      have hij : i = j := Fin.ext (by omega)
      subst hij
      refine ⟨hi ▸ a.2, ?_⟩
      rw [show (⟨p i, hi ▸ a.2⟩ : A) = a from Subtype.ext hi]
      exact Walk.start_mem_support _
    · rw [← he, hidx_u] at ha hb; omega
  | @cons a a' b hadj q ih =>
    by_cases ha' : idx a'.1 ≤ 2 * j.val
    · obtain ⟨hj, hmem⟩ := ih ha' hb
      exact ⟨hj, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hmem⟩
    · have hadjG : G.Adj a.1 a'.1 := hadj
      rcases Set.eq_univ_iff_forall.mp huniv a.1 with ⟨r, hr⟩ | ⟨e, he⟩ <;>
        rcases Set.eq_univ_iff_forall.mp huniv a'.1 with ⟨s, hs⟩ | ⟨e', he'⟩
      · rw [← hr, hidx_p] at ha; rw [← hs, hidx_p] at ha'; rw [← hr, ← hs, hpadj] at hadjG
        have hrj : r = j := Fin.ext (by omega)
        subst hrj
        refine ⟨hr ▸ a.2, ?_⟩
        rw [show (⟨p r, hr ▸ a.2⟩ : A) = a from Subtype.ext hr]
        exact Walk.start_mem_support _
      · rw [← hr, hidx_p] at ha; rw [← he', hidx_u] at ha'
        rw [← hr, ← he', adj_comm, huadj] at hadjG
        rcases hadjG with h1 | h1
        · have heq := congrArg Fin.val (hpinj h1)
          have hrj : r = j := Fin.ext (by simp only [Fin.val_castSucc] at heq; omega)
          subst hrj
          refine ⟨hr ▸ a.2, ?_⟩
          rw [show (⟨p r, hr ▸ a.2⟩ : A) = a from Subtype.ext hr]
          exact Walk.start_mem_support _
        · have heq := congrArg Fin.val (hpinj h1)
          simp only [Fin.val_succ] at heq; omega
      · rw [← he, hidx_u] at ha; rw [← hs, hidx_p] at ha'; rw [← he, ← hs, huadj] at hadjG
        rcases hadjG with h1 | h1 <;>
          have heq := congrArg Fin.val (hpinj h1.symm) <;>
          [simp only [Fin.val_castSucc] at heq; simp only [Fin.val_succ] at heq] <;> omega
      · exact (not_adj_specialPath_u_u hdisj huadj e e' (he ▸ he' ▸ hadjG)).elim

private lemma isSpecialPath_connectedComponent_induce {V : Type*} {G : SimpleGraph V}
    (h : IsSpecialPath G) (A : Set V) (c : (G.induce A).ConnectedComponent) :
    IsSpecialPath ((G.induce A).induce c.supp) := by
  classical
  obtain ⟨n, p, S, u, hpinj, huinj, hdisj, huniv, hpadj, huadj⟩ :=
    (isSpecialPath_iff G).mp h
  let H := G.induce A
  let K := H.induce c.supp
  let idx : V → ℕ := fun w ↦
    if h1 : ∃ i, p i = w then 2 * h1.choose.val
    else 2 * ((Set.eq_univ_iff_forall.mp huniv w).resolve_left h1).choose.1.val + 1
  have hidx_p : ∀ i : Fin (n + 1), idx (p i) = 2 * i.val := fun i ↦ by
    dsimp only [idx]; split_ifs with h1
    · exact congrArg (2 * Fin.val ·) (hpinj h1.choose_spec)
    · exact absurd ⟨i, rfl⟩ h1
  have hidx_u : ∀ e : S, idx (u e) = 2 * e.1.val + 1 := fun e ↦ by
    dsimp only [idx]; split_ifs with h1
    · exact absurd h1.choose_spec (isSpecialPathOf_disjoint_apply hdisj _ e)
    · have h2 := ((Set.eq_univ_iff_forall.mp huniv (u e)).resolve_left h1).choose_spec
      exact congrArg (fun s : S ↦ 2 * s.1.val + 1) (huinj h2)
  let I : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i : Fin (n + 1) ↦ ∃ hi : p i ∈ A, (⟨p i, hi⟩ : A) ∈ c.supp
  by_cases hIne : I.Nonempty
  · let a := I.min' hIne
    let b := I.max' hIne
    have hab_le : a.val ≤ b.val := Fin.le_def.mp (I.min'_le b (I.max'_mem hIne))
    have hmem_I : ∀ j : Fin (n + 1), j ∈ I ↔ a ≤ j ∧ j ≤ b := by
      intro j
      refine ⟨fun hj ↦ ⟨I.min'_le j hj, I.le_max' j hj⟩, fun ⟨haj, hjb⟩ ↦ ?_⟩
      obtain ⟨haA, hac⟩ := (Finset.mem_filter.mp (I.min'_mem hIne)).2
      obtain ⟨hbA, hbc⟩ := (Finset.mem_filter.mp (I.max'_mem hIne)).2
      obtain ⟨w⟩ := ConnectedComponent.exact (hac.trans hbc.symm)
      obtain ⟨hjA, hmem⟩ := specialPath_walk_crossing hpinj hdisj huniv hpadj huadj idx
        hidx_p hidx_u w j (by simpa [hidx_p] using Fin.le_def.mp haj)
        (by simpa [hidx_p] using Fin.le_def.mp hjb)
      have hreach_aj : H.Reachable ⟨p a, haA⟩ ⟨p j, hjA⟩ := ⟨w.takeUntil ⟨p j, hjA⟩ hmem⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA,
        (ConnectedComponent.eq.mpr hreach_aj).symm.trans hac⟩
    have ha_supp : ∃ haA : p a ∈ A, (⟨p a, haA⟩ : A) ∈ c.supp :=
      (Finset.mem_filter.mp (I.min'_mem hIne)).2
    have hb_supp : ∃ hbA : p b ∈ A, (⟨p b, hbA⟩ : A) ∈ c.supp :=
      (Finset.mem_filter.mp (I.max'_mem hIne)).2
    let hasLeft : Prop := ∃ e : S, e.1.val + 1 = a.val ∧ u e ∈ A
    let hasRight : Prop := ∃ e : S, e.1.val = b.val ∧ u e ∈ A
    let lOff : ℕ := if hasLeft then 1 else 0
    let rOff : ℕ := if hasRight then 1 else 0
    let m : ℕ := lOff + (b.val - a.val) + rOff
    have hp_val_in : ∀ (r : Fin (n + 1)), a.val ≤ r.val → r.val ≤ b.val →
        ∃ (hrA : p r ∈ A), (⟨p r, hrA⟩ : A) ∈ c.supp := fun r h1 h2 ↦
      (Finset.mem_filter.mp ((hmem_I r).mpr ⟨Fin.le_def.mpr h1, Fin.le_def.mpr h2⟩)).2
    have hLeft_supp : ∀ (hl : hasLeft), (⟨u hl.choose, hl.choose_spec.2⟩ : A) ∈ c.supp := by
      intro hl
      have hadjH : H.Adj ⟨u hl.choose, hl.choose_spec.2⟩ ⟨p a, ha_supp.choose⟩ :=
        (huadj _ _).mpr (Or.inr (congrArg p (Fin.ext (by simp [hl.choose_spec.1]))))
      exact (ConnectedComponent.eq.mpr hadjH.reachable).trans ha_supp.choose_spec
    have hRight_supp : ∀ (hr : hasRight), (⟨u hr.choose, hr.choose_spec.2⟩ : A) ∈ c.supp := by
      intro hr
      have hadjH : H.Adj ⟨u hr.choose, hr.choose_spec.2⟩ ⟨p b, hb_supp.choose⟩ :=
        (huadj _ _).mpr (Or.inl (congrArg p (Fin.ext (by simp [hr.choose_spec.1]))))
      exact (ConnectedComponent.eq.mpr hadjH.reachable).trans hb_supp.choose_spec
    let q : Fin (m + 1) → c.supp := fun k ↦
      if hk0 : k.val = 0 ∧ hasLeft then
        ⟨⟨u hk0.2.choose, hk0.2.choose_spec.2⟩, hLeft_supp hk0.2⟩
      else if hks : k.val < lOff + (b.val - a.val + 1) then
        let r : Fin (n + 1) := ⟨a.val + (k.val - lOff), by
          have := b.isLt; have := k.isLt; dsimp [m, lOff, rOff] at *; split_ifs at * <;> omega⟩
        have hr := hp_val_in r (by dsimp [r]; omega) (by
          change a.val + (k.val - lOff) ≤ b.val
          dsimp only [lOff] at hks ⊢; split_ifs at hks ⊢ <;> omega)
        ⟨⟨p r, hr.choose⟩, hr.choose_spec⟩
      else
        have hr : hasRight := by
          by_contra hnr
          have hk_lt := k.isLt
          dsimp only [m, lOff, rOff] at hk_lt hks
          split_ifs at * <;> omega
        ⟨⟨u hr.choose, hr.choose_spec.2⟩, hRight_supp hr⟩
    let S' : Set (Fin m) := {e' : Fin m | lOff ≤ e'.val ∧ e'.val < lOff + (b.val - a.val) ∧
      ∃ e : S, e.1.val = a.val + (e'.val - lOff) ∧ u e ∈ A}
    let u' : S' → c.supp := fun e' ↦
      have he_ex := e'.2.2.2
      let e := he_ex.choose
      have hr := hp_val_in e.1.castSucc
        (by simp only [Fin.val_castSucc]; rw [he_ex.choose_spec.1]; omega)
        (by simp only [Fin.val_castSucc]; rw [he_ex.choose_spec.1]; have := e'.2.2.1; omega)
      have hadjH : H.Adj ⟨u e, he_ex.choose_spec.2⟩ ⟨p e.1.castSucc, hr.choose⟩ :=
        (huadj e _).mpr (Or.inl rfl)
      ⟨⟨u e, he_ex.choose_spec.2⟩, (ConnectedComponent.eq.mpr hadjH.reachable).trans hr.choose_spec⟩
    let qV : Fin (m + 1) → V := fun k ↦
      if hk0 : k.val = 0 ∧ hasLeft then u hk0.2.choose
      else if hks : k.val < lOff + (b.val - a.val + 1) then
        p ⟨a.val + (k.val - lOff), by
          have := b.isLt; dsimp only [lOff] at hks ⊢; split_ifs at hks ⊢ <;> omega⟩
      else if hr : hasRight then u hr.choose
      else p 0
    have hq_eq_qV : ∀ k : Fin (m + 1), (q k).1.1 = qV k := fun k ↦ by
      dsimp only [q, qV]
      by_cases hk0 : k = 0 ∧ hasLeft
      · simp [hk0]
      · by_cases hks : k.val < lOff + (b.val - a.val + 1)
        · simp [Fin.val_eq_zero_iff, hk0, hks]
        · have hr : hasRight := by
            by_contra hnr; have hk_lt := k.isLt
            dsimp only [m, lOff, rOff] at hk_lt hks; split_ifs at hk_lt hks <;> omega
          simp [Fin.val_eq_zero_iff, hk0, hks, hr]
    have hq_left : ∀ (hl : hasLeft) (k : Fin (m + 1)), k.val = 0 →
        (q k).1.1 = u hl.choose := fun hl k hk0 ↦ by
      have hk : k = 0 := Fin.ext hk0; subst hk; rw [hq_eq_qV]; simp [qV, hl]
    have hq_spine : ∀ (k : Fin (m + 1)) (h1 : lOff ≤ k.val)
        (h2 : k.val < lOff + (b.val - a.val + 1)),
        (q k).1.1 = p ⟨a.val + (k.val - lOff), by have := b.isLt; omega⟩ := fun k h1 h2 ↦ by
      have hk0 : ¬ (k = 0 ∧ hasLeft) := by
        rintro ⟨rfl, hl⟩; simp [lOff, hl] at h1
      rw [hq_eq_qV]; dsimp only [qV]; simp [Fin.val_eq_zero_iff, hk0, h2]
    have hq_right : ∀ (hr : hasRight) (k : Fin (m + 1)),
        k.val = lOff + (b.val - a.val + 1) → (q k).1.1 = u hr.choose := fun hr k hk ↦ by
      have hk0 : ¬ (k = 0 ∧ hasLeft) := by rintro ⟨rfl, _⟩; simp at hk
      have hks : ¬ k.val < lOff + (b.val - a.val + 1) := by omega
      rw [hq_eq_qV]; dsimp only [qV]; simp [Fin.val_eq_zero_iff, hk0, hks, hr]
    have hq_val_mem : ∀ k : Fin (m + 1),
        (∃ i : Fin (n + 1), (q k).1.1 = p i ∧ a.val ≤ i.val ∧ i.val ≤ b.val) ∨
        (∃ e : S, (q k).1.1 = u e ∧
          ((k.val = 0 ∧ hasLeft ∧ e.1.val + 1 = a.val) ∨
           (k.val = lOff + (b.val - a.val + 1) ∧ hasRight ∧ e.1.val = b.val))) := fun k ↦ by
      by_cases hk0 : k.val = 0 ∧ hasLeft
      · exact Or.inr ⟨hk0.2.choose, hq_left hk0.2 k hk0.1,
          Or.inl ⟨hk0.1, hk0.2, hk0.2.choose_spec.1⟩⟩
      · by_cases hks : k.val < lOff + (b.val - a.val + 1)
        · have hl : lOff ≤ k.val := by
            by_cases hL : hasLeft
            · have : k.val ≠ 0 := fun h ↦ hk0 ⟨h, hL⟩; simp [lOff, hL]; omega
            · simp [lOff, hL]
          exact Or.inl ⟨⟨a.val + (k.val - lOff), by have := b.isLt; omega⟩, hq_spine k hl hks,
            by dsimp; omega, by dsimp; omega⟩
        · have hk_eq : k.val = lOff + (b.val - a.val + 1) := by
            have hk_lt := k.isLt; dsimp [m, rOff] at hk_lt; split_ifs at hk_lt <;> omega
          have hr : hasRight := by
            by_contra hnr; have hk_lt := k.isLt; dsimp [m, rOff] at hk_lt
            simp [hnr] at hk_lt; omega
          exact Or.inr ⟨hr.choose, hq_right hr k hk_eq, Or.inr ⟨hk_eq, hr, hr.choose_spec.1⟩⟩
    have hq_spine_idx : ∀ {k : Fin (m + 1)} {i : Fin (n + 1)},
        (q k).1.1 = p i → lOff ≤ k.val ∧ k.val < lOff + (b.val - a.val + 1) ∧
          i.val = a.val + (k.val - lOff) := fun {k i} hi ↦ by
      rcases hq_val_mem k with ⟨_, _, _, _⟩ | ⟨e, he, _⟩
      · have hk0 : ¬ (k.val = 0 ∧ hasLeft) := fun h0 ↦
          isSpecialPathOf_disjoint_apply hdisj i h0.2.choose (hi.symm.trans (hq_left h0.2 k h0.1))
        have hl : lOff ≤ k.val := by
          by_cases hL : hasLeft
          · have : k.val ≠ 0 := fun h ↦ hk0 ⟨h, hL⟩; simp [lOff, hL]; omega
          · simp [lOff, hL]
        have hks : k.val < lOff + (b.val - a.val + 1) := by
          by_contra hge; have hk_lt := k.isLt
          have hk_eq : k.val = lOff + (b.val - a.val + 1) := by
            dsimp [m, rOff] at hk_lt; split_ifs at hk_lt <;> omega
          have hr : hasRight := by
            by_contra hnr; dsimp [m, rOff] at hk_lt; simp [hnr] at hk_lt; omega
          exact isSpecialPathOf_disjoint_apply hdisj i hr.choose
            (hi.symm.trans (hq_right hr k hk_eq))
        exact ⟨hl, hks, (congrArg Fin.val (hpinj ((hq_spine k hl hks).symm.trans hi))).symm⟩
      · exact absurd (hi.symm.trans he) (isSpecialPathOf_disjoint_apply hdisj i e)
    have hq_inj : Function.Injective q := fun k₁ k₂ heq ↦ by
      have hval := congrArg (fun x : c.supp ↦ x.1.1) heq
      rcases hq_val_mem k₁ with ⟨i₁, hi₁, _, _⟩ | ⟨e₁, he₁, h1c⟩ <;>
        rcases hq_val_mem k₂ with ⟨i₂, hi₂, _, _⟩ | ⟨e₂, he₂, h2c⟩
      · have := hq_spine_idx hi₁; have := hq_spine_idx hi₂
        have := congrArg Fin.val (hpinj (hi₁.symm.trans (hval.trans hi₂)))
        exact Fin.ext (by omega)
      · exact absurd (hi₁.symm.trans (hval.trans he₂)) (isSpecialPathOf_disjoint_apply hdisj _ _)
      · exact absurd (hi₂.symm.trans (hval.symm.trans he₁))
          (isSpecialPathOf_disjoint_apply hdisj _ _)
      · have heeq := congrArg (fun e : S ↦ e.1.val) (huinj (he₁.symm.trans (hval.trans he₂)))
        rcases h1c with ⟨hk₁, _, he₁v⟩ | ⟨hk₁, _, he₁v⟩ <;>
          rcases h2c with ⟨hk₂, _, he₂v⟩ | ⟨hk₂, _, he₂v⟩ <;>
          [exact Fin.ext (hk₁.trans hk₂.symm); omega; omega; exact Fin.ext (hk₁.trans hk₂.symm)]
    have hu'_val : ∀ e' : S', ∃ (e : S), (u' e').1.1 = u e ∧
        e.1.val = a.val + (e'.1.val - lOff) ∧ lOff ≤ e'.1.val ∧ e'.1.val < lOff + (b.val - a.val) :=
      fun e' ↦ ⟨e'.2.2.2.choose, rfl, e'.2.2.2.choose_spec.1, e'.2.1, e'.2.2.1⟩
    have hu'_inj : Function.Injective u' := fun e₁' e₂' heq ↦ by
      have hval := congrArg (fun x : c.supp ↦ x.1.1) heq
      obtain ⟨e₁, he₁, h1v, h1l, _⟩ := hu'_val e₁'
      obtain ⟨e₂, he₂, h2v, h2l, _⟩ := hu'_val e₂'
      have heeq := congrArg (fun e : S ↦ e.1.val) (huinj (he₁.symm.trans (hval.trans he₂)))
      exact Subtype.ext (Fin.ext (by omega))
    have hdisj' : Disjoint (Set.range q) (Set.range u') := Set.disjoint_left.mpr <| by
      rintro _ ⟨k, rfl⟩ ⟨e', heq⟩
      have hval := congrArg (fun x : c.supp ↦ x.1.1) heq
      obtain ⟨e, he, hev, _, he2⟩ := hu'_val e'
      rcases hq_val_mem k with ⟨i, hi, _, _⟩ | ⟨ek, hek, hkc⟩
      · exact isSpecialPathOf_disjoint_apply hdisj i e (hi.symm.trans (hval.symm.trans he))
      · have heeq := congrArg (fun s : S ↦ s.1.val) (huinj (hek.symm.trans (hval.symm.trans he)))
        rcases hkc with ⟨_, _, hle⟩ | ⟨_, _, hbe⟩ <;> omega
    have huniv' : Set.range q ∪ Set.range u' = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
      rcases Set.eq_univ_iff_forall.mp huniv z.1.1 with ⟨i, hi⟩ | ⟨e, he⟩
      · have hpiA : p i ∈ A := hi ▸ z.1.2
        have hpic : (⟨p i, hpiA⟩ : A) ∈ c.supp := (Subtype.ext hi : (⟨p i, hpiA⟩ : A) = z.1) ▸ z.2
        obtain ⟨hai, hib⟩ := (hmem_I i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpiA, hpic⟩)
        have h1 : lOff ≤ lOff + (i.val - a.val) := Nat.le_add_right _ _
        have h2 : lOff + (i.val - a.val) < lOff + (b.val - a.val + 1) := by
          have := Fin.le_def.mp hib; omega
        refine Or.inl ⟨⟨lOff + (i.val - a.val), by dsimp [m]; omega⟩,
          Subtype.ext (Subtype.ext ?_)⟩
        rw [hq_spine _ h1 h2, ← hi]; congr 1; apply Fin.ext; dsimp; have := Fin.le_def.mp hai; omega
      · have hne_pa : z.1 ≠ ⟨p a, ha_supp.choose⟩ := fun heq ↦
          isSpecialPathOf_disjoint_apply hdisj a e (congrArg Subtype.val heq ▸ he).symm
        obtain ⟨w⟩ := ConnectedComponent.exact (z.2.trans ha_supp.choose_spec.symm)
        have hwalk_step : ∀ {x₁ x₂ : A}, x₁ ≠ x₂ → H.Walk x₁ x₂ → ∃ y : A, H.Adj x₁ y := by
          rintro x₁ x₂ hne (_ | ⟨hadj, _⟩); exacts [absurd rfl hne, ⟨_, hadj⟩]
        obtain ⟨y, hyadj⟩ := hwalk_step hne_pa w
        have hyc : y ∈ c.supp := (ConnectedComponent.eq.mpr hyadj.reachable).symm.trans z.2
        have hyadjG : G.Adj (u e) y.1 := he ▸ hyadj; rw [huadj] at hyadjG
        have heI : e.1.castSucc ∈ I ∨ e.1.succ ∈ I := by
          rcases hyadjG with hcast | hsucc
          · have hpA : p e.1.castSucc ∈ A := hcast ▸ y.2
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpA,
              (Subtype.ext hcast.symm : (⟨p e.1.castSucc, hpA⟩ : A) = y) ▸ hyc⟩)
          · have hpA : p e.1.succ ∈ A := hsucc ▸ y.2
            exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpA,
              (Subtype.ext hsucc.symm : (⟨p e.1.succ, hpA⟩ : A) = y) ▸ hyc⟩)
        have hbounds : (a.val ≤ e.1.val ∧ e.1.val ≤ b.val) ∨
            (a.val ≤ e.1.val + 1 ∧ e.1.val + 1 ≤ b.val) := by
          rcases heI with h1 | h2
          · obtain ⟨h1a, h1b⟩ := (hmem_I _).mp h1
            exact Or.inl ⟨Fin.le_def.mp h1a, Fin.le_def.mp h1b⟩
          · obtain ⟨h2a, h2b⟩ := (hmem_I _).mp h2
            exact Or.inr ⟨by simpa using Fin.le_def.mp h2a, by simpa using Fin.le_def.mp h2b⟩
        by_cases heL : e.1.val + 1 = a.val
        · have hl : hasLeft := ⟨e, heL, he.symm ▸ z.1.2⟩
          refine Or.inl ⟨⟨0, Nat.succ_pos m⟩, Subtype.ext (Subtype.ext ?_)⟩
          rw [hq_left hl _ rfl, ← he]; have := hl.choose_spec.1
          exact congrArg u (Subtype.ext (Fin.ext (by omega)))
        · by_cases heR : e.1.val = b.val
          · have hr : hasRight := ⟨e, heR, he.symm ▸ z.1.2⟩
            have hlt_m : lOff + (b.val - a.val + 1) < m + 1 := by simp [m, rOff, hr]; omega
            refine Or.inl ⟨⟨lOff + (b.val - a.val + 1), hlt_m⟩, Subtype.ext (Subtype.ext ?_)⟩
            rw [hq_right hr _ rfl, ← he]; have := hr.choose_spec.1
            exact congrArg u (Subtype.ext (Fin.ext (by omega)))
          · have hae : a.val ≤ e.1.val := by omega
            have heb : e.1.val < b.val := by omega
            have hlt_m : lOff + (e.1.val - a.val) < m := by dsimp [m]; omega
            have he'S : (⟨lOff + (e.1.val - a.val), hlt_m⟩ : Fin m) ∈ S' :=
              ⟨Nat.le_add_right _ _, by dsimp; omega, e, by dsimp; omega, he.symm ▸ z.1.2⟩
            let s' : S' := ⟨⟨lOff + (e.1.val - a.val), hlt_m⟩, he'S⟩
            refine Or.inr ⟨s', Subtype.ext (Subtype.ext ?_)⟩
            obtain ⟨e₀, he₀, he₀v, _, _⟩ := hu'_val s'
            rw [he₀, ← he]
            exact congrArg u (Subtype.ext (Fin.ext (by rw [he₀v]; dsimp [s']; omega)))
    have hlOff_eq : hasLeft → lOff = 1 := fun hl ↦ by simp [lOff, hl]
    have hq_adj : ∀ k₁ k₂ : Fin (m + 1),
        K.Adj (q k₁) (q k₂) ↔ k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val := fun k₁ k₂ ↦ by
      change G.Adj (q k₁).1.1 (q k₂).1.1 ↔ _
      rcases hq_val_mem k₁ with ⟨i₁, hi₁, _, _⟩ | ⟨e₁, he₁, h1c⟩ <;>
        rcases hq_val_mem k₂ with ⟨i₂, hi₂, _, _⟩ | ⟨e₂, he₂, h2c⟩
      · have := hq_spine_idx hi₁; have := hq_spine_idx hi₂; rw [hi₁, hi₂, hpadj]; omega
      · have := hq_spine_idx hi₁; rw [hi₁, he₂, adj_comm, huadj]
        simp only [hpinj.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        rcases h2c with ⟨hk₂, hl, he₂v⟩ | ⟨hk₂, _, he₂v⟩ <;> [have := hlOff_eq hl; skip] <;> omega
      · have := hq_spine_idx hi₂; rw [he₁, hi₂, huadj]
        simp only [hpinj.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        rcases h1c with ⟨hk₁, hl, he₁v⟩ | ⟨hk₁, _, he₁v⟩ <;> [have := hlOff_eq hl; skip] <;> omega
      · rw [he₁, he₂]
        refine ⟨fun h ↦ absurd h (not_adj_specialPath_u_u hdisj huadj e₁ e₂), fun h ↦ ?_⟩
        rcases h1c with ⟨hk₁, hl₁, _⟩ | ⟨hk₁, _, _⟩ <;>
          rcases h2c with ⟨hk₂, hl₂, _⟩ | ⟨hk₂, _, _⟩ <;>
          [omega; (have := hlOff_eq hl₁; omega); (have := hlOff_eq hl₂; omega); omega]
    have hu'_adj : ∀ (e' : S') (w : c.supp),
        K.Adj (u' e') w ↔ w = q e'.1.castSucc ∨ w = q e'.1.succ := fun e' w ↦ by
      obtain ⟨e, he, hev, h1l, h2l⟩ := hu'_val e'
      have hec : (q e'.1.castSucc).1.1 = p e.1.castSucc := by
        rw [hq_spine e'.1.castSucc (by simpa using h1l) (by simp only [Fin.val_castSucc]; omega)]
        exact congrArg p (Fin.ext (by simp [hev]))
      have hes : (q e'.1.succ).1.1 = p e.1.succ := by
        rw [hq_spine e'.1.succ (by simp only [Fin.val_succ]; omega)
          (by simp only [Fin.val_succ]; omega)]
        exact congrArg p (Fin.ext (by simp [hev]; omega))
      change G.Adj (u' e').1.1 w.1.1 ↔ _; rw [he, huadj, ← hec, ← hes]; simp only [Subtype.ext_iff]
    exact (isSpecialPath_iff K).mpr ⟨m, q, S', u', hq_inj, hu'_inj, hdisj', huniv', hq_adj, hu'_adj⟩
  · obtain ⟨z₀, hz₀⟩ := Quot.exists_rep c
    have hz₀_supp : z₀ ∈ c.supp := hz₀
    have hno_p : ∀ i : Fin (n + 1), ∀ hi : p i ∈ A, (⟨p i, hi⟩ : A) ∉ c.supp := fun i hi hmem ↦
      hIne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hmem⟩⟩
    have hsub : ∀ z ∈ c.supp, z = z₀ := fun z hz ↦ by
      by_contra hne
      obtain ⟨w⟩ := ConnectedComponent.exact (hz.trans hz₀_supp.symm)
      have hwalk_step : ∀ {x₁ x₂ : A}, x₁ ≠ x₂ → H.Walk x₁ x₂ → ∃ y : A, H.Adj x₁ y := by
        rintro x₁ x₂ hne (_ | ⟨hadj, _⟩); exacts [absurd rfl hne, ⟨_, hadj⟩]
      obtain ⟨y, hyadj⟩ := hwalk_step hne w
      have hyc : y ∈ c.supp := (ConnectedComponent.eq.mpr hyadj.reachable).symm.trans hz
      rcases Set.eq_univ_iff_forall.mp huniv z.1 with ⟨i, hi⟩ | ⟨e, he⟩
      · have hpA : p i ∈ A := hi ▸ z.2
        exact hno_p i hpA ((Subtype.ext hi : (⟨p i, hpA⟩ : A) = z).symm ▸ hz)
      · have hyG : G.Adj (u e) y.1 := he ▸ hyadj; rw [huadj] at hyG
        rcases hyG with h1 | h1
        · have hpA : p e.1.castSucc ∈ A := h1 ▸ y.2
          exact hno_p _ hpA ((Subtype.ext h1.symm : (⟨p e.1.castSucc, hpA⟩ : A) = y).symm ▸ hyc)
        · have hpA : p e.1.succ ∈ A := h1 ▸ y.2
          exact hno_p _ hpA ((Subtype.ext h1.symm : (⟨p e.1.succ, hpA⟩ : A) = y).symm ▸ hyc)
    let q : Fin 1 → c.supp := fun _ ↦ ⟨z₀, hz₀_supp⟩
    refine (isSpecialPath_iff K).mpr ⟨0, q, ∅, isEmptyElim,
      fun i j _ ↦ (Fin.eq_zero i).trans (Fin.eq_zero j).symm,
      isEmptyElim, Set.disjoint_left.mpr (by rintro _ _ ⟨e, _⟩; exact e.2),
      Set.eq_univ_iff_forall.mpr (fun z ↦ Or.inl ⟨0, Subtype.ext (hsub z.1 z.2).symm⟩),
      fun i j ↦ by simp [Fin.eq_zero i, Fin.eq_zero j, q], fun e ↦ e.2.elim⟩

private lemma specialPathOf_n_le_one_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : n ≤ 1) (h : IsSpecialPathOf G n) : G.dominationNumber = sIndepNumber G := by
  classical
  obtain ⟨p, _, u, _, _, _, huniv, _, _⟩ := h
  have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.image p ∪ Finset.univ.image u := fun v _ ↦ by
    rcases Set.eq_univ_iff_forall.mp huniv v with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hcard : Fintype.card V ≤ 3 := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.image p).card ≤ n + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_fin (n + 1))
    have h3 : (Finset.univ.image u).card ≤ n := Finset.card_image_le.trans <| by
      rw [Finset.card_univ]
      exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        (Fintype.card_fin n)
    rw [Finset.card_univ] at h1; omega
  exact (isSPerfect_of_card_le_three hcard).dominationNumber_eq_sIndepNumber

private lemma specialPathOf_dominationNumber_eq_sIndepNumber :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      IsSpecialPathOf G n → G.dominationNumber = sIndepNumber G := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hG
    by_cases hn1 : n ≤ 1
    · exact specialPathOf_n_le_one_eq hn1 hG
    obtain ⟨p, S, u, hpinj, huinj, hdisj, huniv, hpadj, huadj⟩ := hG
    by_cases hn2 : n = 2
    · subst hn2
      have hdom1 : G.dominationNumber ≤ 1 :=
        (G.dominationNumber_le_of_isDominatingSet (S := {p 1}) fun w hw ↦ by
          refine ⟨p 1, Finset.mem_singleton_self _, ?_⟩
          have hw_ne : w ≠ p 1 := by simpa using hw
          rcases Set.eq_univ_iff_forall.mp huniv w with ⟨i, rfl⟩ | ⟨e, rfl⟩
          · rw [adj_comm, hpadj]
            have hi_ne : i.val ≠ 1 := fun h ↦ hw_ne (congrArg p (Fin.ext h))
            have := i.isLt; dsimp; omega
          · rw [huadj]; have := e.1.isLt
            rcases (by omega : e.1.val = 0 ∨ e.1.val = 1) with h0 | h1
            · exact Or.inr (congrArg p (Fin.ext (by simp [h0])))
            · exact Or.inl (congrArg p (Fin.ext (by simp [h1])))).trans (by simp)
      have : Nonempty V := ⟨p 0⟩
      have := one_le_sIndepNumber_of_nonempty G; have := sIndepNumber_le_dominationNumber G; omega
    · have hn3 : 3 ≤ n := by omega
      classical
      let p0 : Fin (n + 1) := ⟨0, by omega⟩; let p1 : Fin (n + 1) := ⟨1, by omega⟩
      let G' := G.deleteClosedNeighborhood (p p1)
      let V' := {v : V // v ∉ G.closedNeighborSet (p p1)}
      have hp_cl : ∀ i : Fin (n + 1), p i ∈ G.closedNeighborSet (p p1) ↔ i.val ≤ 2 := fun i ↦ by
        rw [mem_closedNeighborSet, hpadj, hpinj.eq_iff, Fin.ext_iff]
        change i.val = 1 ∨ (1 + 1 = i.val ∨ i.val + 1 = 1) ↔ i.val ≤ 2; omega
      have hu_cl : ∀ e : S, u e ∈ G.closedNeighborSet (p p1) ↔ e.1.val ≤ 1 := fun e ↦ by
        rw [mem_closedNeighborSet, adj_comm, huadj]
        refine ⟨?_, fun hle ↦ Or.inr ?_⟩
        · rintro (heq | h)
          · exact absurd heq.symm (isSpecialPathOf_disjoint_apply hdisj p1 e)
          · rcases h with h | h <;>
              have hv := congrArg Fin.val (hpinj h) <;> dsimp [p1] at hv <;> omega
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · exact Or.inr (congrArg p (Fin.ext (by simp [p1, h0])))
          · exact Or.inl (congrArg p (Fin.ext (by simp [p1, h1])))
      have hp_notMem : ∀ (i : Fin (n + 1)), 3 ≤ i.val → p i ∉ G.closedNeighborSet (p p1) :=
        fun i hi hmem ↦ by have := (hp_cl i).mp hmem; omega
      have hu_notMem : ∀ (e : S), 2 ≤ e.1.val → u e ∉ G.closedNeighborSet (p p1) :=
        fun e he hmem ↦ by have := (hu_cl e).mp hmem; omega
      have hsub_G' : ∃ n' < n, IsSpecialPathOf G' n' := by
        by_cases h2 : ∃ e : S, e.1.val = 2
        · let n' := n - 2
          let q : Fin (n' + 1) → V' := fun j ↦
            if hj : j.val = 0 then ⟨u h2.choose, hu_notMem _ (by rw [h2.choose_spec])⟩
            else ⟨p ⟨j.val + 2, by have := j.isLt; dsimp only [n'] at this; omega⟩,
              hp_notMem _ (by dsimp; omega)⟩
          let qV' : Fin (n' + 1) → V := fun j ↦
            if j.val = 0 then u h2.choose
            else p ⟨j.val + 2, by have := j.isLt; dsimp only [n'] at this; omega⟩
          have hq_eq_qV' : ∀ j : Fin (n' + 1), (q j).1 = qV' j := fun j ↦ by
            by_cases hj : j = 0 <;> simp [q, qV', Fin.val_eq_zero_iff, hj]
          have hq0 : ∀ j : Fin (n' + 1), j.val = 0 → (q j).1 = u h2.choose := fun j hj ↦ by
            have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [hq_eq_qV']; simp [qV']
          have hq_pos : ∀ j : Fin (n' + 1), 0 < j.val →
              (q j).1 = p ⟨j.val + 2, by have := j.isLt; dsimp only [n'] at this; omega⟩ :=
            fun j hj ↦ by
              have hne : j ≠ 0 := fun h ↦ by simp [h] at hj
              rw [hq_eq_qV']; simp [qV', Fin.val_eq_zero_iff, hne]
          let S' : Set (Fin n') := {j : Fin n' | 1 ≤ j.val ∧ ∃ e : S, e.1.val = j.val + 2}
          let u' : S' → V' := fun e' ↦
            ⟨u e'.2.2.choose, hu_notMem _ (by rw [e'.2.2.choose_spec]; omega)⟩
          refine ⟨n', by omega, q, S', u', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j₁ j₂ heq; have hv := congrArg Subtype.val heq
            by_cases h1 : j₁.val = 0 <;> by_cases h2' : j₂.val = 0
            · exact Fin.ext (h1.trans h2'.symm)
            · rw [hq0 _ h1, hq_pos _ (Nat.pos_of_ne_zero h2')] at hv
              exact absurd hv.symm (isSpecialPathOf_disjoint_apply hdisj _ _)
            · rw [hq_pos _ (Nat.pos_of_ne_zero h1), hq0 _ h2'] at hv
              exact absurd hv (isSpecialPathOf_disjoint_apply hdisj _ _)
            · rw [hq_pos _ (Nat.pos_of_ne_zero h1), hq_pos _ (Nat.pos_of_ne_zero h2')] at hv
              exact Fin.ext (by have := congrArg Fin.val (hpinj hv); dsimp at this; omega)
          · intro e₁' e₂' heq
            have heeq := congrArg (fun s : S ↦ s.1.val) (huinj (congrArg Subtype.val heq))
            rw [e₁'.2.2.choose_spec, e₂'.2.2.choose_spec] at heeq
            exact Subtype.ext (Fin.ext (by omega))
          · rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ ⟨e', heq⟩
            have hv := congrArg Subtype.val heq
            by_cases hj : j.val = 0
            · rw [hq0 _ hj] at hv
              have heeq := congrArg (fun s : S ↦ s.1.val) (huinj hv)
              rw [h2.choose_spec, e'.2.2.choose_spec] at heeq; have := e'.2.1; omega
            · rw [hq_pos _ (Nat.pos_of_ne_zero hj)] at hv
              exact isSpecialPathOf_disjoint_apply hdisj _ _ hv.symm
          · rw [Set.eq_univ_iff_forall]; intro ⟨w, hw⟩
            rcases Set.eq_univ_iff_forall.mp huniv w with ⟨i, rfl⟩ | ⟨e, rfl⟩
            · have hi3 : 3 ≤ i.val := by by_contra! hlt; exact hw ((hp_cl i).mpr (by omega))
              refine Or.inl ⟨⟨i.val - 2, by have := i.isLt; dsimp only [n']; omega⟩, Subtype.ext ?_⟩
              rw [hq_pos _ (by dsimp; omega)]; exact congrArg p (Fin.ext (by dsimp; omega))
            · have he2 : 2 ≤ e.1.val := by by_contra! hlt; exact hw ((hu_cl e).mpr (by omega))
              by_cases he2eq : e.1.val = 2
              · refine Or.inl ⟨⟨0, Nat.succ_pos n'⟩, Subtype.ext ?_⟩
                rw [hq0 _ rfl]
                exact congrArg u (Subtype.ext (Fin.ext (h2.choose_spec.trans he2eq.symm)))
              · have he'S : (⟨e.1.val - 2, by have := e.1.isLt; dsimp only [n']; omega⟩ :
                    Fin n') ∈ S' := ⟨by dsimp; omega, e, by dsimp; omega⟩
                refine Or.inr ⟨⟨⟨e.1.val - 2, by have := e.1.isLt; dsimp only [n']; omega⟩, he'S⟩,
                  Subtype.ext ?_⟩
                exact congrArg u (Subtype.ext (Fin.ext (by rw [he'S.2.choose_spec]; dsimp; omega)))
          · intro j₁ j₂; change G.Adj (q j₁).1 (q j₂).1 ↔ _
            by_cases h1 : j₁.val = 0 <;> by_cases h2' : j₂.val = 0
            · rw [hq0 _ h1, hq0 _ h2']; exact ⟨fun ha ↦ (G.irrefl ha).elim, fun _ ↦ by omega⟩
            · rw [hq0 _ h1, hq_pos _ (Nat.pos_of_ne_zero h2'), huadj]
              simp only [hpinj.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h2.choose_spec]
              omega
            · rw [hq_pos _ (Nat.pos_of_ne_zero h1), hq0 _ h2', adj_comm, huadj]
              simp only [hpinj.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h2.choose_spec]
              omega
            · rw [hq_pos _ (Nat.pos_of_ne_zero h1), hq_pos _ (Nat.pos_of_ne_zero h2'), hpadj]
              change (j₁.val + 2) + 1 = j₂.val + 2 ∨ (j₂.val + 2) + 1 = j₁.val + 2 ↔ _; omega
          · intro e' w; change G.Adj (u' e').1 w.1 ↔ _; rw [huadj]
            have h1 : (q e'.1.castSucc).1 = p e'.2.2.choose.1.castSucc := by
              rw [hq_pos _ (by simp; have := e'.2.1; omega)]
              exact congrArg p (Fin.ext (by simp [e'.2.2.choose_spec]))
            have h2s : (q e'.1.succ).1 = p e'.2.2.choose.1.succ := by
              rw [hq_pos _ (by simp)]; exact congrArg p (Fin.ext (by simp [e'.2.2.choose_spec]))
            rw [← h1, ← h2s, Subtype.ext_iff, Subtype.ext_iff]
        · let n' := n - 3
          let q : Fin (n' + 1) → V' := fun j ↦
            ⟨p ⟨j.val + 3, by have := j.isLt; dsimp only [n'] at this; omega⟩,
              hp_notMem _ (by dsimp; omega)⟩
          let S' : Set (Fin n') := {j : Fin n' | ∃ e : S, e.1.val = j.val + 3}
          let u' : S' → V' := fun e' ↦
            ⟨u e'.2.choose, hu_notMem _ (by rw [e'.2.choose_spec]; omega)⟩
          refine ⟨n', by omega, q, S', u', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j₁ j₂ heq
            have := congrArg Fin.val (hpinj (congrArg Subtype.val heq))
            exact Fin.ext (by dsimp at this; omega)
          · intro e₁' e₂' heq
            have heeq := congrArg (fun s : S ↦ s.1.val) (huinj (congrArg Subtype.val heq))
            rw [e₁'.2.choose_spec, e₂'.2.choose_spec] at heeq
            exact Subtype.ext (Fin.ext (by omega))
          · rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ ⟨e', heq⟩
            exact isSpecialPathOf_disjoint_apply hdisj _ _ (congrArg Subtype.val heq).symm
          · rw [Set.eq_univ_iff_forall]; intro ⟨w, hw⟩
            rcases Set.eq_univ_iff_forall.mp huniv w with ⟨i, rfl⟩ | ⟨e, rfl⟩
            · have hi3 : 3 ≤ i.val := by by_contra! hlt; exact hw ((hp_cl i).mpr (by omega))
              refine Or.inl ⟨⟨i.val - 3, by have := i.isLt; dsimp only [n']; omega⟩, Subtype.ext ?_⟩
              dsimp [q]; congr 1; apply Fin.ext; dsimp; omega
            · have he2 : 2 ≤ e.1.val := by by_contra! hlt; exact hw ((hu_cl e).mpr (by omega))
              have he3 : 3 ≤ e.1.val := by by_contra! hlt; exact h2 ⟨e, by omega⟩
              have he'S : (⟨e.1.val - 3, by have := e.1.isLt; dsimp only [n']; omega⟩ :
                  Fin n') ∈ S' := ⟨e, by dsimp; omega⟩
              refine Or.inr ⟨⟨⟨e.1.val - 3, by have := e.1.isLt; dsimp only [n']; omega⟩, he'S⟩,
                Subtype.ext ?_⟩
              exact congrArg u (Subtype.ext (Fin.ext (by rw [he'S.choose_spec]; dsimp; omega)))
          · intro j₁ j₂; change G.Adj (q j₁).1 (q j₂).1 ↔ _; dsimp only [q]; rw [hpadj]
            change (j₁.val + 3) + 1 = j₂.val + 3 ∨ (j₂.val + 3) + 1 = j₁.val + 3 ↔ _; omega
          · intro e' w; change G.Adj (u' e').1 w.1 ↔ _; rw [huadj]
            have h1 : (q e'.1.castSucc).1 = p e'.2.choose.1.castSucc :=
              congrArg p (Fin.ext (by dsimp [q]; simp [e'.2.choose_spec]))
            have h2s : (q e'.1.succ).1 = p e'.2.choose.1.succ :=
              congrArg p (Fin.ext (by dsimp [q]; simp [e'.2.choose_spec]))
            rw [← h1, ← h2s, Subtype.ext_iff, Subtype.ext_iff]
      obtain ⟨n', hn'lt, hG'⟩ := hsub_G'
      have heq' : G'.dominationNumber = sIndepNumber G' := ih n' hn'lt G' hG'
      obtain ⟨D', hD'_dom, hD'_card⟩ := G'.exists_isDominatingSet_card_eq_dominationNumber
      obtain ⟨T', hT'_ind, hT'_card⟩ := exists_isSIndepSet_card_eq_sIndepNumber G'
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let D : Finset V := insert (p p1) (D'.map emb)
      have hD_card : D.card ≤ G'.dominationNumber + 1 := by
        rw [← hD'_card, ← Finset.card_map emb]; exact Finset.card_insert_le _ _
      have hD_dom : G.IsDominatingSet (D : Set V) := fun w hw ↦ by
        by_cases hwcl : w ∈ G.closedNeighborSet (p p1)
        · rw [mem_closedNeighborSet] at hwcl
          exact ⟨p p1, Finset.mem_insert_self _ _,
            (hwcl.resolve_left (fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _))).symm⟩
        · have hwD' : (⟨w, hwcl⟩ : V') ∉ D' := fun hmem ↦
            hw (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨w, hwcl⟩, hmem, rfl⟩))
          obtain ⟨d', hd', hadj⟩ := hD'_dom ⟨w, hwcl⟩ hwD'
          exact ⟨d'.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hadj⟩
      have hdom_le : G.dominationNumber ≤ sIndepNumber G' + 1 :=
        (G.dominationNumber_le_of_isDominatingSet hD_dom).trans (hD_card.trans_eq (by rw [heq']))
      let x : V := if h0 : (⟨0, by omega⟩ : Fin n) ∈ S then u ⟨⟨0, by omega⟩, h0⟩ else p p0
      have hx_cl : x ∈ G.closedNeighborSet (p p1) := by
        dsimp only [x]; split_ifs with h0
        · rw [mem_closedNeighborSet, adj_comm, huadj]
          exact Or.inr (Or.inr (congrArg p (Fin.ext (by simp [p1]))))
        · rw [mem_closedNeighborSet, hpadj]; exact Or.inr (Or.inr (by simp [p0, p1]))
      have hp0_nbr_cl : ∀ y : V, G.Adj (p p0) y → y ∈ G.closedNeighborSet (p p1) := fun y hy ↦ by
        rcases Set.eq_univ_iff_forall.mp huniv y with ⟨i, rfl⟩ | ⟨e, rfl⟩
        · rw [hpadj] at hy; exact (hp_cl i).mpr (by dsimp [p0] at hy; omega)
        · rw [adj_comm, huadj] at hy
          rcases hy with h1 | h1
          · have hv : 0 = e.1.val := by simpa [p0] using congrArg Fin.val (hpinj h1)
            exact (hu_cl e).mpr (by omega)
          · have hv := congrArg Fin.val (hpinj h1); simp [p0] at hv
      have hx_cl_mem : ∀ w ∈ G.closedNeighborSet x,
          w = p p0 ∨ w = p p1 ∨ ∃ e : S, e.1.val = 0 ∧ w = u e := fun w hw ↦ by
        dsimp only [x] at hw; split_ifs at hw with h0
        · rw [mem_closedNeighborSet, huadj] at hw
          rcases hw with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨⟨⟨0, by omega⟩, h0⟩, rfl, rfl⟩)
          · exact Or.inl (congrArg p (Fin.ext (by simp [p0])))
          · exact Or.inr (Or.inl (congrArg p (Fin.ext (by simp [p1]))))
        · rw [mem_closedNeighborSet] at hw
          rcases hw with rfl | hadj
          · exact Or.inl rfl
          · rcases Set.eq_univ_iff_forall.mp huniv w with ⟨i, rfl⟩ | ⟨e, rfl⟩
            · rw [hpadj] at hadj
              exact Or.inr (Or.inl (congrArg p (Fin.ext (by dsimp [p0, p1] at hadj ⊢; omega))))
            · rw [adj_comm, huadj] at hadj
              rcases hadj with h1 | h1
              · have hv := congrArg Fin.val (hpinj h1)
                simp only [p0, Fin.val_castSucc] at hv
                exact Or.inr (Or.inr ⟨e, hv.symm, rfl⟩)
              · have hv := congrArg Fin.val (hpinj h1); simp [p0] at hv
      have hcl_x_sub : G.closedNeighborSet x ⊆ G.closedNeighborSet (p p1) := fun z hz ↦ by
        rcases hx_cl_mem z hz with rfl | rfl | ⟨e, he0, rfl⟩
        exacts [(hp_cl p0).mpr (by simp [p0]), G.self_mem_closedNeighborSet _,
          (hu_cl e).mpr (by omega)]
      let T : Finset V := insert x (T'.map emb)
      have hx_notMem : x ∉ T'.map emb := fun hmem ↦ by
        obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hmem
        have hyx' : y.1 = x := hyx
        have hy_cl : y.1 ∈ G.closedNeighborSet (p p1) := by rw [hyx']; exact hx_cl
        exact y.2 hy_cl
      have hT_card : T.card = sIndepNumber G' + 1 := by
        rw [Finset.card_insert_of_notMem hx_notMem, Finset.card_map, hT'_card]
      have hT_ind : IsSIndepSet G (T : Set V) := by
        intro a ha b hb hab; rw [Set.disjoint_left]; intro z hza hzb
        have hdisj_x_t : ∀ t' : V',
            Disjoint (G.closedNeighborSet x) (G.closedNeighborSet t'.1) := fun t' ↦
          Set.disjoint_left.mpr fun w hwx hwt ↦ by
            rw [mem_closedNeighborSet] at hwt
            rcases hwt with rfl | hadj
            · exact t'.2 (hcl_x_sub hwx)
            · rcases hx_cl_mem w hwx with rfl | rfl | ⟨e, he0, rfl⟩
              · exact t'.2 (hp0_nbr_cl t'.1 hadj.symm)
              · exact t'.2 ((G.mem_closedNeighborSet (p p1) t'.1).mpr (Or.inr hadj.symm))
              · rw [adj_comm, huadj] at hadj
                rcases hadj with h1 | h1 <;> exact t'.2 (h1 ▸ (hp_cl _).mpr (by simp [he0]))
        simp only [T, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, emb] at ha hb
        rcases ha with rfl | ⟨t₁', ht₁', rfl⟩ <;> rcases hb with rfl | ⟨t₂', ht₂', rfl⟩
        · exact hab rfl
        · exact Set.disjoint_left.mp (hdisj_x_t t₂') hza hzb
        · exact Set.disjoint_left.mp (hdisj_x_t t₁') hzb hza
        · have hne' : t₁' ≠ t₂' := fun h ↦ hab (congrArg Subtype.val h)
          by_cases hz : z ∈ G.closedNeighborSet (p p1)
          · have hadj_out : ∀ t' : V', G.Adj z t'.1 →
                t'.1 = p ⟨3, by omega⟩ ∨
                  ∃ h2 : (⟨2, by omega⟩ : Fin n) ∈ S, t'.1 = u ⟨⟨2, by omega⟩, h2⟩ := by
              intro t' hadj
              rcases Set.eq_univ_iff_forall.mp huniv z with ⟨i, rfl⟩ | ⟨e, rfl⟩
              · have hi2 := (hp_cl i).mp hz
                rcases Set.eq_univ_iff_forall.mp huniv t'.1 with ⟨j, hj⟩ | ⟨et, het⟩
                · have hj3 : 3 ≤ j.val := by
                    by_contra! hlt; exact t'.2 (hj ▸ (hp_cl j).mpr (by omega))
                  rw [← hj, hpadj] at hadj
                  exact Or.inl (hj.symm.trans (congrArg p (Fin.ext (by dsimp; omega))))
                · have het2 : 2 ≤ et.1.val := by
                    by_contra! hlt; exact t'.2 (het ▸ (hu_cl et).mpr (by omega))
                  rw [← het, adj_comm, huadj] at hadj
                  rcases hadj with h1 | h1
                  · have hv : i.val = et.1.val := by
                      simpa [Fin.val_castSucc] using congrArg Fin.val (hpinj h1)
                    have he2eq : et.1 = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
                    exact Or.inr ⟨he2eq ▸ et.2, het.symm.trans (congrArg u (Subtype.ext he2eq))⟩
                  · have hv : i.val = et.1.val + 1 := by
                      simpa [Fin.val_succ] using congrArg Fin.val (hpinj h1)
                    omega
              · have he1 := (hu_cl e).mp hz; rw [huadj] at hadj
                rcases hadj with h1 | h1 <;>
                  exact absurd (h1 ▸ (hp_cl _).mpr (by simp; omega)) t'.2
            have hp3_mem_cl : ∀ (t₁ t₂ : V'), t₁ ∈ T' → t₂ ∈ T' → t₁ ≠ t₂ →
                ∀ (h2 : (⟨2, by omega⟩ : Fin n) ∈ S),
                  t₁.1 = p ⟨3, by omega⟩ → t₂.1 = u ⟨⟨2, by omega⟩, h2⟩ → False := by
              intro t₁ t₂ ht₁ ht₂ htne h2 ht₁p ht₂u
              have hp3_not := hp_notMem ⟨3, by omega⟩ (le_refl 3)
              have hadjG' : G'.Adj ⟨p ⟨3, by omega⟩, hp3_not⟩ t₂ := by
                change G.Adj (p ⟨3, by omega⟩) t₂.1
                rw [ht₂u, adj_comm, huadj]; right; exact congrArg p (Fin.ext (by simp))
              exact Set.disjoint_left.mp (hT'_ind ht₁ ht₂ htne)
                ((G'.mem_closedNeighborSet _ _).mpr (Or.inl (Subtype.ext ht₁p.symm)))
                ((G'.mem_closedNeighborSet _ _).mpr (Or.inr hadjG'.symm))
            have hadj1 : G.Adj z t₁'.1 :=
              (((G.mem_closedNeighborSet t₁'.1 z).mp hza).resolve_left
                (fun h : z = t₁'.1 ↦ t₁'.2 (h ▸ hz))).symm
            have hadj2 : G.Adj z t₂'.1 :=
              (((G.mem_closedNeighborSet t₂'.1 z).mp hzb).resolve_left
                (fun h : z = t₂'.1 ↦ t₂'.2 (h ▸ hz))).symm
            rcases hadj_out t₁' hadj1 with h1p | ⟨h2S, h1u⟩ <;>
              rcases hadj_out t₂' hadj2 with h2p | ⟨h2S', h2u⟩
            · exact hne' (Subtype.ext (h1p.trans h2p.symm))
            · exact hp3_mem_cl t₁' t₂' ht₁' ht₂' hne' h2S' h1p h2u
            · exact hp3_mem_cl t₂' t₁' ht₂' ht₁' hne'.symm h2S h2p h1u
            · exact hne' (Subtype.ext (h1u.trans h2u.symm))
          · exact Set.disjoint_left.mp (hT'_ind ht₁' ht₂' hne')
              (hza.imp Subtype.ext id : (⟨z, hz⟩ : V') ∈ G'.closedNeighborSet t₁')
              (hzb.imp Subtype.ext id : (⟨z, hz⟩ : V') ∈ G'.closedNeighborSet t₂')
      have hind_ge : sIndepNumber G' + 1 ≤ sIndepNumber G :=
        hT_card ▸ card_le_sIndepNumber_of_isSIndepSet hT_ind
      have := sIndepNumber_le_dominationNumber G; omega

/-- Every special path is $S$-perfect. -/
theorem IsSpecialPath.isSPerfect {V : Type*} {G : SimpleGraph V} (h : IsSpecialPath G) :
    IsSPerfect G := by
  classical
  intro A
  let H := G.induce (A : Set V)
  rw [H.dominationNumber_eq_sum_connectedComponents, sIndepNumber_eq_sum_connectedComponents H]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨n, hc⟩ :=
    isSpecialPath_iff_exists.mp (isSpecialPath_connectedComponent_induce h (A : Set V) c)
  exact specialPathOf_dominationNumber_eq_sIndepNumber n (H.induce c.supp) hc

end SpecialPaths

end Papers.arxiv_2305_03540
