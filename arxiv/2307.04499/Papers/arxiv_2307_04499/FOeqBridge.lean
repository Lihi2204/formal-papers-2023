module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.FOeqEF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-!
# Equivalence of `FO[~]` synthesis games with parametrised vector games and Lemma 1

Formalizes the game equivalence between partitioned `FO[~]` reactive synthesis and parametrised
vector games (Lemma 11 of Bérard et al., FoSSaCS 2020, proved unconditionally under standard Lean
axioms) and **Lemma 1 (`lem:more_is_better`)** of `arXiv:2307.04499`.

## Main results

* `hasPartWin_iff_vectorGame_systemWins`: System has an `(nS, nE)`-winning strategy for
  `φ ∈ FO[~]` iff System wins `gameOfFormula aS aE φ` with `(nS, nE)` pebbles.
* `lemma_more_is_better`: **Lemma 1** (`lem:more_is_better`, `main.tex:592-595`).
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Prefix monotonicity, append updates, and stabilization -/

private lemma procLocS_prefix_le {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (e : Event aS aE nS nE 0) (p : Fin nS) :
    procLocS (.fin h) B p ≤ procLocS (.fin (h ++ [e])) B p := by
  intro a
  rw [procLocS_apply, procLocS_apply]
  change (cappedCard B _).val ≤ (cappedCard B _).val
  dsimp only [DataWord.pos_fin]
  simp only [DataWord.eventAt_fin]
  rw [le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)]
  obtain ⟨s, hcard, hs⟩ := (le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)).mp le_rfl
  let emb : Fin h.length ↪ Fin (h ++ [e]).length :=
    ⟨fun i => ⟨i.val, by simp; omega⟩, fun i j hij => Fin.ext (Fin.mk.inj hij)⟩
  refine ⟨s.map emb, by rw [Finset.card_map, hcard], fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  change (h ++ [e])[i.val] = _
  rw [List.getElem_append_left i.isLt]
  exact hs i hi

private lemma procLocE_prefix_le {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (e : Event aS aE nS nE 0) (p : Fin nE) :
    procLocE (.fin h) B p ≤ procLocE (.fin (h ++ [e])) B p := by
  intro a
  rw [procLocE_apply, procLocE_apply]
  change (cappedCard B _).val ≤ (cappedCard B _).val
  dsimp only [DataWord.pos_fin]
  simp only [DataWord.eventAt_fin]
  rw [le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)]
  obtain ⟨s, hcard, hs⟩ := (le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)).mp le_rfl
  let emb : Fin h.length ↪ Fin (h ++ [e]).length :=
    ⟨fun i => ⟨i.val, by simp; omega⟩, fun i j hij => Fin.ext (Fin.mk.inj hij)⟩
  refine ⟨s.map emb, by rw [Finset.card_map, hcard], fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  change (h ++ [e])[i.val] = _
  rw [List.getElem_append_left i.isLt]
  exact hs i hi

private lemma card_filter_append_singleton {α : Type*} [DecidableEq α]
    (h : List α) (e target : α) :
    (Finset.univ.filter fun i : Fin (h ++ [e]).length => (h ++ [e])[i.val] = target).card =
      (Finset.univ.filter fun i : Fin h.length => h[i.val] = target).card +
        if e = target then 1 else 0 := by
  let lastIdx : Fin (h ++ [e]).length := ⟨h.length, by simp⟩
  let initS : Finset (Fin (h ++ [e]).length) :=
    (Finset.univ.filter fun i : Fin h.length => h[i.val] = target).map
      ⟨fun i => ⟨i.val, by simp; omega⟩, fun i j hij => Fin.ext (Fin.mk.inj hij)⟩
  have hnot : lastIdx ∉ initS := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    have : i.val = h.length := congrArg Fin.val hi
    omega
  have heq_set : (Finset.univ.filter fun i : Fin (h ++ [e]).length => (h ++ [e])[i.val] = target) =
      if e = target then insert lastIdx initS else initS := by
    ext i
    by_cases hlt : i.val < h.length
    · have hne : i ≠ lastIdx := fun he => by
        have hv : i.val = h.length := congrArg Fin.val he; omega
      have hget : (h ++ [e])[i.val] = h[i.val] := List.getElem_append_left hlt
      have hmem_init : i ∈ initS ↔ h[i.val] = target := by
        simp only [initS, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => by
            have hv : j.val = i.val := congrArg Fin.val hji
            simpa [hv] using hj,
          fun h' => ⟨⟨i.val, hlt⟩, h', Fin.ext rfl⟩⟩
      by_cases hmatch : e = target
      · simp only [ite_eq_left hmatch, Finset.mem_insert, hne, false_or, Finset.mem_filter,
          Finset.mem_univ, true_and, hget, hmem_init]
      · simp only [ite_eq_right hmatch, Finset.mem_filter, Finset.mem_univ, true_and, hget,
          hmem_init]
    · have hlt' : i.val < h.length + 1 := by
        simpa [List.length_append, List.length_singleton] using i.isLt
      have hieq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
      subst hieq
      have hget : (h ++ [e])[lastIdx.val] = e := by simp [lastIdx]
      by_cases hmatch : e = target
      · subst hmatch; simp [hget]
      · simp [hmatch, hget, hnot]
  rw [heq_set]
  by_cases hmatch : e = target
  · simp [hmatch, Finset.card_insert_of_notMem hnot, initS]
  · simp [hmatch, initS]

private lemma procLocS_append_sys {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (a : Fin aS) (p : Fin nS) :
    procLocS (.fin (h ++ [.inl (a, .inl p)])) B =
      Function.update (procLocS (.fin h) B) p
        (Function.update (procLocS (.fin h) B p) a
          ⟨min B ((procLocS (.fin h) B p a).val + 1), by omega⟩) := by
  classical
  funext q b
  apply Fin.ext
  rw [procLocS_apply]
  dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
  rw [cappedCard_eq_min_card, card_filter_append_singleton]
  have hprev : (procLocS (.fin h) B q b).val =
      min B (Finset.univ.filter fun i : Fin h.length => h[i.val] = .inl (b, .inl q)).card := by
    rw [procLocS_apply]; dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
  by_cases hqp : q = p
  · subst hqp
    by_cases hba : b = a
    · subst hba; simp only [Function.update_self, ite_true, hprev]; omega
    · have hne : (Sum.inl (a, Sum.inl q) : Event aS aE nS nE 0) ≠ .inl (b, .inl q) := by
        intro he; exact hba (by cases he; rfl)
      simp only [Function.update_self, Function.update_of_ne hba, ite_eq_right hne, add_zero, hprev]
  · have hne : (Sum.inl (a, Sum.inl p) : Event aS aE nS nE 0) ≠ .inl (b, .inl q) := by
      intro he; exact hqp (by cases he; rfl)
    simp only [Function.update_of_ne hqp, ite_eq_right hne, add_zero, hprev]

private lemma procLocE_append_sys {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (s : SysEvent aS nS 0) :
    procLocE (.fin (h ++ [.inl s])) B = procLocE (.fin h) B := by
  classical
  funext q b
  apply Fin.ext
  rw [procLocE_apply, procLocE_apply]
  dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
  rw [cappedCard_eq_min_card, cappedCard_eq_min_card, card_filter_append_singleton]
  simp

private lemma procLocS_append_env {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (e : EnvEvent aE nE 0) :
    procLocS (.fin (h ++ [.inr e])) B = procLocS (.fin h) B := by
  classical
  funext q b
  apply Fin.ext
  rw [procLocS_apply, procLocS_apply]
  dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
  rw [cappedCard_eq_min_card, cappedCard_eq_min_card, card_filter_append_singleton]
  simp

private lemma procLocE_append_env {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) (a : Fin aE) (p : Fin nE) :
    procLocE (.fin (h ++ [.inr (a, .inl p)])) B =
      Function.update (procLocE (.fin h) B) p
        (Function.update (procLocE (.fin h) B p) a
          ⟨min B ((procLocE (.fin h) B p a).val + 1), by omega⟩) := by
  classical
  funext q b
  apply Fin.ext
  rw [procLocE_apply]
  dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
  rw [cappedCard_eq_min_card, card_filter_append_singleton]
  have hprev : (procLocE (.fin h) B q b).val =
      min B (Finset.univ.filter fun i : Fin h.length => h[i.val] = .inr (b, .inl q)).card := by
    rw [procLocE_apply]; dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
  by_cases hqp : q = p
  · subst hqp
    by_cases hba : b = a
    · subst hba; simp only [Function.update_self, ite_true, hprev]; omega
    · have hne : (Sum.inr (a, Sum.inl q) : Event aS aE nS nE 0) ≠ .inr (b, .inl q) := by
        intro he; exact hba (by cases he; rfl)
      simp only [Function.update_self, Function.update_of_ne hba, ite_eq_right hne, add_zero, hprev]
  · have hne : (Sum.inr (a, Sum.inl p) : Event aS aE nS nE 0) ≠ .inr (b, .inl q) := by
      intro he; exact hqp (by cases he; rfl)
    simp only [Function.update_of_ne hqp, ite_eq_right hne, add_zero, hprev]

private lemma wordConfS_nil {aS aE nS nE : ℕ} (B : ℕ) :
    wordConfS (.fin ([] : List (Event aS aE nS nE 0))) B = initConf aS B nS := by
  classical
  have h0 : procLocS (.fin ([] : List (Event aS aE nS nE 0))) B = fun _ => initLoc aS B := by
    funext p a
    apply Fin.ext
    rw [procLocS_apply, initLoc_val]
    dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
    simp
  funext l
  rw [wordConfS_eq_hist, hist_apply, h0]
  by_cases hl : l = initLoc aS B
  · subst hl; simp
  · rw [initConf_of_ne hl]; simp [Ne.symm hl]

private lemma wordConfE_nil {aS aE nS nE : ℕ} (B : ℕ) :
    wordConfE (.fin ([] : List (Event aS aE nS nE 0))) B = initConf aE B nE := by
  classical
  have h0 : procLocE (.fin ([] : List (Event aS aE nS nE 0))) B = fun _ => initLoc aE B := by
    funext p a
    apply Fin.ext
    rw [procLocE_apply, initLoc_val]
    dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
    simp
  funext l
  rw [wordConfE_eq_hist, hist_apply, h0]
  by_cases hl : l = initLoc aE B
  · subst hl; simp
  · rw [initConf_of_ne hl]; simp [Ne.symm hl]

/-- Stabilization of a single capped event count along prefixes of an infinite word. -/
private lemma cappedCard_inf_stabilizes {α : Type*} (B : ℕ) (f : ℕ → α) (target : α) :
    ∃ N : ℕ, ∀ k ≥ N,
      cappedCard B (fun i : Fin ((List.range k).map f).length =>
          ((List.range k).map f)[i.val] = target) =
        cappedCard B (fun i : ℕ => f i = target) := by
  classical
  obtain ⟨s, hcard, hs⟩ :=
    (le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B fun i : ℕ => f i = target).isLt)).mp le_rfl
  let N := s.sup (· + 1)
  refine ⟨N, fun k hk => Fin.ext (le_antisymm ?_ ?_)⟩
  · rw [le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)]
    obtain ⟨t, htcard, ht⟩ :=
      (le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)).mp le_rfl
    refine ⟨t.map ⟨Fin.val, Fin.val_injective⟩, by rw [Finset.card_map, htcard], fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hlt : i.val < k := by
      have hi' := i.isLt; simp only [List.length_map, List.length_range] at hi'; exact hi'
    have hti := ht i hi
    simp only [List.getElem_map, List.getElem_range] at hti
    exact hti
  · rw [le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B _).isLt)]
    have hsub : ∀ i ∈ s, i < ((List.range k).map f).length := fun i hi => by
      simp only [List.length_map, List.length_range]
      have := Finset.le_sup (f := fun x : ℕ => x + 1) hi; omega
    let t : Finset (Fin ((List.range k).map f).length) :=
      s.attach.image fun ⟨i, hi⟩ => ⟨i, hsub i hi⟩
    have htcard : t.card = s.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨i₁, _⟩ ⟨i₂, _⟩ h; exact Subtype.ext (Fin.mk.inj h)
    refine ⟨t, htcard.trans hcard, fun j hj => ?_⟩
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hj
    simp [hs i hi]

private lemma inf_wordConf_stabilizes {aS aE nS nE : ℕ} (B : ℕ)
    (f : ℕ → Event aS aE nS nE 0) :
    ∃ N : ℕ, ∀ k ≥ N,
      wordConfS (.fin ((List.range k).map f)) B = wordConfS (.inf f) B ∧
      wordConfE (.fin ((List.range k).map f)) B = wordConfE (.inf f) B := by
  classical
  have hS_wit : ∀ (p : Fin nS) (a : Fin aS),
      ∃ N : ℕ, ∀ k ≥ N, procLocS (.fin ((List.range k).map f)) B p a = procLocS (.inf f) B p a :=
    fun p a => by
      obtain ⟨N, hN⟩ := cappedCard_inf_stabilizes B f (.inl (a, .inl p))
      exact ⟨N, fun k hk => by
        rw [procLocS_apply, procLocS_apply]
        dsimp only [DataWord.pos_fin, DataWord.pos_inf]
        simp only [DataWord.eventAt_fin, DataWord.eventAt_inf]
        exact hN k hk⟩
  have hE_wit : ∀ (p : Fin nE) (a : Fin aE),
      ∃ N : ℕ, ∀ k ≥ N, procLocE (.fin ((List.range k).map f)) B p a = procLocE (.inf f) B p a :=
    fun p a => by
      obtain ⟨N, hN⟩ := cappedCard_inf_stabilizes B f (.inr (a, .inl p))
      exact ⟨N, fun k hk => by
        rw [procLocE_apply, procLocE_apply]
        dsimp only [DataWord.pos_fin, DataWord.pos_inf]
        simp only [DataWord.eventAt_fin, DataWord.eventAt_inf]
        exact hN k hk⟩
  let NS := (Finset.univ : Finset (Fin nS × Fin aS)).sup fun x => (hS_wit x.1 x.2).choose
  let NE := (Finset.univ : Finset (Fin nE × Fin aE)).sup fun x => (hE_wit x.1 x.2).choose
  refine ⟨max NS NE, fun k hk => ⟨?_, ?_⟩⟩
  · have heq : procLocS (.fin ((List.range k).map f)) B = procLocS (.inf f) B := by
      funext p a
      have hle : (hS_wit p a).choose ≤ k :=
        (Finset.le_sup (f := fun x : Fin nS × Fin aS => (hS_wit x.1 x.2).choose)
          (Finset.mem_univ (p, a))).trans (le_trans (le_max_left _ _) hk)
      exact (hS_wit p a).choose_spec k hle
    rw [wordConfS_eq_hist, wordConfS_eq_hist, heq]
  · have heq : procLocE (.fin ((List.range k).map f)) B = procLocE (.inf f) B := by
      funext p a
      have hle : (hE_wit p a).choose ≤ k :=
        (Finset.le_sup (f := fun x : Fin nE × Fin aE => (hE_wit x.1 x.2).choose)
          (Finset.mem_univ (p, a))).trans (le_trans (le_max_right _ _) hk)
      exact (hE_wit p a).choose_spec k hle
    rw [wordConfE_eq_hist, wordConfE_eq_hist, heq]

/-- Environment can append a finite sequence of Environment events reaching any reachable `CE'`. -/
private lemma exists_env_seq_reaching {aS aE nS nE : ℕ} (B : ℕ)
    (h : List (Event aS aE nS nE 0)) {CE' : Conf aE B}
    (hR : Reach (wordConfE (.fin h) B) CE') :
    ∃ eSeq : List (EnvEvent aE nE 0),
      wordConfE (.fin (h ++ eSeq.map Sum.inr)) B = CE' ∧
      wordConfS (.fin (h ++ eSeq.map Sum.inr)) B = wordConfS (.fin h) B := by
  classical
  obtain ⟨m, a, b, ha, hb, hab⟩ := reach_iff_exists_pebble_le.mp hR
  obtain ⟨e, he⟩ := exists_equiv_of_hist_eq (ha.trans (wordConfE_eq_hist (.fin h) B))
  let target : Fin nE → Loc aE B := b ∘ e.symm
  have hle_t : ∀ p : Fin nE, procLocE (.fin h) B p ≤ target p := by
    intro p
    have h1 := he (e.symm p)
    simp only [Equiv.apply_symm_apply] at h1
    dsimp only [target, Function.comp_apply]
    rw [h1]
    exact hab (e.symm p)
  have hhist_t : hist target = CE' := by rw [hist_comp_equiv, hb]
  suffices hgen : ∀ (gap : ℕ) (h₀ : List (Event aS aE nS nE 0)),
      (∀ p, procLocE (.fin h₀) B p ≤ target p) →
      (∑ p : Fin nE, ∑ act : Fin aE, ((target p act).val - (procLocE (.fin h₀) B p act).val)) ≤
        gap →
      ∃ eSeq : List (EnvEvent aE nE 0),
        procLocE (.fin (h₀ ++ eSeq.map Sum.inr)) B = target ∧
        wordConfS (.fin (h₀ ++ eSeq.map Sum.inr)) B = wordConfS (.fin h₀) B by
    obtain ⟨eSeq, hE, hS⟩ := hgen _ h hle_t le_rfl
    exact ⟨eSeq, by rw [wordConfE_eq_hist, hE, hhist_t], hS⟩
  intro gap
  induction gap with
  | zero =>
    intro h₀ hle hgap
    refine ⟨[], ?_, by simp⟩
    funext p act
    apply Fin.ext
    have h1 : ∑ act' : Fin aE, ((target p act').val - (procLocE (.fin h₀) B p act').val) = 0 := by
      have := Finset.single_le_sum (f := fun q => ∑ act' : Fin aE,
        ((target q act').val - (procLocE (.fin h₀) B q act').val))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have h2 := Finset.single_le_sum (f := fun act' : Fin aE =>
        ((target p act').val - (procLocE (.fin h₀) B p act').val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ act)
    have hle' : (procLocE (.fin h₀) B p act).val ≤ (target p act).val := hle p act
    simp only [List.map_nil, List.append_nil]
    omega
  | succ gap ih =>
    intro h₀ hle hgap
    by_cases heq : procLocE (.fin h₀) B = target
    · exact ⟨[], by simpa using heq, by simp⟩
    · have hex : ∃ (p : Fin nE) (act : Fin aE),
          (procLocE (.fin h₀) B p act).val < (target p act).val := by
        by_contra hall
        push Not at hall
        apply heq
        funext p act
        exact Fin.ext (le_antisymm (hle p act) (hall p act))
      obtain ⟨p₀, act₀, hlt₀⟩ := hex
      let h₁ := h₀ ++ [.inr (act₀, .inl p₀)]
      have hloc₁ := procLocE_append_env B h₀ act₀ p₀
      have hle₁ : ∀ p, procLocE (.fin h₁) B p ≤ target p := by
        intro p act
        rw [hloc₁]
        by_cases hp : p = p₀
        · subst hp
          by_cases ha' : act = act₀
          · subst ha'
            simp only [Function.update_self]
            change min B ((procLocE (.fin h₀) B p act).val + 1) ≤ (target p act).val
            omega
          · simp only [Function.update_self, Function.update_of_ne ha']
            exact hle p act
        · simp only [Function.update_of_ne hp]
          exact hle p act
      have hgap₁ :
          ∑ p : Fin nE, ∑ act : Fin aE, ((target p act).val - (procLocE (.fin h₁) B p act).val) ≤
            gap := by
        have hlt_sum :
            ∑ p : Fin nE, ∑ act : Fin aE, ((target p act).val - (procLocE (.fin h₁) B p act).val) <
            ∑ p : Fin nE, ∑ act : Fin aE,
              ((target p act).val - (procLocE (.fin h₀) B p act).val) := by
          refine Finset.sum_lt_sum (fun p _ => Finset.sum_le_sum fun act _ => ?_)
            ⟨p₀, Finset.mem_univ _, Finset.sum_lt_sum (fun act _ => ?_)
              ⟨act₀, Finset.mem_univ _, ?_⟩⟩
          · have hle' : (procLocE (.fin h₀) B p act).val ≤ (procLocE (.fin h₁) B p act).val :=
              procLocE_prefix_le B h₀ (.inr (act₀, .inl p₀)) p act
            omega
          · have hle' : (procLocE (.fin h₀) B p₀ act).val ≤ (procLocE (.fin h₁) B p₀ act).val :=
              procLocE_prefix_le B h₀ (.inr (act₀, .inl p₀)) p₀ act
            omega
          · rw [hloc₁]; simp only [Function.update_self]
            have htb : (target p₀ act₀).val ≤ B := Nat.le_of_lt_succ (target p₀ act₀).isLt
            change (target p₀ act₀).val - min B ((procLocE (.fin h₀) B p₀ act₀).val + 1) <
              (target p₀ act₀).val - (procLocE (.fin h₀) B p₀ act₀).val
            omega
        omega
      obtain ⟨eSeq, hE, hS⟩ := ih h₁ hle₁ hgap₁
      refine ⟨(act₀, .inl p₀) :: eSeq, ?_, ?_⟩
      · simpa [h₁, List.append_assoc] using hE
      · rw [show h₀ ++ ((act₀, .inl p₀) :: eSeq).map Sum.inr = h₁ ++ eSeq.map Sum.inr by
            simp [h₁, List.append_assoc], hS, wordConfS_eq_hist, wordConfS_eq_hist,
          procLocS_append_env]

/-! ### Synthesis Game Equivalence (Lemma 11 of BBLS20) -/

/-- **Synthesis Game Equivalence (Lemma 11 of BBLS20, proved unconditionally)**:
for every `φ ∈ FO[~]` and every `nS, nE : ℕ`, System has an `(nS, nE)`-winning strategy for `φ`
iff System wins the parametrised vector game `gameOfFormula aS aE φ` with `(nS, nE)` pebbles. -/
theorem hasPartWin_iff_vectorGame_systemWins {aS aE nS nE : ℕ} {φ : RawFormula}
    (hφ : IsFOeq aS aE φ) :
    HasPartWin aS aE nS nE φ ↔ (gameOfFormula aS aE φ).SystemWins nS nE := by
  classical
  set B := φ.quantifierDepth
  set G := gameOfFormula aS aE φ
  rw [systemWins_iff_winSEturn, hasPartWin_iff]
  constructor
  · -- Contrapositive: construct a fair σ-compatible losing execution when `¬ winSEturn`.
    rintro ⟨σ, hwin⟩
    rw [isWinning_iff] at hwin
    by_contra hnotE
    have hex_h0 : ∃ h₀ : List (Event aS aE nS nE 0),
        (∀ e ∈ h₀, e.isRight) ∧ ¬ winSSturn G (wordConfS (.fin h₀) B) (wordConfE (.fin h₀) B) := by
      by_cases hS0 : winSSturn G (initConf aS B nS) (initConf aE B nE)
      · have hnotSafe : ¬ eSafe G (initConf aS B nS) (initConf aE B nE) := fun hsafe =>
          hnotE ((winSEturn_iff G _ _).mpr ⟨hsafe, (winSSturn_iff G _ _).mp hS0⟩)
        rw [eSafe_iff] at hnotSafe; push Not at hnotSafe
        obtain ⟨CE', hRE, _, hnotS'⟩ := hnotSafe
        obtain ⟨eSeq, hCE', hCS'⟩ :=
          exists_env_seq_reaching B ([] : List (Event aS aE nS nE 0)) (by rwa [wordConfE_nil])
        refine ⟨eSeq.map Sum.inr, ?_, ?_⟩
        · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
        · rw [show ([] : List _) ++ eSeq.map Sum.inr = eSeq.map Sum.inr from rfl] at hCE' hCS'
          rw [hCE', hCS', wordConfS_nil]; exact hnotS'
      · exact ⟨[], fun _ h => (by cases h), by rwa [wordConfS_nil, wordConfE_nil]⟩
    obtain ⟨h₀, hh₀_env, hh₀_notS⟩ := hex_h0
    let nextHist : List (Event aS aE nS nE 0) → Option (List (Event aS aE nS nE 0)) := fun h =>
      if hW : G.IsWinConf (wordConfS (.fin h) B) (wordConfE (.fin h) B) then
        if hex : ∃ CE', Reach (wordConfE (.fin h) B) CE' ∧ CE' ≠ wordConfE (.fin h) B ∧
            ¬ winSSturn G (wordConfS (.fin h) B) CE' then
          some (h ++ (exists_env_seq_reaching B h hex.choose_spec.1).choose.map Sum.inr)
        else none
      else
        match σ h with
        | some s => some (h ++ [.inl s])
        | none => none
    let stage : ℕ → List (Event aS aE nS nE 0) :=
      Nat.rec h₀ fun _ h => (nextHist h).getD h
    have hstage_inv : ∀ k,
        ¬ winSSturn G (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B) ∧
        (∀ (i : Fin (stage k).length) (s : SysEvent aS nS 0),
          (stage k)[i.val] = .inl s → σ ((stage k).take i.val) = some s) := by
      intro k
      induction k with
      | zero =>
        refine ⟨hh₀_notS, fun i s hi => ?_⟩
        have hright := hh₀_env _ (List.getElem_mem i.isLt)
        rw [hi] at hright; cases hright
      | succ k ih =>
        obtain ⟨hnotS, hcomp_k⟩ := ih
        by_cases hW : G.IsWinConf (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B)
        · have hex : ∃ CE', Reach (wordConfE (.fin (stage k)) B) CE' ∧
              CE' ≠ wordConfE (.fin (stage k)) B ∧
              ¬ winSSturn G (wordConfS (.fin (stage k)) B) CE' := by
            by_contra hall; push Not at hall
            exact hnotS ((winSSturn_iff G _ _).mpr
              ⟨_, Reach.refl _, (eSafe_iff G _ _).mpr hall, hW⟩)
          have hnxt : stage (k + 1) = stage k ++
              (exists_env_seq_reaching B (stage k) hex.choose_spec.1).choose.map Sum.inr := by
            change (nextHist (stage k)).getD (stage k) = _
            dsimp only [nextHist]; rw [dite_eq_left hW, dite_eq_left hex]; rfl
          have hspec := (exists_env_seq_reaching B (stage k) hex.choose_spec.1).choose_spec
          refine ⟨by rw [hnxt, hspec.1, hspec.2]; exact hex.choose_spec.2.2,
            fun ⟨idx, hidx⟩ s hi => ?_⟩
          have hlt_all : idx < (stage k ++
              (exists_env_seq_reaching B (stage k) hex.choose_spec.1).choose.map Sum.inr).length :=
            hnxt ▸ hidx
          have hi' : (stage k ++ (exists_env_seq_reaching B (stage k)
              hex.choose_spec.1).choose.map Sum.inr)[idx]'hlt_all =
              .inl s := by simpa [hnxt] using hi
          dsimp only
          rw [hnxt]
          by_cases hlt : idx < (stage k).length
          · rw [List.getElem_append_left hlt] at hi'
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
            exact hcomp_k ⟨idx, hlt⟩ s hi'
          · rw [List.getElem_append_right (by omega)] at hi'
            rw [List.length_append] at hlt_all
            have hmem := List.getElem_mem (l := (exists_env_seq_reaching B (stage k)
              hex.choose_spec.1).choose.map Sum.inr) (n := idx - (stage k).length) (by omega)
            rw [hi'] at hmem
            obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem
            cases hc
        · cases hs : σ (stage k) with
          | none =>
            have hnxt : stage (k + 1) = stage k := by
              change (nextHist (stage k)).getD (stage k) = stage k
              dsimp only [nextHist]; rw [dite_eq_right hW, hs]; rfl
            refine ⟨by rw [hnxt]; exact hnotS, fun ⟨idx, hidx⟩ s hi => ?_⟩
            have hidx' : idx < (stage k).length := hnxt ▸ hidx
            have hi' : (stage k)[idx]'hidx' = .inl s := by simpa [hnxt] using hi
            dsimp only
            rw [hnxt]
            exact hcomp_k ⟨idx, hidx'⟩ s hi'
          | some s₀ =>
            have hnxt : stage (k + 1) = stage k ++ [.inl s₀] := by
              change (nextHist (stage k)).getD (stage k) = _
              dsimp only [nextHist]; rw [dite_eq_right hW, hs]; rfl
            have hRS : Reach (wordConfS (.fin (stage k)) B)
                (wordConfS (.fin (stage k ++ [.inl s₀])) B) :=
              reach_iff_exists_pebble_le.mpr ⟨nS, procLocS (.fin (stage k)) B,
                procLocS (.fin (stage k ++ [.inl s₀])) B, (wordConfS_eq_hist _ _).symm,
                (wordConfS_eq_hist _ _).symm, fun p => procLocS_prefix_le B (stage k) (.inl s₀) p⟩
            have hRE_eq : wordConfE (.fin (stage k ++ [.inl s₀])) B =
                wordConfE (.fin (stage k)) B := by
              rw [wordConfE_eq_hist, wordConfE_eq_hist, procLocE_append_sys]
            refine ⟨?_, fun ⟨idx, hidx⟩ s hi => ?_⟩
            · rw [hnxt, hRE_eq]
              exact fun hW' => hnotS (winSSturn_of_reach_left G hRS hW')
            have hlt_all : idx < (stage k ++ [Sum.inl s₀]).length := hnxt ▸ hidx
            have hi' : (stage k ++ [Sum.inl s₀])[idx]'hlt_all = .inl s := by simpa [hnxt] using hi
            dsimp only
            rw [hnxt]
            by_cases hlt : idx < (stage k).length
            · rw [List.getElem_append_left hlt] at hi'
              rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
              exact hcomp_k ⟨idx, hlt⟩ s hi'
            · have hieq : idx = (stage k).length := by
                simp only [List.length_append, List.length_singleton] at hlt_all; omega
              have hget : (stage k ++ [Sum.inl s₀])[idx]'hlt_all = .inl s₀ := by simp [hieq]
              rw [hget] at hi'; cases hi'
              have htake : (stage k ++ [Sum.inl s₀]).take idx = stage k := by simp [hieq]
              rw [htake, hs]
    by_cases hstop : ∃ k : ℕ, nextHist (stage k) = none
    · obtain ⟨k, hk⟩ := hstop
      have hnotS := (hstage_inv k).1
      have hnotW : ¬ G.IsWinConf (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B) := by
        intro hW
        have hex : ∃ CE', Reach (wordConfE (.fin (stage k)) B) CE' ∧
            CE' ≠ wordConfE (.fin (stage k)) B ∧
            ¬ winSSturn G (wordConfS (.fin (stage k)) B) CE' := by
          by_contra hall; push Not at hall
          exact hnotS ((winSSturn_iff G _ _).mpr ⟨_, Reach.refl _, (eSafe_iff G _ _).mpr hall, hW⟩)
        dsimp only [nextHist] at hk
        rw [dite_eq_left hW, dite_eq_left hex] at hk; cases hk
      have hnone : σ (stage k) = none := by
        dsimp only [nextHist] at hk
        rw [dite_eq_right hnotW] at hk
        cases hs : σ (stage k) with
        | none => rfl
        | some _ => rw [hs] at hk; cases hk
      have hmod := hwin (.fin (stage k)) (compatible_fin_iff.mpr ⟨(hstage_inv k).2, hnone⟩)
        (fair_fin σ _)
      exact hnotW ((models_iff_gameOfFormula_isWinConf (.fin (stage k)) hφ).mp hmod)
    · push Not at hstop
      have hstep_rel : ∀ k,
          (∃ eSeq : List (EnvEvent aE nE 0),
            stage (k + 1) = stage k ++ eSeq.map Sum.inr ∧
            confPot (wordConfE (.fin (stage (k + 1))) B) < confPot (wordConfE (.fin (stage k)) B)) ∨
          (¬ G.IsWinConf (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B) ∧
            ∃ s : SysEvent aS nS 0, σ (stage k) = some s ∧
              stage (k + 1) = stage k ++ [.inl s] ∧
              confPot (wordConfE (.fin (stage (k + 1))) B) =
                confPot (wordConfE (.fin (stage k)) B)) := by
        intro k
        have hnotS := (hstage_inv k).1
        have hne := hstop k
        by_cases hW : G.IsWinConf (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B)
        · left
          have hex : ∃ CE', Reach (wordConfE (.fin (stage k)) B) CE' ∧
              CE' ≠ wordConfE (.fin (stage k)) B ∧
              ¬ winSSturn G (wordConfS (.fin (stage k)) B) CE' := by
            by_contra hall; push Not at hall
            exact hnotS ((winSSturn_iff G _ _).mpr
              ⟨_, Reach.refl _, (eSafe_iff G _ _).mpr hall, hW⟩)
          have hst : stage (k + 1) = stage k ++
              (exists_env_seq_reaching B (stage k) hex.choose_spec.1).choose.map Sum.inr := by
            change (nextHist (stage k)).getD (stage k) = _
            dsimp only [nextHist]; rw [dite_eq_left hW, dite_eq_left hex]; rfl
          have hspec := (exists_env_seq_reaching B (stage k) hex.choose_spec.1).choose_spec
          refine ⟨_, hst, ?_⟩
          rw [hst, hspec.1]
          exact hex.choose_spec.1.pot_lt_of_ne hex.choose_spec.2.1.symm
        · right
          cases hs : σ (stage k) with
          | none =>
            dsimp only [nextHist] at hne; rw [dite_eq_right hW, hs] at hne; exact absurd rfl hne
          | some s₀ =>
            have hst : stage (k + 1) = stage k ++ [.inl s₀] := by
              change (nextHist (stage k)).getD (stage k) = _
              dsimp only [nextHist]; rw [dite_eq_right hW, hs]; rfl
            refine ⟨hW, s₀, rfl, hst, ?_⟩
            rw [hst, wordConfE_eq_hist, wordConfE_eq_hist, procLocE_append_sys]
      have hpot_anti : ∀ k, confPot (wordConfE (.fin (stage (k + 1))) B) ≤
          confPot (wordConfE (.fin (stage k)) B) := fun k => by
        rcases hstep_rel k with ⟨_, _, hlt⟩ | ⟨_, _, _, _, heq⟩
        · exact Nat.le_of_lt hlt
        · exact heq.le
      have hex_K0 : ∃ K₀ : ℕ, ∀ k ≥ K₀,
          confPot (wordConfE (.fin (stage (k + 1))) B) =
            confPot (wordConfE (.fin (stage k)) B) := by
        have hne : ∃ m : ℕ, ∃ k, confPot (wordConfE (.fin (stage k)) B) = m := ⟨_, 0, rfl⟩
        let m := Nat.find hne
        obtain ⟨K₀, hK₀⟩ := Nat.find_spec hne
        refine ⟨K₀, fun k hk => ?_⟩
        have hmono : ∀ n, confPot (wordConfE (.fin (stage (K₀ + n))) B) ≤
            confPot (wordConfE (.fin (stage K₀)) B) := by
          intro n; induction n with
          | zero => exact le_rfl
          | succ n ihn => exact (hpot_anti (K₀ + n)).trans ihn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hle1 : confPot (wordConfE (.fin (stage (K₀ + d + 1))) B) ≤ m :=
          ((hpot_anti (K₀ + d)).trans (hmono d)).trans_eq hK₀
        have hle2 : confPot (wordConfE (.fin (stage (K₀ + d))) B) ≤ m := (hmono d).trans_eq hK₀
        have hge1 : m ≤ confPot (wordConfE (.fin (stage (K₀ + d + 1))) B) :=
          Nat.find_min' hne ⟨K₀ + d + 1, rfl⟩
        have hge2 : m ≤ confPot (wordConfE (.fin (stage (K₀ + d))) B) :=
          Nat.find_min' hne ⟨K₀ + d, rfl⟩
        omega
      obtain ⟨K₀, hK₀⟩ := hex_K0
      have htail : ∀ k ≥ K₀,
          ¬ G.IsWinConf (wordConfS (.fin (stage k)) B) (wordConfE (.fin (stage k)) B) ∧
          ∃ s : SysEvent aS nS 0, σ (stage k) = some s ∧ stage (k + 1) = stage k ++ [.inl s] := by
        intro k hk
        rcases hstep_rel k with ⟨_, _, hlt⟩ | ⟨hW, s, hs, hst, _⟩
        · have heq := hK₀ k hk; omega
        · exact ⟨hW, s, hs, hst⟩
      have hpref_len : ∀ m, (stage (K₀ + m)).length = (stage K₀).length + m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          obtain ⟨_, _, _, hst⟩ := htail (K₀ + m) (by omega)
          rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega, hst, List.length_append,
            List.length_singleton, ihm]
          omega
      have hprefix : ∀ a b, a ≤ b → ∃ suf, stage b = stage a ++ suf := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => exact ⟨[], by simp⟩
        | succ d ihd =>
          obtain ⟨suf, hsuf⟩ := ihd
          rcases hstep_rel (a + d) with ⟨eSeq, hst, _⟩ | ⟨_, s, _, hst, _⟩
          · exact ⟨suf ++ eSeq.map Sum.inr, by
              rw [show a + (d + 1) = (a + d) + 1 by omega, hst, hsuf, List.append_assoc]⟩
          · exact ⟨suf ++ [.inl s], by
              rw [show a + (d + 1) = (a + d) + 1 by omega, hst, hsuf, List.append_assoc]⟩
      let f : ℕ → Event aS aE nS nE 0 := fun i =>
        (stage (K₀ + i + 1))[i]'(by rw [show K₀ + i + 1 = K₀ + (i + 1) by omega, hpref_len]; omega)
      have hstage_eq_prefix : ∀ k, (List.range (stage k).length).map f = stage k := by
        intro k
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        have hik : i < (stage k).length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        dsimp only [f]
        by_cases hle : k ≤ K₀ + i + 1
        · obtain ⟨suf, hsuf⟩ := hprefix k (K₀ + i + 1) hle
          simp only [hsuf]
          exact List.getElem_append_left hik
        · obtain ⟨suf, hsuf⟩ := hprefix (K₀ + i + 1) k (by omega)
          have hi2 : i < (stage (K₀ + i + 1)).length := by
            rw [show K₀ + i + 1 = K₀ + (i + 1) by omega, hpref_len]; omega
          simp only [hsuf]
          exact (List.getElem_append_left hi2).symm
      have hcomp_inf : Compatible σ (.inf f) := by
        rw [compatible_inf_iff]
        intro i s hfi
        have hi2 : i < (stage (K₀ + i + 1)).length := by
          rw [show K₀ + i + 1 = K₀ + (i + 1) by omega, hpref_len]; omega
        have htake : (List.range i).map f = (stage (K₀ + i + 1)).take i := by
          rw [← hstage_eq_prefix (K₀ + i + 1), ← List.map_take, List.take_range,
            Nat.min_eq_left (Nat.le_of_lt hi2)]
        rw [htake]
        exact (hstage_inv (K₀ + i + 1)).2 ⟨i, hi2⟩ s hfi
      have hfair_inf : Fair σ (.inf f) := by
        rw [fair_inf_iff]
        intro _ N
        let i := (stage K₀).length + N
        refine ⟨i, by omega, ?_⟩
        obtain ⟨_, s, _, hst⟩ := htail (K₀ + N) (by omega)
        have hfi : f i = .inl s := by
          dsimp only [f]
          have hlenN : (stage (K₀ + N)).length = i := hpref_len N
          have hidx : i < (stage (K₀ + N + 1)).length := by
            rw [show K₀ + N + 1 = (K₀ + N) + 1 by omega, hst]; simp [hlenN]
          obtain ⟨suf, hsuf⟩ := hprefix (K₀ + N + 1) (K₀ + i + 1) (by omega)
          simp only [hsuf, List.getElem_append_left hidx]
          have hst' : stage (K₀ + N + 1) = stage (K₀ + N) ++ [.inl s] := hst
          simp [hst', hlenN]
        simp [hfi]
      have hmod := hwin (.inf f) hcomp_inf hfair_inf
      have hwin_inf := (models_iff_gameOfFormula_isWinConf (.inf f) hφ).mp hmod
      obtain ⟨N, hN⟩ := inf_wordConf_stabilizes B f
      let k := K₀ + N
      have hk_len : N ≤ (stage k).length := by rw [hpref_len]; omega
      have hstab := hN (stage k).length hk_len
      rw [hstage_eq_prefix k] at hstab
      rw [← hstab.1, ← hstab.2] at hwin_inf
      exact (htail k (by omega)).1 hwin_inf
  · -- Direction (←): build a winning System data-word strategy from `winSEturn`.
    intro hinitW
    have stepMove : ∀ (h : List (Event aS aE nS nE 0)),
        winSSturn G (wordConfS (.fin h) B) (wordConfE (.fin h) B) →
        ¬ (eSafe G (wordConfS (.fin h) B) (wordConfE (.fin h) B) ∧
            G.IsWinConf (wordConfS (.fin h) B) (wordConfE (.fin h) B)) →
        ∃ s : SysEvent aS nS 0,
          winSSturn G (wordConfS (.fin (h ++ [.inl s])) B) (wordConfE (.fin (h ++ [.inl s])) B) ∧
          confPot (wordConfS (.fin (h ++ [.inl s])) B) < confPot (wordConfS (.fin h) B) := by
      intro h hW hnotDone
      obtain ⟨CS', hR, hsafe', hwin'⟩ := (winSSturn_iff G _ _).mp hW
      have hne : CS' ≠ wordConfS (.fin h) B := fun heq => hnotDone (heq ▸ ⟨hsafe', hwin'⟩)
      obtain ⟨m, a, b, ha, hb, hab⟩ := reach_iff_exists_pebble_le.mp hR
      obtain ⟨e, he⟩ := exists_equiv_of_hist_eq (ha.trans (wordConfS_eq_hist (.fin h) B))
      let target : Fin nS → Loc aS B := b ∘ e.symm
      have hle_t : ∀ p : Fin nS, procLocS (.fin h) B p ≤ target p := by
        intro p
        have h1 := he (e.symm p)
        simp only [Equiv.apply_symm_apply] at h1
        dsimp only [target, Function.comp_apply]
        rw [h1]
        exact hab (e.symm p)
      have hhist_t : hist target = CS' := by rw [hist_comp_equiv, hb]
      have hex : ∃ (p : Fin nS) (act : Fin aS),
          (procLocS (.fin h) B p act).val < (target p act).val := by
        by_contra hall
        push Not at hall
        apply hne
        rw [← hhist_t, wordConfS_eq_hist]
        congr 1
        funext p act
        exact Fin.ext (le_antisymm (hall p act) (hle_t p act))
      obtain ⟨p₀, act₀, hlt₀⟩ := hex
      refine ⟨(act₀, .inl p₀), ?_, ?_⟩
      · have hEeq : wordConfE (.fin (h ++ [.inl (act₀, .inl p₀)])) B = wordConfE (.fin h) B := by
          rw [wordConfE_eq_hist, wordConfE_eq_hist, procLocE_append_sys]
        rw [hEeq]
        have hR' : Reach (wordConfS (.fin (h ++ [.inl (act₀, .inl p₀)])) B) CS' := by
          refine reach_iff_exists_pebble_le.mpr
            ⟨nS, procLocS (.fin (h ++ [.inl (act₀, .inl p₀)])) B, target,
              (wordConfS_eq_hist _ _).symm, hhist_t, ?_⟩
          intro p act
          rw [procLocS_append_sys]
          by_cases hp : p = p₀
          · subst hp
            by_cases ha' : act = act₀
            · subst ha'
              simp only [Function.update_self]
              change min B ((procLocS (.fin h) B p act).val + 1) ≤ (target p act).val
              omega
            · simp only [Function.update_self, Function.update_of_ne ha']
              exact hle_t p act
          · simp only [Function.update_of_ne hp]
            exact hle_t p act
        exact (winSSturn_iff G _ _).mpr ⟨CS', hR', hsafe', hwin'⟩
      · rw [wordConfS_eq_hist, wordConfS_eq_hist, confPot_hist, confPot_hist]
        refine Finset.sum_lt_sum (fun p _ => locPot_le_of_le (procLocS_prefix_le B h _ p))
          ⟨p₀, Finset.mem_univ _, locPot_lt_of_le_ne (procLocS_prefix_le B h _ p₀) ?_⟩
        intro hloc_eq
        have hval := congrArg (fun loc => (loc act₀).val) hloc_eq
        rw [procLocS_append_sys] at hval
        simp only [Function.update_self] at hval
        have htb : (target p₀ act₀).val ≤ B := Nat.le_of_lt_succ (target p₀ act₀).isLt
        change (procLocS (.fin h) B p₀ act₀).val =
          min B ((procLocS (.fin h) B p₀ act₀).val + 1) at hval
        omega
    let σ : Strategy aS aE nS nE 0 := fun h =>
      if hW : winSSturn G (wordConfS (.fin h) B) (wordConfE (.fin h) B) then
        if hDone : eSafe G (wordConfS (.fin h) B) (wordConfE (.fin h) B) ∧
            G.IsWinConf (wordConfS (.fin h) B) (wordConfE (.fin h) B) then
          none
        else
          some (stepMove h hW hDone).choose
      else none
    have hinv_prefix : ∀ h : List (Event aS aE nS nE 0),
        (∀ (i : Fin h.length) (s : SysEvent aS nS 0),
          h[i.val] = .inl s → σ (h.take i.val) = some s) →
        winSSturn G (wordConfS (.fin h) B) (wordConfE (.fin h) B) := by
      intro h
      induction h using List.reverseRecOn with
      | nil =>
        intro _
        rw [wordConfS_nil, wordConfE_nil]
        exact winSSturn_of_winSEturn G hinitW
      | append_singleton h e ih =>
        intro hcomp
        have hcomp_prev : ∀ (i : Fin h.length) (s : SysEvent aS nS 0),
            h[i.val] = .inl s → σ (h.take i.val) = some s := by
          intro i s hi
          have hlt : i.val < (h ++ [e]).length := by simp; omega
          have hget : (h ++ [e])[i.val] = .inl s := by
            rw [List.getElem_append_left i.isLt]; exact hi
          have htake : (h ++ [e]).take i.val = h.take i.val :=
            List.take_append_of_le_length (Nat.le_of_lt i.isLt)
          rw [← htake]
          exact hcomp ⟨i.val, hlt⟩ s hget
        have hW_prev := ih hcomp_prev
        cases e with
        | inl s =>
          have hlast : σ h = some s := by
            have hget : (h ++ [Sum.inl s])[h.length]'(by simp) = .inl s := by simp
            have htake : (h ++ [Sum.inl s]).take h.length = h := by simp
            rw [← htake]
            exact hcomp ⟨h.length, by simp⟩ s hget
          by_cases hDone : eSafe G (wordConfS (.fin h) B) (wordConfE (.fin h) B) ∧
              G.IsWinConf (wordConfS (.fin h) B) (wordConfE (.fin h) B)
          · dsimp only [σ] at hlast
            rw [dite_eq_left hW_prev, dite_eq_left hDone] at hlast
            cases hlast
          · dsimp only [σ] at hlast
            rw [dite_eq_left hW_prev, dite_eq_right hDone, Option.some.injEq] at hlast
            rw [← hlast]
            exact (stepMove h hW_prev hDone).choose_spec.1
        | inr eE =>
          have hSeq : wordConfS (.fin (h ++ [.inr eE])) B = wordConfS (.fin h) B := by
            rw [wordConfS_eq_hist, wordConfS_eq_hist, procLocS_append_env]
          rw [hSeq]
          have hRE : Reach (wordConfE (.fin h) B) (wordConfE (.fin (h ++ [.inr eE])) B) :=
            reach_iff_exists_pebble_le.mpr ⟨nE, procLocE (.fin h) B,
              procLocE (.fin (h ++ [.inr eE])) B, (wordConfE_eq_hist _ _).symm,
              (wordConfE_eq_hist _ _).symm, fun p => procLocE_prefix_le B h (.inr eE) p⟩
          by_cases hEqE : wordConfE (.fin (h ++ [.inr eE])) B = wordConfE (.fin h) B
          · rwa [hEqE]
          · obtain ⟨CS', hRS', hsafe', _⟩ := (winSSturn_iff G _ _).mp hW_prev
            exact winSSturn_of_reach_left G hRS' ((eSafe_iff G _ _).mp hsafe' _ hRE hEqE)
    refine ⟨σ, isWinning_iff.mpr fun w hcomp hfair => ?_⟩
    rw [models_iff_gameOfFormula_isWinConf w hφ]
    cases w with
    | fin l =>
      obtain ⟨hc1, hc2⟩ := compatible_fin_iff.mp hcomp
      have hW := hinv_prefix l hc1
      by_cases hDone : eSafe G (wordConfS (.fin l) B) (wordConfE (.fin l) B) ∧
          G.IsWinConf (wordConfS (.fin l) B) (wordConfE (.fin l) B)
      · exact hDone.2
      · dsimp only [σ] at hc2
        rw [dite_eq_left hW, dite_eq_right hDone] at hc2
        cases hc2
    | inf f =>
      rw [compatible_inf_iff] at hcomp
      rw [fair_inf_iff] at hfair
      obtain ⟨N, hN⟩ := inf_wordConf_stabilizes B f
      have hcomp_pref : ∀ k (i : Fin ((List.range k).map f).length) (s : SysEvent aS nS 0),
          ((List.range k).map f)[i.val] = .inl s →
            σ (((List.range k).map f).take i.val) = some s := by
        intro k i s hi
        have hik : i.val < k := by
          have hi' := i.isLt; simp only [List.length_map, List.length_range] at hi'; exact hi'
        have hget : ((List.range k).map f)[i.val] = f i.val := by simp
        rw [hget] at hi
        have htake : ((List.range k).map f).take i.val = (List.range i.val).map f := by
          rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hik)]
        rw [htake]
        exact hcomp i.val s hi
      have hno_sys_after : ∀ i ≥ N, ¬ (f i).isLeft := by
        intro i hi hleft
        cases hfi : f i with
        | inr _ => simp [hfi] at hleft
        | inl s =>
          have hσi : σ ((List.range i).map f) = some s := hcomp i s hfi
          have hWi := hinv_prefix ((List.range i).map f) (hcomp_pref i)
          by_cases hDone : eSafe G (wordConfS (.fin ((List.range i).map f)) B)
              (wordConfE (.fin ((List.range i).map f)) B) ∧
              G.IsWinConf (wordConfS (.fin ((List.range i).map f)) B)
                (wordConfE (.fin ((List.range i).map f)) B)
          · dsimp only [σ] at hσi
            rw [dite_eq_left hWi, dite_eq_left hDone] at hσi; cases hσi
          · dsimp only [σ] at hσi
            rw [dite_eq_left hWi, dite_eq_right hDone, Option.some.injEq] at hσi
            have hdrop := (stepMove ((List.range i).map f) hWi hDone).choose_spec.2
            rw [hσi] at hdrop
            have hnext : (List.range i).map f ++ [.inl s] = (List.range (i + 1)).map f := by
              rw [List.range_succ, List.map_append, List.map_singleton, hfi]
            rw [hnext] at hdrop
            rw [(hN i hi).1, (hN (i + 1) (by omega)).1] at hdrop
            exact Nat.lt_irrefl _ hdrop
      have hWN := hinv_prefix ((List.range N).map f) (hcomp_pref N)
      rw [(hN N le_rfl).1, (hN N le_rfl).2] at hWN
      by_contra hnotWin
      have hinf_some : ∀ M : ℕ, ∃ i ≥ M, (σ ((List.range i).map f)).isSome := by
        intro M
        refine ⟨max M N, le_max_left _ _, ?_⟩
        have hst := hN (max M N) (le_max_right _ _)
        have hW' : winSSturn G (wordConfS (.fin ((List.range (max M N)).map f)) B)
            (wordConfE (.fin ((List.range (max M N)).map f)) B) := by
          rw [hst.1, hst.2]; exact hWN
        have hnotD : ¬ (eSafe G (wordConfS (.fin ((List.range (max M N)).map f)) B)
            (wordConfE (.fin ((List.range (max M N)).map f)) B) ∧
            G.IsWinConf (wordConfS (.fin ((List.range (max M N)).map f)) B)
              (wordConfE (.fin ((List.range (max M N)).map f)) B)) := by
          rw [hst.1, hst.2]; exact fun h => hnotWin h.2
        dsimp only [σ]
        rw [dite_eq_left hW', dite_eq_right hnotD]; rfl
      obtain ⟨i, hi, hleft⟩ := hfair hinf_some N
      exact hno_sys_after i hi hleft

/-! ### Lemma 1 (`lem:more_is_better`) -/

/-- **Lemma 1 (`lem:more_is_better`, `main.tex:592-595`)**:
For every alphabet `(aS, aE)` and every formula `φ ∈ FO[~]`, there exists `n_E^{min} ∈ ℕ` such
that for every `nS ∈ ℕ` and every `nE ≥ n_E^{min}`, if System has an `(nS, nE + 1)`-winning
strategy for `φ`, then System has an `(nS, nE)`-winning strategy for `φ`. -/
theorem lemma_more_is_better (aS aE : ℕ) (φ : RawFormula) (hφ : IsFOeq aS aE φ) :
    ∃ nE_min : ℕ, ∀ nS nE : ℕ, nE_min ≤ nE →
      HasPartWin aS aE nS (nE + 1) φ → HasPartWin aS aE nS nE φ := by
  refine ⟨envCutoff aE φ.quantifierDepth (gameOfFormula aS aE φ).maxConst, fun nS nE hnE hwin => ?_⟩
  rw [hasPartWin_iff_vectorGame_systemWins hφ] at hwin ⊢
  exact vectorGame_env_monotone (gameOfFormula aS aE φ) nS nE hnE hwin

end Papers.arxiv_2307_04499
