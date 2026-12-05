module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.BlindPoly
public import Papers.arxiv_2301_09234.InnsqRefutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pebble Minimization for Blind Pebble Transducers and Non-Polyblindness of `innsq`

This module proves **Theorem `thm:blind-min`** (pebble minimization for blind pebble transducers:
a polyblind function has growth `O(|w|^k)` if and only if it lies in `Blind k`) and deduces
**Corollary `cor:innsq-not-polyblind`** (`innsq` is not polyblind).

## Main results

* `Papers.arxiv_2301_09234.Blind.minimize_on_regular`: minimization of `Blind ℓ` functions with
  growth `O(|w|^k)` on any regular domain `L`.
* `Papers.arxiv_2301_09234.mem_blind_iff_poly_growth`: **Theorem `thm:blind-min`**,
  `Blind k = { f ∈ ⋃ ℓ, Blind ℓ | |f(w)| = O(|w|^k) }`.
* `Papers.arxiv_2301_09234.innsq_not_polyblind`: **Corollary `cor:innsq-not-polyblind`**,
  `∀ ℓ, innsq ∉ Blind ℓ`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Regular-language helpers for context counts and list patterns -/

private theorem isRegular_univ {Γ : Type*} :
    (show Language Γ from Set.univ).IsRegular := by
  rw [isRegular_iff_simpleDFA]
  exact ⟨Unit, inferInstance, ⟨(), fun _ _ => ()⟩, fun _ => true, fun _ => iff_of_true trivial rfl⟩

private theorem isRegular_inter_lang {Γ : Type*} {L₁ L₂ : Language Γ}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    (show Language Γ from { w | w ∈ L₁ ∧ w ∈ L₂ }).IsRegular := by
  classical
  obtain ⟨Q₁, _, D₁, acc₁, hD₁⟩ := isRegular_iff_simpleDFA.1 h₁
  obtain ⟨Q₂, _, D₂, acc₂, hD₂⟩ := isRegular_iff_simpleDFA.1 h₂
  rw [isRegular_iff_simpleDFA]
  refine ⟨Q₁ × Q₂, inferInstance, D₁.prod D₂, fun s => acc₁ s.1 && acc₂ s.2, fun w => ?_⟩
  change w ∈ L₁ ∧ w ∈ L₂ ↔
    (acc₁ ((D₁.prodFst D₂).toFun ((D₁.prod D₂).run w)) &&
      acc₂ ((D₁.prodSnd D₂).toFun ((D₁.prod D₂).run w))) = true
  rw [(SimpleDFA.prodFst D₁ D₂).map_run, (SimpleDFA.prodSnd D₁ D₂).map_run,
    Bool.and_eq_true, hD₁, hD₂]

private theorem isRegular_compl_lang {Γ : Type*} {L : Language Γ} (hL : L.IsRegular) :
    (show Language Γ from { w | w ∉ L }).IsRegular := by
  classical
  obtain ⟨Q, _, D, acc, hD⟩ := isRegular_iff_simpleDFA.1 hL
  rw [isRegular_iff_simpleDFA]
  refine ⟨Q, inferInstance, D, fun q => !acc q, fun w => ?_⟩
  change w ∉ L ↔ (!acc (D.run w)) = true
  rw [hD, Bool.not_eq_true', Bool.eq_false_iff]

private theorem isRegular_finset_iInter {ι Γ : Type*}
    (s : Finset ι) (L : ι → Language Γ) (hL : ∀ i ∈ s, (L i).IsRegular) :
    (show Language Γ from { w | ∀ i ∈ s, w ∈ L i }).IsRegular := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (show Language Γ from { w | ∀ i ∈ (∅ : Finset ι), w ∈ L i }) = Set.univ := by
      ext w; simp
    rw [heq]; exact isRegular_univ
  | @insert a s ha ih =>
    have h1 : (L a).IsRegular := hL a (Finset.mem_insert_self a s)
    have h2 : (show Language Γ from { w | ∀ i ∈ s, w ∈ L i }).IsRegular :=
      ih fun i hi => hL i (Finset.mem_insert_of_mem hi)
    have heq : (show Language Γ from { w | ∀ i ∈ insert a s, w ∈ L i }) =
        { w | w ∈ L a ∧ w ∈ (show Language Γ from { w | ∀ i ∈ s, w ∈ L i }) } := by
      ext w
      change (∀ i ∈ insert a s, w ∈ L i) ↔ (w ∈ L a ∧ ∀ i ∈ s, w ∈ L i)
      simp [Finset.mem_insert]
    rw [heq]
    exact isRegular_inter_lang h1 h2

/-- The language of words where a given `(DL, c, DR)` context occurs at least twice is regular. -/
private theorem isRegular_ctxCount_ge_two {SL SR Γ : Type*} [Finite SL] [Finite SR]
    (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ) (κ : SL × Γ × SR) :
    (show Language Γ from { w | 2 ≤ ctxCount DL DR w κ }).IsRegular := by
  classical
  have := Fintype.ofFinite SL
  have := Fintype.ofFinite SR
  let M : Lookahead2DFT Unit SL SR Γ Unit :=
    { lookL := DL
      lookR := DR
      start := ()
      deltaLeft := fun _ _ => .step () .right
      deltaSym := fun _ a qL qR => .step () .right (if (qL, a, qR) = κ then [()] else [])
      deltaRight := fun _ _ => .halt }
  have hrun_suf : ∀ (w : List Γ) (d k : ℕ) (hk : k ≤ w.length) (hd : w.length - k = d),
      ∃ res : List (Unit × Fin w.length),
        M.runAux w (d + 1) ((), ⟨k + 1, by omega⟩) = some res ∧
        res.length = (Finset.univ.filter fun j : Fin w.length =>
          k ≤ j.1 ∧ dfaCtx DL DR w j = κ).card := by
    intro w d
    induction d with
    | zero =>
      intro k hk hd
      have hkw : k = w.length := by omega
      subst hkw
      refine ⟨[], ?_, ?_⟩
      · rw [Lookahead2DFT.runAux_succ]
        have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) :=
          Fin.ext rfl
        rw [hlast, M.stepCfg_right]
      · symm
        rw [List.length_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; omega
    | succ d ih =>
      intro k hk hd
      have hk_lt : k < w.length := by omega
      obtain ⟨res', hres', hlen'⟩ := ih (k + 1) (by omega) (by omega)
      let kf : Fin w.length := ⟨k, hk_lt⟩
      let out : List (Unit × Fin w.length) :=
        (if dfaCtx DL DR w kf = κ then [()] else []).map (·, kf)
      refine ⟨out ++ res', ?_, ?_⟩
      · rw [Lookahead2DFT.runAux_succ]
        have hst : M.stepCfg w ((), ⟨k + 1, by omega⟩) =
            some ((), ⟨k + 2, by omega⟩, out) := by
          rw [M.stepCfg_sym (i := kf)]
          dsimp only [M, out]
          rw [movePos_right_of_lt (show (⟨k + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by simp; omega)]
          have hqL : DL.stateAt w ⟨k + 1, by omega⟩ = DL.run (w.take k) := by
            simp [SimpleDFA.stateAt_eq_ite]
          have hqR : Lookahead2DFT.rightStateAt DR w ⟨k + 1, by omega⟩ =
              DR.run (w.drop (k + 1)).reverse := by
            simp [Lookahead2DFT.rightStateAt_eq_ite, show k + 1 ≤ w.length by omega]
          rw [hqL, hqR]
          rfl
        rw [hst]; dsimp only; rw [hres']; rfl
      · rw [List.length_append, hlen']
        have hpart : (Finset.univ.filter fun j : Fin w.length =>
            k ≤ j.1 ∧ dfaCtx DL DR w j = κ) =
            (if dfaCtx DL DR w kf = κ then {kf} else ∅) ∪
            (Finset.univ.filter fun j : Fin w.length =>
              k + 1 ≤ j.1 ∧ dfaCtx DL DR w j = κ) := by
          ext j
          by_cases hκ : dfaCtx DL DR w kf = κ
          · simp only [hκ, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hle, hj⟩
              by_cases hjk : j.1 = k
              · exact Or.inl (Fin.ext hjk)
              · exact Or.inr ⟨by omega, hj⟩
            · rintro (rfl | ⟨hle, hj⟩)
              · exact ⟨le_rfl, hκ⟩
              · exact ⟨by omega, hj⟩
          · simp only [hκ, ↓reduceIte, Finset.empty_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨hle, hj⟩
              refine ⟨?_, hj⟩
              by_contra hlt
              have heq : j = kf := Fin.ext (show j.1 = k by omega)
              rw [heq] at hj; exact hκ hj
            · rintro ⟨hle, hj⟩; exact ⟨by omega, hj⟩
        rw [hpart, Finset.card_union_of_disjoint]
        · by_cases hκ : dfaCtx DL DR w kf = κ <;> simp [out, hκ]
        · by_cases hκ : dfaCtx DL DR w kf = κ
          · simp only [hκ, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_filter,
              Finset.mem_univ, true_and]
            intro h; have h1 : k + 1 ≤ kf.1 := h.1; have hkf : kf.1 = k := rfl; omega
          · simp [hκ]
  have hrun0 : ∀ w : List Γ, ∃ res : List (Unit × Fin w.length),
      M.runAux w (w.length + 2) (M.start, 0) = some res ∧ res.length = ctxCount DL DR w κ := by
    intro w
    obtain ⟨res, hres, hlen⟩ := hrun_suf w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    refine ⟨res, ?_, ?_⟩
    · have hst0 : M.stepCfg w (M.start, 0) = some ((), ⟨1, by omega⟩, []) := by
        rw [show M.start = () from rfl, M.stepCfg_left]
        dsimp only [M]
        rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
        rfl
      rw [Lookahead2DFT.runAux_succ, hst0]; dsimp only; rw [hres]; rfl
    · rw [hlen]
      simp only [ctxCount_eq_card]
      refine congrArg Finset.card ?_
      ext j; simp
  have hMtot : M.IsTotal := fun w => by
    obtain ⟨res, hres, _⟩ := hrun0 w
    exact ⟨w.length + 2, by rw [hres]; rfl⟩
  obtain ⟨QV, _, V, hVtot, hVeq⟩ := M.exists_twoWayDFT hMtot
  have hVlen : ∀ w : List Γ, (V.eval w).length = ctxCount DL DR w κ := fun w => by
    obtain ⟨res, hres, hlen⟩ := hrun0 w
    rw [V.eval_eq_map_fst, hVeq w _ res hres, List.length_map, hlen]
  have hreg_ge2 : (show Language Unit from { u | 2 ≤ u.length }).IsRegular := by
    rw [isRegular_iff_simpleDFA]
    let D2 : SimpleDFA (Fin 3) Unit :=
      { start := 0
        step := fun q _ => if h : q.1 < 2 then ⟨q.1 + 1, by omega⟩ else 2 }
    have hrun2 : ∀ u : List Unit, (D2.run u).1 = min u.length 2 := fun u => by
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u _ ih =>
        rw [SimpleDFA.run_append_singleton, List.length_append, List.length_singleton]
        set r := D2.run u
        dsimp only [D2]
        split_ifs with h
        · change r.1 + 1 = min (u.length + 1) 2; omega
        · change 2 = min (u.length + 1) 2
          have hr2 : r.1 < 3 := r.2
          omega
    refine ⟨Fin 3, inferInstance, D2, fun q => decide (q.1 = 2), fun u => ?_⟩
    change 2 ≤ u.length ↔ decide ((D2.run u).1 = 2) = true
    rw [hrun2, decide_eq_true_eq]; omega
  have heq : (show Language Γ from { w | 2 ≤ ctxCount DL DR w κ }) =
      V.eval ⁻¹' (show Set (List Unit) from { u | 2 ≤ u.length }) := by
    ext w
    change 2 ≤ ctxCount DL DR w κ ↔ 2 ≤ (V.eval w).length
    rw [hVlen w]
  rw [heq]
  exact IsRegularFun.preimage_isRegular ⟨QV, inferInstance, V, hVtot, fun _ => rfl⟩ hreg_ge2

private theorem isRegular_mem_list {α : Type*} (a : α) :
    (show Language α from { u | a ∈ u }).IsRegular := by
  classical
  rw [isRegular_iff_simpleDFA]
  let D : SimpleDFA Bool α := { start := false, step := fun b c => b || decide (c = a) }
  have hrun : ∀ u : List α, D.run u = true ↔ a ∈ u := fun u => by
    induction u using List.reverseRecOn with
    | nil => simp [D]
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, List.mem_append, List.mem_singleton]
      dsimp only [D]
      rw [Bool.or_eq_true, ih, decide_eq_true_eq, eq_comm]
  exact ⟨Bool, inferInstance, D, id, fun u => (hrun u).symm⟩

/-! ## Basic closure combinators for `Blind k` -/

/-- The constant-empty function belongs to `Blind k` for every `k`. -/
theorem Blind.nil {Γ Δ : Type*} {k : ℕ} :
    (fun _ : List Γ => ([] : List Δ)) ∈ Blind k := by
  have hnil_reg : IsRegularFun (fun _ : List Γ => ([] : List Δ)) := by
    have h : (fun _ : List Γ => ([] : List Δ)) = List.flatMap (fun _ => []) := by
      funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
    rw [h]; exact IsRegularFun.flatMap _
  cases k with
  | zero =>
    refine ⟨hnil_reg, (Set.finite_singleton ([] : List Δ)).subset ?_⟩
    rintro _ ⟨_, rfl⟩; rfl
  | succ k =>
    exact ⟨Empty, inferInstance, fun _ => [], Empty.elim,
      by
        have h : (fun _ : List Γ => ([] : List Empty)) = List.flatMap (fun _ => []) := by
          funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
        rw [h]; exact IsRegularFun.flatMap _,
      fun e => e.elim, by funext w; rfl⟩

/-- Concatenation preserves `Blind k`. -/
theorem Blind.append {Γ Δ : Type*} [Finite Γ] {k : ℕ} {f₁ f₂ : List Γ → List Δ}
    (hf₁ : f₁ ∈ Blind k) (hf₂ : f₂ ∈ Blind k) :
    (fun w => f₁ w ++ f₂ w) ∈ Blind k := by
  cases k with
  | zero =>
    refine ⟨hf₁.1.append hf₂.1, ?_⟩
    have hsub : Set.range (fun w => f₁ w ++ f₂ w) ⊆
        (fun p : List Δ × List Δ => p.1 ++ p.2) '' (Set.range f₁ ×ˢ Set.range f₂) := by
      rintro _ ⟨w, rfl⟩
      exact ⟨(f₁ w, f₂ w), ⟨⟨w, rfl⟩, ⟨w, rfl⟩⟩, rfl⟩
    exact ((hf₁.2.prod hf₂.2).image _).subset hsub
  | succ k =>
    rcases hf₁ with ⟨I₁, _, g₁, h₁, hg₁, hh₁, rfl⟩
    rcases hf₂ with ⟨I₂, _, g₂, h₂, hg₂, hh₂, rfl⟩
    refine ⟨I₁ ⊕ I₂, inferInstance,
      fun w => (g₁ w).map Sum.inl ++ (g₂ w).map Sum.inr, Sum.elim h₁ h₂,
      (hg₁.comp (IsRegularFun.map Sum.inl)).append (hg₂.comp (IsRegularFun.map Sum.inr)),
      fun s => by cases s with | inl i => exact hh₁ i | inr j => exact hh₂ j, ?_⟩
    funext w
    simp [blind_eq_flatMap, List.flatMap_append, List.flatMap_map]

/-- Case-splitting on a regular language preserves `Blind k`. -/
theorem Blind.piecewise_regular {Γ Δ : Type*} [Finite Γ] {k : ℕ} {L : Language Γ}
    (hL : L.IsRegular) {f₁ f₂ : List Γ → List Δ}
    (hf₁ : f₁ ∈ Blind k) (hf₂ : f₂ ∈ Blind k) :
    (fun w => @ite _ (w ∈ L) (Classical.propDecidable _) (f₁ w) (f₂ w)) ∈ Blind k := by
  classical
  cases k with
  | zero =>
    refine ⟨IsRegularFun.piecewise_regular hL hf₁.1 hf₂.1, ?_⟩
    refine (hf₁.2.union hf₂.2).subset ?_
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ L
    · simp only [hw, ↓reduceIte]; exact Or.inl ⟨w, rfl⟩
    · simp only [hw, ↓reduceIte]; exact Or.inr ⟨w, rfl⟩
  | succ k =>
    rcases hf₁ with ⟨I₁, _, g₁, h₁, hg₁, hh₁, rfl⟩
    rcases hf₂ with ⟨I₂, _, g₂, h₂, hg₂, hh₂, rfl⟩
    let h' : I₁ ⊕ I₂ → List Γ → List Δ := Sum.elim h₁ h₂
    refine ⟨I₁ ⊕ I₂, inferInstance,
      fun w => if w ∈ L then (g₁ w).map Sum.inl else (g₂ w).map Sum.inr, h',
      IsRegularFun.piecewise_regular hL (hg₁.comp (IsRegularFun.map Sum.inl))
        (hg₂.comp (IsRegularFun.map Sum.inr)),
      fun s => by cases s with | inl i => exact hh₁ i | inr j => exact hh₂ j, ?_⟩
    funext w
    by_cases hw : w ∈ L <;> simp [blind_eq_flatMap, h', hw, List.flatMap_map]

/-- Gluing finitely many `Blind k` functions along a finite family of regular languages. -/
private theorem Blind.of_fin_partition {α Γ Δ : Type*} [Finite Γ] {k : ℕ}
    (S : Finset α) (L : α → Language Γ) (hL : ∀ a ∈ S, (L a).IsRegular)
    (f : List Γ → List Δ)
    (hpiece : ∀ a ∈ S, ∃ F ∈ Blind k, ∀ w ∈ L a, F w = f w) :
    ∃ F ∈ Blind k, ∀ w, (∃ a ∈ S, w ∈ L a) → F w = f w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => [], Blind.nil, fun _ ⟨_, ha, _⟩ => absurd ha (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨Fa, hFa, hFa_eq⟩ := hpiece a (Finset.mem_insert_self a s)
    obtain ⟨Fs, hFs, hFs_eq⟩ := ih (fun b hb => hL b (Finset.mem_insert_of_mem hb))
      (fun b hb => hpiece b (Finset.mem_insert_of_mem hb))
    refine ⟨fun w => if w ∈ L a then Fa w else Fs w,
      Blind.piecewise_regular (hL a (Finset.mem_insert_self a s)) hFa hFs, ?_⟩
    rintro w ⟨b, hb, hwb⟩
    by_cases hwa : w ∈ L a
    · simp only [hwa, ↓reduceIte]; exact hFa_eq w hwa
    · simp only [hwa, ↓reduceIte]
      rcases Finset.mem_insert.1 hb with rfl | hbs
      · exact absurd hwb hwa
      · exact hFs_eq w ⟨b, hbs, hwb⟩

/-! ## Splitting tagged symbol streams at boundedly many `Sum.inr` occurrences -/

/-- Extract the list of all `Sum.inr` payloads in order. -/
private def inrList {I : Type*} : List (I ⊕ I) → List I
  | [] => []
  | .inl _ :: us => inrList us
  | .inr i :: us => i :: inrList us

/-- Extract the `Sum.inl` payloads occurring strictly after `t` occurrences of `Sum.inr` and
before the `(t + 1)`-th occurrence. -/
private def inlSeg {I : Type*} : ℕ → List (I ⊕ I) → List I
  | _, [] => []
  | 0, .inl i :: us => i :: inlSeg 0 us
  | 0, .inr _ :: _ => []
  | t + 1, .inl _ :: us => inlSeg (t + 1) us
  | t + 1, .inr _ :: us => inlSeg t us

private theorem inrList_length {I : Type*} (u : List (I ⊕ I)) :
    (inrList u).length = (u.filter Sum.isRight).length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [inrList, ih, List.filter_cons]

private theorem mem_inrList_imp_mem_inr {I : Type*} {u : List (I ⊕ I)} {i : I}
    (h : i ∈ inrList u) : Sum.inr i ∈ u := by
  induction u with
  | nil => cases h
  | cons x xs ih =>
    cases x with
    | inl _ => exact List.mem_cons_of_mem _ (ih h)
    | inr j =>
      rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

private theorem mem_inlSeg_imp_mem_inl {I : Type*} :
    ∀ {t : ℕ} {u : List (I ⊕ I)} {i : I}, i ∈ inlSeg t u → Sum.inl i ∈ u
  | _, [], _, h => by cases h
  | 0, .inl j :: us, i, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_inlSeg_imp_mem_inl h')
  | 0, .inr _ :: _, _, h => by cases h
  | t + 1, .inl _ :: us, _, h => List.mem_cons_of_mem _ (mem_inlSeg_imp_mem_inl h)
  | t + 1, .inr _ :: us, _, h => List.mem_cons_of_mem _ (mem_inlSeg_imp_mem_inl h)

private theorem flatMap_split_by_inr {I Δ : Type*} (fL fR : I → List Δ) :
    ∀ (M : ℕ) (u : List (I ⊕ I)), (inrList u).length ≤ M →
      u.flatMap (Sum.elim fL fR) =
        (inlSeg 0 u).flatMap fL ++
          ((List.finRange M).flatMap fun t =>
            ((inrList u)[t.1]?.elim [] fR) ++ (inlSeg (t.1 + 1) u).flatMap fL) := by
  intro M
  induction M with
  | zero =>
    intro u hu
    induction u with
    | nil => simp [inlSeg]
    | cons x xs ih =>
      cases x with
      | inl i =>
        simp only [inrList] at hu
        simp [inlSeg, ih hu]
      | inr i =>
        simp [inrList] at hu
  | succ M ihM =>
    intro u hu
    induction u with
    | nil =>
      simp only [List.flatMap_nil, inlSeg, inrList, List.nil_append]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro t _; simp
    | cons x xs ihu =>
      cases x with
      | inl i =>
        simp only [inrList] at hu
        rw [List.flatMap_cons, Sum.elim_inl, ihu hu]
        simp only [inlSeg, List.flatMap_cons, inrList, List.append_assoc]
      | inr i =>
        simp only [inrList, List.length_cons] at hu
        rw [List.flatMap_cons, Sum.elim_inr, ihM xs (by omega)]
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        simp only [inlSeg, inrList, List.flatMap_nil, List.nil_append, Fin.val_zero,
          List.getElem?_cons_zero, Option.elim_some, Fin.val_succ,
          List.getElem?_cons_succ, List.append_assoc]

/-- `inlSeg t` is computed by a 1-pass `TwoWayDFT` and is therefore regular. -/
private theorem isRegularFun_inlSeg {I : Type*} (t : ℕ) :
    IsRegularFun (inlSeg (I := I) t) := by
  let Q := Fin (t + 2)
  let T : TwoWayDFT Q (I ⊕ I) I :=
    { start := 0
      deltaLeft := fun _ => .step 0 .right
      deltaSym := fun q x =>
        match x with
        | .inl i => .step q .right (if q.1 = t then [i] else [])
        | .inr _ => .step (if h : q.1 < t + 1 then ⟨q.1 + 1, by omega⟩ else ⟨t + 1, by omega⟩)
            .right []
      deltaRight := fun _ => .halt }
  have hrun : ∀ (u : List (I ⊕ I)) (d k : ℕ) (hk : k ≤ u.length) (hd : u.length - k = d)
      (q : Q),
      ∃ res : List (I × Fin u.length),
        T.runAux u (d + 1) (q, ⟨k + 1, by omega⟩) = some res ∧
        res.map Prod.fst = if q.1 ≤ t then inlSeg (t - q.1) (u.drop k) else [] := by
    intro u d
    induction d with
    | zero =>
      intro k hk hd q
      have hkw : k = u.length := by omega
      subst hkw
      refine ⟨[], ?_, ?_⟩
      · rw [TwoWayDFT.runAux_succ]
        have hlast : (⟨u.length + 1, by omega⟩ : Fin (u.length + 2)) = Fin.last (u.length + 1) :=
          Fin.ext rfl
        rw [hlast, T.stepCfg_right]
      · simp [List.drop_eq_nil_of_le, inlSeg]
    | succ d ih =>
      intro k hk hd q
      have hk_lt : k < u.length := by omega
      let kf : Fin u.length := ⟨k, hk_lt⟩
      have hdrop : u.drop k = u[kf] :: u.drop (k + 1) :=
        (List.cons_getElem_drop_succ (h := hk_lt)).symm
      cases hx : u[kf] with
      | inl i =>
        obtain ⟨res', hres', hmap'⟩ := ih (k + 1) (by omega) (by omega) q
        let out : List (I × Fin u.length) := (if q.1 = t then [i] else []).map (·, kf)
        refine ⟨out ++ res', ?_, ?_⟩
        · have hst : T.stepCfg u (q, ⟨k + 1, by omega⟩) =
              some (q, ⟨k + 2, by omega⟩, out) := by
            rw [T.stepCfg_sym (i := kf)]
            dsimp only [T, out]
            rw [hx]; dsimp only
            rw [movePos_right_of_lt (show (⟨kf.1 + 1, by omega⟩ : Fin (u.length + 2)).1 + 1 <
              u.length + 2 by simp [kf]; omega)]
            rfl
          rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hres']; rfl
        · rw [List.map_append, hmap', hdrop, hx]
          have hout : out.map Prod.fst = if q.1 = t then [i] else [] := by
            simp [out, List.map_map, Function.comp_def]
          rw [hout]
          by_cases hle : q.1 ≤ t
          · simp only [hle, ↓reduceIte]
            by_cases heq : q.1 = t
            · simp [heq, inlSeg]
            · obtain ⟨r, hr⟩ : ∃ r, t - q.1 = r + 1 := ⟨t - q.1 - 1, by omega⟩
              simp [heq, hr, inlSeg]
          · have hne : q.1 ≠ t := by omega
            simp [hle, hne]
      | inr i =>
        let q' : Q := if h : q.1 < t + 1 then ⟨q.1 + 1, by omega⟩ else ⟨t + 1, by omega⟩
        obtain ⟨res', hres', hmap'⟩ := ih (k + 1) (by omega) (by omega) q'
        refine ⟨res', ?_, ?_⟩
        · have hst : T.stepCfg u (q, ⟨k + 1, by omega⟩) =
              some (q', ⟨k + 2, by omega⟩, []) := by
            rw [T.stepCfg_sym (i := kf)]
            dsimp only [T, q']
            rw [hx]; dsimp only
            rw [movePos_right_of_lt (show (⟨kf.1 + 1, by omega⟩ : Fin (u.length + 2)).1 + 1 <
              u.length + 2 by simp [kf]; omega)]
            rfl
          rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hres']; rfl
        · rw [hmap', hdrop, hx]
          by_cases hlt : q.1 < t
          · have hle : q.1 ≤ t := by omega
            have hq' : q'.1 = q.1 + 1 := by simp [q', show q.1 < t + 1 by omega]
            have hle' : q'.1 ≤ t := by omega
            obtain ⟨r, hr⟩ : ∃ r, t - q.1 = r + 1 := ⟨t - q.1 - 1, by omega⟩
            have hr' : t - q'.1 = r := by omega
            simp [hle, hle', hr, hr', inlSeg]
          · by_cases heq : q.1 = t
            · have hq' : q'.1 = t + 1 := by simp [q', heq]
              have hnot : ¬q'.1 ≤ t := by omega
              simp [heq, hnot, inlSeg]
            · have hnot : ¬q.1 ≤ t := by omega
              have hq_lt : q.1 < t + 2 := q.2
              have hq' : q'.1 = t + 1 := by
                dsimp only [q']
                split_ifs with h1
                · change q.1 + 1 = t + 1; omega
                · rfl
              have hnot' : ¬q'.1 ≤ t := by omega
              simp [hnot, hnot']
  have hrun0 : ∀ u : List (I ⊕ I), ∃ res : List (I × Fin u.length),
      T.runAux u (u.length + 2) (T.start, 0) = some res ∧ res.map Prod.fst = inlSeg t u := by
    intro u
    obtain ⟨res, hres, hmap⟩ := hrun u u.length 0 (Nat.zero_le _) (Nat.sub_zero _) 0
    refine ⟨res, ?_, ?_⟩
    · have hst0 : T.stepCfg u (T.start, 0) = some (0, ⟨1, by omega⟩, []) := by
        rw [show T.start = 0 from rfl, T.stepCfg_left]
        dsimp only [T]
        rw [movePos_right_of_lt (show (0 : Fin (u.length + 2)).1 + 1 < u.length + 2 by simp)]
        rfl
      rw [TwoWayDFT.runAux_succ, hst0]; dsimp only; rw [hres]; rfl
    · simpa using hmap
  refine ⟨Q, inferInstance, T, fun u => ?_, fun u => ?_⟩
  · obtain ⟨res, hres, _⟩ := hrun0 u; exact ⟨u.length + 2, by rw [hres]; rfl⟩
  · obtain ⟨res, hres, hmap⟩ := hrun0 u
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux u hres, hmap]

/-- Checking whether the `t`-th `Sum.inr` payload equals `i` is a regular language. -/
private theorem isRegular_inrList_getElem? {I : Type*} (t : ℕ) (i : I) :
    (show Language (I ⊕ I) from { u | (inrList u)[t]? = some i }).IsRegular := by
  classical
  rw [isRegular_iff_simpleDFA]
  let Q := Option (Fin (t + 1)) ⊕ Bool
  let D : SimpleDFA Q (I ⊕ I) :=
    { start := .inl (some 0)
      step := fun q x =>
        match q, x with
        | .inl (some c), .inl _ => .inl (some c)
        | .inl (some c), .inr j =>
          if h : c.1 < t then .inl (some ⟨c.1 + 1, by omega⟩)
          else .inr (decide (j = i))
        | q, _ => q }
  have hrun : ∀ u : List (I ⊕ I),
      D.run u =
        if h : (inrList u).length ≤ t then .inl (some ⟨(inrList u).length, by omega⟩)
        else .inr (decide ((inrList u)[t]? = some i)) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [D, inrList]
    | append_singleton u x ih =>
      rw [SimpleDFA.run_append_singleton, ih]
      have hinr_app : ∀ a b : List (I ⊕ I), inrList (a ++ b) = inrList a ++ inrList b := by
        intro a b; induction a with
        | nil => rfl
        | cons c cs iha => cases c <;> simp [inrList, iha]
      simp only [hinr_app]
      cases x with
      | inl j =>
        simp only [inrList, List.append_nil]
        split_ifs with h <;> rfl
      | inr j =>
        simp only [inrList]
        by_cases h1 : (inrList u).length < t
        · have hle : (inrList u).length ≤ t := by omega
          have hle' : (inrList u).length + 1 ≤ t := by omega
          simp only [hle, ↓reduceDIte, D, h1, List.length_append, List.length_singleton, hle']
        · by_cases h2 : (inrList u).length = t
          · have hle : (inrList u).length ≤ t := by omega
            have hnot' : ¬(inrList u ++ [j]).length ≤ t := by simp; omega
            simp only [hle, hnot', ↓reduceDIte, D, h1]
            have hget : (inrList u ++ [j])[t]? = some j := by
              rw [List.getElem?_append_right (by omega), h2, Nat.sub_self]; rfl
            by_cases hji : j = i
            · subst hji; simp [hget]
            · simp [hji, hget]
          · have hnot : ¬(inrList u).length ≤ t := by omega
            have hnot' : ¬(inrList u ++ [j]).length ≤ t := by simp; omega
            simp only [hnot, hnot', ↓reduceDIte, D,
              List.getElem?_append_left (show t < (inrList u).length by omega)]
  refine ⟨Q, inferInstance, D, fun | .inr b => b | .inl _ => false, fun u => ?_⟩
  change (inrList u)[t]? = some i ↔ _
  rw [hrun u]
  split_ifs with h
  · simp [List.getElem?_eq_none h]
  · simp

/-! ## Trace-to-origin bridge and context tagging -/

private theorem mem_evalOrigin_imp_emit_mem {Q Γ I : Type*} [Fintype Q] (T : TwoWayDFT Q Γ I)
    (w : List Γ) (htot : T.HaltsOn w) {i : I} {j : Fin w.length}
    (hmem : (i, j) ∈ T.evalOrigin w) :
    i ∈ (T.interiorVisits (T.leftDFA.stateAt w ⟨j.1 + 1, by omega⟩) w[j]
      (Lookahead2DFT.rightStateAt T.rightDFA w ⟨j.1 + 1, by omega⟩)).flatMap
      (fun q => T.emitAt q w[j]) := by
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w htot
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  rw [T.evalOrigin_eq_of_runAux w hres, T.runAux_eq_flatMap_traceCfg w hres,
    List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨q, p⟩, htr, hout⟩
  have hp : p = ⟨j.1 + 1, by omega⟩ ∧ i ∈ T.emitAt q w[j] := by
    by_cases h0 : p.1 = 0
    · have hp0 : p = 0 := Fin.ext h0; subst hp0
      simp only [TwoWayDFT.stepOut_eq, T.stepCfg_left] at hout
      cases hd : T.deltaLeft q with
      | halt => rw [hd] at hout; cases hout
      | step q' m =>
        rw [hd] at hout; dsimp only at hout
        cases hm : movePos (0 : Fin (w.length + 2)) m <;> rw [hm] at hout <;> cases hout
    · by_cases h1 : p.1 ≤ w.length
      · let jf : Fin w.length := ⟨p.1 - 1, by omega⟩
        have hpeq : p = ⟨jf.1 + 1, by omega⟩ := Fin.ext (by simp [jf]; omega)
        rw [hpeq, TwoWayDFT.stepOut_eq, T.stepCfg_sym] at hout
        cases hd : T.deltaSym q w[jf] with
        | halt => rw [hd] at hout; cases hout
        | step q' m out =>
          rw [hd] at hout; dsimp only at hout
          cases hm : movePos (⟨jf.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
          | none => rw [hm] at hout; cases hout
          | some p' =>
            rw [hm] at hout
            simp only [Option.map_some, List.mem_map, Prod.mk.injEq] at hout
            rcases hout with ⟨x, hx, rfl, rfl⟩
            refine ⟨hpeq, ?_⟩
            simp only [TwoWayDFT.emitAt_eq]
            rw [hd]
            exact hx
      · have hlast : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
        subst hlast
        simp only [TwoWayDFT.stepOut_eq, T.stepCfg_right] at hout
        cases hd : T.deltaRight q with
        | halt => rw [hd] at hout; cases hout
        | step q' m =>
          rw [hd] at hout; dsimp only at hout
          cases hm : movePos (Fin.last (w.length + 1)) m <;> rw [hm] at hout <;> cases hout
  rcases hp with ⟨rfl, hi_emit⟩
  rw [List.mem_flatMap]
  refine ⟨q, ?_, hi_emit⟩
  have hloc := (T.mem_localVisitsAt_iff_mem_trace w hk hmin q ⟨j.1 + 1, by omega⟩).2 htr
  simpa [TwoWayDFT.localVisitsAt_eq, show j.1 + 1 ≤ w.length by omega] using hloc

/-- Tag each emission of `T` by whether the local `(DL, c, DR)` context lies in `P`. -/
private theorem exists_tagByCtx {Q SL SR Γ I : Type*} [Fintype Q] [Finite SL] [Finite SR]
    (T : TwoWayDFT Q Γ I) (htot : T.IsTotal)
    (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ) (P : Finset (SL × Γ × SR)) :
    ∃ g_tag : List Γ → List (I ⊕ I),
      IsRegularFun g_tag ∧
      ∀ w : List Γ,
        g_tag w = (T.evalOrigin w).map fun p =>
          @ite _ (dfaCtx DL DR w p.2 ∈ P) (Classical.propDecidable _)
            (Sum.inl p.1) (Sum.inr p.1) := by
  classical
  have := Fintype.ofFinite SL
  have := Fintype.ofFinite SR
  let M : Lookahead2DFT Q SL SR Γ (I ⊕ I) :=
    { lookL := DL
      lookR := DR
      start := T.start
      deltaLeft := fun q _ => T.deltaLeft q
      deltaSym := fun q a qL qR =>
        match T.deltaSym q a with
        | .halt => .halt
        | .step q' m out =>
          .step q' m (if (qL, a, qR) ∈ P then out.map Sum.inl else out.map Sum.inr)
      deltaRight := fun q _ => T.deltaRight q }
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (I × Fin w.length)),
      T.runAux w k (q, p) = some res →
      M.runAux w k (q, p) = some (res.map fun x =>
        (if dfaCtx DL DR w x.2 ∈ P then Sum.inl x.1 else Sum.inr x.1, x.2)) := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h
      rw [Lookahead2DFT.runAux_succ]
      by_cases hp0 : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp0; subst h0
        rw [T.stepCfg_left] at h
        rw [show M.stepCfg w (q, 0) = match T.deltaLeft q with
          | .halt => none
          | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map fun p' => (q', p', []) from by
            rw [M.stepCfg_left]; rfl]
        cases hd : T.deltaLeft q with
        | halt => rw [hd] at h; cases h; rfl
        | step q' m =>
          rw [hd] at h; dsimp only at h ⊢
          cases hm : movePos (0 : Fin (w.length + 2)) m with
          | none => rw [hm] at h; cases h; rfl
          | some p' =>
            rw [hm] at h; simp only [Option.map_some, List.nil_append,
              Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            simp only [Option.map_some, List.nil_append]
            rw [ih q' p' res' hres']; rfl
      · by_cases hp1 : p.1 ≤ w.length
        · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
          have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hpeq] at h ⊢
          rw [T.stepCfg_sym] at h
          have hqL : DL.stateAt w ⟨j.1 + 1, by omega⟩ = DL.run (w.take j.1) := by
            simp [SimpleDFA.stateAt_eq_ite]
          have hqR : Lookahead2DFT.rightStateAt DR w ⟨j.1 + 1, by omega⟩ =
              DR.run (w.drop (j.1 + 1)).reverse := by
            simp [Lookahead2DFT.rightStateAt_eq_ite, show j.1 + 1 ≤ w.length by omega]
          rw [M.stepCfg_sym]; dsimp only [M]; rw [hqL, hqR]
          cases hd : T.deltaSym q w[j] with
          | halt => rw [hd] at h; cases h; rfl
          | step q' m out =>
            rw [hd] at h; dsimp only at h ⊢
            cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
            | none => rw [hm] at h; cases h; rfl
            | some p' =>
              rw [hm] at h; simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              rw [Option.map_some]; dsimp only
              rw [ih q' p' res' hres', Option.map_some]
              congr 1
              rw [List.map_append]
              congr 1
              simp only [dfaCtx_eq]
              by_cases hκ : (DL.run (w.take j.1), w[j], DR.run (w.drop (j.1 + 1)).reverse) ∈ P <;>
                simp only [hκ, ↓reduceIte, List.map_map, Function.comp_def]
        · have hlast : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
          subst hlast
          rw [T.stepCfg_right] at h
          rw [show M.stepCfg w (q, Fin.last (w.length + 1)) = match T.deltaRight q with
            | .halt => none
            | .step q' m => (movePos (Fin.last (w.length + 1)) m).map fun p' => (q', p', []) from
              by rw [M.stepCfg_right]; rfl]
          cases hd : T.deltaRight q with
          | halt => rw [hd] at h; cases h; rfl
          | step q' m =>
            rw [hd] at h; dsimp only at h ⊢
            cases hm : movePos (Fin.last (w.length + 1)) m with
            | none => rw [hm] at h; cases h; rfl
            | some p' =>
              rw [hm] at h; simp only [Option.map_some, List.nil_append,
                Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              simp only [Option.map_some, List.nil_append]
              rw [ih q' p' res' hres']; rfl
  have hMtot : M.IsTotal := fun w => by
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
    exact ⟨_, by rw [show M.start = T.start from rfl, hsim w _ T.start 0 res hres]; rfl⟩
  obtain ⟨QV, _, V, hVtot, hVeq⟩ := M.exists_twoWayDFT hMtot
  refine ⟨V.eval, ⟨QV, inferInstance, V, hVtot, fun _ => rfl⟩, fun w => ?_⟩
  rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
  rw [V.eval_eq_map_fst, hVeq w _ _ (hsim w _ T.start 0 res hres),
    T.evalOrigin_eq_of_runAux w hres, List.map_map]
  exact List.map_congr_left fun p _ => by dsimp only [Function.comp_apply]; split_ifs <;> rfl

private theorem filter_evalOrigin_nonP_length_le {Q SL SR Γ I : Type*} [Fintype Q] [Fintype SL]
    [Fintype SR] [Fintype Γ]
    (T : TwoWayDFT Q Γ I) (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (P : Finset (SL × Γ × SR)) (w : List Γ) (htot : T.HaltsOn w)
    (hnonP : ∀ κ ∉ P, ctxCount DL DR w κ ≤ 1) :
    ((T.evalOrigin w).filter fun p =>
        @decide (dfaCtx DL DR w p.2 ∉ P) (Classical.propDecidable _)).length ≤
      Fintype.card (SL × Γ × SR) * (Fintype.card Q * T.maxOutLen) := by
  classical
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w htot
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  rw [T.evalOrigin_eq_of_runAux w hres, T.runAux_eq_flatMap_traceCfg w hres]
  let pred (d : Q × Fin (w.length + 2)) : Bool :=
    decide (∃ j : Fin w.length, d.2.1 = j.1 + 1 ∧ dfaCtx DL DR w j ∉ P)
  have hstep_filt : ∀ d : Q × Fin (w.length + 2),
      ((T.stepOut w d).filter fun p => decide (dfaCtx DL DR w p.2 ∉ P)).length ≤
        if pred d then T.maxOutLen else 0 := by
    intro d
    by_cases hpd : pred d = true
    · simp only [hpd, ↓reduceIte]
      have hle := T.stepOut_length_le w d
      exact (List.length_filter_le _ _).trans (hle.trans (by split_ifs <;> omega))
    · have hpf : pred d = false := Bool.eq_false_iff.2 hpd
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff,
        List.filter_eq_nil_iff]
      intro p hp
      simp only [decide_eq_true_eq]
      rcases d with ⟨q, pos⟩
      by_cases h0 : pos.1 = 0
      · have hp0 : pos = 0 := Fin.ext h0; subst hp0
        simp only [TwoWayDFT.stepOut_eq, T.stepCfg_left] at hp
        cases hd : T.deltaLeft q with
        | halt => rw [hd] at hp; cases hp
        | step q' m =>
          rw [hd] at hp; dsimp only at hp
          cases hm : movePos (0 : Fin (w.length + 2)) m <;> rw [hm] at hp <;> cases hp
      · by_cases h1 : pos.1 ≤ w.length
        · let jf : Fin w.length := ⟨pos.1 - 1, by omega⟩
          have hpeq : pos = ⟨jf.1 + 1, by omega⟩ := Fin.ext (by simp [jf]; omega)
          rw [hpeq, TwoWayDFT.stepOut_eq, T.stepCfg_sym] at hp
          cases hd : T.deltaSym q w[jf] with
          | halt => rw [hd] at hp; cases hp
          | step q' m out =>
            rw [hd] at hp; dsimp only at hp
            cases hm : movePos (⟨jf.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
            | none => rw [hm] at hp; cases hp
            | some p' =>
              rw [hm] at hp; simp only [Option.map_some, List.mem_map] at hp
              rcases hp with ⟨_, _, rfl⟩
              intro hnot
              exact hpd (by simp only [pred, decide_eq_true_eq]; exact ⟨jf, by simp [hpeq], hnot⟩)
        · have hlast : pos = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
          subst hlast
          simp only [TwoWayDFT.stepOut_eq, T.stepCfg_right] at hp
          cases hd : T.deltaRight q with
          | halt => rw [hd] at hp; cases hp
          | step q' m =>
            rw [hd] at hp; dsimp only at hp
            cases hm : movePos (Fin.last (w.length + 1)) m <;> rw [hm] at hp <;> cases hp
  have hflat_le : ∀ l : List (Q × Fin (w.length + 2)),
      ((l.flatMap (T.stepOut w)).filter fun p => decide (dfaCtx DL DR w p.2 ∉ P)).length ≤
        (l.filter pred).length * T.maxOutLen := by
    intro l
    induction l with
    | nil => simp
    | cons d ds ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      have h1 := hstep_filt d
      by_cases hpd : pred d = true
      · simp only [hpd, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 ⊢
        omega
      · have hpf : pred d = false := Bool.eq_false_iff.2 hpd
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega
  have hnodup : ((T.traceCfg w k (T.start, 0)).filter pred).Nodup :=
    (T.traceCfg_nodup_of_minimal w hk hmin).1.filter pred
  let S_j : Finset (Fin w.length) := Finset.univ.filter fun j => dfaCtx DL DR w j ∉ P
  have hSj_le : S_j.card ≤ Fintype.card (SL × Γ × SR) := by
    have hinj : Set.InjOn (dfaCtx DL DR w) (S_j : Set (Fin w.length)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have h1 : dfaCtx DL DR w j₁ ∉ P := (Finset.mem_filter.1 hj₁).2
      have hle1 : ctxCount DL DR w (dfaCtx DL DR w j₁) ≤ 1 := hnonP _ h1
      have hsub : ({j₁, j₂} : Finset (Fin w.length)) ⊆
          Finset.univ.filter (fun j => dfaCtx DL DR w j = dfaCtx DL DR w j₁) := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj2
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        · rcases Finset.mem_singleton.1 hj2 with rfl
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm⟩
      have hcard2 : 2 ≤ ctxCount DL DR w (dfaCtx DL DR w j₁) := by
        simp only [ctxCount_eq_card]
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at this
      omega
    calc S_j.card = (S_j.image (dfaCtx DL DR w)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (SL × Γ × SR)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (SL × Γ × SR) := Finset.card_univ
  have htr_le : ((T.traceCfg w k (T.start, 0)).filter pred).length ≤
      Fintype.card (SL × Γ × SR) * Fintype.card Q := by
    have hsub : ((T.traceCfg w k (T.start, 0)).filter pred).toFinset ⊆
        (Finset.univ : Finset Q) ×ˢ S_j.image (fun j : Fin w.length =>
          (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2))) := by
      intro d hd
      rw [List.mem_toFinset, List.mem_filter] at hd
      simp only [pred, decide_eq_true_eq] at hd
      rcases hd.2 with ⟨j, hj_eq, hnot⟩
      refine Finset.mem_product.2
        ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨j, ?_, Fin.ext hj_eq.symm⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
    calc ((T.traceCfg w k (T.start, 0)).filter pred).length
        = ((T.traceCfg w k (T.start, 0)).filter pred).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ((Finset.univ : Finset Q) ×ˢ S_j.image (fun j : Fin w.length =>
            (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)))).card := Finset.card_le_card hsub
      _ = Fintype.card Q * (S_j.image (fun j : Fin w.length =>
            (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)))).card := by simp [Finset.card_product]
      _ ≤ Fintype.card Q * S_j.card := Nat.mul_le_mul_left _ Finset.card_image_le
      _ ≤ Fintype.card Q * Fintype.card (SL × Γ × SR) := Nat.mul_le_mul_left _ hSj_le
      _ = Fintype.card (SL × Γ × SR) * Fintype.card Q := Nat.mul_comm _ _
  have hdec_eq : (fun p : I × Fin w.length =>
      @decide (dfaCtx DL DR w p.2 ∉ P) (Classical.propDecidable _)) =
      (fun p => decide (dfaCtx DL DR w p.2 ∉ P)) :=
    funext fun p => by by_cases h : dfaCtx DL DR w p.2 ∈ P <;> simp [h]
  rw [hdec_eq]
  calc ((T.traceCfg w k (T.start, 0)).flatMap (T.stepOut w) |>.filter
          fun p => decide (dfaCtx DL DR w p.2 ∉ P)).length
      ≤ ((T.traceCfg w k (T.start, 0)).filter pred).length * T.maxOutLen := hflat_le _
    _ ≤ (Fintype.card (SL × Γ × SR) * Fintype.card Q) * T.maxOutLen :=
        Nat.mul_le_mul_right _ htr_le
    _ = Fintype.card (SL × Γ × SR) * (Fintype.card Q * T.maxOutLen) := Nat.mul_assoc _ _ _

/-! ## Exact context-polynomial expansion for a `blind` composition -/

private theorem evalCtxTerms_flatMap' {α SL SR Γ : Type*} (DL : SimpleDFA SL Γ)
    (DR : SimpleDFA SR Γ) (l : List α) (F : α → List (CtxTerm SL SR Γ)) (w : List Γ) :
    evalCtxTerms DL DR (l.flatMap F) w = (l.map fun a => evalCtxTerms DL DR (F a) w).sum := by
  induction l with
  | nil => simp [evalCtxTerms_eq]
  | cons a as ih => rw [List.flatMap_cons, evalCtxTerms_append, List.map_cons, List.sum_cons, ih]

private theorem finset_toList_sum' {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem blind_evalCtxTerms {Q SL SR Γ I Δ : Type*} [Fintype Q]
    [Fintype SL] [Fintype SR] [Fintype Γ] [Fintype I] [DecidableEq I]
    (Tg : TwoWayDFT Q Γ I) (hTg_tot : Tg.IsTotal)
    (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (πLg : DL.Hom Tg.leftDFA) (πRg : DR.Hom Tg.rightDFA)
    (h : I → List Γ → List Δ) (terms_i : I → List (CtxTerm SL SR Γ))
    (hterms_i : ∀ i w, (h i w).length = evalCtxTerms DL DR (terms_i i) w) (w : List Γ) :
    (blind Tg.eval h w).length =
      evalCtxTerms DL DR
        ((Finset.univ : Finset I).toList.flatMap fun i =>
          (Finset.univ : Finset (SL × Γ × SR)).toList.flatMap fun κ =>
            (terms_i i).map fun t : CtxTerm SL SR Γ =>
              (⟨t.1 + 1,
                fun q => ((Tg.interiorVisits (πLg.toFun κ.1) κ.2.1 (πRg.toFun κ.2.2)).flatMap
                  (fun q0 => Tg.emitAt q0 κ.2.1)).count i * t.2.1 q,
                Fin.cons κ t.2.2⟩ : CtxTerm SL SR Γ)) w := by
  classical
  let K := SL × Γ × SR
  let emitCnt (i : I) (κ : K) : ℕ :=
    ((Tg.interiorVisits (πLg.toFun κ.1) κ.2.1 (πRg.toFun κ.2.2)).flatMap
      (fun q0 => Tg.emitAt q0 κ.2.1)).count i
  have hlen_blind : (blind Tg.eval h w).length =
      ∑ i : I, (Tg.eval w).count i * (h i w).length := by
    rw [blind_eq_flatMap, List.length_flatMap]
    have haux : ∀ l : List I, (l.map fun i => (h i w).length).sum =
        ∑ i : I, l.count i * (h i w).length := fun l => by
      induction l with
      | nil => simp
      | cons a as iha =>
        rw [List.map_cons, List.sum_cons, iha]
        have hstep : ∑ i : I, (a :: as).count i * (h i w).length =
            (h a w).length + ∑ i : I, as.count i * (h i w).length := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hsame : ∑ x ∈ Finset.univ.erase a, (a :: as).count x * (h x w).length =
              ∑ x ∈ Finset.univ.erase a, as.count x * (h x w).length :=
            Finset.sum_congr rfl fun x hx => by
              rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))]
          rw [hsame, List.count_cons_self]; ring
        exact hstep.symm
    exact haux (Tg.eval w)
  have hcnt_g : ∀ i : I, (Tg.eval w).count i = ∑ κ : K, emitCnt i κ * ctxCount DL DR w κ := by
    intro i
    rw [twoWayDFT_count_eq_sum_ctxCount Tg w (hTg_tot w) i]
    have h1 := fun κg => ctxCount_eq_sum_fiber πLg πRg w κg
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_eq_single (πLg.toFun κ.1, κ.2.1, πRg.toFun κ.2.2)]
    · simp [emitCnt]
    · intro b _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlen_blind, evalCtxTerms_flatMap', finset_toList_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcnt_g i, hterms_i i w, Finset.sum_mul, evalCtxTerms_flatMap', finset_toList_sum']
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [evalCtxTerms_eq]
  rw [List.map_map]
  have hmul_sum : ∀ ts : List (CtxTerm SL SR Γ),
      (emitCnt i κ * ctxCount DL DR w κ) *
        (ts.map fun t : CtxTerm SL SR Γ =>
          t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)).sum =
      (ts.map ((fun t : CtxTerm SL SR Γ =>
          t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)) ∘
        fun t : CtxTerm SL SR Γ =>
          (⟨t.1 + 1, fun q => emitCnt i κ * t.2.1 q,
            Fin.cons κ t.2.2⟩ : CtxTerm SL SR Γ))).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts iht =>
      rcases t with ⟨d, c, vs⟩
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.mul_add, iht,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      congr 1; ring
  exact hmul_sum (terms_i i)

/-! ## Minimization on regular domains and Theorem `thm:blind-min` -/

/-- Minimization of `Blind ℓ` functions on any regular domain `L`: if `f ∈ Blind ℓ` has growth
`O(|w|^k)` on `L`, then there exists `F ∈ Blind k` agreeing with `f` on `L`. -/
theorem Blind.minimize_on_regular {Γ Δ : Type*} [Finite Γ] :
    ∀ (ℓ : ℕ) (k : ℕ) (L : Language Γ) (_ : L.IsRegular) (f : List Γ → List Δ),
      f ∈ Blind ℓ → (∃ C : ℕ, ∀ w ∈ L, (f w).length ≤ C * w.length ^ k) →
      ∃ F ∈ Blind k, ∀ w ∈ L, F w = f w := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro k L _ f hf _
    exact ⟨f, Blind.mono_le (Nat.zero_le k) hf, fun _ _ => rfl⟩
  | succ ℓ ih =>
    intro k L hL f hf ⟨C, hgrowth⟩
    classical
    have := Fintype.ofFinite Γ
    rcases hf with ⟨I, hI, g, h, hg_reg, hh_blind, rfl⟩
    rcases hg_reg with ⟨Qg, hQg, Tg, hTg_tot, hTg_eq⟩
    obtain ⟨Qdom, hQdom, Ddom, accDom, hDdom⟩ := isRegular_iff_simpleDFA.1 hL
    have hpoly_i : ∀ i : I, ∃ (SLi SRi : Type) (_ : Fintype SLi) (_ : Fintype SRi)
        (DLi : SimpleDFA SLi Γ) (DRi : SimpleDFA SRi Γ),
        IsCtxPoly DLi DRi (fun w => (h i w).length) :=
      fun i => Blind.exists_ctxPoly (hh_blind i)
    choose SLi SRi hSLi hSRi DLi DRi hPi using hpoly_i
    let SL := (TwoWayDFT.LeftBehavior Qg × (∀ i : I, SLi i)) × Qdom
    let SR := TwoWayDFT.RightBehavior Qg × (∀ i : I, SRi i)
    let DL : SimpleDFA SL Γ := (Tg.leftDFA.prod (SimpleDFA.pi SLi DLi)).prod Ddom
    let DR : SimpleDFA SR Γ := Tg.rightDFA.prod (SimpleDFA.pi SRi DRi)
    let πLg : DL.Hom Tg.leftDFA := (SimpleDFA.prodFst _ _).comp (SimpleDFA.prodFst _ _)
    let πRg : DR.Hom Tg.rightDFA := SimpleDFA.prodFst _ _
    let πLdom : DL.Hom Ddom := SimpleDFA.prodSnd _ _
    have haccL : ∀ w, w ∈ L ↔ accDom (DL.run w).2 = true := fun w => by
      rw [hDdom w, show (DL.run w).2 = Ddom.run w from πLdom.map_run w]
    have hPi_ref : ∀ i : I, IsCtxPoly DL DR (fun w => (h i w).length) := fun i =>
      (hPi i).refine (((SimpleDFA.piProj DLi i).comp (SimpleDFA.prodSnd _ _)).comp
        (SimpleDFA.prodFst _ _)) ((SimpleDFA.piProj DRi i).comp (SimpleDFA.prodSnd _ _))
    choose terms_i hterms_i using hPi_ref
    let K := SL × Γ × SR
    let emitCnt (i : I) (κ : K) : ℕ :=
      ((Tg.interiorVisits (πLg.toFun κ.1) κ.2.1 (πRg.toFun κ.2.2)).flatMap
        (fun q0 => Tg.emitAt q0 κ.2.1)).count i
    let allTerms : List (CtxTerm SL SR Γ) :=
      (Finset.univ : Finset I).toList.flatMap fun i =>
        (Finset.univ : Finset K).toList.flatMap fun κ =>
          (terms_i i).map fun t : CtxTerm SL SR Γ =>
            (⟨t.1 + 1, fun q => emitCnt i κ * t.2.1 q, Fin.cons κ t.2.2⟩ : CtxTerm SL SR Γ)
    have hallTerms_eq : ∀ w : List Γ, (blind g h w).length = evalCtxTerms DL DR allTerms w := by
      intro w
      have hgw : blind g h w = blind Tg.eval h w := by simp [blind_eq_flatMap, hTg_eq w]
      rw [hgw]
      exact blind_evalCtxTerms Tg hTg_tot DL DR πLg πRg h terms_i
        (fun i u => hterms_i i u) w
    have hgrowth_terms : ∀ w ∈ L, evalCtxTerms DL DR allTerms w ≤ C * w.length ^ k := fun w hw => by
      rw [← hallTerms_eq w]; exact hgrowth w hw
    -- Partition `L` by the Finset `P : Finset K` of contexts occurring `≥ 2` times
    let LP (P : Finset K) : Language Γ :=
      { w | w ∈ L ∧ ∀ κ : K, κ ∈ P ↔ 2 ≤ ctxCount DL DR w κ }
    have hLP_reg : ∀ P : Finset K, (LP P).IsRegular := fun P => by
      have h1 : (show Language Γ from { w | ∀ κ ∈ (Finset.univ : Finset K),
          w ∈ (if κ ∈ P then { u | 2 ≤ ctxCount DL DR u κ }
               else { u | ¬(2 ≤ ctxCount DL DR u κ) }) }).IsRegular := by
        refine isRegular_finset_iInter Finset.univ _ fun κ _ => ?_
        by_cases hκ : κ ∈ P
        · simp only [hκ, ↓reduceIte]; exact isRegular_ctxCount_ge_two DL DR κ
        · simp only [hκ, ↓reduceIte]; exact isRegular_compl_lang (isRegular_ctxCount_ge_two DL DR κ)
      have heq : LP P = { w | w ∈ L ∧ w ∈ (show Language Γ from
          { w | ∀ κ ∈ (Finset.univ : Finset K),
            w ∈ (if κ ∈ P then { u | 2 ≤ ctxCount DL DR u κ }
                 else { u | ¬(2 ≤ ctxCount DL DR u κ) }) }) } := by
        ext w
        change (w ∈ L ∧ ∀ κ : K, κ ∈ P ↔ 2 ≤ ctxCount DL DR w κ) ↔
          (w ∈ L ∧ ∀ κ ∈ (Finset.univ : Finset K),
            w ∈ (if κ ∈ P then ({ u | 2 ≤ ctxCount DL DR u κ } : Language Γ)
                 else { u | ¬(2 ≤ ctxCount DL DR u κ) }))
        simp only [Finset.mem_univ, true_implies]
        constructor
        · rintro ⟨hw, hP⟩
          refine ⟨hw, fun κ => ?_⟩
          by_cases hκ : κ ∈ P
          · simp only [hκ, ↓reduceIte]; exact (hP κ).1 hκ
          · simp only [hκ, ↓reduceIte]; exact fun h2 => hκ ((hP κ).2 h2)
        · rintro ⟨hw, hP⟩
          refine ⟨hw, fun κ => ?_⟩
          have hκw := hP κ
          by_cases hκ : κ ∈ P
          · simp only [hκ, ↓reduceIte] at hκw; exact ⟨fun _ => hκw, fun _ => hκ⟩
          · simp only [hκ, ↓reduceIte] at hκw; exact ⟨fun h => absurd h hκ, fun h2 => absurd h2 hκw⟩
      rw [heq]
      exact isRegular_inter_lang hL h1
    -- Construct a `Blind k` function agreeing with `blind g h` on each piece `LP P`
    have hpiece : ∀ P ∈ (Finset.univ : Finset (Finset K)),
        ∃ F ∈ Blind k, ∀ w ∈ LP P, F w = blind g h w := by
      intro P _
      obtain ⟨g_tag, hg_tag_reg, hg_tag_eq⟩ := exists_tagByCtx Tg hTg_tot DL DR P
      have htag_forget : ∀ w, (g_tag w).map (Sum.elim id id) = g w := fun w => by
        rw [hg_tag_eq w, List.map_map, ← hTg_eq w, Tg.eval_eq_map_fst]
        refine List.map_congr_left fun p _ => ?_
        by_cases hκ : dfaCtx DL DR w p.2 ∈ P <;> simp [hκ]
      have htag_flat : ∀ w,
          (g_tag w).flatMap (Sum.elim (fun i => h i w) (fun i => h i w)) = blind g h w := by
        intro w
        rw [blind_eq_flatMap, ← htag_forget w, List.flatMap_map]
        refine List.flatMap_congr fun x _ => ?_
        cases x <;> rfl
      let L_inr (i : I) : Language Γ := { w | w ∈ LP P ∧ Sum.inr i ∈ g_tag w }
      let L_inl (i : I) : Language Γ := { w | w ∈ LP P ∧ Sum.inl i ∈ g_tag w }
      have hL_inr_reg : ∀ i : I, (L_inr i).IsRegular := fun i =>
        isRegular_inter_lang (hLP_reg P)
          (IsRegularFun.preimage_isRegular hg_tag_reg (isRegular_mem_list (Sum.inr i)))
      have hL_inl_reg : ∀ i : I, (L_inl i).IsRegular := fun i =>
        isRegular_inter_lang (hLP_reg P)
          (IsRegularFun.preimage_isRegular hg_tag_reg (isRegular_mem_list (Sum.inl i)))
      -- Minimize `h i` to `Blind k` on `L_inr i` via IH
      have hmin_inr : ∀ i : I, ∃ F ∈ Blind k, ∀ w ∈ L_inr i, F w = h i w := fun i => by
        refine ih k (L_inr i) (hL_inr_reg i) (h i) (hh_blind i) ⟨C, fun w hw => ?_⟩
        have himem : i ∈ g w := by
          rw [← htag_forget w]
          exact List.mem_map.2 ⟨Sum.inr i, hw.2, rfl⟩
        have hle : (h i w).length ≤ (blind g h w).length := by
          rw [blind_eq_flatMap, List.length_flatMap]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨i, himem, rfl⟩)
        exact hle.trans (hgrowth w hw.1.1)
      choose hR hhR_blind hhR_eq using hmin_inr
      -- Witness of `emitCnt i κ₀ > 0` and `2 ≤ ctxCount DL DR w κ₀` from `w ∈ L_inl i`
      have hinl_ctx : ∀ (i : I) (w : List Γ), w ∈ L_inl i →
          ∃ κ₀ ∈ P, 0 < emitCnt i κ₀ ∧ 2 ≤ ctxCount DL DR w κ₀ := by
        intro i w ⟨⟨_, hP⟩, hinl⟩
        rw [hg_tag_eq w, List.mem_map] at hinl
        rcases hinl with ⟨⟨i', j⟩, hj_mem, hj_eq⟩
        by_cases hκP : dfaCtx DL DR w j ∈ P
        · simp only [hκP, ↓reduceIte, Sum.inl.injEq] at hj_eq
          subst hj_eq
          refine ⟨dfaCtx DL DR w j, hκP, ?_, (hP _).1 hκP⟩
          have hmem_em := mem_evalOrigin_imp_emit_mem Tg w (hTg_tot w) hj_mem
          have hπL : πLg.toFun (dfaCtx DL DR w j).1 =
              Tg.leftDFA.stateAt w ⟨j.1 + 1, by omega⟩ := by
            simp [dfaCtx_eq, πLg.map_run, SimpleDFA.stateAt_eq_ite]
          have hπR : πRg.toFun (dfaCtx DL DR w j).2.2 =
              Lookahead2DFT.rightStateAt Tg.rightDFA w ⟨j.1 + 1, by omega⟩ := by
            simp [dfaCtx_eq, πRg.map_run, Lookahead2DFT.rightStateAt_eq_ite,
              show j.1 + 1 ≤ w.length by omega]
          dsimp only [emitCnt]
          rw [hπL, hπR]
          exact List.count_pos_iff.2 hmem_em
        · simp only [hκP, ↓reduceIte, reduceCtorEq] at hj_eq
      -- Bound the `Sum.inl` piece: vanishes if `k = 0`, else drops to `Blind (k - 1)` on `L_inl i`
      have hseg_blind : ∀ t : ℕ, ∃ F ∈ Blind k, ∀ w ∈ LP P,
          F w = (inlSeg t (g_tag w)).flatMap (fun i => h i w) := by
        intro t
        cases k with
        | zero =>
          refine ⟨fun _ => [], Blind.nil, fun w hw => ?_⟩
          symm
          rw [List.flatMap_eq_nil_iff]
          intro i hi
          have hw_inl : w ∈ L_inl i := ⟨hw, mem_inlSeg_imp_mem_inl hi⟩
          obtain ⟨κ₀, _, hemit, hcnt2⟩ := hinl_ctx i w hw_inl
          by_contra hne
          have hpos : 0 < evalCtxTerms DL DR (terms_i i) w := by
            rw [← hterms_i i w]; exact List.length_pos_of_ne_nil hne
          simp only [evalCtxTerms_eq] at hpos
          have hex_val : ∃ val ∈ ((terms_i i).map fun t : CtxTerm SL SR Γ =>
              t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)), 0 < val := by
            by_contra hall
            push Not at hall
            have h0 : ((terms_i i).map fun t : CtxTerm SL SR Γ =>
                t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)).sum = 0 :=
              List.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hall x hx)
            exact absurd h0 (Nat.ne_of_gt hpos)
          rcases hex_val with ⟨val, hval_mem, hval_pos⟩
          rcases List.mem_map.1 hval_mem with ⟨⟨d, c, vs⟩, hterm_mem, rfl⟩
          have hc_pos : 0 < c (DL.run w) := by
            by_contra hc0; simp [show c (DL.run w) = 0 by omega] at hval_pos
          have hall_pos : ∀ r : Fin d, 1 ≤ ctxCount DL DR w (vs r) := fun r => by
            by_contra hr0
            have h0 : ctxCount DL DR w (vs r) = 0 := by omega
            have hp0 : (∏ x : Fin d, ctxCount DL DR w (vs x)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r) h0
            rw [hp0, mul_zero] at hval_pos; omega
          let vs' : Fin (d + 1) → SL × Γ × SR := Fin.cons κ₀ vs
          have hmem_all : (⟨d + 1, fun q => emitCnt i κ₀ * c q,
              vs'⟩ : CtxTerm SL SR Γ) ∈ allTerms := by
            dsimp only [allTerms]
            rw [List.mem_flatMap]
            refine ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
            rw [List.mem_flatMap]
            refine ⟨κ₀, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
            exact List.mem_map.2 ⟨⟨d, c, vs⟩, hterm_mem, rfl⟩
          have hall_pos' : ∀ r : Fin (d + 1), 1 ≤ ctxCount DL DR w (vs' r) := fun r => by
            cases r using Fin.cases with
            | zero => simp [vs']; omega
            | succ r0 => simp [vs', hall_pos r0]
          have hdeg0 := poly_active_pumpable_le DL DR (fun s => accDom s.2) haccL allTerms 0 C
            hgrowth_terms hw.1 hmem_all (Nat.mul_pos hemit hc_pos) hall_pos'
          have hmem0 : (0 : Fin (d + 1)) ∈ Finset.univ.filter (fun r : Fin (d + 1) =>
              2 ≤ ctxCount DL DR w (vs' r)) := by
            simp [vs', hcnt2]
          have h1 : 1 ≤ (Finset.univ.filter (fun r : Fin (d + 1) =>
              2 ≤ ctxCount DL DR w (vs' r))).card := Finset.one_le_card.2 ⟨0, hmem0⟩
          omega
        | succ k' =>
          have hmin_inl : ∀ i : I, ∃ F ∈ Blind k', ∀ w ∈ L_inl i, F w = h i w := fun i => by
            let Ci : ℕ := ((terms_i i).map fun t : CtxTerm SL SR Γ =>
              Finset.univ.sup t.2.1).sum
            refine ih k' (L_inl i) (hL_inl_reg i) (h i) (hh_blind i) ⟨Ci, fun w hw => ?_⟩
            by_cases hw_nil : w = []
            · subst hw_nil; rw [Blind.map_nil (hh_blind i)]; simp
            · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw_nil
              obtain ⟨κ₀, _, hemit, hcnt2⟩ := hinl_ctx i w hw
              rw [show (h i w).length = evalCtxTerms DL DR (terms_i i) w from hterms_i i w]
              simp only [evalCtxTerms_eq, Ci]
              have hterm_bound : ∀ t ∈ terms_i i,
                  t.2.1 (DL.run w) * (∏ r, ctxCount DL DR w (t.2.2 r)) ≤
                    (Finset.univ.sup t.2.1) * w.length ^ k' := by
                intro t ht
                rcases t with ⟨d, c, vs⟩
                by_cases hact : 0 < c (DL.run w) ∧ ∀ r : Fin d, 1 ≤ ctxCount DL DR w (vs r)
                · rcases hact with ⟨hc_pos, hall_pos⟩
                  let vs' : Fin (d + 1) → SL × Γ × SR := Fin.cons κ₀ vs
                  have hmem_all : (⟨d + 1, fun q => emitCnt i κ₀ * c q,
                      vs'⟩ : CtxTerm SL SR Γ) ∈ allTerms := by
                    dsimp only [allTerms]
                    rw [List.mem_flatMap]
                    refine ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
                    rw [List.mem_flatMap]
                    refine ⟨κ₀, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
                    exact List.mem_map.2 ⟨⟨d, c, vs⟩, ht, rfl⟩
                  have hall_pos' : ∀ r : Fin (d + 1),
                      1 ≤ ctxCount DL DR w (vs' r) := fun r => by
                    cases r using Fin.cases with
                    | zero => simp [vs']; omega
                    | succ r0 => simp [vs', hall_pos r0]
                  have hdeg := poly_active_pumpable_le DL DR (fun s => accDom s.2) haccL allTerms
                    (k' + 1) C hgrowth_terms hw.1.1 hmem_all (Nat.mul_pos hemit hc_pos) hall_pos'
                  let R := Finset.univ.filter fun r : Fin d => 2 ≤ ctxCount DL DR w (vs r)
                  let R' := Finset.univ.filter fun r : Fin (d + 1) =>
                    2 ≤ ctxCount DL DR w (vs' r)
                  have hR_le : R.card ≤ k' := by
                    have hsub : insert (0 : Fin (d + 1)) (R.image Fin.succ) ⊆ R' := by
                      intro r hr
                      rcases Finset.mem_insert.1 hr with rfl | hmem
                      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [vs'] using hcnt2⟩
                      · rcases Finset.mem_image.1 hmem with ⟨r0, hr0, rfl⟩
                        exact Finset.mem_filter.2
                          ⟨Finset.mem_univ _, by simpa [vs'] using (Finset.mem_filter.1 hr0).2⟩
                    have h0not : (0 : Fin (d + 1)) ∉ R.image Fin.succ := by simp
                    have hcard_eq : (insert (0 : Fin (d + 1)) (R.image Fin.succ)).card =
                        R.card + 1 := by
                      rw [Finset.card_insert_of_notMem h0not,
                        Finset.card_image_of_injective _ (Fin.succ_injective d)]
                    have hR'_le : R'.card ≤ k' + 1 := hdeg
                    have := Finset.card_le_card hsub
                    omega
                  have hprod_le : (∏ r : Fin d, ctxCount DL DR w (vs r)) ≤ w.length ^ k' := by
                    have hsplit : (∏ r : Fin d, ctxCount DL DR w (vs r)) =
                        (∏ r ∈ R, ctxCount DL DR w (vs r)) *
                          (∏ r ∈ Finset.univ \ R, ctxCount DL DR w (vs r)) := by
                      rw [← Finset.prod_union disjoint_sdiff_self_right,
                        Finset.union_sdiff_of_subset (Finset.subset_univ R)]
                    rw [hsplit]
                    have h1 : (∏ r ∈ R, ctxCount DL DR w (vs r)) ≤ w.length ^ R.card := by
                      calc (∏ r ∈ R, ctxCount DL DR w (vs r))
                          ≤ ∏ _r ∈ R, w.length :=
                            Finset.prod_le_prod fun r _ => ctxCount_le_length DL DR w (vs r)
                        _ = w.length ^ R.card := by simp
                    have h2 : (∏ r ∈ Finset.univ \ R, ctxCount DL DR w (vs r)) ≤ 1 := by
                      calc (∏ r ∈ Finset.univ \ R, ctxCount DL DR w (vs r))
                          ≤ ∏ _r ∈ Finset.univ \ R, 1 := Finset.prod_le_prod fun r hr => by
                            have hnot : ¬(2 ≤ ctxCount DL DR w (vs r)) := by
                              intro h2; exact (Finset.mem_sdiff.1 hr).2
                                (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
                            omega
                        _ = 1 := by simp
                    calc (∏ r ∈ R, ctxCount DL DR w (vs r)) *
                            (∏ r ∈ Finset.univ \ R, ctxCount DL DR w (vs r))
                        ≤ w.length ^ R.card * 1 := Nat.mul_le_mul h1 h2
                      _ = w.length ^ R.card := mul_one _
                      _ ≤ w.length ^ k' := Nat.pow_le_pow_right hw_pos hR_le
                  exact Nat.mul_le_mul
                    (Finset.le_sup (f := c) (Finset.mem_univ (DL.run w))) hprod_le
                · have hzero : c (DL.run w) * (∏ r : Fin d, ctxCount DL DR w (vs r)) = 0 := by
                    by_cases hc0 : c (DL.run w) = 0
                    · simp [hc0]
                    · have : ¬∀ r : Fin d, 1 ≤ ctxCount DL DR w (vs r) := fun hall =>
                        hact ⟨by omega, hall⟩
                      push Not at this
                      rcases this with ⟨r0, hr0⟩
                      rw [Finset.prod_eq_zero (Finset.mem_univ r0) (by omega), mul_zero]
                  rw [hzero]; exact Nat.zero_le _
              have hsum_le : ∀ ts : List (CtxTerm SL SR Γ),
                  (∀ t ∈ ts, t.2.1 (DL.run w) * (∏ r, ctxCount DL DR w (t.2.2 r)) ≤
                    (Finset.univ.sup t.2.1) * w.length ^ k') →
                  (ts.map fun t => t.2.1 (DL.run w) * (∏ r, ctxCount DL DR w (t.2.2 r))).sum ≤
                    (ts.map fun t => Finset.univ.sup t.2.1).sum * w.length ^ k' := fun ts hts => by
                induction ts with
                | nil => simp
                | cons t ts iht =>
                  simp only [List.map_cons, List.sum_cons, Nat.add_mul]
                  exact Nat.add_le_add (hts t List.mem_cons_self)
                    (iht fun x hx => hts x (List.mem_cons_of_mem _ hx))
              exact hsum_le (terms_i i) hterm_bound
          choose hL' hhL'_blind hhL'_eq using hmin_inl
          refine ⟨blind (inlSeg t ∘ g_tag) hL',
            ⟨I, inferInstance, inlSeg t ∘ g_tag, hL',
              hg_tag_reg.comp (isRegularFun_inlSeg t), hhL'_blind, rfl⟩, fun w hw => ?_⟩
          simp only [blind_eq_flatMap, Function.comp_apply]
          exact List.flatMap_congr fun i hi => hhL'_eq i w ⟨hw, mem_inlSeg_imp_mem_inl hi⟩
      choose segF hsegF_blind hsegF_eq using hseg_blind
      -- For each `t : ℕ`, build the `Blind k` function for `(inrList (g_tag w))[t]?.elim [] h`
      have hpos_blind : ∀ t : ℕ, ∃ F ∈ Blind k, ∀ w ∈ LP P,
          F w = (inrList (g_tag w))[t]?.elim [] (fun i => h i w) := by
        intro t
        have hreg_p : ∀ i : I,
            (show Language Γ from
              { w | w ∈ LP P ∧ (inrList (g_tag w))[t]? = some i }).IsRegular := fun i =>
          isRegular_inter_lang (hLP_reg P)
            (IsRegularFun.preimage_isRegular hg_tag_reg (isRegular_inrList_getElem? t i))
        have hbuild : ∀ S : Finset I, ∃ F ∈ Blind k, ∀ w ∈ LP P,
            F w = match (inrList (g_tag w))[t]? with
                  | some j => if j ∈ S then h j w else []
                  | none => [] := fun S => by
          induction S using Finset.induction_on with
          | empty =>
            refine ⟨fun _ => [], Blind.nil, fun w _ => ?_⟩
            cases (inrList (g_tag w))[t]? <;> simp
          | @insert i s hi ihs =>
            obtain ⟨Fs, hFs_blind, hFs_eq⟩ := ihs
            let Li : Language Γ := { w | w ∈ LP P ∧ (inrList (g_tag w))[t]? = some i }
            refine ⟨fun w => if w ∈ Li then hR i w else Fs w,
              Blind.piecewise_regular (hreg_p i) (hhR_blind i) hFs_blind,
              fun w hwP => ?_⟩
            by_cases hwi : w ∈ Li
            · simp only [hwi, ↓reduceIte]
              have himem : Sum.inr i ∈ g_tag w :=
                mem_inrList_imp_mem_inr (List.mem_of_getElem? hwi.2)
              rw [hwi.2]; dsimp only
              simp only [Finset.mem_insert_self, ↓reduceIte]
              exact hhR_eq i w ⟨hwP, himem⟩
            · simp only [hwi, ↓reduceIte, hFs_eq w hwP]
              cases hget : (inrList (g_tag w))[t]? with
              | none => rfl
              | some j =>
                have hji : j ≠ i := fun heq => hwi ⟨hwP, by rw [hget, heq]⟩
                simp [Finset.mem_insert, hji]
        obtain ⟨F, hF_blind, hF_eq⟩ := hbuild Finset.univ
        refine ⟨F, hF_blind, fun w hwP => ?_⟩
        rw [hF_eq w hwP]
        cases (inrList (g_tag w))[t]? <;> simp
      choose posF hposF_blind hposF_eq using hpos_blind
      -- Assemble all `M := Fintype.card K * (Fintype.card Qg * Tg.maxOutLen)` pieces via `append`
      let M : ℕ := Fintype.card K * (Fintype.card Qg * Tg.maxOutLen)
      have htail_blind : ∀ m : ℕ, ∃ F ∈ Blind k, ∀ w ∈ LP P,
          F w = ((List.finRange m).flatMap fun t =>
            ((inrList (g_tag w))[t.1]?.elim [] (fun j => h j w)) ++
              (inlSeg (t.1 + 1) (g_tag w)).flatMap (fun j => h j w)) := by
        intro m
        induction m with
        | zero => exact ⟨fun _ => [], Blind.nil, fun _ _ => rfl⟩
        | succ m ihm =>
          obtain ⟨Fm, hFm_blind, hFm_eq⟩ := ihm
          refine ⟨fun w => Fm w ++ (posF m w ++ segF (m + 1) w),
            Blind.append hFm_blind (Blind.append (hposF_blind m) (hsegF_blind (m + 1))),
            fun w hwP => ?_⟩
          dsimp only
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
            List.flatMap_singleton, hFm_eq w hwP, hposF_eq m w hwP, hsegF_eq (m + 1) w hwP]
          rfl
      obtain ⟨Ftail, hFtail_blind, hFtail_eq⟩ := htail_blind M
      refine ⟨fun w => segF 0 w ++ Ftail w, Blind.append (hsegF_blind 0) hFtail_blind,
        fun w hwP => ?_⟩
      have hinr_le : (inrList (g_tag w)).length ≤ M := by
        have hbound := filter_evalOrigin_nonP_length_le Tg DL DR P w (hTg_tot w) fun κ hκ => by
          have hnot2 : ¬(2 ≤ ctxCount DL DR w κ) := fun h2 => hκ ((hwP.2 κ).2 h2)
          omega
        have hlen_eq : (inrList (g_tag w)).length =
            ((Tg.evalOrigin w).filter fun p =>
              @decide (dfaCtx DL DR w p.2 ∉ P) (Classical.propDecidable _)).length := by
          rw [inrList_length, hg_tag_eq w, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun p _ => ?_
          by_cases hκ : dfaCtx DL DR w p.2 ∈ P <;> simp [hκ]
        rw [hlen_eq]
        exact hbound
      dsimp only
      rw [hsegF_eq 0 w hwP, hFtail_eq w hwP, ← flatMap_split_by_inr (fun i => h i w)
        (fun i => h i w) M (g_tag w) hinr_le, htag_flat w]
    obtain ⟨F, hF_blind, hF_eq⟩ := Blind.of_fin_partition Finset.univ LP
      (fun P _ => hLP_reg P) (blind g h) hpiece
    refine ⟨F, hF_blind, fun w hw => ?_⟩
    let Pw : Finset K := Finset.univ.filter fun κ => 2 ≤ ctxCount DL DR w κ
    exact hF_eq w ⟨Pw, Finset.mem_univ _, ⟨hw, fun κ => by simp [Pw]⟩⟩

/-- **Theorem `thm:blind-min`** (`main.tex:670-673`): For every `k : ℕ`, a function lies in
`Blind k` if and only if it is polyblind (`∃ ℓ, f ∈ Blind ℓ`) and has polynomial growth
`O(|w|^k)`. -/
theorem mem_blind_iff_poly_growth {Γ Δ : Type*} [Finite Γ]
    {f : List Γ → List Δ} {k : ℕ} :
    f ∈ Blind k ↔
      (∃ ℓ : ℕ, f ∈ Blind ℓ) ∧ (∃ C : ℕ, ∀ w : List Γ, (f w).length ≤ C * w.length ^ k) := by
  constructor
  · intro hf
    exact ⟨⟨k, hf⟩, Blind.growth_le hf⟩
  · rintro ⟨⟨ℓ, hf⟩, C, hgrowth⟩
    obtain ⟨F, hF_blind, hF_eq⟩ :=
      Blind.minimize_on_regular ℓ k Set.univ isRegular_univ f hf ⟨C, fun w _ => hgrowth w⟩
    have heq : f = F := funext fun w => (hF_eq w trivial).symm
    rw [heq]; exact hF_blind

/-- **Corollary `cor:innsq-not-polyblind`** (`main.tex:675-681`): The inner squaring function
`innsq` is not polyblind (does not belong to `Blind ℓ` for any `ℓ : ℕ`). -/
theorem innsq_not_polyblind : ∀ ℓ : ℕ, innsq ∉ Blind ℓ := by
  intro ℓ hℓ
  have h2 : innsq ∈ Blind 2 :=
    mem_blind_iff_poly_growth.2 ⟨⟨ℓ, hℓ⟩, ⟨1, fun w => by simpa using innsq_length_le_sq w⟩⟩
  exact innsq_not_mem_pebble_two (Blind.subset_pebble h2)

end Papers.arxiv_2301_09234
