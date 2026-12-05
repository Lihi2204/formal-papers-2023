module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.MatchingVerif
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasi-Aperiodicity of Evaluation Languages (Section 5.3, Part 2)

This module proves Proposition `ptn:Quasi-aperiodicity_eval_languages` (`longversion.tex:4070`) of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* For any VPL $L$ whose syntactic morphism $(\varphi_L, \psi_L)$ is quasi-aperiodic, every
  horizontal evaluation language $\mathcal{E}_{\varphi_L, r}$ is regular with quasi-aperiodic
  syntactic morphism (`evalHorizLang_quasiAperiodic`).
* Under the same hypothesis, for any $e \in O_L$ such that $\psi_L^{-1}(f)$ is length-synchronous
  for every $\varphi_L(L)$-reachable idempotent $f \in O_L$ with $e \le_{\mathcal{J}} f$, the
  vertical evaluation language $\mathcal{E}_{\psi_L, e}$ is regular with quasi-aperiodic syntactic
  morphism (`evalVertLang_quasiAperiodic`).

## Main results

* `evalHorizLang_quasiAperiodic`: Proposition `ptn:Quasi-aperiodicity_eval_languages` (horizontal)
* `evalVertLang_quasiAperiodic`: Proposition `ptn:Quasi-aperiodicity_eval_languages` (vertical)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib.Language

/-! ### Generic `VerifMem` helpers -/

/-- Replacing a run of `a` padding symbols `none` by `b` padding symbols preserves `VerifMem P`
whenever `P` is ultimately periodic with threshold `t` and period `p`. -/
private theorem verif_shift_none {β : Type*} {P : ℕ → β → Prop} {t p : ℕ} (ht : 1 ≤ t)
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b)
    (u v : List (Option β)) {a b : ℕ} (ha : t ≤ a) (hb : t ≤ b) (hmod : a % p = b % p) :
    VerifMem P (u ++ List.replicate a none ++ v) ↔
      VerifMem P (u ++ List.replicate b none ++ v) := by
  suffices hdir : ∀ (u' v' : List (Option β)) (a' b' : ℕ),
      t ≤ a' → t ≤ b' → a' % p = b' % p →
      VerifMem P (u' ++ List.replicate a' none ++ v') →
      VerifMem P (u' ++ List.replicate b' none ++ v') from
    ⟨hdir u v a b ha hb hmod, hdir u v b a hb ha hmod.symm⟩
  intro u' v' a' b' ha' hb' hmod' hvm
  generalize heq : u' ++ List.replicate a' none ++ v' = full at hvm
  induction hvm generalizing u' with
  | nil =>
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_nil] at this
    omega
  | @cons k c rest hPkc hrest ih =>
    by_cases hlt : u'.length ≤ k
    · have hsp : u' = List.replicate u'.length none := by
        have h1 := congrArg (List.take u'.length) heq
        rw [List.append_assoc, List.take_left, List.append_assoc,
          List.take_append_of_le_length (by simp [hlt]), List.take_replicate,
          min_eq_left hlt] at h1
        exact h1
      have hrest_a : a' ≤ k - u'.length := by
        by_contra hgt
        have h1 := congrArg (fun l : List (Option β) => l[k]?) heq
        have hL : (u' ++ List.replicate a' none ++ v')[k]? = some none := by
          have hka : k - u'.length < a' := by omega
          rw [List.append_assoc, List.getElem?_append_right hlt,
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp only [hka, ↓reduceIte]
        have hR : (List.replicate k none ++ [some c] ++ rest)[k]? = some (some c) := by
          rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
        rw [hL, hR] at h1
        cases h1
      have hdrop : List.replicate (k - u'.length - a') none ++ [some c] ++ rest = v' := by
        have h1 := congrArg (List.drop (u'.length + a')) heq
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append] at h1
        simp only [List.length_append, List.length_replicate, Nat.sub_self, List.drop_zero] at h1
        rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
          List.drop_replicate] at h1
        simpa [Nat.sub_sub] using h1.symm
      have hPkc' : P (k - a' + b') c := by
        have hmod_k : k % p = (k - a' + b') % p := by
          have h1 : k - a' + b' = (k - a') + b' := rfl
          have h2 : k = (k - a') + a' := by omega
          conv_lhs => rw [h2]
          rw [h1, Nat.add_mod, Nat.add_mod (k - a') b', hmod']
        exact (hP k (k - a' + b') (by omega) (by omega) hmod_k c).mp hPkc
      have hfull_eq : u' ++ List.replicate b' none ++ v' =
          List.replicate (k - a' + b') none ++ [some c] ++ rest := by
        have hpref : u' ++ List.replicate b' none =
            List.replicate u'.length none ++ List.replicate b' none := congrArg (· ++ _) hsp
        rw [← hdrop, hpref]
        have hrep_m : List.replicate u'.length (none : Option β) ++ List.replicate b' none ++
            List.replicate (k - u'.length - a') none = List.replicate (k - a' + b') none := by
          rw [← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        calc List.replicate u'.length none ++ List.replicate b' none ++
              (List.replicate (k - u'.length - a') none ++ [some c] ++ rest)
            = (List.replicate u'.length none ++ List.replicate b' none ++
                List.replicate (k - u'.length - a') none) ++ [some c] ++ rest := by
                simp only [List.append_assoc]
          _ = List.replicate (k - a' + b') none ++ [some c] ++ rest := by rw [hrep_m]
      rw [hfull_eq]
      exact VerifMem.cons (k - a' + b') c hPkc' hrest
    · have hgt : k + 1 ≤ u'.length := by omega
      have hu_sp : u' = List.replicate k none ++ [some c] ++ u'.drop (k + 1) := by
        have h1 := congrArg (List.take (k + 1)) heq
        have hL : (u' ++ List.replicate a' none ++ v').take (k + 1) = u'.take (k + 1) := by
          rw [List.append_assoc, List.take_append_of_le_length hgt]
        have hR : (List.replicate k none ++ [some c] ++ rest).take (k + 1) =
            List.replicate k none ++ [some c] := by
          rw [List.take_left' (by simp)]
        rw [hL, hR] at h1
        conv_lhs => rw [← List.take_append_drop (k + 1) u', h1]
      have hrest_eq : u'.drop (k + 1) ++ List.replicate a' none ++ v' = rest := by
        rw [hu_sp] at heq
        simp only [List.append_assoc] at heq
        have h1 := List.append_cancel_left heq
        simpa [List.append_assoc] using List.append_cancel_left h1
      rw [hu_sp]
      simpa [List.append_assoc] using VerifMem.cons k c hPkc (ih _ hrest_eq)

/-- Splitting a word `w` containing at least one `some _` shows `verifLang P` is invariant between
`w^ω` and `w^(ω+1)` for `ω ≥ 2`, and extracts a cyclic conjugate in `verifLang P`. -/
private theorem verif_power_invariance {β : Type*} {P : ℕ → β → Prop}
    {w x y : List (Option β)} {ω : ℕ} (hω : 2 ≤ ω) (hnotall : ∃ b, some b ∈ w) :
    (x ++ listPow w ω ++ y ∈ verifLang P ↔ x ++ listPow w (ω + 1) ++ y ∈ verifLang P) ∧
    (x ++ listPow w ω ++ y ∈ verifLang P →
      ∃ (k₁ k₂ : ℕ) (b₁ : β) (mid : List (Option β)),
        w = List.replicate k₁ none ++ [some b₁] ++ mid ++ List.replicate k₂ none ∧
        List.replicate (k₂ + k₁) none ++ [some b₁] ++ mid ∈ verifLang P) := by
  have hsplit_some : ∀ {u v : List (Option β)} (b : β),
      VerifMem P (u ++ [some b] ++ v) ↔ VerifMem P (u ++ [some b]) ∧ VerifMem P v := by
    intro u v b
    constructor
    · intro h
      generalize heq : u ++ [some b] ++ v = full at h
      induction h generalizing u with
      | nil => simp at heq
      | @cons k c rest hPkc hrest ih =>
        by_cases hlt : u.length < k
        · have hget := congrArg (fun l : List (Option β) => l[u.length]?) heq
          have hL : (u ++ [some b] ++ v)[u.length]? = some (some b) := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.singleton_append, List.getElem?_cons_zero]
          have hR : (List.replicate k none ++ [some c] ++ rest)[u.length]? = some none := by
            rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
              List.getElem?_replicate]
            simp only [hlt, ↓reduceIte]
          rw [hL, hR] at hget
          cases hget
        · by_cases heql : u.length = k
          · have hu_rep : u = List.replicate k none := by
              have h1 := congrArg (List.take k) heq
              rw [List.append_assoc, List.take_left' (by simp [heql]), List.append_assoc,
                List.take_left' (by simp)] at h1
              exact h1
            subst hu_rep
            simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
              List.nil_append, List.cons.injEq, Option.some.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ⟨by simpa using VerifMem.cons k b hPkc VerifMem.nil, hrest⟩
          · have hgt : k < u.length := by omega
            have hu_sp : u = List.replicate k none ++ [some c] ++ u.drop (k + 1) := by
              have h1 := congrArg (List.take (k + 1)) heq
              have hL : (u ++ [some b] ++ v).take (k + 1) = u.take (k + 1) := by
                rw [List.append_assoc, List.take_append_of_le_length (by omega)]
              have hR : (List.replicate k none ++ [some c] ++ rest).take (k + 1) =
                  List.replicate k none ++ [some c] := by
                rw [List.take_left' (by simp)]
              rw [hL, hR] at h1
              conv_lhs => rw [← List.take_append_drop (k + 1) u, h1]
            have hrest_eq : u.drop (k + 1) ++ [some b] ++ v = rest := by
              rw [hu_sp] at heq
              simp only [List.append_assoc] at heq
              have h1 := List.append_cancel_left heq
              simpa [List.append_assoc] using List.append_cancel_left h1
            obtain ⟨h1, h2⟩ := ih hrest_eq
            exact ⟨by rw [hu_sp]; simpa [List.append_assoc] using VerifMem.cons k c hPkc h1, h2⟩
    · rintro ⟨hu, hv⟩; exact hu.append hv
  have hdecomp : ∃ (k₁ k₂ : ℕ) (b₁ : β) (mid : List (Option β)),
      w = List.replicate k₁ none ++ [some b₁] ++ mid ++ List.replicate k₂ none ∧
      (mid = [] ∨ ∃ mid' b₂, mid = mid' ++ [some b₂]) := by
    have hfirst : ∃ (k₁ : ℕ) (b₁ : β) (r : List (Option β)),
        w = List.replicate k₁ none ++ [some b₁] ++ r := by
      clear hω hsplit_some
      induction w with
      | nil => obtain ⟨_, h⟩ := hnotall; cases h
      | cons a t ih =>
        cases a with
        | some b => exact ⟨0, b, t, rfl⟩
        | none =>
          obtain ⟨b, hb⟩ := hnotall
          rcases List.mem_cons.mp hb with h | hbt
          · cases h
          · obtain ⟨k₁, b₁, r, rfl⟩ := ih ⟨b, hbt⟩
            exact ⟨k₁ + 1, b₁, r, by simp [List.replicate_succ]⟩
    obtain ⟨k₁, b₁, r, rfl⟩ := hfirst
    have hlast : ∀ l : List (Option β), ∃ (mid : List (Option β)) (k₂ : ℕ),
        l = mid ++ List.replicate k₂ none ∧
        (mid = [] ∨ ∃ mid' b₂, mid = mid' ++ [some b₂]) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨[], 0, rfl, Or.inl rfl⟩
      | append_singleton l a ih =>
        cases a with
        | some b => exact ⟨l ++ [some b], 0, by simp, Or.inr ⟨l, b, rfl⟩⟩
        | none =>
          obtain ⟨mid, k₂, rfl, hmid⟩ := ih
          exact ⟨mid, k₂ + 1, by simp [List.replicate_succ', List.append_assoc], hmid⟩
    obtain ⟨mid, k₂, rfl, hmid⟩ := hlast r
    exact ⟨k₁, k₂, b₁, mid, by simp [List.append_assoc], hmid⟩
  obtain ⟨k₁, k₂, b₁, mid, hw_eq, hmid⟩ := hdecomp
  let core : List (Option β) := List.replicate k₁ none ++ [some b₁] ++ mid
  let cyc : List (Option β) := List.replicate (k₂ + k₁) none ++ [some b₁] ++ mid
  have hcore_end : ∃ pref b₂, core = pref ++ [some b₂] := by
    rcases hmid with rfl | ⟨mid', b₂, rfl⟩
    · exact ⟨List.replicate k₁ none, b₁, by simp [core]⟩
    · exact ⟨List.replicate k₁ none ++ [some b₁] ++ mid', b₂, by simp [core, List.append_assoc]⟩
  have hcyc_end : ∃ pref b₂, cyc = pref ++ [some b₂] := by
    rcases hmid with rfl | ⟨mid', b₂, rfl⟩
    · exact ⟨List.replicate (k₂ + k₁) none, b₁, by simp [cyc]⟩
    · exact ⟨List.replicate (k₂ + k₁) none ++ [some b₁] ++ mid', b₂,
        by simp [cyc, List.append_assoc]⟩
  have hpow_w : ∀ n : ℕ, 1 ≤ n →
      listPow w n = core ++ listPow cyc (n - 1) ++ List.replicate k₂ none := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [listPow_one, listPow_zero, core, hw_eq]
      | succ n =>
        rw [listPow_succ', ih (Nat.succ_pos n), show n + 1 - 1 = n by omega,
          show n + 1 + 1 - 1 = n + 1 by omega, listPow_succ' cyc n]
        conv_lhs => rw [hw_eq]
        calc core ++ listPow cyc n ++ List.replicate k₂ none ++
              (List.replicate k₁ none ++ [some b₁] ++ mid ++ List.replicate k₂ none)
            = core ++ listPow cyc n ++
                ((List.replicate k₂ none ++ List.replicate k₁ none) ++ [some b₁] ++ mid) ++
                List.replicate k₂ none := by simp only [List.append_assoc]
          _ = core ++ listPow cyc n ++ cyc ++ List.replicate k₂ none := by
                rw [← List.replicate_add]
          _ = core ++ (listPow cyc n ++ cyc) ++ List.replicate k₂ none := by
                simp only [List.append_assoc]
  have hmem_pow : ∀ n : ℕ, 2 ≤ n →
      (x ++ listPow w n ++ y ∈ verifLang P ↔
        x ++ core ∈ verifLang P ∧ cyc ∈ verifLang P ∧
          List.replicate k₂ none ++ y ∈ verifLang P) := by
    intro n hn
    rw [hpow_w n (by omega)]
    obtain ⟨p1, b1, hp1⟩ := hcore_end
    obtain ⟨p2, b2, hp2⟩ := hcyc_end
    change VerifMem P (x ++ (core ++ listPow cyc (n - 1) ++ List.replicate k₂ none) ++ y) ↔ _
    have hassoc : x ++ (core ++ listPow cyc (n - 1) ++ List.replicate k₂ none) ++ y =
        (x ++ p1) ++ [some b1] ++ (listPow cyc (n - 1) ++ (List.replicate k₂ none ++ y)) := by
      rw [hp1]; simp [List.append_assoc]
    rw [hassoc, hsplit_some, List.append_assoc x p1 [some b1], ← hp1]
    suffices hcyc_pow : ∀ m : ℕ, 1 ≤ m →
        (VerifMem P (listPow cyc m ++ (List.replicate k₂ none ++ y)) ↔
          VerifMem P cyc ∧ VerifMem P (List.replicate k₂ none ++ y)) by
      exact and_congr_right fun _ => hcyc_pow (n - 1) (by omega)
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rw [listPow_one, hp2, hsplit_some, ← hp2]
      | succ m =>
        rw [listPow_succ, List.append_assoc, hp2, hsplit_some, ← hp2, ih (Nat.succ_pos m)]
        tauto
  refine ⟨by rw [hmem_pow ω hω, hmem_pow (ω + 1) (by omega)], fun h => ?_⟩
  rw [hmem_pow ω hω] at h
  exact ⟨k₁, k₂, b₁, mid, hw_eq, h.2.1⟩

private theorem verifMem_eval_horiz {α : Type*} {V : VPAlphabet α} {L : Language α}
    {u : List (EvalHorizAlpha V L)} (hu : VerifMem (horizPadPred V L) u) :
    ∃ w : WellMatchedWord V, w.val.length = u.length ∧
      (syntacticHom V L).toFunR w = evalHorizHom V L (FreeMonoid.ofList u) := by
  induction hu with
  | nil => exact ⟨1, rfl, (map_one _).trans (map_one _).symm⟩
  | cons k s hP _ ih =>
    obtain ⟨w₁, hw₁_len, hw₁_eq⟩ := hP
    obtain ⟨w₂, hw₂_len, hw₂_eq⟩ := ih
    refine ⟨w₁ * w₂, by simp [WellMatchedWord.mul_val, hw₁_len, hw₂_len]; omega, ?_⟩
    rw [(syntacticHom V L).toFunR.map_mul, hw₁_eq, hw₂_eq, FreeMonoid.ofList_append,
      FreeMonoid.ofList_append, map_mul, map_mul, evalHorizHom_replicate_none, one_mul]
    change s.1 * _ = evalHorizHom V L (FreeMonoid.of (some s)) * _
    rw [evalHorizHom_of]

private theorem verifMem_eval_vert {α : Type*} {V : VPAlphabet α} {L : Language α}
    {u : List (EvalVertAlpha V L)} (hu : VerifMem (vertPadPred V L) u) (hne : u ≠ []) :
    ∃ c : Context V, c.left.length = u.length ∧ 0 < c.delta ∧
      (syntacticHom V L).toFunO c = evalVertHom V L (FreeMonoid.ofList u) := by
  induction hu with
  | nil => exact absurd rfl hne
  | @cons k f rest hP _ ih =>
    obtain ⟨c₁, hc₁_len, hc₁_d, hc₁_eq⟩ := hP
    by_cases hr0 : rest = []
    · subst hr0
      refine ⟨c₁, by simp [hc₁_len], hc₁_d, ?_⟩
      rw [List.append_nil, FreeMonoid.ofList_append, map_mul, evalVertHom_replicate_none, one_mul,
        hc₁_eq]
      change f.1 = evalVertHom V L (FreeMonoid.of (some f))
      rw [evalVertHom_of]
    · obtain ⟨c₂, hc₂_len, hc₂_d, hc₂_eq⟩ := ih hr0
      refine ⟨c₁ * c₂, by simp [Context.mul_left, hc₁_len, hc₂_len]; omega,
        by rw [Context.delta_mul]; omega, ?_⟩
      rw [map_mul, hc₁_eq, hc₂_eq, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
        map_mul, map_mul, evalVertHom_replicate_none, one_mul]
      change f.1 * _ = evalVertHom V L (FreeMonoid.of (some f)) * _
      rw [evalVertHom_of]

/-- If a regular language `L` does not have a quasi-aperiodic syntactic morphism, then its
stable length slice `h(α^s)` contains an element `g` with `g^ω ≠ g^(ω+1)`. -/
private theorem exists_non_aperiodic_in_stable_slice {α : Type} {L : Language α}
    (hreg : L.IsRegular) (hnot : ¬ IsQuasiAperiodicMonoidHom L.homSyntacticMonoid)
    {s ω : ℕ} (hspos : 0 < s)
    (hstab : ∀ q : ℕ, 0 < q →
      { m : L.SyntacticMonoid | ∃ w : List α, w.length = q * s ∧
          L.homSyntacticMonoid (FreeMonoid.ofList w) = m } =
      { m : L.SyntacticMonoid | ∃ w : List α, w.length = s ∧
          L.homSyntacticMonoid (FreeMonoid.ofList w) = m })
    (hωpos : 0 < ω) :
    ∃ g : L.SyntacticMonoid,
      (∃ w : List α, w.length = s ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = g) ∧
      g ^ ω ≠ g ^ (ω + 1) := by
  classical
  have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  rw [isQuasiAperiodicMonoidHom_iff] at hnot
  push Not at hnot
  obtain ⟨k, S, hSsub, hSgrp, hnotSub⟩ := hnot
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hnotSub
  let x : LocalGroup hSgrp := ⟨x₀, hx₀⟩
  let y : LocalGroup hSgrp := ⟨y₀, hy₀⟩
  have hxy : x ≠ y := fun h => hxy₀ (congrArg LocalGroup.val h)
  have hex : ∃ z : LocalGroup hSgrp, z ≠ 1 := by
    by_cases hx1 : x = 1
    · exact ⟨y, fun hy1 => hxy (hx1.trans hy1.symm)⟩
    · exact ⟨x, hx1⟩
  obtain ⟨z, hz1⟩ := hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨w₁, hw₁, heq1⟩ := hSsub z.mem
    obtain ⟨w₀, hw₀, heq0⟩ := hSsub (1 : LocalGroup hSgrp).mem
    rw [List.length_eq_zero_iff.mp hw₁] at heq1
    rw [List.length_eq_zero_iff.mp hw₀] at heq0
    exact hz1 (LocalGroup.ext (heq1.symm.trans heq0))
  obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := hSsub (1 : LocalGroup hSgrp).mem
  obtain ⟨w₁, hw₁_len, hw₁_eq⟩ := hSsub z.mem
  have hz_mem_ks : z.val ∈ { m : L.SyntacticMonoid | ∃ w : List α, w.length = k * s ∧
      L.homSyntacticMonoid (FreeMonoid.ofList w) = m } := by
    refine ⟨listPow w₀ (s - 1) ++ w₁, ?_, ?_⟩
    · simp only [List.length_append, listPow_length, hw₀_len, hw₁_len]
      cases s with | zero => omega | succ s' => simp [Nat.mul_succ, Nat.mul_comm]
    · have hlp : ∀ n : ℕ, L.homSyntacticMonoid (FreeMonoid.ofList (listPow w₀ n)) =
          (1 : LocalGroup hSgrp).val ^ n := by
        intro n
        induction n with
        | zero => simp [listPow_zero]
        | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hw₀_eq, ih, pow_succ']
      rw [FreeMonoid.ofList_append, map_mul, hlp, hw₁_eq]
      have hid : ∀ n : ℕ, (1 : LocalGroup hSgrp).val ^ n * z.val = z.val := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_assoc, ih]
          exact congrArg LocalGroup.val (one_mul z)
      exact hid (s - 1)
  rw [hstab k hk_pos] at hz_mem_ks
  refine ⟨z.val, hz_mem_ks, fun heq => hz1 ?_⟩
  have hpow : ∀ n : ℕ, 0 < n → (z ^ n).val = z.val ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ _ (n + 1), pow_succ _ (n + 1)]
        change (z ^ (n + 1)).val * z.val = _
        rw [ih (Nat.succ_pos n)]
  have hz_eq : z ^ ω = z ^ (ω + 1) :=
    LocalGroup.ext (by rw [hpow ω hωpos, hpow (ω + 1) (by omega), heq])
  rw [pow_succ] at hz_eq
  exact mul_left_cancel (hz_eq.symm.trans (mul_one _).symm)

private theorem pow_mul_of_idempotent {M : Type*} [Monoid M] {m : M} {d : ℕ}
    (_hd : 0 < d) (hid : m ^ d * m ^ d = m ^ d) :
    ∀ k : ℕ, 0 < k → m ^ (k * d) = m ^ d := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show (k + 2) * d = (k + 1) * d + d by ring, pow_add, ih (Nat.succ_pos k), hid]

/-! ### Proposition `ptn:Quasi-aperiodicity_eval_languages` -/

/-- **Proposition `ptn:Quasi-aperiodicity_eval_languages`** (`longversion.tex:4070`, horizontal
part): if $(\varphi_L, \psi_L)$ is quasi-aperiodic, then for every $r \in R_L$, the horizontal
evaluation language $\mathcal{E}_{\varphi_L, r}$ is regular with quasi-aperiodic syntactic
morphism. -/
theorem evalHorizLang_quasiAperiodic {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (hLwm : ∀ w ∈ L, WellMatched V w) (hfin : Finite (SyntacticR V L))
    (hqa : IsQuasiAperiodicVPL V L) (r : SyntacticR V L) :
    (evalHorizLang V L r).IsRegular ∧
      IsQuasiAperiodicMonoidHom (evalHorizLang V L r).homSyntacticMonoid := by
  classical
  have hVreg := (evalHorizVerifLang_quasiAperiodic hLwm hfin).1
  have : Finite (evalHorizVerifLang V L).SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid _).mp hVreg
  have hreg : (evalHorizLang V L r).IsRegular := by
    let f : FreeMonoid (EvalHorizAlpha V L) →*
        (evalHorizVerifLang V L).SyntacticMonoid × SyntacticR V L :=
      MonoidHom.prod (evalHorizVerifLang V L).homSyntacticMonoid (evalHorizHom V L)
    let F : Set ((evalHorizVerifLang V L).SyntacticMonoid × SyntacticR V L) :=
      ((evalHorizVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ''
        evalHorizVerifLang V L) ×ˢ {r}
    have heq : (f ∘ FreeMonoid.ofList) ⁻¹' F = evalHorizLang V L r := by
      ext w
      change (w ∈ (evalHorizVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ⁻¹'
        ((evalHorizVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ''
          evalHorizVerifLang V L) ∧ evalHorizHom V L (FreeMonoid.ofList w) = r) ↔
        w ∈ evalHorizVerifLang V L ∧ evalHorizHom V L (FreeMonoid.ofList w) = r
      refine and_congr_left fun _ => ⟨?_, fun hw => ⟨w, hw, rfl⟩⟩
      rintro ⟨y, hy, heq⟩
      have h := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq [] []
      simp only [List.nil_append, List.append_nil] at h
      exact h.mp hy
    rw [← heq]
    exact Language.IsRegular.of_finite_monoid f F
  refine ⟨hreg, ?_⟩
  by_contra hnot
  have : Finite (evalHorizLang V L r).SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid _).mp hreg
  obtain ⟨⟨t, p, ht, hp, hper⟩, _, _⟩ := ext_morphism_stability hLwm hfin
  obtain ⟨s, hspos, hstab⟩ := exists_stability_index (evalHorizLang V L r).homSyntacticMonoid
  obtain ⟨ω₂, hω₂pos, hω₂idem⟩ := exists_idempotent_pow (SyntacticR V L)
  let ω : ℕ := 2 * ω₂
  have hωge2 : 2 ≤ ω := by dsimp only [ω]; omega
  have hωidemR : ∀ m : SyntacticR V L, m ^ ω * m ^ ω = m ^ ω := fun m => by
    have h1 : m ^ ω = m ^ ω₂ := pow_mul_of_idempotent hω₂pos (hω₂idem m) 2 (by omega)
    rw [h1]; exact hω₂idem m
  obtain ⟨g, hg_mem, hg_ne⟩ := exists_non_aperiodic_in_stable_slice hreg hnot hspos hstab
    (ω := ω) (by omega)
  let q : ℕ := (t + 1) * p
  have hqpos : 0 < q := Nat.mul_pos (Nat.succ_pos t) hp
  have hqs_ge : t ≤ q * s := by
    have : 1 ≤ p * s := Nat.mul_pos hp hspos; dsimp only [q]; nlinarith
  have hqs_dvd : p ∣ q * s := ⟨(t + 1) * s, by dsimp only [q]; ring⟩
  have hg_mem' : g ∈ { m | ∃ w, w.length = s ∧
      (evalHorizLang V L r).homSyntacticMonoid (FreeMonoid.ofList w) = m } := hg_mem
  rw [← hstab q hqpos] at hg_mem'
  obtain ⟨w, hw_len, hw_eq⟩ := hg_mem'
  have hpow_h : ∀ n : ℕ, (evalHorizLang V L r).homSyntacticMonoid
      (FreeMonoid.ofList (listPow w n)) = g ^ n := fun n => by
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hw_eq, ih, pow_succ']
  have hPper : ∀ i j, t ≤ i → t ≤ j → i % p = j % p →
      ∀ b, horizPadPred V L i b ↔ horizPadPred V L j b := by
    intro i j hi hj hmod b
    have hEq := hper (i + 1) (j + 1) (by omega) (by omega)
      (by rw [Nat.add_mod, hmod, ← Nat.add_mod])
    have hm : b.1 ∈ { r' : SyntacticR V L | ∃ w' : WellMatchedWord V,
        w'.val.length = i + 1 ∧ (syntacticHom V L).toFunR w' = r' } ↔
      b.1 ∈ { r' : SyntacticR V L | ∃ w' : WellMatchedWord V,
        w'.val.length = j + 1 ∧ (syntacticHom V L).toFunR w' = r' } := by rw [hEq]
    exact hm
  have hnotall : ∃ b, some b ∈ w := by
    by_contra hall
    push Not at hall
    have hwrep : w = List.replicate (q * s) none :=
      List.eq_replicate_iff.mpr ⟨hw_len, fun x hx => by
        cases x with | none => rfl | some b => exact absurd hx (hall b)⟩
    have hcongr : (evalHorizLang V L r).homSyntacticMonoid (FreeMonoid.ofList (listPow w ω)) =
        (evalHorizLang V L r).homSyntacticMonoid (FreeMonoid.ofList (listPow w (ω + 1))) := by
      rw [Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      have hlp_rep : ∀ n : ℕ, listPow w n = List.replicate (n * (q * s)) none := fun n => by
        induction n with
        | zero => simp [listPow_zero]
        | succ n ih =>
          rw [listPow_succ, ih, hwrep, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
      rw [hlp_rep, hlp_rep]
      have hev :
          evalHorizHom V L (FreeMonoid.ofList (x ++ List.replicate (ω * (q * s)) none ++ y)) =
          evalHorizHom V L
            (FreeMonoid.ofList (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y)) := by
        simp only [FreeMonoid.ofList_append, map_mul, evalHorizHom_replicate_none]
      have hmod : (ω * (q * s)) % p = ((ω + 1) * (q * s)) % p := by
        obtain ⟨m, hm⟩ := hqs_dvd
        rw [hm, show ω * (p * m) = p * (ω * m) by ring,
          show (ω + 1) * (p * m) = p * ((ω + 1) * m) by ring,
          Nat.mul_mod_right, Nat.mul_mod_right]
      have hViff := verif_shift_none ht hPper x y (by nlinarith : t ≤ ω * (q * s))
        (by nlinarith : t ≤ (ω + 1) * (q * s)) hmod
      change (VerifMem (horizPadPred V L) (x ++ List.replicate (ω * (q * s)) none ++ y) ∧
          evalHorizHom V L (FreeMonoid.ofList (x ++ List.replicate (ω * (q * s)) none ++ y)) = r) ↔
        (VerifMem (horizPadPred V L) (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y) ∧
          evalHorizHom V L
            (FreeMonoid.ofList (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y)) = r)
      rw [hViff, hev]
    rw [hpow_h, hpow_h] at hcongr
    exact hg_ne hcongr
  rw [← hpow_h ω, ← hpow_h (ω + 1)] at hg_ne
  simp only [ne_eq, Language.homSyntacticMonoid_iff_myhillCongruence] at hg_ne
  change ¬ ∀ x y, x ++ listPow w ω ++ y ∈ evalHorizLang V L r ↔
      x ++ listPow w (ω + 1) ++ y ∈ evalHorizLang V L r at hg_ne
  push Not at hg_ne
  obtain ⟨x, y, hxy_ne⟩ := hg_ne
  obtain ⟨hViff, hcyc_mem⟩ := verif_power_invariance (P := horizPadPred V L) hωge2 hnotall
  have hV_both : x ++ listPow w ω ++ y ∈ evalHorizVerifLang V L := by
    by_cases h1 : x ++ listPow w ω ++ y ∈ evalHorizLang V L r
    · exact h1.1
    · have h2 : x ++ listPow w (ω + 1) ++ y ∈ evalHorizLang V L r := by tauto
      exact hViff.mpr h2.1
  obtain ⟨k₁, k₂, b₁, mid, hw_eq', hcyc⟩ := hcyc_mem hV_both
  let a : SyntacticR V L := evalHorizHom V L (FreeMonoid.ofList w)
  have ha_ne : a ^ ω ≠ a ^ (ω + 1) := by
    intro ha_eq
    have hev_eq : evalHorizHom V L (FreeMonoid.ofList (x ++ listPow w ω ++ y)) =
        evalHorizHom V L (FreeMonoid.ofList (x ++ listPow w (ω + 1) ++ y)) := by
      have hlp : ∀ n : ℕ, evalHorizHom V L (FreeMonoid.ofList (listPow w n)) = a ^ n := fun n => by
        induction n with
        | zero => simp [listPow_zero]
        | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
      simp only [FreeMonoid.ofList_append, map_mul, hlp, ha_eq]
    have hiff : x ++ listPow w ω ++ y ∈ evalHorizLang V L r ↔
        x ++ listPow w (ω + 1) ++ y ∈ evalHorizLang V L r := by
      change (x ++ listPow w ω ++ y ∈ verifLang (horizPadPred V L) ∧
          evalHorizHom V L (FreeMonoid.ofList (x ++ listPow w ω ++ y)) = r) ↔
        (x ++ listPow w (ω + 1) ++ y ∈ verifLang (horizPadPred V L) ∧
          evalHorizHom V L (FreeMonoid.ofList (x ++ listPow w (ω + 1) ++ y)) = r)
      rw [hViff, hev_eq]
    rcases hxy_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  let cyc : List (EvalHorizAlpha V L) := List.replicate (k₂ + k₁) none ++ [some b₁] ++ mid
  have hcyc_len : cyc.length = q * s := by
    have := congrArg List.length hw_eq'
    simp only [List.length_append, List.length_replicate, List.length_singleton, hw_len] at this
    simp only [cyc, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hcyc_ev : evalHorizHom V L (FreeMonoid.ofList cyc) = a := by
    dsimp only [a, cyc]
    conv_rhs => rw [hw_eq']
    simp only [FreeMonoid.ofList_append, map_mul, evalHorizHom_replicate_none, one_mul, mul_one]
  have hcyc_pow_ev : ∀ n : ℕ, evalHorizHom V L (FreeMonoid.ofList (listPow cyc n)) = a ^ n := by
    intro n
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih =>
      rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hcyc_ev, ih, pow_succ']
  have ha_pow_slice : ∀ i : ℕ, 0 < i →
      ∃ u : WellMatchedWord V, u.val.length = q * s ∧ (syntacticHom V L).toFunR u = a ^ i := by
    intro i hi
    have hvm_i : VerifMem (horizPadPred V L) (listPow cyc i) := by
      induction i with
      | zero => omega
      | succ i ih =>
        cases i with
        | zero => rw [listPow_one]; exact hcyc
        | succ i => rw [listPow_succ]; exact hcyc.append (ih (Nat.succ_pos i))
    obtain ⟨u, hu_len, hu_eq⟩ := verifMem_eval_horiz hvm_i
    rw [hcyc_pow_ev i] at hu_eq
    rw [listPow_length, hcyc_len] at hu_len
    have hEq := hper (i * (q * s)) (q * s) (by nlinarith) hqs_ge (by
      obtain ⟨m, hm⟩ := hqs_dvd
      rw [hm, show i * (p * m) = p * (i * m) by ring, Nat.mul_mod_right, Nat.mul_mod_right])
    have hm : a ^ i ∈ { r' : SyntacticR V L | ∃ u' : WellMatchedWord V,
        u'.val.length = i * (q * s) ∧ (syntacticHom V L).toFunR u' = r' } := ⟨u, hu_len, hu_eq⟩
    rw [hEq] at hm
    exact hm
  let G : Set (syntacticExtAlgebra V L).O :=
    { e | ∃ j : ℕ, (syntacticExtAlgebra V L).leftMulElem (a ^ (ω + j)) = e }
  have hG_sub : G ⊆ (syntacticHom V L).toFunO '' contextOfLengths V (q * s) 0 := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu_len, hu_eq⟩ := ha_pow_slice (ω + j) (by omega)
    refine ⟨Context.ofLeft u, ⟨hu_len, rfl⟩, ?_⟩
    rw [(syntacticHom V L).map_leftMul, hu_eq]
  have hG_grp : IsGroupSubset G := by
    let E := syntacticExtAlgebra V L
    refine ⟨E.leftMulElem (a ^ ω), ⟨0, by simp [E]⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      exact ⟨ω + j₁ + j₂, by rw [← E.leftMulElem_mul, ← pow_add]; congr 2; omega⟩
    · rintro _ ⟨j, rfl⟩
      constructor
      · rw [← E.leftMulElem_mul, ← pow_add, show ω + (ω + j) = (ω + ω) + j by omega,
          pow_add, pow_add, hωidemR a, ← pow_add]
      · rw [← E.leftMulElem_mul, ← pow_add, show ω + j + ω = (ω + ω) + j by omega,
          pow_add, pow_add, hωidemR a, ← pow_add]
    · rintro _ ⟨j, rfl⟩
      let b := (j + 1) * ω - j
      have hj_le : j ≤ (j + 1) * ω := by nlinarith
      have h3 : (j + 3) * ω = ω + (ω + (j + 1) * ω) := by ring
      refine ⟨E.leftMulElem (a ^ (ω + b)), ⟨b, rfl⟩, ?_, ?_⟩
      · rw [← E.leftMulElem_mul, ← pow_add, show ω + j + (ω + b) = (j + 3) * ω by dsimp [b]; omega]
        congr 1; exact pow_mul_of_idempotent (by omega) (hωidemR a) (j + 3) (by omega)
      · rw [← E.leftMulElem_mul, ← pow_add, show ω + b + (ω + j) = (j + 3) * ω by dsimp [b]; omega]
        congr 1; exact pow_mul_of_idempotent (by omega) (hωidemR a) (j + 3) (by omega)
  have htriv := hqa (q * s) 0 G hG_sub hG_grp
  have hEq : (syntacticExtAlgebra V L).leftMulElem (a ^ ω) =
      (syntacticExtAlgebra V L).leftMulElem (a ^ (ω + 1)) := htriv ⟨0, by simp⟩ ⟨1, rfl⟩
  have h1 := congrFun (congrArg Subtype.val hEq) (1 : SyntacticR V L)
  simp only [ExtAlgebra.leftMulElem_apply, mul_one] at h1
  exact ha_ne h1

/-- **Proposition `ptn:Quasi-aperiodicity_eval_languages`** (`longversion.tex:4070`, vertical part):
if $(\varphi_L, \psi_L)$ is quasi-aperiodic, and for every $\varphi_L(L)$-reachable idempotent
$f \in O_L$ with $e \le_{\mathcal{J}} f$ (i.e., $e = g \circ f \circ h$) the preimage context
relation $\psi_L^{-1}(f)$ is length-synchronous, then $\mathcal{E}_{\psi_L, e}$ is regular with
quasi-aperiodic syntactic morphism. -/
theorem evalVertLang_quasiAperiodic {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (hLwm : ∀ w ∈ L, WellMatched V w) (hfin : Finite (SyntacticR V L))
    (hqa : IsQuasiAperiodicVPL V L) (e : (syntacticExtAlgebra V L).O)
    (hJls : ∀ f : (syntacticExtAlgebra V L).O,
      IsReachableO (syntacticExtAlgebra V L)
        ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) f →
      f * f = f → (∃ g h : (syntacticExtAlgebra V L).O, e = g * f * h) →
      IsLengthSynchronousSet (preimageCtx (syntacticHom V L) f)) :
    (evalVertLang V L e).IsRegular ∧
      IsQuasiAperiodicMonoidHom (evalVertLang V L e).homSyntacticMonoid := by
  classical
  have hfinEnd : Finite (Function.End (SyntacticR V L)) :=
    inferInstanceAs (Finite (SyntacticR V L → SyntacticR V L))
  have : Finite (syntacticExtAlgebra V L).O := Subtype.finite
  have hVreg := (evalVertVerifLang_quasiAperiodic hLwm hfin).1
  have : Finite (evalVertVerifLang V L).SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid _).mp hVreg
  have hreg : (evalVertLang V L e).IsRegular := by
    let f : FreeMonoid (EvalVertAlpha V L) →*
        (evalVertVerifLang V L).SyntacticMonoid × (syntacticExtAlgebra V L).O :=
      MonoidHom.prod (evalVertVerifLang V L).homSyntacticMonoid (evalVertHom V L)
    let F : Set ((evalVertVerifLang V L).SyntacticMonoid × (syntacticExtAlgebra V L).O) :=
      ((evalVertVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ''
        evalVertVerifLang V L) ×ˢ {e}
    have heq : (f ∘ FreeMonoid.ofList) ⁻¹' F = evalVertLang V L e := by
      ext w
      change (w ∈ (evalVertVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ⁻¹'
        ((evalVertVerifLang V L).homSyntacticMonoid ∘ FreeMonoid.ofList ''
          evalVertVerifLang V L) ∧ evalVertHom V L (FreeMonoid.ofList w) = e) ↔
        w ∈ evalVertVerifLang V L ∧ evalVertHom V L (FreeMonoid.ofList w) = e
      refine and_congr_left fun _ => ⟨?_, fun hw => ⟨w, hw, rfl⟩⟩
      rintro ⟨y, hy, heq⟩
      have h := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq [] []
      simp only [List.nil_append, List.append_nil] at h
      exact h.mp hy
    rw [← heq]
    exact Language.IsRegular.of_finite_monoid f F
  refine ⟨hreg, ?_⟩
  by_contra hnot
  have : Finite (evalVertLang V L e).SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid _).mp hreg
  obtain ⟨_, ⟨t, p, ht, hp, hper⟩, _⟩ := ext_morphism_stability hLwm hfin
  obtain ⟨s, hspos, hstab⟩ := exists_stability_index (evalVertLang V L e).homSyntacticMonoid
  obtain ⟨ω₂, hω₂pos, hω₂idem⟩ := exists_idempotent_pow (syntacticExtAlgebra V L).O
  let ω : ℕ := 2 * ω₂
  have hωge2 : 2 ≤ ω := by dsimp only [ω]; omega
  have hωidemO : ∀ m : (syntacticExtAlgebra V L).O, m ^ ω * m ^ ω = m ^ ω := fun m => by
    have h1 : m ^ ω = m ^ ω₂ := pow_mul_of_idempotent hω₂pos (hω₂idem m) 2 (by omega)
    rw [h1]; exact hω₂idem m
  obtain ⟨g, hg_mem, hg_ne⟩ := exists_non_aperiodic_in_stable_slice hreg hnot hspos hstab
    (ω := ω) (by omega)
  let q : ℕ := (t + 1) * p
  have hqpos : 0 < q := Nat.mul_pos (Nat.succ_pos t) hp
  have hqs_ge : t ≤ q * s := by
    have : 1 ≤ p * s := Nat.mul_pos hp hspos; dsimp only [q]; nlinarith
  have hqs_dvd : p ∣ q * s := ⟨(t + 1) * s, by dsimp only [q]; ring⟩
  have hg_mem' : g ∈ { m | ∃ w, w.length = s ∧
      (evalVertLang V L e).homSyntacticMonoid (FreeMonoid.ofList w) = m } := hg_mem
  rw [← hstab q hqpos] at hg_mem'
  obtain ⟨w, hw_len, hw_eq⟩ := hg_mem'
  have hpow_h : ∀ n : ℕ, (evalVertLang V L e).homSyntacticMonoid
      (FreeMonoid.ofList (listPow w n)) = g ^ n := fun n => by
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hw_eq, ih, pow_succ']
  have hPper : ∀ i j, t ≤ i → t ≤ j → i % p = j % p →
      ∀ b, vertPadPred V L i b ↔ vertPadPred V L j b := by
    intro i j hi hj hmod b
    have hEq := hper (i + 1) (j + 1) (by omega) (by omega)
      (by rw [Nat.add_mod, hmod, ← Nat.add_mod])
    have hm : b.1 ∈ { f' : (syntacticExtAlgebra V L).O | ∃ c' : Context V,
        c'.left.length = i + 1 ∧ 0 < c'.delta ∧ (syntacticHom V L).toFunO c' = f' } ↔
      b.1 ∈ { f' : (syntacticExtAlgebra V L).O | ∃ c' : Context V,
        c'.left.length = j + 1 ∧ 0 < c'.delta ∧ (syntacticHom V L).toFunO c' = f' } := by rw [hEq]
    exact hm
  have hnotall : ∃ b, some b ∈ w := by
    by_contra hall
    push Not at hall
    have hwrep : w = List.replicate (q * s) none :=
      List.eq_replicate_iff.mpr ⟨hw_len, fun x hx => by
        cases x with | none => rfl | some b => exact absurd hx (hall b)⟩
    have hcongr : (evalVertLang V L e).homSyntacticMonoid (FreeMonoid.ofList (listPow w ω)) =
        (evalVertLang V L e).homSyntacticMonoid (FreeMonoid.ofList (listPow w (ω + 1))) := by
      rw [Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      have hlp_rep : ∀ n : ℕ, listPow w n = List.replicate (n * (q * s)) none := fun n => by
        induction n with
        | zero => simp [listPow_zero]
        | succ n ih =>
          rw [listPow_succ, ih, hwrep, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
      rw [hlp_rep, hlp_rep]
      have hev :
          evalVertHom V L (FreeMonoid.ofList (x ++ List.replicate (ω * (q * s)) none ++ y)) =
          evalVertHom V L
            (FreeMonoid.ofList (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y)) := by
        simp only [FreeMonoid.ofList_append, map_mul, evalVertHom_replicate_none]
      have hmod : (ω * (q * s)) % p = ((ω + 1) * (q * s)) % p := by
        obtain ⟨m, hm⟩ := hqs_dvd
        rw [hm, show ω * (p * m) = p * (ω * m) by ring,
          show (ω + 1) * (p * m) = p * ((ω + 1) * m) by ring,
          Nat.mul_mod_right, Nat.mul_mod_right]
      have hViff := verif_shift_none ht hPper x y (by nlinarith : t ≤ ω * (q * s))
        (by nlinarith : t ≤ (ω + 1) * (q * s)) hmod
      change (VerifMem (vertPadPred V L) (x ++ List.replicate (ω * (q * s)) none ++ y) ∧
          evalVertHom V L (FreeMonoid.ofList (x ++ List.replicate (ω * (q * s)) none ++ y)) = e) ↔
        (VerifMem (vertPadPred V L) (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y) ∧
          evalVertHom V L
            (FreeMonoid.ofList (x ++ List.replicate ((ω + 1) * (q * s)) none ++ y)) = e)
      rw [hViff, hev]
    rw [hpow_h, hpow_h] at hcongr
    exact hg_ne hcongr
  rw [← hpow_h ω, ← hpow_h (ω + 1)] at hg_ne
  simp only [ne_eq, Language.homSyntacticMonoid_iff_myhillCongruence] at hg_ne
  change ¬ ∀ x y, x ++ listPow w ω ++ y ∈ evalVertLang V L e ↔
      x ++ listPow w (ω + 1) ++ y ∈ evalVertLang V L e at hg_ne
  push Not at hg_ne
  obtain ⟨x, y, hxy_ne⟩ := hg_ne
  obtain ⟨hViff, hcyc_mem⟩ := verif_power_invariance (P := vertPadPred V L) hωge2 hnotall
  have hV_both : x ++ listPow w ω ++ y ∈ evalVertVerifLang V L := by
    by_cases h1 : x ++ listPow w ω ++ y ∈ evalVertLang V L e
    · exact h1.1
    · have h2 : x ++ listPow w (ω + 1) ++ y ∈ evalVertLang V L e := by tauto
      exact hViff.mpr h2.1
  obtain ⟨k₁, k₂, b₁, mid, hw_eq', hcyc⟩ := hcyc_mem hV_both
  let a : (syntacticExtAlgebra V L).O := evalVertHom V L (FreeMonoid.ofList w)
  have hlp_ev : ∀ n : ℕ, evalVertHom V L (FreeMonoid.ofList (listPow w n)) = a ^ n := fun n => by
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
  have ha_ne : a ^ ω ≠ a ^ (ω + 1) := by
    intro ha_eq
    have hiff : x ++ listPow w ω ++ y ∈ evalVertLang V L e ↔
        x ++ listPow w (ω + 1) ++ y ∈ evalVertLang V L e := by
      change (x ++ listPow w ω ++ y ∈ verifLang (vertPadPred V L) ∧
          evalVertHom V L (FreeMonoid.ofList (x ++ listPow w ω ++ y)) = e) ↔
        (x ++ listPow w (ω + 1) ++ y ∈ verifLang (vertPadPred V L) ∧
          evalVertHom V L (FreeMonoid.ofList (x ++ listPow w (ω + 1) ++ y)) = e)
      simp only [FreeMonoid.ofList_append, map_mul, hlp_ev, ha_eq, hViff]
    rcases hxy_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  have he_J : ∃ g' h' : (syntacticExtAlgebra V L).O, e = g' * (a ^ ω) * h' := by
    by_cases h1 : x ++ listPow w ω ++ y ∈ evalVertLang V L e
    · refine ⟨evalVertHom V L (FreeMonoid.ofList x), evalVertHom V L (FreeMonoid.ofList y), ?_⟩
      have h2 : evalVertHom V L (FreeMonoid.ofList (x ++ listPow w ω ++ y)) = e := h1.2
      simp only [FreeMonoid.ofList_append, map_mul, hlp_ev] at h2
      exact h2.symm
    · have h2 : x ++ listPow w (ω + 1) ++ y ∈ evalVertLang V L e := by tauto
      have h3 : evalVertHom V L (FreeMonoid.ofList (x ++ listPow w (ω + 1) ++ y)) = e := h2.2
      simp only [FreeMonoid.ofList_append, map_mul, hlp_ev, pow_succ] at h3
      exact ⟨evalVertHom V L (FreeMonoid.ofList x), a * evalVertHom V L (FreeMonoid.ofList y),
        by rw [← h3]; simp only [mul_assoc]⟩
  have hreach : IsReachableO (syntacticExtAlgebra V L)
      ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) (a ^ ω) := by
    by_contra hnr
    obtain ⟨c₀, hc₀⟩ := (syntacticHom_surjective V L).2 (a ^ ω)
    obtain ⟨c₁, hc₁⟩ := (syntacticHom_surjective V L).2 a
    have hEq : (syntacticHom V L).toFunO c₀ = (syntacticHom V L).toFunO (c₀ * c₁) := by
      rw [← contextEquiv_iff_syntacticHom_eq]
      intro χ z
      have hnotL : ∀ (c : Context V) (z' : WellMatchedWord V),
          (syntacticHom V L).toFunO c = a ^ ω →
          ∀ χ' : Context V, (χ'.apply (c.apply z')).val ∉ L := by
        intro c z' hce χ' hL
        apply hnr
        refine ⟨(syntacticHom V L).toFunR z', (syntacticHom V L).toFunO χ',
          χ'.apply (c.apply z'), hL, ?_⟩
        rw [← (syntacticHom V L).map_apply, ← (syntacticHom V L).map_apply, hce]
      have hnot1 : ((χ * c₀).apply z).val ∉ L := by
        rw [Context.mul_apply]; exact hnotL c₀ z hc₀ χ
      have hnot2 : ((χ * (c₀ * c₁)).apply z).val ∉ L := by
        rw [Context.mul_apply, Context.mul_apply]; exact hnotL c₀ (c₁.apply z) hc₀ χ
      exact iff_of_false hnot1 hnot2
    rw [map_mul, hc₀, hc₁, ← pow_succ] at hEq
    exact ha_ne hEq
  have hls := hJls (a ^ ω) hreach (hωidemO a) he_J
  let cyc : List (EvalVertAlpha V L) := List.replicate (k₂ + k₁) none ++ [some b₁] ++ mid
  have hcyc_len : cyc.length = q * s := by
    have := congrArg List.length hw_eq'
    simp only [List.length_append, List.length_replicate, List.length_singleton, hw_len] at this
    simp only [cyc, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hcyc_ne : cyc ≠ [] := by intro h; simp [cyc] at h
  have hcyc_ev : evalVertHom V L (FreeMonoid.ofList cyc) = a := by
    dsimp only [a, cyc]
    conv_rhs => rw [hw_eq']
    simp only [FreeMonoid.ofList_append, map_mul, evalVertHom_replicate_none, one_mul, mul_one]
  have hcyc_pow_ev : ∀ n : ℕ, evalVertHom V L (FreeMonoid.ofList (listPow cyc n)) = a ^ n := by
    intro n
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih =>
      rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hcyc_ev, ih, pow_succ']
  have ha_pow_slice : ∀ i : ℕ, 0 < i →
      ∃ c : Context V, c.left.length = q * s ∧ 0 < c.delta ∧
        (syntacticHom V L).toFunO c = a ^ i := by
    intro i hi
    have hvm_i : VerifMem (vertPadPred V L) (listPow cyc i) := by
      induction i with
      | zero => omega
      | succ i ih =>
        cases i with
        | zero => rw [listPow_one]; exact hcyc
        | succ i => rw [listPow_succ]; exact hcyc.append (ih (Nat.succ_pos i))
    have hne_i : listPow cyc i ≠ [] := by
      cases i with
      | zero => omega
      | succ i => rw [listPow_succ]; intro h; exact hcyc_ne (List.append_eq_nil_iff.mp h).1
    obtain ⟨c, hc_len, hc_d, hc_eq⟩ := verifMem_eval_vert hvm_i hne_i
    rw [hcyc_pow_ev i] at hc_eq
    rw [listPow_length, hcyc_len] at hc_len
    have hEq := hper (i * (q * s)) (q * s) (by nlinarith) hqs_ge (by
      obtain ⟨m, hm⟩ := hqs_dvd
      rw [hm, show i * (p * m) = p * (i * m) by ring, Nat.mul_mod_right, Nat.mul_mod_right])
    have hm : a ^ i ∈ { f' : (syntacticExtAlgebra V L).O | ∃ c' : Context V,
        c'.left.length = i * (q * s) ∧ 0 < c'.delta ∧ (syntacticHom V L).toFunO c' = f' } :=
      ⟨c, hc_len, hc_d, hc_eq⟩
    rw [hEq] at hm
    exact hm
  obtain ⟨c₁, hc₁_l, hc₁_d, hc₁_eq⟩ := ha_pow_slice 1 (by omega)
  let l₀ : ℕ := c₁.right.length
  have ha_pow_both : ∀ i : ℕ, 0 < i →
      ∃ c : Context V, c.left.length = q * s ∧ c.right.length = l₀ ∧
        (syntacticHom V L).toFunO c = a ^ i := by
    intro i hi
    obtain ⟨cᵢ, hci_l, hci_d, hci_eq⟩ := ha_pow_slice i hi
    have h1_mem : c₁ ^ ω ∈ preimageCtx (syntacticHom V L) (a ^ ω) := by
      change (syntacticHom V L).toFunO (c₁ ^ ω) = a ^ ω
      rw [map_pow, hc₁_eq, pow_one]
    have hi_mem : cᵢ ^ ω ∈ preimageCtx (syntacticHom V L) (a ^ ω) := by
      change (syntacticHom V L).toFunO (cᵢ ^ ω) = a ^ ω
      rw [map_pow, hci_eq, ← pow_mul]
      exact pow_mul_of_idempotent (by omega) (hωidemO a) i hi
    have hd1 : 0 < (c₁ ^ ω).delta := by rw [context_pow_delta]; nlinarith
    have hdi : 0 < (cᵢ ^ ω).delta := by rw [context_pow_delta]; nlinarith
    have hcross := hls (c₁ ^ ω) h1_mem (cᵢ ^ ω) hi_mem hd1 hdi
    simp only [context_pow_left, context_pow_right, listPow_length, hc₁_l, hci_l] at hcross
    have hqs_pos : 0 < ω * (q * s) := Nat.mul_pos (by omega) (Nat.mul_pos hqpos hspos)
    have hr_eq : ω * cᵢ.right.length = ω * c₁.right.length := by
      have : ω * (q * s) * (ω * cᵢ.right.length) = ω * (q * s) * (ω * c₁.right.length) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hqs_pos this
    have hr_eq' : cᵢ.right.length = l₀ := Nat.eq_of_mul_eq_mul_left (by omega) hr_eq
    exact ⟨cᵢ, hci_l, hr_eq', hci_eq⟩
  let G : Set (syntacticExtAlgebra V L).O := { x | ∃ j : ℕ, a ^ (ω + j) = x }
  have hG_sub : G ⊆ (syntacticHom V L).toFunO '' contextOfLengths V (q * s) l₀ := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hcl, hcr, hce⟩ := ha_pow_both (ω + j) (by omega)
    exact ⟨c, ⟨hcl, hcr⟩, hce⟩
  have hG_grp : IsGroupSubset G := by
    refine ⟨a ^ ω, ⟨0, by simp⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      exact ⟨ω + j₁ + j₂, by rw [← pow_add]; congr 1; omega⟩
    · rintro _ ⟨j, rfl⟩
      constructor
      · rw [← pow_add, show ω + (ω + j) = (ω + ω) + j by omega, pow_add, pow_add, hωidemO a,
          ← pow_add]
      · rw [← pow_add, show ω + j + ω = (ω + ω) + j by omega, pow_add, pow_add, hωidemO a,
          ← pow_add]
    · rintro _ ⟨j, rfl⟩
      let b := (j + 1) * ω - j
      have hj_le : j ≤ (j + 1) * ω := by nlinarith
      have h3 : (j + 3) * ω = ω + (ω + (j + 1) * ω) := by ring
      refine ⟨a ^ (ω + b), ⟨b, rfl⟩, ?_, ?_⟩
      · rw [← pow_add, show ω + j + (ω + b) = (j + 3) * ω by dsimp [b]; omega]
        exact pow_mul_of_idempotent (by omega) (hωidemO a) (j + 3) (by omega)
      · rw [← pow_add, show ω + b + (ω + j) = (j + 3) * ω by dsimp [b]; omega]
        exact pow_mul_of_idempotent (by omega) (hωidemO a) (j + 3) (by omega)
  have htriv := hqa (q * s) l₀ G hG_sub hG_grp
  exact ha_ne (htriv ⟨0, by simp⟩ ⟨1, rfl⟩)

end Papers.arxiv_2302_13116
