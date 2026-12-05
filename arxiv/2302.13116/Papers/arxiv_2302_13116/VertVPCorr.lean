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


public import Papers.arxiv_2302_13116.Synchronicity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correspondence with Vertically Visibly Pushdown Grammars

This module formalizes Proposition `prop correspondence` (Section 4.2) of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`): a vertically visibly pushdown grammar is (weakly) length-synchronous if and
only if the visibly pushdown language it generates is (weakly) length-synchronous.

## Main results

* `vertVPGrammar_lengthSynchronous_iff`: length-synchronous correspondence
* `vertVPGrammar_weaklyLengthSynchronous_iff`: weakly length-synchronous correspondence
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Proposition `prop correspondence`: Vertically Visibly Pushdown Grammars -/

/-- Closing the start nonterminal via $S \to \varepsilon$ turns any context in `G.contexts` into a
word in `G.language`. -/
private theorem vertVPGrammar_mem_language_of_mem_contexts {α : Type*} {V : VPAlphabet α}
    (G : VertVPGrammar V) {c : Context V} (hc : c ∈ G.contexts) :
    c.left ++ c.right ∈ G.language := by
  have hstep : G.cfg.Produces
      (c.left.map Symbol.terminal ++ [Symbol.nonterminal G.cfg.initial] ++
        c.right.map Symbol.terminal)
      ((c.left ++ c.right).map Symbol.terminal) := by
    refine ⟨⟨G.cfg.initial, []⟩, G.initial_eps, ?_⟩
    rw [ContextFreeRule.rewrites_iff]
    exact ⟨c.left.map Symbol.terminal, c.right.map Symbol.terminal, rfl, by simp [List.map_append]⟩
  exact hc.trans (Relation.ReflTransGen.single hstep)

/-- Every non-empty derivation in a `VertVPGrammar` yielding a terminal word factors through
`S ⇒* X S Y` for some `(X, Y) ∈ G.contexts` with `X` return-free and `Y` call-free. -/
private theorem vertVPGrammar_mem_language_iff_contexts {α : Type*} {V : VPAlphabet α}
    (G : VertVPGrammar V) (w : List α) :
    w ∈ G.language ↔
      ∃ c ∈ G.contexts, c.left ++ c.right = w ∧
        (∀ a ∈ c.left, ¬ V.IsRet a) ∧ (∀ b ∈ c.right, ¬ V.IsCall b) := by
  constructor
  · intro hw
    -- Prove by induction on the derivation `G.cfg.Derives [nonterminal S] (w.map terminal)`:
    -- inspect the last step!
    have hstep : ∀ (s : List (Symbol α G.cfg.NT)),
        G.cfg.Derives [Symbol.nonterminal G.cfg.initial] s →
        s = w.map Symbol.terminal →
        ∃ (u v : List α), u ++ v = w ∧ WellMatched V (u ++ v) ∧
          (∀ a ∈ u, ¬ V.IsRet a) ∧ (∀ b ∈ v, ¬ V.IsCall b) ∧
          G.cfg.Derives [Symbol.nonterminal G.cfg.initial]
            (u.map Symbol.terminal ++ [Symbol.nonterminal G.cfg.initial] ++
              v.map Symbol.terminal) := by
      intro s hder
      induction hder with
      | refl =>
        intro h
        have hmem : Symbol.nonterminal G.cfg.initial ∈ w.map Symbol.terminal := by
          rw [← h]; simp
        simp at hmem
      | @tail b c hdb hbc _ =>
        intro hcw
        obtain ⟨r, hr, hrw⟩ := hbc
        rw [ContextFreeRule.rewrites_iff] at hrw
        obtain ⟨p, q, hbpq, hcq⟩ := hrw
        rcases G.derives_invariant hdb with ⟨w', hw', _⟩ | ⟨u, v, T', huv, hwm, hu, hv⟩
        · exfalso
          have hmem : Symbol.nonterminal r.input ∈ w'.map Symbol.terminal := by
            rw [← hw', hbpq]; simp
          simp at hmem
        · -- `b = p ++ [r.input] ++ q = u.map terminal ++ [T'] ++ v.map terminal`
          have hsplit : p = u.map Symbol.terminal ∧ r.input = T' ∧ q = v.map Symbol.terminal := by
            have heq := hbpq.symm.trans huv
            have hlen_p : p.length = (u.map (@Symbol.terminal α G.cfg.NT)).length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hget := congrArg (fun l => l[p.length]?) heq
                rw [List.append_assoc, List.getElem?_append_right le_rfl,
                  List.append_assoc, List.getElem?_append_left hlt] at hget
                simp only [Nat.sub_self] at hget
                have hmem : Symbol.nonterminal r.input ∈ u.map Symbol.terminal :=
                  List.mem_of_getElem? hget.symm
                simp at hmem
              · have hget :=
                  congrArg (fun l => l[(u.map (@Symbol.terminal α G.cfg.NT)).length]?) heq
                rw [List.append_assoc, List.getElem?_append_left hgt,
                  List.append_assoc, List.getElem?_append_right le_rfl] at hget
                simp only [Nat.sub_self] at hget
                have hmem : Symbol.nonterminal T' ∈ p := List.mem_of_getElem? hget
                -- Wait: `p` has no nonterminals? We get `T' ∈ p` and since `r.output` is in `c`...
                -- Actually `b` has only ONE nonterminal, so `p` is a prefix of `u.map terminal`?
                -- Wait: `u.map terminal` is a prefix of `p`, so `T' ∈ u.map terminal`? No!
                -- Look at `hget`: `p[(u.map terminal).length]? = some (nonterminal T')`!
                -- Since `p` appears in `c = p ++ r.output ++ q = w.map terminal`,
                -- EVERY element of `p` is a terminal! Contradiction!
                have hmem_c : Symbol.nonterminal T' ∈ w.map Symbol.terminal := by
                  rw [← hcw, hcq]; simp [hmem]
                simp at hmem_c
            rw [List.append_assoc, List.append_assoc] at heq
            have ⟨hp, hrest⟩ := List.append_inj heq hlen_p
            have ⟨hT, hq⟩ := List.cons.inj hrest
            exact ⟨hp, Symbol.nonterminal.inj hT, hq⟩
          obtain ⟨rfl, rfl, rfl⟩ := hsplit
          rcases G.rules_spec r hr with rfl | ⟨u', v', T'', hout, _, _, _⟩
          · -- `r = ⟨S, []⟩`, so `r.input = G.cfg.initial` and
            -- `c = (u ++ v).map terminal = w.map terminal`!
            have huv_w : u ++ v = w := by
              have h1 : (u ++ v).map (@Symbol.terminal α G.cfg.NT) =
                  w.map (@Symbol.terminal α G.cfg.NT) := by
                simpa [List.map_append] using hcq.symm.trans hcw
              exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1
            exact ⟨u, v, huv_w, hwm, hu, hv, huv ▸ hdb⟩
          · exfalso
            have hmem : Symbol.nonterminal T'' ∈ w.map Symbol.terminal := by
              rw [← hcw, hcq, hout]; simp
            simp at hmem
    obtain ⟨u, v, huv, hwm, hu, hv, hder⟩ := hstep (w.map Symbol.terminal) hw rfl
    exact ⟨⟨u, v, hwm⟩, hder, huv, hu, hv⟩
  · rintro ⟨c, hc, rfl, _, _⟩
    exact vertVPGrammar_mem_language_of_mem_contexts G hc

/-- `G.contexts` is closed under context multiplication (and contains `1`). -/
private theorem vertVPGrammar_contexts_mul {α : Type*} {V : VPAlphabet α}
    (G : VertVPGrammar V) {c₁ c₂ : Context V}
    (h1 : c₁ ∈ G.contexts) (h2 : c₂ ∈ G.contexts) : c₁ * c₂ ∈ G.contexts := by
  have hlift : ∀ {s₁ s₂ : List (Symbol α G.cfg.NT)},
      G.cfg.Derives s₁ s₂ →
      G.cfg.Derives (c₁.left.map Symbol.terminal ++ s₁ ++ c₁.right.map Symbol.terminal)
        (c₁.left.map Symbol.terminal ++ s₂ ++ c₁.right.map Symbol.terminal) := by
    intro s₁ s₂ hder
    induction hder with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrw⟩ := hstep
      rw [ContextFreeRule.rewrites_iff] at hrw
      obtain ⟨p, q, rfl, rfl⟩ := hrw
      refine ih.trans (Relation.ReflTransGen.single ⟨r, hr, ?_⟩)
      rw [ContextFreeRule.rewrites_iff]
      exact ⟨c₁.left.map Symbol.terminal ++ p, q ++ c₁.right.map Symbol.terminal,
        by simp [List.append_assoc], by simp [List.append_assoc]⟩
  have h2' := hlift h2
  have hgoal : c₁.left.map Symbol.terminal ++
      (c₂.left.map Symbol.terminal ++ [Symbol.nonterminal G.cfg.initial] ++
        c₂.right.map Symbol.terminal) ++
      c₁.right.map Symbol.terminal =
      (c₁ * c₂).left.map Symbol.terminal ++ [Symbol.nonterminal G.cfg.initial] ++
        (c₁ * c₂).right.map Symbol.terminal := by
    simp [Context.mul_left, Context.mul_right, List.map_append, List.append_assoc]
  exact h1.trans (hgoal ▸ h2')

/-- Helper: a return-free word containing at least one call has positive `heightDelta`. -/
private theorem heightDelta_pos_of_no_ret_mem_call {α : Type*} {V : VPAlphabet α} :
    ∀ {l : List α}, (∀ a ∈ l, ¬ V.IsRet a) → (∃ a ∈ l, V.IsCall a) → 0 < heightDelta V l
  | [], _, ⟨_, h, _⟩ => by cases h
  | x :: xs, hnr, ⟨a, ha, hac⟩ => by
    rw [heightDelta_cons]
    have hx_nn : 0 ≤ V.letterDelta x := by
      have hx := hnr x List.mem_cons_self
      cases hk : V.kind x with
      | call => rw [V.letterDelta_call hk]; omega
      | int => rw [V.letterDelta_int hk]
      | ret => exact absurd hk hx
    have hxs_nn : 0 ≤ heightDelta V xs := by
      have hnr_xs : ∀ z ∈ xs, ¬ V.IsRet z := fun z hz => hnr z (List.mem_cons_of_mem x hz)
      clear ha hac hx_nn hnr
      induction xs with
      | nil => exact WellMatched.nil.heightDelta_eq_zero.ge
      | cons y ys ih =>
        rw [heightDelta_cons]
        have hy_nn : 0 ≤ V.letterDelta y := by
          have hy := hnr_xs y List.mem_cons_self
          cases hk : V.kind y with
          | call => rw [V.letterDelta_call hk]; omega
          | int => rw [V.letterDelta_int hk]
          | ret => exact absurd hk hy
        have := ih (fun z hz => hnr_xs z (List.mem_cons_of_mem y hz))
        omega
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [V.letterDelta_call hac]; omega
    · have hrec := heightDelta_pos_of_no_ret_mem_call
        (fun z hz => hnr z (List.mem_cons_of_mem x hz)) ⟨a, hmem, hac⟩
      omega

/-- Helper: every `VertVPGrammar` context `c` with `c.left` return-free and `c.right` call-free
and at least one call in `c.left ++ c.right` has `0 < c.delta`. -/
private theorem delta_pos_of_mem_call {α : Type*} {V : VPAlphabet α} {c : Context V}
    (hu : ∀ a ∈ c.left, ¬ V.IsRet a) (hv : ∀ b ∈ c.right, ¬ V.IsCall b)
    {a : α} (ha_mem : a ∈ c.left ++ c.right) (ha_call : V.IsCall a) :
    0 < c.delta := by
  have ha_left : a ∈ c.left := by
    rcases List.mem_append.mp ha_mem with hl | hr
    · exact hl
    · exact absurd ha_call (hv a hr)
  rw [Context.delta_eq]
  exact heightDelta_pos_of_no_ret_mem_call hu ⟨a, ha_left, ha_call⟩

/-- Five-part one-turn split localization: if `X ++ Y = p₁ ++ p₂ ++ m ++ q₁ ++ q₂`, `X` is
return-free, `Y` is call-free, `p₂` contains a call, and `q₁` contains a return, then
`|p₁| < |X| < |p₁| + |p₂| + |m| + |q₁|`. -/
private theorem oneTurn_split_between {α : Type*} {V : VPAlphabet α}
    {X Y p₁ p₂ m q₁ q₂ : List α}
    (heq : X ++ Y = p₁ ++ p₂ ++ m ++ q₁ ++ q₂)
    (hX : ∀ a ∈ X, ¬ V.IsRet a) (hY : ∀ b ∈ Y, ¬ V.IsCall b)
    (hp₂ : ∃ a ∈ p₂, V.IsCall a) (hq₁ : ∃ b ∈ q₁, V.IsRet b) :
    p₁.length < X.length ∧ X.length < p₁.length + p₂.length + m.length + q₁.length := by
  constructor
  · by_contra hle
    have hle' : X.length ≤ p₁.length := not_lt.mp hle
    obtain ⟨a, ha_mem, ha_call⟩ := hp₂
    have hdrop := congrArg (List.drop p₁.length) heq
    rw [List.append_assoc p₁ p₂, List.append_assoc p₁, List.append_assoc p₁,
      List.drop_left, List.drop_append, List.drop_eq_nil_of_le hle', List.nil_append] at hdrop
    have ha_in_Y : a ∈ Y := by
      have hmem : a ∈ Y.drop (p₁.length - X.length) := by
        rw [hdrop]; simp [ha_mem]
      exact List.mem_of_mem_drop hmem
    exact hY a ha_in_Y ha_call
  · by_contra hge
    have hge' : p₁.length + p₂.length + m.length + q₁.length ≤ X.length := not_lt.mp hge
    obtain ⟨b, hb_mem, hb_ret⟩ := hq₁
    have htake := congrArg (List.take (p₁.length + p₂.length + m.length + q₁.length)) heq
    have hlen_lhs : (p₁ ++ p₂ ++ m ++ q₁).length =
        p₁.length + p₂.length + m.length + q₁.length := by simp only [List.length_append]
    rw [← hlen_lhs, List.take_left, List.take_append_of_le_length (by omega)] at htake
    have hb_in_X : b ∈ X := by
      have hmem : b ∈ X.take (p₁ ++ p₂ ++ m ++ q₁).length := by
        rw [htake]; simp [hb_mem]
      exact List.mem_of_mem_take hmem
    exact hX b hb_in_X hb_ret

/-- Helper: if `c ∈ Con(Σ)` has `0 < c.delta`, then `c.left` contains a call and `c.right`
contains a return. -/
private theorem exists_call_and_ret_of_delta_pos {α : Type*} {V : VPAlphabet α}
    {c : Context V} (hd : 0 < c.delta) :
    (∃ a ∈ c.left, V.IsCall a) ∧ (∃ b ∈ c.right, V.IsRet b) := by
  have hd_l : 0 < heightDelta V c.left := by rwa [← Context.delta_eq]
  have hd_r : heightDelta V c.right < 0 := by
    have h0 := c.wellMatched.heightDelta_eq_zero
    rw [heightDelta_append] at h0; omega
  exact ⟨exists_call_of_heightDelta_pos hd_l, exists_ret_of_heightDelta_neg hd_r⟩

/-- Pure integer algebra lemma used to contradict non-collinear slopes at large repetition `k`. -/
private theorem int_cross_mul_contradiction {u₁ v₁ u₂ v₂ X₁ Y₁ X₂ Y₂ Mz kz : ℤ}
    (hMz : 1 ≤ Mz) (hkz : kz = 8 * Mz * Mz + 2)
    (hu1 : 0 ≤ u₁) (hu1M : u₁ ≤ Mz) (hv1 : 0 ≤ v₁) (hv1M : v₁ ≤ Mz)
    (hu2 : 0 ≤ u₂) (hu2M : u₂ ≤ Mz) (hv2 : 0 ≤ v₂) (hv2M : v₂ ≤ Mz)
    (heX1 : |X₁ - kz * u₁| ≤ Mz) (heY1 : |Y₁ - kz * v₁| ≤ Mz)
    (heX2 : |X₂ - kz * u₂| ≤ Mz) (heY2 : |Y₂ - kz * v₂| ≤ Mz)
    (heq : X₁ * Y₂ = X₂ * Y₁) (hne : u₁ * v₂ - u₂ * v₁ ≠ 0) : False := by
  set eX₁ := X₁ - kz * u₁
  set eY₁ := Y₁ - kz * v₁
  set eX₂ := X₂ - kz * u₂
  set eY₂ := Y₂ - kz * v₂
  have hkz_nn : 0 ≤ kz := by nlinarith
  have hprod_le : ∀ x y : ℤ, |x| ≤ Mz → |y| ≤ Mz → |x * y| ≤ Mz * Mz := by
    intro x y hx hy
    rw [abs_le] at hx hy ⊢
    constructor <;> nlinarith
  have hterm_le : ∀ x y : ℤ, |x| ≤ Mz → |y| ≤ Mz → |kz * x * y| ≤ kz * Mz * Mz := by
    intro x y hx hy
    have hxy := hprod_le x y hx hy
    rw [abs_le] at hxy ⊢
    constructor <;> nlinarith
  have h1 := hterm_le u₁ eY₂ (by rwa [abs_of_nonneg hu1]) heY2
  have h2 := hterm_le v₂ eX₁ (by rwa [abs_of_nonneg hv2]) heX1
  have h3 := hprod_le eX₁ eY₂ heX1 heY2
  have h4 := hterm_le u₂ eY₁ (by rwa [abs_of_nonneg hu2]) heY1
  have h5 := hterm_le v₁ eX₂ (by rwa [abs_of_nonneg hv1]) heX2
  have h6 := hprod_le eX₂ eY₁ heX2 heY1
  have hexpand : kz * kz * (u₁ * v₂ - u₂ * v₁) =
      -(kz * u₁ * eY₂ + kz * v₂ * eX₁ + eX₁ * eY₂ -
        (kz * u₂ * eY₁ + kz * v₁ * eX₂ + eX₂ * eY₁)) := by
    have hx1 : X₁ = kz * u₁ + eX₁ := by ring
    have hy1 : Y₁ = kz * v₁ + eY₁ := by ring
    have hx2 : X₂ = kz * u₂ + eX₂ := by ring
    have hy2 : Y₂ = kz * v₂ + eY₂ := by ring
    rw [hx1, hy1, hx2, hy2] at heq; linarith
  have htri : ∀ a b c : ℤ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
    have h1 := abs_add_le (a + b) c
    have h2 := abs_add_le a b
    linarith
  have hbound : |kz * u₁ * eY₂ + kz * v₂ * eX₁ + eX₁ * eY₂ -
      (kz * u₂ * eY₁ + kz * v₁ * eX₂ + eX₂ * eY₁)| ≤ 4 * kz * Mz * Mz + 2 * Mz * Mz := by
    have hsub := abs_sub (kz * u₁ * eY₂ + kz * v₂ * eX₁ + eX₁ * eY₂)
      (kz * u₂ * eY₁ + kz * v₁ * eX₂ + eX₂ * eY₁)
    have ht1 := htri (kz * u₁ * eY₂) (kz * v₂ * eX₁) (eX₁ * eY₂)
    have ht2 := htri (kz * u₂ * eY₁) (kz * v₁ * eX₂) (eX₂ * eY₁)
    linarith
  have hdiff_abs : 1 ≤ |u₁ * v₂ - u₂ * v₁| := Int.one_le_abs hne
  have hlhs_ge : kz * kz ≤ |kz * kz * (u₁ * v₂ - u₂ * v₁)| := by
    have hkz2 : 0 ≤ kz * kz := by nlinarith
    rcases le_or_gt 0 (u₁ * v₂ - u₂ * v₁) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hdiff_abs
      rw [abs_of_nonneg (mul_nonneg hkz2 hpos)]
      nlinarith
    · rw [abs_of_neg hneg] at hdiff_abs
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hkz2 (le_of_lt hneg))]
      nlinarith
  rw [hexpand, abs_neg] at hlhs_ge
  have hle_final : kz * kz ≤ 4 * kz * Mz * Mz + 2 * Mz * Mz := le_trans hlhs_ge hbound
  set S : ℤ := Mz * Mz
  have hS : 1 ≤ S := by dsimp only [S]; nlinarith
  have hkz_S : kz = 8 * S + 2 := by dsimp only [S]; linarith
  have hle_S : kz * kz ≤ 4 * kz * S + 2 * S := by dsimp only [S]; linarith
  nlinarith

/-- Proposition `prop correspondence` (Item 1): for a vertically visibly pushdown grammar $G$,
$L(G)$ is length-synchronous iff $\mathcal{R}(G)$ is length-synchronous. -/
theorem vertVPGrammar_lengthSynchronous_iff {α : Type} [Finite α] {V : VPAlphabet α}
    (G : VertVPGrammar V) (hVPL : IsVPL V G.language) :
    IsLengthSynchronousVPL V G.language ↔ IsLengthSynchronousSet G.contexts := by
  have hfinO : Finite (syntacticExtAlgebra V G.language).O := (finite_syntacticR_of_isVPL hVPL).2
  let φ := syntacticHom V G.language
  let FL : Set (SyntacticR V G.language) :=
    φ.toFunR '' { w : WellMatchedWord V | w.val ∈ G.language }
  constructor
  · intro hls
    let P : Set (syntacticExtAlgebra V G.language).O := { e | ∃ c ∈ G.contexts, φ.toFunO c = e }
    have hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      rintro x ⟨c₁, h1, rfl⟩ y ⟨c₂, h2, rfl⟩
      exact ⟨c₁ * c₂, vertVPGrammar_contexts_mul G h1 h2, map_mul φ.toFunO c₁ c₂⟩
    have hP_reach : ∀ x ∈ P, IsReachableO (syntacticExtAlgebra V G.language) FL x := by
      rintro x ⟨c, hc, rfl⟩
      have hmem : c.left ++ c.right ∈ G.language :=
        vertVPGrammar_mem_language_of_mem_contexts G hc
      refine ⟨φ.toFunR 1, 1, ?_⟩
      change (φ.toFunO c).1 (φ.toFunR 1) ∈ FL
      rw [φ.map_apply]
      exact ⟨c.apply 1, by simpa [Context.apply_val] using hmem, rfl⟩
    have hunion := lengthSynchronous_biUnion_of_subsemigroup hls hP_mul hP_reach
    intro c₁ h1 c₂ h2 hd₁ hd₂
    exact hunion c₁ (Set.mem_biUnion ⟨c₁, h1, rfl⟩ rfl) c₂ (Set.mem_biUnion ⟨c₂, h2,
      rfl⟩ rfl) hd₁ hd₂
  · intro hRG e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    by_contra hne
    obtain ⟨r, g, hgr⟩ := hreach
    obtain ⟨w, rfl⟩ := (syntacticHom_surjective V G.language).1 r
    obtain ⟨cg, rfl⟩ := (syntacticHom_surjective V G.language).2 g
    have hmem_L : ∀ (k : ℕ) (c : Context V), 0 < k → φ.toFunO c = e →
        ((cg * c ^ k).apply w).val ∈ G.language := by
      intro k c hk hfc
      have hpow : e ^ k = e := by
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k => rw [pow_succ, ih (Nat.succ_pos k), hidem]
      have hval : φ.toFunR ((cg * c ^ k).apply w) = (φ.toFunO cg).1 (e.1 (φ.toFunR w)) := by
        rw [← φ.map_apply, map_mul, map_pow, hfc, hpow]; rfl
      obtain ⟨w₀, hw₀L, hw₀eq⟩ := hgr
      have hsame_R : φ.toFunR ((cg * c ^ k).apply w) = φ.toFunR w₀ := hval.trans hw₀eq.symm
      have hsame_O : φ.toFunO (Context.ofLeft ((cg * c ^ k).apply w)) =
          φ.toFunO (Context.ofLeft w₀) := by
        rw [φ.map_leftMul, φ.map_leftMul, hsame_R]
      have hce := contextEquiv_iff_syntacticHom_eq.mpr hsame_O 1 1
      simpa [Context.apply_val] using hce.mpr (by simpa [
        Context.apply_val] using hw₀L)
    obtain ⟨hcall₁, hret₁⟩ := exists_call_and_ret_of_delta_pos hd₁
    obtain ⟨hcall₂, hret₂⟩ := exists_call_and_ret_of_delta_pos hd₂
    -- For every `k ≥ 1`, obtain `(X_k, Y_k), (X'_k, Y'_k) ∈ G.contexts` for `cg * c₁^k (w)` and
    -- `cg * c₂^k (w)`. Their lengths satisfy `|X_k| * |Y'_k| = |X'_k| * |Y_k|`, which fails for
    -- large `k` when `|c₁.left| * |c₂.right| ≠ |c₂.left| * |c₁.right|`!
    let M : ℕ := cg.left.length + cg.right.length + w.val.length +
      c₁.left.length + c₁.right.length + c₂.left.length + c₂.right.length + 1
    let k : ℕ := 8 * M * M + 2
    have hk_pos : 0 < k := by omega
    obtain ⟨d₁, hd₁_ctx, hd₁_eq, hd₁_X, hd₁_Y⟩ :=
      (vertVPGrammar_mem_language_iff_contexts G _).mp (hmem_L k c₁ hk_pos hc₁)
    obtain ⟨d₂, hd₂_ctx, hd₂_eq, hd₂_X, hd₂_Y⟩ :=
      (vertVPGrammar_mem_language_iff_contexts G _).mp (hmem_L k c₂ hk_pos hc₂)
    have hsplit₁ : d₁.left ++ d₁.right =
        (cg.left ++ listPow c₁.left (k - 1)) ++ c₁.left ++ w.val ++ c₁.right ++
          (listPow c₁.right (k - 1) ++ cg.right) := by
      rw [hd₁_eq, Context.apply_val, Context.mul_left, Context.mul_right,
        context_pow_left, context_pow_right]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, listPow_succ', listPow_succ]
      simp [List.append_assoc]
    have hsplit₂ : d₂.left ++ d₂.right =
        (cg.left ++ listPow c₂.left (k - 1)) ++ c₂.left ++ w.val ++ c₂.right ++
          (listPow c₂.right (k - 1) ++ cg.right) := by
      rw [hd₂_eq, Context.apply_val, Context.mul_left, Context.mul_right,
        context_pow_left, context_pow_right]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, listPow_succ', listPow_succ]
      simp [List.append_assoc]
    obtain ⟨hX₁_lo, hX₁_hi⟩ := oneTurn_split_between hsplit₁ hd₁_X hd₁_Y hcall₁ hret₁
    obtain ⟨hX₂_lo, hX₂_hi⟩ := oneTurn_split_between hsplit₂ hd₂_X hd₂_Y hcall₂ hret₂
    have htot₁ : d₁.left.length + d₁.right.length =
        cg.left.length + k * c₁.left.length + w.val.length + k * c₁.right.length +
          cg.right.length := by
      have := congrArg List.length hd₁_eq
      simp [Context.apply_val, context_pow_left, context_pow_right, listPow_length] at this
      omega
    have htot₂ : d₂.left.length + d₂.right.length =
        cg.left.length + k * c₂.left.length + w.val.length + k * c₂.right.length +
          cg.right.length := by
      have := congrArg List.length hd₂_eq
      simp [Context.apply_val, context_pow_left, context_pow_right, listPow_length] at this
      omega
    have hdd₁ : 0 < d₁.delta := by
      obtain ⟨a, ha_m, ha_c⟩ := hcall₁
      exact delta_pos_of_mem_call hd₁_X hd₁_Y (by rw [hsplit₁]; simp [ha_m]) ha_c
    have hdd₂ : 0 < d₂.delta := by
      obtain ⟨a, ha_m, ha_c⟩ := hcall₂
      exact delta_pos_of_mem_call hd₂_X hd₂_Y (by rw [hsplit₂]; simp [ha_m]) ha_c
    have hprod_eq := hRG d₁ hd₁_ctx d₂ hd₂_ctx hdd₁ hdd₂
    simp only [List.length_append, listPow_length] at hX₁_lo hX₁_hi hX₂_lo hX₂_hi
    -- Rewrite in `ℤ` with bounded errors `|e_i| ≤ M`:
    have heq_z : (d₁.left.length : ℤ) * d₂.right.length = d₂.left.length * d₁.right.length := by
      exact_mod_cast hprod_eq
    set u₁ : ℤ := (c₁.left.length : ℤ)
    set v₁ : ℤ := (c₁.right.length : ℤ)
    set u₂ : ℤ := (c₂.left.length : ℤ)
    set v₂ : ℤ := (c₂.right.length : ℤ)
    set kz : ℤ := (k : ℤ)
    set Mz : ℤ := (M : ℤ)
    have hkm₁ : (k - 1) * c₁.left.length + c₁.left.length = k * c₁.left.length := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.add_mul, one_mul]
    have hkm₂ : (k - 1) * c₂.left.length + c₂.left.length = k * c₂.left.length := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.add_mul, one_mul]
    have hX₁_err : |(d₁.left.length : ℤ) - kz * u₁| ≤ Mz := by
      rw [abs_le]; dsimp only [kz, u₁, Mz, M]; omega
    have hY₁_err : |(d₁.right.length : ℤ) - kz * v₁| ≤ Mz := by
      rw [abs_le]; dsimp only [kz, v₁, Mz, M]; omega
    have hX₂_err : |(d₂.left.length : ℤ) - kz * u₂| ≤ Mz := by
      rw [abs_le]; dsimp only [kz, u₂, Mz, M]; omega
    have hY₂_err : |(d₂.right.length : ℤ) - kz * v₂| ≤ Mz := by
      rw [abs_le]; dsimp only [kz, v₂, Mz, M]; omega
    exact int_cross_mul_contradiction
      (by dsimp only [Mz, M]; omega)
      (by dsimp only [kz, Mz, k]; push_cast; ring)
      (by positivity) (by dsimp only [u₁, Mz, M]; omega)
      (by positivity) (by dsimp only [v₁, Mz, M]; omega)
      (by positivity) (by dsimp only [u₂, Mz, M]; omega)
      (by positivity) (by dsimp only [v₂, Mz, M]; omega)
      hX₁_err hY₁_err hX₂_err hY₂_err heq_z
      (fun h0 => hne (by
        have : (c₁.left.length : ℤ) * c₂.right.length = c₂.left.length * c₁.right.length := by
          dsimp only [u₁, v₁, u₂, v₂] at h0; linarith
        exact_mod_cast this))

/-- Proposition `prop correspondence` (Item 2): for a vertically visibly pushdown grammar $G$,
$L(G)$ is weakly length-synchronous iff $\mathcal{R}(G)$ is weakly length-synchronous. -/
theorem vertVPGrammar_weaklyLengthSynchronous_iff {α : Type} [Finite α] {V : VPAlphabet α}
    (G : VertVPGrammar V) (hVPL : IsVPL V G.language) :
    IsWeaklyLengthSynchronousVPL V G.language ↔ IsWeaklyLengthSynchronousSet G.contexts := by
  have hfinO : Finite (syntacticExtAlgebra V G.language).O := (finite_syntacticR_of_isVPL hVPL).2
  let φ := syntacticHom V G.language
  let FL : Set (SyntacticR V G.language) :=
    φ.toFunR '' { w : WellMatchedWord V | w.val ∈ G.language }
  constructor
  · intro hwls
    let P : Set (syntacticExtAlgebra V G.language).O := { e | ∃ c ∈ G.contexts, φ.toFunO c = e }
    have hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      rintro x ⟨c₁, h1, rfl⟩ y ⟨c₂, h2, rfl⟩
      exact ⟨c₁ * c₂, vertVPGrammar_contexts_mul G h1 h2, map_mul φ.toFunO c₁ c₂⟩
    have hP_reach : ∀ x ∈ P, IsReachableO (syntacticExtAlgebra V G.language) FL x := by
      rintro x ⟨c, hc, rfl⟩
      have hmem : c.left ++ c.right ∈ G.language :=
        vertVPGrammar_mem_language_of_mem_contexts G hc
      refine ⟨φ.toFunR 1, 1, ?_⟩
      change (φ.toFunO c).1 (φ.toFunR 1) ∈ FL
      rw [φ.map_apply]
      exact ⟨c.apply 1, by simpa [Context.apply_val] using hmem, rfl⟩
    have hunion := weaklyLengthSynchronous_biUnion_of_subsemigroup hwls hP_mul hP_reach
    intro c₁ h1 c₂ h2 hd₁ hd₂
    exact hunion c₁ (Set.mem_biUnion ⟨c₁, h1, rfl⟩ rfl) c₂ (Set.mem_biUnion ⟨c₂, h2,
      rfl⟩ rfl) hd₁ hd₂
  · intro hRG e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    obtain ⟨r, g, hgr⟩ := hreach
    obtain ⟨w, rfl⟩ := (syntacticHom_surjective V G.language).1 r
    obtain ⟨cg, rfl⟩ := (syntacticHom_surjective V G.language).2 g
    have hmem_L_prod : ∀ (c : Context V), φ.toFunO c = e →
        ((cg * c).apply w).val ∈ G.language := by
      intro c hfc
      have hval : φ.toFunR ((cg * c).apply w) = (φ.toFunO cg).1 (e.1 (φ.toFunR w)) := by
        rw [← φ.map_apply, map_mul, hfc]; rfl
      obtain ⟨w₀, hw₀L, hw₀eq⟩ := hgr
      have hsame_R : φ.toFunR ((cg * c).apply w) = φ.toFunR w₀ := hval.trans hw₀eq.symm
      have hsame_O : φ.toFunO (Context.ofLeft ((cg * c).apply w)) =
          φ.toFunO (Context.ofLeft w₀) := by
        rw [φ.map_leftMul, φ.map_leftMul, hsame_R]
      have hce := contextEquiv_iff_syntacticHom_eq.mpr hsame_O 1 1
      simpa [Context.apply_val] using hce.mpr (by simpa [
        Context.apply_val] using hw₀L)
    have hpow_idem : ∀ (c : Context V) (k : ℕ), 0 < k → φ.toFunO c = e → φ.toFunO (c ^ k) = e := by
      intro c k hk hfc
      rw [map_pow, hfc]
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k => rw [pow_succ, ih (Nat.succ_pos k), hidem]
    obtain ⟨hcall₁, hret₁⟩ := exists_call_and_ret_of_delta_pos hd₁
    obtain ⟨hcall₂, hret₂⟩ := exists_call_and_ret_of_delta_pos hd₂
    constructor
    · -- Case A: `c₁.left = c₂.left`, prove `c₁.right.length = c₂.right.length` by pigeonhole!
      intro hleft_eq
      by_contra hne
      let M : ℕ := c₁.left.length + w.val.length + c₁.right.length + 2
      -- For each `j : Fin M`, take `ctx_j = c₂ ^ (M - 1 - j.val) * c₁ ^ (j.val + 1)`!
      -- Wait: `ctx_j.left = c₂.left^(M - 1 - j) ++ c₁.left^(j + 1) = c₁.left^M`!
      -- `ctx_j.right = c₁.right^(j + 1) ++ c₂.right^(M - 1 - j)` (ALWAYS starts with `c₁.right`!)
      let ctxJ : Fin M → Context V := fun j => c₂ ^ (M - 1 - j.val) * c₁ ^ (j.val + 1)
      have hctxJ_img : ∀ j : Fin M, φ.toFunO (ctxJ j) = e := by
        intro j
        dsimp only [ctxJ]
        rw [map_mul, hpow_idem c₁ (j.val + 1) (Nat.succ_pos _) hc₁]
        by_cases h0 : M - 1 - j.val = 0
        · rw [h0, pow_zero, map_one, one_mul]
        · rw [hpow_idem c₂ (M - 1 - j.val) (by omega) hc₂, hidem]
      have hctxJ_left : ∀ j : Fin M, (ctxJ j).left = listPow c₁.left M := by
        intro j
        simp only [ctxJ, Context.mul_left, context_pow_left, ← hleft_eq, ← listPow_append_add]
        congr 1; omega
      have hctxJ_right : ∀ j : Fin M,
          (ctxJ j).right =
            c₁.right ++ (listPow c₁.right j.val ++ listPow c₂.right (M - 1 - j.val)) := by
        intro j
        simp only [ctxJ, Context.mul_right, context_pow_right, listPow_succ, List.append_assoc]
      have hex_d : ∀ j : Fin M, ∃ d ∈ G.contexts,
          d.left ++ d.right = ((cg * ctxJ j).apply w).val ∧
          (∀ a ∈ d.left, ¬ V.IsRet a) ∧ (∀ b ∈ d.right, ¬ V.IsCall b) :=
        fun j => (vertVPGrammar_mem_language_iff_contexts G _).mp
          (hmem_L_prod (ctxJ j) (hctxJ_img j))
      choose d hd_ctx hd_eq hd_X hd_Y using hex_d
      -- Every `(d j).left` is a prefix of the FIXED string `P = cg.left ++ c₁.left^M ++ w ++
      -- c₁.right`
      -- of length strictly between `|cg.left| + (M-1)|c₁.left|` and `|P|`!
      let P : List α := cg.left ++ listPow c₁.left M ++ w.val ++ c₁.right
      let baseLen : ℕ := cg.left.length + (M - 1) * c₁.left.length
      have hbounds : ∀ j : Fin M,
          baseLen < (d j).left.length ∧ (d j).left.length < P.length := by
        intro j
        have hsp : (d j).left ++ (d j).right =
            (cg.left ++ listPow c₁.left (M - 1)) ++ c₁.left ++ w.val ++ c₁.right ++
              (listPow c₁.right j.val ++ listPow c₂.right (M - 1 - j.val) ++ cg.right) := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, Context.mul_right,
            hctxJ_left j, hctxJ_right j]
          have hpowM : listPow c₁.left M = listPow c₁.left (M - 1) ++ c₁.left := by
            have hM1 : M = (M - 1) + 1 := by omega
            conv_lhs => rw [hM1]
            exact listPow_succ' _ _
          rw [hpowM]
          simp [List.append_assoc]
        obtain ⟨hlo, hhi⟩ := oneTurn_split_between hsp (hd_X j) (hd_Y j) hcall₁ hret₁
        simp only [List.length_append, listPow_length] at hlo hhi
        have hM_mul : M * c₁.left.length = (M - 1) * c₁.left.length + c₁.left.length := by
          have hM1 : M = (M - 1) + 1 := by omega
          conv_lhs => rw [hM1, Nat.add_mul, one_mul]
        have hPlen : P.length =
            cg.left.length + (M - 1) * c₁.left.length + c₁.left.length + w.val.length +
              c₁.right.length := by
          dsimp only [P]
          simp only [List.length_append, listPow_length, hM_mul]; omega
        exact ⟨by omega, by omega⟩
      have hrange : ∀ j : Fin M, (d j).left.length - baseLen < M - 1 := by
        intro j
        have ⟨hlo, hhi⟩ := hbounds j
        have hM_mul : M * c₁.left.length = (M - 1) * c₁.left.length + c₁.left.length := by
          have hM1 : M = (M - 1) + 1 := by omega
          conv_lhs => rw [hM1, Nat.add_mul, one_mul]
        have hPlen : P.length = baseLen + c₁.left.length + w.val.length + c₁.right.length := by
          dsimp only [P, baseLen]
          simp only [List.length_append, listPow_length, hM_mul]; omega
        dsimp only [M] at hhi ⊢; omega
      let fIdx : Fin M → Fin (M - 1) := fun j => ⟨(d j).left.length - baseLen, hrange j⟩
      have hcard : Fintype.card (Fin (M - 1)) < Fintype.card (Fin M) := by
        rw [Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨j₁, j₂, hj_ne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt fIdx hcard
      have hlen_eq : (d j₁).left.length = (d j₂).left.length := by
        have h1 := congrArg Fin.val hsame
        dsimp only [fIdx] at h1
        have := (hbounds j₁).1; have := (hbounds j₂).1; omega
      -- Both `(d j₁).left` and `(d j₂).left` are prefixes of `P` of the same length, hence equal!
      have hd_pref : ∀ j : Fin M, (d j).left = P.take (d j).left.length := by
        intro j
        have heq_j : (d j).left ++ (d j).right =
            P ++ (listPow c₁.right j.val ++ listPow c₂.right (M - 1 - j.val) ++ cg.right) := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, Context.mul_right,
            hctxJ_left j, hctxJ_right j]
          simp [P, List.append_assoc]
        have htk := congrArg (List.take (d j).left.length) heq_j
        rw [List.take_left, List.take_append_of_le_length (le_of_lt (hbounds j).2)] at htk
        exact htk
      have hd_left_eq : (d j₁).left = (d j₂).left := by
        rw [hd_pref j₁, hd_pref j₂, hlen_eq]
      -- Both have `0 < delta`!
      have hdd : ∀ j : Fin M, 0 < (d j).delta := by
        intro j
        obtain ⟨a, ha_m, ha_c⟩ := hcall₁
        have hmem : a ∈ (d j).left ++ (d j).right := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, hctxJ_left j]
          have hM1 : M = (M - 1) + 1 := by omega
          rw [hM1, listPow_succ]; simp [ha_m]
        exact delta_pos_of_mem_call (hd_X j) (hd_Y j) hmem ha_c
      have hright_len_eq :=
        (hRG (d j₁) (hd_ctx j₁) (d j₂) (hd_ctx j₂) (hdd j₁) (hdd j₂)).1 hd_left_eq
      -- Compare total lengths of `(d j₁).left ++ (d j₁).right` and `(d j₂).left ++ (d j₂).right`!
      have htot_len : ∀ j : Fin M,
          (d j).left.length + (d j).right.length =
            cg.left.length + M * c₁.left.length + w.val.length +
            (j.val + 1) * c₁.right.length + (M - 1 - j.val) * c₂.right.length +
              cg.right.length := by
        intro j
        have := congrArg List.length (hd_eq j)
        rw [Context.apply_val, Context.mul_left, Context.mul_right,
          hctxJ_left j, hctxJ_right j] at this
        simp only [List.length_append, listPow_length] at this
        have hj1 : (j.val + 1) * c₁.right.length = j.val * c₁.right.length + c₁.right.length := by
          rw [Nat.add_mul, one_mul]
        omega
      have h1 := htot_len j₁
      have h2 := htot_len j₂
      have hjeq_z : ((j₁.val : ℤ) - j₂.val) * ((c₁.right.length : ℤ) - c₂.right.length) = 0 := by
        have hz1 : ((j₁.val + 1) * c₁.right.length + (M - 1 - j₁.val) * c₂.right.length : ℕ) =
            (j₂.val + 1) * c₁.right.length + (M - 1 - j₂.val) * c₂.right.length := by omega
        have hz2 : (((j₁.val + 1) * c₁.right.length + (M - 1 - j₁.val) * c₂.right.length : ℕ) : ℤ) =
            (((j₂.val + 1) * c₁.right.length + (M - 1 - j₂.val) * c₂.right.length : ℕ) : ℤ) := by
          exact_mod_cast hz1
        have hj1_le : j₁.val ≤ M - 1 := by omega
        have hj2_le : j₂.val ≤ M - 1 := by omega
        push_cast [Nat.cast_sub hj1_le, Nat.cast_sub hj2_le] at hz2
        linarith
      rcases mul_eq_zero.mp hjeq_z with hj0 | hr0
      · exact hj_ne (Fin.ext (by omega))
      · exact hne (by omega)
    · -- Case B: `c₁.right = c₂.right`, prove `c₁.left.length = c₂.left.length` symmetrically!
      intro hright_eq
      by_contra hne
      let M : ℕ := c₁.left.length + w.val.length + c₁.right.length + 2
      -- Take `ctx_j = c₂ ^ (M - 1 - j.val) * c₁ ^ (j.val + 1)`:
      -- `ctx_j.left = c₂.left^(M - 1 - j) ++ c₁.left^(j + 1)` (ALWAYS ends with `c₁.left`!)
      -- `ctx_j.right = c₁.right^(j + 1) ++ c₂.right^(M - 1 - j) = c₁.right^M`!
      let ctxJ : Fin M → Context V := fun j => c₂ ^ (M - 1 - j.val) * c₁ ^ (j.val + 1)
      have hctxJ_img : ∀ j : Fin M, φ.toFunO (ctxJ j) = e := by
        intro j
        dsimp only [ctxJ]
        rw [map_mul, hpow_idem c₁ (j.val + 1) (Nat.succ_pos _) hc₁]
        by_cases h0 : M - 1 - j.val = 0
        · rw [h0, pow_zero, map_one, one_mul]
        · rw [hpow_idem c₂ (M - 1 - j.val) (by omega) hc₂, hidem]
      have hctxJ_right : ∀ j : Fin M, (ctxJ j).right = listPow c₁.right M := by
        intro j
        simp only [ctxJ, Context.mul_right, context_pow_right, ← hright_eq, ← listPow_append_add]
        congr 1; omega
      have hctxJ_left : ∀ j : Fin M,
          (ctxJ j).left =
            (listPow c₂.left (M - 1 - j.val) ++ listPow c₁.left j.val) ++ c₁.left := by
        intro j
        simp only [ctxJ, Context.mul_left, context_pow_left, listPow_succ', List.append_assoc]
      have hex_d : ∀ j : Fin M, ∃ d ∈ G.contexts,
          d.left ++ d.right = ((cg * ctxJ j).apply w).val ∧
          (∀ a ∈ d.left, ¬ V.IsRet a) ∧ (∀ b ∈ d.right, ¬ V.IsCall b) :=
        fun j => (vertVPGrammar_mem_language_iff_contexts G _).mp
          (hmem_L_prod (ctxJ j) (hctxJ_img j))
      choose d hd_ctx hd_eq hd_X hd_Y using hex_d
      -- Every `(d j).right` is a suffix of the FIXED string
      -- `S = c₁.left ++ w.val ++ c₁.right^M ++ cg.right`!
      let S : List α := c₁.left ++ w.val ++ listPow c₁.right M ++ cg.right
      let baseLen : ℕ := (M - 1) * c₁.right.length + cg.right.length
      have hbounds : ∀ j : Fin M,
          baseLen < (d j).right.length ∧ (d j).right.length < S.length := by
        intro j
        have hsp : (d j).left ++ (d j).right =
            (cg.left ++ listPow c₂.left (M - 1 - j.val) ++ listPow c₁.left j.val) ++
              c₁.left ++ w.val ++ c₁.right ++ (listPow c₁.right (M - 1) ++ cg.right) := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, Context.mul_right,
            hctxJ_left j, hctxJ_right j]
          have hpowM : listPow c₁.right M = c₁.right ++ listPow c₁.right (M - 1) := by
            have hM1 : M = (M - 1) + 1 := by omega
            conv_lhs => rw [hM1]
            exact listPow_succ _ _
          rw [hpowM]
          simp [List.append_assoc]
        obtain ⟨hlo, hhi⟩ := oneTurn_split_between hsp (hd_X j) (hd_Y j) hcall₁ hret₁
        have htot := congrArg List.length hsp
        simp only [List.length_append, listPow_length] at hlo hhi htot
        have hM_mul : M * c₁.right.length = (M - 1) * c₁.right.length + c₁.right.length := by
          have hM1 : M = (M - 1) + 1 := by omega
          conv_lhs => rw [hM1, Nat.add_mul, one_mul]
        have hSlen : S.length =
            c₁.left.length + w.val.length + c₁.right.length + (M - 1) * c₁.right.length +
              cg.right.length := by
          dsimp only [S]
          simp only [List.length_append, listPow_length, hM_mul]; omega
        exact ⟨by omega, by omega⟩
      have hrange : ∀ j : Fin M, (d j).right.length - baseLen < M - 1 := by
        intro j
        have ⟨hlo, hhi⟩ := hbounds j
        have hM_mul : M * c₁.right.length = (M - 1) * c₁.right.length + c₁.right.length := by
          have hM1 : M = (M - 1) + 1 := by omega
          conv_lhs => rw [hM1, Nat.add_mul, one_mul]
        have hSlen : S.length = baseLen + c₁.left.length + w.val.length + c₁.right.length := by
          dsimp only [S, baseLen]
          simp only [List.length_append, listPow_length, hM_mul]; omega
        dsimp only [M] at hhi ⊢; omega
      let fIdx : Fin M → Fin (M - 1) := fun j => ⟨(d j).right.length - baseLen, hrange j⟩
      have hcard : Fintype.card (Fin (M - 1)) < Fintype.card (Fin M) := by
        rw [Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨j₁, j₂, hj_ne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt fIdx hcard
      have hlen_eq : (d j₁).right.length = (d j₂).right.length := by
        have h1 := congrArg Fin.val hsame
        dsimp only [fIdx] at h1
        have := (hbounds j₁).1; have := (hbounds j₂).1; omega
      -- Both `(d j₁).right` and `(d j₂).right` are suffixes of `S` of the same length!
      have hd_suff : ∀ j : Fin M, (d j).right = S.drop (S.length - (d j).right.length) := by
        intro j
        have heq_j : (d j).left ++ (d j).right =
            (cg.left ++ listPow c₂.left (M - 1 - j.val) ++ listPow c₁.left j.val) ++ S := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, Context.mul_right,
            hctxJ_left j, hctxJ_right j]
          simp [S, List.append_assoc]
        have hrev := congrArg List.reverse heq_j
        simp only [List.reverse_append] at hrev
        have htk := congrArg (List.take (d j).right.length) hrev
        rw [show (d j).right.length = (d j).right.reverse.length by simp, List.take_left,
          List.take_append_of_le_length
            (by simp only [List.length_reverse]; exact le_of_lt (hbounds j).2)] at htk
        have hrev2 := congrArg List.reverse htk
        rw [List.reverse_reverse, List.reverse_take] at hrev2
        simpa using hrev2
      have hd_right_eq : (d j₁).right = (d j₂).right := by
        rw [hd_suff j₁, hd_suff j₂, hlen_eq]
      have hdd : ∀ j : Fin M, 0 < (d j).delta := by
        intro j
        obtain ⟨a, ha_m, ha_c⟩ := hcall₁
        have hmem : a ∈ (d j).left ++ (d j).right := by
          rw [hd_eq j, Context.apply_val, Context.mul_left, hctxJ_left j]
          simp [ha_m]
        exact delta_pos_of_mem_call (hd_X j) (hd_Y j) hmem ha_c
      have hleft_len_eq :=
        (hRG (d j₁) (hd_ctx j₁) (d j₂) (hd_ctx j₂) (hdd j₁) (hdd j₂)).2 hd_right_eq
      have htot_len : ∀ j : Fin M,
          (d j).left.length + (d j).right.length =
            cg.left.length + (M - 1 - j.val) * c₂.left.length + (j.val + 1) * c₁.left.length +
            w.val.length + M * c₁.right.length + cg.right.length := by
        intro j
        have := congrArg List.length (hd_eq j)
        rw [Context.apply_val, Context.mul_left, Context.mul_right,
          hctxJ_left j, hctxJ_right j] at this
        simp only [List.length_append, listPow_length] at this
        have hj1 : (j.val + 1) * c₁.left.length = j.val * c₁.left.length + c₁.left.length := by
          rw [Nat.add_mul, one_mul]
        omega
      have h1 := htot_len j₁
      have h2 := htot_len j₂
      have hjeq_z : ((j₁.val : ℤ) - j₂.val) * ((c₁.left.length : ℤ) - c₂.left.length) = 0 := by
        have hz1 : ((M - 1 - j₁.val) * c₂.left.length + (j₁.val + 1) * c₁.left.length : ℕ) =
            (M - 1 - j₂.val) * c₂.left.length + (j₂.val + 1) * c₁.left.length := by omega
        have hz2 : (((M - 1 - j₁.val) * c₂.left.length + (j₁.val + 1) * c₁.left.length : ℕ) : ℤ) =
            (((M - 1 - j₂.val) * c₂.left.length + (j₂.val + 1) * c₁.left.length : ℕ) : ℤ) := by
          exact_mod_cast hz1
        have hj1_le : j₁.val ≤ M - 1 := by omega
        have hj2_le : j₂.val ≤ M - 1 := by omega
        push_cast [Nat.cast_sub hj1_le, Nat.cast_sub hj2_le] at hz2
        linarith
      rcases mul_eq_zero.mp hjeq_z with hj0 | hl0
      · exact hj_ne (Fin.ext (by omega))
      · exact hne (by omega)

end Papers.arxiv_2302_13116
