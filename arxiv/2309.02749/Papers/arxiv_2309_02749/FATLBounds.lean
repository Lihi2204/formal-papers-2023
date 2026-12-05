module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.FATLDefs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 3): Linear Jumping Lower Bound and Separation

Theorem `omega2` (`main.tex:600-602`) and the separation corollary (`main.tex:604-606`) from
Section 5 of Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models
Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.equalABFATL`: 3-state FATL accepting `{w | |w|_a = |w|_b ≥ 1}`.

## Main results

* `fatl_equal_ab_jc_bigOmega` (Theorem `omega2`, `main.tex:600-602`): any FATL accepting
  `{w | |w|_a = |w|_b ≥ 1}` has `jc_M(n) ∈ Ω(n)`.
* `jcl_id_sdiff_jcl_one_nonempty` (Corollary, `main.tex:604-606`): `JCL(n) \ JCL(1) ≠ ∅`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Theorem `omega2` (`main.tex:600-602`) -/

section Omega2

variable {Q : Type*}

private lemma fatl_run_pure_true_zero {M : FATL Q Bool} {q f : Q} {s k : ℕ}
    (hr : M.Run (q, List.replicate s true) (f, []) k) : k = 0 := by
  generalize hc₁ : (q, List.replicate s true) = c₁ at hr
  generalize hc₂ : (f, ([] : List Bool)) = c₂ at hr
  induction hr generalizing q s with
  | refl => rfl
  | @reg _ c₂' _ k' hreg _ ih =>
    subst hc₁
    rcases c₂' with ⟨q₂, u₂⟩
    rw [FATL.regStep_iff] at hreg
    rcases hreg with ⟨a, y, h1, _, h2⟩
    simp only at h1 h2; subst h2
    cases s with
    | zero => simp at h1
    | succ s' =>
      simp only [List.replicate_succ, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ih rfl hc₂
  | @jump _ c₂' _ k' hjmp _ _ =>
    subst hc₁
    rw [FATL.jumpStep_iff] at hjmp
    rcases hjmp with ⟨x, a, y, hxne, h1, ha, htr, _⟩
    simp only at h1
    have ha_true : a = true :=
      List.eq_of_mem_replicate (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
    subst ha_true
    cases x with
    | nil => exact absurd rfl hxne
    | cons b x' =>
      have hb_true : b = true :=
        List.eq_of_mem_replicate (by rw [h1]; exact List.mem_append_left _ List.mem_cons_self)
      subst hb_true
      exact absurd ha ((M.isTranslucent_iff _ _).mp (htr true List.mem_cons_self) c₂'.1)

private lemma fatl_ab_decompose {M : FATL Q Bool} {q f : Q} {r s k : ℕ}
    (hr : M.Run (q, List.replicate r false ++ List.replicate s true) (f, []) k) :
    ∃ q' s', s' ≤ s ∧ s ≤ s' + k ∧ M.Run (q', List.replicate s' true) (f, []) 0 ∧
      ∀ s'', M.Run (q', List.replicate s'' true) (f, []) 0 →
        ∃ k', M.Run (q, List.replicate r false ++ List.replicate (s'' + (s - s')) true)
          (f, []) k' := by
  generalize hc₁ : (q, List.replicate r false ++ List.replicate s true) = c₁ at hr
  generalize hc₂ : (f, ([] : List Bool)) = c₂ at hr
  induction hr generalizing q r s with
  | refl =>
    subst hc₂
    rcases Prod.mk.inj hc₁ with ⟨rfl, hnil⟩
    have hlen : r + s = 0 := by
      have := congrArg List.length hnil
      simp at this; omega
    have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hr0; subst hs0
    refine ⟨q, 0, le_rfl, le_rfl, FATL.Run.refl _, fun s'' hs'' ↦ ⟨0, by simpa using hs''⟩⟩
  | @reg _ c₂' c₃' k' hreg hrest ih =>
    subst hc₁; subst hc₂
    rcases c₂' with ⟨q₂, u₂⟩
    cases r with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hreg ⊢
      have hk0 : k' = 0 := fatl_run_pure_true_zero (FATL.Run.reg hreg hrest)
      subst hk0
      refine ⟨q, s, le_rfl, le_rfl, FATL.Run.reg hreg hrest,
        fun s'' hs'' ↦ ⟨0, by simpa using hs''⟩⟩
    | succ r' =>
      rw [FATL.regStep_iff] at hreg
      rcases hreg with ⟨a, y, h1, ha, h2⟩
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simp only at h2; subst h2
      rcases ih rfl rfl with ⟨q', s', hle₁, hle₂, hrun', hlift⟩
      refine ⟨q', s', hle₁, hle₂, hrun', fun s'' hs'' ↦ ?_⟩
      rcases hlift s'' hs'' with ⟨k'', hr''⟩
      have hreg' : M.RegStep
          (q, List.replicate (r' + 1) false ++ List.replicate (s'' + (s - s')) true)
          (q₂, List.replicate r' false ++ List.replicate (s'' + (s - s')) true) :=
        (M.regStep_iff _ _).mpr ⟨false, _, rfl, ha, rfl⟩
      exact ⟨k'', FATL.Run.reg hreg' hr''⟩
  | @jump _ c₂' c₃' k' hjmp _ ih =>
    subst hc₁; subst hc₂
    rcases c₂' with ⟨q₂, u₂⟩
    rw [FATL.jumpStep_iff] at hjmp
    rcases hjmp with ⟨x, a, y, hxne, h1, ha, htr, h2⟩
    simp only at h1 h2; subst h2
    cases r with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at h1
      have ha_true : a = true := List.eq_of_mem_replicate (by rw [h1]; simp)
      subst ha_true
      cases x with
      | nil => exact absurd rfl hxne
      | cons b x' =>
        have hb_true : b = true := List.eq_of_mem_replicate (by rw [h1]; simp)
        subst hb_true
        exact absurd ha ((M.isTranslucent_iff _ _).mp (htr true List.mem_cons_self) q₂)
    | succ r' =>
      have hfalse_tr : M.IsTranslucent q false := by
        cases x with
        | nil => exact absurd rfl hxne
        | cons b x' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, _⟩
          exact htr false List.mem_cons_self
      have ha_true : a = true := by
        cases a with
        | false => exact absurd ha ((M.isTranslucent_iff _ _).mp hfalse_tr q₂)
        | true => rfl
      subst ha_true
      have hx_all_false : ∀ b ∈ x, b = false := by
        intro b hb
        cases b with
        | false => rfl
        | true => exact absurd ha ((M.isTranslucent_iff _ _).mp (htr true hb) q₂)
      have hx_rep : x = List.replicate x.length false :=
        List.eq_replicate_iff.mpr ⟨rfl, hx_all_false⟩
      have hx_len : x.length = r' + 1 := by
        have hle : x.length ≤ r' + 1 := by
          by_contra hgt
          have hlt : r' + 1 < x.length := Nat.lt_of_not_ge hgt
          have hget := congrArg (fun l : List Bool ↦ l[r' + 1]?) h1
          rw [List.getElem?_append_right (by simp), List.getElem?_append_left hlt] at hget
          have h1x : x[r' + 1]? = some false := by
            rw [List.getElem?_eq_getElem hlt]
            exact congrArg some (hx_all_false _ (List.getElem_mem hlt))
          rw [h1x] at hget
          cases s <;> simp at hget
        have hge : r' + 1 ≤ x.length := by
          by_contra hlt
          have hlt' : x.length < r' + 1 := Nat.lt_of_not_ge hlt
          have hget := congrArg (fun l : List Bool ↦ l[x.length]?) h1
          rw [List.getElem?_append_left (by simp [hlt']),
            List.getElem?_append_right le_rfl] at hget
          simp [hlt'] at hget
        omega
      have hx_eq : x = List.replicate (r' + 1) false := by rw [hx_rep, hx_len]
      subst hx_eq
      have htail : List.replicate s true = true :: y := List.append_cancel_left h1
      cases s with
      | zero => simp at htail
      | succ s₁ =>
        simp only [List.replicate_succ, List.cons.injEq] at htail
        rcases htail with ⟨_, hy⟩
        subst hy
        rcases ih rfl rfl with ⟨q', s', hle₁, hle₂, hrun', hlift⟩
        refine ⟨q', s', Nat.le_succ_of_le hle₁, by omega, hrun', fun s'' hs'' ↦ ?_⟩
        rcases hlift s'' hs'' with ⟨k'', hr''⟩
        have hsub : s'' + (s₁ + 1 - s') = (s'' + (s₁ - s')) + 1 := by omega
        rw [hsub]
        have hjmp' : M.JumpStep
            (q, List.replicate (r' + 1) false ++ List.replicate ((s'' + (s₁ - s')) + 1) true)
            (q₂, List.replicate (r' + 1) false ++ List.replicate (s'' + (s₁ - s')) true) :=
          (M.jumpStep_iff _ _).mpr
            ⟨List.replicate (r' + 1) false, true, List.replicate (s'' + (s₁ - s')) true,
              by simp, rfl, ha,
              fun b hb ↦ by rw [List.eq_of_mem_replicate hb]; exact hfalse_tr, rfl⟩
        exact ⟨k'' + 1, FATL.Run.jump hjmp' hr''⟩

private lemma fatl_pump_zero_run [Fintype Q] {M : FATL Q Bool} {q f : Q} {s : ℕ}
    (hs : Fintype.card Q < s) (hr : M.Run (q, List.replicate s true) (f, []) 0) :
    ∃ p > 0, M.Run (q, List.replicate (s + p) true) (f, []) 0 := by
  have hex_seq : ∀ {q₀ : Q} {n : ℕ}, M.Run (q₀, List.replicate n true) (f, []) 0 →
      ∃ st : Fin (n + 1) → Q, st 0 = q₀ ∧ st ⟨n, Nat.lt_succ_self _⟩ = f ∧
        ∀ i : Fin n, st i.succ ∈ M.trans (st i.castSucc) true := by
    intro q₀ n hrun
    induction n generalizing q₀ with
    | zero =>
      cases hrun with
      | refl => exact ⟨fun _ ↦ f, rfl, rfl, fun i ↦ Fin.elim0 i⟩
      | reg h => rw [FATL.regStep_iff] at h; rcases h with ⟨_, _, h1, _, _⟩; cases h1
    | succ n ih =>
      cases hrun with
      | @reg _ c₂ _ _ hreg hrest =>
        rcases c₂ with ⟨q₁, u₁⟩
        rw [FATL.regStep_iff] at hreg
        rcases hreg with ⟨a, y, h1, ha, h2⟩
        simp only [List.replicate_succ, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        simp only at h2; subst h2
        rcases ih hrest with ⟨st, h0, hend, hstep⟩
        refine ⟨Fin.cons q₀ st, rfl, hend, fun i ↦ Fin.cases ?_ (fun j ↦ hstep j) i⟩
        simpa [h0] using ha
  have hbuild : ∀ {q₁ q₂ : Q} {m : ℕ} (st : Fin (m + 1) → Q),
      st 0 = q₁ → st ⟨m, Nat.lt_succ_self _⟩ = q₂ →
      (∀ i : Fin m, st i.succ ∈ M.trans (st i.castSucc) true) →
      ∀ tail, M.Run (q₁, List.replicate m true ++ tail) (q₂, tail) 0 := by
    intro q₁ q₂ m
    induction m generalizing q₁ with
    | zero =>
      intro st h0 hend _ tail
      have : q₁ = q₂ := h0.symm.trans hend
      subst this
      exact FATL.Run.refl _
    | succ m ih =>
      intro st h0 hend hstep tail
      have h1 : st (1 : Fin (m + 2)) ∈ M.trans q₁ true := by simpa [h0] using hstep 0
      have hrest := ih (fun i ↦ st i.succ) rfl hend (fun i ↦ hstep i.succ) tail
      have hreg : M.RegStep (q₁, List.replicate (m + 1) true ++ tail)
          (st 1, List.replicate m true ++ tail) :=
        (M.regStep_iff _ _).mpr ⟨true, List.replicate m true ++ tail, rfl, h1, rfl⟩
      exact FATL.Run.reg hreg hrest
  rcases hex_seq hr with ⟨st, h0, hend, hstep⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (s + 1)) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt st hcard with ⟨i, j, hij, hst_eq⟩
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hst_eq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  let p := j.val - i.val
  have hp : 0 < p := by omega
  have hseg : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s) (tail : List Bool),
      M.Run (st ⟨a, by omega⟩, List.replicate (b - a) true ++ tail)
        (st ⟨b, by omega⟩, tail) 0 := by
    intro a b hab hb tail
    refine hbuild (fun t : Fin (b - a + 1) ↦ st ⟨a + t.val, by omega⟩)
      rfl
      (congrArg st (Fin.ext (by dsimp; omega)))
      (fun t ↦ ?_) tail
    have ht := hstep ⟨a + t.val, by omega⟩
    have h1 : (⟨a + t.val, by omega⟩ : Fin s).castSucc = ⟨a + t.val, by omega⟩ := rfl
    have h2 : (⟨a + t.val, by omega⟩ : Fin s).succ = ⟨a + (t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [h1, h2] using ht
  have r1 := hseg 0 i.val (Nat.zero_le _) (by omega) (List.replicate (p + (s - i.val)) true)
  have r2 := hseg i.val j.val (le_of_lt hlt) (by omega) (List.replicate (s - i.val) true)
  have r3 := hseg i.val s (by omega) le_rfl []
  have hsum : i.val + (p + (s - i.val)) = s + p := by omega
  have hcomb := (r1.trans (by
    rw [show p + (s - i.val) = (j.val - i.val) + (s - i.val) from rfl, List.replicate_add]
    exact r2)).trans (by
      have heq : st ⟨j.val, by omega⟩ = st ⟨i.val, by omega⟩ := hst_eq.symm
      rw [heq, ← List.append_nil (List.replicate (s - i.val) true)]
      exact r3)
  refine ⟨p, hp, ?_⟩
  rw [show st ⟨0, by omega⟩ = q from h0, show st ⟨s, by omega⟩ = f from hend,
    Nat.sub_zero, ← List.replicate_add, hsum] at hcomb
  simpa using hcomb

/-- **Theorem `omega2` (`main.tex:600-602`)**: If an FATL `M` accepts `{w | |w|_a = |w|_b ≥ 1}`,
then `jc_M(n) ∈ Ω(n)`. -/
theorem fatl_equal_ab_jc_bigOmega [Finite Q] (M : FATL Q Bool)
    (hL : M.language = langEqualAB) :
    IsBigOmega M.jc id := by
  let _ := Fintype.ofFinite Q
  rw [isBigOmega_iff]
  refine ⟨4, by omega, fun N ↦ ?_⟩
  let m := max N (2 * Fintype.card Q + 1)
  have hm_ge : 2 * Fintype.card Q + 1 ≤ m := le_max_right _ _
  have hm_N : N ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := le_trans (by omega) hm_ge
  have h2m_ge : N ≤ 2 * m := le_trans hm_N (by omega)
  refine ⟨2 * m, h2m_ge, Nat.mul_pos (by decide) hm1, ?_⟩
  let w : List Bool := List.replicate m false ++ List.replicate m true
  have hw_len : w.length = 2 * m := by simp [w]; omega
  have hw_mem : w ∈ M.language := by
    rw [hL, mem_langEqualAB_iff]
    simp only [w, List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    exact ⟨hm1, trivial⟩
  rcases M.exists_run_jcWord hw_mem with ⟨f, hf, hr⟩
  rcases fatl_ab_decompose hr with ⟨q', s', hs'_le, hm_le, hrun', hlift⟩
  have hs'_bound : s' ≤ Fintype.card Q := by
    by_contra hgt
    rcases fatl_pump_zero_run (Nat.lt_of_not_ge hgt) hrun' with ⟨p, hp, hpump⟩
    rcases hlift (s' + p) hpump with ⟨k', hr'⟩
    have hmem' : List.replicate m false ++ List.replicate (s' + p + (m - s')) true ∈
        langEqualAB := by
      rw [← hL, M.mem_language_iff]
      exact ⟨f, hf, k', hr'⟩
    rw [mem_langEqualAB_iff] at hmem'
    simp only [List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hmem'
    omega
  have hjc_le : M.jcWord w ≤ M.jc (2 * m) := by
    rw [← hw_len]; exact M.jcWord_le_jc w
  dsimp only [id]
  omega

end Omega2

/-! ### Corollary (`main.tex:604-606`): `JCL(n) \ JCL(1) ≠ ∅` -/

/-- A 3-state FATL accepting `langEqualAB = {w | |w|_a = |w|_b ≥ 1}`. -/
def equalABFATL : FATL (Fin 3) Bool where
  start := 0
  accept := {2}
  trans
    | 0, false => {1}
    | 1, true => {2}
    | 2, false => {1}
    | _, _ => ∅

private lemma equalABFATL_sound {q : Fin 3} {w : List Bool} {k : ℕ}
    (hr : equalABFATL.Run (q, w) (2, []) k) :
    (q = 0 → 1 ≤ w.count false ∧ w.count false = w.count true) ∧
    (q = 1 → w.count true = w.count false + 1) ∧
    (q = 2 → w.count false = w.count true) := by
  generalize hc₁ : (q, w) = c₁ at hr
  generalize hc₂ : ((2 : Fin 3), ([] : List Bool)) = c₂ at hr
  induction hr generalizing q w with
  | refl =>
    rw [← hc₁] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
    exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), (fun _ ↦ rfl)⟩
  | @reg _ c₂' _ _ hreg _ ih =>
    subst hc₁
    rcases c₂' with ⟨q₂, u₂⟩
    rw [FATL.regStep_iff] at hreg
    rcases hreg with ⟨a, y, h1, ha, h2⟩
    simp only at h1 h2; subst h1; subst h2
    rcases ih rfl hc₂ with ⟨_, h1', h2'⟩
    fin_cases q <;> cases a <;>
      simp only [equalABFATL, Set.mem_empty_iff_false] at ha
    · subst ha
      refine ⟨(fun _ ↦ ?_), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      have := h1' rfl
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      omega
    · subst ha
      refine ⟨(fun h ↦ by cases h), (fun _ ↦ ?_), (fun h ↦ by cases h)⟩
      have := h2' rfl
      simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      omega
    · subst ha
      refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), (fun _ ↦ ?_)⟩
      have := h1' rfl
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      omega
  | @jump _ c₂' _ _ hjmp _ ih =>
    subst hc₁
    rcases c₂' with ⟨q₂, u₂⟩
    rw [FATL.jumpStep_iff] at hjmp
    rcases hjmp with ⟨x, a, y, _, h1, ha, _, h2⟩
    simp only at h1 h2; subst h1; subst h2
    rcases ih rfl hc₂ with ⟨_, h1', h2'⟩
    fin_cases q <;> cases a <;>
      simp only [equalABFATL, Set.mem_empty_iff_false] at ha
    · subst ha
      refine ⟨(fun _ ↦ ?_), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      have := h1' rfl
      simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.false_eq_true,
        ↓reduceIte] at this ⊢
      omega
    · subst ha
      refine ⟨(fun h ↦ by cases h), (fun _ ↦ ?_), (fun h ↦ by cases h)⟩
      have := h2' rfl
      simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.true_eq_false,
        ↓reduceIte] at this ⊢
      omega
    · subst ha
      refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), (fun _ ↦ ?_)⟩
      have := h1' rfl
      simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.false_eq_true,
        ↓reduceIte] at this ⊢
      omega

private lemma split_first_eq (c : Bool) {w : List Bool} (h : c ∈ w) :
    ∃ x y, w = x ++ c :: y ∧ ∀ b ∈ x, b ≠ c := by
  induction w with
  | nil => cases h
  | cons a rest ih =>
    by_cases ha : a = c
    · subst ha; exact ⟨[], rest, rfl, fun _ h' ↦ by cases h'⟩
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact absurd rfl ha
      · rcases ih hrest with ⟨x, y, rfl, hx⟩
        refine ⟨a :: x, y, rfl, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact hx b hb'

private lemma equalABFATL_step_delete (q q' : Fin 3) (c : Bool) (w : List Bool)
    (hc : c ∈ w) (htrans : q' ∈ equalABFATL.trans q c)
    (htr : ∀ b, b ≠ c → equalABFATL.IsTranslucent q b) :
    ∃ w', w'.count c + 1 = w.count c ∧ (∀ d, d ≠ c → w'.count d = w.count d) ∧
      equalABFATL.Step (q, w) (q', w') := by
  rcases split_first_eq c hc with ⟨x, y, rfl, hx⟩
  refine ⟨x ++ y, ?_, ?_, ?_⟩
  · simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
  · intro d hd
    have hbeq : (c == d) = false := beq_false_of_ne (Ne.symm hd)
    simp only [List.count_append, List.count_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [FATL.step_iff, FATL.regStep_iff, FATL.jumpStep_iff]
    cases x with
    | nil => exact Or.inl ⟨c, y, rfl, htrans, rfl⟩
    | cons a x' =>
      exact Or.inr ⟨a :: x', c, y, List.cons_ne_nil _ _, rfl, htrans,
        fun b hb ↦ htr b (hx b hb), rfl⟩

/-- `equalABFATL` accepts exactly `langEqualAB = {w | |w|_a = |w|_b ≥ 1}`. -/
theorem equalABFATL_language : equalABFATL.language = langEqualAB := by
  ext w
  rw [equalABFATL.mem_language_iff, mem_langEqualAB_iff]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    have hf2 : f = 2 := hf
    subst hf2
    exact (equalABFATL_sound hr).1 rfl
  · rintro ⟨hge1, heq⟩
    suffices h2 : ∀ n (u : List Bool) (q : Fin 3), (q = 0 ∨ q = 2) →
        u.count false = n → u.count true = n → (q = 0 → 1 ≤ n) →
        Relation.ReflTransGen equalABFATL.Step (q, u) (2, []) by
      rcases FATL.exists_run_of_reflTransGen (h2 (w.count false) w 0 (Or.inl rfl) rfl heq.symm
        (fun _ ↦ hge1)) with ⟨k, hk⟩
      exact ⟨2, rfl, k, hk⟩
    intro n
    induction n with
    | zero =>
      intro u q hq hf ht h0
      rcases hq with rfl | rfl
      · exact absurd (h0 rfl) (by omega)
      · have hu : u = [] := by
          cases u with
          | nil => rfl
          | cons b rest =>
            cases b
            · simp at hf
            · simp at ht
        subst hu
        exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro u q hq hf ht _
      have hmem_f : false ∈ u := List.count_pos_iff.mp (by omega)
      have htr_q : ∀ b, b ≠ false → equalABFATL.IsTranslucent q b := by
        intro b hb
        rw [FATL.isTranslucent_iff]
        intro p hp
        cases b
        · exact absurd rfl hb
        · rcases hq with rfl | rfl <;> simp [equalABFATL] at hp
      have htrans_q : (1 : Fin 3) ∈ equalABFATL.trans q false := by
        rcases hq with rfl | rfl <;> rfl
      rcases equalABFATL_step_delete q 1 false u hmem_f htrans_q htr_q with
        ⟨u₁, hf₁, ht₁, hstep₁⟩
      have htu₁ : u₁.count true = n + 1 := by rw [ht₁ true (by decide), ht]
      have hmem_t : true ∈ u₁ := List.count_pos_iff.mp (by omega)
      have htr_1 : ∀ b, b ≠ true → equalABFATL.IsTranslucent 1 b := by
        intro b hb
        rw [FATL.isTranslucent_iff]
        intro p hp
        cases b
        · simp [equalABFATL] at hp
        · exact absurd rfl hb
      rcases equalABFATL_step_delete 1 2 true u₁ hmem_t rfl htr_1 with
        ⟨u₂, ht₂, hf₂, hstep₂⟩
      have hfu₂ : u₂.count false = n := by rw [hf₂ false (by decide)]; omega
      have htu₂ : u₂.count true = n := by omega
      exact Relation.ReflTransGen.head hstep₁
        (Relation.ReflTransGen.head hstep₂ (ih u₂ 2 (Or.inr rfl) hfu₂ htu₂ (fun h ↦ by cases h)))

/-- **Corollary (`main.tex:604-606`)**: `JCL(n) \ JCL(1) ≠ ∅`. -/
theorem jcl_id_sdiff_jcl_one_nonempty :
    (JCL (V := Bool) id \ JCL (V := Bool) (fun _ ↦ 1)).Nonempty := by
  refine ⟨langEqualAB, ?_, ?_⟩
  · rw [mem_jcl_iff]
    refine ⟨Fin 3, inferInstance, equalABFATL, equalABFATL_language, ?_⟩
    exact IsBigO.of_le (fun n ↦ equalABFATL.jc_le_self n)
  · rw [jcl_one_eq_reg]
    exact not_isRegular_langEqualAB

end Papers.arxiv_2309_02749
