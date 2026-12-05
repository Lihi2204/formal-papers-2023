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

public import Papers.arxiv_2302_13116.ExamplesSM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Headline Witnesses for `thm_main` and `corollary_OCA`

This module supplies concrete, non-degenerate intended-domain joint-hypothesis witnesses for every
branch of Theorem `thm main` (`thm_main`) and Corollary `corollary OCA` (`corollary_OCA`) of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* `oneTurnDyckVCA`: a 0-VCA accepting the infinite non-regular language $\{a^n b^n \mid n \ge 0\}$
  (`witness_corollary_OCA_inAC0`, `witness_thm_main_inAC0`).
* `parityVCA`: a 0-VCA accepting well-matched words with an even number of internal $c$ letters
  (`witness_corollary_OCA_modHard`, `witness_thm_main_modHard`).
* `sm12DVPA`: a DVPA recognizing the intermediate VPL $\mathsf{SM}_{1,2}$
  (`witness_thm_main_intermediate`).

## Main definitions

* `DyckTwo`, `dyckTwoVP`, `oneTurnDyckVCA`
* `ParityAlpha`, `parityVP`, `parityVCA`
* `sm12DVPA`

## Main results

* `oneTurnDyckVCA_language`, `witness_corollary_OCA_inAC0`, `witness_thm_main_inAC0`
* `parityVCA_language`, `witness_corollary_OCA_modHard`, `witness_thm_main_modHard`
* `sm12DVPA_language`, `witness_thm_main_intermediate`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Part 2: Non-Degenerate Headline Witnesses for `thm_main` and `corollary_OCA` -/

/-- Two-letter call/return alphabet `{a, b}` for the one-turn Dyck witness `{a^n b^n}`. -/
inductive DyckTwo : Type
  /-- Call symbol $a$. -/
  | a
  /-- Return symbol $b$. -/
  | b
  deriving DecidableEq, Repr

/-- Explicit `FinEnum` instance on `DyckTwo`. -/
instance instFinEnumDyckTwo : FinEnum DyckTwo :=
  FinEnum.ofList [.a, .b] fun x => by cases x <;> simp

/-- Visibly pushdown partition of `DyckTwo`: `a` is a call and `b` is a return. -/
@[expose] def dyckTwoVP : VPAlphabet DyckTwo where
  kind
    | .a => .call
    | .b => .ret

/-- Non-degenerate 0-VCA over `dyckTwoVP` accepting the infinite non-regular language
$\{a^n b^n \mid n \ge 0\}$. -/
def oneTurnDyckVCA : VCA dyckTwoVP 0 (Fin 3) where
  q0 := 0
  final q := decide (q ≠ 2)
  delta _ q x := match q.val, x with
    | 0, .a => 0
    | 0, .b => 1
    | 1, .b => 1
    | _, _ => 2

/-- Exact language accepted by `oneTurnDyckVCA`: $\{a^n b^n \mid n \ge 0\}$. -/
theorem oneTurnDyckVCA_language :
    oneTurnDyckVCA.language =
      { w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b } := by
  have hrun_dead : ∀ w n, oneTurnDyckVCA.run 2 n w = none ∨
      ∃ n', oneTurnDyckVCA.run 2 n w = some (2, n') := by
    intro w; induction w with
    | nil => intro n; exact Or.inr ⟨n, rfl⟩
    | cons x w ih =>
      intro n
      cases x with
      | a =>
        have hstep : oneTurnDyckVCA.step 2 n .a = some (2, n + 1) := rfl
        rw [VCA.run_cons, hstep, Option.bind_some]; exact ih (n + 1)
      | b =>
        cases n with
        | zero => left; rfl
        | succ n =>
          have hstep : oneTurnDyckVCA.step 2 (n + 1) .b = some (2, n) := rfl
          rw [VCA.run_cons, hstep, Option.bind_some]; exact ih n
  have hrun_one : ∀ w n q' n', oneTurnDyckVCA.run 1 n w = some (q', n') →
      q' ≠ 2 → w = List.replicate w.length .b ∧ n = n' + w.length ∧ q' = 1 := by
    intro w; induction w with
    | nil =>
      intro n q' n' h _
      simp only [VCA.run_nil, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, by simp [h.2], h.1.symm⟩
    | cons x w ih =>
      intro n q' n' h hq2
      cases x with
      | a =>
        have hstep : oneTurnDyckVCA.step 1 n .a = some (2, n + 1) := rfl
        rw [VCA.run_cons, hstep, Option.bind_some] at h
        rcases hrun_dead w (n + 1) with hnone | ⟨m, hm⟩
        · rw [hnone] at h; cases h
        · rw [hm] at h; injection h with hp; exact absurd (congrArg Prod.fst hp).symm hq2
      | b =>
        cases n with
        | zero =>
          have hstep : oneTurnDyckVCA.step 1 0 .b = none := rfl
          rw [VCA.run_cons, hstep] at h; cases h
        | succ n =>
          have hstep : oneTurnDyckVCA.step 1 (n + 1) .b = some (1, n) := rfl
          rw [VCA.run_cons, hstep, Option.bind_some] at h
          obtain ⟨hw, hn, hq⟩ := ih n q' n' h hq2
          exact ⟨by rw [List.length_cons, List.replicate_succ, ← hw], by simp; omega, hq⟩
  have hrun_zero : ∀ w n q' n', oneTurnDyckVCA.run 0 n w = some (q', n') →
      q' ≠ 2 → ∃ k m : ℕ, w = List.replicate k .a ++ List.replicate m .b ∧ n + k = n' + m := by
    intro w; induction w with
    | nil =>
      intro n q' n' h _
      simp only [VCA.run_nil, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨0, 0, rfl, by omega⟩
    | cons x w ih =>
      intro n q' n' h hq2
      cases x with
      | a =>
        have hstep : oneTurnDyckVCA.step 0 n .a = some (0, n + 1) := rfl
        rw [VCA.run_cons, hstep, Option.bind_some] at h
        obtain ⟨k, m, hw, hkm⟩ := ih (n + 1) q' n' h hq2
        exact ⟨k + 1, m, by rw [List.replicate_succ, List.cons_append, ← hw], by omega⟩
      | b =>
        cases n with
        | zero =>
          have hstep : oneTurnDyckVCA.step 0 0 .b = none := rfl
          rw [VCA.run_cons, hstep] at h; cases h
        | succ n =>
          have hstep : oneTurnDyckVCA.step 0 (n + 1) .b = some (1, n) := rfl
          rw [VCA.run_cons, hstep, Option.bind_some] at h
          obtain ⟨hw, hn, _⟩ := hrun_one w n q' n' h hq2
          exact ⟨0, w.length + 1, by simp [List.replicate_succ, ← hw], by omega⟩
  have hrun_an : ∀ n m : ℕ, oneTurnDyckVCA.run 0 m (List.replicate n .a) = some (0, m + n) := by
    intro n; induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      have hstep : oneTurnDyckVCA.step 0 m .a = some (0, m + 1) := rfl
      rw [List.replicate_succ, VCA.run_cons, hstep, Option.bind_some, ih (m + 1)]
      congr 2; omega
  have hrun_bn : ∀ (q : Fin 3) (hq : q = 0 ∨ q = 1) (n : ℕ),
      oneTurnDyckVCA.run q n (List.replicate n .b) = some (if n = 0 then q else 1, 0) := by
    intro q hq n; induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ]
      have hstep : oneTurnDyckVCA.step q (n + 1) .b = some (1, n) := by
        rcases hq with rfl | rfl <;> rfl
      simp only [VCA.run_cons, hstep]
      have ih1 := ih 1 (Or.inr rfl)
      cases n with
      | zero => simp
      | succ n => simpa using ih1
  have hwm_anbn : ∀ n : ℕ, WellMatched dyckTwoVP (List.replicate n .a ++ List.replicate n .b) := by
    intro n; induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ']
      simpa [List.append_assoc] using @WellMatched.wrap _ dyckTwoVP .a .b _ rfl rfl ih
  ext w
  rw [VCA.mem_language]
  constructor
  · rintro ⟨_, q', hfin, hrun⟩
    have hq2 : q' ≠ 2 := by simpa [oneTurnDyckVCA] using hfin
    obtain ⟨k, m, hw, hkm⟩ := hrun_zero w 0 q' 0 hrun hq2
    have hkeq : k = m := by omega
    exact ⟨k, by rw [hw, hkeq]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨hwm_anbn n, if n = 0 then 0 else 1, by split_ifs <;> decide, ?_⟩
    change oneTurnDyckVCA.run 0 0 (List.replicate n .a ++ List.replicate n .b) = _
    rw [VCA.run_append, hrun_an n 0, Nat.zero_add]
    exact hrun_bn 0 (Or.inl rfl) n

private theorem oneTurnDyck_ls_and_qa :
    IsLengthSynchronousVPL dyckTwoVP oneTurnDyckVCA.language ∧
    IsQuasiAperiodicVPL dyckTwoVP oneTurnDyckVCA.language := by
  have hmem : ∀ w, w ∈ oneTurnDyckVCA.language ↔
      ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b := fun w => by
    rw [oneTurnDyckVCA_language]; rfl
  have hno_ba : ∀ (w : List DyckTwo) (n : ℕ),
      w = List.replicate n .a ++ List.replicate n .b →
      ∀ (p q : List DyckTwo), w = p ++ [.b] ++ q → ∀ x ∈ q, x = .b := by
    intro w n hw p q hpq x hx
    have hlen : n ≤ p.length := by
      by_contra hlt
      have h1 := congrArg (fun l : List DyckTwo => l[p.length]?) (hw.symm.trans hpq)
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
      simp only [show p.length < n by omega, ↓reduceIte] at h1
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.singleton_append, List.getElem?_cons_zero] at h1
      cases h1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hidx : p.length + 1 + j < w.length := by rw [hpq]; simp; omega
    have h1 := congrArg (fun l : List DyckTwo => l[p.length + 1 + j]?) (hw.symm.trans hpq)
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.getElem?_replicate] at h1
    have hlt_b : p.length + 1 + j - n < n := by
      have : w.length = 2 * n := by rw [hw]; simp; omega
      omega
    simp only [hlt_b, ↓reduceIte] at h1
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show p.length + 1 + j - p.length = j + 1 by omega, List.singleton_append,
      List.getElem?_cons_succ, List.getElem?_eq_getElem hj] at h1
    exact (Option.some.inj h1).symm
  have hpure : ∀ (c : Context dyckTwoVP),
      (∃ χ : Context dyckTwoVP, ∃ w : WellMatchedWord dyckTwoVP,
        ((χ * (c * c)).apply w).val ∈ oneTurnDyckVCA.language) →
      (∀ x ∈ c.left, x = .a) ∧ (∀ x ∈ c.right, x = .b) := by
    intro c ⟨χ, w, hin⟩
    obtain ⟨n, hn⟩ := (hmem _).mp hin
    have hval : ((χ * (c * c)).apply w).val =
        χ.left ++ c.left ++ c.left ++ w.val ++ c.right ++ c.right ++ χ.right := by
      simp [Context.apply_val, List.append_assoc]
    constructor
    · intro x hx
      cases x with
      | a => rfl
      | b =>
        exfalso
        by_cases ha : DyckTwo.a ∈ c.left
        · obtain ⟨p₁, q₁, hq1⟩ := List.append_of_mem hx
          have hpq : ((χ * (c * c)).apply w).val =
              (χ.left ++ p₁) ++ [.b] ++ (q₁ ++ c.left ++ w.val ++ c.right ++ c.right ++ χ.right)
                := by
            rw [hval, hq1]; simp [List.append_assoc]
          have := hno_ba _ n hn _ _ hpq .a (by simp [ha])
          cases this
        · have hallb : ∀ y ∈ c.left, y = .b := fun y hy => by
            cases y with | a => exact absurd hy ha | b => rfl
          have hhd := c.wellMatched.prefix_heightDelta_nonneg c.left c.right rfl
          have hneg : heightDelta dyckTwoVP c.left = -(c.left.length : ℤ) := by
            have hrep : c.left = List.replicate c.left.length .b :=
              List.eq_replicate_iff.mpr ⟨rfl, hallb⟩
            rw [hrep]
            clear hallb hhd hrep
            induction c.left.length with
            | zero => simp [WellMatched.nil.heightDelta_eq_zero]
            | succ k ih =>
              rw [List.replicate_succ, heightDelta_cons, ih]
              simp [dyckTwoVP, VPAlphabet.letterDelta_eq]
          have hpos : 0 < c.left.length := List.length_pos_of_mem hx
          omega
    · intro x hx
      cases x with
      | b => rfl
      | a =>
        exfalso
        by_cases hb : DyckTwo.b ∈ c.right
        · obtain ⟨p₁, q₁, hq1⟩ := List.append_of_mem hb
          have hpq : ((χ * (c * c)).apply w).val =
              (χ.left ++ c.left ++ c.left ++ w.val ++ p₁) ++ [.b] ++
                (q₁ ++ c.right ++ χ.right) := by
            rw [hval, hq1]; simp [List.append_assoc]
          have := hno_ba _ n hn _ _ hpq .a (by simp [hx])
          cases this
        · have halla : ∀ y ∈ c.right, y = .a := fun y hy => by
            cases y with | a => rfl | b => exact absurd hy hb
          have hhd0 := c.wellMatched.heightDelta_eq_zero
          have hpref := c.wellMatched.prefix_heightDelta_nonneg c.left c.right rfl
          rw [heightDelta_append] at hhd0
          have hposR : heightDelta dyckTwoVP c.right = (c.right.length : ℤ) := by
            have hrep : c.right = List.replicate c.right.length .a :=
              List.eq_replicate_iff.mpr ⟨rfl, halla⟩
            rw [hrep]
            clear halla hhd0 hpref hrep
            induction c.right.length with
            | zero => simp [WellMatched.nil.heightDelta_eq_zero]
            | succ k ih => rw [List.replicate_succ, heightDelta_cons, ih]; simp [dyckTwoVP,
              VPAlphabet.letterDelta_eq]; omega
          have hpos : 0 < c.right.length := List.length_pos_of_mem hx
          omega
  have hpure_len : ∀ c : Context dyckTwoVP,
      (∀ x ∈ c.left, x = .a) → (∀ x ∈ c.right, x = .b) → c.left.length = c.right.length := by
    intro c ha hb
    have h0 := c.wellMatched.heightDelta_eq_zero
    rw [heightDelta_append] at h0
    have hL : heightDelta dyckTwoVP c.left = (c.left.length : ℤ) := by
      have hrep := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
      rw [hrep]; clear ha hrep h0
      induction c.left.length with
      | zero => simp [WellMatched.nil.heightDelta_eq_zero]
      | succ k ih => rw [List.replicate_succ, heightDelta_cons, ih]; simp [dyckTwoVP,
        VPAlphabet.letterDelta_eq]; omega
    have hR : heightDelta dyckTwoVP c.right = -(c.right.length : ℤ) := by
      have hrep := List.eq_replicate_iff.mpr ⟨rfl, hb⟩
      rw [hrep]; clear hb hrep h0
      induction c.right.length with
      | zero => simp [WellMatched.nil.heightDelta_eq_zero]
      | succ k ih =>
        rw [List.replicate_succ, heightDelta_cons, ih]
        simp [dyckTwoVP, VPAlphabet.letterDelta_eq]
    omega
  constructor
  · intro e he_reach he_idem c₁ hc₁ c₂ hc₂ _ _
    obtain ⟨r, g, hacc⟩ := he_reach
    obtain ⟨w, rfl⟩ := (syntacticHom_surjective dyckTwoVP oneTurnDyckVCA.language).1 r
    obtain ⟨χ, rfl⟩ := (syntacticHom_surjective dyckTwoVP oneTurnDyckVCA.language).2 g
    have hin : ∀ c : Context dyckTwoVP, (syntacticHom dyckTwoVP oneTurnDyckVCA.language).toFunO c =
      e →
        ((χ * (c * c)).apply w).val ∈ oneTurnDyckVCA.language := by
      intro c hc
      obtain ⟨_, F, hF⟩ := syntacticHom_recognizes (V := dyckTwoVP)
        (L := oneTurnDyckVCA.language)
        (fun _ hw => ((VCA.mem_language oneTurnDyckVCA).mp hw).1)
      obtain ⟨u, hu, heq⟩ := hacc
      have h1 : (syntacticHom dyckTwoVP oneTurnDyckVCA.language).toFunR
          ((χ * (c * c)).apply w) = (syntacticHom dyckTwoVP oneTurnDyckVCA.language).toFunR u := by
        rw [← (syntacticHom _ _).map_apply, map_mul, map_mul, hc, he_idem]
        exact heq.symm
      exact (hF _).mpr (h1 ▸ (hF u).mp hu)
    obtain ⟨ha1, hb1⟩ := hpure c₁ ⟨χ, w, hin c₁ hc₁⟩
    obtain ⟨ha2, hb2⟩ := hpure c₂ ⟨χ, w, hin c₂ hc₂⟩
    rw [hpure_len c₁ ha1 hb1, hpure_len c₂ ha2 hb2, mul_comm]
  · have hvpl : IsVPL dyckTwoVP oneTurnDyckVCA.language :=
      ⟨Fin 3 × Fin 1, Option (Fin 1), inferInstance, inferInstance, inferInstance, inferInstance,
        vcaToDVPA oneTurnDyckVCA, vcaToDVPA_language oneTurnDyckVCA⟩
    rw [← quasiCounterfree_iff_isQuasiAperiodicVPL hvpl]
    intro σ
    left; refine ⟨2, fun χ w => ?_⟩
    by_cases hσ1 : σ = 1
    · subst hσ1; simp
    · by_cases hreach : (∀ x ∈ σ.left, x = .a) ∧ (∀ x ∈ σ.right, x = .b)
      · obtain ⟨ha, hb⟩ := hreach
        have hlen := hpure_len σ ha hb
        have hσpos : 0 < σ.left.length := by
          by_contra h0
          have hL0 : σ.left = [] := List.length_eq_zero_iff.mp (by omega)
          have hR0 : σ.right = [] := List.length_eq_zero_iff.mp (by omega)
          exact hσ1 (Context.ext hL0 hR0)
        let mσ := σ.left.length
        have hσL : σ.left = List.replicate mσ .a := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
        have hσR : σ.right = List.replicate mσ .b := List.eq_replicate_iff.mpr ⟨hlen.symm, hb⟩
        have hpowL_all : ∀ k : ℕ, (σ ^ k).left = List.replicate (k * mσ) .a := by
          intro k; induction k with
          | zero => simp [Context.one_left]
          | succ k ih =>
            rw [pow_succ', Context.mul_left, ih, hσL, ← List.replicate_add]
            congr 1; ring
        have hpowR_all : ∀ k : ℕ, (σ ^ k).right = List.replicate (k * mσ) .b := by
          intro k; induction k with
          | zero => simp [Context.one_right]
          | succ k ih =>
            rw [pow_succ, Context.mul_right, ih, hσR, ← List.replicate_add]
            congr 1; ring
        have hctx_mem : ∀ k : ℕ, 1 ≤ k →
            (((χ * (σ ^ k)).apply w).val ∈ oneTurnDyckVCA.language ↔
              (∀ x ∈ χ.left, x = .a) ∧ (∀ x ∈ χ.right, x = .b) ∧
                w.val ∈ oneTurnDyckVCA.language) := by
          intro k hk
          have hkm_pos : 0 < k * mσ := Nat.mul_pos (by omega) hσpos
          have hval : ((χ * (σ ^ k)).apply w).val =
              χ.left ++ List.replicate (k * mσ) .a ++ w.val ++
                List.replicate (k * mσ) .b ++ χ.right := by
            simp [Context.apply_val, hpowL_all k, hpowR_all k, List.append_assoc]
          constructor
          · intro hin
            obtain ⟨n, hn⟩ := (hmem _).mp hin
            have ha_in : DyckTwo.a ∈ List.replicate (k * mσ) .a :=
              List.mem_replicate.mpr ⟨by omega, rfl⟩
            have hb_in : DyckTwo.b ∈ List.replicate (k * mσ) .b :=
              List.mem_replicate.mpr ⟨by omega, rfl⟩
            have hχL : ∀ x ∈ χ.left, x = .a := by
              intro x hx; cases x with
              | a => rfl
              | b =>
                exfalso
                obtain ⟨p₁, q₁, hq1⟩ := List.append_of_mem hx
                have hpq : ((χ * (σ ^ k)).apply w).val =
                    p₁ ++ [.b] ++ (q₁ ++ List.replicate (k * mσ) .a ++ w.val ++
                      List.replicate (k * mσ) .b ++ χ.right) := by
                  rw [hval, hq1]; simp [List.append_assoc]
                have := hno_ba _ n hn _ _ hpq .a (by simp [ha_in])
                cases this
            have hχR : ∀ x ∈ χ.right, x = .b := by
              intro x hx
              obtain ⟨p₁, q₁, hq1⟩ := List.append_of_mem hb_in
              have hpq : ((χ * (σ ^ k)).apply w).val =
                  (χ.left ++ List.replicate (k * mσ) .a ++ w.val ++ p₁) ++ [.b] ++
                    (q₁ ++ χ.right) := by
                rw [hval, hq1]; simp [List.append_assoc]
              exact hno_ba _ n hn _ _ hpq x (by simp [hx])
            refine ⟨hχL, hχR, ?_⟩
            have hχlen := hpure_len χ hχL hχR
            let mχ := χ.left.length
            have hχL_rep : χ.left = List.replicate mχ .a :=
              List.eq_replicate_iff.mpr ⟨rfl, hχL⟩
            have hχR_rep : χ.right = List.replicate mχ .b :=
              List.eq_replicate_iff.mpr ⟨hχlen.symm, hχR⟩
            rw [hval, hχL_rep, hχR_rep] at hn
            have htot_len := congrArg List.length hn
            simp only [List.length_append, List.length_replicate] at htot_len
            let q := n - (mχ + k * mσ)
            have hn_eq : n = (mχ + k * mσ) + q := by omega
            have h1 : List.replicate (mχ + k * mσ) .a ++
                (w.val ++ List.replicate (k * mσ + mχ) .b) =
                List.replicate (mχ + k * mσ) .a ++
                ((List.replicate q .a ++ List.replicate q .b) ++
                  List.replicate (k * mσ + mχ) .b) := by
              have hL' : List.replicate mχ .a ++ List.replicate (k * mσ) .a ++ w.val ++
                  List.replicate (k * mσ) .b ++ List.replicate mχ .b =
                  List.replicate (mχ + k * mσ) .a ++
                    (w.val ++ List.replicate (k * mσ + mχ) .b) := by
                simp only [List.replicate_add, List.append_assoc]
              have hR' : List.replicate n DyckTwo.a ++ List.replicate n DyckTwo.b =
                  List.replicate (mχ + k * mσ) DyckTwo.a ++
                  ((List.replicate q DyckTwo.a ++ List.replicate q DyckTwo.b) ++
                    List.replicate (k * mσ + mχ) DyckTwo.b) := by
                rw [hn_eq, List.replicate_add,
                  show mχ + k * mσ + q = q + (k * mσ + mχ) by omega,
                  List.replicate_add (m := q)]
                simp only [List.append_assoc]
              exact hL'.symm.trans (hn.trans hR')
            have hw_eq : w.val = List.replicate q .a ++ List.replicate q .b :=
              List.append_cancel_right (List.append_cancel_left h1)
            exact (hmem _).mpr ⟨q, hw_eq⟩
          · rintro ⟨hχL, hχR, hw_in⟩
            obtain ⟨q, hq⟩ := (hmem _).mp hw_in
            have hχlen := hpure_len χ hχL hχR
            let mχ := χ.left.length
            have hχL_rep : χ.left = List.replicate mχ .a :=
              List.eq_replicate_iff.mpr ⟨rfl, hχL⟩
            have hχR_rep : χ.right = List.replicate mχ .b :=
              List.eq_replicate_iff.mpr ⟨hχlen.symm, hχR⟩
            apply (hmem _).mpr
            refine ⟨mχ + k * mσ + q, ?_⟩
            rw [hval, hχL_rep, hχR_rep, hq]
            have h2 : List.replicate (mχ + k * mσ + q) DyckTwo.a ++
                List.replicate (mχ + k * mσ + q) DyckTwo.b =
                List.replicate mχ DyckTwo.a ++ List.replicate (k * mσ) DyckTwo.a ++
                (List.replicate q DyckTwo.a ++ List.replicate q DyckTwo.b) ++
                List.replicate (k * mσ) DyckTwo.b ++ List.replicate mχ DyckTwo.b := by
              rw [show mχ + k * mσ + q = (mχ + k * mσ) + q by omega, List.replicate_add,
                List.replicate_add]
              rw [show (mχ + k * mσ) + q = q + (k * mσ + mχ) by omega, List.replicate_add,
                List.replicate_add]
              simp only [List.append_assoc]
            exact h2.symm
        exact (hctx_mem 2 (by omega)).trans (hctx_mem 3 (by omega)).symm
      · have hnever : ∀ (χ' : Context dyckTwoVP) (w' : WellMatchedWord dyckTwoVP),
            ((χ' * (σ ^ 2)).apply w').val ∉ oneTurnDyckVCA.language := by
          intro χ' w' hin
          exact hreach (hpure σ ⟨χ', w', by simpa [sq] using hin⟩)
        constructor
        · intro h; exact absurd h (hnever χ w)
        · intro h
          have h3 : χ * (σ ^ 3) = (χ * σ) * (σ ^ 2) := by
            rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_assoc]
          rw [h3] at h
          exact absurd h (hnever (χ * σ) w)

/-- **Non-degenerate witness 1 (`corollary_OCA`, `.inAC0` branch)**: on the infinite non-regular
0-VCA `oneTurnDyckVCA` accepting $\{a^n b^n \mid n \ge 0\}$, `classifyVCA` outputs `.inAC0` and
`corollary_OCA` certifies `InAC0 E oneTurnDyckVCA.language`. -/
theorem witness_corollary_OCA_inAC0 (E : AlphabetEncoding DyckTwo) :
    classifyVCA oneTurnDyckVCA = .inAC0 ∧
    InAC0 E oneTurnDyckVCA.language ∧
    ∀ n : ℕ, List.replicate n .a ++ List.replicate n .b ∈ oneTurnDyckVCA.language := by
  have hcls : classifyVCA oneTurnDyckVCA = .inAC0 :=
    (classifyVCA_eq_inAC0_iff oneTurnDyckVCA).mpr oneTurnDyck_ls_and_qa
  have hcor := (corollary_OCA oneTurnDyckVCA E).1 hcls
  refine ⟨hcls, hcor, fun n => ?_⟩
  rw [oneTurnDyckVCA_language]
  exact ⟨n, rfl⟩

/-- **Non-degenerate witness 2 (`thm_main`, `.inAC0` branch)**: on `vcaToDVPA oneTurnDyckVCA`,
`classifyDVPA` outputs `.inAC0` and `thm_main` certifies
`InAC0 E (vcaToDVPA oneTurnDyckVCA).language`. -/
theorem witness_thm_main_inAC0 (E : AlphabetEncoding DyckTwo)
    (Esm : AlphabetEncoding SMAlphabet) :
    let : FinEnum (Option (Fin 1)) := finEnumOption
    classifyDVPA (vcaToDVPA oneTurnDyckVCA) = .inAC0 ∧
    InAC0 E (vcaToDVPA oneTurnDyckVCA).language := by
  let : FinEnum (Option (Fin 1)) := finEnumOption
  have hcls : classifyDVPA (vcaToDVPA oneTurnDyckVCA) = .inAC0 := by
    rw [classifyDVPA_eq_inAC0_iff, vcaToDVPA_language]
    exact oneTurnDyck_ls_and_qa
  exact ⟨hcls, (thm_main (vcaToDVPA oneTurnDyckVCA) E Esm).1 hcls⟩

/-- Four-letter visibly pushdown alphabet `{a (call), b (ret), c (int), d (int)}` for the parity
VCA witness. -/
inductive ParityAlpha : Type
  /-- Call symbol $a$. -/
  | a
  /-- Return symbol $b$. -/
  | b
  /-- Counted internal symbol $c$. -/
  | c
  /-- Uncounted internal symbol $d$. -/
  | d
  deriving DecidableEq, Repr

/-- Explicit `FinEnum` instance on `ParityAlpha`. -/
instance instFinEnumParityAlpha : FinEnum ParityAlpha :=
  FinEnum.ofList [.a, .b, .c, .d] fun x => by cases x <;> simp

/-- Visibly pushdown partition of `ParityAlpha`: `a` call, `b` return, `c` and `d` internal. -/
@[expose] def parityVP : VPAlphabet ParityAlpha where
  kind
    | .a => .call
    | .b => .ret
    | .c => .int
    | .d => .int

/-- Non-degenerate 0-VCA over `parityVP` accepting well-matched words with an even number of
internal `c` letters. -/
def parityVCA : VCA parityVP 0 (Fin 2) where
  q0 := 0
  final q := decide (q = 0)
  delta _ q x := if x = .c then 1 - q else q

/-- Exact language accepted by `parityVCA`: well-matched words with even `#c`. -/
theorem parityVCA_language :
    parityVCA.language = { w | WellMatched parityVP w ∧ w.count .c % 2 = 0 } := by
  have hrun : ∀ (w : List ParityAlpha) (hw : WellMatched parityVP w) (q : Fin 2) (n : ℕ),
      parityVCA.run q n w = some (if w.count .c % 2 = 0 then q else 1 - q, n) := by
    intro w hw
    induction hw with
    | nil => intro q n; simp [VCA.run_nil]
    | @int x hx =>
      intro q n
      have hcases : x = .c ∨ x = .d := by
        cases x <;> simp [parityVP, VPAlphabet.isInt_iff] at hx <;> simp
      rcases hcases with rfl | rfl
      · fin_cases q <;> rfl
      · fin_cases q <;> rfl
    | @wrap a' b' u ha hb hu ih =>
      intro q n
      have hae : a' = .a := by (cases a' <;> simp [parityVP, VPAlphabet.isCall_iff] at ha); rfl
      have hbe : b' = .b := by (cases b' <;> simp [parityVP, VPAlphabet.isRet_iff] at hb); rfl
      subst hae hbe
      have hstepA : parityVCA.step q n .a = some (q, n + 1) := rfl
      have hstepB : ∀ q', parityVCA.step q' (n + 1) .b = some (q', n) := fun _ => rfl
      rw [show [ParityAlpha.a] ++ u ++ [ParityAlpha.b] = .a :: (u ++ [.b]) by simp,
        VCA.run_cons, hstepA, Option.bind_some, VCA.run_append, ih q (n + 1)]
      simp [VCA.run_nil, VCA.run_cons, hstepB]
    | @append u v hu hv ihu ihv =>
      intro q n
      rw [VCA.run_append, ihu q n, Option.bind_some, ihv _ n]
      congr 2
      simp only [List.count_append]
      fin_cases q <;> by_cases h1 : u.count .c % 2 = 0 <;> by_cases h2 : v.count .c % 2 = 0 <;>
        simp [h1, h2] <;> omega
  ext w
  rw [VCA.mem_language]
  constructor
  · rintro ⟨hwm, q', hfin, hrun'⟩
    change parityVCA.run 0 0 w = some (q', 0) at hrun'
    rw [hrun w hwm 0 0] at hrun'
    injection hrun' with hp
    have hq : q' = (if w.count .c % 2 = 0 then (0 : Fin 2) else 1) := by
      simpa using (congrArg Prod.fst hp).symm
    have hq0 : q' = 0 := by simpa [parityVCA] using hfin
    refine ⟨hwm, ?_⟩
    by_contra hne
    simp [hne, hq0] at hq
  · rintro ⟨hwm, heven⟩
    refine ⟨hwm, 0, rfl, ?_⟩
    change parityVCA.run 0 0 w = some (0, 0)
    rw [hrun w hwm 0 0]
    simp [heven]

private theorem parityVCA_not_quasiAperiodic :
    ¬ IsQuasiAperiodicVPL parityVP parityVCA.language := by
  intro hqa
  let ψ := (syntacticHom parityVP parityVCA.language).toFunO
  let σc : Context parityVP := Context.ofLeft ⟨[.c], @WellMatched.int _ parityVP .c rfl⟩
  let σd : Context parityVP := Context.ofLeft ⟨[.d], @WellMatched.int _ parityVP .d rfl⟩
  let g0 := ψ σd
  let g1 := ψ σc
  have hmem : ∀ w, w ∈ parityVCA.language ↔ WellMatched parityVP w ∧ w.count .c % 2 = 0 :=
    fun w => by rw [parityVCA_language]; rfl
  have hg00 : g0 * g0 = g0 := by
    change ψ σd * ψ σd = ψ σd; rw [← map_mul, ← contextEquiv_iff_syntacticHom_eq]
    intro χ w
    rw [hmem, hmem]
    refine and_congr (iff_of_true ((χ * (σd * σd)).apply w).prop ((χ * σd).apply w).prop) ?_
    simp [Context.apply_val, σd]
  have hg01 : g0 * g1 = g1 := by
    change ψ σd * ψ σc = ψ σc; rw [← map_mul, ← contextEquiv_iff_syntacticHom_eq]
    intro χ w
    rw [hmem, hmem]
    refine and_congr (iff_of_true ((χ * (σd * σc)).apply w).prop ((χ * σc).apply w).prop) ?_
    simp [Context.apply_val, σc, σd]
  have hg10 : g1 * g0 = g1 := by
    change ψ σc * ψ σd = ψ σc; rw [← map_mul, ← contextEquiv_iff_syntacticHom_eq]
    intro χ w
    rw [hmem, hmem]
    refine and_congr (iff_of_true ((χ * (σc * σd)).apply w).prop ((χ * σc).apply w).prop) ?_
    simp [Context.apply_val, σc, σd]
  have hg11 : g1 * g1 = g0 := by
    change ψ σc * ψ σc = ψ σd; rw [← map_mul, ← contextEquiv_iff_syntacticHom_eq]
    intro χ w
    rw [hmem, hmem]
    refine and_congr (iff_of_true ((χ * (σc * σc)).apply w).prop ((χ * σd).apply w).prop) ?_
    simp only [Context.apply_val, Context.mul_left, Context.mul_right, σc, σd, Context.ofLeft_left,
      Context.ofLeft_right,
      List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil,
      beq_iff_eq, reduceCtorEq, zero_add, add_zero]
    omega
  have hgne : g0 ≠ g1 := by
    intro h
    have heqv := contextEquiv_iff_syntacticHom_eq.mpr h 1 1
    have hd_in : ((1 * σd).apply 1).val ∈ parityVCA.language :=
      (hmem _).mpr ⟨((1 * σd).apply 1).prop, by simp [σd]⟩
    have hc_in := heqv.mp hd_in
    have hcnt := ((hmem _).mp hc_in).2
    simp [σc] at hcnt
  have hgrp : IsGroupSubset ({g0,
    g1} : Set (syntacticExtAlgebra parityVP parityVCA.language).O) := by
    refine ⟨g0, Set.mem_insert _ _, ?_, ?_, ?_⟩
    · rintro x (rfl | hx) y (rfl | hy)
      · rw [hg00]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp hy, hg01]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff.mp hx, hg10]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy,
        hg11]; exact Set.mem_insert _ _
    · rintro x (rfl | hx)
      · exact ⟨hg00, hg00⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact ⟨hg01, hg10⟩
    · rintro x (rfl | hx)
      · exact ⟨g0, Set.mem_insert _ _, hg00, hg00⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact ⟨g1, Set.mem_insert_of_mem _ (Set.mem_singleton _), hg11, hg11⟩
  have hsub : ({g0, g1} : Set (syntacticExtAlgebra parityVP parityVCA.language).O) ⊆
      ψ '' contextOfLengths parityVP 1 0 := by
    rintro x (rfl | hx)
    · exact ⟨σd, ⟨rfl, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨σc, ⟨rfl, rfl⟩, rfl⟩
  exact hgne (hqa 1 0 {g0, g1} hsub hgrp (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- **Non-degenerate witness 3 (`corollary_OCA`, `.modHard` branch)**: on `parityVCA`,
`classifyVCA` outputs `.modHard d` with $d \ge 2$, $\mathsf{MOD}_d \le_{\mathrm{cd}} L(A)$,
and $L(A) \notin \mathsf{AC}^0$. -/
theorem witness_corollary_OCA_modHard (E : AlphabetEncoding ParityAlpha) :
    ∃ d : ℕ, classifyVCA parityVCA = .modHard d ∧ 2 ≤ d ∧
      CDReduces boolEncoding E (modLang d) parityVCA.language ∧ ¬ InAC0 E parityVCA.language := by
  obtain ⟨d, hd⟩ := (classifyVCA_isModHard_iff parityVCA).mpr (Or.inr parityVCA_not_quasiAperiodic)
  have hcor := (corollary_OCA parityVCA E).2 d hd
  exact ⟨d, hd, hcor.1, hcor.2.1, hcor.2.2⟩

/-- **Non-degenerate witness 4 (`thm_main`, `.modHard` branch)**: on `vcaToDVPA parityVCA`,
`classifyDVPA` outputs `.modHard d` with $d \ge 2$, $\mathsf{MOD}_d \le_{\mathrm{cd}} L(A)$,
and $L(A) \notin \mathsf{AC}^0$. -/
theorem witness_thm_main_modHard (E : AlphabetEncoding ParityAlpha)
    (Esm : AlphabetEncoding SMAlphabet) :
    let : FinEnum (Option (Fin 1)) := finEnumOption
    ∃ d : ℕ, classifyDVPA (vcaToDVPA parityVCA) = .modHard d ∧ 2 ≤ d ∧
      CDReduces boolEncoding E (modLang d) (vcaToDVPA parityVCA).language ∧
      ¬ InAC0 E (vcaToDVPA parityVCA).language := by
  let : FinEnum (Option (Fin 1)) := finEnumOption
  obtain ⟨d, hd⟩ := (classifyDVPA_isModHard_iff (vcaToDVPA parityVCA)).mpr
    (Or.inr (by rw [vcaToDVPA_language]; exact parityVCA_not_quasiAperiodic))
  have hmain := (thm_main (vcaToDVPA parityVCA) E Esm).2.1 d hd
  exact ⟨d, hd, hmain.1, hmain.2.1, hmain.2.2⟩

/-- Concrete DVPA recognizing the intermediate language $\mathsf{SM}_{1,2}$, obtained from
`smExtHom 1 2` via `extAlgebraToDVPA`. -/
def sm12DVPA : DVPA smVPAlphabet (SMElem 1) (Option (SMElem 1 × SMAlphabet)) :=
  extAlgebraToDVPA (smExtHom 1 2) (fun r => decide (r = .cs 0 ∨ r = .csPair 0))

/-- `sm12DVPA` accepts exactly $\mathsf{SM}_{1,2}$. -/
theorem sm12DVPA_language : sm12DVPA.language = smLang 1 2 := by
  rw [sm12DVPA, extAlgebraToDVPA_language]
  obtain ⟨hLwm, F, hF⟩ := example_L2_recognizes_sm12
  have hF_eq : F = { SMElem.cs 0, SMElem.csPair 0 } := by
    have hnil_mem : (1 : WellMatchedWord smVPAlphabet).val ∈ smLang 1 2 :=
      (smLang_mem_iff 1 2 _).mpr ⟨[], rfl⟩
    have h0F : SMElem.cs 0 ∈ F := by
      have := (hF 1).mp hnil_mem; rwa [map_one] at this
    have hab_wm : WellMatched smVPAlphabet [.a, .b1] := by
      simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil
    have hab_mem : ([SMAlphabet.a, .b1] : List SMAlphabet) ∈ smLang 1 2 :=
      (smLang_mem_iff 1 2 _).mpr ⟨[true], by simp [smPairWord_eq, smLeftBlock_eq]⟩
    have hpF : SMElem.csPair 0 ∈ F := by
      have h1 := (hF ⟨[.a, .b1], hab_wm⟩).mp hab_mem
      have h2 : (smExtHom 1 2).toFunR ⟨[.a, .b1], hab_wm⟩ = .csPair 0 := by
        have ha : smVPAlphabet.IsCall .a := rfl
        have hb1 : smVPAlphabet.IsRet .b1 := rfl
        have hcr : (⟨[.a, .b1], hab_wm⟩ : WellMatchedWord smVPAlphabet) =
            (Context.ofCallRet ha hb1).apply 1 :=
          WellMatchedWord.ext (by rw [Context.ofCallRet_apply]; rfl)
        rw [hcr, ← (smExtHom 1 2).map_apply, map_one]
        have ho : ((smExtHom 1 2).toFunO (Context.ofCallRet ha hb1)).1 = opSM 1 0 :=
          smExtHom_callRet_b1 1 2 ha hb1
        rw [ho]; rfl
      rwa [h2] at h1
    have hnot_c : SMElem.cs 1 ∉ F := by
      intro hmem
      have hc_eq : (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ =
        .cs 1 := by
        simpa using smExtHom_int 1 2 rfl
      have hc_in : ([SMAlphabet.c] : List SMAlphabet) ∈ smLang 1 2 :=
        (hF ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩).mpr (hc_eq.symm ▸ hmem)
      obtain ⟨bs, hbs⟩ := (smLang_mem_iff 1 2 _).mp hc_in
      cases bs with
      | nil => simp [smPairWord_eq] at hbs
      | cons b _ => cases b <;> simp [smPairWord_eq, smLeftBlock_eq] at hbs
    have hnot_cp1 : SMElem.csPair 1 ∉ F := by
      intro hmem
      have hw : WellMatched smVPAlphabet ([.c] ++ [.a, .b1]) :=
        .append (@WellMatched.int _ smVPAlphabet .c rfl) hab_wm
      have hev : (smExtHom 1 2).toFunR ⟨[.c] ++ [.a, .b1], hw⟩ = .csPair 1 := by
        have hmul : (smExtHom 1 2).toFunR ⟨[.c] ++ [.a, .b1], hw⟩ =
            (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ *
              (smExtHom 1 2).toFunR ⟨[.a, .b1], hab_wm⟩ :=
          (smExtHom 1 2).toFunR.map_mul ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩
            ⟨[.a, .b1], hab_wm⟩
        have hc1 : (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ =
          .cs 1 := by
          simpa using smExtHom_int 1 2 rfl
        have hab0 : (smExtHom 1 2).toFunR ⟨[.a, .b1], hab_wm⟩ = .csPair 0 := by
          have ha : smVPAlphabet.IsCall .a := rfl
          have hb1 : smVPAlphabet.IsRet .b1 := rfl
          have hcr : (⟨[.a, .b1], hab_wm⟩ : WellMatchedWord smVPAlphabet) =
              (Context.ofCallRet ha hb1).apply 1 :=
            WellMatchedWord.ext (by rw [Context.ofCallRet_apply]; rfl)
          rw [hcr, ← (smExtHom 1 2).map_apply, map_one]
          have ho : ((smExtHom 1 2).toFunO (Context.ofCallRet ha hb1)).1 = opSM 1 0 :=
            smExtHom_callRet_b1 1 2 ha hb1
          rw [ho]; rfl
        rw [hmul, hc1, hab0]; rfl
      have hin : ([SMAlphabet.c, .a, .b1] : List SMAlphabet) ∈ smLang 1 2 :=
        (hF ⟨[.c] ++ [.a, .b1], hw⟩).mpr (hev.symm ▸ hmem)
      obtain ⟨bs, hbs⟩ := (smLang_mem_iff 1 2 _).mp hin
      cases bs with
      | nil => simp [smPairWord_eq] at hbs
      | cons b _ => cases b <;> simp [smPairWord_eq, smLeftBlock_eq] at hbs
    have hnot_dead : SMElem.dead ∉ F := by
      intro hmem
      have hw : WellMatched smVPAlphabet [.c, .c] :=
        .append (@WellMatched.int _ smVPAlphabet .c rfl) (@WellMatched.int _ smVPAlphabet .c rfl)
      have hev : (smExtHom 1 2).toFunR ⟨[.c, .c], hw⟩ = .dead := by
        have hmul : (smExtHom 1 2).toFunR ⟨[.c, .c], hw⟩ =
            (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ *
              (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ :=
          (smExtHom 1 2).toFunR.map_mul ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩
            ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩
        have hc1 : (smExtHom 1 2).toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ =
          .cs 1 := by
          simpa using smExtHom_int 1 2 rfl
        rw [hmul, hc1]; rfl
      have hin : ([SMAlphabet.c, .c] : List SMAlphabet) ∈ smLang 1 2 :=
        (hF ⟨[.c, .c], hw⟩).mpr (hev.symm ▸ hmem)
      obtain ⟨bs, hbs⟩ := (smLang_mem_iff 1 2 _).mp hin
      cases bs with
      | nil => simp [smPairWord_eq] at hbs
      | cons b _ => cases b <;> simp [smPairWord_eq, smLeftBlock_eq] at hbs
    ext r
    cases r with
    | dead => simp [hnot_dead]
    | cs i => fin_cases i <;> simp [h0F, hnot_c]
    | csPair i => fin_cases i <;> simp [hpF, hnot_cp1]
  ext w
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hwm, hmem⟩
    exact (hF ⟨w, hwm⟩).mpr (by rw [hF_eq]; rcases hmem with h | h <;> simp [h])
  · intro hw
    have hwm := hLwm w hw
    have hm := (hF ⟨w, hwm⟩).mp hw
    rw [hF_eq] at hm
    refine ⟨hwm, ?_⟩
    rcases hm with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.mp h)

/-- **Non-degenerate witness 5 (`thm_main`, `.intermediate` branch)**: on `sm12DVPA` recognizing
$\mathsf{SM}_{1,2}$, `classifyDVPA` outputs `.intermediate Gs k l` satisfying the full third
branch of Theorem `thm main`. -/
theorem witness_thm_main_intermediate (Esm : AlphabetEncoding SMAlphabet) :
    let : FinEnum (Option (SMElem 1 × SMAlphabet)) := finEnumOption
    ∃ Gs k l, classifyDVPA sm12DVPA = .intermediate Gs k l ∧
      0 < Gs.length ∧
      (∀ i : Fin Gs.length, IntermediateVPL (upsilonVPAlphabet smVPAlphabet) Gs[i].language) ∧
      (∀ Eunion : AlphabetEncoding (Fin Gs.length ⊕ UpsilonAlpha SMAlphabet),
        CDEquiv Esm Eunion (smLang 1 2)
          (disjointUnionLang fun i : Fin Gs.length => Gs[i].language)) ∧
      0 < k ∧ 0 < l ∧ k ≠ l ∧ CDReduces Esm Esm (smLang k l) (smLang 1 2) := by
  let : FinEnum (Option (SMElem 1 × SMAlphabet)) := finEnumOption
  obtain ⟨Gs, k, l, hcls⟩ := (classifyDVPA_isIntermediate_iff sm12DVPA).mpr (by
    rw [sm12DVPA_language]
    exact ⟨sm12_weaklyLengthSynchronous, smLang_quasiAperiodic (by omega) (by omega),
      sm12_not_lengthSynchronous⟩)
  have hmain := (thm_main sm12DVPA Esm Esm).2.2 Gs k l hcls
  rw [sm12DVPA_language] at hmain
  exact ⟨Gs, k, l, hcls, hmain⟩

end Papers.arxiv_2302_13116
