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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2309_02749.PDAEquiv
public import Papers.arxiv_2309_02749.EFADefs
import Papers.arxiv_2309_02749.EFAGoldstine
import Papers.arxiv_2309_02749.EFABinCount

/-!
# Section 3 (Part 6): Sublinear Degree of Non-Regularity (`DNREG(√n)` and `DNREG(log n)`)

Formalization of Theorem `radical` (`main.tex:300-303`) of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`):
both `DNREG(√n)` and `DNREG(log n)` contain non-regular context-free languages.

## Main results

* `Papers.arxiv_2309_02749.efa_multInt_mem_push_f`: every finite-state EFA over
  `Multiplicative ℤ` with `gmc_A ∈ O(f)` is simulated by a finite-state 1-counter PDA accepting by
  final states with `push_P(w) ≤ gmc_A(w)` for every word `w`, hence `L(A) ∈ PUSH_f(f)`.
* `Papers.arxiv_2309_02749.efa_multInt_mem_dnreg`: consequently `L(A) ∈ DNREG(f)`.
* `Papers.arxiv_2309_02749.exists_nonregular_mem_dnreg_sqrt`: `DNREG(√n)` contains a non-regular
  language (witnessed by the Goldstine language).
* `Papers.arxiv_2309_02749.exists_nonregular_mem_dnreg_log`: `DNREG(log n)` contains a non-regular
  language (witnessed by the binary-counter mismatch language).
* `Papers.arxiv_2309_02749.dnreg_sqrt_and_log_contain_nonregular` (Theorem `radical`,
  `main.tex:300-303`): combined statement.
-/

public section

namespace Papers.arxiv_2309_02749

section EFAToPDA

private def signedVal (sign : Bool) (n : ℕ) : ℤ :=
  if sign then (n : ℤ) else -(n : ℤ)

private lemma signedVal_zero (sign : Bool) : signedVal sign 0 = 0 := by
  cases sign <;> simp [signedVal]

private lemma signedVal_succ (sign : Bool) (n : ℕ) :
    signedVal sign (n + 1) = signedVal sign 1 + signedVal sign n := by
  cases sign <;> simp only [signedVal, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma signedVal_of_int (d : ℤ) :
    signedVal (decide (0 < d)) d.natAbs = d := by
  by_cases h : 0 < d
  · simp only [signedVal, decide_eq_true h, ↓reduceIte]
    exact Int.natAbs_of_nonneg (le_of_lt h)
  · simp only [signedVal, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    have hle : d ≤ 0 := le_of_not_gt h
    have := Int.ofNat_natAbs_of_nonpos hle
    omega

private def counterStack (z : ℤ) : List (Option Bool) :=
  if 0 ≤ z then List.replicate z.toNat (some true) ++ [none]
  else List.replicate (-z).toNat (some false) ++ [none]

private lemma counterStack_zero : counterStack 0 = [none] := by
  simp [counterStack]

private lemma counterStack_signed_succ (sign : Bool) (r : ℕ) :
    List.replicate (r + 1) (some sign) ++ [none] = counterStack (signedVal sign (r + 1)) := by
  cases sign
  · have hneg : ¬ (0 : ℤ) ≤ -((r + 1 : ℕ) : ℤ) := by omega
    unfold counterStack signedVal
    simp only [Bool.false_eq_true, ↓reduceIte, hneg, neg_neg, Int.toNat_natCast]
  · have hpos : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by omega
    unfold counterStack signedVal
    simp only [↓reduceIte, hpos, Int.toNat_natCast]

private lemma counterStack_eq_cons_none {z : ℤ} {rest : List (Option Bool)}
    (h : counterStack z = none :: rest) : z = 0 ∧ rest = [] := by
  unfold counterStack at h
  split_ifs at h with hz
  · cases hn : z.toNat with
    | zero =>
      rw [hn] at h
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨by omega, h.symm⟩
    | succ k =>
      rw [hn, List.replicate_succ, List.cons_append] at h
      cases h
  · cases hn : (-z).toNat with
    | zero => omega
    | succ k =>
      rw [hn, List.replicate_succ, List.cons_append] at h
      cases h

private lemma counterStack_eq_cons_some {z : ℤ} {b : Bool} {rest : List (Option Bool)}
    (h : counterStack z = some b :: rest) :
    (b = true ∧ 0 < z ∧ rest = counterStack (z - 1)) ∨
    (b = false ∧ z < 0 ∧ rest = counterStack (z + 1)) := by
  unfold counterStack at h
  split_ifs at h with hz
  · cases hn : z.toNat with
    | zero =>
      rw [hn, List.replicate_zero, List.nil_append] at h
      cases h
    | succ k =>
      rw [hn] at h
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      rcases h with ⟨hb, rfl⟩
      left
      refine ⟨hb.symm, by omega, ?_⟩
      have h1 : 0 ≤ z - 1 := by omega
      have h2 : (z - 1).toNat = k := by omega
      unfold counterStack
      rw [ite_eq_left h1, h2]
  · cases hn : (-z).toNat with
    | zero => omega
    | succ k =>
      rw [hn] at h
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      rcases h with ⟨hb, rfl⟩
      right
      refine ⟨hb.symm, by omega, ?_⟩
      by_cases hk : k = 0
      · subst hk
        have hz1 : z = -1 := by omega
        subst hz1; simp [counterStack]
      · have h1 : ¬ (0 : ℤ) ≤ z + 1 := by omega
        have h2 : (-(z + 1)).toNat = k := by omega
        unfold counterStack
        rw [ite_eq_right h1, h2]

private lemma counterStack_push_same {z : ℤ} {sign : Bool} {rest : List (Option Bool)}
    (h : counterStack z = some sign :: rest) (r : ℕ) :
    List.replicate (r + 2) (some sign) ++ rest = counterStack (z + signedVal sign (r + 1)) := by
  rcases counterStack_eq_cons_some h with ⟨rfl, hz, rfl⟩ | ⟨rfl, hz, rfl⟩
  · have h1 : 0 ≤ z - 1 := by omega
    have h2 : 0 ≤ z + ((r + 1 : ℕ) : ℤ) := by omega
    have h3 : (z + ((r + 1 : ℕ) : ℤ)).toNat = (r + 2) + (z - 1).toNat := by omega
    unfold counterStack signedVal
    rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_left h2, h3, ← List.append_assoc,
      ← List.replicate_add]
  · have h2 : ¬ (0 : ℤ) ≤ z + -((r + 1 : ℕ) : ℤ) := by omega
    have h3 : (-(z + -((r + 1 : ℕ) : ℤ))).toNat = (r + 2) + (-(z + 1)).toNat := by omega
    by_cases hz1 : z = -1
    · subst hz1
      unfold counterStack signedVal
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega : (0 : ℤ) ≤ -1 + 1), ite_eq_right h2, h3]
      simp
    · have h1 : ¬ (0 : ℤ) ≤ z + 1 := by omega
      unfold counterStack signedVal
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right h1, ite_eq_right h2, h3, ← List.append_assoc, ← List.replicate_add]

private lemma counterStack_pop_opp {z : ℤ} {sign : Bool} {rest : List (Option Bool)}
    (h : counterStack z = some (!sign) :: rest) :
    rest = counterStack (z + signedVal sign 1) := by
  rcases counterStack_eq_cons_some h with ⟨hb, hz, rfl⟩ | ⟨hb, hz, rfl⟩
  · cases sign
    · simp only [signedVal, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp at hb
  · cases sign
    · simp at hb
    · simp only [signedVal, ↓reduceIte]; rfl

private def efaMaxDelta {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ)) : ℕ :=
  Finset.univ.sup fun p : Q × V ↦
    (A.trans p.1 p.2).sup fun qm ↦ (Multiplicative.toAdd qm.2).natAbs

private lemma natAbs_le_efaMaxDelta {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ)) {q s : Q} {a : V} {m : Multiplicative ℤ}
    (htr : (s, m) ∈ A.trans q a) :
    (Multiplicative.toAdd m).natAbs ≤ efaMaxDelta A := by
  unfold efaMaxDelta
  have h1 : (Multiplicative.toAdd m).natAbs ≤
      (A.trans q a).sup fun qm ↦ (Multiplicative.toAdd qm.2).natAbs :=
    Finset.le_sup (f := fun qm : Q × Multiplicative ℤ ↦ (Multiplicative.toAdd qm.2).natAbs) htr
  exact le_trans h1 (Finset.le_sup (f := fun p : Q × V ↦
    (A.trans p.1 p.2).sup fun qm ↦ (Multiplicative.toAdd qm.2).natAbs) (Finset.mem_univ (q, a)))

private noncomputable def efaToPDA {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ)) :
    PDA (Option (Q ⊕ (Q × Bool × Fin (efaMaxDelta A + 1)))) V (Option Bool) where
  start := some (Sum.inl A.start)
  initStack := none
  accept := {none}
  trans st a sym := by
    classical
    exact match st, a with
    | none, _ => ∅
    | some (Sum.inl q), none =>
        if sym = none ∧ q ∈ A.accept then {(none, [none])} else ∅
    | some (Sum.inl q), some x =>
        (A.trans q x).attach.image fun p ↦
          let s : Q := p.1.1
          let d : ℤ := Multiplicative.toAdd p.1.2
          if d = 0 then (some (Sum.inl s), [sym])
          else
            let hle : d.natAbs < efaMaxDelta A + 1 :=
              Nat.lt_succ_of_le (natAbs_le_efaMaxDelta A p.2)
            (some (Sum.inr (s, decide (0 < d), ⟨d.natAbs, hle⟩)), [sym])
    | some (Sum.inr _), some _ => ∅
    | some (Sum.inr (s, sign, rem)), none =>
        match rem with
        | ⟨0, _⟩ => {(some (Sum.inl s), [sym])}
        | ⟨r + 1, hlt⟩ =>
            match sym with
            | none => {(some (Sum.inl s), List.replicate (r + 1) (some sign) ++ [none])}
            | some b =>
                if b = sign then
                  {(some (Sum.inl s), List.replicate (r + 2) (some sign))}
                else
                  {(some (Sum.inr (s, sign, ⟨r, Nat.lt_of_succ_lt hlt⟩)), [])}

private lemma efaToPDA_adj_run {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ)) (s : Q) (sign : Bool) :
    ∀ (r : ℕ) (hr : r < efaMaxDelta A + 1) (z : ℤ),
      ∃ p ≤ 1, (efaToPDA A).Run (some (Sum.inr (s, sign, ⟨r, hr⟩))) [] (counterStack z)
        (some (Sum.inl s)) [] (counterStack (z + signedVal sign r)) p
  | 0, hr, z => by
    cases hcs : counterStack z with
    | nil =>
      unfold counterStack at hcs
      split_ifs at hcs <;> simp at hcs
    | cons sym rest =>
      have htr : (some (Sum.inl s), [sym]) ∈
          (efaToPDA A).trans (some (Sum.inr (s, sign, ⟨0, hr⟩))) none sym := by
        dsimp only [efaToPDA]
        exact Finset.mem_singleton_self _
      refine ⟨0, Nat.zero_le 1, ?_⟩
      rw [signedVal_zero, add_zero, hcs]
      simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr (PDA.Run.refl _ _ _)
  | r + 1, hr, z => by
    cases hcs : counterStack z with
    | nil =>
      unfold counterStack at hcs
      split_ifs at hcs <;> simp at hcs
    | cons sym rest =>
      cases sym with
      | none =>
        rcases counterStack_eq_cons_none hcs with ⟨rfl, rfl⟩
        have htr : (some (Sum.inl s), List.replicate (r + 1) (some sign) ++ [none]) ∈
            (efaToPDA A).trans (some (Sum.inr (s, sign, ⟨r + 1, hr⟩))) none none := by
          simp [efaToPDA]
        refine ⟨1, le_rfl, ?_⟩
        have hcost : PDA.pushCost (List.replicate (r + 1) (some sign) ++ [none]) = 1 := by
          simp [PDA.pushCost_eq_ite]
        have hst := counterStack_signed_succ sign r
        have hstep := PDA.Run.step_eps (γ := []) htr
          (PDA.Run.refl (some (Sum.inl s)) []
            ((List.replicate (r + 1) (some sign) ++ [none]) ++ []))
        rw [List.append_nil, hcost, hst, zero_add] at hstep
        simpa using hstep
      | some b =>
        by_cases hbs : b = sign
        · subst hbs
          have htr : (some (Sum.inl s), List.replicate (r + 2) (some b)) ∈
              (efaToPDA A).trans (some (Sum.inr (s, b, ⟨r + 1, hr⟩))) none (some b) := by
            simp [efaToPDA]
          refine ⟨1, le_rfl, ?_⟩
          have hcost : PDA.pushCost (List.replicate (r + 2) (some b)) = 1 := by
            simp [PDA.pushCost_eq_ite]
          have hst := counterStack_push_same hcs r
          have hstep := PDA.Run.step_eps (γ := rest) htr
            (PDA.Run.refl (some (Sum.inl s)) [] (List.replicate (r + 2) (some b) ++ rest))
          rw [hcost, hst, zero_add] at hstep
          exact hstep
        · have hbnot : b = !sign := by cases b <;> cases sign <;> simp_all
          subst hbnot
          have htr : (some (Sum.inr (s, sign, ⟨r, Nat.lt_of_succ_lt hr⟩)), []) ∈
              (efaToPDA A).trans (some (Sum.inr (s, sign, ⟨r + 1, hr⟩))) none (some (!sign)) := by
            simp [efaToPDA, hbs]
          have hrest : rest = counterStack (z + signedVal sign 1) := counterStack_pop_opp hcs
          rcases efaToPDA_adj_run A s sign r (Nat.lt_of_succ_lt hr) (z + signedVal sign 1) with
            ⟨p, hp, hrun⟩
          refine ⟨p, hp, ?_⟩
          have hval : z + signedVal sign 1 + signedVal sign r = z + signedVal sign (r + 1) := by
            rw [add_assoc, ← signedVal_succ sign r]
          rw [hval] at hrun
          rw [← hrest] at hrun
          simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr (by simpa using hrun)

private lemma efaToPDA_complete_aux {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ)) {c₁ c₂ : Q × List V × Multiplicative ℤ} {k : ℕ}
    (hr : A.Run c₁ c₂ k) :
    ∀ {q qf : Q} {w : List V} {z : ℤ},
      c₁ = (q, w, Multiplicative.ofAdd z) → c₂ = (qf, [], 1) → qf ∈ A.accept →
        ∃ p ≤ k, (efaToPDA A).Run (some (Sum.inl q)) w (counterStack z) none [] [none] p := by
  induction hr with
  | refl c =>
    intro q qf w z h1 h2 hqf
    rw [h1] at h2
    rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
    rcases Prod.mk.inj h2' with ⟨rfl, hz⟩
    have hz0 : z = 0 := by
      have := congrArg Multiplicative.toAdd hz
      simpa using this
    subst hz0
    have htr : (none, [none]) ∈ (efaToPDA A).trans (some (Sum.inl q)) none none := by
      classical
      simp [efaToPDA, hqf]
    refine ⟨0, le_rfl, ?_⟩
    rw [counterStack_zero]
    simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps (γ := []) htr (PDA.Run.refl _ _ _)
  | @reg q s a w m c₃ k htr _ ih =>
    intro q₀ qf w₀ z h1 h2 hqf
    rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
    rcases Prod.mk.inj h1' with ⟨rfl, hm⟩
    subst m
    rcases ih rfl h2 hqf with ⟨p, hp, hrun⟩
    cases hcs : counterStack z with
    | nil =>
      unfold counterStack at hcs
      split_ifs at hcs <;> simp at hcs
    | cons sym rest =>
      have htr' : (some (Sum.inl s), [sym]) ∈
          (efaToPDA A).trans (some (Sum.inl q)) (some a) sym := by
        classical
        simp only [efaToPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨(s, 1), htr, ?_⟩
        simp
      rw [hcs] at hrun
      exact ⟨p, hp, by simpa [PDA.pushCost_eq_ite] using PDA.Run.step_read htr' hrun⟩
  | @nonreg q s a w m r c₃ k hr1 htr _ ih =>
    intro q₀ qf w₀ z h1 h2 hqf
    rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
    rcases Prod.mk.inj h1' with ⟨rfl, hm⟩
    subst m
    set d : ℤ := Multiplicative.toAdd r
    have hd0 : d ≠ 0 := by
      intro h0
      exact hr1 (Multiplicative.toAdd.injective (by simpa [d] using h0))
    have hmul : Multiplicative.ofAdd z * r = Multiplicative.ofAdd (z + d) := by
      apply Multiplicative.toAdd.injective
      simp [d]
    rcases ih (by rw [hmul]) h2 hqf with ⟨p₂, hp₂, hrun₂⟩
    cases hcs : counterStack z with
    | nil =>
      unfold counterStack at hcs
      split_ifs at hcs <;> simp at hcs
    | cons sym rest =>
      have hlt : d.natAbs < efaMaxDelta A + 1 :=
        Nat.lt_succ_of_le (natAbs_le_efaMaxDelta A htr)
      have htr' : (some (Sum.inr (s, decide (0 < d), ⟨d.natAbs, hlt⟩)), [sym]) ∈
          (efaToPDA A).trans (some (Sum.inl q)) (some a) sym := by
        classical
        simp only [efaToPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨(s, r), htr, ?_⟩
        simp [d, hd0]
      rcases efaToPDA_adj_run A s (decide (0 < d)) d.natAbs hlt z with ⟨p₁, hp₁, hrun₁⟩
      rw [signedVal_of_int d] at hrun₁
      have hcomb := (hrun₁.append_input w).trans hrun₂
      rw [List.nil_append, hcs] at hcomb
      refine ⟨p₁ + p₂, by omega, ?_⟩
      simpa [PDA.pushCost_eq_ite, Nat.add_comm] using PDA.Run.step_read htr' hcomb

private lemma efaToPDA_none_inv {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ))
    {w w' : List V} {σ σ' : List (Option Bool)} {st' : Option _} {k : ℕ}
    (hr : (efaToPDA A).Run none w σ st' w' σ' k) : w = w' := by
  generalize hst : (none : Option (Q ⊕ (Q × Bool × Fin (efaMaxDelta A + 1)))) = st at hr
  cases hr with
  | refl => rfl
  | step_eps htr _ => subst hst; simp [efaToPDA] at htr
  | step_read htr _ => subst hst; simp [efaToPDA] at htr

private lemma efaToPDA_sound_aux {Q V : Type} [Fintype Q] [Fintype V]
    (A : EFA Q V (Multiplicative ℤ))
    {st st' : Option (Q ⊕ (Q × Bool × Fin (efaMaxDelta A + 1)))}
    {w w' : List V} {σ σ' : List (Option Bool)} {k : ℕ}
    (hr : (efaToPDA A).Run st w σ st' w' σ' k) :
    st' = none → w' = [] →
      (∀ q z, st = some (Sum.inl q) → σ = counterStack z →
        ∃ qf ∈ A.accept, ∃ m, A.Run (q, w, Multiplicative.ofAdd z) (qf, [], 1) m) ∧
      (∀ s sign rem z, st = some (Sum.inr (s, sign, rem)) → σ = counterStack z →
        ∃ qf ∈ A.accept, ∃ m,
          A.Run (s, w, Multiplicative.ofAdd (z + signedVal sign rem.val)) (qf, [], 1) m) := by
  induction hr with
  | refl st w σ =>
    intro hst' _
    subst hst'
    exact ⟨(fun _ _ h _ ↦ nomatch h), (fun _ _ _ _ h _ ↦ nomatch h)⟩
  | @step_eps st₁ s st₂ w w' sym α rest σ' k htr hrest ih =>
    intro hst' hw'
    subst hst' hw'
    rcases ih rfl rfl with ⟨ih_main, ih_adj⟩
    constructor
    · intro q z hst hσ
      subst hst
      classical
      simp only [efaToPDA] at htr
      by_cases hcond : sym = none ∧ q ∈ A.accept
      · rw [ite_eq_left hcond] at htr
        rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
        rcases hcond with ⟨rfl, hq⟩
        have hw0 : w = [] := efaToPDA_none_inv A hrest
        subst hw0
        rcases counterStack_eq_cons_none hσ.symm with ⟨rfl, _⟩
        exact ⟨q, hq, 0, EFA.Run.refl _⟩
      · rw [ite_eq_right hcond] at htr; simp at htr
    · intro s₀ sign rem z hst hσ
      subst hst
      rcases rem with ⟨r, hr_lt⟩
      cases r with
      | zero =>
        simp only [efaToPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rw [signedVal_zero, add_zero]
        exact ih_main s₀ z rfl (by simpa using hσ)
      | succ r' =>
        cases sym with
        | none =>
          simp only [efaToPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rcases counterStack_eq_cons_none hσ.symm with ⟨rfl, rfl⟩
          have hst' := counterStack_signed_succ sign r'
          rw [zero_add]
          exact ih_main s₀ (signedVal sign (r' + 1)) rfl (by simpa using hst')
        | some b =>
          simp only [efaToPDA] at htr
          by_cases hbs : b = sign
          · rw [ite_eq_left hbs] at htr
            rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
            subst hbs
            have hst' := counterStack_push_same hσ.symm r'
            exact ih_main s₀ (z + signedVal b (r' + 1)) rfl hst'
          · rw [ite_eq_right hbs] at htr
            rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
            have hbnot : b = !sign := by cases b <;> cases sign <;> simp_all
            subst hbnot
            have hrest' := counterStack_pop_opp hσ.symm
            have hval : z + signedVal sign 1 + signedVal sign r' =
                z + signedVal sign (r' + 1) := by
              rw [add_assoc, ← signedVal_succ sign r']
            rw [← hval]
            exact ih_adj s₀ sign ⟨r', Nat.lt_of_succ_lt hr_lt⟩ (z + signedVal sign 1) rfl
              (by simpa using hrest')
  | @step_read st₁ s st₂ a w w' sym α rest σ' k htr hrest ih =>
    intro hst' hw'
    subst hst' hw'
    rcases ih rfl rfl with ⟨ih_main, ih_adj⟩
    constructor
    · intro q z hst hσ
      subst hst
      classical
      simp only [efaToPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at htr
      rcases htr with ⟨⟨s₀, r⟩, htr₀, hmk⟩
      by_cases hd0 : Multiplicative.toAdd r = 0
      · rw [ite_eq_left hd0] at hmk
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        have hr1 : r = 1 := Multiplicative.toAdd.injective (by simpa using hd0)
        subst hr1
        rcases ih_main s₀ z rfl (by simpa using hσ) with ⟨qf, hqf, m, hrun⟩
        exact ⟨qf, hqf, m, EFA.Run.reg htr₀ hrun⟩
      · rw [ite_eq_right hd0] at hmk
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        have hr1 : r ≠ 1 := fun h ↦ hd0 (by simp [h])
        rcases ih_adj s₀ (decide (0 < Multiplicative.toAdd r))
            ⟨(Multiplicative.toAdd r).natAbs,
              Nat.lt_succ_of_le (natAbs_le_efaMaxDelta A htr₀)⟩
            z rfl (by simpa using hσ) with ⟨qf, hqf, m, hrun⟩
        rw [signedVal_of_int (Multiplicative.toAdd r)] at hrun
        have hmul : Multiplicative.ofAdd (z + Multiplicative.toAdd r) =
            Multiplicative.ofAdd z * r := by
          apply Multiplicative.toAdd.injective; simp
        rw [hmul] at hrun
        exact ⟨qf, hqf, m + 1, EFA.Run.nonreg hr1 htr₀ hrun⟩
    · intro s₀ sign rem z hst _
      subst hst
      simp [efaToPDA] at htr

/-- Every finite-state EFA `A` over `ℤ` (`Multiplicative ℤ`) with `gmc_A ∈ O(f)` is simulated by
a finite-state 1-counter PDA accepting by final states with `push_P(w) ≤ gmc_A(w)` for every word
`w`, hence `L(A) ∈ PUSH_f(f)`. -/
theorem efa_multInt_mem_push_f {Q V : Type} [Finite Q] [Finite V]
    (A : EFA Q V (Multiplicative ℤ)) {f : ℕ → ℕ} (hbig : IsBigO A.gmc f) :
    A.language ∈ PUSH_f f := by
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype V := Fintype.ofFinite V
  rw [mem_push_f_iff]
  refine ⟨Option (Q ⊕ (Q × Bool × Fin (efaMaxDelta A + 1))), Option Bool,
    inferInstance, inferInstance, efaToPDA A, ?_, ?_⟩
  · ext w
    rw [PDA.mem_langFinal_iff, A.mem_language_iff]
    constructor
    · rintro ⟨st', hst', γf, k, hrun⟩
      have hst0 : st' = none := Set.mem_singleton_iff.mp hst'
      subst hst0
      have hsound := (efaToPDA_sound_aux A hrun rfl rfl).1 A.start 0 rfl counterStack_zero.symm
      simpa using hsound
    · rintro ⟨qf, hqf, k, hrun⟩
      rcases efaToPDA_complete_aux A hrun (z := 0) rfl rfl hqf with ⟨p, _, hprun⟩
      rw [counterStack_zero] at hprun
      exact ⟨none, Set.mem_singleton none, [none], p, hprun⟩
  · have hword : ∀ w : List V, (efaToPDA A).pushWordFinal w ≤ A.gmcWord w := by
      intro w
      by_cases hw : w ∈ A.language
      · rcases A.exists_run_gmcWord hw with ⟨qf, hqf, hrun⟩
        rcases efaToPDA_complete_aux A hrun (z := 0) rfl rfl hqf with ⟨p, hp, hprun⟩
        rw [counterStack_zero] at hprun
        exact le_trans ((efaToPDA A).pushWordFinal_le_of_run (Set.mem_singleton none) hprun) hp
      · have hwP : w ∉ (efaToPDA A).langFinal := by
          intro h
          rcases (PDA.mem_langFinal_iff (efaToPDA A) w).mp h with ⟨st', hst', γf, k, hrun⟩
          have hst0 : st' = none := Set.mem_singleton_iff.mp hst'
          subst hst0
          rcases (efaToPDA_sound_aux A hrun rfl rfl).1 A.start 0 rfl counterStack_zero.symm with
            ⟨qf, hqf, m, hArun⟩
          exact hw ((A.mem_language_iff w).mpr ⟨qf, hqf, m, by simpa using hArun⟩)
        rw [(efaToPDA A).pushWordFinal_eq_zero_of_not_mem hwP]
        exact Nat.zero_le _
    rw [isBigO_iff] at hbig ⊢
    rcases hbig with ⟨c, hc, n₀, hn₀, hle⟩
    refine ⟨c, hc, n₀, hn₀, fun n hn ↦ ?_⟩
    rw [PDA.pushFinal_le_iff]
    intro w hlen
    exact le_trans (hword w) (le_trans (hlen ▸ A.gmcWord_le_gmc w) (hle n hn))

/-- Every finite-state EFA `A` over `ℤ` (`Multiplicative ℤ`) with `gmc_A ∈ O(f)` accepts a
language in `DNREG(f)`. -/
theorem efa_multInt_mem_dnreg {Q V : Type} [Finite Q] [Finite V]
    (A : EFA Q V (Multiplicative ℤ)) {f : ℕ → ℕ} (hbig : IsBigO A.gmc f) :
    A.language ∈ DNREG f := by
  rw [← push_f_eq_dnreg f]
  exact efa_multInt_mem_push_f A hbig

end EFAToPDA

/-! ### Theorem `radical` (`main.tex:300-303`) -/

/-- The family `DNREG(√n)` contains a non-regular language (first half of Theorem `radical`,
`main.tex:300-303`). -/
theorem exists_nonregular_mem_dnreg_sqrt :
    ∃ L : Language Bool, ¬ L.IsRegular ∧ L ∈ DNREG Nat.sqrt :=
  ⟨langGoldstine, not_isRegular_langGoldstine,
    goldstineEFA_language ▸ efa_multInt_mem_dnreg goldstineEFA goldstineEFA_gmc_bigO_sqrt⟩

/-- The family `DNREG(log n)` contains a non-regular language (second half of Theorem `radical`,
`main.tex:300-303`). -/
theorem exists_nonregular_mem_dnreg_log :
    ∃ L : Language (Fin 3), ¬ L.IsRegular ∧ L ∈ DNREG (Nat.log 2) :=
  ⟨langBinCount, not_isRegular_langBinCount,
    binCountEFA_language ▸ efa_multInt_mem_dnreg binCountEFA binCountEFA_gmc_bigO_log⟩

/-- **Theorem `radical` (`main.tex:300-303`)**: Both families `DNREG(√n)` and `DNREG(log n)`
contain non-regular languages. -/
theorem dnreg_sqrt_and_log_contain_nonregular :
    (∃ L : Language Bool, ¬ L.IsRegular ∧ L ∈ DNREG Nat.sqrt) ∧
    (∃ L : Language (Fin 3), ¬ L.IsRegular ∧ L ∈ DNREG (Nat.log 2)) :=
  ⟨exists_nonregular_mem_dnreg_sqrt, exists_nonregular_mem_dnreg_log⟩

end Papers.arxiv_2309_02749
