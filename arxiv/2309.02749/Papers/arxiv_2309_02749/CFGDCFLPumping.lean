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

public import CslibFrontier.Computability.Languages.DeterministicContextFree
public import Papers.arxiv_2309_02749.PDAEquiv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 7a): Neutral-Segment Pumping and DPDA Run Calculus

Supporting infrastructure for the linear lower bound on non-regular deterministic context-free
languages (`main.tex:296-298`):

1. Finite multicolor triangle Ramsey theorem (`exists_monochromatic_triangle`).
2. Neutral-segment boundary pumping for `PUSH_λ(o(n))` pushdown automata
   (`pda_boundary_pumping_of_not_bigOmega`).
3. Step-indexed deterministic pushdown automaton runs (`dpdaStepN`), first-read configurations
   (`FirstRead`), right languages (`rightLang`), and stack-popping relations (`PopRun`, `popRel`,
   `epsPopRel`, `epsVisSet`, `stayAccept`).
-/

public section

namespace Papers.arxiv_2309_02749

open Cslib Cslib.Automata

/-! ### Section 1: Finite multicolor triangle Ramsey lemma -/

section TriangleRamsey

private lemma exists_monochromatic_triangle_nat :
    ∀ c : ℕ, ∃ R : ℕ, ∀ (f : Fin R → Fin R → Fin c),
      ∃ a b d : Fin R, a < b ∧ b < d ∧ f a b = f b d ∧ f b d = f a d
  | 0 => ⟨2, fun f ↦ Fin.elim0 (f ⟨0, by decide⟩ ⟨1, by decide⟩)⟩
  | 1 => ⟨3, fun f ↦ ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide,
      Fin.ext (by omega), Fin.ext (by omega)⟩⟩
  | c + 2 => by
    rcases exists_monochromatic_triangle_nat (c + 1) with ⟨R₀, hR₀⟩
    refine ⟨(c + 2) * R₀ + 2, fun f ↦ ?_⟩
    classical
    let rest : Finset (Fin ((c + 2) * R₀ + 2)) := Finset.univ.filter fun j ↦ (0 : ℕ) < j.val
    have hrest_card : rest.card = (c + 2) * R₀ + 1 := by
      have hcompl : rest = Finset.univ.erase ⟨0, by omega⟩ := by
        ext j
        simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        change 0 < j.val ↔ j.val ≠ 0
        omega
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hfib : ∃ col : Fin (c + 2),
        R₀ < (rest.filter fun j ↦ f ⟨0, by omega⟩ j = col).card := by
      by_contra hall
      push Not at hall
      have hsum : rest.card = ∑ col : Fin (c + 2),
          (rest.filter fun j ↦ f ⟨0, by omega⟩ j = col).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      have hle : ∑ col : Fin (c + 2), (rest.filter fun j ↦ f ⟨0, by omega⟩ j = col).card ≤
          ∑ _col : Fin (c + 2), R₀ := Finset.sum_le_sum fun col _ ↦ hall col
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
      omega
    rcases hfib with ⟨col, hcol_card⟩
    let S : Finset (Fin ((c + 2) * R₀ + 2)) := rest.filter fun j ↦ f ⟨0, by omega⟩ j = col
    have hS_card : R₀ < S.card := hcol_card
    by_cases hpair : ∃ u ∈ S, ∃ v ∈ S, u < v ∧ f u v = col
    · rcases hpair with ⟨u, hu, v, hv, huv, hfuv⟩
      have hu0 : ⟨0, by omega⟩ < u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hfu : f ⟨0, by omega⟩ u = col := (Finset.mem_filter.mp hu).2
      have hfv : f ⟨0, by omega⟩ v = col := (Finset.mem_filter.mp hv).2
      exact ⟨⟨0, by omega⟩, u, v, hu0, huv, hfu.trans hfuv.symm, hfuv.trans hfv.symm⟩
    · push Not at hpair
      let emb : Fin S.card ↪o Fin ((c + 2) * R₀ + 2) := S.orderEmbOfFin rfl
      have hR0_le : R₀ ≤ S.card := Nat.le_of_lt hS_card
      let idx : Fin R₀ → Fin ((c + 2) * R₀ + 2) :=
        fun i ↦ emb ⟨i.val, Nat.lt_of_lt_of_le i.isLt hR0_le⟩
      have hidx_mem : ∀ i, idx i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S rfl _
      have hidx_mono : ∀ {i j : Fin R₀}, i < j → idx i < idx j := fun hij ↦ emb.strictMono hij
      have hne_col : ∀ {i j : Fin R₀}, i < j → f (idx i) (idx j) ≠ col :=
        fun {i j} hij ↦ hpair (idx i) (hidx_mem i) (idx j) (hidx_mem j) (hidx_mono hij)
      let dropCol : { k : Fin (c + 2) // k ≠ col } → Fin (c + 1) := fun k ↦
        if hlt : k.1.val < col.val then ⟨k.1.val, by omega⟩
        else ⟨k.1.val - 1, by
          have hne : k.1.val ≠ col.val := fun heq ↦ k.2 (Fin.ext heq)
          omega⟩
      have hdrop_inj : Function.Injective dropCol := by
        rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
        apply Subtype.ext; apply Fin.ext; dsimp only
        have h1 : k₁.val ≠ col.val := fun h ↦ hk₁ (Fin.ext h)
        have h2 : k₂.val ≠ col.val := fun h ↦ hk₂ (Fin.ext h)
        simp only [dropCol] at heq
        by_cases hlt1 : k₁.val < col.val <;> by_cases hlt2 : k₂.val < col.val <;>
          simp only [hlt1, hlt2, ↓reduceDIte, Fin.mk.injEq] at heq <;> omega
      let g : Fin R₀ → Fin R₀ → Fin (c + 1) := fun i j ↦
        if hij : i < j then dropCol ⟨f (idx i) (idx j), hne_col hij⟩ else ⟨0, Nat.succ_pos c⟩
      rcases hR₀ g with ⟨a, b, d, hab, hbd, h1, h2⟩
      have had : a < d := lt_trans hab hbd
      simp only [g, dite_eq_left hab, dite_eq_left hbd, dite_eq_left had] at h1 h2
      have h1' := congrArg Subtype.val (hdrop_inj h1)
      have h2' := congrArg Subtype.val (hdrop_inj h2)
      exact ⟨idx a, idx b, idx d, hidx_mono hab, hidx_mono hbd, h1', h2'⟩

/-- Finite multicolor triangle Ramsey theorem: every edge coloring of a sufficiently large
complete ordered graph admits a monochromatic triangle `a < b < d`. -/
theorem exists_monochromatic_triangle {Color : Type*} [Finite Color] :
    ∃ R : ℕ, ∀ (f : Fin R → Fin R → Color),
      ∃ a b d : Fin R, a < b ∧ b < d ∧ f a b = f b d ∧ f b d = f a d := by
  have : Fintype Color := Fintype.ofFinite Color
  let e : Color ≃ Fin (Fintype.card Color) := Fintype.equivFin Color
  rcases exists_monochromatic_triangle_nat (Fintype.card Color) with ⟨R, hR⟩
  refine ⟨R, fun f ↦ ?_⟩
  rcases hR (fun i j ↦ e (f i j)) with ⟨a, b, d, hab, hbd, h1, h2⟩
  exact ⟨a, b, d, hab, hbd, e.injective h1, e.injective h2⟩

end TriangleRamsey

/-! ### Section 2: Neutral-segment boundary pumping for `PUSH_λ(o(n))` -/

section NeutralPumping

/-- Concatenation power `u^n` of a list `u`. -/
@[expose] def listPow {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | n + 1 => u ++ listPow u n

/-- Zero power of a list is empty. -/
theorem listPow_zero {α : Type*} (u : List α) : listPow u 0 = [] := rfl

/-- Successor power of a list prepends one copy. -/
theorem listPow_succ {α : Type*} (u : List α) (n : ℕ) :
    listPow u (n + 1) = u ++ listPow u n := rfl

/-- Length of the concatenation power `listPow u n`. -/
theorem listPow_length {α : Type*} (u : List α) (n : ℕ) :
    (listPow u n).length = n * u.length := by
  induction n with
  | zero => simp [listPow]
  | succ n ih => simp [listPow, ih, Nat.succ_mul, Nat.add_comm]

/-- Additive law for concatenation powers: `u^(m + n) = u^m ++ u^n`. -/
theorem listPow_add {α : Type*} (u : List α) (m n : ℕ) :
    listPow u (m + n) = listPow u m ++ listPow u n := by
  induction m with
  | zero => simp [listPow]
  | succ m ih => rw [Nat.succ_add, listPow, ih, listPow, List.append_assoc]

private lemma listPow_mul {α : Type*} (u : List α) (m n : ℕ) :
    listPow (listPow u m) n = listPow u (n * m) := by
  induction n with
  | zero => simp [listPow]
  | succ n ih => rw [listPow, ih, ← listPow_add, Nat.succ_mul, Nat.add_comm]

private inductive RunNN {Q V U : Type*} (P : PDA Q V U) :
    Q → List V → List U → Q → List V → List U → ℕ → ℕ → Prop
  | refl (q : Q) (w : List V) (γ : List U) : RunNN P q w γ q w γ 0 0
  | step_eps {q s q' : Q} {w w' : List V} {A : U} {α γ γ' : List U} {k m : ℕ}
      (htr : (s, α) ∈ P.trans q none A)
      (hrest : RunNN P s w (α ++ γ) q' w' γ' k m) :
      RunNN P q w (A :: γ) q' w' γ' (k + PDA.pushCost α) (m + if α.length = 1 then 0 else 1)
  | step_read {q s q' : Q} {a : V} {w w' : List V} {A : U} {α γ γ' : List U} {k m : ℕ}
      (htr : (s, α) ∈ P.trans q (some a) A)
      (hrest : RunNN P s w (α ++ γ) q' w' γ' k m) :
      RunNN P q (a :: w) (A :: γ) q' w' γ' (k + PDA.pushCost α) (m + if α.length = 1 then 0 else 1)

private lemma RunNN.toRun {Q V U : Type*} {P : PDA Q V U}
    {q q' : Q} {w w' : List V} {γ γ' : List U} {k m : ℕ}
    (h : RunNN P q w γ q' w' γ' k m) : P.Run q w γ q' w' γ' k := by
  induction h with
  | refl => exact PDA.Run.refl _ _ _
  | step_eps htr _ ih => exact PDA.Run.step_eps htr ih
  | step_read htr _ ih => exact PDA.Run.step_read htr ih

private lemma RunNN.trans {Q V U : Type*} {P : PDA Q V U}
    {q₁ q₂ q₃ : Q} {w₁ w₂ w₃ : List V} {γ₁ γ₂ γ₃ : List U} {k₁ k₂ m₁ m₂ : ℕ}
    (h₁ : RunNN P q₁ w₁ γ₁ q₂ w₂ γ₂ k₁ m₁) (h₂ : RunNN P q₂ w₂ γ₂ q₃ w₃ γ₃ k₂ m₂) :
    RunNN P q₁ w₁ γ₁ q₃ w₃ γ₃ (k₁ + k₂) (m₁ + m₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step_eps htr _ ih =>
    have h := RunNN.step_eps htr (ih h₂)
    simpa only [Nat.add_right_comm] using h
  | step_read htr _ ih =>
    have h := RunNN.step_read htr (ih h₂)
    simpa only [Nat.add_right_comm] using h

private lemma RunNN.of_run {Q V U : Type*} {P : PDA Q V U}
    {B : ℕ} (hB : ∀ q a A s α, (s, α) ∈ P.trans q a A → α.length ≤ B)
    {q q' : Q} {w w' : List V} {γ γ' : List U} {k : ℕ}
    (h : P.Run q w γ q' w' γ' k) :
    ∃ m, RunNN P q w γ q' w' γ' k m ∧ m + γ'.length ≤ B * k + γ.length := by
  induction h with
  | refl q w γ => exact ⟨0, RunNN.refl q w γ, by omega⟩
  | @step_eps q s q' w w' A α γ γ' k htr _ ih =>
    rcases ih with ⟨m, hnn, hle⟩
    refine ⟨m + if α.length = 1 then 0 else 1, RunNN.step_eps htr hnn, ?_⟩
    have hαB := hB q none A s α htr
    simp only [List.length_append, List.length_cons] at hle ⊢
    simp only [PDA.pushCost_eq_ite]
    rcases Nat.lt_trichotomy α.length 1 with h0 | h1 | h2
    · have h0' : α.length = 0 := by omega
      simp only [h0', Nat.zero_ne_one, ↓reduceIte, show ¬(2 ≤ 0) by omega, Nat.add_zero]
      omega
    · simp only [h1, ↓reduceIte, show ¬(2 ≤ 1) by omega, Nat.add_zero]
      omega
    · have h1' : α.length ≠ 1 := by omega
      have h2' : 2 ≤ α.length := by omega
      simp only [h1', ↓reduceIte, h2']
      nlinarith
  | @step_read q s q' a w w' A α γ γ' k htr _ ih =>
    rcases ih with ⟨m, hnn, hle⟩
    refine ⟨m + if α.length = 1 then 0 else 1, RunNN.step_read htr hnn, ?_⟩
    have hαB := hB q (some a) A s α htr
    simp only [List.length_append, List.length_cons] at hle ⊢
    simp only [PDA.pushCost_eq_ite]
    rcases Nat.lt_trichotomy α.length 1 with h0 | h1 | h2
    · have h0' : α.length = 0 := by omega
      simp only [h0', Nat.zero_ne_one, ↓reduceIte, show ¬(2 ≤ 0) by omega, Nat.add_zero]
      omega
    · simp only [h1, ↓reduceIte, show ¬(2 ≤ 1) by omega, Nat.add_zero]
      omega
    · have h1' : α.length ≠ 1 := by omega
      have h2' : 2 ≤ α.length := by omega
      simp only [h1', ↓reduceIte, h2']
      nlinarith

private lemma RunNN.split_input {Q V U : Type*} {P : PDA Q V U}
    {q q' : Q} {w₁ w₂ : List V} {γ γ' : List U} {k m : ℕ}
    (h : RunNN P q (w₁ ++ w₂) γ q' [] γ' k m) :
    ∃ qm γm k₁ k₂ m₁ m₂, k₁ + k₂ = k ∧ m₁ + m₂ = m ∧
      RunNN P q w₁ γ qm [] γm k₁ m₁ ∧ RunNN P qm w₂ γm q' [] γ' k₂ m₂ := by
  generalize hw : w₁ ++ w₂ = w at h
  generalize hw' : ([] : List V) = w' at h
  induction h generalizing w₁ with
  | refl q w γ =>
    subst hw'
    have hw1 : w₁ = [] := (List.append_eq_nil_iff.mp hw).1
    have hw2 : w₂ = [] := (List.append_eq_nil_iff.mp hw).2
    subst hw1; subst hw2
    exact ⟨q, γ, 0, 0, 0, 0, rfl, rfl, RunNN.refl _ _ _, RunNN.refl _ _ _⟩
  | @step_eps q s q' w w' A α γ γ' k m htr _ ih =>
    rcases ih hw hw' with ⟨qm, γm, k₁, k₂, m₁, m₂, hk, hm, h1, h2⟩
    exact ⟨qm, γm, k₁ + PDA.pushCost α, k₂, m₁ + if α.length = 1 then 0 else 1, m₂,
      by omega, by omega, RunNN.step_eps htr h1, h2⟩
  | @step_read q s q' a w w' A α γ γ' k m htr hrest ih =>
    cases w₁ with
    | nil =>
      simp only [List.nil_append] at hw
      subst hw; subst hw'
      exact ⟨q, A :: γ, 0, k + PDA.pushCost α, 0, m + if α.length = 1 then 0 else 1,
        by omega, by omega, RunNN.refl _ _ _, RunNN.step_read htr hrest⟩
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw⟩
      rcases ih hw hw' with ⟨qm, γm, k₁, k₂, m₁, m₂, hk, hm, h1, h2⟩
      exact ⟨qm, γm, k₁ + PDA.pushCost α, k₂, m₁ + if α.length = 1 then 0 else 1, m₂,
        by omega, by omega, RunNN.step_read htr h1, h2⟩

private lemma RunNN.zero_nonneut_tail {Q V U : Type*} {P : PDA Q V U}
    {q q' : Q} {w w' : List V} {A : U} {tail γ' : List U} {k : ℕ}
    (h : RunNN P q w (A :: tail) q' w' γ' k 0) :
    ∃ A', γ' = A' :: tail ∧ ∀ t : List U, P.Run q w (A :: t) q' w' (A' :: t) 0 := by
  generalize hγ : A :: tail = γ at h
  generalize hm : (0 : ℕ) = m at h
  induction h generalizing A with
  | refl q w γ =>
    subst hγ; exact ⟨A, rfl, fun t ↦ PDA.Run.refl q w (A :: t)⟩
  | @step_eps q s q' w w' A₀ α γ₀ γ' k m htr _ ih =>
    rcases List.cons.inj hγ with ⟨rfl, rfl⟩
    have hα1 : α.length = 1 := by
      by_contra hne; simp [hne] at hm
    have hm0 : m = 0 := by simp [hα1] at hm; exact hm.symm
    cases α with
    | nil => simp at hα1
    | cons B bs =>
      cases bs with
      | nil =>
        rcases ih rfl hm0.symm with ⟨A', rfl, hrun⟩
        refine ⟨A', rfl, fun t ↦ ?_⟩
        have hcost : PDA.pushCost [B] = 0 := by simp [PDA.pushCost_eq_ite]
        simpa [hcost] using PDA.Run.step_eps htr (hrun t)
      | cons _ _ => simp at hα1
  | @step_read q s q' a w w' A₀ α γ₀ γ' k m htr _ ih =>
    rcases List.cons.inj hγ with ⟨rfl, rfl⟩
    have hα1 : α.length = 1 := by
      by_contra hne; simp [hne] at hm
    have hm0 : m = 0 := by simp [hα1] at hm; exact hm.symm
    cases α with
    | nil => simp at hα1
    | cons B bs =>
      cases bs with
      | nil =>
        rcases ih rfl hm0.symm with ⟨A', rfl, hrun⟩
        refine ⟨A', rfl, fun t ↦ ?_⟩
        have hcost : PDA.pushCost [B] = 0 := by simp [PDA.pushCost_eq_ite]
        simpa [hcost] using PDA.Run.step_read htr (hrun t)
      | cons _ _ => simp at hα1

private lemma RunNN.split_listPow {Q V U : Type*} {P : PDA Q V U}
    (u rest : List V) :
    ∀ (i : ℕ) {q q' : Q} {γ γ' : List U} {k m : ℕ},
      RunNN P q (listPow u i ++ rest) γ q' [] γ' k m →
      ∃ (qs : Fin (i + 1) → Q) (γs : Fin (i + 1) → List U)
        (ks ms : Fin i → ℕ) (kr mr : ℕ),
        qs 0 = q ∧ γs 0 = γ ∧
        (∀ j : Fin i, RunNN P (qs j.castSucc) u (γs j.castSucc)
          (qs j.succ) [] (γs j.succ) (ks j) (ms j)) ∧
        RunNN P (qs (Fin.last i)) rest (γs (Fin.last i)) q' [] γ' kr mr ∧
        (∑ j : Fin i, ms j) + mr = m
  | 0, q, q', γ, γ', k, m, h => by
    simp only [listPow, List.nil_append] at h
    exact ⟨fun _ ↦ q, fun _ ↦ γ, Fin.elim0, Fin.elim0, k, m, rfl, rfl,
      fun j ↦ Fin.elim0 j, h, by simp⟩
  | i + 1, q, q', γ, γ', k, m, h => by
    simp only [listPow, List.append_assoc] at h
    rcases h.split_input with ⟨qm, γm, k₁, k₂, m₁, m₂, hk, hm, h1, h2⟩
    rcases RunNN.split_listPow u rest i h2 with
      ⟨qs', γs', ks', ms', kr, mr, hq0, hγ0, hstep, hrest, hsum⟩
    refine ⟨Fin.cons q qs', Fin.cons γ γs', Fin.cons k₁ ks', Fin.cons m₁ ms', kr, mr,
      rfl, rfl, ?_, hrest, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa [hq0, hγ0] using h1
      · intro j'; exact hstep j'
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega

private lemma RunNN.concat_range {Q V U : Type*} {P : PDA Q V U}
    {u : List V} {i : ℕ} {qs : Fin (i + 1) → Q} {γs : Fin (i + 1) → List U}
    {ks ms : Fin i → ℕ}
    (hstep : ∀ j : Fin i, RunNN P (qs j.castSucc) u (γs j.castSucc)
      (qs j.succ) [] (γs j.succ) (ks j) (ms j)) :
    ∀ a d (had : a + d ≤ i),
      ∃ k' m', (∀ t (ht : t < d), ms ⟨a + t, by omega⟩ = 0) → m' = 0 ∧
        RunNN P (qs ⟨a, by omega⟩) (listPow u d) (γs ⟨a, by omega⟩)
          (qs ⟨a + d, by omega⟩) [] (γs ⟨a + d, by omega⟩) k' m' := by
  intro a d
  induction d with
  | zero =>
    intro had
    exact ⟨0, 0, fun _ ↦ ⟨rfl, by simpa [listPow] using RunNN.refl _ _ _⟩⟩
  | succ d ih =>
    intro had
    rcases ih (by omega) with ⟨k₁, m₁, h1⟩
    by_cases hall : ∀ t (ht : t < d + 1), ms ⟨a + t, by omega⟩ = 0
    · rcases h1 (fun t ht ↦ hall t (by omega)) with ⟨rfl, hr1⟩
      have hlast := hstep ⟨a + d, by omega⟩
      have hm_last : ms ⟨a + d, by omega⟩ = 0 := hall d (by omega)
      rw [hm_last] at hlast
      have hr1' := hr1.toRun.append_input u
      -- Compose via `RunNN.trans` directly:
      have hr1_nn : RunNN P (qs ⟨a, by omega⟩) (listPow u d ++ u) (γs ⟨a, by omega⟩)
          (qs ⟨a + d, by omega⟩) u (γs ⟨a + d, by omega⟩) k₁ 0 := by
        -- prove append_input on RunNN inline
        have happ : ∀ {q₁ q₂ : Q} {w₁ w₂ w₃ : List V} {γ₁ γ₂ : List U} {k m : ℕ},
            RunNN P q₁ w₁ γ₁ q₂ w₂ γ₂ k m → RunNN P q₁ (w₁ ++ w₃) γ₁ q₂ (w₂ ++ w₃) γ₂ k m := by
          intro q₁ q₂ w₁ w₂ w₃ γ₁ γ₂ k m hr
          induction hr with
          | refl => exact RunNN.refl _ _ _
          | step_eps htr _ ihr => exact RunNN.step_eps htr ihr
          | step_read htr _ ihr =>
            simpa only [List.cons_append] using RunNN.step_read htr ihr
        simpa using happ hr1
      have hcomb := hr1_nn.trans hlast
      have hpow : listPow u d ++ u = listPow u (d + 1) := by
        rw [listPow_add, listPow, listPow, List.append_nil]
      rw [hpow] at hcomb
      exact ⟨k₁ + ks ⟨a + d, by omega⟩, 0, fun _ ↦ ⟨rfl, by simpa [Nat.add_assoc] using hcomb⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hall⟩

private lemma RunNN.append_input {Q V U : Type*} {P : PDA Q V U}
    {q₁ q₂ : Q} {w₁ w₂ : List V} {γ₁ γ₂ : List U} {k m : ℕ}
    (h : RunNN P q₁ w₁ γ₁ q₂ w₂ γ₂ k m) (w₃ : List V) :
    RunNN P q₁ (w₁ ++ w₃) γ₁ q₂ (w₂ ++ w₃) γ₂ k m := by
  induction h with
  | refl => exact RunNN.refl _ _ _
  | step_eps htr _ ih => exact RunNN.step_eps htr ih
  | step_read htr _ ih => simpa only [List.cons_append] using RunNN.step_read htr ih

private lemma pda_run_listPow_loop {Q V U : Type*} {P : PDA Q V U}
    {q : Q} {u : List V} {γ : List U} {k : ℕ}
    (hloop : P.Run q u γ q [] γ k) :
    ∀ t : ℕ, P.Run q (listPow u t) γ q [] γ (t * k)
  | 0 => by simpa [listPow] using PDA.Run.refl q [] γ
  | t + 1 => by
    have h1 := hloop.append_input (listPow u t)
    have h2 := pda_run_listPow_loop hloop t
    have hc := h1.trans h2
    simpa [listPow, Nat.succ_mul, Nat.add_comm] using hc

private lemma exists_zero_block_of_sum_le {i m S : ℕ} {ms : Fin i → ℕ}
    (hsum : ∑ j : Fin i, ms j ≤ m) (hi : (m + 1) * S ≤ i) :
    ∃ start : ℕ, ∃ _ : start + S ≤ i, ∀ t (ht : t < S), ms ⟨start + t, by omega⟩ = 0 := by
  classical
  by_cases hS : S = 0
  · subst hS; exact ⟨0, by omega, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
  let bad : Finset (Fin i) := Finset.univ.filter fun j ↦ 0 < ms j
  have hbad_card : bad.card ≤ m := by
    have h1 : bad.card = ∑ j ∈ bad, 1 := by simp
    have h2 : ∑ j ∈ bad, 1 ≤ ∑ j ∈ bad, ms j :=
      Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    have h3 : ∑ j ∈ bad, ms j ≤ ∑ j : Fin i, ms j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    omega
  by_contra hno
  push Not at hno
  have hex : ∀ r : Fin (m + 1), ∃ t, ∃ _ : t < S, 0 < ms ⟨r.val * S + t, by
      have hr : r.val + 1 ≤ m + 1 := r.isLt
      have : (r.val + 1) * S ≤ (m + 1) * S := Nat.mul_le_mul_right S hr
      nlinarith⟩ := by
    intro r
    have hle : r.val * S + S ≤ i := by
      have hr : r.val + 1 ≤ m + 1 := r.isLt
      have : (r.val + 1) * S ≤ (m + 1) * S := Nat.mul_le_mul_right S hr
      nlinarith
    rcases hno (r.val * S) hle with ⟨t, ht, hne⟩
    exact ⟨t, ht, Nat.pos_of_ne_zero hne⟩
  choose tf htf_lt htf_pos using hex
  let f : Fin (m + 1) → Fin i := fun r ↦ ⟨r.val * S + tf r, by
    have hr := r.isLt; have ht := htf_lt r; nlinarith⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have hv : r₁.val * S + tf r₁ = r₂.val * S + tf r₂ := congrArg Fin.val heq
    have ht1 := htf_lt r₁; have ht2 := htf_lt r₂
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (r₁.val + 1) * S ≤ r₂.val * S := Nat.mul_le_mul_right S h
      nlinarith
    · have : (r₂.val + 1) * S ≤ r₁.val * S := Nat.mul_le_mul_right S h
      nlinarith
  have hf_mem : ∀ r, f r ∈ bad := fun r ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htf_pos r⟩
  have hcard_le : (Finset.univ.image f).card ≤ bad.card :=
    Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hf_mem r
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard_le
  omega

private lemma pda_pump_listPow_of_enough_blocks {Q V U : Type} [Fintype Q] [Fintype U]
    (P : PDA Q V U) {B : ℕ} (hB : ∀ q a A s α, (s, α) ∈ P.trans q a A → α.length ≤ B)
    (p₁ u p₂ : List V) (i k : ℕ) {qf : Q}
    (hrun : P.Run P.start (p₁ ++ listPow u i ++ p₂) [P.initStack] qf [] [] k)
    (hi : (B * k + 2) * (Fintype.card Q * Fintype.card U) ≤ i) :
    p₁ ++ listPow u (i + max 1 (Fintype.card Q * Fintype.card U).factorial) ++ p₂ ∈
      P.langEmpty := by
  classical
  set S : ℕ := Fintype.card Q * Fintype.card U
  set D : ℕ := max 1 S.factorial
  have hS_pos : 0 < S := by
    have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨P.start⟩
    have hU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨P.initStack⟩
    exact Nat.mul_pos hQ hU
  rcases RunNN.of_run hB hrun with ⟨m, hnn, hle⟩
  have hm_le : m ≤ B * k + 1 := by simpa using hle
  rw [List.append_assoc] at hnn
  rcases hnn.split_input with ⟨qp, γp, k₁, k₂, m₁, m₂, hk12, hm12, hp1, hrest⟩
  rcases RunNN.split_listPow u p₂ i hrest with
    ⟨qs, γs, ks, ms, kr, mr, hq0, hγ0, hstep, hp2, hsum⟩
  have hsum_le : ∑ j : Fin i, ms j ≤ B * k + 1 := by omega
  rcases exists_zero_block_of_sum_le hsum_le hi with ⟨start, hstart_le, hzero⟩
  -- Every stack in `[start, start + S]` must be nonempty (otherwise the tail could never
  -- process `u` if nonempty, or wait: if `γs` is empty, `qs` stays constant on empty stack!).
  by_cases hempty : ∃ t : Fin (S + 1), γs ⟨start + t.val, by omega⟩ = []
  · rcases hempty with ⟨t, ht⟩
    -- If stack becomes empty at `start + t`, then all subsequent runs are empty-stack (`u = []`
    -- if `t < S`, or `p₂ = []`), so splicing `D` copies is trivial if `u = []`, or impossible
    -- if `u ≠ []` and `t < S`. Handle `u = []` and `t = S` cleanly:
    by_cases hu0 : u = []
    · subst hu0
      have hpow0 : ∀ n, listPow ([] : List V) n = [] := fun n ↦ by
        induction n with | zero => rfl | succ n ih => simp [listPow, ih]
      rw [hpow0] at hrun
      rw [hpow0]
      exact (PDA.mem_langEmpty_iff P _).mpr ⟨qf, k, hrun⟩
    · by_cases htS : t.val < S
      · have h1 := (hstep ⟨start + t.val, by omega⟩).toRun
        dsimp only [Fin.castSucc_mk] at h1
        rw [ht] at h1
        rcases h1.empty_stack_inv with ⟨_, hu_nil, _, _⟩
        exact absurd hu_nil hu0
      · -- `t.val = S`, and `S ≥ 1`, so look at `t' = S - 1`: `ms (start + S - 1) = 0`,
        -- yet stack ended empty, contradicting `zero_nonneut_tail` if `γs (start + S - 1) ≠ []`!
        -- In fact, by induction backwards from `t = S`, if `γs (start + j + 1) = []` and
        -- `ms (start + j) = 0`, then `γs (start + j) = []` as well!
        have hback : ∀ r (hr : r ≤ S), γs ⟨start + r, by omega⟩ = [] →
            γs ⟨start, by omega⟩ = [] := by
          intro r
          induction r with
          | zero => intro _ h0; exact h0
          | succ r ihr =>
            intro hr hsr
            have hst := hstep ⟨start + r, by omega⟩
            rw [hzero r (by omega)] at hst
            dsimp only [Fin.castSucc_mk] at hst
            cases hγr : γs ⟨start + r, by omega⟩ with
            | nil => exact ihr (by omega) hγr
            | cons A tail =>
              rw [hγr] at hst
              rcases hst.zero_nonneut_tail with ⟨A', hEq, _⟩
              dsimp only [Fin.succ_mk] at hEq
              have hsr' : γs ⟨start + r + 1, by omega⟩ = [] := by
                convert hsr using 2
              rw [hsr'] at hEq; cases hEq
        have hstart0 : γs ⟨start, by omega⟩ = [] := hback t.val (by omega) ht
        have h1 := (hstep ⟨start, by omega⟩).toRun
        dsimp only [Fin.castSucc_mk] at h1
        rw [hstart0] at h1
        rcases h1.empty_stack_inv with ⟨_, hu_nil, _, _⟩
        exact absurd hu_nil hu0
  · push Not at hempty
    let topSym : Fin (S + 1) → U := fun t ↦
      (γs ⟨start + t.val, by omega⟩).head (hempty t)
    let stateTop : Fin (S + 1) → Q × U := fun t ↦ (qs ⟨start + t.val, by omega⟩, topSym t)
    have hcard : Fintype.card (Q × U) < Fintype.card (Fin (S + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt stateTop hcard with ⟨t₁, t₂, hne, heq⟩
    -- WLOG `t₁ < t₂`
    have hpair : ∃ a b : Fin (S + 1), a < b ∧ stateTop a = stateTop b := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨t₁, t₂, h, heq⟩
      · exact ⟨t₂, t₁, h, heq.symm⟩
    rcases hpair with ⟨a, b, hab, hstEq⟩
    rcases Prod.mk.inj hstEq with ⟨hqEq, htopEq⟩
    -- Show every `γs (start + t)` has the exact same stack tail as `γs start`!
    have htail_same : ∀ (t : ℕ) (ht : t ≤ S),
        γs ⟨start + t, by omega⟩ =
          topSym ⟨t, by omega⟩ :: (γs ⟨start, by omega⟩).tail := by
      intro t
      induction t with
      | zero =>
        intro _
        exact (List.cons_head_tail (hempty ⟨0, by omega⟩)).symm
      | succ t iht =>
        intro ht
        have hprev := iht (by omega)
        have hst := hstep ⟨start + t, by omega⟩
        dsimp only [Fin.castSucc_mk] at hst
        rw [hzero t (by omega), hprev] at hst
        rcases hst.zero_nonneut_tail with ⟨A', hEq, _⟩
        dsimp only [Fin.succ_mk] at hEq
        have hEq' : γs ⟨start + (t + 1), by omega⟩ = A' :: (γs ⟨start, by omega⟩).tail := by
          convert hEq using 2
        have hhd : topSym ⟨t + 1, by omega⟩ = A' := by
          simp only [topSym, hEq', List.head_cons]
        rw [hhd]; exact hEq'
    -- Build the prefix run `p₁ ++ u^(start + a)`, the loop run `u^(b - a)`, and the suffix run!
    have hseg : ∀ r₁ r₂ (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ i),
        ∃ k', P.Run (qs ⟨r₁, by omega⟩) (listPow u (r₂ - r₁)) (γs ⟨r₁, by omega⟩)
          (qs ⟨r₂, by omega⟩) [] (γs ⟨r₂, by omega⟩) k' := by
      intro r₁ r₂ hr hr₂
      obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [Nat.add_sub_cancel_left]
      induction len with
      | zero => exact ⟨0, by simpa [listPow] using PDA.Run.refl _ _ _⟩
      | succ len ihlen =>
        rcases ihlen (by omega) (by omega) with ⟨k', hrk⟩
        have h1 := (hstep ⟨r₁ + len, by omega⟩).toRun
        have hcomb := (hrk.append_input u).trans h1
        have hpow : listPow u len ++ u = listPow u (len + 1) := by
          rw [listPow_add, listPow, listPow, List.append_nil]
        rw [hpow] at hcomb
        exact ⟨k' + ks ⟨r₁ + len, by omega⟩, by simpa [Nat.add_assoc] using hcomb⟩
    rcases hseg 0 (start + a.val) (Nat.zero_le _) (by omega) with ⟨k_pre, hrun_pre⟩
    rcases hseg (start + a.val) (start + b.val) (by omega) (by omega) with ⟨k_mid, hrun_mid⟩
    rcases hseg (start + b.val) i (by omega) le_rfl with ⟨k_suf, hrun_suf⟩
    -- Notice `γs (start + a) = γs (start + b)`!
    have hγEq : γs ⟨start + a.val, by omega⟩ = γs ⟨start + b.val, by omega⟩ := by
      rw [htail_same a.val (by omega), htail_same b.val (by omega), htopEq]
    set d : ℕ := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ S := by omega
    have hsub : start + b.val - (start + a.val) = d := by omega
    rw [hsub, hqEq, hγEq] at hrun_mid
    -- `hrun_mid` loops from `(qs (start + b), γs (start + b))` back to itself on `u^d`.
    -- Since `1 ≤ d ≤ S`, `d ∣ S!`, and `S! ≥ 1` so `D = S!`:
    have hSfac_pos : 1 ≤ S.factorial := Nat.factorial_pos S
    have hD_eq : D = S.factorial := max_eq_right hSfac_pos
    have hdvd : d ∣ D := hD_eq ▸ Nat.dvd_factorial hd_pos hd_le
    rcases hdvd with ⟨qmult, hqmult⟩
    have hloop_rep := pda_run_listPow_loop hrun_mid (1 + qmult)
    rw [listPow_mul] at hloop_rep
    have hmul_eq : (1 + qmult) * d = d + D := by nlinarith
    rw [hmul_eq] at hloop_rep
    -- Reassemble: `hp1` + `hrun_pre` + `hloop_rep` + `hrun_suf` + `hp2`!
    have hpre0 : P.Run P.start (p₁ ++ listPow u (start + a.val)) [P.initStack]
        (qs ⟨start + a.val, by omega⟩) [] (γs ⟨start + a.val, by omega⟩) (k₁ + k_pre) := by
      have hp1' := hp1.toRun.append_input (listPow u (start + a.val))
      rw [List.nil_append, ← hq0, ← hγ0] at hp1'
      simpa using hp1'.trans (by simpa using hrun_pre)
    rw [hqEq, hγEq] at hpre0
    have hpre1 := (hpre0.append_input (listPow u (d + D))).trans hloop_rep
    have hpre2 := (hpre1.append_input (listPow u (i - (start + b.val)))).trans hrun_suf
    have hpre3 := (hpre2.append_input p₂).trans hp2.toRun
    have hword_eq :
        ((p₁ ++ listPow u (start + a.val)) ++ listPow u (d + D)) ++
          listPow u (i - (start + b.val)) ++ p₂ =
        p₁ ++ listPow u (i + D) ++ p₂ := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← listPow_add, ← List.append_assoc, ← listPow_add]
      congr 1
      congr 1
      omega
    rw [hword_eq] at hpre3
    exact (PDA.mem_langEmpty_iff P _).mpr ⟨qf, _, hpre3⟩

/-- Neutral-segment boundary pumping for a PDA whose push complexity is not `Ω(n)`. -/
theorem pda_boundary_pumping_of_not_bigOmega {Q V U : Type} [Fintype Q] [Finite V]
    [Fintype U] (P : PDA Q V U) {f : ℕ → ℕ}
    (hbig : IsBigO P.pushEmpty f) (hnot : ¬ IsBigOmega f id) :
    let D := max 1 (Fintype.card Q * Fintype.card U).factorial
    ∀ (C : ℕ), 0 < C →
      ∃ N : ℕ, ∀ (p₁ u p₂ : List V) (i : ℕ), u ≠ [] → N ≤ i →
        (p₁ ++ listPow u i ++ p₂).length ≤ C * i →
        p₁ ++ listPow u i ++ p₂ ∈ P.langEmpty →
        p₁ ++ listPow u (i + D) ++ p₂ ∈ P.langEmpty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B : ℕ := max 2 (Finset.univ.sup fun p : Q × Option V × U ↦
    (P.trans p.1 p.2.1 p.2.2).sup fun sa ↦ sa.2.length)
  have hB : ∀ q a A s α, (s, α) ∈ P.trans q a A → α.length ≤ B := by
    intro q a A s α htr
    have h1 : α.length ≤ (P.trans q a A).sup fun sa ↦ sa.2.length :=
      Finset.le_sup (f := fun sa : Q × List U ↦ sa.2.length) htr
    have h2 : (P.trans q a A).sup (fun sa ↦ sa.2.length) ≤
        Finset.univ.sup fun p : Q × Option V × U ↦
          (P.trans p.1 p.2.1 p.2.2).sup fun sa ↦ sa.2.length :=
      Finset.le_sup (f := fun p : Q × Option V × U ↦
        (P.trans p.1 p.2.1 p.2.2).sup fun sa ↦ sa.2.length) (Finset.mem_univ (q, a, A))
    exact le_trans (le_trans h1 h2) (le_max_right 2 _)
  set S : ℕ := Fintype.card Q * Fintype.card U
  rw [isBigO_iff] at hbig
  rcases hbig with ⟨c₀, hc₀, n₀, hn₀, hle⟩
  have hlittle : ∀ c > 0, ∃ N₁, ∀ n ≥ N₁, n = 0 ∨ c * f n < n := by
    intro c hc
    by_contra hall
    push Not at hall
    apply hnot
    rw [isBigOmega_iff]
    refine ⟨c, hc, fun N ↦ ?_⟩
    rcases hall N with ⟨n, hn, hne, hge⟩
    exact ⟨n, hn, Nat.pos_of_ne_zero hne, hge⟩
  dsimp only
  intro C hC
  set K : ℕ := max 1 (2 * C * (B * c₀ * S + 1))
  rcases hlittle K (by omega) with ⟨N₁, hN₁⟩
  refine ⟨max (max n₀ N₁) (4 * S + 1), fun p₁ u p₂ i hu0 hi hlen hmem ↦ ?_⟩
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu0
  rcases P.exists_run_pushWordEmpty hmem with ⟨qf, hrun⟩
  set w := p₁ ++ listPow u i ++ p₂
  set n := w.length
  have hn_ge_i : i ≤ n := by
    have : (listPow u i).length ≤ n := by simp only [n, w, List.length_append]; omega
    rw [listPow_length] at this
    nlinarith
  have hn_pos : 0 < n := by omega
  have hk_le : P.pushWordEmpty w ≤ c₀ * f n :=
    le_trans (P.pushWordEmpty_le_pushEmpty w) (hle n (by omega))
  have hKf : K * f n < n := by
    rcases hN₁ n (by omega) with h0 | hlt
    · omega
    · exact hlt
  have hbound : (B * P.pushWordEmpty w + 2) * S ≤ i := by
    have h1 : B * P.pushWordEmpty w * S ≤ B * (c₀ * f n) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_left B hk_le)
    have h2 : 2 * C * (B * c₀ * S) * f n ≤ K * f n := by
      have : 2 * C * (B * c₀ * S) ≤ K := by
        have : 2 * C * (B * c₀ * S) ≤ 2 * C * (B * c₀ * S + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
        exact le_trans this (le_max_right _ _)
      exact Nat.mul_le_mul_right _ this
    have h3 : 2 * C * (B * c₀ * S * f n) < C * i := by
      have h4 : 2 * C * (B * c₀ * S * f n) = 2 * C * (B * c₀ * S) * f n := by ring
      rw [h4]
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le hKf hlen)
    have h4 : 2 * (B * c₀ * S * f n) < i := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul_left C hge
      nlinarith
    have h5 : B * (c₀ * f n) * S = B * c₀ * S * f n := by ring
    have h4S : 4 * S + 1 ≤ i := le_trans (le_max_right _ _) hi
    nlinarith
  exact pda_pump_listPow_of_enough_blocks P hB p₁ u p₂ i (P.pushWordEmpty w) hrun hbound

end NeutralPumping

/-! ### Section 3: Deterministic PDA runs (`stepN`), `FirstRead`, `rightLang`, popping triples -/

section DPDABasic

variable {Q V Γ : Type*}

/-- Step-indexed deterministic run function for a `DPDA`. -/
@[expose] def dpdaStepN (M : DPDA Q V Γ) : ℕ → DPDA.Config Q V Γ → Option (DPDA.Config Q V Γ)
  | 0, c => some c
  | n + 1, c => (dpdaStepN M n c).bind M.step?

/-- Zero-step DPDA run returns the initial configuration. -/
theorem dpdaStepN_zero (M : DPDA Q V Γ) (c : DPDA.Config Q V Γ) :
    dpdaStepN M 0 c = some c := rfl

/-- One-step extension of a DPDA run. -/
theorem dpdaStepN_succ (M : DPDA Q V Γ) (n : ℕ) (c : DPDA.Config Q V Γ) :
    dpdaStepN M (n + 1) c = (dpdaStepN M n c).bind M.step? := rfl

/-- Additive composition law for `dpdaStepN`. -/
theorem dpdaStepN_add (M : DPDA Q V Γ) (m n : ℕ) (c : DPDA.Config Q V Γ) :
    dpdaStepN M (m + n) c = (dpdaStepN M m c).bind (dpdaStepN M n) := by
  induction n with
  | zero => simp [dpdaStepN]
  | succ n ih =>
    change dpdaStepN M ((m + n) + 1) c = (dpdaStepN M m c).bind (dpdaStepN M (n + 1))
    simp only [dpdaStepN, ih]
    cases dpdaStepN M m c <;> rfl

/-- Left-step unfolding of `dpdaStepN (n + 1)`. -/
theorem dpdaStepN_succ_left (M : DPDA Q V Γ) (n : ℕ) (c : DPDA.Config Q V Γ) :
    dpdaStepN M (n + 1) c = (M.step? c).bind (dpdaStepN M n) := by
  rw [Nat.add_comm, dpdaStepN_add]
  simp [dpdaStepN]

/-- Factoring an `n`-step `DPDA` run at an intermediate time `m ≤ n`. -/
theorem dpdaStepN_some_of_le (M : DPDA Q V Γ) {m n : ℕ} {c d : DPDA.Config Q V Γ}
    (hmn : m ≤ n) (hn : dpdaStepN M n c = some d) :
    ∃ e, dpdaStepN M m c = some e ∧ dpdaStepN M (n - m) e = some d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  rw [dpdaStepN_add] at hn
  cases hm : dpdaStepN M m c with
  | none => rw [hm] at hn; simp at hn
  | some e => rw [hm] at hn; exact ⟨e, rfl, hn⟩

/-- Equivalence between `ReflTransGen M.Step` and existence of a step-indexed run. -/
theorem reflTransGen_step_iff_exists_dpdaStepN (M : DPDA Q V Γ)
    (c d : DPDA.Config Q V Γ) :
    Relation.ReflTransGen M.Step c d ↔ ∃ n, dpdaStepN M n c = some d := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by simp [dpdaStepN, hn, show M.step? _ = some _ from hstep]⟩
  · rintro ⟨n, hn⟩
    induction n generalizing d with
    | zero =>
      simp only [dpdaStepN, Option.some.injEq] at hn
      subst hn; exact Relation.ReflTransGen.refl
    | succ n ih =>
      simp only [dpdaStepN] at hn
      cases hm : dpdaStepN M n c with
      | none => rw [hm] at hn; simp at hn
      | some e =>
        rw [hm] at hn
        exact Relation.ReflTransGen.tail (ih (d := e) hm) hn

/-- Appending unread input and deeper stack preserves a single `DPDA.step?` move. -/
theorem dpda_step?_append (M : DPDA Q V Γ) {c d : DPDA.Config Q V Γ}
    (h : M.step? c = some d) (w₂ : List V) (δ : List Γ) :
    M.step? ⟨c.state, c.input ++ w₂, c.stack ++ δ⟩ =
      some ⟨d.state, d.input ++ w₂, d.stack ++ δ⟩ := by
  rcases c with ⟨q, inp, stk⟩
  rcases d with ⟨q', inp', stk'⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons A tail =>
    simp only [DPDA.step?, List.cons_append] at h ⊢
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h
      rcases DPDA.Config.mk.inj h with ⟨rfl, rfl, rfl⟩
      simp [List.append_assoc]
    | none =>
      rw [he] at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        simp only [List.cons_append] at h ⊢
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
          rcases DPDA.Config.mk.inj h with ⟨rfl, rfl, rfl⟩
          simp [List.append_assoc]

/-- Appending unread input and deeper stack preserves an `n`-step `DPDA` run. -/
theorem dpdaStepN_append (M : DPDA Q V Γ) {n : ℕ} {c d : DPDA.Config Q V Γ}
    (h : dpdaStepN M n c = some d) (w₂ : List V) (δ : List Γ) :
    dpdaStepN M n ⟨c.state, c.input ++ w₂, c.stack ++ δ⟩ =
      some ⟨d.state, d.input ++ w₂, d.stack ++ δ⟩ := by
  induction n generalizing d with
  | zero =>
    simp only [dpdaStepN, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    simp only [dpdaStepN] at h ⊢
    cases hm : dpdaStepN M n c with
    | none => rw [hm] at h; simp at h
    | some e =>
      rw [hm] at h
      rw [ih hm]
      exact dpda_step?_append M h w₂ δ

/-- A single `DPDA` step consumes at most one input symbol. -/
theorem dpda_step?_input_len_le (M : DPDA Q V Γ) {c d : DPDA.Config Q V Γ}
    (h : M.step? c = some d) : d.input.length ≤ c.input.length ∧
      c.input.length ≤ d.input.length + 1 := by
  rcases c with ⟨q, inp, stk⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons A tail =>
    simp only [DPDA.step?] at h
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h; subst h; simp
    | none =>
      rw [he] at h; dsimp only at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        dsimp only at h
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; simp

/-- An `n`-step `DPDA` run cannot lengthen the remaining input. -/
theorem dpdaStepN_input_len_le (M : DPDA Q V Γ) {n : ℕ} {c d : DPDA.Config Q V Γ}
    (h : dpdaStepN M n c = some d) : d.input.length ≤ c.input.length := by
  induction n generalizing d with
  | zero => simp only [dpdaStepN, Option.some.injEq] at h; subst h; exact le_rfl
  | succ n ih =>
    simp only [dpdaStepN] at h
    cases hm : dpdaStepN M n c with
    | none => rw [hm] at h; simp at h
    | some e =>
      rw [hm] at h
      exact le_trans (dpda_step?_input_len_le M h).1 (ih hm)

/-- Remaining input after a single `DPDA` step is a suffix of the prior input. -/
theorem dpda_step?_input_suffix (M : DPDA Q V Γ) {c d : DPDA.Config Q V Γ}
    (h : M.step? c = some d) : ∃ u, c.input = u ++ d.input := by
  rcases c with ⟨q, inp, stk⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons A tail =>
    simp only [DPDA.step?] at h
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
    | none =>
      rw [he] at h; dsimp only at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        dsimp only at h
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
          subst h; exact ⟨[a], rfl⟩

/-- Remaining input after an `n`-step `DPDA` run is a suffix of the initial input. -/
theorem dpdaStepN_input_suffix (M : DPDA Q V Γ) {n : ℕ} {c d : DPDA.Config Q V Γ}
    (h : dpdaStepN M n c = some d) : ∃ u, c.input = u ++ d.input := by
  induction n generalizing d with
  | zero => simp only [dpdaStepN, Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
  | succ n ih =>
    simp only [dpdaStepN] at h
    cases hm : dpdaStepN M n c with
    | none => rw [hm] at h; simp at h
    | some e =>
      rw [hm] at h
      rcases ih hm with ⟨u₁, hu₁⟩
      rcases dpda_step?_input_suffix M h with ⟨u₂, hu₂⟩
      exact ⟨u₁ ++ u₂, by rw [hu₁, hu₂, List.append_assoc]⟩

/-- Removing an untouched bottom stack suffix preserves a single `DPDA` step. -/
theorem dpda_step?_stack_drop (M : DPDA Q V Γ) {c d : DPDA.Config Q V Γ}
    (h : M.step? c = some d) {σ δ : List Γ} (hσ : σ ≠ []) (hstk : c.stack = σ ++ δ) :
    ∃ σ', d.stack = σ' ++ δ ∧ M.step? ⟨c.state, c.input, σ⟩ = some ⟨d.state, d.input, σ'⟩ := by
  rcases c with ⟨q, inp, stk⟩
  cases σ with
  | nil => exact absurd rfl hσ
  | cons A rest =>
    simp only [List.cons_append] at hstk
    subst hstk
    simp only [DPDA.step?] at h ⊢
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨mv.replacement ++ rest, by simp [List.append_assoc], rfl⟩
    | none =>
      rw [he] at h; dsimp only at h ⊢
      cases inp with
      | nil => simp at h
      | cons a ws =>
        dsimp only at h ⊢
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact ⟨mv.replacement ++ rest, by simp [List.append_assoc], rfl⟩

/-- A run that stays strictly above a stack suffix `δ` projects to a run on the top segment. -/
theorem dpdaStepN_stack_above (M : DPDA Q V Γ) {n : ℕ} {q : Q} {w : List V}
    {σ δ : List Γ} {d : DPDA.Config Q V Γ}
    (hn : dpdaStepN M n ⟨q, w, σ ++ δ⟩ = some d)
    (habove : ∀ t < n, ∀ e, dpdaStepN M t ⟨q, w, σ ++ δ⟩ = some e → δ.length < e.stack.length) :
    ∃ σ', d.stack = σ' ++ δ ∧ dpdaStepN M n ⟨q, w, σ⟩ = some ⟨d.state, d.input, σ'⟩ := by
  induction n generalizing d with
  | zero =>
    simp only [dpdaStepN, Option.some.injEq] at hn
    subst hn; exact ⟨σ, rfl, rfl⟩
  | succ n ih =>
    simp only [dpdaStepN] at hn
    cases hm : dpdaStepN M n ⟨q, w, σ ++ δ⟩ with
    | none => rw [hm] at hn; simp at hn
    | some e =>
      rw [hm] at hn
      rcases ih hm (fun t ht ↦ habove t (Nat.lt_succ_of_lt ht)) with ⟨σe, hσe, hrun_e⟩
      have hgt : δ.length < e.stack.length := habove n (Nat.lt_succ_self n) e hm
      have hne : σe ≠ [] := by
        intro h0; rw [h0, List.nil_append] at hσe; rw [hσe] at hgt; omega
      rcases dpda_step?_stack_drop M hn hne hσe with ⟨σ', hσ', hstep'⟩
      exact ⟨σ', hσ', by simp [dpdaStepN, hrun_e, hstep']⟩

/-- Dropping an unread input suffix preserves a single `DPDA` step. -/
theorem dpda_step?_input_drop (M : DPDA Q V Γ) {c d : DPDA.Config Q V Γ}
    (h : M.step? c = some d) {u₁ u₂ w₂ : List V} (h1 : c.input = u₁ ++ w₂)
    (h2 : d.input = u₂ ++ w₂) (hne : u₁ ≠ [] ∨ u₂ = u₁) :
    M.step? ⟨c.state, u₁, c.stack⟩ = some ⟨d.state, u₂, d.stack⟩ := by
  rcases c with ⟨q, inp, stk⟩
  rcases d with ⟨q', inp', stk'⟩
  simp only at h1 h2
  subst h1
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons A tail =>
    simp only [DPDA.step?] at h ⊢
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h
      rcases DPDA.Config.mk.inj h with ⟨rfl, hinp, rfl⟩
      have hu : u₁ = u₂ := List.append_cancel_right (hinp.trans h2)
      subst hu; rfl
    | none =>
      rw [he] at h
      cases u₁ with
      | nil =>
        rcases hne with hne | hu
        · exact absurd rfl hne
        · cases w₂ with
          | nil => simp at h
          | cons a rest =>
            simp only [List.nil_append] at h
            cases hr : M.transition q A (some a) with
            | none => rw [hr] at h; simp at h
            | some mv =>
              rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
              rcases DPDA.Config.mk.inj h with ⟨_, hinp, _⟩
              have hlen := congrArg List.length (hinp.trans h2)
              simp [hu] at hlen
      | cons a rest =>
        simp only [List.cons_append] at h ⊢
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
          rcases DPDA.Config.mk.inj h with ⟨rfl, hinp, rfl⟩
          have hu : rest = u₂ := List.append_cancel_right (hinp.trans h2)
          subst hu; rfl

/-- Dropping an unread input suffix preserves an `n`-step `DPDA` run. -/
theorem dpdaStepN_input_drop (M : DPDA Q V Γ) {n : ℕ} {q q' : Q}
    {u w₂ : List V} {γ γ' : List Γ}
    (hn : dpdaStepN M n ⟨q, u ++ w₂, γ⟩ = some ⟨q', w₂, γ'⟩) :
    dpdaStepN M n ⟨q, u, γ⟩ = some ⟨q', [], γ'⟩ := by
  induction n generalizing q' γ' u w₂ with
  | zero =>
    simp only [dpdaStepN, Option.some.injEq] at hn
    rcases DPDA.Config.mk.inj hn with ⟨rfl, hinp, rfl⟩
    have hu : u = [] := by
      have hlen : u.length = 0 := by
        have h := congrArg List.length hinp
        simp only [List.length_append] at h
        omega
      exact List.eq_nil_of_length_eq_zero hlen
    subst hu; rfl
  | succ n ih =>
    simp only [dpdaStepN] at hn
    cases hm : dpdaStepN M n ⟨q, u ++ w₂, γ⟩ with
    | none => rw [hm] at hn; simp at hn
    | some e =>
      rw [hm] at hn
      rcases dpdaStepN_input_suffix M hm with ⟨p₁, hp₁⟩
      rcases dpda_step?_input_suffix M hn with ⟨p₂, hp₂⟩
      simp only at hp₁ hp₂
      have hu_eq : u = p₁ ++ p₂ := by
        have : u ++ w₂ = (p₁ ++ p₂) ++ w₂ := by rw [hp₁, hp₂, List.append_assoc]
        exact List.append_cancel_right this
      have he_eq : e = ⟨e.state, p₂ ++ w₂, e.stack⟩ := by
        cases e; simp only at hp₂; simp only [hp₂]
      have hm' : dpdaStepN M n ⟨q, p₁ ++ (p₂ ++ w₂), γ⟩ = some ⟨e.state, p₂ ++ w₂, e.stack⟩ := by
        rw [← List.append_assoc, ← hu_eq, ← he_eq]; exact hm
      have hpre := ih hm'
      have hpre2 := dpdaStepN_append M hpre p₂ []
      simp only [List.nil_append, List.append_nil, ← hu_eq] at hpre2
      have hstep' : M.step? ⟨e.state, p₂, e.stack⟩ = some ⟨q', [], γ'⟩ := by
        cases p₂ with
        | nil =>
          exact dpda_step?_input_drop M hn hp₂ (by simp) (Or.inr rfl)
        | cons a rest =>
          exact dpda_step?_input_drop M hn hp₂ (by simp) (Or.inl (List.cons_ne_nil a rest))
      simp only [dpdaStepN, hpre2, Option.bind_some, hstep']

/-- Right language accepted by `M` starting from state `q` and stack `γ`. -/
@[expose] def rightLang (M : DPDA Q V Γ) (q : Q) (γ : List Γ) : Language V :=
  { w | ∃ qf ∈ M.accept, ∃ γf n, dpdaStepN M n ⟨q, w, γ⟩ = some ⟨qf, [], γf⟩ }

/-- Configuration `(q, γ)` reached at the exact moment `M` finishes reading `x`. -/
@[expose] def FirstRead (M : DPDA Q V Γ) (x : List V) (q : Q) (γ : List Γ) : Prop :=
  ∃ n, dpdaStepN M n (M.initial x) = some ⟨q, [], γ⟩ ∧
    ∀ t < n, ∀ e, dpdaStepN M t (M.initial x) = some e → e.input ≠ []

/-- The left quotient `x⁻¹ L(M)` equals `rightLang M q γ` at the first-read configuration. -/
theorem firstRead_leftQuotient (M : DPDA Q V Γ) {x : List V} {q : Q} {γ : List Γ}
    (hfr : FirstRead M x q γ) (w : List V) :
    x ++ w ∈ Acceptor.language M ↔ w ∈ rightLang M q γ := by
  change Acceptor.Accepts M (x ++ w) ↔ _
  rw [DPDA.accepts_iff]
  rcases hfr with ⟨n, hn, hprior⟩
  have hprefix : dpdaStepN M n (M.initial (x ++ w)) = some ⟨q, w, γ⟩ := by
    have h := dpdaStepN_append M hn w []
    simpa [DPDA.initial] using h
  constructor
  · rintro ⟨qf, hqf, γf, hrun⟩
    rcases (reflTransGen_step_iff_exists_dpdaStepN M _ _).mp hrun with ⟨m, hm⟩
    have hnm : n ≤ m := by
      by_contra hlt
      push Not at hlt
      rcases dpdaStepN_some_of_le M (le_of_lt hlt) hn with ⟨e, he, _⟩
      have he_app := dpdaStepN_append M he w []
      simp only [DPDA.initial, List.append_nil] at he_app
      have heq : (some ⟨qf, [], γf⟩ : Option (DPDA.Config Q V Γ)) =
          some ⟨e.state, e.input ++ w, e.stack⟩ :=
        hm.symm.trans he_app
      have hinp : ([] : List V) = e.input ++ w := (DPDA.Config.mk.inj (Option.some.inj heq)).2.1
      have he0 : e.input = [] := (List.append_eq_nil_iff.mp hinp.symm).1
      exact hprior m hlt e he he0
    rcases dpdaStepN_some_of_le M hnm hm with ⟨e, he, hrem⟩
    rw [hprefix, Option.some.injEq] at he
    subst he
    exact ⟨qf, hqf, γf, m - n, hrem⟩
  · rintro ⟨qf, hqf, γf, k, hk⟩
    refine ⟨qf, hqf, γf, (reflTransGen_step_iff_exists_dpdaStepN M _ _).mpr ⟨n + k, ?_⟩⟩
    rw [dpdaStepN_add, hprefix, Option.bind_some, hk]

/-- If `M` never finishes reading `x`, then the left quotient `x⁻¹ L(M)` is empty. -/
theorem not_firstRead_leftQuotient_empty (M : DPDA Q V Γ) {x : List V}
    (hno : ∀ q γ, ¬ FirstRead M x q γ) (w : List V) :
    x ++ w ∉ Acceptor.language M := by
  classical
  intro hmem
  rcases (DPDA.accepts_iff M (x ++ w)).mp hmem with ⟨qf, _, γf, hrun⟩
  rcases (reflTransGen_step_iff_exists_dpdaStepN M _ _).mp hrun with ⟨m, hm⟩
  have hex : ∃ t ≤ m, ∃ e, dpdaStepN M t (M.initial (x ++ w)) = some e ∧
      e.input.length ≤ w.length := by
    exact ⟨m, le_rfl, ⟨qf, [], γf⟩, hm, by simp⟩
  set t0 := Nat.find hex
  have ht0_spec := Nat.find_spec hex
  rcases ht0_spec with ⟨ht0_le, e0, he0, he0_len⟩
  change dpdaStepN M t0 (M.initial (x ++ w)) = some e0 at he0
  have hprior : ∀ t < t0, ∀ e, dpdaStepN M t (M.initial (x ++ w)) = some e →
      w.length < e.input.length := by
    intro t ht e he
    by_contra hle; push Not at hle
    exact Nat.find_min hex ht ⟨le_trans (le_of_lt ht) ht0_le, e, he, hle⟩
  have he0_inp : e0.input = w := by
    cases ht0 : t0 with
    | zero =>
      rw [ht0] at he0
      simp only [dpdaStepN, DPDA.initial, Option.some.injEq] at he0
      subst he0
      simp only [List.length_append] at he0_len
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hx0]
    | succ t' =>
      rw [ht0] at he0
      rcases dpdaStepN_some_of_le M (Nat.le_succ t') he0 with ⟨ep, hep, hstep⟩
      rw [show t' + 1 - t' = 1 by omega] at hstep
      simp only [dpdaStepN, Option.bind_some] at hstep
      have hgt : w.length < ep.input.length := hprior t' (by omega) ep hep
      have hdiff := (dpda_step?_input_len_le M hstep).2
      have hlen_eq : e0.input.length = w.length := by omega
      rcases dpdaStepN_input_suffix M he0 with ⟨u, hu⟩
      simp only [DPDA.initial] at hu
      have hulen : x.length = u.length := by
        have := congrArg List.length hu; simp only [List.length_append] at this; omega
      have := List.append_inj hu hulen
      exact this.2.symm
  rcases e0 with ⟨q0, inp0, stk0⟩
  simp only [DPDA.initial] at he0 he0_inp
  rw [he0_inp] at he0
  have hdrop := dpdaStepN_input_drop M he0
  apply hno q0 stk0
  refine ⟨t0, hdrop, fun t ht e he ↦ ?_⟩
  have he_app := dpdaStepN_append M he w []
  simp only [DPDA.initial, List.append_nil] at he_app
  have hgt := hprior t ht ⟨e.state, e.input ++ w, e.stack⟩ he_app
  simp only [List.length_append] at hgt
  intro h0; rw [h0] at hgt; simp at hgt

/-- A `DPDA` run from `(q, w, α)` consuming `w` and emptying `α` in state `r`. -/
@[expose] def PopRun (M : DPDA Q V Γ) (q : Q) (w : List V) (α : List Γ) (r : Q) : Prop :=
  ∃ n, dpdaStepN M n ⟨q, w, α⟩ = some ⟨r, [], []⟩

/-- State-transition relation induced by popping stack segment `α` on some input word. -/
@[expose] def popRel (M : DPDA Q V Γ) (α : List Γ) : Set (Q × Q) :=
  { qr | ∃ w, PopRun M qr.1 w α qr.2 }

/-- State-transition relation induced by popping stack segment `α` on empty input. -/
@[expose] def epsPopRel (M : DPDA Q V Γ) (α : List Γ) : Set (Q × Q) :=
  { qr | PopRun M qr.1 [] α qr.2 }

/-- States from which `M` reaches an accepting configuration on `ε` without emptying `α`. -/
@[expose] def epsVisSet (M : DPDA Q V Γ) (α : List Γ) : Set Q :=
  { q | ∃ qf ∈ M.accept, ∃ σf, σf ≠ [] ∧ ∃ n, dpdaStepN M n ⟨q, [], α⟩ = some ⟨qf, [], σf⟩ }

/-- Words accepted from `(q, α)` without ever emptying the stack segment `α`. -/
@[expose] def stayAccept (M : DPDA Q V Γ) (q : Q) (α : List Γ) : Language V :=
  { w | ∃ qf ∈ M.accept, ∃ σf, σf ≠ [] ∧ ∃ n, dpdaStepN M n ⟨q, w, α⟩ = some ⟨qf, [], σf⟩ }

/-- A `DPDA` cannot take any step from an empty stack. -/
theorem dpdaStepN_empty_stack_inv (M : DPDA Q V Γ) {n : ℕ} {q : Q} {w : List V}
    {d : DPDA.Config Q V Γ} (h : dpdaStepN M n ⟨q, w, []⟩ = some d) :
    n = 0 ∧ d = ⟨q, w, []⟩ := by
  cases n with
  | zero =>
    simp only [dpdaStepN, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ n =>
    rw [dpdaStepN_succ_left] at h
    simp [DPDA.step?] at h

/-- Lifting a popping run over trailing input `w₂` and deeper stack `δ`. -/
theorem popRun_append (M : DPDA Q V Γ) {q r : Q} {w : List V} {α : List Γ}
    (h : PopRun M q w α r) (w₂ : List V) (δ : List Γ) :
    ∃ n, dpdaStepN M n ⟨q, w ++ w₂, α ++ δ⟩ = some ⟨r, w₂, δ⟩ := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, by simpa using dpdaStepN_append M hn w₂ δ⟩

/-- Sequential composition of two popping runs. -/
theorem popRun_trans (M : DPDA Q V Γ) {q r s : Q} {w₁ w₂ : List V} {α₁ α₂ : List Γ}
    (h₁ : PopRun M q w₁ α₁ r) (h₂ : PopRun M r w₂ α₂ s) :
    PopRun M q (w₁ ++ w₂) (α₁ ++ α₂) s := by
  rcases popRun_append M h₁ w₂ α₂ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  exact ⟨n₁ + n₂, by rw [dpdaStepN_add, hn₁, Option.bind_some, hn₂]⟩

/-- Decomposing a `DPDA` run on `α ++ δ` into staying above `δ` or first popping `α`. -/
theorem dpdaStepN_decompose_stack (M : DPDA Q V Γ) {n : ℕ} {q qf : Q} {w : List V}
    {α δ γf : List Γ} (h : dpdaStepN M n ⟨q, w, α ++ δ⟩ = some ⟨qf, [], γf⟩) :
    (∃ σf, σf ≠ [] ∧ γf = σf ++ δ ∧ dpdaStepN M n ⟨q, w, α⟩ = some ⟨qf, [], σf⟩) ∨
    (∃ r w₁ w₂ n₁ n₂, w = w₁ ++ w₂ ∧ n₁ + n₂ = n ∧
      dpdaStepN M n₁ ⟨q, w₁, α⟩ = some ⟨r, [], []⟩ ∧
      dpdaStepN M n₂ ⟨r, w₂, δ⟩ = some ⟨qf, [], γf⟩) := by
  classical
  by_cases hreach : ∃ t ≤ n, ∃ e, dpdaStepN M t ⟨q, w, α ++ δ⟩ = some e ∧
      e.stack.length ≤ δ.length
  · right
    let t0 := Nat.find hreach
    rcases Nat.find_spec hreach with ⟨ht0_le, e0, he0, he0_len⟩
    have hprior : ∀ t < t0, ∀ e, dpdaStepN M t ⟨q, w, α ++ δ⟩ = some e →
        δ.length < e.stack.length := by
      intro t ht e he
      by_contra hle; push Not at hle
      exact Nat.find_min hreach ht ⟨le_trans (le_of_lt ht) ht0_le, e, he, hle⟩
    rcases dpdaStepN_stack_above M he0 hprior with ⟨σ0, hσ0, hrun_stk⟩
    have hσ0_nil : σ0 = [] := by
      have : σ0.length + δ.length ≤ δ.length := by
        rw [← List.length_append, ← hσ0]; exact he0_len
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hσ0_nil
    simp only [List.nil_append] at hσ0
    rcases dpdaStepN_input_suffix M he0 with ⟨w₁, hw₁⟩
    simp only at hw₁
    have hrun_stk' : dpdaStepN M t0 ⟨q, w₁ ++ e0.input, α⟩ = some ⟨e0.state, e0.input, []⟩ := by
      rw [← hw₁]; exact hrun_stk
    have hpop := dpdaStepN_input_drop M hrun_stk'
    rcases dpdaStepN_some_of_le M ht0_le h with ⟨e0', he0', hrem⟩
    rw [he0, Option.some.injEq] at he0'; subst he0'
    rcases e0 with ⟨q0, inp0, stk0⟩
    simp only at hσ0 hw₁ hpop hrem
    subst hσ0
    exact ⟨q0, w₁, inp0, t0, n - t0, hw₁, by omega, hpop, hrem⟩
  · left
    push Not at hreach
    have hprior : ∀ t < n, ∀ e, dpdaStepN M t ⟨q, w, α ++ δ⟩ = some e →
        δ.length < e.stack.length := fun t ht ↦ hreach t (le_of_lt ht)
    rcases dpdaStepN_stack_above M h hprior with ⟨σf, hσf, hrun⟩
    have hgt := hreach n le_rfl ⟨qf, [], γf⟩ h
    have hne : σf ≠ [] := by intro h0; rw [h0, List.nil_append] at hσf; rw [hσf] at hgt; simp at hgt
    exact ⟨σf, hne, hσf, hrun⟩

/-- Right-language decomposition across a stack boundary `α ++ δ`. -/
theorem rightLang_append_iff (M : DPDA Q V Γ) (q : Q) (α δ : List Γ) (w : List V) :
    w ∈ rightLang M q (α ++ δ) ↔
      w ∈ stayAccept M q α ∨
      ∃ r w₁ w₂, w = w₁ ++ w₂ ∧ PopRun M q w₁ α r ∧ w₂ ∈ rightLang M r δ := by
  constructor
  · rintro ⟨qf, hqf, γf, n, hn⟩
    rcases dpdaStepN_decompose_stack M hn with
      ⟨σf, hne, _, hrun⟩ | ⟨r, w₁, w₂, n₁, n₂, rfl, _, hpop, hrem⟩
    · exact Or.inl ⟨qf, hqf, σf, hne, n, hrun⟩
    · exact Or.inr ⟨r, w₁, w₂, rfl, ⟨n₁, hpop⟩, ⟨qf, hqf, γf, n₂, hrem⟩⟩
  · rintro (⟨qf, hqf, σf, _, n, hn⟩ | ⟨r, w₁, w₂, rfl, hpop, ⟨qf, hqf, γf, n₂, hn₂⟩⟩)
    · refine ⟨qf, hqf, σf ++ δ, n, ?_⟩
      simpa using dpdaStepN_append M hn [] δ
    · rcases popRun_append M hpop w₂ δ with ⟨n₁, hn₁⟩
      exact ⟨qf, hqf, γf, n₁ + n₂, by rw [dpdaStepN_add, hn₁, Option.bind_some, hn₂]⟩

/-- Popping `α₁ ++ α₂` factors into popping `α₁` followed by popping `α₂`. -/
theorem popRun_append_iff (M : DPDA Q V Γ) (q r : Q) (w : List V) (α₁ α₂ : List Γ) :
    PopRun M q w (α₁ ++ α₂) r ↔
      ∃ s w₁ w₂, w = w₁ ++ w₂ ∧ PopRun M q w₁ α₁ s ∧ PopRun M s w₂ α₂ r := by
  constructor
  · rintro ⟨n, hn⟩
    rcases dpdaStepN_decompose_stack M hn with
      ⟨σf, hne, hEq, _⟩ | ⟨s, w₁, w₂, n₁, n₂, rfl, _, h1, h2⟩
    · have : σf.length + α₂.length = 0 := by rw [← List.length_append, ← hEq]; rfl
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
    · exact ⟨s, w₁, w₂, rfl, ⟨n₁, h1⟩, ⟨n₂, h2⟩⟩
  · rintro ⟨s, w₁, w₂, rfl, h1, h2⟩
    exact popRun_trans M h1 h2

/-- Relational composition law for `popRel` on concatenated stack segments. -/
theorem popRel_append (M : DPDA Q V Γ) (α₁ α₂ : List Γ) :
    popRel M (α₁ ++ α₂) = { qr | ∃ s, (qr.1, s) ∈ popRel M α₁ ∧ (s, qr.2) ∈ popRel M α₂ } := by
  ext ⟨q, r⟩
  simp only [popRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hpop⟩
    rcases (popRun_append_iff M q r w α₁ α₂).mp hpop with ⟨s, w₁, w₂, _, h1, h2⟩
    exact ⟨s, ⟨w₁, h1⟩, ⟨w₂, h2⟩⟩
  · rintro ⟨s, ⟨w₁, h1⟩, ⟨w₂, h2⟩⟩
    exact ⟨w₁ ++ w₂, popRun_trans M h1 h2⟩

/-- Relational composition law for `epsPopRel` on concatenated stack segments. -/
theorem epsPopRel_append (M : DPDA Q V Γ) (α₁ α₂ : List Γ) :
    epsPopRel M (α₁ ++ α₂) =
      { qr | ∃ s, (qr.1, s) ∈ epsPopRel M α₁ ∧ (s, qr.2) ∈ epsPopRel M α₂ } := by
  ext ⟨q, r⟩
  simp only [epsPopRel, Set.mem_ofPred_eq]
  constructor
  · intro hpop
    rcases (popRun_append_iff M q r [] α₁ α₂).mp hpop with ⟨s, w₁, w₂, hw, h1, h2⟩
    rcases List.append_eq_nil_iff.mp hw.symm with ⟨rfl, rfl⟩
    exact ⟨s, h1, h2⟩
  · rintro ⟨s, h1, h2⟩
    simpa using popRun_trans M h1 h2

/-- Composition law for `epsVisSet` on concatenated stack segments with `α₂ ≠ []`. -/
theorem epsVisSet_append (M : DPDA Q V Γ) {α₁ α₂ : List Γ} (hα₂ : α₂ ≠ []) :
    epsVisSet M (α₁ ++ α₂) =
      epsVisSet M α₁ ∪ { q | ∃ s, (q, s) ∈ epsPopRel M α₁ ∧ s ∈ epsVisSet M α₂ } := by
  ext q
  simp only [epsVisSet, epsPopRel, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, σf, hne, n, hn⟩
    rcases dpdaStepN_decompose_stack M hn with
      ⟨σ₁, hne1, _, h1⟩ | ⟨s, w₁, w₂, n₁, n₂, hw, _, h1, h2⟩
    · exact Or.inl ⟨qf, hqf, σ₁, hne1, n, h1⟩
    · rcases List.append_eq_nil_iff.mp hw.symm with ⟨rfl, rfl⟩
      exact Or.inr ⟨s, ⟨n₁, h1⟩, ⟨qf, hqf, σf, hne, n₂, h2⟩⟩
  · rintro (⟨qf, hqf, σ₁, hne1, n, hn⟩ | ⟨s, ⟨n₁, h1⟩, ⟨qf, hqf, σf, hne, n₂, h2⟩⟩)
    · refine ⟨qf, hqf, σ₁ ++ α₂, List.append_ne_nil_of_right_ne_nil σ₁ hα₂, n, ?_⟩
      simpa using dpdaStepN_append M hn [] α₂
    · have h1' : dpdaStepN M n₁ ⟨q, [], α₁ ++ α₂⟩ = some ⟨s, [], α₂⟩ := by
        simpa using dpdaStepN_append M h1 [] α₂
      exact ⟨qf, hqf, σf, hne, n₁ + n₂, by rw [dpdaStepN_add, h1', Option.bind_some, h2]⟩

/-- Determinism of `ε`-popping: any run popping `α` from `q` agrees with an `ε`-pop run. -/
theorem epsPop_deterministic (M : DPDA Q V Γ) {q r : Q} {α : List Γ}
    (heps : (q, r) ∈ epsPopRel M α) {w : List V} {r' : Q}
    (hpop : PopRun M q w α r') : w = [] ∧ r' = r := by
  rcases heps with ⟨n₁, hn₁⟩
  rcases hpop with ⟨n₂, hn₂⟩
  have hn₁' : dpdaStepN M n₁ ⟨q, w, α⟩ = some ⟨r, w, []⟩ := by
    simpa using dpdaStepN_append M hn₁ w []
  rcases le_total n₁ n₂ with hle | hle
  · rcases dpdaStepN_some_of_le M hle hn₂ with ⟨e, he, hrem⟩
    rw [hn₁', Option.some.injEq] at he; subst he
    rcases dpdaStepN_empty_stack_inv M hrem with ⟨_, hEq⟩
    rcases DPDA.Config.mk.inj hEq with ⟨hr, hw, _⟩
    exact ⟨hw.symm, hr⟩
  · rcases dpdaStepN_some_of_le M hle hn₁' with ⟨e, he, hrem⟩
    rw [hn₂, Option.some.injEq] at he; subst he
    rcases dpdaStepN_empty_stack_inv M hrem with ⟨_, hEq⟩
    rcases DPDA.Config.mk.inj hEq with ⟨hr, hw, _⟩
    exact ⟨hw, hr.symm⟩

/-- If `α` can be `ε`-popped from `q`, staying above `α` only accepts on empty input. -/
theorem stayAccept_of_epsPop (M : DPDA Q V Γ) {q r : Q} {α : List Γ}
    (heps : (q, r) ∈ epsPopRel M α) {w : List V} :
    w ∈ stayAccept M q α ↔ w = [] ∧ q ∈ epsVisSet M α := by
  constructor
  · rintro ⟨qf, hqf, σf, hne, n₂, hn₂⟩
    rcases heps with ⟨n₁, hn₁⟩
    have hn₁' : dpdaStepN M n₁ ⟨q, w, α⟩ = some ⟨r, w, []⟩ := by
      simpa using dpdaStepN_append M hn₁ w []
    rcases le_total n₁ n₂ with hle | hle
    · rcases dpdaStepN_some_of_le M hle hn₂ with ⟨e, he, hrem⟩
      rw [hn₁', Option.some.injEq] at he; subst he
      rcases dpdaStepN_empty_stack_inv M hrem with ⟨_, hEq⟩
      exact absurd (DPDA.Config.mk.inj hEq).2.2 hne
    · rcases dpdaStepN_some_of_le M hle hn₁' with ⟨e, he, hrem⟩
      rw [hn₂, Option.some.injEq] at he; subst he
      have hlen := dpdaStepN_input_len_le M hrem
      simp only [List.length_nil] at hlen
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      exact ⟨rfl, qf, hqf, σf, hne, n₂, hn₂⟩
  · rintro ⟨rfl, hvis⟩; exact hvis

/-- Right language from `(q, α ++ δ)` when `α` `ε`-pops from `q` to `r`. -/
theorem rightLang_of_epsPop (M : DPDA Q V Γ) {q r : Q} {α δ : List Γ}
    (heps : (q, r) ∈ epsPopRel M α) (w : List V) :
    w ∈ rightLang M q (α ++ δ) ↔ (w = [] ∧ q ∈ epsVisSet M α) ∨ w ∈ rightLang M r δ := by
  rw [rightLang_append_iff, stayAccept_of_epsPop M heps]
  constructor
  · rintro (h | ⟨r', w₁, w₂, rfl, hpop, hr⟩)
    · exact Or.inl h
    · rcases epsPop_deterministic M heps hpop with ⟨rfl, rfl⟩
      exact Or.inr (by simpa using hr)
  · rintro (h | hr)
    · exact Or.inl h
    · exact Or.inr ⟨r, [], w, rfl, heps, hr⟩

end DPDABasic


end Papers.arxiv_2309_02749
