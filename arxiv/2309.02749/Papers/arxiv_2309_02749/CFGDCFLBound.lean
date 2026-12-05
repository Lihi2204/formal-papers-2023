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
import Papers.arxiv_2309_02749.CFGDCFLPumping
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 7b): Linear Lower Bound for Non-Regular Deterministic Context-Free Languages

Formalization of the Theorem at `main.tex:296-298` of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`):
if `L` is a non-regular deterministic context-free language and `L ∈ DNREG(f)`, then
`f(n) ∈ Ω(n)`.

## Main results

* `Papers.arxiv_2309_02749.dnreg_bigOmega_of_isDeterministicContextFree_not_regular` (Theorem,
  `main.tex:296-298`): every non-regular DCFL `L ∈ DNREG(f)` satisfies `IsBigOmega f id`.
-/

public section

namespace Papers.arxiv_2309_02749

open Cslib Cslib.Automata

/-! ### Section 4: Irreducible stacks, ridge decomposition, Ramsey, and Arden's lemma -/

section DPDAArden

variable {Q V Γ : Type}

private lemma exists_irreducible_of_not_isRegular [Finite Q] [Finite Γ] (M : DPDA Q V Γ)
    (hNR : ¬ (Acceptor.language M).IsRegular) (H : ℕ) :
    ∃ x q γ, FirstRead M x q γ ∧ H ≤ γ.length ∧
      ∀ x' q' γ', FirstRead M x' q' γ' → rightLang M q' γ' = rightLang M q γ →
        γ.length ≤ γ'.length := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype Γ := Fintype.ofFinite Γ
  by_contra hno
  push Not at hno
  have hshort : ∀ x q γ, FirstRead M x q γ →
      ∃ q' γ', γ'.length < H ∧ rightLang M q' γ' = rightLang M q γ := by
    intro x q γ hfr
    induction hlen : γ.length using Nat.strong_induction_on generalizing x q γ with
    | ind len ih =>
      by_cases hlt : len < H
      · exact ⟨q, γ, hlen ▸ hlt, rfl⟩
      · rcases hno x q γ hfr (by omega) with ⟨x', q', γ', hfr', heq, hlt'⟩
        rcases ih γ'.length (by omega) x' q' γ' hfr' rfl with ⟨q'', γ'', hlt'', heq''⟩
        exact ⟨q'', γ'', hlt'', heq''.trans heq⟩
  let quot (x : List V) : Language V := { w | x ++ w ∈ Acceptor.language M }
  have hfin_range : (Set.range quot).Finite := by
    let S_small : Set (Language V) :=
      insert (0 : Language V)
        ((fun p : Q × { l : List Γ // l.length < H } ↦ rightLang M p.1 p.2.1) '' Set.univ)
    have hfin_lists : { l : List Γ | l.length < H }.Finite := by
      have hunion : { l : List Γ | l.length < H } =
          ⋃ k : Fin H, { l : List Γ | l.length = k.val } := by
        ext l; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact ⟨fun h ↦ ⟨⟨l.length, h⟩, rfl⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [hunion]
      refine Set.finite_iUnion fun k ↦ ?_
      refine Set.Finite.of_surjOn (fun f : Fin k.val → Γ ↦ List.ofFn f) ?_
        (Set.toFinite Set.univ)
      intro l hl
      have hlk : l.length = k.val := hl
      exact ⟨fun i ↦ l[i.val]'(by have := i.isLt; omega), Set.mem_univ _, by
        apply List.ext_getElem (by simp [hlk]); intro i _ _; simp⟩
    have hfin_small : S_small.Finite := by
      have : Finite { l : List Γ // l.length < H } := hfin_lists.to_subtype
      exact (Set.toFinite _).image _ |>.insert (0 : Language V)
    refine hfin_small.subset ?_
    rintro L' ⟨x, rfl⟩
    by_cases hex : ∃ q γ, FirstRead M x q γ
    · rcases hex with ⟨q, γ, hfr⟩
      rcases hshort x q γ hfr with ⟨q', γ', hlt, heq⟩
      right
      refine ⟨(q', ⟨γ', hlt⟩), Set.mem_univ _, ?_⟩
      ext w
      change w ∈ rightLang M q' γ' ↔ x ++ w ∈ Acceptor.language M
      rw [heq, firstRead_leftQuotient M hfr]
    · push Not at hex
      left
      ext w
      change x ++ w ∈ Acceptor.language M ↔ False
      exact ⟨not_firstRead_leftQuotient_empty M hex w, False.elim⟩
  let Q_dfa := { L' : Language V // L' ∈ Set.range quot }
  have : Fintype Q_dfa := hfin_range.fintype
  have hstep_mem : ∀ (q : Q_dfa) (a : V),
      ({ w | a :: w ∈ q.1 } : Language V) ∈ Set.range quot := by
    rintro ⟨L', x, rfl⟩ a
    refine ⟨x ++ [a], ?_⟩
    ext w
    change x ++ [a] ++ w ∈ Acceptor.language M ↔ x ++ a :: w ∈ Acceptor.language M
    simp only [List.append_assoc, List.singleton_append]
  let D : DFA V Q_dfa :=
    { step := fun q a ↦ ⟨{ w | a :: w ∈ q.1 }, hstep_mem q a⟩
      start := ⟨quot [], ⟨[], rfl⟩⟩
      accept := { q | [] ∈ q.1 } }
  have hD_eval : ∀ w : List V, (D.eval w).1 = quot w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, DFA.evalFrom_singleton]
      change { u | a :: u ∈ (D.eval w).1 } = quot (w ++ [a])
      rw [ih]
      ext u
      change w ++ a :: u ∈ Acceptor.language M ↔ w ++ [a] ++ u ∈ Acceptor.language M
      simp only [List.append_assoc, List.singleton_append]
  have hD_acc : D.accepts = Acceptor.language M := by
    ext w
    change [] ∈ (D.eval w).1 ↔ w ∈ Acceptor.language M
    rw [hD_eval]
    change w ++ [] ∈ Acceptor.language M ↔ w ∈ Acceptor.language M
    simp only [List.append_nil]
  exact hNR ⟨Q_dfa, inferInstance, D, hD_acc⟩

private def dpdaMaxRep [Fintype Q] [Fintype V] [Fintype Γ] (M : DPDA Q V Γ) : ℕ :=
  max 1 (Finset.univ.sup fun p : Q × Γ × Option V ↦
    match M.transition p.1 p.2.1 p.2.2 with
    | none => 0
    | some mv => mv.replacement.length)

private lemma dpda_step?_stack_growth [Fintype Q] [Fintype V] [Fintype Γ] (M : DPDA Q V Γ)
    {c d : DPDA.Config Q V Γ} (h : M.step? c = some d) :
    d.stack.length ≤ c.stack.length + dpdaMaxRep M := by
  rcases c with ⟨q, inp, stk⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons A tail =>
    simp only [DPDA.step?] at h
    cases he : M.transition q A none with
    | some mv =>
      rw [he] at h; simp only [Option.some.injEq] at h; subst h
      have hmv : mv.replacement.length ≤ dpdaMaxRep M := by
        have h1 : (match M.transition q A none with
            | none => 0 | some m => m.replacement.length) ≤
            Finset.univ.sup fun p : Q × Γ × Option V ↦
              match M.transition p.1 p.2.1 p.2.2 with
              | none => 0 | some m => m.replacement.length :=
          Finset.le_sup (f := fun p : Q × Γ × Option V ↦
            match M.transition p.1 p.2.1 p.2.2 with
            | none => 0 | some m => m.replacement.length) (Finset.mem_univ (q, A, none))
        rw [he] at h1
        exact le_trans h1 (le_max_right 1 _)
      simp only [List.length_append, List.length_cons]; omega
    | none =>
      rw [he] at h; dsimp only at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        dsimp only at h
        cases hr : M.transition q A (some a) with
        | none => rw [hr] at h; simp at h
        | some mv =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hmv : mv.replacement.length ≤ dpdaMaxRep M := by
            have h1 : (match M.transition q A (some a) with
                | none => 0 | some m => m.replacement.length) ≤
                Finset.univ.sup fun p : Q × Γ × Option V ↦
                  match M.transition p.1 p.2.1 p.2.2 with
                  | none => 0 | some m => m.replacement.length :=
              Finset.le_sup (f := fun p : Q × Γ × Option V ↦
                match M.transition p.1 p.2.1 p.2.2 with
                | none => 0 | some m => m.replacement.length) (Finset.mem_univ (q, A, some a))
            rw [hr] at h1
            exact le_trans h1 (le_max_right 1 _)
          simp only [List.length_append, List.length_cons]; omega

/-- Given a `n`-step run from `c₀` (stack height `1`) to `c_end` (stack height `H`), construct a
strictly increasing ridge sequence `r : ℕ → ℕ` ending at `r m = n` with at least `H / K` points
strictly below `n` where the stack height strictly increases and never dips back afterward. -/
private lemma exists_ridge_chain [Fintype Q] [Fintype V] [Fintype Γ] (M : DPDA Q V Γ)
    {x : List V} {q : Q} {γ : List Γ} {n : ℕ}
    (hn : dpdaStepN M n (M.initial x) = some ⟨q, [], γ⟩) :
    ∀ k : ℕ, k * dpdaMaxRep M + 1 < γ.length →
      ∃ rs : Fin k → ℕ,
        StrictMono rs ∧
        (∀ i, rs i < n) ∧
        (∀ i, ∃ c, dpdaStepN M (rs i) (M.initial x) = some c ∧
          ∀ t, rs i < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
            c.stack.length < e.stack.length) := by
  classical
  -- Helper: given a ridge time `u ≤ n` with `c_u.stack.length > 1`, find the largest `v < u`
  -- with `c_v.stack.length < c_u.stack.length`; it satisfies `c_u.stack.length ≤ c_v.stack.length +
  -- K`.
  have hprev : ∀ (u : ℕ) (hu : u ≤ n) (cu : DPDA.Config Q V Γ),
      dpdaStepN M u (M.initial x) = some cu →
      (∀ t, u < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
        cu.stack.length < e.stack.length) →
      1 < cu.stack.length →
      ∃ v < u, ∃ cv, dpdaStepN M v (M.initial x) = some cv ∧
        cv.stack.length < cu.stack.length ∧
        cu.stack.length ≤ cv.stack.length + dpdaMaxRep M ∧
        (∀ t, v < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
          cv.stack.length < e.stack.length) := by
    intro u hu cu hcu hridge hgt1
    let S_low : Finset ℕ := (Finset.range u).filter fun t ↦
      ∃ e, dpdaStepN M t (M.initial x) = some e ∧ e.stack.length < cu.stack.length
    have h0_mem : 0 ∈ S_low := by
      have hu_pos : 0 < u := by
        cases u with
        | zero =>
          simp only [dpdaStepN_zero, DPDA.initial, Option.some.injEq] at hcu
          subst hcu; simp at hgt1
        | succ _ => exact Nat.succ_pos _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_pos,
        ⟨M.initial x, rfl, by simpa [DPDA.initial] using hgt1⟩⟩
    have hne : S_low.Nonempty := ⟨0, h0_mem⟩
    let v := S_low.max' hne
    have hv_mem : v ∈ S_low := Finset.max'_mem S_low hne
    rcases Finset.mem_filter.mp hv_mem with ⟨hv_rng, cv, hcv, hcv_lt⟩
    have hv_lt_u : v < u := Finset.mem_range.mp hv_rng
    have hmax : ∀ t, v < t → t < u → ∀ e, dpdaStepN M t (M.initial x) = some e →
        cu.stack.length ≤ e.stack.length := by
      intro t hvt htu e he
      by_contra hlt; push Not at hlt
      have htm : t ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htu, ⟨e, he, hlt⟩⟩
      have := Finset.le_max' S_low t htm
      omega
    -- Check `cu.stack.length ≤ cv.stack.length + dpdaMaxRep M` via step `v → v + 1`:
    rcases dpdaStepN_some_of_le M (show v + 1 ≤ u by omega) hcu with ⟨cv1, hcv1, _⟩
    have hstep_v : M.step? cv = some cv1 := by
      simp only [dpdaStepN_succ, hcv, Option.bind_some] at hcv1; exact hcv1
    have hgrowth := dpda_step?_stack_growth M hstep_v
    have hcv1_ge : cu.stack.length ≤ cv1.stack.length := by
      by_cases hvu : v + 1 = u
      · rw [hvu] at hcv1; rw [hcu, Option.some.injEq] at hcv1; rw [hcv1]
      · exact hmax (v + 1) (Nat.lt_succ_self v) (by omega) cv1 hcv1
    refine ⟨v, hv_lt_u, cv, hcv, hcv_lt, by omega, fun t hvt htn e he ↦ ?_⟩
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact lt_of_lt_of_le hcv_lt (hmax t hvt htu e he)
    · rw [hcu, Option.some.injEq] at he; subst he; exact hcv_lt
    · exact lt_trans hcv_lt (hridge t hut htn e he)
  -- Build a decreasing chain of `k` ridge times starting strictly below `n`:
  have hbuild : ∀ k : ℕ, ∀ u ≤ n, ∀ cu, dpdaStepN M u (M.initial x) = some cu →
      (∀ t, u < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
        cu.stack.length < e.stack.length) →
      k * dpdaMaxRep M + 1 < cu.stack.length →
      ∃ rs : Fin k → ℕ, StrictMono rs ∧ (∀ i, rs i < u) ∧
        (∀ i, ∃ c, dpdaStepN M (rs i) (M.initial x) = some c ∧
          ∀ t, rs i < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
            c.stack.length < e.stack.length) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
    | succ k ihk =>
      intro u hu cu hcu hridge hgt
      have hgt1 : 1 < cu.stack.length := by omega
      rcases hprev u hu cu hcu hridge hgt1 with ⟨v, hvu, cv, hcv, _, hgrow, hv_ridge⟩
      have hcv_gt : k * dpdaMaxRep M + 1 < cv.stack.length := by
        have : (k + 1) * dpdaMaxRep M = k * dpdaMaxRep M + dpdaMaxRep M := by ring
        omega
      rcases ihk v (by omega) cv hcv hv_ridge hcv_gt with ⟨rs', hmono', hlt', hr'⟩
      refine ⟨Fin.snoc rs' v, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hij; exfalso; exact not_lt_of_ge (Fin.le_last j) hij
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hlt' i'
          · intro hij; simp only [Fin.snoc_castSucc]
            exact hmono' (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.snoc_last]; exact hvu
        · simp only [Fin.snoc_castSucc]; exact lt_trans (hlt' i') hvu
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.snoc_last]; exact ⟨cv, hcv, hv_ridge⟩
        · simp only [Fin.snoc_castSucc]; exact hr' i'
  intro k hk
  exact hbuild k n le_rfl ⟨q, [], γ⟩ hn (fun t ht htn ↦ absurd ht (not_lt_of_ge htn)) hk

private lemma dpda_ridge_segment (M : DPDA Q V Γ) {x : List V} {n : ℕ}
    {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2n : r₂ ≤ n)
    {c₁ c₂ : DPDA.Config Q V Γ}
    (hc₁ : dpdaStepN M r₁ (M.initial x) = some c₁)
    (hc₂ : dpdaStepN M r₂ (M.initial x) = some c₂)
    (hridge₁ : ∀ t, r₁ < t → t ≤ n → ∀ e, dpdaStepN M t (M.initial x) = some e →
      c₁.stack.length < e.stack.length) :
    ∃ (B : Γ) (δ₁ : List Γ) (u : List V) (α : List Γ),
      c₁.stack = B :: δ₁ ∧ c₁.input = u ++ c₂.input ∧ c₂.stack = α ++ δ₁ ∧
      2 ≤ α.length ∧
      ∃ m > 0, dpdaStepN M m ⟨c₁.state, u, [B]⟩ = some ⟨c₂.state, [], α⟩ := by
  rcases c₁ with ⟨q₁, inp₁, stk₁⟩
  simp only at hridge₁ ⊢
  have hc1_ne : stk₁ ≠ [] := by
    rcases dpdaStepN_some_of_le M (le_of_lt h12) hc₂ with ⟨e, he, hrem⟩
    rw [hc₁, Option.some.injEq] at he; subst he
    intro h0
    have h1 : r₂ - r₁ ≠ 0 := by omega
    rw [h0] at hrem
    exact h1 (dpdaStepN_empty_stack_inv M hrem).1
  cases stk₁ with
  | nil => exact absurd rfl hc1_ne
  | cons B δ₁ =>
    rcases dpdaStepN_some_of_le M (le_of_lt h12) hc₂ with ⟨e, he, hrem⟩
    rw [hc₁, Option.some.injEq] at he; subst he
    have habove : ∀ t < r₂ - r₁, ∀ e',
        dpdaStepN M t ⟨q₁, inp₁, [B] ++ δ₁⟩ = some e' → δ₁.length < e'.stack.length := by
      intro t ht e' he'
      cases t with
      | zero =>
        simp only [dpdaStepN_zero, Option.some.injEq] at he'; subst he'; simp
      | succ t' =>
        have hfull : dpdaStepN M (r₁ + (t' + 1)) (M.initial x) = some e' := by
          rw [dpdaStepN_add, hc₁, Option.bind_some]
          exact he'
        have hgt := hridge₁ (r₁ + (t' + 1)) (by omega) (by omega) e' hfull
        simp only [List.length_cons] at hgt; omega
    have hrem' : dpdaStepN M (r₂ - r₁) ⟨q₁, inp₁, [B] ++ δ₁⟩ = some c₂ := hrem
    rcases dpdaStepN_stack_above M hrem' habove with ⟨α, hα_eq, hrun_α⟩
    have hgt2 := hridge₁ r₂ h12 h2n c₂ hc₂
    rw [List.length_cons, hα_eq, List.length_append] at hgt2
    rcases dpdaStepN_input_suffix M hrem with ⟨u, hu⟩
    simp only at hu
    have hrun_α' : dpdaStepN M (r₂ - r₁) ⟨q₁, u ++ c₂.input, [B]⟩ =
        some ⟨c₂.state, c₂.input, α⟩ := by
      rw [← hu]; exact hrun_α
    have hdrop := dpdaStepN_input_drop M hrun_α'
    exact ⟨B, δ₁, u, α, rfl, hu, hα_eq, by omega, r₂ - r₁, by omega, hdrop⟩

private lemma dpda_ridge_loop_input_ne_nil (M : DPDA Q V Γ) {x : List V} {q : Q} {γ : List Γ}
    {n r₁ : ℕ} (h1n : r₁ < n) {c₁ : DPDA.Config Q V Γ}
    (hc₁ : dpdaStepN M r₁ (M.initial x) = some c₁)
    (hn : dpdaStepN M n (M.initial x) = some ⟨q, [], γ⟩)
    (hprior : ∀ t < n, ∀ e, dpdaStepN M t (M.initial x) = some e → e.input ≠ [])
    {B : Γ} {δ₁ : List Γ} {u : List V} {α : List Γ}
    (hstk1 : c₁.stack = B :: δ₁)
    (hrun : ∃ m > 0, dpdaStepN M m ⟨c₁.state, u, [B]⟩ = some ⟨c₁.state, [], B :: α⟩) :
    u ≠ [] := by
  rcases c₁ with ⟨q₁, inp₁, stk₁⟩
  simp only at hstk1 hrun
  subst hstk1
  intro hu0
  subst hu0
  rcases hrun with ⟨m, hm_pos, hm⟩
  have hloop : ∀ k : ℕ, dpdaStepN M (k * m) ⟨q₁, inp₁, B :: δ₁⟩ =
      some ⟨q₁, inp₁, B :: listPow α k ++ δ₁⟩ := by
    intro k
    induction k with
    | zero => simp [listPow_zero, dpdaStepN_zero]
    | succ k ih =>
      rw [Nat.succ_mul, dpdaStepN_add, ih, Option.bind_some]
      have hstep := dpdaStepN_append M hm inp₁ (listPow α k ++ δ₁)
      simpa [listPow_succ, List.append_assoc] using hstep
  have hc1_inp_ne : inp₁ ≠ [] := hprior r₁ h1n ⟨q₁, inp₁, B :: δ₁⟩ hc₁
  have hall_ne : ∀ t : ℕ, ∃ e, dpdaStepN M t ⟨q₁, inp₁, B :: δ₁⟩ = some e ∧ e.input = inp₁ := by
    intro t
    have hle : t ≤ (t + 1) * m := by nlinarith
    rcases dpdaStepN_some_of_le M hle (hloop (t + 1)) with ⟨e, he, hrem⟩
    have h1 := dpdaStepN_input_len_le M he
    have h2 := dpdaStepN_input_len_le M hrem
    dsimp only at h1 h2
    have hlen : e.input.length = inp₁.length := by omega
    rcases dpdaStepN_input_suffix M he with ⟨u', hu'⟩
    dsimp only at hu'
    have hu'0 : u' = [] := by
      have := congrArg List.length hu'; simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hu'0, List.nil_append] at hu'
    exact ⟨e, he, hu'.symm⟩
  rcases dpdaStepN_some_of_le M (le_of_lt h1n) hn with ⟨e1, he1, hrem⟩
  rw [hc₁, Option.some.injEq] at he1; subst he1
  rcases hall_ne (n - r₁) with ⟨e2, he2, he2_inp⟩
  rw [hrem, Option.some.injEq] at he2; subst he2
  exact hc1_inp_ne he2_inp.symm

private lemma dpda_loop_iterate (M : DPDA Q V Γ) {p : Q} {B : Γ} {u : List V} {α : List Γ} {m : ℕ}
    (hm : dpdaStepN M m ⟨p, u, [B]⟩ = some ⟨p, [], B :: α⟩) :
    ∀ k : ℕ, dpdaStepN M (k * m) ⟨p, listPow u k, [B]⟩ = some ⟨p, [], B :: listPow α k⟩
  | 0 => by simp [listPow, dpdaStepN]
  | k + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, dpdaStepN_add]
    have h1 := dpdaStepN_append M hm (listPow u k) []
    simp only [List.append_nil, List.nil_append] at h1
    rw [listPow_succ, h1, Option.bind_some]
    have h2 := dpdaStepN_append M (dpda_loop_iterate M hm k) [] α
    simp only [List.append_nil, List.cons_append] at h2
    have hpow : listPow α k ++ α = listPow α (k + 1) := by
      rw [listPow_add, listPow_succ, listPow_zero, List.append_nil]
    rw [hpow] at h2
    exact h2

private lemma popRun_listPow (M : DPDA Q V Γ) {r : Q} {v : List V} {α : List Γ}
    (hv : PopRun M r v α r) :
    ∀ k : ℕ, PopRun M r (listPow v k) (listPow α k) r
  | 0 => ⟨0, by simp [listPow, dpdaStepN]⟩
  | k + 1 => by
    rw [listPow, listPow]
    exact popRun_trans M hv (popRun_listPow M hv k)

private lemma exists_idempotent_cycle [Finite Q] {S : Finset Q} {E₀ : Set (Q × Q)}
    (hidem : E₀ = { qr | ∃ s, (qr.1, s) ∈ E₀ ∧ (s, qr.2) ∈ E₀ })
    (hS : ∀ q ∈ S, ∃ s ∈ S, (s, q) ∈ E₀) {q₀ : Q} (hq₀ : q₀ ∈ S) :
    ∃ rstar ∈ S, (rstar, rstar) ∈ E₀ ∧ (rstar, q₀) ∈ E₀ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have htrans : ∀ {a b c}, (a, b) ∈ E₀ → (b, c) ∈ E₀ → (a, c) ∈ E₀ := fun {a b c} hab hbc ↦ by
    rw [hidem]; exact ⟨b, hab, hbc⟩
  have hstep : ∀ q : Q, ∃ s : Q, q ∈ S → s ∈ S ∧ (s, q) ∈ E₀ := by
    intro q
    by_cases hq : q ∈ S
    · rcases hS q hq with ⟨s, hs, hsq⟩; exact ⟨s, fun _ ↦ ⟨hs, hsq⟩⟩
    · exact ⟨q, fun h ↦ absurd h hq⟩
  choose prev hprev using hstep
  let seq : ℕ → Q := fun k ↦ prev^[k] q₀
  have hseq_mem : ∀ k, seq k ∈ S := by
    intro k
    induction k with
    | zero => exact hq₀
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact (hprev (seq k) ih).1
  have hseq_edge : ∀ k, (seq (k + 1), seq k) ∈ E₀ := by
    intro k
    simp only [seq, Function.iterate_succ_apply']
    exact (hprev (seq k) (hseq_mem k)).2
  have hseq_path : ∀ a b, a < b → (seq b, seq a) ∈ E₀ := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => exact hseq_edge a
    | succ d ihd =>
      have h1 : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [h1]
      exact htrans (hseq_edge (a + d + 1)) ihd
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card Q + 1) ↦ seq i.val) hcard
    with ⟨i₁, i₂, hne, heq⟩
  have hpair : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i₁.val, i₂.val, h, heq⟩
    · exact ⟨i₂.val, i₁.val, h, heq.symm⟩
  rcases hpair with ⟨a, b, hab, hseqEq⟩
  refine ⟨seq a, hseq_mem a, ?_, ?_⟩
  · have hloop := hseq_path a b hab
    rwa [← hseqEq] at hloop
  · cases a with
    | zero =>
      have hloop := hseq_path 0 b hab
      rwa [← hseqEq] at hloop
    | succ a' => exact hseq_path 0 (a' + 1) (Nat.succ_pos a')

private lemma dpda_not_isRegular_contradicts_pumping [Finite Q] [Finite V] [Finite Γ]
    (M : DPDA Q V Γ)
    (hNR : ¬ (Acceptor.language M).IsRegular)
    {D : ℕ} (hD : 0 < D)
    (hpump : ∀ (C : ℕ), 0 < C →
      ∃ N : ℕ, ∀ (p₁ u p₂ : List V) (i : ℕ), u ≠ [] → N ≤ i →
        (p₁ ++ listPow u i ++ p₂).length ≤ C * i →
        p₁ ++ listPow u i ++ p₂ ∈ Acceptor.language M →
        p₁ ++ listPow u (i + D) ++ p₂ ∈ Acceptor.language M) :
    False := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype V := Fintype.ofFinite V
  have : Fintype Γ := Fintype.ofFinite Γ
  let Color := Set (Q × Q) × Set (Q × Q) × Set Q
  have : Fintype Color := inferInstance
  rcases exists_monochromatic_triangle (Color := Color) with ⟨R, hR⟩
  let Tag := Q × Γ × Set Q
  have : Fintype Tag := inferInstance
  let K : ℕ := Fintype.card Tag * R + 1
  let H : ℕ := K * dpdaMaxRep M + 2
  rcases exists_irreducible_of_not_isRegular M hNR H with ⟨x, qTop, γ, hfr, hH, hirred⟩
  rcases hfr with ⟨n, hn, hprior⟩
  rcases exists_ridge_chain M hn K (by omega) with ⟨rs, hrs_mono, hrs_lt, hrs_spec⟩
  choose cs hcs hcs_ridge using hrs_spec
  have hcs_ne : ∀ i, (cs i).stack ≠ [] := by
    intro i h0
    rcases dpdaStepN_some_of_le M (le_of_lt (hrs_lt i)) hn with ⟨e, he, hrem⟩
    rw [hcs i, Option.some.injEq] at he; subst he
    have hci : cs i = ⟨(cs i).state, (cs i).input, []⟩ := by
      cases h : cs i; simp_all
    rw [hci] at hrem
    have := (dpdaStepN_empty_stack_inv M hrem).1
    have := hrs_lt i; omega
  have hseg_end : ∀ i : Fin K, ∃ (B : Γ) (δ top : List Γ) (x₂ : List V),
      (cs i).stack = B :: δ ∧ γ = top ++ δ ∧ top ≠ [] ∧
      (cs i).input = x₂ ∧ x₂ ≠ [] ∧
      ∃ m > 0, dpdaStepN M m ⟨(cs i).state, x₂, [B]⟩ = some ⟨qTop, [], top⟩ := by
    intro i
    rcases dpda_ridge_segment M (hrs_lt i) le_rfl (hcs i) hn (hcs_ridge i) with
      ⟨B, δ, u, top, hstk, hu, hγ_eq, htop_len, m, hm_pos, hm_run⟩
    simp only [List.append_nil] at hu
    have hx2_ne : (cs i).input ≠ [] := hprior (rs i) (hrs_lt i) (cs i) (hcs i)
    exact ⟨B, δ, top, (cs i).input, hstk, hγ_eq, by intro h0; rw [h0] at htop_len; simp at htop_len,
      rfl, hx2_ne, m, hm_pos, hu ▸ hm_run⟩
  choose Bi δi topi x2i hBi_stk hγ_topi htopi_ne hx2i_eq hx2i_ne hx2i_run using hseg_end
  let Si : Fin K → Set Q := fun i ↦ { r | ∃ w, PopRun M qTop w (topi i) r }
  let tag : Fin K → Tag := fun i ↦ ((cs i).state, Bi i, Si i)
  have hfib_tag : ∃ tg : Tag, R < (Finset.univ.filter fun i : Fin K ↦ tag i = tg).card := by
    by_contra hall
    push Not at hall
    have hsum : (Finset.univ : Finset (Fin K)).card =
        ∑ tg : Tag, (Finset.univ.filter fun i : Fin K ↦ tag i = tg).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    have hle : ∑ tg : Tag, (Finset.univ.filter fun i : Fin K ↦ tag i = tg).card ≤
        ∑ _tg : Tag, R := Finset.sum_le_sum fun tg _ ↦ hall tg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum hle
    omega
  rcases hfib_tag with ⟨tg, htg_card⟩
  let Gset : Finset (Fin K) := Finset.univ.filter fun i ↦ tag i = tg
  have hR_le : R ≤ Gset.card := Nat.le_of_lt htg_card
  let castR : Fin R ↪o Fin Gset.card :=
    ⟨⟨fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hR_le⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, Iff.rfl⟩
  let emb : Fin R ↪o Fin K := castR.trans (Gset.orderEmbOfFin rfl)
  have hemb_tag : ∀ i : Fin R, tag (emb i) = tg := fun i ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Gset rfl (castR i))).2
  rcases tg with ⟨p0, B0, S0⟩
  have hemb_state : ∀ i : Fin R, (cs (emb i)).state = p0 :=
    fun i ↦ (Prod.mk.inj (hemb_tag i)).1
  have hemb_B : ∀ i : Fin R, Bi (emb i) = B0 :=
    fun i ↦ (Prod.mk.inj (Prod.mk.inj (hemb_tag i)).2).1
  have hemb_S : ∀ i : Fin R, Si (emb i) = S0 :=
    fun i ↦ (Prod.mk.inj (Prod.mk.inj (hemb_tag i)).2).2
  -- Extract between any `a < b : Fin R` the stack segment `α_{a,b}` with `δ_{emb b} = α_{a,b} ++
  -- δ_{emb a}`!
  have hseg_pair : ∀ {a b : Fin R}, a < b →
      ∃ (u : List V) (α : List Γ),
        (cs (emb a)).input = u ++ (cs (emb b)).input ∧
        δi (emb b) = α ++ δi (emb a) ∧ α ≠ [] ∧
        topi (emb a) = topi (emb b) ++ α ∧
        u ≠ [] ∧
        ∃ m > 0, dpdaStepN M m ⟨p0, u, [B0]⟩ = some ⟨p0, [], B0 :: α⟩ := by
    intro a b hab
    have hlt_r : rs (emb a) < rs (emb b) := hrs_mono (emb.strictMono hab)
    rcases dpda_ridge_segment M hlt_r (le_of_lt (hrs_lt (emb b))) (hcs (emb a)) (hcs (emb b))
        (hcs_ridge (emb a)) with ⟨B', δ', u, α', hstk', hu, hstk2, hα'_len, m, hm_pos, hm_run⟩
    rw [hBi_stk (emb a)] at hstk'
    rcases List.cons.inj hstk' with ⟨rfl, rfl⟩
    rw [hBi_stk (emb b)] at hstk2
    cases α' with
    | nil => simp at hα'_len
    | cons B'' α =>
      simp only [List.cons_append, List.cons.injEq] at hstk2
      rcases hstk2 with ⟨hB'', hδ_eq⟩
      have hB_eq : Bi (emb a) = B0 := hemb_B a
      have hB2_eq : Bi (emb b) = B0 := hemb_B b
      have hB''_eq : B'' = B0 := hB''.symm.trans hB2_eq
      subst B''
      have hα_ne : α ≠ [] := by intro h0; rw [h0] at hα'_len; simp at hα'_len
      have htop_eq : topi (emb a) = topi (emb b) ++ α := by
        have h1 : topi (emb a) ++ δi (emb a) = (topi (emb b) ++ α) ++ δi (emb a) := by
          rw [← hγ_topi (emb a), hγ_topi (emb b), hδ_eq, List.append_assoc]
        exact List.append_cancel_right h1
      have hm_run' : dpdaStepN M m ⟨p0, u, [B0]⟩ = some ⟨p0, [], B0 :: α⟩ := by
        rw [hemb_state a, hemb_state b, hB_eq, hB2_eq] at hm_run; exact hm_run
      have hu_ne : u ≠ [] := dpda_ridge_loop_input_ne_nil M (hrs_lt (emb a))
        (hcs (emb a)) hn hprior (hBi_stk (emb a))
        ⟨m, hm_pos, by rw [hemb_state a, hB_eq]; exact hm_run'⟩
      exact ⟨u, α, hu, hδ_eq, hα_ne, htop_eq, hu_ne, m, hm_pos, hm_run'⟩
  -- Color pairs `(a, b)` using the segment `α_{a, b}`:
  let segα (a b : Fin R) : List Γ :=
    if h : a < b then (hseg_pair h).choose_spec.choose else []
  have hsegα_spec : ∀ {a b : Fin R} (h : a < b),
      δi (emb b) = segα a b ++ δi (emb a) ∧ segα a b ≠ [] ∧
      topi (emb a) = topi (emb b) ++ segα a b := by
    intro a b h
    simp only [segα, dite_eq_left h]
    have hs := (hseg_pair h).choose_spec.choose_spec
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  let colFn : Fin R → Fin R → Color := fun a b ↦
    (popRel M (segα a b), epsPopRel M (segα a b), epsVisSet M (segα a b))
  rcases hR colFn with ⟨a, b, d, hab, hbd, hcol1, hcol2⟩
  have had : a < d := lt_trans hab hbd
  rcases hseg_pair hab with ⟨u₁, α₁, hu₁_inp, hδ₁, hα₁_ne, htop₁, hu₁_ne, m₁, hm₁_pos, hm₁_run⟩
  rcases hseg_pair hbd with ⟨u₂, α₂, hu₂_inp, hδ₂, hα₂_ne, htop₂, hu₂_ne, m₂, hm₂_pos, hm₂_run⟩
  -- Note `segα a b = α₁`, `segα b d = α₂`, and `segα a d = α₂ ++ α₁`!
  have hα1_eq : segα a b = α₁ := List.append_cancel_right ((hsegα_spec hab).1.symm.trans hδ₁)
  have hα2_eq : segα b d = α₂ := List.append_cancel_right ((hsegα_spec hbd).1.symm.trans hδ₂)
  have hα12_eq : segα a d = α₂ ++ α₁ := by
    have h1 := (hsegα_spec had).1
    rw [hδ₂, hδ₁, ← List.append_assoc] at h1
    exact List.append_cancel_right h1.symm
  -- Extract the idempotent popping triple `(E₀, e₀, v₀)`:
  set E₀ : Set (Q × Q) := popRel M α₂
  set e₀ : Set (Q × Q) := epsPopRel M α₂
  set v₀ : Set Q := epsVisSet M α₂
  have hE1 : popRel M α₁ = E₀ := by
    have := congrArg Prod.fst hcol1; simpa [colFn, hα1_eq, hα2_eq] using this
  have hE12 : popRel M (α₂ ++ α₁) = E₀ := by
    have := congrArg Prod.fst hcol2; simpa [colFn, hα2_eq, hα12_eq] using this.symm
  have he1 : epsPopRel M α₁ = e₀ := by
    have := congrArg (fun c : Color ↦ c.2.1) hcol1; simpa [colFn, hα1_eq, hα2_eq] using this
  have he12 : epsPopRel M (α₂ ++ α₁) = e₀ := by
    have := congrArg (fun c : Color ↦ c.2.1) hcol2
    simpa [colFn, hα2_eq, hα12_eq] using this.symm
  have hv1 : epsVisSet M α₁ = v₀ := by
    have := congrArg (fun c : Color ↦ c.2.2) hcol1; simpa [colFn, hα1_eq, hα2_eq] using this
  have hv12 : epsVisSet M (α₂ ++ α₁) = v₀ := by
    have := congrArg (fun c : Color ↦ c.2.2) hcol2
    simpa [colFn, hα2_eq, hα12_eq] using this.symm
  have hE_idem : E₀ = { qr | ∃ s, (qr.1, s) ∈ E₀ ∧ (s, qr.2) ∈ E₀ } := by
    conv_lhs => rw [← hE12, popRel_append, hE1]
  have he_idem : e₀ = { qr | ∃ s, (qr.1, s) ∈ e₀ ∧ (s, qr.2) ∈ e₀ } := by
    conv_lhs => rw [← he12, epsPopRel_append, he1]
  have hv_idem : v₀ = v₀ ∪ { q | ∃ s, (q, s) ∈ e₀ ∧ s ∈ v₀ } := by
    conv_lhs => rw [← hv12, epsVisSet_append M hα₁_ne, hv1]
  -- Check `popRel M (listPow α₂ k) = E₀` for all `k ≥ 1`!
  have hE_pow : ∀ k ≥ 1, popRel M (listPow α₂ k) = E₀ := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction k' with
    | zero => simp [listPow_succ, listPow_zero, E₀]
    | succ k' ih =>
      rw [show 1 + (k' + 1) = (1 + k') + 1 from rfl, listPow_add, listPow_succ, listPow_zero,
        List.append_nil, popRel_append, ih]
      exact hE_idem.symm
  -- Check `S₀` invariance under `E₀`: `S0 = { r' | ∃ r ∈ S0, (r, r') ∈ E₀ }`!
  have hS0_eq : S0 = { r' | ∃ r ∈ S0, (r, r') ∈ E₀ } := by
    have hSb := hemb_S b
    have hSd := hemb_S d
    ext r'
    conv_lhs => rw [← hSb]
    simp only [Si, Set.mem_ofPred_eq, htop₂]
    constructor
    · rintro ⟨w, hpop⟩
      rcases (popRun_append_iff M qTop r' w (topi (emb d)) α₂).mp hpop with
        ⟨r, w₁, w₂, _, h1, h2⟩
      refine ⟨r, ?_, ⟨w₂, h2⟩⟩
      rw [← hSd]; exact ⟨w₁, h1⟩
    · rintro ⟨r, hr, ⟨w₂, h2⟩⟩
      rw [← hSd] at hr
      rcases hr with ⟨w₁, h1⟩
      exact ⟨w₁ ++ w₂, popRun_trans M h1 h2⟩
  set β : List Γ := topi (emb d)
  set δ : List Γ := δi (emb a)
  have hγ_decomp : γ = β ++ α₂ ++ α₁ ++ δ := by
    rw [hγ_topi (emb d), hδ₂, hδ₁, List.append_assoc, List.append_assoc]
  rcases dpdaStepN_input_suffix M (hcs (emb a)) with ⟨x₁, hx₁⟩
  simp only [DPDA.initial] at hx₁
  have hcsa_eq : cs (emb a) = ⟨p0, (cs (emb a)).input, B0 :: δ⟩ := by
    have h1 := hemb_state a; have h2 := hBi_stk (emb a); have h3 := hemb_B a
    cases h' : cs (emb a) with
    | mk qa inpa stka =>
      rw [h'] at h1 h2; dsimp only at h1 h2
      rw [h1, h2, h3]
  have hx₁_run : dpdaStepN M (rs (emb a)) (M.initial x₁) = some ⟨p0, [], B0 :: δ⟩ := by
    have hcsa : dpdaStepN M (rs (emb a)) ⟨M.start, x₁ ++ (cs (emb a)).input, [M.bottom]⟩ =
        some ⟨p0, (cs (emb a)).input, B0 :: δ⟩ := by
      rw [← hx₁]
      have h := hcs (emb a)
      rwa [hcsa_eq] at h
    exact dpdaStepN_input_drop M hcsa
  have hcsd_eq : cs (emb d) = ⟨p0, x2i (emb d), B0 :: δi (emb d)⟩ := by
    have h1 := hemb_state d; have h2 := hBi_stk (emb d); have h3 := hemb_B d
    have h4 := hx2i_eq (emb d)
    cases h' : cs (emb d) with
    | mk qd inpd stkd =>
      rw [h'] at h1 h2 h4; dsimp only at h1 h2 h4
      rw [h1, h2, h3, h4]
  have hx2_run : ∃ md, dpdaStepN M md ⟨p0, x2i (emb d), [B0]⟩ = some ⟨qTop, [], β⟩ ∧
      ∀ t < md, ∀ e, dpdaStepN M t ⟨p0, x2i (emb d), [B0]⟩ = some e → e.input ≠ [] := by
    have hrem : dpdaStepN M (n - rs (emb d)) ⟨p0, x2i (emb d), B0 :: δi (emb d)⟩ =
        some ⟨qTop, [], β ++ δi (emb d)⟩ := by
      rcases dpdaStepN_some_of_le M (le_of_lt (hrs_lt (emb d))) hn with ⟨ed, hed, hr⟩
      rw [hcs (emb d), Option.some.injEq] at hed; subst hed
      rw [hcsd_eq] at hr
      rw [← hγ_topi (emb d)]; exact hr
    have habove : ∀ t < n - rs (emb d), ∀ e,
        dpdaStepN M t ⟨p0, x2i (emb d), [B0] ++ δi (emb d)⟩ = some e →
        (δi (emb d)).length < e.stack.length := by
      intro t ht e he
      cases t with
      | zero => simp only [dpdaStepN_zero, Option.some.injEq] at he; subst he; simp
      | succ t' =>
        have hfull : dpdaStepN M (rs (emb d) + (t' + 1)) (M.initial x) = some e := by
          rw [dpdaStepN_add, hcs (emb d), hcsd_eq, Option.bind_some]
          exact he
        have hgt := hcs_ridge (emb d) (rs (emb d) + (t' + 1)) (by omega) (by omega) e hfull
        rw [hBi_stk (emb d), List.length_cons] at hgt; omega
    rcases dpdaStepN_stack_above M hrem habove with ⟨β', hβ'_eq, hrun_β'⟩
    have hβ'_eq2 : β' = β := List.append_cancel_right hβ'_eq.symm
    subst hβ'_eq2
    refine ⟨n - rs (emb d), hrun_β', fun t ht e he h0 ↦ ?_⟩
    have he_app := dpdaStepN_append M he [] (δi (emb d))
    simp only [List.append_nil, List.singleton_append] at he_app
    have hfull : dpdaStepN M (rs (emb d) + t) (M.initial x) =
        some ⟨e.state, e.input, e.stack ++ δi (emb d)⟩ := by
      rw [dpdaStepN_add, hcs (emb d), hcsd_eq, Option.bind_some]
      exact he_app
    exact hprior (rs (emb d) + t) (by omega) _ hfull h0
  rcases hx2_run with ⟨md, hmd_run, hmd_prior⟩
  have hfr_short : FirstRead M (x₁ ++ u₁ ++ x2i (emb d)) qTop (β ++ α₁ ++ δ) := by
    have h1 := dpdaStepN_append M hx₁_run (u₁ ++ x2i (emb d)) []
    simp only [DPDA.initial, List.nil_append, List.append_nil] at h1
    have h2 := dpdaStepN_append M hm₁_run (x2i (emb d)) δ
    simp only [List.nil_append, List.cons_append] at h2
    have h3 := dpdaStepN_append M hmd_run [] (α₁ ++ δ)
    simp only [List.append_nil, List.singleton_append] at h3
    have h12 : dpdaStepN M (rs (emb a) + m₁) (M.initial (x₁ ++ u₁ ++ x2i (emb d))) =
        some ⟨p0, x2i (emb d), B0 :: (α₁ ++ δ)⟩ := by
      rw [dpdaStepN_add, show x₁ ++ u₁ ++ x2i (emb d) = x₁ ++ (u₁ ++ x2i (emb d)) from
        List.append_assoc _ _ _]
      simp only [DPDA.initial]
      rw [h1, Option.bind_some, h2]
    have h123 : dpdaStepN M (rs (emb a) + m₁ + md) (M.initial (x₁ ++ u₁ ++ x2i (emb d))) =
        some ⟨qTop, [], β ++ α₁ ++ δ⟩ := by
      rw [dpdaStepN_add, h12, Option.bind_some]
      simpa [List.append_assoc] using h3
    refine ⟨rs (emb a) + m₁ + md, h123, fun t ht e he h0 ↦ ?_⟩
    by_cases hle : t ≤ rs (emb a) + m₁
    · rcases dpdaStepN_some_of_le M hle h12 with ⟨e', he', hrem⟩
      rw [he, Option.some.injEq] at he'; subst he'
      have hlen := dpdaStepN_input_len_le M hrem
      rw [h0] at hlen; simp only [List.length_nil] at hlen
      exact hx2i_ne (emb d) (List.eq_nil_of_length_eq_zero (by omega))
    · push Not at hle
      rcases dpdaStepN_some_of_le M (le_of_lt hle) he with ⟨e12, he12, hrem⟩
      rw [h12, Option.some.injEq] at he12; subst he12
      rcases dpdaStepN_some_of_le M (show t - (rs (emb a) + m₁) ≤ md by omega) hmd_run with
        ⟨em, hem, _⟩
      have hem_app := dpdaStepN_append M hem [] (α₁ ++ δ)
      simp only [List.append_nil, List.singleton_append] at hem_app
      rw [hrem, Option.some.injEq] at hem_app
      have hinp : e.input = em.input := (DPDA.Config.mk.inj hem_app).2.1
      exact hmd_prior (t - (rs (emb a) + m₁)) (by omega) em hem (hinp ▸ h0)
  -- Helper: run of `M` on `x₁' ++ listPow u₂ i ++ x2i (emb d) ++ ystar ++ listPow vstar j ++ v0 ++
  -- w`
  -- reaches `(q, w, listPow α₂ (i - j - 1) ++ δ')` for `j + 1 ≤ i`, and since `w ≠ []`,
  -- membership in `L` equals `w ∈ rightLang M q (listPow α₂ (i - j - 1) ++ δ')`!
  have hperiod_D : ∀ (x₁' : List V) (δ' : List Γ) (n₁' : ℕ),
      dpdaStepN M n₁' (M.initial x₁') = some ⟨p0, [], B0 :: δ'⟩ →
      ∀ q ∈ S0, (∀ r', (q, r') ∉ e₀) → ∀ w : List V, w ≠ [] →
        (w ∈ rightLang M q (listPow α₂ D ++ δ') ↔ w ∈ rightLang M q δ') := by
    intro x₁' δ' n₁' hx₁' q hqS hq_noeps w hw_ne
    have hS0_fin : Set.Finite S0 := Set.toFinite S0
    let S0_fs : Finset Q := hS0_fin.toFinset
    have hS0_step : ∀ r ∈ S0_fs, ∃ s ∈ S0_fs, (s, r) ∈ E₀ := by
      intro r hr
      have hr' : r ∈ S0 := hS0_fin.mem_toFinset.mp hr
      rw [hS0_eq] at hr'
      rcases hr' with ⟨s, hs, hsr⟩
      exact ⟨s, hS0_fin.mem_toFinset.mpr hs, hsr⟩
    rcases exists_idempotent_cycle hE_idem hS0_step (hS0_fin.mem_toFinset.mpr hqS) with
      ⟨rstar, hrstar_fs, hrstar_loop, hrstar_q⟩
    have hrstar_S : rstar ∈ S0 := hS0_fin.mem_toFinset.mp hrstar_fs
    rw [← hemb_S d] at hrstar_S
    rcases hrstar_S with ⟨ystar, hystar⟩
    rcases hrstar_loop with ⟨vstar, hvstar⟩
    dsimp only at hvstar
    rcases hrstar_q with ⟨v0, hv0⟩
    dsimp only at hv0
    have hvstar_ne : vstar ≠ [] := by
      intro hv0_nil
      subst hv0_nil
      rcases epsPop_deterministic M hvstar hv0 with ⟨_, hqr⟩
      subst hqr
      exact hq_noeps q hvstar
    let W (i j : ℕ) : List V :=
      x₁' ++ listPow u₂ i ++ (x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w)
    have hW_mem : ∀ i j, j + 1 ≤ i →
        (W i j ∈ Acceptor.language M ↔ w ∈ rightLang M q (listPow α₂ (i - j - 1) ++ δ')) := by
      intro i j hij
      have h1 := dpdaStepN_append M hx₁'
        (listPow u₂ i ++ (x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w)) []
      simp only [DPDA.initial, List.nil_append, List.append_nil] at h1
      have h2 := dpdaStepN_append M (dpda_loop_iterate M hm₂_run i)
        ((x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w)) δ'
      simp only [List.nil_append, List.cons_append] at h2
      have h3 := dpdaStepN_append M hmd_run
        (ystar ++ listPow vstar j ++ (v0 ++ w)) (listPow α₂ i ++ δ')
      simp only [List.nil_append, List.singleton_append] at h3
      rcases popRun_append M hystar (listPow vstar j ++ (v0 ++ w)) (listPow α₂ i ++ δ') with
        ⟨n4, h4⟩
      have hsplit_α : listPow α₂ i = listPow α₂ j ++ (α₂ ++ listPow α₂ (i - j - 1)) := by
        have hi_eq : i = j + (1 + (i - j - 1)) := by omega
        conv_lhs =>
          rw [hi_eq, listPow_add, listPow_add, listPow_succ, listPow_zero, List.append_nil]
      rcases popRun_append M (popRun_listPow M hvstar j) (v0 ++ w)
        ((α₂ ++ listPow α₂ (i - j - 1)) ++ δ') with ⟨n5, h5⟩
      rw [← List.append_assoc (listPow α₂ j), ← hsplit_α] at h5
      rcases popRun_append M hv0 w (listPow α₂ (i - j - 1) ++ δ') with ⟨n6, h6⟩
      rw [← List.append_assoc] at h6
      set N_pre := n₁' + i * m₂ + md + n4 + n5 + n6
      have hpre : dpdaStepN M N_pre (M.initial (W i j)) =
          some ⟨q, w, listPow α₂ (i - j - 1) ++ δ'⟩ := by
        have hW_eq : W i j = x₁' ++ (listPow u₂ i ++ (x2i (emb d) ++ ystar) ++
            listPow vstar j ++ (v0 ++ w)) := by simp [W, List.append_assoc]
        rw [hW_eq]
        dsimp only [N_pre]
        rw [dpdaStepN_add, dpdaStepN_add, dpdaStepN_add, dpdaStepN_add, dpdaStepN_add]
        simp only [DPDA.initial]
        rw [h1, Option.bind_some]
        have heq2 : listPow u₂ i ++ (x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w) =
            listPow u₂ i ++ ((x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w)) := by
          simp [List.append_assoc]
        rw [heq2, h2, Option.bind_some]
        have heq3 : (x2i (emb d) ++ ystar) ++ listPow vstar j ++ (v0 ++ w) =
            x2i (emb d) ++ (ystar ++ listPow vstar j ++ (v0 ++ w)) := by
          simp [List.append_assoc]
        rw [heq3, h3, Option.bind_some]
        have heq4 : ystar ++ listPow vstar j ++ (v0 ++ w) =
            ystar ++ (listPow vstar j ++ (v0 ++ w)) := by simp [List.append_assoc]
        rw [heq4, h4, Option.bind_some]
        rw [h5, Option.bind_some, h6]
      -- Since `w ≠ []`, NO step `t < N_pre` can have `input = []` (input length is monotone ≥ |w| ≥
      -- 1)!
      change Acceptor.Accepts M (W i j) ↔ _
      rw [DPDA.accepts_iff]
      constructor
      · rintro ⟨qf, hqf, γf, hrun⟩
        rcases (reflTransGen_step_iff_exists_dpdaStepN M _ _).mp hrun with ⟨m, hm⟩
        have hle : N_pre ≤ m := by
          by_contra hlt; push Not at hlt
          rcases dpdaStepN_some_of_le M (le_of_lt hlt) hpre with ⟨e, he, hrem⟩
          rw [hm, Option.some.injEq] at he; subst he
          have hlen := dpdaStepN_input_len_le M hrem
          simp only [List.length_nil] at hlen
          exact hw_ne (List.eq_nil_of_length_eq_zero (by omega))
        rcases dpdaStepN_some_of_le M hle hm with ⟨e, he, hrem⟩
        rw [hpre, Option.some.injEq] at he; subst he
        exact ⟨qf, hqf, γf, m - N_pre, hrem⟩
      · rintro ⟨qf, hqf, γf, k, hk⟩
        refine ⟨qf, hqf, γf, (reflTransGen_step_iff_exists_dpdaStepN M _ _).mpr ⟨N_pre + k, ?_⟩⟩
        rw [dpdaStepN_add, hpre, Option.bind_some, hk]
    -- Now prove both directions of `w ∈ rightLang M q (listPow α₂ D ++ δ') ↔ w ∈ rightLang M q δ'`
    -- by pumping `u₂` (forward) and `vstar` (backward)!
    set L_const : ℕ := x₁'.length + (x2i (emb d) ++ ystar).length + (v0 ++ w).length
    set C_bound : ℕ := 2 * (u₂.length + vstar.length + L_const + D * u₂.length + 1)
    rcases hpump C_bound (by omega) with ⟨N_p, hN_p⟩
    constructor
    · -- `(→)`: assume `w ∈ rightLang M q (listPow α₂ D ++ δ')`, prove `w ∈ rightLang M q δ'`!
      -- Pick `j := max N_p 1`, `i := j + D + 1`: `W (j + D + 1) j ∈ L` (since `i - j - 1 = D`).
      -- Pump `vstar^j` by `+ D` to get `W (j + D + 1) (j + D) ∈ L`, giving `w ∈ rightLang M q δ'`!
      intro hmemD
      set j : ℕ := max N_p 1
      have hj_pos : 1 ≤ j := le_max_right _ _
      have hj_ge : N_p ≤ j := le_max_left _ _
      have hWij : W (j + D + 1) j ∈ Acceptor.language M := by
        rw [hW_mem (j + D + 1) j (by omega)]
        simpa [show j + D + 1 - j - 1 = D by omega] using hmemD
      let p₁_v := x₁' ++ listPow u₂ (j + D + 1) ++ (x2i (emb d) ++ ystar)
      let p₂_v := v0 ++ w
      have hlen_v : (p₁_v ++ listPow vstar j ++ p₂_v).length ≤ C_bound * j := by
        have h1 : (p₁_v ++ listPow vstar j ++ p₂_v).length =
            L_const + j * u₂.length + (D + 1) * u₂.length + j * vstar.length := by
          simp only [p₁_v, p₂_v, L_const, List.length_append, listPow_length]; ring
        rw [h1]
        have hL : L_const ≤ L_const * j := Nat.le_mul_of_pos_right _ hj_pos
        have hD1 : (D + 1) * u₂.length ≤ (D + 1) * u₂.length * j :=
          Nat.le_mul_of_pos_right _ hj_pos
        have hD2 : (D + 1) * u₂.length * j = D * u₂.length * j + u₂.length * j := by ring
        have hC : C_bound * j = 2 * u₂.length * j + 2 * vstar.length * j + 2 * L_const * j +
            2 * (D * u₂.length) * j + 2 * j := by dsimp only [C_bound]; ring
        rw [hC]; nlinarith
      have hmem_v : p₁_v ++ listPow vstar j ++ p₂_v ∈ Acceptor.language M := by
        simpa [p₁_v, p₂_v, W, List.append_assoc] using hWij
      have hpumped := hN_p p₁_v vstar p₂_v j hvstar_ne hj_ge hlen_v hmem_v
      have hW_pumped : W (j + D + 1) (j + D) ∈ Acceptor.language M := by
        simpa [p₁_v, p₂_v, W, List.append_assoc] using hpumped
      rw [hW_mem (j + D + 1) (j + D) (by omega)] at hW_pumped
      simpa [show j + D + 1 - (j + D) - 1 = 0 by omega, listPow_zero] using hW_pumped
    · intro hmem0
      set i : ℕ := max N_p 1
      have hi_pos : 1 ≤ i := le_max_right _ _
      have hi_ge : N_p ≤ i := le_max_left _ _
      have hWij : W i (i - 1) ∈ Acceptor.language M := by
        rw [hW_mem i (i - 1) (by omega)]
        simpa [show i - (i - 1) - 1 = 0 by omega, listPow_zero] using hmem0
      let p₁_u := x₁'
      let p₂_u := (x2i (emb d) ++ ystar) ++ listPow vstar (i - 1) ++ (v0 ++ w)
      have hlen_u : (p₁_u ++ listPow u₂ i ++ p₂_u).length ≤ C_bound * i := by
        have h1 : (p₁_u ++ listPow u₂ i ++ p₂_u).length =
            L_const + i * u₂.length + (i - 1) * vstar.length := by
          simp only [p₁_u, p₂_u, L_const, List.length_append, listPow_length]; ring
        rw [h1]
        have hv_le : (i - 1) * vstar.length ≤ i * vstar.length :=
          Nat.mul_le_mul_right _ (Nat.sub_le i 1)
        have hL : L_const ≤ L_const * i := Nat.le_mul_of_pos_right _ hi_pos
        have hC : C_bound * i = 2 * (i * u₂.length) + 2 * (i * vstar.length) +
            2 * (L_const * i) + 2 * (D * u₂.length * i) + 2 * i := by
          dsimp only [C_bound]; ring
        rw [hC]; omega
      have hmem_u : p₁_u ++ listPow u₂ i ++ p₂_u ∈ Acceptor.language M := by
        simpa [p₁_u, p₂_u, W, List.append_assoc] using hWij
      have hpumped := hN_p p₁_u u₂ p₂_u i hu₂_ne hi_ge hlen_u hmem_u
      have hW_pumped : W (i + D) (i - 1) ∈ Acceptor.language M := by
        simpa [p₁_u, p₂_u, W, List.append_assoc] using hpumped
      rw [hW_mem (i + D) (i - 1) (by omega)] at hW_pumped
      simpa [show i + D - (i - 1) - 1 = D by omega] using hW_pumped
  have hx1u1 : dpdaStepN M (rs (emb a) + m₁) (M.initial (x₁ ++ u₁)) =
      some ⟨p0, [], B0 :: (α₁ ++ δ)⟩ := by
    have h1 := dpdaStepN_append M hx₁_run u₁ []
    simp only [DPDA.initial, List.nil_append, List.append_nil] at h1
    have h2 := dpdaStepN_append M hm₁_run [] δ
    simp only [List.nil_append, List.append_nil, List.cons_append] at h2
    rw [dpdaStepN_add]
    simp only [DPDA.initial]
    rw [h1, Option.bind_some, h2]
  have hx1u1u2 : dpdaStepN M (rs (emb a) + m₁ + m₂) (M.initial ((x₁ ++ u₁) ++ u₂)) =
      some ⟨p0, [], B0 :: (α₂ ++ α₁ ++ δ)⟩ := by
    have h1 := dpdaStepN_append M hx1u1 u₂ []
    simp only [DPDA.initial, List.nil_append, List.append_nil] at h1
    have h2 := dpdaStepN_append M hm₂_run [] (α₁ ++ δ)
    simp only [List.nil_append, List.append_nil, List.cons_append] at h2
    rw [dpdaStepN_add]
    simp only [DPDA.initial]
    rw [h1, Option.bind_some]
    simpa [List.append_assoc] using h2
  have harden : ∀ (len : ℕ) (w : List V), w.length = len → ∀ q ∈ S0,
      w ∈ rightLang M q (α₁ ++ δ) ↔ w ∈ rightLang M q (α₂ ++ α₁ ++ δ) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro w hw_len q hqS
      by_cases heps : ∃ r, (q, r) ∈ e₀
      · rcases heps with ⟨r, hqr⟩
        have hqr1 : (q, r) ∈ epsPopRel M α₁ := he1 ▸ hqr
        have hqr12 : (q, r) ∈ epsPopRel M (α₂ ++ α₁) := he12 ▸ hqr
        rw [rightLang_of_epsPop M hqr1, rightLang_of_epsPop M hqr12, hv1, hv12]
      · push Not at heps
        cases w with
        | nil =>
          have hno1 : ∀ r, ¬ PopRun M q [] α₁ r := fun r h ↦ heps r (he1 ▸ h)
          have hno12 : ∀ r, ¬ PopRun M q [] (α₂ ++ α₁) r := fun r h ↦ heps r (he12 ▸ h)
          rw [rightLang_append_iff, rightLang_append_iff]
          have h1 : (∃ r w₁ w₂, ([] : List V) = w₁ ++ w₂ ∧ PopRun M q w₁ α₁ r ∧
              w₂ ∈ rightLang M r δ) ↔ False := by
            simp only [iff_false, not_exists, not_and]
            intro r w₁ w₂ hw hpop _
            rcases List.append_eq_nil_iff.mp hw.symm with ⟨rfl, rfl⟩
            exact hno1 r hpop
          have h2 : (∃ r w₁ w₂, ([] : List V) = w₁ ++ w₂ ∧ PopRun M q w₁ (α₂ ++ α₁) r ∧
              w₂ ∈ rightLang M r δ) ↔ False := by
            simp only [iff_false, not_exists, not_and]
            intro r w₁ w₂ hw hpop _
            rcases List.append_eq_nil_iff.mp hw.symm with ⟨rfl, rfl⟩
            exact hno12 r hpop
          rw [h1, h2, or_false, or_false]
          change q ∈ epsVisSet M α₁ ↔ q ∈ epsVisSet M (α₂ ++ α₁)
          rw [hv1, hv12]
        | cons ch ws =>
          have hw_ne : ch :: ws ≠ [] := List.cons_ne_nil ch ws
          rw [← hperiod_D (x₁ ++ u₁) (α₁ ++ δ) (rs (emb a) + m₁) hx1u1 q hqS heps _ hw_ne]
          rw [← hperiod_D ((x₁ ++ u₁) ++ u₂) (α₂ ++ α₁ ++ δ) (rs (emb a) + m₁ + m₂)
            hx1u1u2 q hqS heps _ hw_ne]
          rw [rightLang_append_iff, rightLang_append_iff]
          -- Notice: `α₂^D` cannot be popped on `[]` from `q` (since `D ≥ 1` and `∀ r', (q, r') ∉
          -- e₀`)!
          have hpopD_ne : ∀ r' w₁, PopRun M q w₁ (listPow α₂ D) r' → w₁ ≠ [] := by
            intro r' w₁ hpop hw1
            subst hw1
            obtain ⟨D', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ D by omega)
            rw [Nat.add_comm, listPow_succ] at hpop
            rcases (popRun_append_iff M q r' [] α₂ (listPow α₂ D')).mp hpop with
              ⟨s, u₁', u₂', hu', h1, _⟩
            rcases List.append_eq_nil_iff.mp hu'.symm with ⟨rfl, rfl⟩
            exact heps s h1
          have hS_closed : ∀ r', (q, r') ∈ popRel M (listPow α₂ D) → r' ∈ S0 := by
            intro r' hr'
            rw [hE_pow D hD] at hr'
            rw [hS0_eq]
            exact ⟨q, hqS, hr'⟩
          constructor
          · rintro (hstay | ⟨r', w₁, w₂, hw_eq, hpop, hw₂⟩)
            · exact Or.inl hstay
            · right
              have hw1_ne : w₁ ≠ [] := hpopD_ne r' w₁ hpop
              have hw2_lt : w₂.length < len := by
                have := congrArg List.length hw_eq
                simp only [List.length_append] at this
                have := List.length_pos_of_ne_nil hw1_ne
                omega
              have hr'_S : r' ∈ S0 := hS_closed r' ⟨w₁, hpop⟩
              exact ⟨r', w₁, w₂, hw_eq, hpop, (ih w₂.length hw2_lt w₂ rfl r' hr'_S).mp hw₂⟩
          · rintro (hstay | ⟨r', w₁, w₂, hw_eq, hpop, hw₂⟩)
            · exact Or.inl hstay
            · right
              have hw1_ne : w₁ ≠ [] := hpopD_ne r' w₁ hpop
              have hw2_lt : w₂.length < len := by
                have := congrArg List.length hw_eq
                simp only [List.length_append] at this
                have := List.length_pos_of_ne_nil hw1_ne
                omega
              have hr'_S : r' ∈ S0 := hS_closed r' ⟨w₁, hpop⟩
              exact ⟨r', w₁, w₂, hw_eq, hpop, (ih w₂.length hw2_lt w₂ rfl r' hr'_S).mpr hw₂⟩
  -- Deduce `rightLang M qTop (β ++ α₁ ++ δ) = rightLang M qTop γ`:
  have hrl_eq : rightLang M qTop (β ++ α₁ ++ δ) = rightLang M qTop γ := by
    rw [hγ_decomp]
    ext w
    rw [List.append_assoc, rightLang_append_iff, List.append_assoc, List.append_assoc,
      rightLang_append_iff]
    constructor
    · rintro (hstay | ⟨r, w₁, w₂, rfl, hpop, hw₂⟩)
      · exact Or.inl hstay
      · right
        have hrS : r ∈ S0 := by rw [← hemb_S d]; exact ⟨w₁, hpop⟩
        exact ⟨r, w₁, w₂, rfl, hpop, by
          have := (harden w₂.length w₂ rfl r hrS).mp hw₂
          simpa [List.append_assoc] using this⟩
    · rintro (hstay | ⟨r, w₁, w₂, rfl, hpop, hw₂⟩)
      · exact Or.inl hstay
      · right
        have hrS : r ∈ S0 := by rw [← hemb_S d]; exact ⟨w₁, hpop⟩
        exact ⟨r, w₁, w₂, rfl, hpop,
          (harden w₂.length w₂ rfl r hrS).mpr (by simpa [List.append_assoc] using hw₂)⟩
  -- Contradict irreducibility of `(qTop, γ)`!
  have hle_len := hirred (x₁ ++ u₁ ++ x2i (emb d)) qTop (β ++ α₁ ++ δ) hfr_short hrl_eq
  rw [hγ_decomp] at hle_len
  simp only [List.length_append] at hle_len
  have hα2_pos : 0 < α₂.length := List.length_pos_of_ne_nil hα₂_ne
  omega

end DPDAArden

/-! ### Section 5: Main Theorem (`main.tex:296-298`) and universe-polymorphic transport -/

section MainTheorem

private lemma dnreg_bigOmega_of_dcfl_type0 {V : Type} {L : Language V} {f : ℕ → ℕ}
    (hDCFL : Cslib.Language.IsDeterministicContextFree L) (hNR : ¬ L.IsRegular)
    (hmem : L ∈ DNREG f) : IsBigOmega f id := by
  classical
  rcases hDCFL with ⟨hFinV, State, Γ, hFinS, hFinG, M, hML⟩
  have : Fintype V := Fintype.ofFinite V
  have : Fintype State := Fintype.ofFinite State
  have : Fintype Γ := Fintype.ofFinite Γ
  rw [← push_lambda_eq_dnreg f, mem_push_lambda_iff] at hmem
  rcases hmem with ⟨Q_P, U_P, _, _, P, hPL, hbig⟩
  by_contra hnot
  have hpump := pda_boundary_pumping_of_not_bigOmega P hbig hnot
  have hD : 0 < max 1 (Fintype.card Q_P * Fintype.card U_P).factorial := by omega
  subst hML
  rw [hPL] at hpump
  exact dpda_not_isRegular_contradicts_pumping M hNR hD hpump

private def mapDPDA {State V₁ V₂ Γ : Type*} (e : V₁ ≃ V₂) (M : DPDA State V₁ Γ) :
    DPDA State V₂ Γ where
  start := M.start
  bottom := M.bottom
  accept := M.accept
  transition q γ a := M.transition q γ (a.map e.symm)
  epsilon_exclusive q γ a h := by
    simpa using M.epsilon_exclusive q γ (e.symm a) (by simpa using h)

private lemma mapDPDA_language {State V₁ V₂ Γ : Type*} (e : V₁ ≃ V₂) (M : DPDA State V₁ Γ) :
    Acceptor.language (mapDPDA e M) = { w | w.map e.symm ∈ Acceptor.language M } := by
  have hstep : ∀ (c d : DPDA.Config State V₂ Γ),
      (mapDPDA e M).Step c d ↔
        M.Step ⟨c.state, c.input.map e.symm, c.stack⟩ ⟨d.state, d.input.map e.symm, d.stack⟩ := by
    intro ⟨q, inp, stk⟩ ⟨q', inp', stk'⟩
    cases stk with
    | nil => simp [DPDA.Step, DPDA.step?]
    | cons A tail =>
      simp only [DPDA.Step, DPDA.step?, mapDPDA, Option.map_none]
      cases he : M.transition q A none with
      | some mv =>
        simp only [Option.some.injEq, DPDA.Config.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, hinp, rfl⟩
          exact ⟨rfl, List.map_injective_iff.mpr e.symm.injective hinp, rfl⟩
      | none =>
        cases inp with
        | nil => simp
        | cons a rest =>
          simp only [List.map_cons, Option.map_some]
          cases hr : M.transition q A (some (e.symm a)) with
          | none => simp
          | some mv =>
            simp only [Option.map_some, Option.some.injEq, DPDA.Config.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
            · rintro ⟨rfl, hinp, rfl⟩
              exact ⟨rfl, List.map_injective_iff.mpr e.symm.injective hinp, rfl⟩
  have hrtg : ∀ (c d : DPDA.Config State V₂ Γ),
      Relation.ReflTransGen (mapDPDA e M).Step c d ↔
        Relation.ReflTransGen M.Step
          ⟨c.state, c.input.map e.symm, c.stack⟩ ⟨d.state, d.input.map e.symm, d.stack⟩ := by
    intro c d
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.tail ih ((hstep _ _).mp hst)
    · intro h
      generalize hc₁ : (⟨c.state, c.input.map e.symm, c.stack⟩ : DPDA.Config State V₁ Γ) = c₁ at h
      generalize hc₂ : (⟨d.state, d.input.map e.symm, d.stack⟩ : DPDA.Config State V₁ Γ) = c₂ at h
      induction h generalizing d with
      | refl =>
        rw [← hc₁] at hc₂
        rcases DPDA.Config.mk.inj hc₂ with ⟨h1, h2, h3⟩
        have hEq : c = d := by
          cases c; cases d
          simp only at h1 h2 h3
          subst h1; subst h3
          congr 1
          exact List.map_injective_iff.mpr e.symm.injective h2.symm
        subst hEq; exact Relation.ReflTransGen.refl
      | @tail b c' _ hst ih =>
        let b₂ : DPDA.Config State V₂ Γ := ⟨b.state, b.input.map e, b.stack⟩
        have hb : (⟨b₂.state, b₂.input.map e.symm, b₂.stack⟩ : DPDA.Config State V₁ Γ) = b := by
          cases b; simp [b₂, List.map_map]
        have hpre := ih (d := b₂) hb
        have hst' : (mapDPDA e M).Step b₂ d := (hstep b₂ d).mpr (by rw [hb, hc₂]; exact hst)
        exact Relation.ReflTransGen.tail hpre hst'
  ext w
  change Acceptor.Accepts (mapDPDA e M) w ↔ Acceptor.Accepts M (w.map e.symm)
  rw [DPDA.accepts_iff, DPDA.accepts_iff]
  constructor
  · rintro ⟨qf, hqf, stk, hr⟩
    exact ⟨qf, hqf, stk, by simpa [DPDA.initial, mapDPDA] using (hrtg _ _).mp hr⟩
  · rintro ⟨qf, hqf, stk, hr⟩
    exact ⟨qf, hqf, stk, (hrtg _ _).mpr (by simpa [DPDA.initial, mapDPDA] using hr)⟩

private def mapSymEquiv {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) : Symbol V₁ N ≃ Symbol V₂ N where
  toFun | .terminal a => .terminal (e a) | .nonterminal A => .nonterminal A
  invFun | .terminal b => .terminal (e.symm b) | .nonterminal A => .nonterminal A
  left_inv s := by cases s <;> simp
  right_inv s := by cases s <;> simp

private lemma mapSymEquiv_terminal {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) (a : V₁) :
    mapSymEquiv (N := N) e (.terminal a) = .terminal (e a) := rfl

private lemma mapSymEquiv_nonterminal {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) (A : N) :
    mapSymEquiv e (.nonterminal A) = .nonterminal A := rfl

private lemma mapSymEquiv_symm_terminal {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) (b : V₂) :
    (mapSymEquiv (N := N) e).symm (.terminal b) = .terminal (e.symm b) := rfl

private lemma mapSymEquiv_symm_nonterminal {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) (A : N) :
    (mapSymEquiv e).symm (.nonterminal A) = .nonterminal A := rfl

private def mapRuleEquiv {V₁ V₂ N : Type*} (e : V₁ ≃ V₂) :
    ContextFreeRule V₁ N ≃ ContextFreeRule V₂ N where
  toFun r := ⟨r.input, r.output.map (mapSymEquiv e)⟩
  invFun r := ⟨r.input, r.output.map (mapSymEquiv e).symm⟩
  left_inv r := by cases r; simp [List.map_map]
  right_inv r := by cases r; simp [List.map_map]

private noncomputable abbrev mapCFGEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : ContextFreeGrammar V₁) : ContextFreeGrammar V₂ where
  NT := G.NT
  initial := G.initial
  rules := by
    classical
    exact G.rules.image (mapRuleEquiv e)

private lemma isRegularRule_mapRuleEquiv {V₁ V₂ N : Type*} (e : V₁ ≃ V₂)
    (r : ContextFreeRule V₁ N) :
    IsRegularRule (mapRuleEquiv e r) ↔ IsRegularRule r := by
  rw [isRegularRule_iff, isRegularRule_iff]
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
    · left
      refine ⟨w.map e.symm, ?_⟩
      have h := congrArg (List.map (mapSymEquiv (N := N) e).symm) hw
      simp only [mapRuleEquiv, Equiv.coe_fn_mk, List.map_map] at h
      have h1 : (mapSymEquiv (N := N) e).symm ∘ mapSymEquiv (N := N) e = id := by
        funext x; exact (mapSymEquiv (N := N) e).symm_apply_apply x
      rw [h1, List.map_id] at h
      simpa [Function.comp_def, mapSymEquiv_symm_terminal] using h
    · right
      refine ⟨w.map e.symm, B, ?_⟩
      have h := congrArg (List.map (mapSymEquiv (N := N) e).symm) hw
      simp only [mapRuleEquiv, Equiv.coe_fn_mk, List.map_append, List.map_map,
        List.map_singleton] at h
      have h1 : (mapSymEquiv (N := N) e).symm ∘ mapSymEquiv (N := N) e = id := by
        funext x; exact (mapSymEquiv (N := N) e).symm_apply_apply x
      rw [h1, List.map_id] at h
      simpa [Function.comp_def, mapSymEquiv_symm_terminal, mapSymEquiv_symm_nonterminal] using h
  · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
    · left
      refine ⟨w.map e, ?_⟩
      simp [mapRuleEquiv, hw, List.map_map, Function.comp_def, mapSymEquiv_terminal]
    · right
      refine ⟨w.map e, B, ?_⟩
      simp [mapRuleEquiv, hw, List.map_append, List.map_map, Function.comp_def,
        mapSymEquiv_terminal, mapSymEquiv_nonterminal]

private lemma mapCFGEquiv_deriv_mp {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : ContextFreeGrammar V₁) {u' v' : List (Symbol V₂ G.NT)} {k : ℕ}
    (h : CFGDeriv (mapCFGEquiv e G) u' v' k) :
    CFGDeriv G (u'.map (mapSymEquiv e).symm) (v'.map (mapSymEquiv e).symm) k := by
  refine h.rec (motive := fun u' v' k _ ↦
      CFGDeriv G (u'.map (mapSymEquiv e).symm) (v'.map (mapSymEquiv e).symm) k)
    (fun _ ↦ CFGDeriv.refl _) ?_ ?_
  · intro r _ _ _ _ hr hreg hrew _ ih
    classical
    simp only [mapCFGEquiv, Finset.mem_image] at hr
    rcases hr with ⟨r₀, hr₀, rfl⟩
    have hreg₀ : IsRegularRule r₀ := (isRegularRule_mapRuleEquiv e r₀).mp hreg
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    have hout : ((mapRuleEquiv e r₀).output).map (mapSymEquiv e).symm = r₀.output := by
      simp only [mapRuleEquiv, Equiv.coe_fn_mk, List.map_map]
      have h1 : (mapSymEquiv (N := G.NT) e).symm ∘ mapSymEquiv (N := G.NT) e = id := by
        funext x; exact (mapSymEquiv (N := G.NT) e).symm_apply_apply x
      rw [h1, List.map_id]
    have hrew₀ : r₀.Rewrites
        ((p ++ [Symbol.nonterminal (mapRuleEquiv e r₀).input] ++ q).map (mapSymEquiv e).symm)
        ((p ++ (mapRuleEquiv e r₀).output ++ q).map (mapSymEquiv e).symm) := by
      simp only [List.map_append, List.map_singleton, hout]
      exact r₀.rewrites_of_exists_parts
        (p.map (mapSymEquiv e).symm) (q.map (mapSymEquiv e).symm)
    exact CFGDeriv.reg hr₀ hreg₀ hrew₀ ih
  · intro r _ _ _ _ hr hnr hrew _ ih
    classical
    simp only [mapCFGEquiv, Finset.mem_image] at hr
    rcases hr with ⟨r₀, hr₀, rfl⟩
    have hnr₀ : ¬ IsRegularRule r₀ := fun h ↦ hnr ((isRegularRule_mapRuleEquiv e r₀).mpr h)
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    have hout : ((mapRuleEquiv e r₀).output).map (mapSymEquiv e).symm = r₀.output := by
      simp only [mapRuleEquiv, Equiv.coe_fn_mk, List.map_map]
      have h1 : (mapSymEquiv (N := G.NT) e).symm ∘ mapSymEquiv (N := G.NT) e = id := by
        funext x; exact (mapSymEquiv (N := G.NT) e).symm_apply_apply x
      rw [h1, List.map_id]
    have hrew₀ : r₀.Rewrites
        ((p ++ [Symbol.nonterminal (mapRuleEquiv e r₀).input] ++ q).map (mapSymEquiv e).symm)
        ((p ++ (mapRuleEquiv e r₀).output ++ q).map (mapSymEquiv e).symm) := by
      simp only [List.map_append, List.map_singleton, hout]
      exact r₀.rewrites_of_exists_parts
        (p.map (mapSymEquiv e).symm) (q.map (mapSymEquiv e).symm)
    exact CFGDeriv.nonreg hr₀ hnr₀ hrew₀ ih

private lemma mapCFGEquiv_deriv_iff {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : ContextFreeGrammar V₁) {u v : List (Symbol V₁ G.NT)} {k : ℕ} :
    CFGDeriv (mapCFGEquiv e G) (u.map (mapSymEquiv e)) (v.map (mapSymEquiv e)) k ↔
      CFGDeriv G u v k := by
  constructor
  · intro h
    have h' := mapCFGEquiv_deriv_mp e G h
    have h1 : (mapSymEquiv (N := G.NT) e).symm ∘ mapSymEquiv (N := G.NT) e = id := by
      funext x; exact (mapSymEquiv (N := G.NT) e).symm_apply_apply x
    simpa [List.map_map, h1] using h'
  · intro h
    induction h with
    | refl _ => exact CFGDeriv.refl _
    | @reg r _ _ _ k hr hreg hrew _ ih =>
      classical
      have hr' : mapRuleEquiv e r ∈ (mapCFGEquiv e G).rules :=
        Finset.mem_image.mpr ⟨r, hr, rfl⟩
      have hreg' : IsRegularRule (mapRuleEquiv e r) := (isRegularRule_mapRuleEquiv e r).mpr hreg
      rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
      have hrew' : (mapRuleEquiv e r).Rewrites
          ((p ++ [Symbol.nonterminal r.input] ++ q).map (mapSymEquiv e))
          ((p ++ r.output ++ q).map (mapSymEquiv e)) := by
        simp only [List.map_append, List.map_singleton]
        exact (mapRuleEquiv e r).rewrites_of_exists_parts
          (p.map (mapSymEquiv e)) (q.map (mapSymEquiv e))
      exact CFGDeriv.reg hr' hreg' hrew' ih
    | @nonreg r _ _ _ k hr hnr hrew _ ih =>
      classical
      have hr' : mapRuleEquiv e r ∈ (mapCFGEquiv e G).rules :=
        Finset.mem_image.mpr ⟨r, hr, rfl⟩
      have hnr' : ¬ IsRegularRule (mapRuleEquiv e r) :=
        fun h ↦ hnr ((isRegularRule_mapRuleEquiv e r).mp h)
      rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
      have hrew' : (mapRuleEquiv e r).Rewrites
          ((p ++ [Symbol.nonterminal r.input] ++ q).map (mapSymEquiv e))
          ((p ++ r.output ++ q).map (mapSymEquiv e)) := by
        simp only [List.map_append, List.map_singleton]
        exact (mapRuleEquiv e r).rewrites_of_exists_parts
          (p.map (mapSymEquiv e)) (q.map (mapSymEquiv e))
      exact CFGDeriv.nonreg hr' hnr' hrew' ih

/-- **Theorem (`main.tex:296-298`)**: Let `L` be a deterministic context-free language that is not
regular. If `L ∈ DNREG(f)`, then `f(n) ∈ Ω(n)`. -/
theorem dnreg_bigOmega_of_isDeterministicContextFree_not_regular {V : Type*}
    {L : Language V} {f : ℕ → ℕ}
    (hDCFL : Cslib.Language.IsDeterministicContextFree L)
    (hNR : ¬ L.IsRegular) (hmem : L ∈ DNREG f) :
    IsBigOmega f id := by
  classical
  have : Finite V := hDCFL.1
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let L' : Language (Fin (Fintype.card V)) := { w | w.map e.symm ∈ L }
  have hDCFL' : Cslib.Language.IsDeterministicContextFree L' := by
    rcases hDCFL with ⟨_, State, Γ, hFinS, hFinG, M, hML⟩
    exact ⟨inferInstance, State, Γ, hFinS, hFinG, mapDPDA e M, by
      rw [mapDPDA_language, hML]⟩
  have hNR' : ¬ L'.IsRegular := by
    rintro ⟨Q, hFinQ, D, hDL'⟩
    let D₀ : DFA V Q := { step := fun q a ↦ D.step q (e a), start := D.start, accept := D.accept }
    have heval : ∀ w : List V, D₀.eval w = D.eval (w.map e) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        simp only [DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_singleton,
          List.map_append, List.map_singleton]
        rw [← DFA.eval, ih, DFA.eval]
    have hD₀ : D₀.accepts = L := by
      ext w
      change D₀.eval w ∈ D₀.accept ↔ w ∈ L
      rw [heval]
      have h1 : w.map e ∈ D.accepts ↔ w.map e ∈ L' := by rw [hDL']
      rw [DFA.mem_accepts] at h1
      change D.eval (w.map e) ∈ D.accept ↔ (w.map e).map e.symm ∈ L at h1
      simpa [D₀, List.map_map] using h1
    exact hNR ⟨Q, hFinQ, D₀, hD₀⟩
  have hmem' : L' ∈ DNREG f := by
    rcases (mem_dnreg_iff.mp hmem) with ⟨G, hGL, hbig⟩
    have hderiv_word : ∀ (w : List (Fin (Fintype.card V))) (k : ℕ),
        CFGDeriv (mapCFGEquiv e G) [Symbol.nonterminal (mapCFGEquiv e G).initial]
          (w.map Symbol.terminal) k ↔
        CFGDeriv G [Symbol.nonterminal G.initial]
          ((w.map e.symm).map Symbol.terminal) k := by
      intro w k
      have h1 : ([Symbol.nonterminal G.initial] : List (Symbol V G.NT)).map (mapSymEquiv e) =
          [Symbol.nonterminal (mapCFGEquiv e G).initial] := rfl
      have h2 : ((w.map e.symm).map (Symbol.terminal (N := G.NT))).map (mapSymEquiv e) =
          w.map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, mapSymEquiv_terminal]
      rw [← h1, ← h2]
      exact mapCFGEquiv_deriv_iff e G
    rw [mem_dnreg_iff]
    refine ⟨mapCFGEquiv e G, ?_, ?_⟩
    · ext w
      change (mapCFGEquiv e G).Derives _ _ ↔ w.map e.symm ∈ L
      rw [derives_iff_exists_cfgDeriv, ← hGL]
      change (∃ k, _) ↔ G.Derives _ _
      rw [derives_iff_exists_cfgDeriv]
      exact exists_congr fun k ↦ hderiv_word w k
    · have hword : ∀ w : List (Fin (Fintype.card V)),
          dnregWord (mapCFGEquiv e G) w = dnregWord G (w.map e.symm) := by
        intro w
        by_cases hw : w.map e.symm ∈ G.language
        · have hw' : w ∈ (mapCFGEquiv e G).language := by
            rcases derives_iff_exists_cfgDeriv.mp hw with ⟨k, hd⟩
            exact derives_iff_exists_cfgDeriv.mpr ⟨k, (hderiv_word w k).mpr hd⟩
          apply le_antisymm
          · exact dnregWord_le_of_deriv _ ((hderiv_word w _).mpr (exists_deriv_dnregWord G hw))
          · exact dnregWord_le_of_deriv G ((hderiv_word w _).mp (exists_deriv_dnregWord _ hw'))
        · have hw' : w ∉ (mapCFGEquiv e G).language := by
            intro h
            rcases derives_iff_exists_cfgDeriv.mp h with ⟨k, hd⟩
            exact hw (derives_iff_exists_cfgDeriv.mpr ⟨k, (hderiv_word w k).mp hd⟩)
          rw [dnregWord_eq_zero_of_not_mem _ hw', dnregWord_eq_zero_of_not_mem _ hw]
      rw [isBigO_iff] at hbig ⊢
      rcases hbig with ⟨c, hc, n₀, hn₀, hle⟩
      refine ⟨c, hc, n₀, hn₀, fun n hn ↦ ?_⟩
      rw [dnregGrammar_le_iff]
      intro w hlen hne
      rw [hword w]
      have hne' : w.map e.symm ≠ [] := by simp [hne]
      have hlen' : (w.map e.symm).length = n := by simp [hlen]
      exact le_trans (hlen' ▸ dnregWord_le_dnregGrammar G hne') (hle n hn)
  exact dnreg_bigOmega_of_dcfl_type0 hDCFL' hNR' hmem'

end MainTheorem

end Papers.arxiv_2309_02749
