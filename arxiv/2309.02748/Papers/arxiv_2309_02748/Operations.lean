module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.Simulations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Complexity Upper Bounds, Complementation, and Boundary Theorems

Formalization of Section 4 upper bounds, Proposition 13 (`prop:complement`), and Case-1 small-`m`/
small-`(m, n)` boundary theorems of Galina Jirásková, *Operations on Boolean and Alternating
Finite Automata* (`arXiv:2309.02748`):

* **Theorem 10 (upper bound)** (`main.tex:430-453`): concatenation on BFAs (`2^m + n`).
* **Theorem 11 (upper bound + `m = 1` boundary)** (`main.tex:579-588`): concatenation on AFAs
  (`2^m + n + 1`), plus the `m = 1` boundary theorem (`≤ 2^1 + n < 2^1 + n + 1` over any alphabet).
* **Theorem 12 (upper bound)** (`main.tex:612-626`): Kleene star of an `n`-state BFA language is
  accepted by a `2^n`-state AFA.
* **Reversal (upper bound)** (`main.tex:666-668`): reversal of an `n`-state BFA language is
  accepted by a `2^n`-state DFA (hence `2^n`-state AFA).
* **Proposition 13** (`prop:complement`, `main.tex:683-706`): `bsc(L^c) = bsc(L)` and
  `asc(L^c) = asc(L)` for every regular language `L`.
* **Theorem 14 (upper bound + unary `(1, 1)` boundary)** (`main.tex:708-720`): union on AFAs
  (`m + n + 1`), plus the unary `m = n = 1` boundary theorem (`≤ 2 < 3` over a unary alphabet).
* **Boolean operations upper bounds** (`main.tex:742-748`): union, intersection, difference, and
  symmetric difference on BFAs (`m + n`) and AFAs (`m + n + 1` / `m + n`).
-/

public section

namespace Papers.arxiv_2309_02748

open scoped Language

universe u v w

/-! ### Proposition 13 (`prop:complement`, `main.tex:683-706`) -/

private theorem language_compl_reverse {α : Type u} (L : Language α) :
    (Lᶜ : Language α).reverse = (L.reverse)ᶜ := by
  ext w
  change w.reverse ∉ L ↔ w ∉ L.reverse
  rw [Language.mem_reverse]

/-- Complementation preserves `HasBFA L n` (`main.tex:691-696`). -/
theorem hasBFA_compl {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasBFA (Lᶜ : Language α) n := by
  have hn : 1 ≤ n := h.pos
  rcases hasDFA_iff.mp (co_bfa_to_dfa h) with ⟨σ, _, _, D, hcard, hacc⟩
  have hcompl : HasDFA (Lᶜ : Language α).reverse (2 ^ n) := by
    refine hasDFA_iff.mpr ⟨σ, inferInstance, inferInstance, Dᶜ, hcard, ?_⟩
    rw [DFA.accepts_compl, hacc, language_compl_reverse]
  simpa only [Language.reverse_reverse] using co_dfa_to_bfa hn hcompl

/-- Complementation preserves `HasAFA L n` (`main.tex:701-705`). -/
theorem hasAFA_compl {α : Type u} {L : Language α} {n : ℕ} (h : HasAFA L n) :
    HasAFA (Lᶜ : Language α) n := by
  classical
  have hn : 1 ≤ n := h.pos
  rcases hasDFAWithFinal_iff.mp (co_afa_to_dfa h) with ⟨σ, _, _, D, hcard, hfin, hacc⟩
  have hcompl : HasDFAWithFinal (Lᶜ : Language α).reverse (2 ^ n) (2 ^ (n - 1)) := by
    refine hasDFAWithFinal_iff.mpr ⟨σ, inferInstance, inferInstance, Dᶜ, hcard, ?_, ?_⟩
    · rw [DFA.compl_def]
      change Nat.card (D.acceptᶜ : Set σ) = 2 ^ (n - 1)
      rw [Nat.card_eq_fintype_card]
      have heq : Fintype.card (D.acceptᶜ : Set σ) = Fintype.card { s : σ // ¬ s ∈ D.accept } := rfl
      rw [heq, Fintype.card_subtype_compl, hcard]
      rw [← Nat.card_eq_fintype_card, hfin]
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
      omega
    · rw [DFA.accepts_compl, hacc, language_compl_reverse]
  simpa only [Language.reverse_reverse] using co_dfa_to_afa hn hcompl

/-- **Proposition 13 (BFA complementation)** (`prop:complement`, `main.tex:683-706`): for every
regular language `L`, `bsc(L) = bsc(L^c)`. -/
theorem prop_complement_bsc {α : Type u} {L : Language α} (hreg : L.IsRegular) :
    bsc L = bsc (Lᶜ : Language α) := by
  have hexL : ∃ n, HasBFA L n := isRegular_iff_exists_hasBFA.mp hreg
  have hexC : ∃ n, HasBFA (Lᶜ : Language α) n := isRegular_iff_exists_hasBFA.mp hreg.compl
  apply le_antisymm
  · have hC : HasBFA (Lᶜ : Language α) (bsc (Lᶜ : Language α)) := hasBFA_bsc hexC
    have hCC : HasBFA ((Lᶜ : Language α)ᶜ) (bsc (Lᶜ : Language α)) := hasBFA_compl hC
    rw [compl_compl] at hCC
    exact bsc_le_of_hasBFA hCC
  · exact bsc_le_of_hasBFA (hasBFA_compl (hasBFA_bsc hexL))

/-- **Proposition 13 (AFA complementation)** (`prop:complement`, `main.tex:683-706`): for every
regular language `L`, `asc(L) = asc(L^c)`. -/
theorem prop_complement_asc {α : Type u} {L : Language α} (hreg : L.IsRegular) :
    asc L = asc (Lᶜ : Language α) := by
  have hexL : ∃ n, HasAFA L n := isRegular_iff_exists_hasAFA.mp hreg
  have hexC : ∃ n, HasAFA (Lᶜ : Language α) n := isRegular_iff_exists_hasAFA.mp hreg.compl
  apply le_antisymm
  · have hC : HasAFA (Lᶜ : Language α) (asc (Lᶜ : Language α)) := hasAFA_asc hexC
    have hCC : HasAFA ((Lᶜ : Language α)ᶜ) (asc (Lᶜ : Language α)) := hasAFA_compl hC
    rw [compl_compl] at hCC
    exact asc_le_of_hasAFA hCC
  · exact asc_le_of_hasAFA (hasAFA_compl (hasAFA_asc hexL))

/-! ### Theorem 10 & 11 Upper Bounds: Concatenation (`main.tex:430-453, 579-588`) -/

/-- The `(2^m + n)`-state BFA accepting `M.accepts * B.accepts` constructed from an MNFA `M` and a
BFA `B` (`main.tex:443-453`, with `F_C = F_M ∪ F_B` when `[] ∈ B.accepts` so empty-suffix words
are handled faithfully). -/
noncomputable def concatBFA {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (M : NFA α σ₁) (B : BFA α σ₂) : BFA α (σ₁ ⊕ σ₂) where
  step q a u := by
    classical
    exact match q with
    | Sum.inl p =>
      if p ∈ M.accept then
        decide (∃ p' ∈ M.step p a, u (Sum.inl p') = true) ||
          B.stepBool B.start a (fun r ↦ u (Sum.inr r))
      else
        decide (∃ p' ∈ M.step p a, u (Sum.inl p') = true)
    | Sum.inr r => B.step r a (fun r' ↦ u (Sum.inr r'))
  start u := by
    classical
    exact decide (∃ p ∈ M.start, u (Sum.inl p) = true)
  accept := by
    classical
    exact Sum.inr '' B.accept ∪ (if [] ∈ B.accepts then Sum.inl '' M.accept else ∅)

private theorem concatBFA_evalBool_right {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (M : NFA α σ₁) (B : BFA α σ₂) (g : (σ₂ → Bool) → Bool) (w : List α)
    (u : σ₁ ⊕ σ₂ → Bool) :
    (concatBFA M B).evalBool (fun v ↦ g (fun r ↦ v (Sum.inr r))) w u =
      B.evalBool g w (fun r ↦ u (Sum.inr r)) := by
  induction w using List.reverseRecOn generalizing u with
  | nil => rw [BFA.evalBool_nil, BFA.evalBool_nil]
  | append_singleton w a ih =>
    rw [BFA.evalBool_append_singleton, BFA.stepBool_apply, ih, BFA.evalBool_append_singleton,
      BFA.stepBool_apply]
    rfl

private theorem concatBFA_evalBool_left {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (M : NFA α σ₁) (B : BFA α σ₂) (p : σ₁) (w : List α) :
    (concatBFA M B).evalBool (fun v ↦ v (Sum.inl p)) w (concatBFA M B).finalVec = true ↔
      ∃ x y, x ++ y = w ∧ x ∈ M.acceptsFrom {p} ∧ y ∈ B.accepts := by
  classical
  have hfinalR : (fun r ↦ (concatBFA M B).finalVec (Sum.inr r)) = B.finalVec := by
    funext r
    apply Bool.eq_iff_iff.mpr
    rw [BFA.finalVec_eq_true, BFA.finalVec_eq_true]
    change Sum.inr r ∈ (concatBFA M B).accept ↔ r ∈ B.accept
    simp only [concatBFA, Set.mem_union, Set.mem_image, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro (hr | hbad)
      · exact hr
      · split_ifs at hbad with h
        · rcases hbad with ⟨_, _, hne⟩; cases hne
        · simp at hbad
    · exact Or.inl
  have hfinalL : ∀ q : σ₁,
      (concatBFA M B).finalVec (Sum.inl q) = true ↔ q ∈ M.accept ∧ [] ∈ B.accepts := by
    intro q
    rw [BFA.finalVec_eq_true]
    change Sum.inl q ∈ (concatBFA M B).accept ↔ _
    simp only [concatBFA, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨_, _, hne⟩ | h)
      · cases hne
      · split_ifs at h with hnil
        · rcases h with ⟨q', hq', heq⟩
          exact ⟨Sum.inl.inj heq ▸ hq', hnil⟩
        · simp at h
    · rintro ⟨hq, hnil⟩
      right
      simp only [hnil, ↓reduceIte, Set.mem_image]
      exact ⟨q, hq, rfl⟩
  induction w generalizing p with
  | nil =>
    rw [BFA.evalBool_nil, hfinalL]
    constructor
    · rintro ⟨hp, hnil⟩
      refine ⟨[], [], rfl, ?_, hnil⟩
      rw [NFA.mem_acceptsFrom, NFA.evalFrom_nil]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      rcases List.append_eq_nil_iff.mp hxy with ⟨rfl, rfl⟩
      rw [NFA.mem_acceptsFrom, NFA.evalFrom_nil] at hx
      rcases hx with ⟨q, hq, hqp⟩
      rw [Set.mem_singleton_iff.mp hqp] at hq
      exact ⟨hq, hy⟩
  | cons a w ih =>
    rw [BFA.evalBool_cons]
    have hstep : (concatBFA M B).stepBool (fun v ↦ v (Sum.inl p)) a =
        (concatBFA M B).step (Sum.inl p) a := by
      funext v; rw [BFA.stepBool_apply]
    rw [hstep]
    by_cases hp : p ∈ M.accept
    · have hfn : (concatBFA M B).step (Sum.inl p) a =
          fun v ↦ decide (∃ p' ∈ M.step p a, v (Sum.inl p') = true) ||
            B.stepBool B.start a (fun r ↦ v (Sum.inr r)) := by
        funext v; simp [concatBFA, hp]
      rw [hfn, BFA.evalBool_comp₂, Bool.or_eq_true]
      rw [BFA.evalBool_exists_iff (I := Sum.inl '' M.step p a)
        (hg := fun v ↦ by
          simp only [decide_eq_true_eq, Set.mem_image]
          exact ⟨fun ⟨p', hp', hv⟩ ↦ ⟨Sum.inl p', ⟨p', hp', rfl⟩, hv⟩,
            fun ⟨_, ⟨p', hp', rfl⟩, hv⟩ ↦ ⟨p', hp', hv⟩⟩)]
      rw [concatBFA_evalBool_right, hfinalR]
      have hB : B.evalBool (B.stepBool B.start a) w B.finalVec = true ↔ a :: w ∈ B.accepts := by
        rw [BFA.mem_accepts, BFA.eval_eq_evalBool, BFA.evalBool_cons]
      rw [hB]
      constructor
      · rintro (⟨_, ⟨p', hp', rfl⟩, hrec⟩ | haB)
        · rcases (ih p').mp hrec with ⟨x, y, rfl, hx, hy⟩
          refine ⟨a :: x, y, rfl, ?_, hy⟩
          rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
          rcases NFA.mem_acceptsFrom.mp hx with ⟨f, hf, hfev⟩
          exact NFA.mem_acceptsFrom.mpr ⟨f, hf, NFA.mem_evalFrom_iff_exists.mpr ⟨p', hp', hfev⟩⟩
        · refine ⟨[], a :: w, rfl, ?_, haB⟩
          rw [NFA.mem_acceptsFrom, NFA.evalFrom_nil]
          exact ⟨p, hp, rfl⟩
      · rintro ⟨x, y, hxy, hx, hy⟩
        cases x with
        | nil =>
          simp only [List.nil_append] at hxy
          exact Or.inr (hxy ▸ hy)
        | cons a' x =>
          simp only [List.cons_append, List.cons.injEq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom] at hx
          rcases hx with ⟨f, hf, hfev⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hfev with ⟨p', hp', hpf⟩
          left
          refine ⟨Sum.inl p', ⟨p', hp', rfl⟩, (ih p').mpr ⟨x, y, rfl, ?_, hy⟩⟩
          exact NFA.mem_acceptsFrom.mpr ⟨f, hf, hpf⟩
    · have hfn : (concatBFA M B).step (Sum.inl p) a =
          fun v ↦ decide (∃ p' ∈ M.step p a, v (Sum.inl p') = true) := by
        funext v; simp [concatBFA, hp]
      rw [hfn, BFA.evalBool_exists_iff (I := Sum.inl '' M.step p a)
        (hg := fun v ↦ by
          simp only [decide_eq_true_eq, Set.mem_image]
          exact ⟨fun ⟨p', hp', hv⟩ ↦ ⟨Sum.inl p', ⟨p', hp', rfl⟩, hv⟩,
            fun ⟨_, ⟨p', hp', rfl⟩, hv⟩ ↦ ⟨p', hp', hv⟩⟩)]
      constructor
      · rintro ⟨_, ⟨p', hp', rfl⟩, hrec⟩
        rcases (ih p').mp hrec with ⟨x, y, rfl, hx, hy⟩
        refine ⟨a :: x, y, rfl, ?_, hy⟩
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
        rcases NFA.mem_acceptsFrom.mp hx with ⟨f, hf, hfev⟩
        exact NFA.mem_acceptsFrom.mpr ⟨f, hf, NFA.mem_evalFrom_iff_exists.mpr ⟨p', hp', hfev⟩⟩
      · rintro ⟨x, y, hxy, hx, hy⟩
        cases x with
        | nil =>
          rw [NFA.mem_acceptsFrom, NFA.evalFrom_nil] at hx
          rcases hx with ⟨q, hq, hqp⟩
          exact absurd (Set.mem_singleton_iff.mp hqp ▸ hq) hp
        | cons a' x =>
          simp only [List.cons_append, List.cons.injEq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom] at hx
          rcases hx with ⟨f, hf, hfev⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hfev with ⟨p', hp', hpf⟩
          refine ⟨Sum.inl p', ⟨p', hp', rfl⟩, (ih p').mpr ⟨x, y, rfl, ?_, hy⟩⟩
          exact NFA.mem_acceptsFrom.mpr ⟨f, hf, hpf⟩

theorem concatBFA_accepts {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (M : NFA α σ₁) (B : BFA α σ₂) :
    (concatBFA M B).accepts = M.accepts * B.accepts := by
  classical
  ext w
  rw [BFA.mem_accepts, BFA.eval_eq_evalBool, Language.mem_mul]
  rw [BFA.evalBool_exists_iff (I := Sum.inl '' M.start) (g := (concatBFA M B).start)
    (hg := fun v ↦ by
      simp only [concatBFA, decide_eq_true_eq, Set.mem_image]
      exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨Sum.inl p, ⟨p, hp, rfl⟩, hv⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, hv⟩ ↦ ⟨p, hp, hv⟩⟩)]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hrec⟩
    rcases (concatBFA_evalBool_left M B p w).mp hrec with ⟨x, y, hxy, hx, hy⟩
    refine ⟨x, ?_, y, hy, hxy⟩
    rw [NFA.mem_accepts]
    rcases NFA.mem_acceptsFrom.mp hx with ⟨f, hf, hfev⟩
    exact ⟨f, hf, NFA.mem_evalFrom_iff_exists.mpr ⟨p, hp, hfev⟩⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [NFA.mem_accepts] at hx
    rcases hx with ⟨f, hf, hfev⟩
    rcases NFA.mem_evalFrom_iff_exists.mp hfev with ⟨p, hp, hpf⟩
    refine ⟨Sum.inl p, ⟨p, hp, rfl⟩, (concatBFA_evalBool_left M B p w).mpr ⟨x, y, hxy, ?_, hy⟩⟩
    exact NFA.mem_acceptsFrom.mpr ⟨f, hf, hpf⟩

/-- **Theorem 10 (upper bound)** (`main.tex:430-453`): if `K` is accepted by an `m`-state BFA and
`L` by an `n`-state BFA, then `K * L` is accepted by a `(2^m + n)`-state BFA. -/
theorem thm_concat_bfa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasBFA K m) (hL : HasBFA L n) :
    HasBFA (K * L) (2 ^ m + n) := by
  rcases prop_bfa_to_mnfa hK with ⟨σ₁, _, _, M, hcard₁, _, rfl⟩
  rcases hasBFA_iff.mp hL with ⟨σ₂, _, _, B, hcard₂, rfl⟩
  refine hasBFA_iff.mpr ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance, concatBFA M B, ?_,
    concatBFA_accepts M B⟩
  rw [Fintype.card_sum, hcard₁, hcard₂]

/-- **Theorem 11 (upper bound)** (`main.tex:579-588`): if `K` is accepted by an `m`-state AFA and
`L` by an `n`-state AFA, then `K * L` is accepted by a `(2^m + n + 1)`-state AFA. -/
theorem thm_concat_afa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasAFA K m) (hL : HasAFA L n) :
    HasAFA (K * L) (2 ^ m + n + 1) :=
  hasAFA_succ_of_hasBFA (thm_concat_bfa_upper hK.hasBFA hL.hasBFA)

/-! ### Standard Product/Subset DFA for Concatenation & Theorem 11 `m = 1` Boundary -/

/-- Standard subset-construction DFA for `D₁.accepts * D₂.accepts` on valid pairs
`{ (q, S) : σ₁ × Set σ₂ // q ∈ D₁.accept → D₂.start ∈ S }`. -/
noncomputable def concatDFA {α : Type u} {σ₁ : Type v} {σ₂ : Type w} (D₁ : DFA α σ₁)
    (D₂ : DFA α σ₂) :
    DFA α { p : σ₁ × Set σ₂ // p.1 ∈ D₁.accept → D₂.start ∈ p.2 } where
  step st a := by
    classical
    let q' := D₁.step st.1.1 a
    let S' := (fun r ↦ D₂.step r a) '' st.1.2 ∪ (if q' ∈ D₁.accept then {D₂.start} else ∅)
    refine ⟨(q', S'), fun hq' ↦ ?_⟩
    simp [S', hq']
  start := by
    classical
    exact ⟨(D₁.start, if D₁.start ∈ D₁.accept then {D₂.start} else ∅), fun h ↦ by simp [h]⟩
  accept := { st | ∃ r ∈ st.1.2, r ∈ D₂.accept }

theorem concatDFA_start_fst {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) :
    ((concatDFA D₁ D₂).start).1.1 = D₁.start := by rfl

theorem concatDFA_start_snd {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (r : σ₂) :
    r ∈ ((concatDFA D₁ D₂).start).1.2 ↔ D₁.start ∈ D₁.accept ∧ r = D₂.start := by
  classical
  change r ∈ (if D₁.start ∈ D₁.accept then {D₂.start} else ∅) ↔ _
  by_cases h : D₁.start ∈ D₁.accept <;> simp [h]

theorem concatDFA_step_fst {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂)
    (st : { p : σ₁ × Set σ₂ // p.1 ∈ D₁.accept → D₂.start ∈ p.2 }) (a : α) :
    ((concatDFA D₁ D₂).step st a).1.1 = D₁.step st.1.1 a := by rfl

theorem concatDFA_step_snd {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂)
    (st : { p : σ₁ × Set σ₂ // p.1 ∈ D₁.accept → D₂.start ∈ p.2 }) (a : α) (r : σ₂) :
    r ∈ ((concatDFA D₁ D₂).step st a).1.2 ↔
      (∃ s ∈ st.1.2, D₂.step s a = r) ∨ (D₁.step st.1.1 a ∈ D₁.accept ∧ r = D₂.start) := by
  classical
  change r ∈ ((fun s ↦ D₂.step s a) '' st.1.2 ∪
    (if D₁.step st.1.1 a ∈ D₁.accept then {D₂.start} else ∅)) ↔ _
  by_cases h : D₁.step st.1.1 a ∈ D₁.accept <;> simp [h, or_comm]

theorem concatDFA_mem_accept {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂)
    (st : { p : σ₁ × Set σ₂ // p.1 ∈ D₁.accept → D₂.start ∈ p.2 }) :
    st ∈ (concatDFA D₁ D₂).accept ↔ ∃ r ∈ st.1.2, r ∈ D₂.accept := by rfl

theorem concatDFA_eval_spec {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (w : List α) :
    ((concatDFA D₁ D₂).eval w).1.1 = D₁.eval w ∧
    ∀ r : σ₂, r ∈ ((concatDFA D₁ D₂).eval w).1.2 ↔
      ∃ x y, x ++ y = w ∧ x ∈ D₁.accepts ∧ D₂.eval y = r := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun r ↦ ?_⟩
    change r ∈ (if D₁.start ∈ D₁.accept then {D₂.start} else ∅) ↔ _
    split_ifs with h0
    · simp only [Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨[], [], rfl, h0, rfl⟩
      · rintro ⟨x, y, hxy, _, hy⟩
        rcases List.append_eq_nil_iff.mp hxy with ⟨rfl, rfl⟩
        exact hy.symm
    · simp only [Set.mem_empty_iff_false, false_iff]
      rintro ⟨x, y, hxy, hx, _⟩
      rcases List.append_eq_nil_iff.mp hxy with ⟨rfl, rfl⟩
      exact h0 hx
  | append_singleton w a ih =>
    rcases ih with ⟨ihq, ihS⟩
    have hq : ((concatDFA D₁ D₂).eval (w ++ [a])).1.1 = D₁.eval (w ++ [a]) := by
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
      change D₁.step ((concatDFA D₁ D₂).eval w).1.1 a = D₁.step (D₁.eval w) a
      rw [ihq]
    refine ⟨hq, fun r ↦ ?_⟩
    rw [DFA.eval_append_singleton]
    change r ∈ ((fun s ↦ D₂.step s a) '' ((concatDFA D₁ D₂).eval w).1.2 ∪
      (if D₁.step ((concatDFA D₁ D₂).eval w).1.1 a ∈ D₁.accept then {D₂.start} else ∅)) ↔ _
    rw [ihq, ← DFA.eval_append_singleton]
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨s, hs, rfl⟩ | hnew)
      · rcases (ihS s).mp hs with ⟨x, y, rfl, hx, rfl⟩
        refine ⟨x, y ++ [a], by rw [List.append_assoc], hx, DFA.eval_append_singleton _ _ _⟩
      · split_ifs at hnew with hacc
        · rw [Set.mem_singleton_iff] at hnew
          exact ⟨w ++ [a], [], by simp, hacc, hnew.symm⟩
        · simp at hnew
    · rintro ⟨x, y, hxy, hx, rfl⟩
      cases y using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at hxy
        subst hxy
        right
        have hacc : D₁.step (D₁.eval w) a ∈ D₁.accept := by
          rw [← DFA.eval_append_singleton]; exact hx
        simp [hacc]
      | append_singleton y b =>
        rw [← List.append_assoc] at hxy
        have hba : b = a := List.singleton_inj.mp (List.append_inj_right' hxy rfl)
        subst hba
        have hxw : x ++ y = w := List.append_inj_left' hxy rfl
        left
        refine ⟨D₂.eval y, (ihS _).mpr ⟨x, y, hxw, hx, rfl⟩, (DFA.eval_append_singleton _ _ _).symm⟩

theorem concatDFA_accepts {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) :
    (concatDFA D₁ D₂).accepts = D₁.accepts * D₂.accepts := by
  ext w
  rw [DFA.mem_accepts, Language.mem_mul]
  change (∃ r ∈ ((concatDFA D₁ D₂).eval w).1.2, r ∈ D₂.accept) ↔ _
  have hS := (concatDFA_eval_spec D₁ D₂ w).2
  constructor
  · rintro ⟨r, hr, hacc⟩
    rcases (hS r).mp hr with ⟨x, y, hxy, hx, hy⟩
    exact ⟨x, hx, y, by rw [DFA.mem_accepts, hy]; exact hacc, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨D₂.eval y, (hS _).mpr ⟨x, y, hxy, hx, rfl⟩, hy⟩

/-- **Formalization Note (Theorem 11, `m = 1` boundary)** (`main.tex:579-604`): when `m = 1`,
for EVERY `1 ≤ n` and EVERY alphabet `Σ`, the concatenation `K * L` of a `1`-state AFA language
`K` and an `n`-state AFA language `L` is accepted by a `(2^1 + n)`-state AFA (`< 2^1 + n + 1`).
Thus tightness of `2^m + n + 1` requires `2 ≤ m`. -/
theorem thm_concat_afa_one_state_bound {α : Type u} {K L : Language α} {n : ℕ}
    (hK : HasAFA K 1) (hL : HasAFA L n) :
    HasAFA (K * L) (2 ^ 1 + n) := by
  classical
  have hn : 1 ≤ n := hL.pos
  rcases hasDFAWithFinal_iff.mp (co_afa_to_dfa hL) with ⟨σ₁, _, _, D₁, hcard₁, hfin₁, hacc₁⟩
  rcases hasDFAWithFinal_iff.mp (co_afa_to_dfa hK) with ⟨σ₂, _, _, D₂, hcard₂, hfin₂, hacc₂⟩
  have hcard₂_eq : Fintype.card σ₂ = 2 := by simpa using hcard₂
  have hfin₂_eq : Fintype.card D₂.accept = 1 := by simpa [Nat.card_eq_fintype_card] using hfin₂
  have hfin₁_eq : Fintype.card D₁.accept = 2 ^ (n - 1) := by
    rwa [← Nat.card_eq_fintype_card]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
  have hrev_mul : (K * L).reverse = L.reverse * K.reverse := by
    ext w
    simp only [Language.mem_reverse, Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨y.reverse, by simpa using hy, x.reverse, by simpa using hx, ?_⟩
      rw [← List.reverse_append, hxy, List.reverse_reverse]
    · rintro ⟨y, hy, x, hx, hyx⟩
      refine ⟨x.reverse, by simpa using hx, y.reverse, by simpa using hy, ?_⟩
      rw [← List.reverse_append, hyx]
  let C := concatDFA D₁ D₂
  have hCacc : C.accepts = (K * L).reverse := by
    rw [concatDFA_accepts, hacc₁, hacc₂, hrev_mul]
  -- Count total states, accepting states, and non-accepting states of C:
  -- Total states of C: |D₁.accept| * 2 + (2^n - |D₁.accept|) * 4 = 3 * 2^n
  let τ := { p : σ₁ × Set σ₂ // p.1 ∈ D₁.accept → D₂.start ∈ p.2 }
  have hτ_card : Fintype.card τ = 3 * 2 ^ n := by
    let e : τ ≃ (D₁.accept × { S : Set σ₂ // D₂.start ∈ S }) ⊕
        ({ q : σ₁ // q ∉ D₁.accept } × Set σ₂) :=
      { toFun := fun ⟨⟨q, S⟩, hqS⟩ ↦
          if hq : q ∈ D₁.accept then Sum.inl (⟨q, hq⟩, ⟨S, hqS hq⟩)
          else Sum.inr (⟨q, hq⟩, S)
        invFun := fun x ↦ match x with
          | Sum.inl (⟨q, hq⟩, ⟨S, hS⟩) => ⟨(q, S), fun _ ↦ hS⟩
          | Sum.inr (⟨q, hq⟩, S) => ⟨(q, S), fun h ↦ absurd h hq⟩
        left_inv := fun ⟨⟨q, S⟩, hqS⟩ ↦ by
          by_cases hq : q ∈ D₁.accept <;> simp [hq]
        right_inv := fun x ↦ by
          rcases x with (⟨⟨q, hq⟩, ⟨S, hS⟩⟩ | ⟨⟨q, hq⟩, S⟩) <;> simp [hq] }
    have hS_with : Fintype.card { S : Set σ₂ // D₂.start ∈ S } = 2 := by
      let eS : { S : Set σ₂ // D₂.start ∈ S } ≃ Set { r : σ₂ // r ≠ D₂.start } :=
        { toFun := fun S ↦ { r | r.1 ∈ S.1 }
          invFun := fun T ↦ ⟨insert D₂.start (Subtype.val '' T), Set.mem_insert _ _⟩
          left_inv := fun ⟨S, hS⟩ ↦ by
            ext r
            simp only [Set.mem_insert_iff, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq,
              exists_and_right, exists_eq_right]
            by_cases hr : r = D₂.start
            · subst hr; simp [hS]
            · simp [hr]
          right_inv := fun T ↦ by
            ext ⟨r, hr⟩
            simp [hr] }
      rw [Fintype.card_congr eS, Fintype.card_set, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, hcard₂_eq]
      norm_num
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_set, hS_with, hfin₁_eq, Fintype.card_subtype_compl, hcard₁, hfin₁_eq,
      hcard₂_eq]
    omega
  -- Count accepting states of C:
  -- For any r₀ (the unique accepting state of D₂), S is accepting iff r₀ ∈ S.
  obtain ⟨⟨r₀, hr₀⟩, hr₀_uniq⟩ := Fintype.card_eq_one_iff.mp hfin₂_eq
  have hacc_iff : ∀ st : τ, st ∈ C.accept ↔ r₀ ∈ st.1.2 := by
    intro st
    change (∃ r ∈ st.1.2, r ∈ D₂.accept) ↔ r₀ ∈ st.1.2
    refine ⟨fun ⟨r, hr, hacc⟩ ↦ ?_, fun h ↦ ⟨r₀, h, hr₀⟩⟩
    have hrr₀ : r = r₀ := congrArg Subtype.val (hr₀_uniq ⟨r, hacc⟩)
    exact hrr₀ ▸ hr
  have hS_mem : ∀ x : σ₂, Fintype.card { S : Set σ₂ // x ∈ S } = 2 := by
    intro x
    let eS : { S : Set σ₂ // x ∈ S } ≃ Set { r : σ₂ // r ≠ x } :=
      { toFun := fun S ↦ { r | r.1 ∈ S.1 }
        invFun := fun T ↦ ⟨insert x (Subtype.val '' T), Set.mem_insert _ _⟩
        left_inv := fun ⟨S, hS⟩ ↦ by
          ext r
          simp only [Set.mem_insert_iff, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq,
            exists_and_right, exists_eq_right]
          by_cases hr : r = x
          · subst hr; simp [hS]
          · simp [hr]
        right_inv := fun T ↦ by ext ⟨r, hr⟩; simp [hr] }
    rw [Fintype.card_congr eS, Fintype.card_set, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, hcard₂_eq]
    norm_num
  have hS_both : Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∈ S } ≤ 2 := by
    calc Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∈ S }
        ≤ Fintype.card { S : Set σ₂ // D₂.start ∈ S } :=
          Fintype.card_le_of_injective (fun s ↦ ⟨s.1, s.2.1⟩)
            (fun _ _ h ↦ Subtype.ext (congrArg (fun x : { S : Set σ₂ // D₂.start ∈ S } ↦ x.1) h))
      _ = 2 := hS_mem D₂.start
  have hC_fin_le : Nat.card C.accept ≤ 2 * 2 ^ n := by
    rw [Nat.card_eq_fintype_card]
    let e : C.accept ≃ (D₁.accept × { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∈ S }) ⊕
        ({ q : σ₁ // q ∉ D₁.accept } × { S : Set σ₂ // r₀ ∈ S }) :=
      { toFun := fun ⟨⟨⟨q, S⟩, hqS⟩, hacc⟩ ↦
          if hq : q ∈ D₁.accept then Sum.inl (⟨q, hq⟩, ⟨S, hqS hq, (hacc_iff _).mp hacc⟩)
          else Sum.inr (⟨q, hq⟩, ⟨S, (hacc_iff _).mp hacc⟩)
        invFun := fun x ↦ match x with
          | Sum.inl (⟨q, hq⟩, ⟨S, h1, h2⟩) => ⟨⟨(q, S), fun _ ↦ h1⟩, (hacc_iff _).mpr h2⟩
          | Sum.inr (⟨q, hq⟩, ⟨S, h2⟩) => ⟨⟨(q, S), fun h ↦ absurd h hq⟩, (hacc_iff _).mpr h2⟩
        left_inv := fun ⟨⟨⟨q, S⟩, hqS⟩, hacc⟩ ↦ by
          by_cases hq : q ∈ D₁.accept <;> simp [hq]
        right_inv := fun x ↦ by
          rcases x with (⟨⟨q, hq⟩, ⟨S, h1, h2⟩⟩ | ⟨⟨q, hq⟩, ⟨S, h2⟩⟩) <;> simp [hq] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      hfin₁_eq, Fintype.card_subtype_compl, hcard₁, hfin₁_eq, hS_mem r₀]
    have hmul : 2 ^ (n - 1) * Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∈ S } ≤
        2 ^ (n - 1) * 2 := Nat.mul_le_mul_left _ hS_both
    omega
  have hC_nonfin_le : Fintype.card τ - Nat.card C.accept ≤ 2 * 2 ^ n := by
    have hnf_eq : Fintype.card τ - Nat.card C.accept =
        Fintype.card { st : τ // st ∉ C.accept } := by
      rw [Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
    rw [hnf_eq]
    have hS_not : Fintype.card { S : Set σ₂ // r₀ ∉ S } = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_set, hcard₂_eq, hS_mem r₀]
      norm_num
    have hS_start_not : Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∉ S } ≤ 2 := by
      calc Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∉ S }
          ≤ Fintype.card { S : Set σ₂ // r₀ ∉ S } :=
            Fintype.card_le_of_injective (fun s ↦ ⟨s.1, s.2.2⟩)
              (fun _ _ h ↦ Subtype.ext (congrArg (fun x : { S : Set σ₂ // r₀ ∉ S } ↦ x.1) h))
        _ = 2 := hS_not
    let e : { st : τ // st ∉ C.accept } ≃
        (D₁.accept × { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∉ S }) ⊕
        ({ q : σ₁ // q ∉ D₁.accept } × { S : Set σ₂ // r₀ ∉ S }) :=
      { toFun := fun ⟨⟨⟨q, S⟩, hqS⟩, hnacc⟩ ↦
          if hq : q ∈ D₁.accept then
            Sum.inl (⟨q, hq⟩, ⟨S, hqS hq, fun hr ↦ hnacc ((hacc_iff _).mpr hr)⟩)
          else Sum.inr (⟨q, hq⟩, ⟨S, fun hr ↦ hnacc ((hacc_iff _).mpr hr)⟩)
        invFun := fun x ↦ match x with
          | Sum.inl (⟨q, hq⟩, ⟨S, h1, h2⟩) =>
            ⟨⟨(q, S), fun _ ↦ h1⟩, fun h ↦ h2 ((hacc_iff _).mp h)⟩
          | Sum.inr (⟨q, hq⟩, ⟨S, h2⟩) =>
            ⟨⟨(q, S), fun h ↦ absurd h hq⟩, fun h ↦ h2 ((hacc_iff _).mp h)⟩
        left_inv := fun ⟨⟨⟨q, S⟩, hqS⟩, hnacc⟩ ↦ by
          by_cases hq : q ∈ D₁.accept <;> simp [hq]
        right_inv := fun x ↦ by
          rcases x with (⟨⟨q, hq⟩, ⟨S, h1, h2⟩⟩ | ⟨⟨q, hq⟩, ⟨S, h2⟩⟩) <;> simp [hq] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      hfin₁_eq, Fintype.card_subtype_compl, hcard₁, hfin₁_eq, hS_not]
    have hmul : 2 ^ (n - 1) * Fintype.card { S : Set σ₂ // D₂.start ∈ S ∧ r₀ ∉ S } ≤
        2 ^ (n - 1) * 2 := Nat.mul_le_mul_left _ hS_start_not
    omega
  have hpad : HasDFAWithFinal C.accepts (2 ^ (2 ^ 1 + n)) (2 ^ (2 ^ 1 + n - 1)) := by
    have hp1 : 2 ^ (2 ^ 1 + n) = 4 * 2 ^ n := by
      rw [show 2 ^ 1 + n = n + 2 by omega, Nat.pow_add]; ring
    have hp2 : 2 ^ (2 ^ 1 + n - 1) = 2 * 2 ^ n := by
      rw [show 2 ^ 1 + n - 1 = n + 1 by omega, Nat.pow_succ]; ring
    rw [hp1, hp2]
    exact hasDFAWithFinal_of_le C (m := 4 * 2 ^ n) (f := 2 * 2 ^ n)
      (by have := Nat.two_pow_pos n; omega) (by omega) hC_fin_le
      (by change Fintype.card τ - Nat.card C.accept ≤ 4 * 2 ^ n - 2 * 2 ^ n; omega)
  rw [hCacc] at hpad
  simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hpad

/-! ### Theorem 12 (Upper Bound): Star on BFAs and AFAs (`main.tex:612-626`) -/

/-- Standard subset-construction DFA for `KStar.kstar D.accepts` on valid subsets
`{ S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }` plus a fresh initial accepting state
`none` (`main.tex:623-624`, citing `[hjk18]` Proposition 8). -/
noncomputable def starDFA {α : Type u} {σ : Type v} (D : DFA α σ) :
    DFA α (Option { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }) where
  step st a := by
    classical
    let base : Set σ := match st with
      | none => {D.start}
      | some S => S.1
    let S' := (fun q ↦ D.step q a) '' base
    let S'' := S' ∪ (if ∃ q ∈ S', q ∈ D.accept then {D.start} else ∅)
    refine some ⟨S'', fun ⟨q, hq, hqacc⟩ ↦ ?_⟩
    rcases hq with hq' | hq0
    · right; simp [show ∃ r ∈ S', r ∈ D.accept from ⟨q, hq', hqacc⟩]
    · split_ifs at hq0 with hex
      · right; simp [hex]
      · simp at hq0
  start := none
  accept := { st | match st with
    | none => True
    | some S => ∃ q ∈ S.1, q ∈ D.accept }

theorem starDFA_start {α : Type u} {σ : Type v} (D : DFA α σ) :
    (starDFA D).start = none := by rfl

theorem starDFA_mem_accept_none {α : Type u} {σ : Type v} (D : DFA α σ) :
    none ∈ (starDFA D).accept := by trivial

theorem starDFA_mem_accept_some {α : Type u} {σ : Type v} (D : DFA α σ)
    (S : { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }) :
    some S ∈ (starDFA D).accept ↔ ∃ q ∈ S.1, q ∈ D.accept := by rfl

theorem starDFA_step_eq_some {α : Type u} {σ : Type v} (D : DFA α σ)
    (st : Option { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }) (a : α) :
    ∃ S : { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S },
      (starDFA D).step st a = some S ∧
      ∀ r : σ, r ∈ S.1 ↔
        (∃ q ∈ (match st with | none => {D.start} | some U => U.1), D.step q a = r) ∨
        (r = D.start ∧
          ∃ q ∈ (match st with | none => {D.start} | some U => U.1), D.step q a ∈ D.accept) := by
  classical
  refine ⟨_, rfl, fun r ↦ ?_⟩
  let base : Set σ := match st with | none => {D.start} | some U => U.1
  change r ∈ ((fun q ↦ D.step q a) '' base ∪
    (if ∃ q ∈ (fun q ↦ D.step q a) '' base, q ∈ D.accept then {D.start} else ∅)) ↔ _
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl h1
    · split_ifs at h2 with hex
      · rcases hex with ⟨_, ⟨q, hq, rfl⟩, hacc⟩
        exact Or.inr ⟨Set.mem_singleton_iff.mp h2, q, hq, hacc⟩
      · simp at h2
  · rintro (h1 | ⟨rfl, q, hq, hacc⟩)
    · exact Or.inl h1
    · right
      have hex : ∃ x ∈ base, D.step x a ∈ D.accept := ⟨q, hq, hacc⟩
      simp [hex]

private theorem starDFA_eval_clean {α : Type u} {σ : Type v} (D : DFA α σ) :
    ∀ w : List α, w ≠ [] →
      ∃ S : { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S },
        (starDFA D).eval w = some S ∧
        ∀ q : σ, q ∈ S.1 ↔
          (∃ u v, u ++ v = w ∧ u ∈ KStar.kstar D.accepts ∧ v ≠ [] ∧ D.eval v = q) ∨
          (w ∈ KStar.kstar D.accepts ∧ q = D.start) := by
  classical
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w a ih =>
    by_cases hw0 : w = []
    · subst hw0
      refine ⟨_, rfl, fun q ↦ ?_⟩
      change q ∈ ((fun r ↦ D.step r a) '' {D.start} ∪
        (if ∃ r ∈ (fun r ↦ D.step r a) '' {D.start}, r ∈ D.accept then {D.start} else ∅)) ↔ _
      simp only [Set.image_singleton, Set.mem_union, Set.mem_singleton_iff, exists_eq_left]
      constructor
      · rintro (rfl | h0)
        · left
          exact ⟨[], [a], rfl, Language.nil_mem_kstar _, List.cons_ne_nil _ _, rfl⟩
        · split_ifs at h0 with hacc
          · rw [Set.mem_singleton_iff] at h0
            right
            refine ⟨?_, h0⟩
            have ha : [a] ∈ D.accepts := hacc
            exact Language.join_mem_kstar (L := [[a]]) (fun y hy ↦ by
              simp only [List.mem_singleton] at hy; exact hy ▸ ha)
          · simp at h0
      · rintro (⟨u, v, huv, hu, hv, rfl⟩ | ⟨hstar, rfl⟩)
        · cases u with
          | nil =>
            simp only [List.nil_append] at huv
            subst huv; exact Or.inl rfl
          | cons b u =>
            cases v with
            | nil => exact absurd rfl hv
            | cons c v =>
              have hlen := congrArg List.length huv
              simp at hlen
        · right
          have ha : [a] ∈ D.accepts := by
            rcases Language.mem_kstar_iff_exists_nonempty.mp hstar with ⟨L, hflat, hL⟩
            cases L with
            | nil => simp at hflat
            | cons x xs =>
              rcases hL x (List.mem_cons_self ..) with ⟨hx, hxne⟩
              cases xs with
              | nil =>
                simp only [List.nil_append, List.flatten_cons, List.flatten_nil,
                  List.append_nil] at hflat
                exact hflat ▸ hx
              | cons y ys =>
                rcases hL y (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨_, hyne⟩
                have hlen := congrArg List.length hflat
                simp only [List.nil_append, List.flatten_cons, List.length_append,
                  List.length_singleton] at hlen
                have hx1 : 1 ≤ x.length := List.length_pos_iff.mpr hxne
                have hy1 : 1 ≤ y.length := List.length_pos_iff.mpr hyne
                omega
          have hacc : D.step D.start a ∈ D.accept := ha
          simp [hacc]
    · rcases ih hw0 with ⟨S, hSeval, hSspec⟩
      rw [DFA.eval_append_singleton, hSeval]
      refine ⟨_, rfl, fun q ↦ ?_⟩
      change q ∈ ((fun r ↦ D.step r a) '' S.1 ∪
        (if ∃ r ∈ (fun r ↦ D.step r a) '' S.1, r ∈ D.accept then {D.start} else ∅)) ↔ _
      simp only [Set.mem_union, Set.mem_image]
      have himg : ∀ r : σ, (∃ s ∈ S.1, D.step s a = r) ↔
          ∃ u v, u ++ v = w ++ [a] ∧ u ∈ KStar.kstar D.accepts ∧ v ≠ [] ∧ D.eval v = r := by
        intro r
        constructor
        · rintro ⟨s, hs, rfl⟩
          rcases (hSspec s).mp hs with ⟨u, v, rfl, hu, hv, rfl⟩ | ⟨hwstar, rfl⟩
          · exact ⟨u, v ++ [a], by rw [List.append_assoc], hu, by simp,
              DFA.eval_append_singleton _ _ _⟩
          · exact ⟨w, [a], rfl, hwstar, by simp, rfl⟩
        · rintro ⟨u, v, huv, hu, hv, rfl⟩
          cases v using List.reverseRecOn with
          | nil => exact absurd rfl hv
          | append_singleton v b =>
            rw [← List.append_assoc] at huv
            have hba : b = a := List.singleton_inj.mp (List.append_inj_right' huv rfl)
            subst hba
            have huw : u ++ v = w := List.append_inj_left' huv rfl
            by_cases hv0 : v = []
            · subst hv0
              simp only [List.append_nil] at huw
              subst huw
              exact ⟨D.start, (hSspec D.start).mpr (Or.inr ⟨hu, rfl⟩), rfl⟩
            · exact ⟨D.eval v, (hSspec _).mpr (Or.inl ⟨u, v, huw, hu, hv0, rfl⟩),
                (DFA.eval_append_singleton _ _ _).symm⟩
      constructor
      · rintro (h1 | h2)
        · exact Or.inl ((himg q).mp h1)
        · split_ifs at h2 with hex
          · rw [Set.mem_singleton_iff] at h2
            right
            refine ⟨?_, h2⟩
            rcases hex with ⟨r, ⟨s, hs, rfl⟩, hracc⟩
            rcases (himg _).mp ⟨s, hs, rfl⟩ with ⟨u, v, huv, hu, _, hv⟩
            have hvacc : v ∈ D.accepts := by rw [DFA.mem_accepts, hv]; exact hracc
            rw [← huv]
            rcases Language.mem_kstar.mp hu with ⟨L, rfl, hL⟩
            refine Language.mem_kstar.mpr ⟨L ++ [v], by simp, fun y hy ↦ ?_⟩
            rcases List.mem_append.mp hy with hyL | hyv
            · exact hL y hyL
            · rw [List.mem_singleton.mp hyv]; exact hvacc
          · simp at h2
      · rintro (h1 | ⟨hstar, rfl⟩)
        · exact Or.inl ((himg q).mpr h1)
        · right
          have hex : ∃ s ∈ S.1, D.step s a ∈ D.accept := by
            rcases Language.mem_kstar_iff_exists_nonempty.mp hstar with ⟨L, hflat, hL⟩
            cases L using List.reverseRecOn with
            | nil => simp at hflat
            | append_singleton L v =>
              simp only [List.flatten_append, List.flatten_singleton] at hflat
              rcases hL v (by simp) with ⟨hvacc, hvne⟩
              have hLstar : L.flatten ∈ KStar.kstar D.accepts :=
                Language.mem_kstar.mpr ⟨L, rfl, fun y hy ↦ (hL y (by simp [hy])).1⟩
              rcases (himg (D.eval v)).mpr ⟨L.flatten, v, hflat.symm, hLstar, hvne, rfl⟩ with
                ⟨s, hs, hsstep⟩
              exact ⟨s, hs, hsstep.symm ▸ hvacc⟩
          simp [hex]

theorem starDFA_accepts {α : Type u} {σ : Type v} (D : DFA α σ) :
    (starDFA D).accepts = KStar.kstar D.accepts := by
  ext w
  rw [DFA.mem_accepts]
  by_cases hw : w = []
  · subst hw
    simp [starDFA, Language.nil_mem_kstar]
  · rcases starDFA_eval_clean D w hw with ⟨S, hSeval, hSspec⟩
    rw [hSeval]
    change (∃ q ∈ S.1, q ∈ D.accept) ↔ w ∈ KStar.kstar D.accepts
    constructor
    · rintro ⟨q, hq, hqacc⟩
      rcases (hSspec q).mp hq with ⟨u, v, huv, hu, _, hv⟩ | ⟨hstar, _⟩
      · rw [← huv]
        rcases Language.mem_kstar.mp hu with ⟨L, rfl, hL⟩
        refine Language.mem_kstar.mpr ⟨L ++ [v], by simp, fun y hy ↦ ?_⟩
        rcases List.mem_append.mp hy with hyL | hyv
        · exact hL y hyL
        · rw [List.mem_singleton.mp hyv, DFA.mem_accepts, hv]; exact hqacc
      · exact hstar
    · intro hstar
      rcases Language.mem_kstar_iff_exists_nonempty.mp hstar with ⟨L, hflat, hL⟩
      cases L using List.reverseRecOn with
      | nil => simp only [List.flatten_nil] at hflat; exact absurd hflat hw
      | append_singleton L v =>
        simp only [List.flatten_append, List.flatten_singleton] at hflat
        rcases hL v (by simp) with ⟨hvacc, hvne⟩
        have hLstar : L.flatten ∈ KStar.kstar D.accepts :=
          Language.mem_kstar.mpr ⟨L, rfl, fun y hy ↦ (hL y (by simp [hy])).1⟩
        exact ⟨D.eval v, (hSspec _).mpr (Or.inl ⟨L.flatten, v, hflat.symm, hLstar, hvne, rfl⟩),
          hvacc⟩

/-- Every `M`-state DFA (`2 ≤ M`) has its Kleene star accepted by a `2^M`-state DFA with exactly
`2^(M - 1)` final states (`main.tex:623-624`, citing `[hjk18]` Proposition 8). -/
theorem hasDFAWithFinal_kstar {α : Type u} {L : Language α} {M : ℕ} (hM : 2 ≤ M)
    (h : HasDFA L M) : HasDFAWithFinal (KStar.kstar L) (2 ^ M) (2 ^ (M - 1)) := by
  classical
  rcases hasDFA_iff.mp h with ⟨σ, _, _, D, hcard, rfl⟩
  by_cases hacc0 : Fintype.card D.accept = 0
  · -- L = ∅, so L∗ = {[]}, accepted by a 2-state DFA (1 final, 1 non-final)
    have hL0 : D.accepts = 0 := by
      ext w
      simp only [Language.notMem_zero, iff_false]
      intro hw
      have hpos : 0 < Fintype.card D.accept := Fintype.card_pos_iff.mpr ⟨⟨D.eval w, hw⟩⟩
      omega
    have hstar : KStar.kstar D.accepts = 1 := by
      rw [hL0]
      ext w
      rw [Language.mem_kstar, Language.mem_one]
      constructor
      · rintro ⟨L, rfl, hL⟩
        cases L with
        | nil => rfl
        | cons x xs => exact absurd (hL x (List.mem_cons_self ..)) (Language.notMem_zero x)
      · rintro rfl; exact ⟨[], rfl, by simp⟩
    let D1 : DFA α Bool :=
      { step := fun _ _ ↦ false
        start := true
        accept := {true} }
    have hD1 : D1.accepts = 1 := by
      ext w
      cases w with
      | nil => simp [D1, DFA.mem_accepts, Language.mem_one]
      | cons a w =>
        have hfl : ∀ u : List α, D1.evalFrom false u = false := by
          intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
        simp [D1, DFA.mem_accepts, DFA.eval, hfl, Language.mem_one]
    rw [hstar, ← hD1]
    have h2M : 4 ≤ 2 ^ M := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
    have hhalf : 2 ≤ 2 ^ (M - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.pow_succ, Nat.mul_comm]
    have hD1fin : Nat.card D1.accept = 1 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card { b : Bool // b = true } = 1
      exact Fintype.card_subtype_eq true
    exact hasDFAWithFinal_of_le D1 (m := 2 ^ M) (f := 2 ^ (M - 1))
      (by omega) (by omega) (by omega) (by rw [Fintype.card_bool, hD1fin]; omega)
  · -- k = |D.accept| ≥ 1
    let k := Fintype.card D.accept
    have hk : 1 ≤ k := by omega
    by_cases h0acc : D.start ∈ D.accept
    · -- Start state is accepting: use { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }
      -- directly with start = {D.start} (no extra `none` needed!).
      let τ := { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }
      let D' : DFA α τ :=
        { step := fun S a ↦ by
            let S' := (fun q ↦ D.step q a) '' S.1
            let S'' := S' ∪ (if ∃ q ∈ S', q ∈ D.accept then {D.start} else ∅)
            refine ⟨S'', fun ⟨q, hq, hqacc⟩ ↦ ?_⟩
            rcases hq with hq' | hq0
            · right; simp [show ∃ r ∈ S', r ∈ D.accept from ⟨q, hq', hqacc⟩]
            · split_ifs at hq0 with hex
              · right; simp [hex]
              · simp at hq0
          start := ⟨{D.start}, fun _ ↦ rfl⟩
          accept := { S | ∃ q ∈ S.1, q ∈ D.accept } }
      have hD'acc : D'.accepts = KStar.kstar D.accepts := by
        rw [← starDFA_accepts D]
        ext w
        cases w with
        | nil =>
          simp only [DFA.mem_accepts, DFA.eval_nil]
          change (∃ q ∈ ({D.start} : Set σ), q ∈ D.accept) ↔ True
          simp [h0acc]
        | cons a w =>
          have hstep_eq : ∀ u : List α,
              (starDFA D).eval (a :: u) = some (D'.eval (a :: u)) := by
            intro u
            induction u using List.reverseRecOn with
            | nil =>
              change (starDFA D).step none a = some (D'.step D'.start a)
              simp only [starDFA, D', Option.some.injEq, Subtype.mk.injEq]
              ext q
              simp only [Set.mem_union]
              by_cases hex : ∃ r ∈ (fun q ↦ D.step q a) '' {D.start}, r ∈ D.accept <;>
                simp
            | append_singleton u b ih =>
              rw [show a :: (u ++ [b]) = (a :: u) ++ [b] by rfl,
                DFA.eval_append_singleton, DFA.eval_append_singleton, ih]
              simp only [starDFA, D', Option.some.injEq, Subtype.mk.injEq]
              ext q
              simp only [Set.mem_union]
              by_cases hex : ∃ r ∈ (fun q ↦ D.step q b) '' (D'.eval (a :: u)).1, r ∈ D.accept <;>
                simp
          rw [DFA.mem_accepts, DFA.mem_accepts, hstep_eq]
          rfl
      have hD'_fin : Nat.card D'.accept = 2 ^ (M - 1) := by
        rw [Nat.card_eq_fintype_card]
        let e : D'.accept ≃ Set { q : σ // q ≠ D.start } :=
          { toFun := fun S ↦ { q | q.1 ∈ S.1.1 }
            invFun := fun T ↦
              ⟨⟨insert D.start (Subtype.val '' T), fun _ ↦ Set.mem_insert _ _⟩,
                ⟨D.start, Set.mem_insert _ _, h0acc⟩⟩
            left_inv := fun ⟨⟨S, hS⟩, hacc⟩ ↦ by
              ext q
              simp only [Set.mem_insert_iff, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq,
                exists_and_right, exists_eq_right]
              by_cases hq : q = D.start
              · subst hq; simp [hS hacc]
              · simp [hq]
            right_inv := fun T ↦ by ext ⟨q, hq⟩; simp [hq] }
        rw [Fintype.card_congr e, Fintype.card_set, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, hcard]
      have hD'_nonfin : Fintype.card τ - Nat.card D'.accept ≤ 2 ^ (M - 1) := by
        have hnf : Fintype.card τ - Nat.card D'.accept =
            Fintype.card { S : τ // S ∉ D'.accept } := by
          rw [Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
        rw [hnf]
        let e : { S : τ // S ∉ D'.accept } ≃ Set { q : σ // q ∉ D.accept } :=
          { toFun := fun S ↦ { q | q.1 ∈ S.1.1 }
            invFun := fun T ↦
              ⟨⟨Subtype.val '' T, fun ⟨q, ⟨⟨_, hq⟩, _, rfl⟩, hacc⟩ ↦ absurd hacc hq⟩,
                fun ⟨q, ⟨⟨_, hq⟩, _, rfl⟩, hacc⟩ ↦ absurd hacc hq⟩
            left_inv := fun ⟨⟨S, hS⟩, hnacc⟩ ↦ by
              ext q
              simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                exists_eq_right]
              constructor
              · rintro ⟨_, hqS⟩; exact hqS
              · intro hqS
                exact ⟨fun hqacc ↦ hnacc ⟨q, hqS, hqacc⟩, hqS⟩
            right_inv := fun T ↦ by ext ⟨q, hq⟩; simp [hq] }
        rw [Fintype.card_congr e, Fintype.card_set, Fintype.card_subtype_compl, hcard]
        have hk' : 1 ≤ Fintype.card { x : σ // x ∈ D.accept } := hk
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.pow_succ, Nat.mul_comm]
      rw [← hD'acc]
      exact hasDFAWithFinal_of_le D' (m := 2 ^ M) (f := 2 ^ (M - 1))
        (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) (by omega)
    · let C := starDFA D
      let τ := { S : Set σ // (∃ q ∈ S, q ∈ D.accept) → D.start ∈ S }
      have hC_fin : Nat.card C.accept ≤ 2 ^ (M - 1) := by
        rw [Nat.card_eq_fintype_card]
        let emb : C.accept → { S : Set σ // D.start ∈ S } := fun x ↦ match x with
          | ⟨none, _⟩ => ⟨{D.start}, rfl⟩
          | ⟨some S, hacc⟩ => ⟨S.1, S.2 hacc⟩
        have hinj : Function.Injective emb := by
          intro x y hxy
          rcases x with ⟨x | Sx, hx⟩ <;> rcases y with ⟨y | Sy, hy⟩
          · rfl
          · exfalso
            have hEq : ({D.start} : Set σ) = Sy.1 :=
              congrArg (fun z : { S : Set σ // D.start ∈ S } ↦ z.1) hxy
            rcases hy with ⟨q, hq, hqacc⟩
            rw [← hEq, Set.mem_singleton_iff] at hq
            exact h0acc (hq ▸ hqacc)
          · exfalso
            have hEq : Sx.1 = {D.start} :=
              congrArg (fun z : { S : Set σ // D.start ∈ S } ↦ z.1) hxy
            rcases hx with ⟨q, hq, hqacc⟩
            rw [hEq, Set.mem_singleton_iff] at hq
            exact h0acc (hq ▸ hqacc)
          · have hEq : Sx.1 = Sy.1 :=
              congrArg (fun z : { S : Set σ // D.start ∈ S } ↦ z.1) hxy
            apply Subtype.ext
            change some Sx = some Sy
            congr 1
            exact Subtype.ext hEq
        have hle := Fintype.card_le_of_injective emb hinj
        have hcard_start : Fintype.card { S : Set σ // D.start ∈ S } = 2 ^ (M - 1) := by
          let e : { S : Set σ // D.start ∈ S } ≃ Set { q : σ // q ≠ D.start } :=
            { toFun := fun S ↦ { q | q.1 ∈ S.1 }
              invFun := fun T ↦ ⟨insert D.start (Subtype.val '' T), Set.mem_insert _ _⟩
              left_inv := fun ⟨S, hS⟩ ↦ by
                ext q
                simp only [Set.mem_insert_iff, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq,
                  exists_and_right, exists_eq_right]
                by_cases hq : q = D.start
                · subst hq; simp [hS]
                · simp [hq]
              right_inv := fun T ↦ by ext ⟨q, hq⟩; simp [hq] }
          rw [Fintype.card_congr e, Fintype.card_set, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq, hcard]
        omega
      have hC_nonfin : Fintype.card (Option τ) - Nat.card C.accept ≤ 2 ^ (M - 1) := by
        have hnf : Fintype.card (Option τ) - Nat.card C.accept =
            Fintype.card { x : Option τ // x ∉ C.accept } := by
          rw [Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
        rw [hnf]
        let e : { x : Option τ // x ∉ C.accept } ≃ Set { q : σ // q ∉ D.accept } :=
          { toFun := fun x ↦ match x with
              | ⟨none, h⟩ => absurd trivial h
              | ⟨some S, _⟩ => { q | q.1 ∈ S.1 }
            invFun := fun T ↦
              ⟨some ⟨Subtype.val '' T, fun ⟨q, ⟨⟨_, hq⟩, _, rfl⟩, hacc⟩ ↦ absurd hacc hq⟩,
                fun ⟨q, ⟨⟨_, hq⟩, _, rfl⟩, hacc⟩ ↦ absurd hacc hq⟩
            left_inv := fun x ↦ by
              rcases x with ⟨_ | ⟨S, hS⟩, hnacc⟩
              · exact absurd trivial hnacc
              · apply Subtype.ext
                change some (⟨Subtype.val '' { q : { q : σ // q ∉ D.accept } | q.1 ∈ S }, _⟩ : τ) =
                  some ⟨S, hS⟩
                congr 1; apply Subtype.ext; ext q
                simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                  exists_eq_right]
                exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hacc ↦ hnacc ⟨q, h, hacc⟩, h⟩⟩
            right_inv := fun T ↦ by ext ⟨q, hq⟩; simp [hq] }
        rw [Fintype.card_congr e, Fintype.card_set, Fintype.card_subtype_compl, hcard]
        have hk' : 1 ≤ Fintype.card { x : σ // x ∈ D.accept } := hk
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.pow_succ, Nat.mul_comm]
      rw [← starDFA_accepts D]
      exact hasDFAWithFinal_of_le C (m := 2 ^ M) (f := 2 ^ (M - 1))
        (Nat.one_le_pow _ _ (by omega)) (by omega) hC_fin
        (by change Fintype.card (Option τ) - Nat.card C.accept ≤ 2 ^ M - 2 ^ (M - 1); omega)

/-- **Theorem 12 (upper bound)** (`main.tex:612-626`): if `L` is accepted by an `n`-state BFA,
then `L∗` is accepted by a `2^n`-state AFA. -/
theorem thm_star_bfa_to_afa_upper {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasAFA (KStar.kstar L) (2 ^ n) := by
  have hn : 1 ≤ n := h.pos
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hrev_kstar : (KStar.kstar L).reverse = KStar.kstar L.reverse := by
    ext w
    simp only [Language.mem_reverse, Language.mem_kstar]
    constructor
    · rintro ⟨L', hflat, hL'⟩
      refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
      · rw [List.map_reverse, ← List.reverse_flatten, ← hflat, List.reverse_reverse]
      · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        rw [List.reverse_reverse]
        exact hL' z (List.mem_reverse.mp hz)
    · rintro ⟨L', hflat, hL'⟩
      refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
      · rw [List.map_reverse, ← List.reverse_flatten, ← hflat]
      · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact hL' z (List.mem_reverse.mp hz)
  have hdfa := hasDFAWithFinal_kstar h2n (co_bfa_to_dfa h)
  rw [← hrev_kstar] at hdfa
  simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hdfa

/-- **Reversal on BFAs and AFAs (upper bound)** (`main.tex:666-668`): if `L` is accepted by an
`n`-state BFA, then `L^R` is accepted by a `2^n`-state DFA, hence a `2^n`-state AFA. -/
theorem thm_reversal_bfa_to_afa_upper {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasAFA L.reverse (2 ^ n) :=
  (co_bfa_to_dfa h).hasAFA

/-! ### Boolean Operations Upper Bounds & Theorem 14 `(1, 1)` Boundary (`main.tex:708-748`) -/

/-- Combine two BFAs `A` (`m` states) and `B` (`n` states) via any binary Boolean operation `op`
on their initial functions, yielding an `(m + n)`-state BFA accepting
`{ w | op (w ∈ A.accepts) (w ∈ B.accepts) }` (`main.tex:717-719, 742-748`). -/
def boolOpBFA {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) : BFA α (σ₁ ⊕ σ₂) where
  step q a u := match q with
    | Sum.inl p => A.step p a (fun p' ↦ u (Sum.inl p'))
    | Sum.inr r => B.step r a (fun r' ↦ u (Sum.inr r'))
  start u := op (A.start (fun p ↦ u (Sum.inl p))) (B.start (fun r ↦ u (Sum.inr r)))
  accept := Sum.inl '' A.accept ∪ Sum.inr '' B.accept

private theorem boolOpBFA_evalBool_left {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) (g : (σ₁ → Bool) → Bool)
    (w : List α) (u : σ₁ ⊕ σ₂ → Bool) :
    (boolOpBFA op A B).evalBool (fun v ↦ g (fun p ↦ v (Sum.inl p))) w u =
      A.evalBool g w (fun p ↦ u (Sum.inl p)) := by
  induction w using List.reverseRecOn generalizing u with
  | nil => rw [BFA.evalBool_nil, BFA.evalBool_nil]
  | append_singleton w a ih =>
    rw [BFA.evalBool_append_singleton, BFA.stepBool_apply, ih, BFA.evalBool_append_singleton,
      BFA.stepBool_apply]
    rfl

private theorem boolOpBFA_evalBool_right {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) (g : (σ₂ → Bool) → Bool)
    (w : List α) (u : σ₁ ⊕ σ₂ → Bool) :
    (boolOpBFA op A B).evalBool (fun v ↦ g (fun r ↦ v (Sum.inr r))) w u =
      B.evalBool g w (fun r ↦ u (Sum.inr r)) := by
  induction w using List.reverseRecOn generalizing u with
  | nil => rw [BFA.evalBool_nil, BFA.evalBool_nil]
  | append_singleton w a ih =>
    rw [BFA.evalBool_append_singleton, BFA.stepBool_apply, ih, BFA.evalBool_append_singleton,
      BFA.stepBool_apply]
    rfl

private theorem boolOpBFA_finalVec_left {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) :
    (fun p ↦ (boolOpBFA op A B).finalVec (Sum.inl p)) = A.finalVec := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [BFA.finalVec_eq_true, BFA.finalVec_eq_true]
  change Sum.inl p ∈ (boolOpBFA op A B).accept ↔ p ∈ A.accept
  simp [boolOpBFA]

private theorem boolOpBFA_finalVec_right {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) :
    (fun r ↦ (boolOpBFA op A B).finalVec (Sum.inr r)) = B.finalVec := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [BFA.finalVec_eq_true, BFA.finalVec_eq_true]
  change Sum.inr r ∈ (boolOpBFA op A B).accept ↔ r ∈ B.accept
  simp [boolOpBFA]

theorem boolOpBFA_mem_accepts {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (op : Bool → Bool → Bool) (A : BFA α σ₁) (B : BFA α σ₂) (w : List α) :
    w ∈ (boolOpBFA op A B).accepts ↔
      op (A.eval w A.finalVec) (B.eval w B.finalVec) = true := by
  rw [BFA.mem_accepts, BFA.eval_eq_evalBool]
  change (boolOpBFA op A B).evalBool
    (fun v ↦ op (A.start (fun p ↦ v (Sum.inl p))) (B.start (fun r ↦ v (Sum.inr r))))
    w (boolOpBFA op A B).finalVec = true ↔ _
  rw [BFA.evalBool_comp₂, boolOpBFA_evalBool_left, boolOpBFA_evalBool_right,
    boolOpBFA_finalVec_left, boolOpBFA_finalVec_right, BFA.eval_eq_evalBool, BFA.eval_eq_evalBool]

/-- Union on BFAs (upper bound `m + n`, `main.tex:717-719, 748`). -/
theorem thm_union_bfa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasBFA K m) (hL : HasBFA L n) : HasBFA (K + L) (m + n) := by
  rcases hasBFA_iff.mp hK with ⟨σ₁, _, _, A, h₁, rfl⟩
  rcases hasBFA_iff.mp hL with ⟨σ₂, _, _, B, h₂, rfl⟩
  refine hasBFA_iff.mpr ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance, boolOpBFA (· || ·) A B,
    by rw [Fintype.card_sum, h₁, h₂], ?_⟩
  ext w
  rw [boolOpBFA_mem_accepts, Bool.or_eq_true, Language.mem_add, BFA.mem_accepts, BFA.mem_accepts]

/-- **Theorem 14 (upper bound)** (`main.tex:708-720`): if `K` is accepted by an `m`-state AFA and
`L` by an `n`-state AFA, then `K + L` is accepted by an `(m + n + 1)`-state AFA. -/
theorem thm_union_afa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasAFA K m) (hL : HasAFA L n) : HasAFA (K + L) (m + n + 1) :=
  hasAFA_succ_of_hasBFA (thm_union_bfa_upper hK.hasBFA hL.hasBFA)

/-- Intersection on BFAs (upper bound `m + n`, `main.tex:742-748`). -/
theorem thm_inter_bfa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasBFA K m) (hL : HasBFA L n) : HasBFA (K ⊓ L) (m + n) := by
  rcases hasBFA_iff.mp hK with ⟨σ₁, _, _, A, h₁, rfl⟩
  rcases hasBFA_iff.mp hL with ⟨σ₂, _, _, B, h₂, rfl⟩
  refine hasBFA_iff.mpr ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance, boolOpBFA (· && ·) A B,
    by rw [Fintype.card_sum, h₁, h₂], ?_⟩
  ext w
  rw [boolOpBFA_mem_accepts, Bool.and_eq_true]
  change _ ↔ w ∈ A.accepts ∧ w ∈ B.accepts
  rw [BFA.mem_accepts, BFA.mem_accepts]

/-- Intersection on AFAs (upper bound `m + n + 1`, `main.tex:742-743`). -/
theorem thm_inter_afa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasAFA K m) (hL : HasAFA L n) : HasAFA (K ⊓ L) (m + n + 1) :=
  hasAFA_succ_of_hasBFA (thm_inter_bfa_upper hK.hasBFA hL.hasBFA)

/-- Difference on BFAs (upper bound `m + n`, `main.tex:743, 748`). -/
theorem thm_sdiff_bfa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasBFA K m) (hL : HasBFA L n) : HasBFA (K - L) (m + n) := by
  rcases hasBFA_iff.mp hK with ⟨σ₁, _, _, A, h₁, rfl⟩
  rcases hasBFA_iff.mp hL with ⟨σ₂, _, _, B, h₂, rfl⟩
  refine hasBFA_iff.mpr ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance,
    boolOpBFA (fun x y ↦ x && !y) A B, by rw [Fintype.card_sum, h₁, h₂], ?_⟩
  ext w
  rw [boolOpBFA_mem_accepts, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Language.mem_sub, BFA.mem_accepts, BFA.mem_accepts]

/-- Difference on AFAs (upper bound `m + n + 1`, `main.tex:743`). -/
theorem thm_sdiff_afa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasAFA K m) (hL : HasAFA L n) : HasAFA (K - L) (m + n + 1) :=
  hasAFA_succ_of_hasBFA (thm_sdiff_bfa_upper hK.hasBFA hL.hasBFA)

/-- Symmetric difference on BFAs (upper bound `m + n`, `main.tex:744-748`). -/
theorem thm_symmDiff_bfa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasBFA K m) (hL : HasBFA L n) : HasBFA (symmDiff K L) (m + n) := by
  rcases hasBFA_iff.mp hK with ⟨σ₁, _, _, A, h₁, rfl⟩
  rcases hasBFA_iff.mp hL with ⟨σ₂, _, _, B, h₂, rfl⟩
  refine hasBFA_iff.mpr ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance, boolOpBFA xor A B,
    by rw [Fintype.card_sum, h₁, h₂], ?_⟩
  ext w
  rw [boolOpBFA_mem_accepts]
  change _ ↔ (w ∈ A.accepts ∧ w ∉ B.accepts) ∨ (w ∈ B.accepts ∧ w ∉ A.accepts)
  rw [BFA.mem_accepts, BFA.mem_accepts]
  cases A.eval w A.finalVec <;> cases B.eval w B.finalVec <;> simp

/-- Symmetric difference on AFAs (upper bound `m + n`, `main.tex:744-747`): the product DFA for
`K^R ∆ L^R` of two half-final DFAs has half of its states final! -/
theorem thm_symmDiff_afa_upper {α : Type u} {K L : Language α} {m n : ℕ}
    (hK : HasAFA K m) (hL : HasAFA L n) : HasAFA (symmDiff K L) (m + n) := by
  classical
  have hm : 1 ≤ m := hK.pos
  have hn : 1 ≤ n := hL.pos
  rcases hasDFAWithFinal_iff.mp (co_afa_to_dfa hK) with ⟨σ₁, _, _, D₁, hcard₁, hfin₁, hacc₁⟩
  rcases hasDFAWithFinal_iff.mp (co_afa_to_dfa hL) with ⟨σ₂, _, _, D₂, hcard₂, hfin₂, hacc₂⟩
  let P : DFA α (σ₁ × σ₂) :=
    { step := fun p a ↦ (D₁.step p.1 a, D₂.step p.2 a)
      start := (D₁.start, D₂.start)
      accept := { p | (p.1 ∈ D₁.accept) ≠ (p.2 ∈ D₂.accept) } }
  have heval : ∀ (w : List α), P.eval w = (D₁.eval w, D₂.eval w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, DFA.eval_append_singleton]
      change (D₁.step (P.eval w).1 a, D₂.step (P.eval w).2 a) = _
      rw [ih]
  have hPacc : P.accepts = (symmDiff K L).reverse := by
    ext w
    rw [DFA.mem_accepts, heval, Language.mem_reverse]
    change (D₁.eval w ∈ D₁.accept) ≠ (D₂.eval w ∈ D₂.accept) ↔
      (w.reverse ∈ K ∧ w.reverse ∉ L) ∨ (w.reverse ∈ L ∧ w.reverse ∉ K)
    have h1 : D₁.eval w ∈ D₁.accept ↔ w.reverse ∈ K := by
      have : w ∈ D₁.accepts ↔ w ∈ K.reverse := by rw [hacc₁]
      simpa only [DFA.mem_accepts, Language.mem_reverse] using this
    have h2 : D₂.eval w ∈ D₂.accept ↔ w.reverse ∈ L := by
      have : w ∈ D₂.accepts ↔ w ∈ L.reverse := by rw [hacc₂]
      simpa only [DFA.mem_accepts, Language.mem_reverse] using this
    rw [h1, h2]
    by_cases hK' : w.reverse ∈ K <;> by_cases hL' : w.reverse ∈ L <;> simp [hK', hL']
  have hPcard : Fintype.card (σ₁ × σ₂) = 2 ^ (m + n) := by
    rw [Fintype.card_prod, hcard₁, hcard₂, Nat.pow_add]
  have hPfin : Nat.card P.accept = 2 ^ (m + n - 1) := by
    rw [Nat.card_eq_fintype_card]
    let e : P.accept ≃
        (D₁.accept × { s : σ₂ // s ∉ D₂.accept }) ⊕
        ({ s : σ₁ // s ∉ D₁.accept } × D₂.accept) :=
      { toFun := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦
          if h1 : p₁ ∈ D₁.accept then
            Sum.inl (⟨p₁, h1⟩, ⟨p₂, fun h2 ↦ hp (by simp [h1, h2])⟩)
          else
            Sum.inr (⟨p₁, h1⟩, ⟨p₂, by
              by_contra h2; exact hp (by simp [h1, h2])⟩)
        invFun := fun x ↦ match x with
          | Sum.inl (⟨p₁, h1⟩, ⟨p₂, h2⟩) => ⟨(p₁, p₂), by
              change (p₁ ∈ D₁.accept) ≠ (p₂ ∈ D₂.accept); simp [h1, h2]⟩
          | Sum.inr (⟨p₁, h1⟩, ⟨p₂, h2⟩) => ⟨(p₁, p₂), by
              change (p₁ ∈ D₁.accept) ≠ (p₂ ∈ D₂.accept); simp [h1, h2]⟩
        left_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ by by_cases h1 : p₁ ∈ D₁.accept <;> simp [h1]
        right_inv := fun x ↦ by
          rcases x with (⟨⟨p₁, h1⟩, ⟨p₂, h2⟩⟩ | ⟨⟨p₁, h1⟩, ⟨p₂, h2⟩⟩) <;> simp [h1] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard₁, hcard₂]
    have hf1 : Fintype.card D₁.accept = 2 ^ (m - 1) := by rwa [← Nat.card_eq_fintype_card]
    have hf2 : Fintype.card D₂.accept = 2 ^ (n - 1) := by rwa [← Nat.card_eq_fintype_card]
    rw [hf1, hf2]
    have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
    have h3 : 2 ^ (m + n - 1) = 2 * (2 ^ (m - 1) * 2 ^ (n - 1)) := by
      rw [show m + n - 1 = (m - 1) + (n - 1) + 1 by omega, Nat.pow_succ, Nat.pow_add]
      ring
    rw [h1, h2, h3, show 2 * 2 ^ (n - 1) - 2 ^ (n - 1) = 2 ^ (n - 1) by omega,
      show 2 * 2 ^ (m - 1) - 2 ^ (m - 1) = 2 ^ (m - 1) by omega]
    ring
  have hdfa : HasDFAWithFinal (symmDiff K L).reverse (2 ^ (m + n)) (2 ^ (m + n - 1)) :=
    hasDFAWithFinal_iff.mpr ⟨σ₁ × σ₂, inferInstance, inferInstance, P, hPcard, hPfin, hPacc⟩
  simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hdfa

/-- Every `2`-state unary DFA decides membership solely from whether `w = []` and the parity of
`w.length`. -/
private theorem unary_two_state_dfa_pattern {α : Type u} [Fintype α] (hα : Fintype.card α = 1)
    {σ : Type v} [Fintype σ] (D : DFA α σ) (hσ : Fintype.card σ = 2) :
    ∃ (b₀ b₁ b₂ : Bool), ∀ w : List α,
      (w ∈ D.accepts) ↔
        (if w.length = 0 then b₀ else if w.length % 2 = 1 then b₁ else b₂) = true := by
  classical
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hα)
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a : α := Classical.arbitrary α
  have hrep : ∀ w : List α, w = List.replicate w.length a := by
    intro w
    induction w with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons, List.replicate_succ, Subsingleton.elim x a, ← ih]
  have hex : ∃ q₁ : σ, q₁ ≠ D.start := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card σ ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y ↦ (hall x).trans (hall y).symm
    omega
  rcases hex with ⟨q₁, hq₁⟩
  have htwo : ∀ q : σ, q = D.start ∨ q = q₁ := by
    intro q
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun i : Fin 3 ↦
        match i with
        | ⟨0, _⟩ => D.start
        | ⟨1, _⟩ => q₁
        | ⟨2, _⟩ => q) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hq₁.symm, h.2.symm]
    have h3 : 3 ≤ Fintype.card σ := by
      simpa using Fintype.card_le_of_injective _ hinj
    omega
  let f : σ → σ := fun q ↦ D.step q a
  have heval_rep : ∀ k : ℕ, D.eval (List.replicate k a) = f^[k] D.start := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', DFA.eval_append_singleton, ih, Function.iterate_succ_apply']
  rcases htwo (f D.start) with h0 | h0
  · refine ⟨decide (D.start ∈ D.accept), decide (D.start ∈ D.accept),
      decide (D.start ∈ D.accept), fun w ↦ ?_⟩
    have hfix : ∀ k, f^[k] D.start = D.start := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, h0]
    rw [hrep w, DFA.mem_accepts, heval_rep, hfix]
    split_ifs <;> simp
  · rcases htwo (f q₁) with h1 | h1
    · refine ⟨decide (D.start ∈ D.accept), decide (q₁ ∈ D.accept),
        decide (D.start ∈ D.accept), fun w ↦ ?_⟩
      have hswap : ∀ k, f^[k] D.start = if k % 2 = 0 then D.start else q₁ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            simp [hk, hk1, h0]
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp [hk, hk1, h1]
      rw [hrep w, DFA.mem_accepts, heval_rep, hswap]
      by_cases hlen : w.length = 0
      · simp [hlen]
      · by_cases hpar : w.length % 2 = 1
        · simp [hlen, hpar]
        · have heq0 : w.length % 2 = 0 := by omega
          simp [hlen, heq0]
    · refine ⟨decide (D.start ∈ D.accept), decide (q₁ ∈ D.accept),
        decide (q₁ ∈ D.accept), fun w ↦ ?_⟩
      have hstay : ∀ k, f^[k] D.start = if k = 0 then D.start else q₁ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          cases k with
          | zero => simp [h0]
          | succ k => simp [h1]
      rw [hrep w, DFA.mem_accepts, heval_rep, hstay]
      by_cases hlen : w.length = 0
      · simp [hlen]
      · by_cases hpar : w.length % 2 = 1 <;> simp [hlen, hpar]

/-- **Formalization Note (Theorem 14, unary `m = n = 1` boundary)** (`main.tex:708-714`): over a
unary alphabet (`Fintype.card α = 1`), the union `K + L` of any two `1`-state AFA (in fact, even
`1`-state BFA) languages is accepted by a `2`-state AFA (`< 1 + 1 + 1 = 3`). Thus on a unary
alphabet, tightness of `m + n + 1` requires `2 ≤ m ∨ 2 ≤ n` (whereas over a binary alphabet
`|Σ| ≥ 2`, tightness holds for all `m, n ≥ 1`). -/
theorem thm_union_afa_one_one_unary_bound {α : Type u} [Fintype α] (hα : Fintype.card α = 1)
    {K L : Language α} (hK : HasAFA K 1) (hL : HasAFA L 1) :
    HasAFA (K + L) 2 := by
  classical
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hα)
  have hrev_eq : ∀ (M : Language α), M.reverse = M := by
    intro M
    ext w
    rw [Language.mem_reverse]
    have hw : w.reverse = w := List.ext_getElem (by simp) fun i _ _ ↦ Subsingleton.elim _ _
    rw [hw]
  rcases hasDFA_iff.mp (co_bfa_to_dfa hK.hasBFA) with ⟨σ₁, _, _, D₁, hcard₁, hacc₁⟩
  rcases hasDFA_iff.mp (co_bfa_to_dfa hL.hasBFA) with ⟨σ₂, _, _, D₂, hcard₂, hacc₂⟩
  rw [hrev_eq] at hacc₁ hacc₂
  rcases unary_two_state_dfa_pattern hα D₁ (by simpa using hcard₁) with ⟨a₀, a₁, a₂, hpat₁⟩
  rcases unary_two_state_dfa_pattern hα D₂ (by simpa using hcard₂) with ⟨b₀, b₁, b₂, hpat₂⟩
  let c₀ := a₀ || b₀
  let c₁ := a₁ || b₁
  let c₂ := a₂ || b₂
  have hpatU : ∀ w : List α, (w ∈ K + L) ↔
      (if w.length = 0 then c₀ else if w.length % 2 = 1 then c₁ else c₂) = true := by
    intro w
    rw [Language.mem_add, ← hacc₁, ← hacc₂, hpat₁ w, hpat₂ w]
    split_ifs <;> simp [c₀, c₁, c₂]
  have hdfa4 : HasDFAWithFinal (K + L) 4 2 := by
    by_cases hallT : c₀ = true ∧ c₁ = true ∧ c₂ = true
    · rcases hallT with ⟨h0, h1, h2⟩
      let D : DFA α Unit := { step := fun _ _ ↦ (), start := (), accept := Set.univ }
      have hacc : D.accepts = K + L := by
        ext w; rw [hpatU w, DFA.mem_accepts]; simp [D, h0, h1, h2]
      have hfin : Nat.card D.accept = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.Set.univ Unit) |>.trans Fintype.card_unit
      rw [← hacc]
      exact hasDFAWithFinal_of_le D (m := 4) (f := 2) (by omega) (by omega) (by omega)
        (by rw [Fintype.card_unit, hfin]; omega)
    · by_cases hallF : c₀ = false ∧ c₁ = false ∧ c₂ = false
      · rcases hallF with ⟨h0, h1, h2⟩
        let D : DFA α Unit := { step := fun _ _ ↦ (), start := (), accept := ∅ }
        have hacc : D.accepts = K + L := by
          ext w; rw [hpatU w, DFA.mem_accepts]; simp [D, h0, h1, h2]
        have hfin : Nat.card D.accept = 0 := by
          rw [Nat.card_eq_fintype_card]; simp [D]
        rw [← hacc]
        exact hasDFAWithFinal_of_le D (m := 4) (f := 2) (by omega) (by omega) (by omega)
          (by rw [Fintype.card_unit, hfin]; omega)
      · let D : DFA α (Fin 3) :=
          { step := fun q _ ↦ match q with
              | ⟨0, _⟩ => ⟨1, by omega⟩
              | ⟨1, _⟩ => ⟨2, by omega⟩
              | ⟨2, _⟩ => ⟨1, by omega⟩
            start := ⟨0, by omega⟩
            accept := { q | match q with
              | ⟨0, _⟩ => c₀ = true
              | ⟨1, _⟩ => c₁ = true
              | ⟨2, _⟩ => c₂ = true } }
        have heval : ∀ w : List α, D.eval w =
            if w.length = 0 then ⟨0, by omega⟩
            else if w.length % 2 = 1 then ⟨1, by omega⟩
            else ⟨2, by omega⟩ := by
          intro w
          induction w using List.reverseRecOn with
          | nil => rfl
          | append_singleton w x ih =>
            rw [DFA.eval_append_singleton, ih, List.length_append, List.length_singleton]
            by_cases h0 : w.length = 0
            · simp [h0, D]
            · by_cases h1 : w.length % 2 = 1
              · have h1' : (w.length + 1) % 2 ≠ 1 := by omega
                simp [h0, h1, h1', D]
              · have h1' : (w.length + 1) % 2 = 1 := by omega
                simp [h0, h1, h1', D]
        have hacc : D.accepts = K + L := by
          ext w
          rw [DFA.mem_accepts, heval, hpatU]
          by_cases h0 : w.length = 0
          · simp [h0, D]
          · by_cases h1 : w.length % 2 = 1 <;> simp [h0, h1, D]
        have hfin_ge : 1 ≤ Nat.card D.accept := by
          have hex : ∃ q : Fin 3, q ∈ D.accept := by
            cases hc0 : c₀ <;> cases hc1 : c₁ <;> cases hc2 : c₂
            · exact absurd ⟨hc0, hc1, hc2⟩ hallF
            · exact ⟨⟨2, by omega⟩, by simp [D, hc2]⟩
            · exact ⟨⟨1, by omega⟩, by simp [D, hc1]⟩
            · exact ⟨⟨1, by omega⟩, by simp [D, hc1]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨⟨hex.choose, hex.choose_spec⟩⟩
        have hfin_le : Nat.card D.accept ≤ 2 := by
          have hex : ∃ q : Fin 3, q ∉ D.accept := by
            cases hc0 : c₀ <;> cases hc1 : c₁ <;> cases hc2 : c₂
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨0, by omega⟩, by simp [D, hc0]⟩
            · exact ⟨⟨1, by omega⟩, by simp [D, hc1]⟩
            · exact ⟨⟨1, by omega⟩, by simp [D, hc1]⟩
            · exact ⟨⟨2, by omega⟩, by simp [D, hc2]⟩
            · exact absurd ⟨hc0, hc1, hc2⟩ hallT
          rw [Nat.card_eq_fintype_card]
          have hcomp : 1 ≤ Fintype.card { q : Fin 3 // q ∉ D.accept } :=
            Fintype.card_pos_iff.mpr ⟨⟨hex.choose, hex.choose_spec⟩⟩
          have hsum := Fintype.card_subtype_compl (p := (· ∈ D.accept))
          have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
          have heq : Fintype.card D.accept = Fintype.card { q : Fin 3 // q ∈ D.accept } := rfl
          omega
        rw [← hacc]
        exact hasDFAWithFinal_of_le D (m := 4) (f := 2) (by omega) (by omega) hfin_le
          (by rw [Fintype.card_fin]; omega)
  have hrev4 : HasDFAWithFinal (K + L).reverse (2 ^ 2) (2 ^ (2 - 1)) := by
    rw [hrev_eq]
    exact hdfa4
  simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hrev4

end Papers.arxiv_2309_02748
