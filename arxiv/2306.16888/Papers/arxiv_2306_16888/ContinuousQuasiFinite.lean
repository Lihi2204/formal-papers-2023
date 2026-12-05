module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_16888.TraceQuotient

import Mathlib.Analysis.Real.Cardinality

/-!
# Continuous Quasi-Finite Representations and Topological Posets (`arXiv:2306.16888v1`)

This module formalizes the topological representability theorems, converse-failure sharpness
witness, and continuous multi-utility corollaries of Section 5 of Asier Estevan Muguerza,
*A new approach on distributed systems: orderings and representability* (`arXiv:2306.16888v1`),
proved under standard Lean axioms:

1. **Continuous causal representations under open trace classes**: if every process chain $X_i$ is
   continuously representable (`IsContinuousStrictRel` and `RepresentsTotalPreorder`) and every
   trace equivalence class $\{y \in X_i \mid y \mathrel{\mathcal{I}_i} x\}$ is open in $X_i$, then
   the distributed system $(X, P)$ admits a nonempty finite continuous causal representation
   (`exists_isContCausalProcessRep_of_isOpen_processTraceEquiv`).
2. **Non-converse sharpness witness**: on two Euclidean $[0, 1]$ chains with a single message
   $(1/2 \in X_0) \to (0 \in X_1)$, the distributed system satisfies `IsProcessComm`, `IsLineComm`,
   `IsCausalMessageFamily`, and Debreu continuity and representability of each chain, and admits an
   explicit countable continuous causal (and strict causal) representation while the trace class
   $[0, 1/2] \subseteq [0, 1]$ of $1/2 \in X_0$ fails to be open
   (`exists_isContCausalProcessRep_not_isOpen_processTraceEquiv`).
3. **Continuous finite Richter--Peleg multi-utilities on topological quasi-finite posets**:
   open-embedding and open-chain formulations producing continuous finite Richter--Peleg
   multi-utilities (`exists_continuous_isRichterPelegMultiUtility_of_isOpenEmbedding`,
   `exists_continuous_isRichterPelegMultiUtility_of_open_chains`), together with an uncountable
   non-linear Euclidean subspace witness (`ClopenTwoChainPoset`,
   `not_countable_clopenTwoChainPoset`, `not_total_clopenTwoChainPoset`,
   `exists_continuous_isRichterPelegMultiUtility_clopenTwoChain`).

## Main declarations

- `Papers.arxiv_2306_16888.exists_isContCausalProcessRep_of_isOpen_processTraceEquiv`,
  `Papers.arxiv_2306_16888.exists_isContCausalProcessRep_not_isOpen_processTraceEquiv`.
- `Papers.arxiv_2306_16888.exists_continuous_isRichterPelegMultiUtility_of_isOpenEmbedding`,
  `Papers.arxiv_2306_16888.exists_continuous_isRichterPelegMultiUtility_of_open_chains`.
- `Papers.arxiv_2306_16888.clopenFourIntervals`,
  `Papers.arxiv_2306_16888.ClopenTwoChainPoset`,
  `Papers.arxiv_2306_16888.not_countable_clopenTwoChainPoset`,
  `Papers.arxiv_2306_16888.not_total_clopenTwoChainPoset`,
  `Papers.arxiv_2306_16888.exists_continuous_isRichterPelegMultiUtility_clopenTwoChain`.

## Source correspondence

Makes explicit the topological theorems, sharpness remark, and corollaries of Section 5
(`\label{snf}`, lines 1787--1826) of `arxiv.tex`
(`arXiv:2306.16888v1`):
- Theorem 26 (`\label{Tdscont}`, lines 1791--1803):
  `exists_isContCausalProcessRep_of_isOpen_processTraceEquiv`.
- Remark following Theorem 26 (non-converse of Theorem 26, lines 1806--1810):
  `exists_isContCausalProcessRep_not_isOpen_processTraceEquiv`.
- Corollary 27 (lines 1816--1826):
  `exists_continuous_isRichterPelegMultiUtility_of_isOpenEmbedding`,
  `exists_continuous_isRichterPelegMultiUtility_of_open_chains`, `ClopenTwoChainPoset`,
  `not_countable_clopenTwoChainPoset`, `not_total_clopenTwoChainPoset`,
  `exists_continuous_isRichterPelegMultiUtility_clopenTwoChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section ContinuousQuasiFinite

private lemma continuous_quotient_comp {n : ℕ} {X : Fin n → Type*} [∀ i, LinearOrder (X i)]
    [∀ i, TopologicalSpace (X i)] {P : ∀ i j : Fin n, X i → X j → Prop}
    (f : CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ) (i : Fin n)
    (hopen : ∀ x : X i, IsOpen {y : X i | processTraceEquiv P i y x}) :
    Continuous (fun x : X i ↦ f (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
      ⟨i, mkProcessTraceQuotient P i x⟩)) := by
  rw [continuous_def]; intro U _; rw [isOpen_iff_forall_mem_open]; intro x hx
  refine ⟨{y : X i | processTraceEquiv P i y x}, fun y hy ↦ ?_, hopen x,
    processTraceEquiv_refl P i x⟩
  have hmk : mkProcessTraceQuotient P i y = mkProcessTraceQuotient P i x :=
    mkProcessTraceQuotient_eq_iff.mpr hy
  change f _ ∈ U; rwa [hmk]

private lemma exists_cont_quasiFinite_pieces {n : ℕ} (X : Fin n → Type*) [∀ i, LinearOrder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : Fin n, X i → X j → Prop) (hP : IsProcessComm P)
    [Std.Irrefl (causalPrecedence X P)]
    (hcont : ∀ i : Fin n, IsContinuousStrictRel (· < · : X i → X i → Prop) ∧
      ∃ u : X i → ℝ, RepresentsTotalPreorder (· ≤ ·) u)
    (hopen : ∀ (i : Fin n) (x : X i), IsOpen {y : X i | processTraceEquiv P i y x}) :
    ∃ (k : ℕ) (_ : 0 < k)
      (u : Fin k → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ)
      (w : ∀ i : Fin n, X i → ℝ),
      IsBijectiveRichterPelegMultiUtility (Set.range u) ∧
      (∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) ∧
      (∀ (l : Fin k) (i : Fin n), Continuous (quasiFiniteUtility P u w l i)) := by
  have hw_ex : ∀ i : Fin n, ∃ w : X i → ℝ,
      Continuous w ∧ (∀ x, w x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsTotalPreorder (· ≤ ·) w := by
    intro i; obtain ⟨hcs, u₀, hu₀⟩ := hcont i
    exact exists_continuous_representsTotalPreorder_Ioo (· ≤ ·)
      (by simpa only [← lt_iff_le_not_ge] using hcs) ⟨u₀, hu₀⟩
  choose w hw_cont hw_range hw_rep using hw_ex
  have _ : Finite (CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)) :=
    finite_causalEvent_processTraceQuotient hP
  obtain ⟨k, hk, u, hu⟩ := exists_finite_bijectiveRichterPelegMultiUtility
    (CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P))
  refine ⟨k, hk, u, w, hu, hw_range, hw_rep, fun l i ↦ ?_⟩
  rw [show quasiFiniteUtility P u w l i = fun x ↦
      u l (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
        ⟨i, mkProcessTraceQuotient P i x⟩) + w i x by ext x; simp]
  exact (continuous_quotient_comp (u l) i (hopen i)).add (hw_cont i)

/-- **Continuous Causal Representation Theorem**: for an acyclic finite distributed system $(X, P)$
whose process chains $(X_i, \le)$ are representable with open strict intervals and whose trace
equivalence classes $\{y \in X_i \mid y \mathrel{\mathcal{I}_i} x\}$ are open in $X_i$, there
exists a nonempty finite continuous causal representation `IsContCausalProcessRep X P v`. -/
theorem exists_isContCausalProcessRep_of_isOpen_processTraceEquiv {n : ℕ}
    (X : Fin n → Type*) [∀ i, LinearOrder (X i)] [∀ i, TopologicalSpace (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (hP : IsProcessComm P)
    [Std.Irrefl (causalPrecedence X P)]
    (hcont : ∀ i : Fin n, IsContinuousStrictRel (· < · : X i → X i → Prop) ∧
      ∃ u : X i → ℝ, RepresentsTotalPreorder (· ≤ ·) u)
    (hopen : ∀ (i : Fin n) (x : X i), IsOpen {y : X i | processTraceEquiv P i y x}) :
    ∃ (k : ℕ) (_ : 0 < k) (v : Fin k → ∀ i : Fin n, X i → ℝ),
      IsContCausalProcessRep X P v := by
  obtain ⟨k, hk, u, w, hu, hw_range, hw_rep, hv_cont⟩ :=
    exists_cont_quasiFinite_pieces X P hP hcont hopen
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨k, hk, quasiFiniteUtility P u w, isContCausalProcessRep_iff.mpr
    ⟨isCausalProcessRep_quasiFiniteUtility hu hw_range hw_rep, hv_cont⟩⟩

/-- **Non-Converse Sharpness of Open Trace Classes**: openness of the trace equivalence classes
$\{y \in X_i \mid y \mathrel{\mathcal{I}_i} x\}$ is sufficient but not necessary for continuous
causal representability. On two Euclidean $[0, 1]$ chains with a single message
$(1/2 \in X_0) \to (0 \in X_1)$, all local Debreu continuity, representability, line-communication,
and causal-message-ordering properties hold and $(X, P)$ admits an explicit countable continuous
causal (and strict causal) representation, yet the trace class $[0, 1/2]$ of $1/2 \in X_0$ is not
open in $[0, 1]$. -/
theorem exists_isContCausalProcessRep_not_isOpen_processTraceEquiv :
    ∃ (P : ∀ _ _ : Fin 2, Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop)
      (u : ℕ → ∀ _ : Fin 2, Set.Icc (0 : ℝ) 1 → ℝ),
      IsProcessComm (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P ∧
      IsLineComm (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P ∧
      IsCausalMessageFamily (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P ∧
      (∀ _ : Fin 2,
        IsContinuousStrictRel (· < · : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop) ∧
          ∃ w : Set.Icc (0 : ℝ) 1 → ℝ, RepresentsTotalPreorder (· ≤ ·) w) ∧
      IsContCausalProcessRep (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P u ∧
      IsStrictCausalProcessRep (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P u ∧
      ¬ ∀ (i : Fin 2) (x : Set.Icc (0 : ℝ) 1),
        IsOpen {y : Set.Icc (0 : ℝ) 1 |
          processTraceEquiv (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P i y x} := by
  let ptZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let ptHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let P : ∀ _ _ : Fin 2, Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop :=
    fun i j x y ↦ i = 0 ∧ j = 1 ∧ (x : ℝ) = 1 / 2 ∧ (y : ℝ) = 0
  let u : ℕ → ∀ _ : Fin 2, Set.Icc (0 : ℝ) 1 → ℝ
    | 0, ⟨0, _⟩, x => (x : ℝ)
    | 0, ⟨_ + 1, _⟩, y => (y : ℝ) + 2
    | k + 1, ⟨0, _⟩, x => (x : ℝ)
    | k + 1, ⟨_ + 1, _⟩, y => 1 / 2 + ((y : ℝ) + 1) / ((k : ℝ) + 3)
  have fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hP : IsProcessComm (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P := by
    rw [isProcessComm_iff]
    refine ⟨fun _ _ _ h ↦ (by decide : (0 : Fin 2) ≠ 1) (h.1.symm.trans h.2.1),
      fun i j _ ↦ isCommunication_iff.mpr ?_⟩
    by_cases hij01 : i = 0 ∧ j = 1
    · rcases hij01 with ⟨rfl, rfl⟩
      refine ⟨(Set.finite_singleton (ptHalf, ptZero)).subset fun p hp ↦
          Prod.ext (Subtype.ext hp.2.2.1) (Subtype.ext hp.2.2.2),
        fun _ _ _ h1 h2 ↦ Subtype.ext (h1.2.2.1.trans h2.2.2.1.symm),
        fun _ _ _ h1 h2 ↦ Subtype.ext (h1.2.2.2.trans h2.2.2.2.symm)⟩
    · exact ⟨Set.finite_empty.subset fun _ hp ↦ hij01 ⟨hp.1, hp.2.1⟩,
        fun _ _ _ h _ ↦ False.elim (hij01 ⟨h.1, h.2.1⟩),
        fun _ _ _ h _ ↦ False.elim (hij01 ⟨h.1, h.2.1⟩)⟩
  have hL : IsLineComm (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P :=
    isLineComm_iff_forall_imp_succ.mpr fun _ _ _ _ h ↦ by rw [h.1, h.2.1]; rfl
  have hCMF : IsCausalMessageFamily (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P := by
    rw [isCausalMessageFamily_iff]; intro i j _; rw [isCausalMessageOrder_iff]
    intro a₁ a₂ _ _ h1 h2 hlt
    have ha : a₁ = a₂ := Subtype.ext (h1.2.2.1.trans h2.2.2.1.symm)
    exact False.elim (lt_irrefl a₁ (ha ▸ hlt))
  have hw_rep : RepresentsTotalPreorder
      (· ≤ · : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop) Subtype.val :=
    representsTotalPreorder_iff.mpr fun _ _ ↦ Iff.rfl
  have hcs : IsContinuousStrictRel (· < · : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop) := by
    simpa only [← lt_iff_le_not_ge] using
      hw_rep.isContinuousStrictRel_of_continuous continuous_subtype_val
  have hcl_01 (x y : Set.Icc (0 : ℝ) 1) :
      commClosure (P 0 1) x y ↔ (x : ℝ) ≤ 1 / 2 := by
    rw [commClosure_iff]
    refine ⟨fun ⟨x', _, hx, hmsg, _⟩ ↦ ?_,
      fun hx ↦ ⟨ptHalf, ptZero, hx, ⟨rfl, rfl, rfl, rfl⟩, y.2.1⟩⟩
    have hx' : (x : ℝ) ≤ (x' : ℝ) := hx
    rwa [hmsg.2.2.1] at hx'
  have hncl_10 (x y : Set.Icc (0 : ℝ) 1) : ¬ commClosure (P 1 0) x y := fun h ↦ by
    obtain ⟨_, _, _, hm, _⟩ := commClosure_iff.mp h
    exact (by decide : (1 : Fin 2) ≠ 0) hm.1
  have hu_lt_01 (k : ℕ) {x y : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≤ 1 / 2) :
      u k 0 x < u k 1 y := by
    cases k with
    | zero => dsimp [u]; linarith [y.2.1]
    | succ k =>
      dsimp [u]
      have hpos : 0 < ((y : ℝ) + 1) / ((k : ℝ) + 3) :=
        div_pos (by linarith [y.2.1]) (by positivity)
      linarith
  have hu_weak : ∀ k : ℕ, IsWeakProcessRep (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P (u k) := by
    intro k; rw [isWeakProcessRep_iff]
    refine ⟨fun i ↦ ?_, fun i j hij x y hcl ↦ ?_⟩
    · rw [representsTotalPreorder_le_iff_strictMono]
      rcases fin2_cases i with rfl | rfl
      · cases k <;> (intro a b hlt; dsimp [u]; exact hlt)
      · cases k with
        | zero =>
          intro a b hlt; dsimp [u]; change (a : ℝ) < (b : ℝ) at hlt; linarith
        | succ k =>
          intro a b hlt; dsimp [u]; change (a : ℝ) < (b : ℝ) at hlt
          have hdiv : ((a : ℝ) + 1) / ((k : ℝ) + 3) < ((b : ℝ) + 1) / ((k : ℝ) + 3) :=
            div_lt_div_of_pos_right (by linarith) (by positivity)
          linarith
    · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact False.elim (hij rfl)
      · exact hu_lt_01 k ((hcl_01 x y).mp hcl)
      · exact False.elim (hncl_10 x y hcl)
      · exact False.elim (hij rfl)
  have harch {x y : Set.Icc (0 : ℝ) 1} (hall : ∀ k : ℕ, u k 0 x ≤ u k 1 y) :
      (x : ℝ) ≤ 1 / 2 := by
    by_contra hgt
    have hδ : 0 < (x : ℝ) - 1 / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ((x : ℝ) - 1 / 2))
    have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hle : (x : ℝ) ≤ 1 / 2 + ((y : ℝ) + 1) / ((k : ℝ) + 3) := hall (k + 1)
    have h1 : ((x : ℝ) - 1 / 2) * ((k : ℝ) + 3) ≤ (y : ℝ) + 1 :=
      (le_div_iff₀ hk3_pos).mp (by linarith)
    have h2 : 2 < (k : ℝ) * ((x : ℝ) - 1 / 2) := (div_lt_iff₀ hδ).mp hk
    have h3 : ((x : ℝ) - 1 / 2) * (k : ℝ) < ((x : ℝ) - 1 / 2) * ((k : ℝ) + 3) :=
      mul_lt_mul_of_pos_left (by linarith) hδ
    linarith [y.2.2]
  have hnprec_10 (x y : Set.Icc (0 : ℝ) 1) :
      ¬ causalPrecedence (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P ⟨1, x⟩ ⟨0, y⟩ := fun hp ↦ by
    have hidx := Fin.le_def.mp (hL.le_index_of_causalPrecedence hp); dsimp at hidx; omega
  have hu_causal : IsCausalProcessRep (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P u := by
    rw [isCausalProcessRep_iff]
    refine ⟨inferInstance, hu_weak, fun i j hij x y ↦ ?_⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact False.elim (hij rfl)
    · rw [hL.causalPrecedence_succ_iff (i := 0) (j := 1) rfl, hcl_01]
      exact ⟨fun hx k ↦ (hu_lt_01 k hx).le, harch⟩
    · refine ⟨fun hp ↦ False.elim (hnprec_10 x y hp), fun hall ↦ ?_⟩
      have h0 : (x : ℝ) + 2 ≤ (y : ℝ) := hall 0
      linarith [x.2.1, y.2.2]
    · exact False.elim (hij rfl)
  have hu_strict : IsStrictCausalProcessRep (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P u := by
    rw [isStrictCausalProcessRep_iff]
    refine ⟨hu_weak, fun i j hij x y ↦ ?_⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact False.elim (hij rfl)
    · rw [hL.causalPrecedence_succ_iff (i := 0) (j := 1) rfl, hcl_01]
      exact ⟨fun hx k ↦ hu_lt_01 k hx, fun hall ↦ harch fun k ↦ (hall k).le⟩
    · refine ⟨fun hp ↦ False.elim (hnprec_10 x y hp), fun hall ↦ ?_⟩
      have h0 : (x : ℝ) + 2 < (y : ℝ) := hall 0
      linarith [x.2.1, y.2.2]
    · exact False.elim (hij rfl)
  have hu_cont : ∀ (k : ℕ) (i : Fin 2), Continuous (u k i) := by
    intro k i
    rcases fin2_cases i with rfl | rfl <;> cases k with
    | zero =>
      first | exact continuous_subtype_val | exact continuous_subtype_val.add continuous_const
    | succ k =>
      first
      | exact continuous_subtype_val
      | exact continuous_const.add ((continuous_subtype_val.add continuous_const).div_const _)
  have hnot_open : ¬ ∀ (i : Fin 2) (x : Set.Icc (0 : ℝ) 1),
      IsOpen {y : Set.Icc (0 : ℝ) 1 |
        processTraceEquiv (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P i y x} := by
    intro hopen
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hopen 0 ptHalf)
    have hmem : (1 / 2 : ℝ) ∈ V := by
      have hp : ptHalf ∈ Subtype.val ⁻¹' V :=
        hV_eq.symm ▸ processTraceEquiv_refl (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P 0 ptHalf
      exact hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (1 / 2) hmem
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
    have hδ_qtr : δ ≤ 1 / 4 := min_le_right _ _
    let z : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + δ, ⟨by linarith, by linarith⟩⟩
    have hsub : (z : ℝ) - 1 / 2 = δ := by
      change 1 / 2 + δ - 1 / 2 = δ
      ring
    have hz_ball : (z : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, hsub, abs_of_pos hδ_pos]
      linarith
    have hz_eqv : processTraceEquiv (X := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) P 0 z ptHalf := by
      have hz_pre : z ∈ Subtype.val ⁻¹' V := hball hz_ball
      rwa [hV_eq] at hz_pre
    have hz_cl : commClosure (P 0 1) z ptZero :=
      (leftTraceEquiv_iff_forall.mp
        ((processTraceEquiv_iff.mp hz_eqv) 1 (by decide)).1 ptZero).mpr
          ((hcl_01 ptHalf ptZero).mpr (by change (1 / 2 : ℝ) ≤ 1 / 2; norm_num))
    have hz_le : (z : ℝ) ≤ 1 / 2 := (hcl_01 z ptZero).mp hz_cl
    change 1 / 2 + δ ≤ 1 / 2 at hz_le
    linarith
  exact ⟨P, u, hP, hL, hCMF, fun _ ↦ ⟨hcs, Subtype.val, hw_rep⟩,
    isContCausalProcessRep_iff.mpr ⟨hu_causal, hu_cont⟩, hu_strict, hnot_open⟩

/-- **Continuous Finite Richter--Peleg Multi-Utility Corollary**: if a topological partial order
$(Y, \le, \tau)$ is order-isomorphic via $e : \mathrm{CausalEvent}\,X\,P \simeq_o Y$ to a
distributed system $(X, P)$ whose process embeddings $x \mapsto e(\langle i, x \rangle)$ are open
topological embeddings (`Topology.IsOpenEmbedding`) and whose chains satisfy Debreu continuity,
representability, and openness of trace classes, then $Y$ admits a continuous finite
Richter--Peleg multi-utility representation. -/
theorem exists_continuous_isRichterPelegMultiUtility_of_isOpenEmbedding {Y : Type*}
    [PartialOrder Y] [TopologicalSpace Y] {n : ℕ} (X : Fin n → Type*)
    [∀ i, LinearOrder (X i)] [∀ i, TopologicalSpace (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (hP : IsProcessComm P)
    [Std.Irrefl (causalPrecedence X P)] (e : CausalEvent X P ≃o Y)
    (hemb : ∀ i : Fin n, Topology.IsOpenEmbedding (fun x : X i ↦ e (toCausalEvent X P ⟨i, x⟩)))
    (hcont : ∀ i : Fin n, IsContinuousStrictRel (· < · : X i → X i → Prop) ∧
      ∃ u : X i → ℝ, RepresentsTotalPreorder (· ≤ ·) u)
    (hopen : ∀ (i : Fin n) (x : X i), IsOpen {y : X i | processTraceEquiv P i y x}) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Fin k → Y → ℝ),
      (∀ l : Fin k, Continuous (V l)) ∧
        IsRichterPelegMultiUtility (· ≤ · : Y → Y → Prop) (Set.range V) := by
  obtain ⟨k, hk, u, w, hu, hw_range, hw_rep, hv_cont⟩ :=
    exists_cont_quasiFinite_pieces X P hP hcont hopen
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let v := quasiFiniteUtility P u w
  let V : Fin k → Y → ℝ := fun l y ↦ glueProcessMap (v l) ((toCausalEvent X P).symm (e.symm y))
  have hV_cont : ∀ l : Fin k, Continuous (V l) := by
    intro l; rw [continuous_def]; intro U hU
    have hpre : V l ⁻¹' U =
        ⋃ i : Fin n, (fun x : X i ↦ e (toCausalEvent X P ⟨i, x⟩)) '' (v l i ⁻¹' U) := by
      ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      refine ⟨fun hy ↦ ?_, fun ⟨i, x, hx, hy⟩ ↦ ?_⟩
      · rcases hp : (toCausalEvent X P).symm (e.symm y) with ⟨i, x⟩
        refine ⟨i, x, by dsimp only [V] at hy; rwa [hp, glueProcessMap_mk] at hy, ?_⟩
        have h1 : toCausalEvent X P ⟨i, x⟩ = e.symm y := by
          rw [← hp, (toCausalEvent X P).apply_symm_apply]
        rw [h1, e.apply_symm_apply]
      · subst hy; dsimp only [V]; simpa using hx
    rw [hpre]
    exact isOpen_iUnion fun i ↦ (hemb i).isOpenMap _ ((hv_cont l i).isOpen_preimage _ hU)
  exact ⟨k, hk, V, hV_cont,
    isRichterPelegMultiUtility_orderIso_quasiFiniteUtility e.symm hu hw_range hw_rep⟩

/-- Direct open-chain subset formulation: if $S_0, \dots, S_{n-1} \subseteq Y$ are open chains in a
topological partial order $(Y, \le, \tau)$ and $e : \mathrm{CausalEvent}\,(\mathrm{fun}\,i \mapsto
S_i)\,P \simeq_o Y$ acts as subtype inclusion on each $S_i$, then Debreu continuity,
representability, and open trace classes on each $S_i$ yield a continuous finite Richter--Peleg
multi-utility on $Y$. -/
theorem exists_continuous_isRichterPelegMultiUtility_of_open_chains {Y : Type*}
    [PartialOrder Y] [TopologicalSpace Y] {n : ℕ} (S : Fin n → Set Y)
    (hS_open : ∀ i : Fin n, IsOpen (S i))
    (hS_tot : ∀ i : Fin n, Std.Total (· ≤ · : S i → S i → Prop))
    (P : ∀ i j : Fin n, S i → S j → Prop) (hP : IsProcessComm P)
    [hirr : Std.Irrefl (causalPrecedence (fun i ↦ S i) P)]
    (e : CausalEvent (fun i ↦ S i) P ≃o Y)
    (he_val : ∀ (i : Fin n) (x : S i), e (toCausalEvent (fun i ↦ S i) P ⟨i, x⟩) = x.1)
    (hcont : ∀ i : Fin n, IsContinuousStrictRel (· < · : S i → S i → Prop) ∧
      ∃ u : S i → ℝ, RepresentsTotalPreorder (· ≤ ·) u)
    (hopen : ∀ (i : Fin n) (x : S i), IsOpen {y : S i | processTraceEquiv P i y x}) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Fin k → Y → ℝ),
      (∀ l : Fin k, Continuous (V l)) ∧
        IsRichterPelegMultiUtility (· ≤ · : Y → Y → Prop) (Set.range V) := by
  let lin : ∀ i : Fin n, LinearOrder (S i) := fun i ↦
    { (inferInstance : PartialOrder (S i)) with
      le_total := (hS_tot i).total, toDecidableLE := Classical.decRel _ }
  have hemb : ∀ i : Fin n,
      Topology.IsOpenEmbedding (fun x : S i ↦ e (toCausalEvent (fun i ↦ S i) P ⟨i, x⟩)) := by
    intro i; rw [show (fun x : S i ↦ e (toCausalEvent (fun i ↦ S i) P ⟨i, x⟩)) = Subtype.val from
      funext (he_val i)]
    exact (hS_open i).isOpenEmbedding_subtypeVal
  exact @exists_continuous_isRichterPelegMultiUtility_of_isOpenEmbedding Y _ _ n (fun i ↦ S i)
    lin _ P hP hirr e hemb hcont hopen

end ContinuousQuasiFinite

section ClopenTwoChainWitness

/-- Four-interval Euclidean subset $[0, 1] \cup [2, 3] \cup [4, 5] \cup [6, 7] \subseteq
\mathbb{R}$. -/
def clopenFourIntervals : Set ℝ :=
  (Set.Icc 0 1 ∪ Set.Icc 2 3) ∪ (Set.Icc 4 5 ∪ Set.Icc 6 7)

theorem clopenFourIntervals_def :
    clopenFourIntervals = (Set.Icc 0 1 ∪ Set.Icc 2 3) ∪ (Set.Icc 4 5 ∪ Set.Icc 6 7) := by rfl

/-- Uncountable topological poset carrier on $[0, 1] \cup [2, 3] \cup [4, 5] \cup [6, 7] \subseteq
\mathbb{R}$ equipped with the Euclidean subspace topology and the two-chain causal partial order
generated by the single message $1 \to 6$ from $[0, 1] \cup [2, 3]$ to $[4, 5] \cup [6, 7]$. -/
@[expose] def ClopenTwoChainPoset : Type := {t : ℝ // t ∈ clopenFourIntervals}

instance instTopologicalSpaceClopenTwoChainPoset : TopologicalSpace ClopenTwoChainPoset :=
  inferInstanceAs (TopologicalSpace {t : ℝ // t ∈ clopenFourIntervals})

private lemma clopenFourIntervals_split (y : ClopenTwoChainPoset) : y.1 ≤ 3 ∨ 4 ≤ y.1 := by
  rcases y.2 with (⟨_, h⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
    first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

instance instPartialOrderClopenTwoChainPoset : PartialOrder ClopenTwoChainPoset where
  le a b := (a.1 < 7 / 2 ∧ b.1 < 7 / 2 ∧ a.1 ≤ b.1) ∨
    (7 / 2 < a.1 ∧ 7 / 2 < b.1 ∧ a.1 ≤ b.1) ∨ (a.1 ≤ 1 ∧ 6 ≤ b.1)
  le_refl a := by
    exact (clopenFourIntervals_split a).elim
      (fun _ ↦ Or.inl ⟨by linarith, by linarith, le_rfl⟩)
      (fun _ ↦ Or.inr (Or.inl ⟨by linarith, by linarith, le_rfl⟩))
  le_trans a b c hab hbc := by
    rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb⟩ <;>
      rcases hbc with ⟨hb', hc, hbc⟩ | ⟨hb', hc, hbc⟩ | ⟨hb', hc⟩ <;>
      first
      | linarith
      | exact Or.inl ⟨ha, hc, hab.trans hbc⟩
      | exact Or.inr (Or.inl ⟨ha, hc, hab.trans hbc⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  le_antisymm a b hab hba := by
    have h1 : a.1 ≤ b.1 := by rcases hab with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨ha, hb⟩ <;> linarith
    have h2 : b.1 ≤ a.1 := by rcases hba with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hb, ha⟩ <;> linarith
    exact Subtype.ext (le_antisymm h1 h2)

/-- `ClopenTwoChainPoset` is uncountable. -/
theorem not_countable_clopenTwoChainPoset : ¬ Countable ClopenTwoChainPoset := by
  intro _
  let emb : ℝ → ClopenTwoChainPoset := fun t ↦
    ⟨unitOpenScale t, Or.inl (Or.inl (Set.Ioo_subset_Icc_self (unitOpenScale_mem_Ioo t)))⟩
  have hinj : Function.Injective emb := fun _ _ hab ↦
    unitOpenScale_injective (congrArg Subtype.val hab)
  have _ : Countable ℝ := Function.Injective.countable hinj
  exact Cardinal.not_countable_real Set.countable_univ

/-- `ClopenTwoChainPoset` is genuinely non-linear: $2$ and $5$ are incomparable. -/
theorem not_total_clopenTwoChainPoset :
    ∃ a b : ClopenTwoChainPoset, ¬ a ≤ b ∧ ¬ b ≤ a := by
  let a : ClopenTwoChainPoset := ⟨2, Or.inl (Or.inr ⟨le_rfl, by norm_num⟩)⟩
  let b : ClopenTwoChainPoset := ⟨5, Or.inr (Or.inl ⟨by norm_num, le_rfl⟩)⟩
  refine ⟨a, b, ?_, ?_⟩
  · rintro (⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _⟩) <;> (change _ at *; norm_num [a, b] at *)
  · rintro (⟨hb, _, _⟩ | ⟨_, ha, _⟩ | ⟨hb, _⟩) <;> (change _ at *; norm_num [a, b] at *)

private def clopenChainSet : Fin 2 → Set ClopenTwoChainPoset
  | ⟨0, _⟩ => {y : ClopenTwoChainPoset | y.1 < 7 / 2}
  | ⟨_ + 1, _⟩ => {y : ClopenTwoChainPoset | 7 / 2 < y.1}

private def clopenTwoChainMsg (i j : Fin 2) (x : clopenChainSet i) (y : clopenChainSet j) : Prop :=
  i = 0 ∧ j = 1 ∧ x.1.1 = 1 ∧ y.1.1 = 6

/-- **Joint Non-Vacuity Theorem**: the uncountable width-$2$ Euclidean subspace poset
`ClopenTwoChainPoset` satisfies all hypotheses of
`exists_continuous_isRichterPelegMultiUtility_of_open_chains` and admits a continuous finite
Richter--Peleg multi-utility representation. -/
theorem exists_continuous_isRichterPelegMultiUtility_clopenTwoChain :
    ∃ (k : ℕ) (_ : 0 < k) (V : Fin k → ClopenTwoChainPoset → ℝ),
      (∀ l : Fin k, Continuous (V l)) ∧
        IsRichterPelegMultiUtility
          (· ≤ · : ClopenTwoChainPoset → ClopenTwoChainPoset → Prop) (Set.range V) := by
  have fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have h_val_cont : Continuous (fun y : ClopenTwoChainPoset ↦ y.1) := continuous_subtype_val
  have hS_open : ∀ i : Fin 2, IsOpen (clopenChainSet i) := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact isOpen_Iio.preimage h_val_cont
    · exact isOpen_Ioi.preimage h_val_cont
  have h_le_sub (i : Fin 2) (x y : clopenChainSet i) : x ≤ y ↔ x.1.1 ≤ y.1.1 := by
    rcases fin2_cases i with rfl | rfl
    · refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨x.2, y.2, h⟩⟩
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hx, hy⟩ <;> linarith
    · refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨x.2, y.2, h⟩)⟩
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hx, hy⟩ <;> linarith
  have hS_tot : ∀ i : Fin 2, Std.Total (· ≤ · : clopenChainSet i → clopenChainSet i → Prop) :=
    fun i ↦ ⟨fun x y ↦ (le_total x.1.1 y.1.1).imp (h_le_sub i x y).mpr (h_le_sub i y x).mpr⟩
  have h_lt_sub (i : Fin 2) (x y : clopenChainSet i) : x < y ↔ x.1.1 < y.1.1 := by
    rw [lt_iff_le_not_ge, h_le_sub, h_le_sub, lt_iff_le_not_ge]
  let pt1 : clopenChainSet 0 :=
    ⟨⟨1, Or.inl (Or.inl ⟨by norm_num, le_rfl⟩)⟩, by change (1 : ℝ) < 7 / 2; norm_num⟩
  let pt6 : clopenChainSet 1 :=
    ⟨⟨6, Or.inr (Or.inr ⟨le_rfl, by norm_num⟩)⟩, by change (7 / 2 : ℝ) < 6; norm_num⟩
  have hP : IsProcessComm clopenTwoChainMsg := by
    rw [isProcessComm_iff]
    refine ⟨fun _ _ _ h ↦ (by decide : (0 : Fin 2) ≠ 1) (h.1.symm.trans h.2.1),
      fun i j _ ↦ isCommunication_iff.mpr ?_⟩
    by_cases hij01 : i = 0 ∧ j = 1
    · rcases hij01 with ⟨rfl, rfl⟩
      refine ⟨(Set.finite_singleton (pt1, pt6)).subset fun p hp ↦
          Prod.ext (Subtype.ext (Subtype.ext hp.2.2.1)) (Subtype.ext (Subtype.ext hp.2.2.2)),
        fun _ _ _ h1 h2 ↦ Subtype.ext (Subtype.ext (h1.2.2.1.trans h2.2.2.1.symm)),
        fun _ _ _ h1 h2 ↦ Subtype.ext (Subtype.ext (h1.2.2.2.trans h2.2.2.2.symm))⟩
    · exact ⟨Set.finite_empty.subset fun _ hp ↦ hij01 ⟨hp.1, hp.2.1⟩,
        fun _ _ _ h _ ↦ False.elim (hij01 ⟨h.1, h.2.1⟩),
        fun _ _ _ h _ ↦ False.elim (hij01 ⟨h.1, h.2.1⟩)⟩
  have hL : IsLineComm clopenTwoChainMsg :=
    isLineComm_iff_forall_imp_succ.mpr fun _ _ _ _ h ↦ by rw [h.1, h.2.1]; rfl
  let _ : Std.Irrefl (causalPrecedence (fun i ↦ clopenChainSet i) clopenTwoChainMsg) :=
    hL.irrefl_causalPrecedence
  let toCE := toCausalEvent (fun i ↦ clopenChainSet i) clopenTwoChainMsg
  classical
  let fwd (p : CausalEvent (fun i ↦ clopenChainSet i) clopenTwoChainMsg) : ClopenTwoChainPoset :=
    (toCE.symm p).2.1
  let invSig (y : ClopenTwoChainPoset) : Σ i : Fin 2, clopenChainSet i :=
    if h : y ∈ clopenChainSet 0 then ⟨0, ⟨y, h⟩⟩
    else ⟨1, ⟨y, by
      change (7 / 2 : ℝ) < y.1; have hge : (7 / 2 : ℝ) ≤ y.1 := not_lt.mp h
      rcases clopenFourIntervals_split y with hy | hy <;> linarith⟩⟩
  let eqv : CausalEvent (fun i ↦ clopenChainSet i) clopenTwoChainMsg ≃ ClopenTwoChainPoset :=
    { toFun := fwd
      invFun := fun y ↦ toCE (invSig y)
      left_inv := fun p ↦ by
        rcases hp : toCE.symm p with ⟨i, x⟩
        have hp_eq : p = toCE ⟨i, x⟩ := by rw [← hp, toCE.apply_symm_apply]
        subst hp_eq; refine congrArg toCE ?_
        dsimp only [fwd, invSig]; rw [Equiv.symm_apply_apply]
        rcases fin2_cases i with rfl | rfl
        · exact dite_eq_left_of_eq_true (eq_true x.2)
        · have hx : x.1 ∉ clopenChainSet 0 :=
            not_lt.mpr (le_of_lt (show (7 / 2 : ℝ) < x.1.1 from x.2))
          exact dite_eq_right_of_eq_false (eq_false hx)
      right_inv := fun y ↦ by
        change (toCE.symm (toCE (invSig y))).2.1 = y
        rw [toCE.symm_apply_apply]; dsimp only [invSig]
        by_cases hy : y ∈ clopenChainSet 0
        · exact congrArg (fun q : Σ i, clopenChainSet i ↦ q.2.1)
            (dite_eq_left_of_eq_true (eq_true hy))
        · exact congrArg (fun q : Σ i, clopenChainSet i ↦ q.2.1)
            (dite_eq_right_of_eq_false (eq_false hy)) }
  have hcl_01 (a : clopenChainSet 0) (b : clopenChainSet 1) :
      commClosure (clopenTwoChainMsg 0 1) a b ↔ a.1.1 ≤ 1 ∧ 6 ≤ b.1.1 := by
    rw [commClosure_iff]
    refine ⟨fun ⟨a', b', ha, hmsg, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦
      ⟨pt1, pt6, (h_le_sub 0 a pt1).mpr ha, ⟨rfl, rfl, rfl, rfl⟩, (h_le_sub 1 pt6 b).mpr hb⟩⟩
    have ha1 := (h_le_sub 0 a a').mp ha; have hb1 := (h_le_sub 1 b' b).mp hb
    rw [hmsg.2.2.1] at ha1; rw [hmsg.2.2.2] at hb1; exact ⟨ha1, hb1⟩
  let lin (i : Fin 2) : LinearOrder (clopenChainSet i) :=
    { (inferInstance : PartialOrder (clopenChainSet i)) with
      le_total := (hS_tot i).total, toDecidableLE := Classical.decRel _ }
  let iso : CausalEvent (fun i ↦ clopenChainSet i) clopenTwoChainMsg ≃o ClopenTwoChainPoset :=
    { toEquiv := eqv
      map_rel_iff' := fun {p₁ p₂} ↦ by
        rcases hp₁ : toCE.symm p₁ with ⟨i, x⟩
        rcases hp₂ : toCE.symm p₂ with ⟨j, y⟩
        have he₁ : p₁ = toCE ⟨i, x⟩ := by rw [← hp₁, toCE.apply_symm_apply]
        have he₂ : p₂ = toCE ⟨j, y⟩ := by rw [← hp₂, toCE.apply_symm_apply]
        subst he₁ he₂; dsimp only [Equiv.coe_fn_mk, eqv, fwd]
        rw [toCE.symm_apply_apply, toCE.symm_apply_apply, toCausalEvent_le_iff]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · rw [@causalWeakOrder_same_iff_le _ _ lin, h_le_sub]
          refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨x.2, y.2, h⟩⟩
          rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, hy⟩ <;>
            first | exact h | (have hy' : y.1.1 < 7 / 2 := y.2; linarith)
        · rw [causalWeakOrder_iff]
          have hne : (⟨0, x⟩ : Σ k, clopenChainSet k) ≠ ⟨1, y⟩ :=
            fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Sigma.fst h)
          simp only [hne, false_or, hL.causalPrecedence_succ_iff (i := 0) (j := 1) rfl, hcl_01]
          refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr h)⟩
          rcases h with ⟨_, hy, _⟩ | ⟨hx, _, _⟩ | h <;>
            first
            | exact h
            | (have hy' : 7 / 2 < y.1.1 := y.2; have hx' : x.1.1 < 7 / 2 := x.2; linarith)
        · rw [causalWeakOrder_iff]
          have hne : (⟨1, x⟩ : Σ k, clopenChainSet k) ≠ ⟨0, y⟩ :=
            fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg Sigma.fst h)
          have hnprec : ¬ causalPrecedence (fun k ↦ clopenChainSet k) clopenTwoChainMsg
              ⟨1, x⟩ ⟨0, y⟩ := fun hp ↦ by
            have hidx := Fin.le_def.mp (hL.le_index_of_causalPrecedence hp); dsimp at hidx; omega
          simp only [hne, hnprec, or_false, iff_false]
          rintro (⟨hx, _, _⟩ | ⟨_, hy, _⟩ | ⟨hx, _⟩) <;>
            (have hx' : 7 / 2 < x.1.1 := x.2; have hy' : y.1.1 < 7 / 2 := y.2; linarith)
        · rw [@causalWeakOrder_same_iff_le _ _ lin, h_le_sub]
          refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨x.2, y.2, h⟩)⟩
          rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hx, _⟩ <;>
            first | exact h | (have hx' : 7 / 2 < x.1.1 := x.2; linarith) }
  have hcont_sub (i : Fin 2) : Continuous (fun y : clopenChainSet i ↦ y.1.1) :=
    h_val_cont.comp continuous_subtype_val
  refine exists_continuous_isRichterPelegMultiUtility_of_open_chains clopenChainSet hS_open hS_tot
    clopenTwoChainMsg hP iso (fun i x ↦ by
      change (toCE.symm (toCE ⟨i, x⟩)).2.1 = x.1
      rw [toCE.symm_apply_apply])
    (fun i ↦ ⟨isContinuousStrictRel_iff.mpr
      ⟨isUpperSemicontinuousRel_iff.mpr fun x ↦ ?_,
       isLowerSemicontinuousRel_iff.mpr fun x ↦ ?_⟩, ?_⟩)
    (fun i x ↦ ?_)
  · rw [show {y : clopenChainSet i | y < x} =
        (fun y : clopenChainSet i ↦ y.1.1) ⁻¹' Set.Iio x.1.1 from Set.ext fun y ↦ h_lt_sub i y x]
    exact isOpen_Iio.preimage (hcont_sub i)
  · rw [show {y : clopenChainSet i | x < y} =
        (fun y : clopenChainSet i ↦ y.1.1) ⁻¹' Set.Ioi x.1.1 from Set.ext fun y ↦ h_lt_sub i x y]
    exact isOpen_Ioi.preimage (hcont_sub i)
  · exact ⟨fun x ↦ x.1.1, representsTotalPreorder_iff.mpr fun x y ↦ h_le_sub i x y⟩
  · rcases fin2_cases i with rfl | rfl
    · have hgap (y : clopenChainSet 0) : y.1.1 ≤ 1 ∨ 2 ≤ y.1.1 := by
        have hy : y.1.1 < 7 / 2 := y.2
        rcases y.1.2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
          first | exact Or.inl h | exact Or.inr h | linarith
      have heqv0 (y : clopenChainSet 0) :
          processTraceEquiv clopenTwoChainMsg 0 y x ↔ (y.1.1 ≤ 1 ↔ x.1.1 ≤ 1) := by
        refine ⟨fun h ↦ by simpa [hcl_01, pt6] using
          leftTraceEquiv_iff_forall.mp ((processTraceEquiv_iff.mp h) 1 (by decide)).1 pt6,
          fun h ↦ processTraceEquiv_iff.mpr fun j hj0 ↦ ?_⟩
        rcases fin2_cases j with rfl | rfl
        · exact False.elim (hj0 rfl)
        · refine ⟨leftTraceEquiv_iff_forall.mpr fun z ↦ by simp [hcl_01, h],
            rightTraceEquiv_iff_forall.mpr fun w ↦ ?_⟩
          have hn : ∀ u : clopenChainSet 0, ¬ commClosure (clopenTwoChainMsg 1 0) w u := by
            intro _ hcl; obtain ⟨_, _, _, hm, _⟩ := commClosure_iff.mp hcl
            exact (by decide : (1 : Fin 2) ≠ 0) hm.1
          simp [hn]
      by_cases hx1 : x.1.1 ≤ 1
      · rw [show {y : clopenChainSet 0 | processTraceEquiv clopenTwoChainMsg 0 y x} =
            (fun y : clopenChainSet 0 ↦ y.1.1) ⁻¹' Set.Iio (3 / 2) by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, heqv0, hx1, iff_true]
          exact ⟨fun h ↦ by linarith, fun h ↦ (hgap y).resolve_right (by linarith)⟩]
        exact isOpen_Iio.preimage (hcont_sub 0)
      · rw [show {y : clopenChainSet 0 | processTraceEquiv clopenTwoChainMsg 0 y x} =
            (fun y : clopenChainSet 0 ↦ y.1.1) ⁻¹' Set.Ioi (3 / 2) by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, heqv0, hx1, iff_false]
          exact ⟨fun h ↦ by have := (hgap y).resolve_left h; linarith, fun h ↦ by linarith⟩]
        exact isOpen_Ioi.preimage (hcont_sub 0)
    · have hgap (y : clopenChainSet 1) : y.1.1 ≤ 5 ∨ 6 ≤ y.1.1 := by
        have hy : 7 / 2 < y.1.1 := y.2
        rcases y.1.2 with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨h, _⟩) <;>
          first | exact Or.inl h | exact Or.inr h | linarith
      have heqv1 (y : clopenChainSet 1) :
          processTraceEquiv clopenTwoChainMsg 1 y x ↔ (6 ≤ y.1.1 ↔ 6 ≤ x.1.1) := by
        refine ⟨fun h ↦ by simpa [hcl_01, pt1] using
          rightTraceEquiv_iff_forall.mp ((processTraceEquiv_iff.mp h) 0 (by decide)).2 pt1,
          fun h ↦ processTraceEquiv_iff.mpr fun j hj1 ↦ ?_⟩
        rcases fin2_cases j with rfl | rfl
        · refine ⟨leftTraceEquiv_iff_forall.mpr fun z ↦ ?_,
            rightTraceEquiv_iff_forall.mpr fun w ↦ by simp [hcl_01, h]⟩
          have hn : ∀ u : clopenChainSet 1, ¬ commClosure (clopenTwoChainMsg 1 0) u z := by
            intro _ hcl; obtain ⟨_, _, _, hm, _⟩ := commClosure_iff.mp hcl
            exact (by decide : (1 : Fin 2) ≠ 0) hm.1
          simp [hn]
        · exact False.elim (hj1 rfl)
      by_cases hx6 : 6 ≤ x.1.1
      · rw [show {y : clopenChainSet 1 | processTraceEquiv clopenTwoChainMsg 1 y x} =
            (fun y : clopenChainSet 1 ↦ y.1.1) ⁻¹' Set.Ioi (11 / 2) by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, heqv1, hx6, iff_true]
          exact ⟨fun h ↦ by linarith, fun h ↦ (hgap y).resolve_left (by linarith)⟩]
        exact isOpen_Ioi.preimage (hcont_sub 1)
      · rw [show {y : clopenChainSet 1 | processTraceEquiv clopenTwoChainMsg 1 y x} =
            (fun y : clopenChainSet 1 ↦ y.1.1) ⁻¹' Set.Iio (11 / 2) by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, heqv1, hx6, iff_false]
          exact ⟨fun h ↦ by have := (hgap y).resolve_right h; linarith, fun h ↦ by linarith⟩]
        exact isOpen_Iio.preimage (hcont_sub 1)

end ClopenTwoChainWitness

end Papers.arxiv_2306_16888
