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

/-!
# Three-Chain Five-Class Quotient Synthesis (`arXiv:2306.16888v1`)

This module formalizes the uncountable three-process distributed system and its five-element
trace-quotient Richter--Peleg multi-utility synthesis from Section 5 of Asier Estevan Muguerza,
*A new approach on distributed systems: orderings and representability* (`arXiv:2306.16888v1`),
proved under standard Lean axioms:

1. **Three-chain communication system on $[0, 1]$**: three copies of the uncountable Euclidean
   interval $[0, 1]$ communicating via $(0 \in X_0) \to (1/2 \in X_2)$,
   $(1 \in X_0) \to (0 \in X_1)$, and $(1 \in X_2) \to (0 \in X_1)$ (`threeChainComm`), verified
   to form an acyclic inter-process communication family satisfying causal message ordering
   (`isProcessComm_threeChainComm`, `isCausalMessageFamily_threeChainComm`,
   `instStdIrreflThreeChainComm`).
2. **Exact trace-equivalence classes and five-element quotient bijection**: characterization of the
   trace classes $\{0\}$ and $(0, 1]$ on $X_0$, $[0, 1]$ on $X_1$, and $[0, 1/2)$ and $[1/2, 1]$
   on $X_2$ (`processTraceEquiv_threeChainComm_zero_min_iff`,
   `processTraceEquiv_threeChainComm_one`, `processTraceEquiv_threeChainComm_two_mid_iff`),
   yielding an explicit bijection `threeChainQuotEquiv : Fin 5 ≃ ThreeChainQuotEvent`.
3. **Bijective $\{1, \dots, 5\}$-valued quotient utilities and lifted representations**: the two
   rank tables $(2, 4, 5, 1, 3)$ and $(1, 2, 5, 3, 4)$ (`fin5Util1`, `fin5Util2`,
   `threeChainQuotUtilOne`, `threeChainQuotUtilTwo`), verified to form a bijective Richter--Peleg
   multi-utility on `ThreeChainQuotEvent` (`isBijectiveRichterPelegMultiUtility_threeChainQuot`)
   and lifted via additive synthesis to a two-function Richter--Peleg multi-utility and causal
   process representation on the uncountable three-chain system
   (`isRichterPelegMultiUtility_threeChain`, `isCausalProcessRep_threeChain`).

## Main declarations

- `Papers.arxiv_2306_16888.threeChainMin`, `Papers.arxiv_2306_16888.threeChainMid`,
  `Papers.arxiv_2306_16888.threeChainMax`, `Papers.arxiv_2306_16888.threeChainComm`,
  `Papers.arxiv_2306_16888.isProcessComm_threeChainComm`,
  `Papers.arxiv_2306_16888.isCausalMessageFamily_threeChainComm`,
  `Papers.arxiv_2306_16888.instStdIrreflThreeChainComm`.
- `Papers.arxiv_2306_16888.processTraceEquiv_threeChainComm_zero_min_iff`,
  `Papers.arxiv_2306_16888.processTraceEquiv_threeChainComm_one`,
  `Papers.arxiv_2306_16888.processTraceEquiv_threeChainComm_two_mid_iff`,
  `Papers.arxiv_2306_16888.ThreeChainQuotEvent`,
  `Papers.arxiv_2306_16888.threeChainQuotFwd`,
  `Papers.arxiv_2306_16888.threeChainQuotEquiv`.
- `Papers.arxiv_2306_16888.fin5Util1`, `Papers.arxiv_2306_16888.fin5Util2`,
  `Papers.arxiv_2306_16888.threeChainQuotUtilOne`,
  `Papers.arxiv_2306_16888.threeChainQuotUtilTwo`,
  `Papers.arxiv_2306_16888.isBijectiveRichterPelegMultiUtility_threeChainQuot`,
  `Papers.arxiv_2306_16888.isRichterPelegMultiUtility_threeChain`,
  `Papers.arxiv_2306_16888.isCausalProcessRep_threeChain`.

## Source correspondence

Makes explicit Example 25 and Figures 7--8 of Section 5 of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Example 25 & Figures 7--8 (`\label{Equotient2}`, lines 1605--1766): `threeChainMin`,
  `threeChainMid`, `threeChainMax`,
  `threeChainComm`, `isProcessComm_threeChainComm`, `isCausalMessageFamily_threeChainComm`,
  `instStdIrreflThreeChainComm`, `processTraceEquiv_threeChainComm_zero_min_iff`,
  `processTraceEquiv_threeChainComm_one`, `processTraceEquiv_threeChainComm_two_mid_iff`,
  `ThreeChainQuotEvent`, `threeChainQuotFwd`, `threeChainQuotEquiv`, `fin5Util1`, `fin5Util2`,
  `threeChainQuotUtilOne`, `threeChainQuotUtilTwo`,
  `isBijectiveRichterPelegMultiUtility_threeChainQuot`, `isRichterPelegMultiUtility_threeChain`,
  `isCausalProcessRep_threeChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section ThreeChainExample

/-- Minimum endpoint $0 \in [0, 1]$ used in the three-chain communication system. -/
def threeChainMin : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

theorem threeChainMin_def : threeChainMin = (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp] theorem coe_threeChainMin : (threeChainMin : ℝ) = 0 := by rfl

/-- Midpoint $1/2 \in [0, 1]$ used as the intermediate receiver on the third chain. -/
noncomputable def threeChainMid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

theorem threeChainMid_def : threeChainMid = (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp] theorem coe_threeChainMid : (threeChainMid : ℝ) = 1 / 2 := by rfl

/-- Maximum endpoint $1 \in [0, 1]$ used in the three-chain communication system. -/
def threeChainMax : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

theorem threeChainMax_def : threeChainMax = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp] theorem coe_threeChainMax : (threeChainMax : ℝ) = 1 := by rfl

/-- Three-process communication family on three copies of the uncountable chain $[0, 1]$ with
messages $(0 \in X_0) \to (1/2 \in X_2)$, $(1 \in X_0) \to (0 \in X_1)$, and
$(1 \in X_2) \to (0 \in X_1)$. -/
def threeChainComm (i j : Fin 3) (x y : Set.Icc (0 : ℝ) 1) : Prop :=
  (i = 0 ∧ j = 2 ∧ x = threeChainMin ∧ y = threeChainMid) ∨
    (i = 0 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin) ∨
    (i = 2 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin)

theorem threeChainComm_def (i j : Fin 3) (x y : Set.Icc (0 : ℝ) 1) :
    threeChainComm i j x y = ((i = 0 ∧ j = 2 ∧ x = threeChainMin ∧ y = threeChainMid) ∨
      (i = 0 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin) ∨
      (i = 2 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin)) := by rfl

@[grind =] theorem threeChainComm_iff {i j : Fin 3} {x y : Set.Icc (0 : ℝ) 1} :
    threeChainComm i j x y ↔
      (i = 0 ∧ j = 2 ∧ x = threeChainMin ∧ y = threeChainMid) ∨
        (i = 0 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin) ∨
        (i = 2 ∧ j = 1 ∧ x = threeChainMax ∧ y = threeChainMin) := by rfl

/-- `threeChainComm` is an inter-process communication family (`IsProcessComm`). -/
theorem isProcessComm_threeChainComm :
    IsProcessComm (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm := by
  rw [isProcessComm_iff]
  refine ⟨fun i _ _ h ↦ ?_, fun i j _ ↦ isCommunication_iff.mpr ?_⟩
  · rcases h with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ <;> (subst hi; omega)
  · refine ⟨((Set.finite_singleton (threeChainMin, threeChainMid)).union
        (Set.finite_singleton (threeChainMax, threeChainMin))).subset ?_,
      fun _ _ _ h1 h2 ↦ ?_, fun _ _ _ h1 h2 ↦ ?_⟩
    · rintro ⟨_, _⟩ (⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩)
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl]
    · rcases h1 with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
        rcases h2 with ⟨hi, hj, rfl, _⟩ | ⟨hi, hj, rfl, _⟩ | ⟨hi, hj, rfl, _⟩ <;>
        first | rfl | omega
    · rcases h1 with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ <;>
        rcases h2 with ⟨hi, hj, _, rfl⟩ | ⟨hi, hj, _, rfl⟩ | ⟨hi, hj, _, rfl⟩ <;>
        first | rfl | omega

/-- `threeChainComm` satisfies causal message ordering (`IsCausalMessageFamily`). -/
theorem isCausalMessageFamily_threeChainComm :
    IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm := by
  rw [isCausalMessageFamily_iff]
  intro i j _
  rw [isCausalMessageOrder_iff]
  intro a₁ a₂ _ _ h1 h2 hlt
  have ha : a₁ = a₂ := by
    rcases h1 with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
      rcases h2 with ⟨hi, hj, rfl, _⟩ | ⟨hi, hj, rfl, _⟩ | ⟨hi, hj, rfl, _⟩ <;> first | rfl | omega
  exact False.elim (lt_irrefl a₁ (ha ▸ hlt))

/-- Acyclicity (`Std.Irrefl`) of causal precedence for the three-chain system. -/
instance instStdIrreflThreeChainComm :
    Std.Irrefl (causalPrecedence (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm) := by
  let rk : Fin 3 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨_ + 2, _⟩ => 1
  let R : (Σ _ : Fin 3, Set.Icc (0 : ℝ) 1) → (Σ _ : Fin 3, Set.Icc (0 : ℝ) 1) → Prop :=
    fun p q ↦ rk p.1 < rk q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  have _ : IsTrans (Σ _ : Fin 3, Set.Icc (0 : ℝ) 1) R := ⟨by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ (h1 | ⟨h1e, h1⟩) (h2 | ⟨h2e, h2⟩)
    · exact Or.inl (h1.trans h2)
    · dsimp at h1 h2e ⊢; subst h2e; exact Or.inl h1
    · dsimp at h1e h2 ⊢; subst h1e; exact Or.inl h2
    · dsimp at h1e h2e h1 h2 ⊢; subst h1e h2e; exact Or.inr ⟨rfl, h1.trans h2⟩⟩
  have hle : ∀ p q,
      causalPrecedence (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm p q → R p q := by
    rw [causalPrecedence_le_iff]
    refine ⟨fun _ _ _ hlt ↦ Or.inr ⟨rfl, hlt⟩, fun _ _ _ _ _ hP ↦ Or.inl ?_⟩
    rcases hP with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> dsimp only [rk] <;> decide
  exact ⟨fun p hp ↦ (hle p p hp).elim (Nat.lt_irrefl _) fun h ↦ lt_irrefl _ h.2⟩

private lemma commClosure_threeChain_iff (i j : Fin 3) (x y : Set.Icc (0 : ℝ) 1) :
    commClosure (threeChainComm i j) x y ↔
      (i = 0 ∧ j = 2 ∧ x = threeChainMin ∧ threeChainMid ≤ y) ∨
        (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) := by
  rw [commClosure_iff]
  refine ⟨fun ⟨_, _, hx, hP, hy⟩ ↦ ?_, ?_⟩
  · rcases hP with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    exacts [Or.inl ⟨rfl, rfl, le_antisymm hx x.2.1, hy⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inr (Or.inr ⟨rfl, rfl⟩)]
  · rintro (⟨rfl, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨threeChainMin, threeChainMid, le_rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hy⟩,
      ⟨threeChainMax, threeChainMin, x.2.2, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), y.2.1⟩,
      ⟨threeChainMax, threeChainMin, x.2.2, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), y.2.1⟩]

/-- On the first chain ($i = 0$), the trace class of `threeChainMin` ($0$) is $\{0\}$. -/
theorem processTraceEquiv_threeChainComm_zero_min_iff {a : Set.Icc (0 : ℝ) 1} :
    processTraceEquiv (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
        threeChainComm 0 a threeChainMin ↔ a = threeChainMin := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ processTraceEquiv_refl _ 0 _⟩
  have hl := (leftTraceEquiv_iff_forall.mp
    ((processTraceEquiv_iff.mp h) 2 (by decide)).1 threeChainMid).mpr
      ((commClosure_threeChain_iff 0 2 threeChainMin threeChainMid).mpr
        (Or.inl ⟨rfl, rfl, rfl, le_rfl⟩))
  rcases (commClosure_threeChain_iff 0 2 a threeChainMid).mp hl with
      ⟨_, _, ha, _⟩ | ⟨_, h2⟩ | ⟨h0, _⟩
  · exact ha
  · omega
  · omega

private lemma processTraceEquiv_threeChainComm_zero_max_iff {a : Set.Icc (0 : ℝ) 1} :
    processTraceEquiv (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
        threeChainComm 0 a threeChainMax ↔ a ≠ threeChainMin := by
  have hmax_ne : threeChainMax ≠ threeChainMin := fun h ↦ by
    have hv : (1 : ℝ) = 0 := congrArg Subtype.val h; norm_num at hv
  refine ⟨fun h ha ↦ hmax_ne (processTraceEquiv_threeChainComm_zero_min_iff.mp
    (ha ▸ processTraceEquiv_symm h)), fun hne ↦ processTraceEquiv_iff.mpr fun j hj ↦ ?_⟩
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
    exact ⟨leftTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff, hne, hmax_ne],
      rightTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff]⟩

/-- On the second chain ($i = 1$), all elements of $[0, 1]$ form a single trace-equivalence
class. -/
theorem processTraceEquiv_threeChainComm_one (b₁ b₂ : Set.Icc (0 : ℝ) 1) :
    processTraceEquiv (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm 1 b₁ b₂ := by
  rw [processTraceEquiv_iff]
  intro j hj; rcases (by omega : j = 0 ∨ j = 2) with rfl | rfl <;>
    exact ⟨leftTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff],
      rightTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff]⟩

/-- On the third chain ($i = 2$), the trace class of `threeChainMid` ($1/2$) is $[1/2, 1]$. -/
theorem processTraceEquiv_threeChainComm_two_mid_iff {c : Set.Icc (0 : ℝ) 1} :
    processTraceEquiv (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
        threeChainComm 2 c threeChainMid ↔ threeChainMid ≤ c := by
  refine ⟨fun h ↦ ?_, fun hle ↦ processTraceEquiv_iff.mpr fun j hj ↦ ?_⟩
  · have hr := (rightTraceEquiv_iff_forall.mp
      ((processTraceEquiv_iff.mp h) 0 (by decide)).2 threeChainMin).mpr
        ((commClosure_threeChain_iff 0 2 threeChainMin threeChainMid).mpr
          (Or.inl ⟨rfl, rfl, rfl, le_rfl⟩))
    rcases (commClosure_threeChain_iff 0 2 threeChainMin c).mp hr with
        ⟨_, _, _, hc⟩ | ⟨_, h2⟩ | ⟨h0, _⟩
    · exact hc
    · omega
    · omega
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      exact ⟨leftTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff],
        rightTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff, hle]⟩

private lemma processTraceEquiv_threeChainComm_two_min_iff {c : Set.Icc (0 : ℝ) 1} :
    processTraceEquiv (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
        threeChainComm 2 c threeChainMin ↔ c < threeChainMid := by
  have hmin_lt : threeChainMin < threeChainMid := by change (0 : ℝ) < 1 / 2; norm_num
  refine ⟨fun h ↦ not_le.mp fun hle ↦ not_le_of_gt hmin_lt
    (processTraceEquiv_threeChainComm_two_mid_iff.mp
      (processTraceEquiv_trans (processTraceEquiv_symm h)
        (processTraceEquiv_threeChainComm_two_mid_iff.mpr hle))),
    fun hlt ↦ processTraceEquiv_iff.mpr fun j hj ↦ ?_⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    exact ⟨leftTraceEquiv_iff_forall.mpr fun _ ↦ by simp [commClosure_threeChain_iff],
      rightTraceEquiv_iff_forall.mpr fun _ ↦ by
        simp [commClosure_threeChain_iff, not_le_of_gt hlt, not_le_of_gt hmin_lt]⟩

/-- Quotient causal event carrier for `threeChainComm`. -/
abbrev ThreeChainQuotEvent : Type :=
  CausalEvent
    (ProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
    (quotientProcessComm (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)

/-- Enumeration map sending `Fin 5` (`0 ↔ ȳ₁`, `1 ↔ x̄₁`, `2 ↔ x̄₂`, `3 ↔ ȳ₃`, `4 ↔ x̄₃`) to the
five quotient events of `threeChainComm`. -/
noncomputable def threeChainQuotFwd : Fin 5 → ThreeChainQuotEvent
  | ⟨0, _⟩ => toCausalEvent _ _ ⟨0, mkProcessTraceQuotient _ 0 threeChainMin⟩
  | ⟨1, _⟩ => toCausalEvent _ _ ⟨0, mkProcessTraceQuotient _ 0 threeChainMax⟩
  | ⟨2, _⟩ => toCausalEvent _ _ ⟨1, mkProcessTraceQuotient _ 1 threeChainMax⟩
  | ⟨3, _⟩ => toCausalEvent _ _ ⟨2, mkProcessTraceQuotient _ 2 threeChainMin⟩
  | ⟨_ + 4, _⟩ => toCausalEvent _ _ ⟨2, mkProcessTraceQuotient _ 2 threeChainMid⟩

private lemma bijective_threeChainQuotFwd : Function.Bijective threeChainQuotFwd := by
  let toCE := toCausalEvent
    (ProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
    (quotientProcessComm (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
  let π := mkProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm
  have fin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have fin5_cases : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  refine ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
  · have hinj := toCE.symm.congr_arg hij
    have h01 : π 0 threeChainMin ≠ π 0 threeChainMax := fun h ↦ by
      have hv := congrArg Subtype.val (processTraceEquiv_threeChainComm_zero_min_iff.mp
        (mkProcessTraceQuotient_eq_iff.mp h.symm))
      change (1 : ℝ) = 0 at hv; norm_num at hv
    have h34 : π 2 threeChainMin ≠ π 2 threeChainMid := fun h ↦ by
      have hle := processTraceEquiv_threeChainComm_two_mid_iff.mp
        (mkProcessTraceQuotient_eq_iff.mp h)
      change (1 / 2 : ℝ) ≤ 0 at hle; norm_num at hle
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [threeChainQuotFwd, toCE, Equiv.symm_apply_apply] at hinj
    all_goals first
      | rfl
      | (have hf := congrArg (fun p ↦ (p.1 : ℕ)) hinj; dsimp at hf; omega)
      | exact False.elim (h01 (Sigma.mk.inj_iff.mp hinj |>.2 |> eq_of_heq))
      | exact False.elim (h01 (Sigma.mk.inj_iff.mp hinj |>.2 |> eq_of_heq).symm)
      | exact False.elim (h34 (Sigma.mk.inj_iff.mp hinj |>.2 |> eq_of_heq))
      | exact False.elim (h34 (Sigma.mk.inj_iff.mp hinj |>.2 |> eq_of_heq).symm)
  · rcases hp : toCE.symm q with ⟨i, qx⟩
    have hq : q = toCE ⟨i, qx⟩ := by rw [← hp, toCE.apply_symm_apply]
    rw [hq]; obtain ⟨x, rfl⟩ := mkProcessTraceQuotient_surjective _ i qx
    rcases fin3_cases i with rfl | rfl | rfl
    · by_cases hx : x = threeChainMin
      · exact ⟨0, by subst hx; rfl⟩
      · exact ⟨1, congrArg toCE (congrArg (Sigma.mk 0) (mkProcessTraceQuotient_eq_iff.mpr
          (processTraceEquiv_symm (processTraceEquiv_threeChainComm_zero_max_iff.mpr hx))))⟩
    · exact ⟨2, congrArg toCE (congrArg (Sigma.mk 1)
        (mkProcessTraceQuotient_eq_iff.mpr (processTraceEquiv_threeChainComm_one _ _)))⟩
    · by_cases hx : threeChainMid ≤ x
      · exact ⟨4, congrArg toCE (congrArg (Sigma.mk 2) (mkProcessTraceQuotient_eq_iff.mpr
          (processTraceEquiv_symm (processTraceEquiv_threeChainComm_two_mid_iff.mpr hx))))⟩
      · exact ⟨3, congrArg toCE (congrArg (Sigma.mk 2) (mkProcessTraceQuotient_eq_iff.mpr
          (processTraceEquiv_symm
            (processTraceEquiv_threeChainComm_two_min_iff.mpr (not_le.mp hx)))))⟩

/-- Explicit five-element bijection identifying `Fin 5` with `ThreeChainQuotEvent`. -/
noncomputable def threeChainQuotEquiv : Fin 5 ≃ ThreeChainQuotEvent :=
  Equiv.ofBijective threeChainQuotFwd (by exact bijective_threeChainQuotFwd)

private def fin5HasseLe (a b : Fin 5) : Bool :=
  (a == b) || (a == 0 && (b == 1 || b == 2 || b == 4)) || (a == 1 && b == 2) ||
    (a == 3 && (b == 4 || b == 2)) || (a == 4 && b == 2)

/-- First integer rank table $(2, 4, 5, 1, 3)$ on `Fin 5`. -/
def fin5Util1 : Fin 5 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 1 | ⟨_ + 4, _⟩ => 3

/-- Second integer rank table $(1, 2, 5, 3, 4)$ on `Fin 5`. -/
def fin5Util2 : Fin 5 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 3 | ⟨_ + 4, _⟩ => 4

/-- First bijective Richter--Peleg utility $u_1$ on `ThreeChainQuotEvent`. -/
noncomputable def threeChainQuotUtilOne (q : ThreeChainQuotEvent) : ℝ :=
  fin5Util1 (threeChainQuotEquiv.symm q)

theorem threeChainQuotUtilOne_def :
    threeChainQuotUtilOne = fun q ↦ (fin5Util1 (threeChainQuotEquiv.symm q) : ℝ) := by rfl

@[simp, grind =] theorem threeChainQuotUtilOne_apply (q : ThreeChainQuotEvent) :
    threeChainQuotUtilOne q = fin5Util1 (threeChainQuotEquiv.symm q) := by rfl

/-- Second bijective Richter--Peleg utility $u_2$ on `ThreeChainQuotEvent`. -/
noncomputable def threeChainQuotUtilTwo (q : ThreeChainQuotEvent) : ℝ :=
  fin5Util2 (threeChainQuotEquiv.symm q)

theorem threeChainQuotUtilTwo_def :
    threeChainQuotUtilTwo = fun q ↦ (fin5Util2 (threeChainQuotEquiv.symm q) : ℝ) := by rfl

@[simp, grind =] theorem threeChainQuotUtilTwo_apply (q : ThreeChainQuotEvent) :
    threeChainQuotUtilTwo q = fin5Util2 (threeChainQuotEquiv.symm q) := by rfl

private lemma bijOn_of_equiv_fin5 {α : Type*} (e : Fin 5 ≃ α) (g : Fin 5 → ℕ)
    (hg_range : ∀ i : Fin 5, g i ∈ Set.Icc 1 5) (hg_inj : Function.Injective g)
    (hg_surj : ∀ m ∈ Set.Icc 1 5, ∃ i : Fin 5, g i = m) :
    Set.BijOn (fun q : α ↦ (g (e.symm q) : ℝ)) Set.univ
      ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card α)) := by
  have hcard : Nat.card α = 5 := by rw [← Nat.card_congr e, Nat.card_fin]
  rw [hcard]
  refine ⟨fun q _ ↦ ⟨g (e.symm q), hg_range _, rfl⟩,
    fun q₁ _ q₂ _ h ↦ e.symm.injective (hg_inj (Nat.cast_injective h)), ?_⟩
  rintro _ ⟨m, hm, rfl⟩; obtain ⟨i, rfl⟩ := hg_surj m hm; exact ⟨e i, Set.mem_univ _, by simp⟩

/-- The two-element family `{threeChainQuotUtilOne, threeChainQuotUtilTwo}` is a bijective
Richter--Peleg multi-utility on `ThreeChainQuotEvent`. -/
theorem isBijectiveRichterPelegMultiUtility_threeChainQuot :
    IsBijectiveRichterPelegMultiUtility
      (Set.range ![threeChainQuotUtilOne, threeChainQuotUtilTwo]) := by
  let toCE := toCausalEvent
    (ProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
    (quotientProcessComm (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
  let π := mkProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm
  have heq_apply (i : Fin 5) : threeChainQuotEquiv i = threeChainQuotFwd i :=
    Equiv.ofBijective_apply _ _ i
  have hu1_eq (i : Fin 5) : threeChainQuotUtilOne (threeChainQuotEquiv i) = fin5Util1 i := by
    simp [threeChainQuotUtilOne]
  have hu2_eq (i : Fin 5) : threeChainQuotUtilTwo (threeChainQuotEquiv i) = fin5Util2 i := by
    simp [threeChainQuotUtilTwo]
  have hπ1 : π 1 threeChainMin = π 1 threeChainMax :=
    mkProcessTraceQuotient_eq_iff.mpr (processTraceEquiv_threeChainComm_one _ _)
  have hπ2 : π 2 threeChainMax = π 2 threeChainMid :=
    mkProcessTraceQuotient_eq_iff.mpr (processTraceEquiv_threeChainComm_two_mid_iff.mpr
      (by change (1 / 2 : ℝ) ≤ 1; norm_num))
  have h_edge_01 : threeChainQuotEquiv 0 < threeChainQuotEquiv 1 := by
    rw [heq_apply, heq_apply]; dsimp only [threeChainQuotFwd]; rw [toCausalEvent_lt_iff]
    refine causalPrecedence_of_lt (mkProcessTraceQuotient_lt_iff.mpr ⟨fun h ↦ ?_, ?_⟩)
    · have hv := congrArg Subtype.val (processTraceEquiv_threeChainComm_zero_min_iff.mp
        (processTraceEquiv_symm h))
      change (1 : ℝ) = 0 at hv; norm_num at hv
    · change (0 : ℝ) < 1; norm_num
  have h_edge_34 : threeChainQuotEquiv 3 < threeChainQuotEquiv 4 := by
    rw [heq_apply, heq_apply]; dsimp only [threeChainQuotFwd]; rw [toCausalEvent_lt_iff]
    refine causalPrecedence_of_lt (mkProcessTraceQuotient_lt_iff.mpr ⟨fun h ↦ ?_, ?_⟩)
    · have hle := processTraceEquiv_threeChainComm_two_mid_iff.mp h
      change (1 / 2 : ℝ) ≤ 0 at hle; norm_num at hle
    · change (0 : ℝ) < 1 / 2; norm_num
  have h_edge_04 : threeChainQuotEquiv 0 < threeChainQuotEquiv 4 := by
    rw [heq_apply, heq_apply]; dsimp only [threeChainQuotFwd]
    exact toCausalEvent_lt_iff.mpr (causalPrecedence_of_comm (by decide)
      (quotientProcessComm_of_rel (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  have h_edge_12 : threeChainQuotEquiv 1 < threeChainQuotEquiv 2 := by
    rw [heq_apply, heq_apply]; dsimp only [threeChainQuotFwd]
    change toCE ⟨0, π 0 threeChainMax⟩ < toCE ⟨1, π 1 threeChainMax⟩
    rw [← hπ1, toCausalEvent_lt_iff]
    exact causalPrecedence_of_comm (by decide)
      (quotientProcessComm_of_rel (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  have h_edge_42 : threeChainQuotEquiv 4 < threeChainQuotEquiv 2 := by
    rw [heq_apply, heq_apply]; dsimp only [threeChainQuotFwd]
    change toCE ⟨2, π 2 threeChainMid⟩ < toCE ⟨1, π 1 threeChainMax⟩
    rw [← hπ2, ← hπ1, toCausalEvent_lt_iff]
    exact causalPrecedence_of_comm (by decide)
      (quotientProcessComm_of_rel (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
  have fin5_cases : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  have h_hasse_imp (a b : Fin 5) (hab : fin5HasseLe a b = true) :
      threeChainQuotEquiv a ≤ threeChainQuotEquiv b := by
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> simp only [fin5HasseLe] at hab
    all_goals first
      | exact le_rfl | exact h_edge_01.le | exact (h_edge_01.trans h_edge_12).le
      | exact h_edge_04.le | exact h_edge_12.le | exact h_edge_34.le
      | exact (h_edge_34.trans h_edge_42).le | exact h_edge_42.le | nomatch hab
  have h_strict : ∀ p q,
      causalPrecedence
        (ProcessTraceQuotient (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm)
        (quotientProcessComm (X := fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm) p q →
      threeChainQuotUtilOne (toCE p) < threeChainQuotUtilOne (toCE q) ∧
        threeChainQuotUtilTwo (toCE p) < threeChainQuotUtilTwo (toCE q) := by
    let R := fun p q ↦ threeChainQuotUtilOne (toCE p) < threeChainQuotUtilOne (toCE q) ∧
      threeChainQuotUtilTwo (toCE p) < threeChainQuotUtilTwo (toCE q)
    have _ : IsTrans _ R := ⟨fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
    rw [causalPrecedence_le_iff]
    refine ⟨fun i qa qb hlt ↦ ?_, fun i j _ qa qb hcomm ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := mkProcessTraceQuotient_surjective _ i qa
      obtain ⟨b, rfl⟩ := mkProcessTraceQuotient_surjective _ i qb
      obtain ⟨hne, hab_lt⟩ := mkProcessTraceQuotient_lt_iff.mp hlt
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
      · have ha0 : a = threeChainMin := by
          by_contra ha0
          have hb0 : b ≠ threeChainMin := fun hb0 ↦ by subst hb0; exact not_le_of_gt hab_lt a.2.1
          exact hne (processTraceEquiv_trans
            (processTraceEquiv_threeChainComm_zero_max_iff.mpr ha0)
            (processTraceEquiv_symm (processTraceEquiv_threeChainComm_zero_max_iff.mpr hb0)))
        have hb0 : b ≠ threeChainMin := fun hb0 ↦ lt_irrefl a (ha0.trans hb0.symm ▸ hab_lt)
        subst ha0
        have hb_eq : toCE ⟨0, π 0 b⟩ = threeChainQuotEquiv 1 := by
          rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 0)
            (mkProcessTraceQuotient_eq_iff.mpr
              (processTraceEquiv_threeChainComm_zero_max_iff.mpr hb0)))
        rw [show toCE ⟨0, π 0 threeChainMin⟩ = threeChainQuotEquiv 0 from (heq_apply 0).symm,
          hb_eq, hu1_eq, hu1_eq, hu2_eq, hu2_eq]; norm_num [fin5Util1, fin5Util2]
      · exact False.elim (hne (processTraceEquiv_threeChainComm_one a b))
      · have ha_lt : a < threeChainMid := by
          by_contra ha_ge; have ha_le := not_lt.mp ha_ge
          exact hne (processTraceEquiv_trans
            (processTraceEquiv_threeChainComm_two_mid_iff.mpr ha_le)
            (processTraceEquiv_symm
              (processTraceEquiv_threeChainComm_two_mid_iff.mpr (ha_le.trans hab_lt.le))))
        have hb_ge : threeChainMid ≤ b := by
          by_contra hb_lt
          exact hne (processTraceEquiv_trans
            (processTraceEquiv_threeChainComm_two_min_iff.mpr ha_lt)
            (processTraceEquiv_symm
              (processTraceEquiv_threeChainComm_two_min_iff.mpr (not_le.mp hb_lt))))
        have ha_eq : toCE ⟨2, π 2 a⟩ = threeChainQuotEquiv 3 := by
          rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 2)
            (mkProcessTraceQuotient_eq_iff.mpr
              (processTraceEquiv_threeChainComm_two_min_iff.mpr ha_lt)))
        have hb_eq : toCE ⟨2, π 2 b⟩ = threeChainQuotEquiv 4 := by
          rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 2)
            (mkProcessTraceQuotient_eq_iff.mpr
              (processTraceEquiv_threeChainComm_two_mid_iff.mpr hb_ge)))
        rw [ha_eq, hb_eq, hu1_eq, hu1_eq, hu2_eq, hu2_eq]; norm_num [fin5Util1, fin5Util2]
    · obtain ⟨x, y, rfl, rfl, hP⟩ := quotientProcessComm_iff.mp hcomm
      rcases hP with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [show toCE ⟨0, π 0 threeChainMin⟩ = threeChainQuotEquiv 0 from (heq_apply 0).symm,
          show toCE ⟨2, π 2 threeChainMid⟩ = threeChainQuotEquiv 4 from (heq_apply 4).symm,
          hu1_eq, hu1_eq, hu2_eq, hu2_eq]; norm_num [fin5Util1, fin5Util2]
      · rw [show toCE ⟨0, π 0 threeChainMax⟩ = threeChainQuotEquiv 1 from (heq_apply 1).symm,
          show toCE ⟨1, π 1 threeChainMin⟩ = threeChainQuotEquiv 2 by
            rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 1) hπ1),
          hu1_eq, hu1_eq, hu2_eq, hu2_eq]; norm_num [fin5Util1, fin5Util2]
      · rw [show toCE ⟨2, π 2 threeChainMax⟩ = threeChainQuotEquiv 4 by
            rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 2) hπ2),
          show toCE ⟨1, π 1 threeChainMin⟩ = threeChainQuotEquiv 2 by
            rw [heq_apply]; exact congrArg toCE (congrArg (Sigma.mk 1) hπ1),
          hu1_eq, hu1_eq, hu2_eq, hu2_eq]; norm_num [fin5Util1, fin5Util2]
  have hrp1 : StrictMono threeChainQuotUtilOne := fun q₁ q₂ hlt ↦ by
    simpa [toCE] using (h_strict _ _ (causalEvent_lt_iff.mp hlt)).1
  have hrp2 : StrictMono threeChainQuotUtilTwo := fun q₁ q₂ hlt ↦ by
    simpa [toCE] using (h_strict _ _ (causalEvent_lt_iff.mp hlt)).2
  have h_iff : ∀ a b : Fin 5,
      fin5HasseLe a b = true ↔ fin5Util1 a ≤ fin5Util1 b ∧ fin5Util2 a ≤ fin5Util2 b := by decide
  refine isBijectiveRichterPelegMultiUtility_iff.mpr
    ⟨isRichterPelegMultiUtility_iff.mpr
      ⟨IsMultiUtility.of_forall_iff fun q₁ q₂ ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro hle _ ⟨⟨k, hk⟩, rfl⟩
    match k, hk with
    | 0, _ => exact hrp1.monotone hle
    | 1, _ => exact hrp2.monotone hle
  · intro hall
    obtain ⟨a, rfl⟩ := threeChainQuotEquiv.surjective q₁
    obtain ⟨b, rfl⟩ := threeChainQuotEquiv.surjective q₂
    have h1 : (fin5Util1 a : ℝ) ≤ fin5Util1 b := by
      simpa [hu1_eq] using hall threeChainQuotUtilOne ⟨0, rfl⟩
    have h2 : (fin5Util2 a : ℝ) ≤ fin5Util2 b := by
      simpa [hu2_eq] using hall threeChainQuotUtilTwo ⟨1, rfl⟩
    exact h_hasse_imp a b ((h_iff a b).mpr ⟨Nat.cast_le.mp h1, Nat.cast_le.mp h2⟩)
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    match k, hk with
    | 0, _ => exact isRichterPelegUtility_le_iff_strictMono.mpr hrp1
    | 1, _ => exact isRichterPelegUtility_le_iff_strictMono.mpr hrp2
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    match k, hk with
    | 0, _ =>
      exact bijOn_of_equiv_fin5 threeChainQuotEquiv fin5Util1 (by decide) (by decide)
        (fun m ⟨hm1, hm5⟩ ↦ by
          rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
            rfl | rfl | rfl | rfl | rfl <;> decide)
    | 1, _ =>
      exact bijOn_of_equiv_fin5 threeChainQuotEquiv fin5Util2 (by decide) (by decide)
        (fun m ⟨hm1, hm5⟩ ↦ by
          rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
            rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Explicit two-function Richter--Peleg multi-utility on the uncountable three-chain causal
partial order `CausalEvent (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm`. -/
theorem isRichterPelegMultiUtility_threeChain :
    IsRichterPelegMultiUtility
      (· ≤ · : CausalEvent (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm →
        CausalEvent (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm → Prop)
      (Set.range fun l : Fin 2 ↦ fun e ↦
        glueProcessMap
          (quasiFiniteUtility threeChainComm ![threeChainQuotUtilOne, threeChainQuotUtilTwo]
            (fun _ x ↦ ((x : ℝ) + 1) / 3) l)
          ((toCausalEvent _ threeChainComm).symm e)) := by
  refine isRichterPelegMultiUtility_quasiFiniteUtility
    isBijectiveRichterPelegMultiUtility_threeChainQuot
    (fun _ x ↦ ⟨by linarith [x.2.1], by linarith [x.2.2]⟩) (fun _ ↦ ?_)
  rw [representsTotalPreorder_le_iff_strictMono]
  intro x y hlt; change (x : ℝ) < (y : ℝ) at hlt; linarith

/-- Explicit two-function `IsCausalProcessRep` of the uncountable three-chain distributed
system. -/
theorem isCausalProcessRep_threeChain :
    IsCausalProcessRep (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) threeChainComm
      (quasiFiniteUtility threeChainComm ![threeChainQuotUtilOne, threeChainQuotUtilTwo]
        (fun _ x ↦ ((x : ℝ) + 1) / 3)) := by
  refine isCausalProcessRep_quasiFiniteUtility
    isBijectiveRichterPelegMultiUtility_threeChainQuot
    (fun _ x ↦ ⟨by linarith [x.2.1], by linarith [x.2.2]⟩) (fun _ ↦ ?_)
  rw [representsTotalPreorder_le_iff_strictMono]
  intro x y hlt; change (x : ℝ) < (y : ℝ) at hlt; linarith

end ThreeChainExample

end Papers.arxiv_2306_16888
