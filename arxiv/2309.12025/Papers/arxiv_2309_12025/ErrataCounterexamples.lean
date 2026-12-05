module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12025.LinearApprox
public import Papers.arxiv_2309_12025.RobustLinearApprox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Section IV Literal Pseudocode and Statement Discrepancies

Formalizes concrete finite counterexamples on canonical `Optimization.KSubpartition` carriers for
the three repairable Section IV discrepancies documented in `README.md#formalization-notes`
against `KSE.tex` (`arXiv:2309.12025v1`):

1. **Algorithm 1 Line 3 (`laaLiteral_counterexample`)**: choosing
   $i_e = \arg\max_{i \in [k]} f((e, i))$ instead of maximizing marginal gain
   $\Delta_{(e, i)} f(\mathbf{x})$ violates Lemma 3, Lemma 4, and Theorem 1 simultaneously.
2. **Algorithm 2 Line 2 (`rlaLiteralGrid_counterexample`)**: the unscaled grid
   $\{(1+\varepsilon)^i : i \in \mathbb{N},\, \Gamma \le (1+\varepsilon)^i \le 19\Gamma\}$ is empty
   whenever $19\Gamma < 1$, causing literal Algorithm 2 to violate the $(1/5 - \varepsilon)$
   approximation guarantee.
3. **Lemma 5 (`rlaLemma5Literal_counterexample`)**: omitting the cost factor $c(o)$ in the
   rejection condition $\tau_v \le \Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o})$ makes the
   literal Lemma 5 implication false on a valid $\mathsf{kSMK}$ instance.
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function Optimization
open scoped BigOperators

section LiteralLAA

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Literal step of Algorithm 1 with Line 3 choosing $i_e = \arg\max_{i \in [k]} f((e, i))$. -/
noncomputable def laaLiteralStep (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (st : LaaState k V) (e : V) : LaaState k V := by
  classical
  exact let i := argmaxFin (by omega) fun j : Fin k ↦ f (kSingleton e j)
    let cand := kSingleton e i
    let s1' := if f st.s1 < f cand then cand else st.s1
    if c e ≤ B / 2 then
      let x := kOfPairs st.pairs
      { pairs := if c e * f x / B ≤ marginalGain f e i x then st.pairs ++ [(e, i)] else st.pairs,
        s1 := s1', loopQueries := st.loopQueries + k + 1 }
    else { pairs := st.pairs, s1 := s1', loopQueries := st.loopQueries + k }

/-- Single-pass loop execution of the literal Algorithm 1 pseudocode. -/
noncomputable def laaLiteralRun (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : LaaState k V :=
  stream.foldl (laaLiteralStep f c B hk) ⟨[], ⊥, 0⟩

/-- Full literal Algorithm 1 using the singleton coordinate choice from Line 3. -/
noncomputable def laaLiteral (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : LaaResult k V := by
  classical
  exact let st := laaLiteralRun f c B hk stream
    let x := kOfPairs st.pairs
    let x' := laaSuffix c B st.pairs
    { finalPairs := st.pairs, s1 := st.s1, x := x, suffix := x',
      output := if f st.s1 < f x' then x' else st.s1, loopQueries := st.loopQueries,
      totalQueries := st.loopQueries + if B < kCost c x then 1 else 0 }

@[simp]
theorem laaLiteral_x (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laaLiteral f c B hk s).x = kOfPairs (laaLiteralRun f c B hk s).pairs := by rfl

@[simp]
theorem laaLiteral_suffix (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laaLiteral f c B hk s).suffix = laaSuffix c B (laaLiteralRun f c B hk s).pairs := by rfl

private noncomputable def ceFun (x : KSet 2 (Fin 25)) : ℝ :=
  (if (x.parts 0).Nonempty then (11 / 10 : ℝ) else 0) + (x.parts 1).card

private theorem ceFun_isKSubmodular : IsKSubmodular ceFun := by
  intro x y
  let g (S : Finset (Fin 25)) : ℝ := if S.Nonempty then (11 / 10 : ℝ) else 0
  have h0_sub :
      g ((x ⊓ y).parts 0) + g ((x.sqcup y).parts 0) ≤ g (x.parts 0) + g (y.parts 0) := by
    have hm : ((x ⊓ y).parts 0).Nonempty → (x.parts 0).Nonempty ∧ (y.parts 0).Nonempty :=
      fun ⟨e, he⟩ ↦ ⟨⟨e, (Finset.mem_inter.mp (KSubpartition.inf_parts x y 0 ▸ he)).1⟩,
        ⟨e, (Finset.mem_inter.mp (KSubpartition.inf_parts x y 0 ▸ he)).2⟩⟩
    have hj : ((x.sqcup y).parts 0).Nonempty → (x.parts 0).Nonempty ∨ (y.parts 0).Nonempty :=
      fun ⟨e, he⟩ ↦ (KSubpartition.mem_sqcup_parts_iff.mp he).1.imp (⟨e, ·⟩) (⟨e, ·⟩)
    dsimp only [g]
    by_cases h1 : ((x ⊓ y).parts 0).Nonempty <;> by_cases h2 : ((x.sqcup y).parts 0).Nonempty <;>
      by_cases h3 : (x.parts 0).Nonempty <;> by_cases h4 : (y.parts 0).Nonempty <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      first | exact False.elim (h3 (hm h1).1) | exact False.elim (h4 (hm h1).2) |
        exact False.elim ((hj h2).elim h3 h4) | norm_num
  have hle := Finset.card_le_card (show (x.sqcup y).parts 1 ⊆ x.parts 1 ∪ y.parts 1 from
    fun e he ↦ (KSubpartition.mem_sqcup_parts_iff.mp he).1.elim
      (Finset.mem_union_left _) (Finset.mem_union_right _))
  have h1_real : (((x ⊓ y).parts 1).card : ℝ) + (((x.sqcup y).parts 1).card : ℝ) ≤
      ((x.parts 1).card : ℝ) + ((y.parts 1).card : ℝ) := by
    norm_cast
    have := Finset.card_inter_add_card_union (x.parts 1) (y.parts 1)
    rw [KSubpartition.inf_parts]; omega
  change g ((x ⊓ y).parts 0) + _ + (g ((x.sqcup y).parts 0) + _) ≤
    g (x.parts 0) + _ + (g (y.parts 0) + _)
  linarith

private theorem ceFun_argmax_eq_zero (e : Fin 25) :
    argmaxFin (by omega) (fun j : Fin 2 ↦ ceFun (kSingleton e j)) = 0 := by
  have hle := le_argmaxFin (by omega) (fun j : Fin 2 ↦ ceFun (kSingleton e j)) 0
  set i := argmaxFin (by omega) (fun j : Fin 2 ↦ ceFun (kSingleton e j))
  by_contra hne
  rw [show i = 1 from Fin.ext (by have := i.isLt; omega)] at hle
  linarith [show ceFun (kSingleton e 0) = 11 / 10 by simp [ceFun],
    show ceFun (kSingleton e 1) = 1 by simp [ceFun]]

/-- **Counterexample to literal Algorithm 1 Line 3**: Choosing
$i_e = \arg\max_{i \in [k]} f((e, i))$ instead of maximizing marginal gain
$\Delta_{(e,i)} f(\mathbf{x})$ can violate Theorem 1 ($19 f(\mathbf{s}) < f(\mathbf{o})$),
Lemma 4 ($18 f(\mathbf{x}') < f(\mathbf{o})$), and Lemma 3 ($4 f(\mathbf{x}) <
f((\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x})$) simultaneously on a valid $\mathsf{kSMK}$
instance with $\mathrm{supp}(\mathbf{o}) \subseteq V_2$. -/
theorem laaLiteral_counterexample :
    ∃ (f : KSet 2 (Fin 25) → ℝ) (c : Fin 25 → ℝ) (B : ℝ) (stream : List (Fin 25))
      (o : KSet 2 (Fin 25)),
      IsKSubmodular f ∧ f ⊥ = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < B ∧
        (∀ e, 0 < c e ∧ c e ≤ B) ∧ stream.Nodup ∧ (∀ e, e ∈ stream) ∧
        IsKnapsackOptimal f c B o ∧ (∀ e ∈ o.supp, c e ≤ B / 2) ∧
        19 * f (laaLiteral f c B (by omega) stream).output < f o ∧
        18 * f (laaLiteral f c B (by omega) stream).suffix < f o ∧
        4 * f (laaLiteral f c B (by omega) stream).x <
          f ((o.sqcup (laaLiteral f c B (by omega) stream).x).sqcup
            (laaLiteral f c B (by omega) stream).x) := by
  let c : Fin 25 → ℝ := fun _ ↦ 1
  let B : ℝ := 50
  let stream : List (Fin 25) := List.finRange 25
  let o : KSet 2 (Fin 25) :=
    { parts := fun i ↦ if i = 0 then {0} else Finset.univ \ {0}
      pairwise_disjoint := fun i j hij ↦ by
        change Disjoint _ _
        fin_cases i <;> fin_cases j <;>
          first | exact False.elim (hij rfl) | exact disjoint_sdiff_self_right |
            exact disjoint_sdiff_self_left }
  have hf0 : ceFun ⊥ = 0 := by simp [ceFun]
  have hf_nn (x) : 0 ≤ ceFun x := by dsimp [ceFun]; split_ifs <;> positivity
  have ho_val : ceFun o = 251 / 10 := by
    dsimp [ceFun, o]
    rw [show (Finset.univ \ ({0} : Finset (Fin 25))).card = 24 by decide]
    simp; norm_num
  have ho_opt : IsKnapsackOptimal ceFun c B o := by
    rw [isKnapsackOptimal_def]; refine ⟨?_, fun y _ ↦ ?_⟩
    · rw [isKnapsackFeasible_iff, kCost_def]
      exact (by simp : ∑ _ ∈ o.supp, (1 : ℝ) = o.supp.card).trans_le
        ((Nat.cast_le.mpr (Finset.card_le_univ o.supp)).trans (by norm_num))
    · rw [ho_val]; dsimp [ceFun]
      by_cases hy0 : (y.parts 0).Nonempty
      · have hsum : (y.parts 0).card + (y.parts 1).card ≤ 25 := by
          rw [← Finset.card_union_of_disjoint
            (y.disjoint_parts_of_ne (by decide : (0 : Fin 2) ≠ 1))]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 25)
        have hy1_le : ((y.parts 1).card : ℝ) ≤ 24 := by
          exact_mod_cast (by have := Finset.Nonempty.card_pos hy0; omega : (y.parts 1).card ≤ 24)
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy0))]; linarith
      · have hy1_le : ((y.parts 1).card : ℝ) ≤ 25 := by
          exact_mod_cast (Finset.card_le_univ (y.parts 1)).trans_eq (Fintype.card_fin 25)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy0 h))]; linarith
  have hk2 : 2 ≤ (2 : ℕ) := le_rfl
  let s00 : KSet 2 (Fin 25) := kSingleton 0 0
  have hxs1 : kOfPairs [((0 : Fin 25), (0 : Fin 2))] = s00 := by simp [s00, kOfPairs_def]
  have hval_sing (e : Fin 25) : ceFun (kSingleton e 0) = 11 / 10 := by simp [ceFun]
  have hs00_val : ceFun s00 = 11 / 10 := hval_sing 0
  have hstep_init : (laaLiteralStep ceFun c B hk2 ⟨[], ⊥, 0⟩ 0).pairs = [(0, 0)] ∧
      (laaLiteralStep ceFun c B hk2 ⟨[], ⊥, 0⟩ 0).s1 = s00 := by
    dsimp only [laaLiteralStep, s00]
    rw [ceFun_argmax_eq_zero, kOfPairs_nil, hf0, hval_sing 0,
      show marginalGain ceFun (0 : Fin 25) 0 ⊥ = 11 / 10 by simp [marginalGain_def, ceFun]]
    split_ifs <;> simp_all [c, B] <;> norm_num at *
  have hstep_stay (st : LaaState 2 (Fin 25)) (e : Fin 25) (hps : st.pairs = [(0, 0)])
      (hs1 : st.s1 = s00) :
      (laaLiteralStep ceFun c B hk2 st e).pairs = [(0, 0)] ∧
        (laaLiteralStep ceFun c B hk2 st e).s1 = s00 := by
    dsimp only [laaLiteralStep]
    rw [ceFun_argmax_eq_zero, hps, hs1, hxs1, hs00_val, hval_sing e]
    have hmg : marginalGain ceFun e 0 s00 = 0 := by
      rw [marginalGain_def, hs00_val, ceFun,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨e, by simp [s00]⟩)),
        show (s00.assign 0 e).parts 1 = ∅ by simp [s00]]
      simp
    rw [hmg]; split_ifs <;> simp_all [c, B]; norm_num at *
  have hfold_stay (es : List (Fin 25)) (st : LaaState 2 (Fin 25)) (h1 : st.pairs = [(0, 0)])
      (h2 : st.s1 = s00) :
      (es.foldl (laaLiteralStep ceFun c B hk2) st).pairs = [(0, 0)] ∧
        (es.foldl (laaLiteralStep ceFun c B hk2) st).s1 = s00 := by
    induction es generalizing st with
    | nil => exact ⟨h1, h2⟩
    | cons a as ih => exact ih _ (hstep_stay st a h1 h2).1 (hstep_stay st a h1 h2).2
  have hrun : (laaLiteralRun ceFun c B hk2 stream).pairs = [(0, 0)] ∧
      (laaLiteralRun ceFun c B hk2 stream).s1 = s00 := by
    dsimp only [laaLiteralRun, stream]; rw [List.finRange_succ, List.foldl_cons]
    exact hfold_stay _ _ hstep_init.1 hstep_init.2
  have hx_eq : (laaLiteral ceFun c B hk2 stream).x = s00 := by rw [laaLiteral_x, hrun.1, hxs1]
  have hsuff_eq : (laaLiteral ceFun c B hk2 stream).suffix = s00 := by
    rw [laaLiteral_suffix, hrun.1, laaSuffix_eq_kOfPairs_of_feasible, hxs1]
    rw [isKnapsackFeasible_iff, hxs1, kCost_kSingleton]; norm_num [c, B]
  have hout_eq : (laaLiteral ceFun c B hk2 stream).output = s00 := by
    have hs' : laaSuffix c B (laaLiteralRun ceFun c B hk2 stream).pairs = s00 := hsuff_eq
    dsimp only [laaLiteral]; rw [hrun.2, hs']; split_ifs <;> rfl
  have hjoin_eq : (o.sqcup s00).sqcup s00 = o := by
    ext i e; rw [mem_sqcup_sqcup_self_parts]; fin_cases i <;> simp [o, s00]
  refine ⟨ceFun, c, B, stream, o, ceFun_isKSubmodular, hf0, hf_nn, by norm_num [B],
    fun _ ↦ by norm_num [c, B], List.nodup_finRange 25, List.mem_finRange, ho_opt, fun _ _ ↦
      by norm_num [c, B], ?_, ?_, ?_⟩ <;>
    simp only [hout_eq, hsuff_eq, hx_eq, hjoin_eq, hs00_val, ho_val] <;> norm_num

end LiteralLAA

section LiteralRLA

/-- Unscaled threshold grid
$A_{\mathrm{lit}} = \{(1 + \varepsilon)^i : i \in \mathbb{N},\, \Gamma \le (1 + \varepsilon)^i
\le 19 \Gamma\}$ written literally in Line 2 of Algorithm 2. -/
noncomputable def rlaLiteralThresholds (Γ ε : ℝ) : List ℝ := by
  classical
  exact if 0 < ε ∧ 1 ≤ 19 * Γ then
    let M := Nat.floor (Real.log (19 * Γ) / Real.log (1 + ε))
    ((List.range (M + 1)).filter fun i : ℕ ↦
      decide (Γ ≤ (1 + ε) ^ i ∧ (1 + ε) ^ i ≤ 19 * Γ)).map fun i : ℕ ↦ (1 + ε) ^ i
  else []

/-- Exact membership characterization of `rlaLiteralThresholds Γ ε` for $\varepsilon > 0$. -/
theorem mem_rlaLiteralThresholds_iff {Γ ε v : ℝ} (hε : 0 < ε) :
    v ∈ rlaLiteralThresholds Γ ε ↔
      ∃ i : ℕ, Γ ≤ (1 + ε) ^ i ∧ (1 + ε) ^ i ≤ 19 * Γ ∧ v = (1 + ε) ^ i := by
  classical
  dsimp only [rlaLiteralThresholds]; constructor
  · intro hv; split_ifs at hv with h
    · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
      rcases hv with ⟨i, ⟨_, hlo, hhi⟩, rfl⟩; exact ⟨i, hlo, hhi, rfl⟩
    · simp at hv
  · rintro ⟨i, hlo, hhi, rfl⟩
    have h19 : 1 ≤ 19 * Γ := (one_le_pow₀ (by linarith)).trans hhi
    rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨hε, h19⟩)]
    simp only [List.mem_map, List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hq_nn : 0 ≤ Real.log (19 * Γ) / Real.log (1 + ε) :=
      div_nonneg (Real.log_nonneg h19) hlog_pos.le
    refine ⟨i, ⟨(Nat.le_floor_iff hq_nn).mpr ?_, hlo, hhi⟩, rfl⟩
    rw [le_div_iff₀ hlog_pos, ← Real.log_pow,
      Real.log_le_log_iff (pow_pos (by linarith) i) (by linarith)]
    exact hhi

/-- Literal Algorithm 2 using `rlaLiteralThresholds Γ ε` from Line 2 and returning
`bestKSet f st.sMax cands` from Line 12. -/
noncomputable def rlaLiteral {k : ℕ} {V : Type*} [DecidableEq V] (f : KSet k V → ℝ)
    (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (stream : List V) : RlaResult k V :=
  let laaRes := laa f c B hk stream
  let Γ := f laaRes.output
  let thresholds := rlaLiteralThresholds Γ ε
  let st := rlaRun f c B hk thresholds stream
  let cands := st.candPairs.map kOfPairs
  { laaResult := laaRes, gamma := Γ, thresholds := thresholds, candPairs := st.candPairs,
    candidates := cands, sMax := st.sMax, output := bestKSet f st.sMax cands,
    loopQueries := st.loopQueries, totalQueries := laaRes.totalQueries + st.loopQueries }

/-- **Counterexample to the literal unscaled grid in Algorithm 2**: When $\mathrm{opt} < 1/19$,
$19 \Gamma \le 19\,\mathrm{opt} < 1$, so the unscaled grid
$\{(1+\varepsilon)^i : i \in \mathbb{N},\, \Gamma \le (1+\varepsilon)^i \le 19\Gamma\}$ is empty
and `rlaLiteral` fails the $(1/5 - \varepsilon)$ approximation guarantee. -/
theorem rlaLiteralGrid_counterexample :
    ∃ (f : KSet 2 (Fin 11) → ℝ) (c : Fin 11 → ℝ) (B ε : ℝ) (stream : List (Fin 11))
      (o : KSet 2 (Fin 11)),
      IsKSubmodular f ∧ f ⊥ = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < B ∧
        (∀ e, 0 < c e ∧ c e ≤ B) ∧ stream.Nodup ∧ (∀ e, e ∈ stream) ∧
        0 < ε ∧ ε < 1 / 5 ∧ IsKnapsackOptimal f c B o ∧
        (rlaLiteral f c B ε (by omega) stream).thresholds = [] ∧
        f (rlaLiteral f c B ε (by omega) stream).output = 1 / 300 ∧ f o = 11 / 300 ∧
        f (rlaLiteral f c B ε (by omega) stream).output < (1 / 5 - ε) * f o := by
  let f : KSet 2 (Fin 11) → ℝ :=
    fun x ↦ ((x.parts 0).card : ℝ) / 300 + ((x.parts 1).card : ℝ) / 300
  let c : Fin 11 → ℝ := fun _ ↦ 1
  let B : ℝ := 11
  let ε : ℝ := 1 / 10
  let stream : List (Fin 11) := List.finRange 11
  let o : KSet 2 (Fin 11) :=
    { parts := fun i ↦ if i = 0 then Finset.univ else ∅
      pairwise_disjoint := fun i j hij ↦ by
        change Disjoint _ _
        fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | simp }
  have hf_sub : IsKSubmodular f := by
    intro x y
    have hcard (i : Fin 2) : (((x ⊓ y).parts i).card : ℝ) + (((x.sqcup y).parts i).card : ℝ) ≤
        ((x.parts i).card : ℝ) + ((y.parts i).card : ℝ) := by
      have hsub : (x.sqcup y).parts i ⊆ x.parts i ∪ y.parts i := fun e he ↦
        (KSubpartition.mem_sqcup_parts_iff.mp he).1.elim
          (Finset.mem_union_left _) (Finset.mem_union_right _)
      have hle := Finset.card_le_card hsub
      have heq := Finset.card_inter_add_card_union (x.parts i) (y.parts i)
      norm_cast; rw [KSubpartition.inf_parts]; omega
    dsimp only [f]; linarith [hcard 0, hcard 1]
  have hf0 : f ⊥ = 0 := by simp [f]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by dsimp only [f]; positivity
  have ho_val : f o = 11 / 300 := by dsimp only [f, o]; simp [Fintype.card_fin]
  have ho_opt : IsKnapsackOptimal f c B o := by
    rw [isKnapsackOptimal_def]; refine ⟨?_, fun x _ ↦ ?_⟩
    · rw [isKnapsackFeasible_iff, kCost_def]
      have h2 : (o.supp.card : ℝ) ≤ 11 := by
        exact_mod_cast (Finset.card_le_univ o.supp).trans_eq (Fintype.card_fin 11)
      simpa [c, B] using h2
    · rw [ho_val]; dsimp only [f]
      have hsum : (x.parts 0).card + (x.parts 1).card ≤ 11 := by
        have hc := x.card_supp; rw [Fin.sum_univ_two] at hc
        exact hc.symm.trans_le ((Finset.card_le_univ x.supp).trans_eq (Fintype.card_fin 11))
      have hreal : ((x.parts 0).card : ℝ) + ((x.parts 1).card : ℝ) ≤ 11 := by exact_mod_cast hsum
      linarith
  have hk2 : 2 ≤ (2 : ℕ) := le_rfl
  have hlaa := laa_theorem1 hf_sub hf0 hf_nn (by norm_num [B])
    (fun _ ↦ by norm_num [c]) (fun _ ↦ by norm_num [c, B]) hk2
    (List.nodup_finRange 11) List.mem_finRange ho_opt
  set Γ := f (laa f c B hk2 stream).output
  have hΓ_le : Γ ≤ 11 / 300 := ho_val ▸ ((isKnapsackOptimal_def f c B o).mp ho_opt).2 _ hlaa.1
  have hgrid_empty : rlaLiteralThresholds Γ ε = [] := by
    classical
    dsimp only [rlaLiteralThresholds]
    exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]
  have hout_eq_sMax : (rlaLiteral f c B ε hk2 stream).output =
      (rlaRun f c B hk2 (rlaLiteralThresholds Γ ε) stream).sMax := by
    dsimp only [rlaLiteral]; rw [rlaRun_candPairs, hgrid_empty]; rfl
  have hsMax_inv := rlaRun_sMax_inv f c B hk2 (rlaLiteralThresholds Γ ε) stream
  have hf_sing (e : Fin 11) (i : Fin 2) : f (kSingleton e i) = 1 / 300 := by
    fin_cases i <;> simp [f]
  have hf_out : f (rlaLiteral f c B ε hk2 stream).output = 1 / 300 := by
    rw [hout_eq_sMax]; refine le_antisymm ?_ ?_
    · rcases hsMax_inv.1 with h0 | ⟨e, _, i, hsing⟩
      · rw [h0, hf0]; norm_num
      · rw [hsing, hf_sing]
    · rw [← hf_sing 0 0]; exact hsMax_inv.2 0 (List.mem_finRange 0) 0
  refine ⟨f, c, B, ε, stream, o, hf_sub, hf0, hf_nn, by norm_num [B],
    fun _ ↦ by norm_num [c, B], List.nodup_finRange 11, List.mem_finRange,
    by norm_num [ε], by norm_num [ε], ho_opt, hgrid_empty, hf_out, ho_val, ?_⟩
  rw [hf_out, ho_val]; norm_num [ε]

private theorem isKSubmodular_indicator_supp {k : ℕ} {V : Type*} [DecidableEq V]
    (e : V) {w : ℝ} (hw : 0 ≤ w) :
    IsKSubmodular (fun x : KSet k V ↦ if e ∈ x.supp then w else 0) := by
  intro x y
  have hm : e ∈ (x ⊓ y).supp → e ∈ x.supp ∧ e ∈ y.supp := fun h ↦ by
    rcases KSubpartition.mem_supp_iff.mp h with ⟨i, hi⟩
    rw [KSubpartition.inf_parts, Finset.mem_inter] at hi
    exact ⟨x.subset_supp i hi.1, y.subset_supp i hi.2⟩
  have hj : e ∈ (x.sqcup y).supp → e ∈ x.supp ∨ e ∈ y.supp :=
    fun h ↦ Finset.mem_union.mp (KSubpartition.supp_sqcup_subset x y h)
  by_cases hx : e ∈ x.supp <;> by_cases hy : e ∈ y.supp <;>
    by_cases h1 : e ∈ (x ⊓ y).supp <;> by_cases h2 : e ∈ (x.sqcup y).supp <;>
    simp only [hx, hy, h1, h2, ↓reduceIte] <;>
    first | exact False.elim (hx (hm h1).1) | exact False.elim (hy (hm h1).2) |
      exact False.elim ((hj h2).elim hx hy) | linarith

/-- **Counterexample to the literal unscaled condition in Lemma 5**: Replacing the repaired
condition $c(o)\tau_v \le \Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o})$ in Lemma 5 by the
unscaled condition $\tau_v \le \Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o})$ allows a valid
$\mathsf{kSMK}$ instance and grid value $v \in \mathrm{rlaThresholds}\ \Gamma\ \varepsilon$ where
the unscaled hypothesis holds vacuously while $3 f(\mathbf{s}_v) + c(\mathbf{o}) \tau_v <
f(\mathbf{o})$. -/
theorem rlaLemma5Literal_counterexample :
    ∃ (f : KSet 2 (Fin 2) → ℝ) (c : Fin 2 → ℝ) (B ε v : ℝ) (stream : List (Fin 2))
      (o : KSet 2 (Fin 2)),
      IsKSubmodular f ∧ f ⊥ = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < B ∧
        (∀ e, 0 < c e ∧ c e ≤ B) ∧ stream.Nodup ∧ (∀ e, e ∈ stream) ∧
        0 < ε ∧ ε < 1 / 5 ∧ IsKnapsackOptimal f c B o ∧
        v ∈ rlaThresholds (f (laa f c B (by omega) stream).output) ε ∧
        (¬ ∃ u ∈ o.supp \ (rlaCand f c B (by omega) v stream).supp, ∃ i : Fin 2,
          u ∈ o.parts i ∧
            rlaTau v B ≤ marginalGain f u i (rlaCandBefore f c B (by omega) v stream u) ∧
            B < kCost c (rlaCandBefore f c B (by omega) v stream u) + c u) ∧
        3 * f (rlaCand f c B (by omega) v stream) + kCost c o * rlaTau v B < f o := by
  let f0 : KSet 2 (Fin 2) → ℝ := fun x ↦ if (0 : Fin 2) ∈ x.supp then (6 / 25 : ℝ) else 0
  let f1 : KSet 2 (Fin 2) → ℝ := fun x ↦ if (1 : Fin 2) ∈ x.supp then (1 : ℝ) else 0
  let f : KSet 2 (Fin 2) → ℝ := fun x ↦ f0 x + f1 x
  let c : Fin 2 → ℝ := ![3 / 50, 1 / 20]
  let B : ℝ := 1 / 10
  let ε : ℝ := 1 / 10
  let v : ℝ := 1
  let stream : List (Fin 2) := [0, 1]
  let o : KSet 2 (Fin 2) := kSingleton 1 0
  have hf_sub : IsKSubmodular f := by
    intro x y
    have h0 := isKSubmodular_indicator_supp (k := 2) (0 : Fin 2) (w := 6 / 25) (by norm_num) x y
    have h1 := isKSubmodular_indicator_supp (k := 2) (1 : Fin 2) (w := 1) (by norm_num) x y
    dsimp only [f, f0, f1]; linarith
  have hf0 : f ⊥ = 0 := by simp [f, f0, f1]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by dsimp only [f, f0, f1]; split_ifs <;> norm_num
  have ho_val : f o = 1 := by dsimp only [f, f0, f1, o]; rw [supp_kSingleton]; norm_num
  have hc_pos_le : ∀ e : Fin 2, 0 < c e ∧ c e ≤ B := fun e ↦ by fin_cases e <;> norm_num [c, B]
  have ho_opt : IsKnapsackOptimal f c B o := by
    rw [isKnapsackOptimal_def]; refine ⟨?_, fun x hfeas ↦ ?_⟩
    · rw [isKnapsackFeasible_iff, kCost_kSingleton]; norm_num [c, B]
    · rw [ho_val]; dsimp only [f, f0, f1]
      by_cases hx0 : (0 : Fin 2) ∈ x.supp <;> by_cases hx1 : (1 : Fin 2) ∈ x.supp
      · exfalso; rw [isKnapsackFeasible_iff, kCost_def] at hfeas
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ x.supp := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hx0
          · exact (Finset.mem_singleton.mp ha') ▸ hx1
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ (hc_pos_le e).1.le
        rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hle
        norm_num [c, B] at hle hfeas; linarith
      · simp [hx0, hx1]; norm_num
      · simp [hx0, hx1]
      · simp [hx0, hx1]
  have hk2 : 2 ≤ (2 : ℕ) := le_rfl
  have hnd : stream.Nodup := by decide
  have hcov : ∀ e : Fin 2, e ∈ stream := fun e ↦ by fin_cases e <;> decide
  have hlaa_out : f (laa f c B hk2 stream).output = 1 := by
    have hlaa := laa_theorem1 hf_sub hf0 hf_nn (by norm_num [B])
      (fun e ↦ (hc_pos_le e).1) (fun e ↦ (hc_pos_le e).2) hk2 hnd hcov ho_opt
    refine le_antisymm (ho_val ▸ ((isKnapsackOptimal_def f c B o).mp ho_opt).2 _ hlaa.1) ?_
    refine le_trans ?_ (f_suffix_le_f_output f c B hk2 stream)
    rw [laa_suffix, show stream = ([] ++ [0]) ++ [1] from rfl, laaRun_append_singleton,
      laaRun_append_singleton, laaRun_nil]
    rcases laaStep_of_gt (f := f) (c := c) (B := B) hk2 ⟨[], ⊥, 0⟩
      (e := 0) (by norm_num [c, B]) with ⟨hp0, _⟩
    rcases laaStep_of_le (f := f) (c := c) (B := B) hk2
      (laaStep f c B hk2 ⟨[], ⊥, 0⟩ 0) (e := 1) (by norm_num [c, B]) with
      ⟨_, i1, _, ⟨hp1, _⟩ | ⟨_, hrej1⟩⟩
    · have hp1' : (laaStep f c B hk2 (laaStep f c B hk2 ⟨[], ⊥, 0⟩ 0) 1).pairs =
          [((1 : Fin 2), i1)] := by simpa [hp0] using hp1
      have hsing : kOfPairs [((1 : Fin 2), i1)] = kSingleton 1 i1 := by
        rw [show ([((1 : Fin 2), i1)] : List (Fin 2 × Fin 2)) = [] ++ [((1 : Fin 2), i1)]
          from rfl, kOfPairs_append_singleton, kOfPairs_nil, bot_assign]
      rw [hp1', laaSuffix_eq_kOfPairs_of_feasible]
      · rw [hsing]; dsimp only [f, f0, f1]; rw [supp_kSingleton]; norm_num
      · rw [isKnapsackFeasible_iff, hsing, kCost_kSingleton]; norm_num [c, B]
    · exfalso; rw [hp0, kOfPairs_nil, hf0, marginalGain_bot_of_map_bot hf0] at hrej1
      have : f (kSingleton 1 i1) = 1 := by
        dsimp only [f, f0, f1]; rw [supp_kSingleton]; norm_num
      rw [this] at hrej1; norm_num [c, B] at hrej1
  have hv_mem : v ∈ rlaThresholds (f (laa f c B hk2 stream).output) ε := by
    rw [hlaa_out, mem_rlaThresholds_iff (by norm_num) (by norm_num [ε])]
    exact ⟨0, by norm_num, by norm_num, by norm_num [v]⟩
  have htau_val : rlaTau v B = 4 := by rw [rlaTau_def]; norm_num [v, B]
  have hstep0_ex : ∃ i0 : Fin 2, rlaCandStep f c B hk2 v [] (0 : Fin 2) = [((0 : Fin 2), i0)] := by
    rcases rlaCandStep_cases f c B hk2 v [] 0 with ⟨iv, _, ⟨hacc, _, _⟩ | ⟨_, hrej⟩⟩
    · exact ⟨iv, hacc⟩
    · exfalso; apply hrej
      rw [kOfPairs_nil, kCost_bot, htau_val, marginalGain_bot_of_map_bot hf0]
      have hval : f (kSingleton 0 iv) = 6 / 25 := by
        dsimp only [f, f0, f1]; rw [supp_kSingleton]; norm_num
      rw [hval]; norm_num [c, B]
  rcases hstep0_ex with ⟨i0, hstep0⟩
  have hs0_eq : kOfPairs [((0 : Fin 2), i0)] = kSingleton 0 i0 := by
    rw [show ([((0 : Fin 2), i0)] : List (Fin 2 × Fin 2)) = [] ++ [((0 : Fin 2), i0)] from rfl,
      kOfPairs_append_singleton, kOfPairs_nil, bot_assign]
  have hstep1 : rlaCandStep f c B hk2 v [((0 : Fin 2), i0)] 1 = [((0 : Fin 2), i0)] := by
    rcases rlaCandStep_cases f c B hk2 v [((0 : Fin 2), i0)] 1 with
      ⟨_, _, ⟨_, hcost, _⟩ | ⟨hkeep, _⟩⟩
    · exfalso; rw [hs0_eq, kCost_kSingleton] at hcost; norm_num [c, B] at hcost
    · exact hkeep
  have hcand_sv : rlaCand f c B hk2 v stream = kSingleton 0 i0 := by
    rw [rlaCand_def, show stream = ([] ++ [0]) ++ [1] from rfl,
      rlaCandPairs_append_singleton, rlaCandPairs_append_singleton, rlaCandPairs_nil,
      hstep0, hstep1, hs0_eq]
  have hbef_1 : rlaCandBefore f c B hk2 v stream 1 = kSingleton 0 i0 := by
    have htw : stream.takeWhile (· ≠ (1 : Fin 2)) = [0] := by decide
    rw [rlaCandBefore_def, htw, rlaCand_def, show ([0] : List (Fin 2)) = [] ++ [0] from rfl,
      rlaCandPairs_append_singleton, rlaCandPairs_nil, hstep0, hs0_eq]
  have hno_unscaled : ¬ ∃ u ∈ o.supp \ (rlaCand f c B hk2 v stream).supp, ∃ i : Fin 2,
      u ∈ o.parts i ∧ rlaTau v B ≤ marginalGain f u i (rlaCandBefore f c B hk2 v stream u) ∧
      B < kCost c (rlaCandBefore f c B hk2 v stream u) + c u := by
    rintro ⟨u, huD, i, hui, htau_le, _⟩
    rw [hcand_sv, supp_kSingleton, supp_kSingleton] at huD
    have hu1 : u = 1 := Finset.mem_singleton.mp (Finset.mem_sdiff.mp huD).1; subst hu1
    have hi0_eq : i = 0 := (mem_kSingleton_parts.mp hui).1; subst hi0_eq
    rw [hbef_1, htau_val, marginalGain_def] at htau_le
    have : f ((kSingleton 0 i0).assign 0 1) - f (kSingleton 0 i0) = 1 := by
      dsimp only [f, f0, f1]; rw [KSubpartition.supp_assign, supp_kSingleton]; norm_num
    linarith
  have hsv_val : f (rlaCand f c B hk2 v stream) = 6 / 25 := by
    rw [hcand_sv]; dsimp only [f, f0, f1]; rw [supp_kSingleton]; norm_num
  have ho_cost : kCost c o = 1 / 20 := by dsimp only [o]; rw [kCost_kSingleton]; norm_num [c]
  refine ⟨f, c, B, ε, v, stream, o, hf_sub, hf0, hf_nn, by norm_num [B], hc_pos_le, hnd, hcov,
    by norm_num [ε], by norm_num [ε], ho_opt, hv_mem, hno_unscaled, ?_⟩
  rw [hsv_val, ho_cost, htau_val, ho_val]; norm_num

end LiteralRLA

end Papers.arxiv_2309_12025
