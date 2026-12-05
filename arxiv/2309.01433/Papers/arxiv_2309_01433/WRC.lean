module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "Lifting the
   Reasoning Level in Generic Weak Memory Verification (Extended Version)", arXiv:2309.01433,
   https://arxiv.org/abs/2309.01433. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01433.Rules
import Mathlib.Tactic.FinCases

/-!
# Correctness Proof of the Write-to-Read-Causality (WRC) Litmus Test

Formalizes Figure 1 (`fig:wrc`), the Section 3.2 axiom-level reasoning example, Tables 1–2
(`tab:local`, `tab:global`), and Lemma 5 (`th:proofoutline`) of Lara Bargmann and Heike Wehrheim,
*"Lifting the Reasoning Level in Generic Weak Memory Verification (Extended Version)"*
(`arXiv:2309.01433`).

## Main definitions

- `wrcPre`, `wrcPost`, `wrcP11`–`wrcP33`: the named assertions of the WRC proof outline in
  Figure 1 (`fig:wrc`), parameterized over distinct global variables `x ≠ y`, distinct local
  registers `r₁, r₂, r₃`, and distinct values `v₀ ≠ v₁` over the 3 threads `Fin 3`.
- `wrcOutline`: the full 3-thread `ProofOutline` of Figure 1 (`fig:wrc`).

## Main results

- `wrc_axiom_level_step`: direct axiom-level verification of the Section 3.2 step
  `{r₁ ≠ v₁ ∪ ⟨y = v₁⟩^S [x = v₁]_3} r₂ :=^RS_3 y {r₁ ≠ v₁ ∪ r₂ ≠ v₁ ∪ [x = v₁]_3}`.
- `wrc_proofOutline_valid` (**Lemma 5, `th:proofoutline`**): the WRC proof outline in Figure 1
  is valid (locally correct on all 5 commands of Table 1, globally correct on all 26 pairs of
  Table 2, and satisfies pre/post entailments) under the exact 11 axioms **C2**, **C3**, **C4**,
  **SV1**, **SV2**, **RW2**, **RW3**, **RW5**, **RW6**, **RW7**, and **MP** (together with
  `HasLocalSemantics`).
- `wrc_terminating_post`: end-to-end operational corollary — every terminating interleaved
  execution of WRC starting in `wrcPre` satisfies `r₁ ≠ v₁ ∨ r₂ ≠ v₁ ∨ r₃ = v₁`.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w s

section WRC

variable {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}
variable (TS : WeakMemoryTS (Fin 3) VarG VarL Val State)
variable (x y : VarG) (r₁ r₂ r₃ : VarL) (v₀ v₁ : Val)

/-- Thread 1 identifier (`0 : Fin 3`) in Figure 1 (`fig:wrc`). -/
abbrev wrcT1 : Fin 3 := 0

/-- Thread 2 identifier (`1 : Fin 3`) in Figure 1 (`fig:wrc`). -/
abbrev wrcT2 : Fin 3 := 1

/-- Thread 3 identifier (`2 : Fin 3`) in Figure 1 (`fig:wrc`). -/
abbrev wrcT3 : Fin 3 := 2

/-- Thread 1 and Thread 2 are distinct (`wrcT1 ≠ wrcT2`). -/
theorem wrcT1_ne_wrcT2 : wrcT1 ≠ wrcT2 := by decide

/-- Thread 2 and Thread 1 are distinct (`wrcT2 ≠ wrcT1`). -/
theorem wrcT2_ne_wrcT1 : wrcT2 ≠ wrcT1 := by decide

/-- Overall precondition of WRC (Figure 1):
`[x = 0]_1 ∩ [x = 0]_2 ∩ [y = 0]_3 ∩ r₁ = 0 ∩ r₂ = 0`. -/
def wrcPre : Set State :=
  TS.maxVal x v₀ wrcT1 ∩ TS.maxVal x v₀ wrcT2 ∩ TS.maxVal y v₀ wrcT3 ∩
    TS.evalLocal (LocalPred.eqVal r₁ v₀) ∩ TS.evalLocal (LocalPred.eqVal r₂ v₀)

/-- Assertion `P_{1,1}` of Thread 1 (Figure 1):
`[x = 0]_1 ∩ [x ≉ 1]_2 ∩ r₁ ≠ 1`. -/
def wrcP11 : Set State :=
  TS.maxVal x v₀ wrcT1 ∩ TS.impossibleVal x v₁ wrcT2 ∩ TS.evalLocal (LocalPred.neVal r₁ v₁)

/-- Assertion `P_{1,2}` of Thread 1 (Figure 1): `true`. -/
def wrcP12 : Set State := Set.univ

/-- Assertion `P_{2,1}` of Thread 2 (Figure 1):
`[y ≉ 1]_3 ∩ r₂ ≠ 1 ∩ ([x = 0]_2 ∪ ⟨x = 1⟩[x = 1]_2)`. -/
def wrcP21 : Set State :=
  TS.impossibleVal y v₁ wrcT3 ∩ TS.evalLocal (LocalPred.neVal r₂ v₁) ∩
    (TS.maxVal x v₀ wrcT2 ∪ TS.condObs x v₁ wrcT2)

/-- Assertion `P_{2,2}` of Thread 2 (Figure 1):
`[y ≉ 1]_3 ∩ r₂ ≠ 1 ∩ (r₁ ≠ 1 ∪ [x = 1]_2)`. -/
def wrcP22 : Set State :=
  TS.impossibleVal y v₁ wrcT3 ∩ TS.evalLocal (LocalPred.neVal r₂ v₁) ∩
    (TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.maxVal x v₁ wrcT2)

/-- Assertion `P_{2,3}` of Thread 2 (Figure 1): `true`. -/
def wrcP23 : Set State := Set.univ

/-- Assertion `P_{3,1}` of Thread 3 (Figure 1):
`r₁ ≠ 1 ∪ ⟨y = 1⟩^S [x = 1]_3`. -/
def wrcP31 : Set State :=
  TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.syncCondObs y v₁ x v₁ wrcT3

/-- Assertion `P_{3,2}` of Thread 3 (Figure 1):
`r₁ ≠ 1 ∪ r₂ ≠ 1 ∪ [x = 1]_3`. -/
def wrcP32 : Set State :=
  TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.evalLocal (LocalPred.neVal r₂ v₁) ∪
    TS.maxVal x v₁ wrcT3

/-- Assertion `P_{3,3}` and overall postcondition of WRC (Figure 1):
`r₁ ≠ 1 ∪ r₂ ≠ 1 ∪ r₃ = 1`. -/
def wrcPost : Set State :=
  TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.evalLocal (LocalPred.neVal r₂ v₁) ∪
    TS.evalLocal (LocalPred.eqVal r₃ v₁)

/-- Thread 1 outline of WRC (`1: x := 1`). -/
def wrcThread1 : ThreadOutline VarG VarL Val State where
  cmds := [.write x (LocalExpr.const v₁)]
  assn
    | ⟨0, _⟩ => wrcP11 TS x r₁ v₀ v₁
    | ⟨1, _⟩ => wrcP12

/-- Thread 2 outline of WRC (`2: r₁ := x ; 3: y :=^WS 1`). -/
def wrcThread2 : ThreadOutline VarG VarL Val State where
  cmds := [.read r₁ x, .writeSync y (LocalExpr.const v₁)]
  assn
    | ⟨0, _⟩ => wrcP21 TS x y r₂ v₀ v₁
    | ⟨1, _⟩ => wrcP22 TS x y r₁ r₂ v₁
    | ⟨2, _⟩ => wrcP23

/-- Thread 3 outline of WRC (`4: r₂ :=^RS y ; 5: r₃ := x`). -/
def wrcThread3 : ThreadOutline VarG VarL Val State where
  cmds := [.readSync r₂ y, .read r₃ x]
  assn
    | ⟨0, _⟩ => wrcP31 TS x y r₁ v₁
    | ⟨1, _⟩ => wrcP32 TS x r₁ r₂ v₁
    | ⟨2, _⟩ => wrcPost TS r₁ r₂ r₃ v₁

/-- Complete Owicki-Gries proof outline of the Write-to-Read-Causality litmus test
(Figure 1, `fig:wrc`). -/
def wrcOutline : ProofOutline (Fin 3) VarG VarL Val State where
  pre := wrcPre TS x y r₁ r₂ v₀
  post := wrcPost TS r₁ r₂ r₃ v₁
  threads
    | ⟨0, _⟩ => wrcThread1 TS x r₁ v₀ v₁
    | ⟨1, _⟩ => wrcThread2 TS x y r₁ r₂ v₀ v₁
    | ⟨2, _⟩ => wrcThread3 TS x y r₁ r₂ r₃ v₁

/-- Membership characterization for `wrcPre`. -/
theorem mem_wrcPre_iff {σ : State} :
    σ ∈ wrcPre TS x y r₁ r₂ v₀ ↔
      σ ∈ TS.maxVal x v₀ wrcT1 ∧ σ ∈ TS.maxVal x v₀ wrcT2 ∧ σ ∈ TS.maxVal y v₀ wrcT3 ∧
      TS.regVal σ r₁ = v₀ ∧ TS.regVal σ r₂ = v₀ := by
  simp [wrcPre, and_assoc]

/-! ### Section 3.2 axiom-level reasoning example -/

/-- Direct axiom-level verification of the Section 3.2 WRC local step
`{r₁ ≠ v₁ ∪ ⟨y = v₁⟩^S [x = v₁]_3} r₂ :=^RS_3 y {r₁ ≠ v₁ ∪ r₂ ≠ v₁ ∪ [x = v₁]_3}`
using `wlp` disjunctivity, monotonicity, and backward substitution. -/
theorem wrc_axiom_level_step [DecidableEq VarL] (hloc : TS.HasLocalSemantics) (hr₁₂ : r₁ ≠ r₂) :
    TS.HoareTriple (wrcP31 TS x y r₁ v₁) wrcT3 (.readSync r₂ y) (wrcP32 TS x r₁ r₂ v₁) := by
  rw [WeakMemoryTS.hoareTriple_readSync_iff]
  intro v
  have h1 : TS.evalLocal (LocalPred.neVal r₁ v₁) ⊆
      wlp (TS.trans wrcT3 (.rdRS y r₂ v)) (TS.evalLocal (LocalPred.neVal r₁ v₁)) := by
    have hsub := TS.subst_subset_wlp_readSync hloc wrcT3 y r₂ v (LocalPred.neVal r₁ v₁)
    rwa [LocalPred.subst_eq_of_not_mem_regs
      (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂.symm) v] at hsub
  have h2 : TS.syncCondObs y v₁ x v₁ wrcT3 ⊆
      wlp (TS.trans wrcT3 (.rdRS y r₂ v))
        (TS.evalLocal (LocalPred.neVal r₂ v₁) ∪ TS.maxVal x v₁ wrcT3) := by
    by_cases hv : v = v₁
    · subst hv
      intro σ hσ
      exact wlp_mono Set.Subset.rfl Set.subset_union_right
        ((TS.mem_syncCondObs_iff.mp hσ) r₂)
    · have hsub := TS.subst_subset_wlp_readSync hloc wrcT3 y r₂ v (LocalPred.neVal r₂ v₁)
      rw [LocalPred.subst_neVal_self_of_ne r₂ hv] at hsub
      intro σ _
      exact wlp_mono Set.Subset.rfl Set.subset_union_left (hsub (by simp))
  have hdisj :=
    (Set.union_subset_union h1 h2).trans (wlp_union_subset (TS.trans wrcT3 (.rdRS y r₂ v)) _ _)
  refine hdisj.trans (wlp_mono Set.Subset.rfl ?_)
  rintro σ (h | h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-! ### Helper lemmas for WRC local and global correctness (Tables 1 and 2) -/

private theorem wrc_local_t2_read [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hr₁₂ : r₁ ≠ r₂) (hv : v₀ ≠ v₁)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) :
    TS.HoareTriple (wrcP21 TS x y r₂ v₀ v₁) wrcT2 (.read r₁ x) (wrcP22 TS x y r₁ r₂ v₁) := by
  have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT2 (.read r₁ x)
      (TS.impossibleVal y v₁ wrcT3) := by
    simpa only [WeakMemoryTS.evalGlobal_impossible] using
      TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT2 r₁ x
  have hr2 : TS.HoareTriple (TS.evalLocal (LocalPred.neVal r₂ v₁)) wrcT2 (.read r₁ x)
      (TS.evalLocal (LocalPred.neVal r₂ v₁)) :=
    TS.rule_readReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂) wrcT2 x
  have hx0 : TS.HoareTriple (TS.maxVal x v₀ wrcT2) wrcT2 (.read r₁ x)
      (TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.maxVal x v₁ wrcT2) := by
    refine TS.rule_mono Set.Subset.rfl ?_ (TS.rule_read3 hloc x v₀ wrcT2 r₁)
    intro σ hσ
    left
    rw [WeakMemoryTS.mem_evalLocal, LocalPred.mem_neVal]
    have heq : TS.regVal σ r₁ = v₀ := LocalPred.mem_eqVal.mp (TS.mem_evalLocal.mp hσ)
    rw [heq]
    exact hv
  have hcond : TS.HoareTriple (TS.condObs x v₁ wrcT2) wrcT2 (.read r₁ x)
      (TS.evalLocal (LocalPred.neVal r₁ v₁) ∪ TS.maxVal x v₁ wrcT2) :=
    TS.rule_conRead1 hloc x v₁ wrcT2 r₁
  have hdisj := TS.rule_mono Set.Subset.rfl (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
    (TS.rule_disj hx0 hcond)
  exact TS.rule_conj (TS.rule_conj hy hr2) hdisj

private theorem wrc_local_t3_read1 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hr₁₂ : r₁ ≠ r₂) :
    TS.HoareTriple (wrcP31 TS x y r₁ v₁) wrcT3 (.readSync r₂ y) (wrcP32 TS x r₁ r₂ v₁) := by
  have hr1 := TS.rule_readSyncReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂.symm) wrcT3 y
  have hcon := TS.rule_conRead2 hloc y x v₁ v₁ wrcT3 r₂
  refine TS.rule_mono Set.Subset.rfl ?_ (TS.rule_disj hr1 hcon)
  rintro σ (h | h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem wrc_local_t3_read2 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    TS.HoareTriple (wrcP32 TS x r₁ r₂ v₁) wrcT3 (.read r₃ x) (wrcPost TS r₁ r₂ r₃ v₁) := by
  have hr1 := TS.rule_readReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₃.symm) wrcT3 x
  have hr2 := TS.rule_readReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₂₃.symm) wrcT3 x
  have hx := TS.rule_read3 hloc x v₁ wrcT3 r₃
  exact TS.rule_disj (TS.rule_disj hr1 hr2) hx

private theorem wrc_global_t1_p21 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y)
    (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7) :
    TS.HoareTriple (wrcP21 TS x y r₂ v₀ v₁ ∩ wrcP11 TS x r₁ v₀ v₁)
      wrcT1 (.write x (LocalExpr.const v₁)) (wrcP21 TS x y r₂ v₀ v₁) := by
  have hy := TS.rule_write1 hxy hC3 hSV1 v₁ wrcT1 wrcT3 (LocalExpr.const v₁)
  have hr2 := TS.rule_writeReg hloc (LocalPred.neVal r₂ v₁) wrcT1 x (LocalExpr.const v₁)
  have hcw : TS.HoareTriple (TS.impossibleVal x v₁ wrcT2 ∩ TS.maxVal x v₀ wrcT1)
      wrcT1 (.write x (LocalExpr.const v₁)) (TS.condObs x v₁ wrcT2) :=
    TS.rule_conWrite1 (fun _ _ ↦ rfl) (by decide)
      hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7
  have hcond := TS.rule_mono Set.Subset.rfl
    (Set.subset_union_right (s := TS.maxVal x v₀ wrcT2)) hcw
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_conj (TS.rule_conj hy hr2) hcond)
  rintro σ ⟨⟨⟨hyσ, hr2σ⟩, _⟩, ⟨⟨hx1, hximp⟩, _⟩⟩
  exact ⟨⟨hyσ, hr2σ⟩, ⟨hximp, hx1⟩⟩

private theorem wrc_global_t1_p22 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) :
    TS.HoareTriple (wrcP22 TS x y r₁ r₂ v₁ ∩ wrcP11 TS x r₁ v₀ v₁)
      wrcT1 (.write x (LocalExpr.const v₁)) (wrcP22 TS x y r₁ r₂ v₁) := by
  have hy := TS.rule_write1 hxy hC3 hSV1 v₁ wrcT1 wrcT3 (LocalExpr.const v₁)
  have hr2 := TS.rule_writeReg hloc (LocalPred.neVal r₂ v₁) wrcT1 x (LocalExpr.const v₁)
  have hr1 := TS.rule_mono Set.Subset.rfl
    (Set.subset_union_left (t := TS.maxVal x v₁ wrcT2))
    (TS.rule_writeReg hloc (LocalPred.neVal r₁ v₁) wrcT1 x (LocalExpr.const v₁))
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_conj (TS.rule_conj hy hr2) hr1)
  rintro σ ⟨⟨⟨hyσ, hr2σ⟩, _⟩, ⟨_, hr1σ⟩⟩
  exact ⟨⟨hyσ, hr2σ⟩, hr1σ⟩

private theorem wrc_global_t2_read_p11 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) :
    TS.HoareTriple (wrcP11 TS x r₁ v₀ v₁ ∩ wrcP21 TS x y r₂ v₀ v₁)
      wrcT2 (.read r₁ x) (wrcP11 TS x r₁ v₀ v₁) := by
  have hx0 : TS.HoareTriple (TS.maxVal x v₀ wrcT1) wrcT2 (.read r₁ x) (TS.maxVal x v₀ wrcT1) := by
    simpa only [WeakMemoryTS.evalGlobal_maxVal] using
      TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v₀ wrcT1) wrcT2 r₁ x
  have hximp : TS.HoareTriple (TS.impossibleVal x v₁ wrcT2) wrcT2 (.read r₁ x)
      (TS.impossibleVal x v₁ wrcT2) := by
    simpa only [WeakMemoryTS.evalGlobal_impossible] using
      TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible x v₁ wrcT2) wrcT2 r₁ x
  have hr1 : TS.HoareTriple (TS.impossibleVal x v₁ wrcT2) wrcT2 (.read r₁ x)
      (TS.evalLocal (LocalPred.neVal r₁ v₁)) :=
    TS.rule_read2 hloc x v₁ wrcT2 r₁
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_conj (TS.rule_conj hx0 hximp) hr1)
  rintro σ ⟨⟨⟨hx1, hximpσ⟩, _⟩, _⟩
  exact ⟨⟨hx1, hximpσ⟩, hximpσ⟩

private theorem wrc_global_t2_read_p31
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) :
    TS.HoareTriple (wrcP31 TS x y r₁ v₁ ∩ wrcP21 TS x y r₂ v₀ v₁)
      wrcT2 (.read r₁ x) (wrcP31 TS x y r₁ v₁) := by
  have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT2 (.read r₁ x)
      (TS.impossibleVal y v₁ wrcT3) := by
    simpa only [WeakMemoryTS.evalGlobal_impossible] using
      TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT2 r₁ x
  refine TS.rule_mono ?_
    ((TS.impossibleVal_subset_syncCondObs y v₁ x v₁ wrcT3).trans Set.subset_union_right) hy
  rintro σ ⟨_, ⟨⟨hyσ, _⟩, _⟩⟩
  exact hyσ

private theorem wrc_global_t2_write_p11 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2) :
    TS.HoareTriple (wrcP11 TS x r₁ v₀ v₁ ∩ wrcP22 TS x y r₁ r₂ v₁)
      wrcT2 (.writeSync y (LocalExpr.const v₁)) (wrcP11 TS x r₁ v₀ v₁) := by
  have hx0 := TS.rule_writeSync4 hxy.symm hC3 hSV1 hSV2 v₀ wrcT2 wrcT1 (LocalExpr.const v₁)
  have hximp := TS.rule_writeSync1 hxy.symm hC3 hSV1 v₁ wrcT2 wrcT2 (LocalExpr.const v₁)
  have hr1 := TS.rule_writeSyncReg hloc (LocalPred.neVal r₁ v₁) wrcT2 y (LocalExpr.const v₁)
  exact TS.rule_mono Set.inter_subset_left Set.Subset.rfl
    (TS.rule_conj (TS.rule_conj hx0 hximp) hr1)

private theorem wrc_global_t2_write_p31 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y) (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) (hMP : TS.AxiomMP) :
    TS.HoareTriple (wrcP31 TS x y r₁ v₁ ∩ wrcP22 TS x y r₁ r₂ v₁)
      wrcT2 (.writeSync y (LocalExpr.const v₁)) (wrcP31 TS x y r₁ v₁) := by
  have hr1 := TS.rule_writeSyncReg hloc (LocalPred.neVal r₁ v₁) wrcT2 y (LocalExpr.const v₁)
  have hcw : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3 ∩ TS.maxVal x v₁ wrcT2)
      wrcT2 (.writeSync y (LocalExpr.const v₁)) (TS.syncCondObs y v₁ x v₁ wrcT3) :=
    TS.rule_conWrite2 (fun _ _ ↦ rfl) (by decide) hxy.symm hC2 hC3 hSV1 hSV2 hRW2 hRW3 hMP
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_disj hr1 hcw)
  rintro σ ⟨_, ⟨⟨hy, _⟩, hr | hx⟩⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hy, hx⟩

private theorem wrc_global_t3_read1_p21 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) :
    TS.HoareTriple (wrcP21 TS x y r₂ v₀ v₁ ∩ wrcP31 TS x y r₁ v₁)
      wrcT3 (.readSync r₂ y) (wrcP21 TS x y r₂ v₀ v₁) := by
  have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT3 (.readSync r₂ y)
      (TS.impossibleVal y v₁ wrcT3) := by
    simpa only [WeakMemoryTS.evalGlobal_impossible] using
      TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT3 r₂ y
  have hr2 := TS.rule_readSync2 hloc y v₁ wrcT3 r₂
  have hx : TS.HoareTriple (TS.maxVal x v₀ wrcT2 ∪ TS.condObs x v₁ wrcT2) wrcT3 (.readSync r₂ y)
      (TS.maxVal x v₀ wrcT2 ∪ TS.condObs x v₁ wrcT2) := by
    simpa only [WeakMemoryTS.evalGlobal_or, WeakMemoryTS.evalGlobal_maxVal,
      WeakMemoryTS.evalGlobal_cond] using
      TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3
        (.or (.maxVal x v₀ wrcT2) (.cond x v₁ wrcT2)) wrcT3 r₂ y
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_conj (TS.rule_conj hy hr2) hx)
  rintro σ ⟨⟨⟨hyσ, _⟩, hxσ⟩, _⟩
  exact ⟨⟨hyσ, hyσ⟩, hxσ⟩

private theorem wrc_global_t3_read1_p22 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hr₁₂ : r₁ ≠ r₂)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3) :
    TS.HoareTriple (wrcP22 TS x y r₁ r₂ v₁ ∩ wrcP31 TS x y r₁ v₁)
      wrcT3 (.readSync r₂ y) (wrcP22 TS x y r₁ r₂ v₁) := by
  have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT3 (.readSync r₂ y)
      (TS.impossibleVal y v₁ wrcT3) := by
    simpa only [WeakMemoryTS.evalGlobal_impossible] using
      TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT3 r₂ y
  have hr2 := TS.rule_readSync2 hloc y v₁ wrcT3 r₂
  have hr1 := TS.rule_readSyncReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂.symm) wrcT3 y
  have hx : TS.HoareTriple (TS.maxVal x v₁ wrcT2) wrcT3 (.readSync r₂ y)
      (TS.maxVal x v₁ wrcT2) := by
    simpa only [WeakMemoryTS.evalGlobal_maxVal] using
      TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v₁ wrcT2) wrcT3 r₂ y
  refine TS.rule_mono ?_ Set.Subset.rfl (TS.rule_conj (TS.rule_conj hy hr2) (TS.rule_disj hr1 hx))
  rintro σ ⟨⟨⟨hyσ, _⟩, hrest⟩, _⟩
  exact ⟨⟨hyσ, hyσ⟩, hrest⟩

/-! ### Lemma 5 (`th:proofoutline`): Validity of the WRC proof outline -/

/-- **Lemma 5 (`th:proofoutline`)**: The WRC proof outline in Figure 1 (`fig:wrc`) is valid
(locally correct, globally correct, and satisfies initial/final assertion entailments) under the
axioms **C2**, **C3**, **C4**, **SV1**, **SV2**, **RW2**, **RW3**, **RW5**, **RW6**, **RW7**, and
**MP** (together with `HasLocalSemantics`). -/
theorem wrc_proofOutline_valid [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y) (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) (hv : v₀ ≠ v₁)
    (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7)
    (hMP : TS.AxiomMP) :
    TS.ValidProofOutline (wrcOutline TS x y r₁ r₂ r₃ v₀ v₁) where
  init_entails t := by
    fin_cases t
    · rintro σ ⟨⟨⟨⟨hx1, hx2⟩, _⟩, hr1⟩, _⟩
      refine ⟨⟨hx1, TS.definiteVal_subset_impossibleVal hv.symm
        (TS.maxVal_subset_definiteVal x v₀ wrcT2 hx2)⟩, ?_⟩
      rw [WeakMemoryTS.mem_evalLocal, LocalPred.mem_neVal]
      have h := LocalPred.mem_eqVal.mp (TS.mem_evalLocal.mp hr1)
      rw [h]; exact hv
    · rintro σ ⟨⟨⟨⟨_, hx2⟩, hy3⟩, _⟩, hr2⟩
      refine ⟨⟨TS.definiteVal_subset_impossibleVal hv.symm
        (TS.maxVal_subset_definiteVal y v₀ wrcT3 hy3), ?_⟩, Or.inl hx2⟩
      rw [WeakMemoryTS.mem_evalLocal, LocalPred.mem_neVal]
      have h := LocalPred.mem_eqVal.mp (TS.mem_evalLocal.mp hr2)
      rw [h]; exact hv
    · rintro σ ⟨⟨⟨⟨_, _⟩, _⟩, hr1⟩, _⟩
      left
      rw [WeakMemoryTS.mem_evalLocal, LocalPred.mem_neVal]
      have h := LocalPred.mem_eqVal.mp (TS.mem_evalLocal.mp hr1)
      rw [h]; exact hv
  post_entails := by
    intro σ hσ
    exact Set.mem_iInter.mp hσ wrcT3
  locallyCorrect t := by
    rw [WeakMemoryTS.locallyCorrect_iff]
    fin_cases t
    · intro i; fin_cases i
      exact TS.rule_true _ wrcT1 _
    · intro i; fin_cases i
      · exact wrc_local_t2_read TS x y r₁ r₂ v₀ v₁ hloc hr₁₂ hv hC3 hSV1 hSV2 hRW2 hRW3
      · exact TS.rule_true _ wrcT2 _
    · intro i; fin_cases i
      · exact wrc_local_t3_read1 TS x y r₁ r₂ v₁ hloc hr₁₂
      · exact wrc_local_t3_read2 TS x r₁ r₂ r₃ v₁ hloc hr₁₃ hr₂₃
  globallyCorrect := by
    rw [WeakMemoryTS.globallyCorrect_iff]
    intro t t' htt' j i
    fin_cases t <;> fin_cases t'
    · exact absurd rfl htt'
    · -- Thread 1 assertions vs Thread 2 commands
      fin_cases i
      · -- Command `r₁ :=_2 x`
        fin_cases j
        · exact wrc_global_t2_read_p11 TS x y r₁ r₂ v₀ v₁ hloc hC3 hSV1 hSV2 hRW2 hRW3
        · exact TS.rule_true _ wrcT2 _
      · -- Command `y :=^WS_2 1`
        fin_cases j
        · exact wrc_global_t2_write_p11 TS x y r₁ r₂ v₀ v₁ hloc hxy hC3 hSV1 hSV2
        · exact TS.rule_true _ wrcT2 _
    · -- Thread 1 assertions vs Thread 3 commands
      fin_cases i
      · -- Command `r₂ :=^RS_3 y`
        fin_cases j
        · have hx0 : TS.HoareTriple (TS.maxVal x v₀ wrcT1) wrcT3 (.readSync r₂ y)
              (TS.maxVal x v₀ wrcT1) := by
            simpa only [WeakMemoryTS.evalGlobal_maxVal] using
              TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v₀ wrcT1) wrcT3 r₂ y
          have hximp : TS.HoareTriple (TS.impossibleVal x v₁ wrcT2) wrcT3 (.readSync r₂ y)
              (TS.impossibleVal x v₁ wrcT2) := by
            simpa only [WeakMemoryTS.evalGlobal_impossible] using
              TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible x v₁ wrcT2) wrcT3 r₂ y
          have hr1 := TS.rule_readSyncReg hloc
            (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂.symm) wrcT3 y
          exact TS.rule_mono Set.inter_subset_left Set.Subset.rfl
            (TS.rule_conj (TS.rule_conj hx0 hximp) hr1)
        · exact TS.rule_true _ wrcT3 _
      · -- Command `r₃ :=_3 x`
        fin_cases j
        · have hx0 : TS.HoareTriple (TS.maxVal x v₀ wrcT1) wrcT3 (.read r₃ x)
              (TS.maxVal x v₀ wrcT1) := by
            simpa only [WeakMemoryTS.evalGlobal_maxVal] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v₀ wrcT1) wrcT3 r₃ x
          have hximp : TS.HoareTriple (TS.impossibleVal x v₁ wrcT2) wrcT3 (.read r₃ x)
              (TS.impossibleVal x v₁ wrcT2) := by
            simpa only [WeakMemoryTS.evalGlobal_impossible] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible x v₁ wrcT2) wrcT3 r₃ x
          have hr1 := TS.rule_readReg hloc
            (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₃.symm) wrcT3 x
          exact TS.rule_mono Set.inter_subset_left Set.Subset.rfl
            (TS.rule_conj (TS.rule_conj hx0 hximp) hr1)
        · exact TS.rule_true _ wrcT3 _
    · -- Thread 2 assertions vs Thread 1 commands
      fin_cases i
      fin_cases j
      · exact wrc_global_t1_p21 TS x y r₁ r₂ v₀ v₁ hloc hxy
          hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7
      · exact wrc_global_t1_p22 TS x y r₁ r₂ v₀ v₁ hloc hxy hC3 hSV1
      · exact TS.rule_true _ wrcT1 _
    · exact absurd rfl htt'
    · -- Thread 2 assertions vs Thread 3 commands
      fin_cases i
      · -- Command `r₂ :=^RS_3 y`
        fin_cases j
        · exact wrc_global_t3_read1_p21 TS x y r₁ r₂ v₀ v₁ hloc hC3 hSV1 hSV2 hRW2 hRW3
        · exact wrc_global_t3_read1_p22 TS x y r₁ r₂ v₁ hloc hr₁₂ hC3 hSV1 hSV2 hRW2 hRW3
        · exact TS.rule_true _ wrcT3 _
      · -- Command `r₃ :=_3 x`
        fin_cases j
        · have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT3 (.read r₃ x)
              (TS.impossibleVal y v₁ wrcT3) := by
            simpa only [WeakMemoryTS.evalGlobal_impossible] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT3 r₃ x
          have hr2 := TS.rule_readReg hloc
            (LocalPred.not_mem_regs_neVal (v := v₁) hr₂₃.symm) wrcT3 x
          have hx : TS.HoareTriple (TS.maxVal x v₀ wrcT2 ∪ TS.condObs x v₁ wrcT2)
              wrcT3 (.read r₃ x) (TS.maxVal x v₀ wrcT2 ∪ TS.condObs x v₁ wrcT2) := by
            simpa only [WeakMemoryTS.evalGlobal_or, WeakMemoryTS.evalGlobal_maxVal,
              WeakMemoryTS.evalGlobal_cond] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3
                (.or (.maxVal x v₀ wrcT2) (.cond x v₁ wrcT2)) wrcT3 r₃ x
          exact TS.rule_mono Set.inter_subset_left Set.Subset.rfl
            (TS.rule_conj (TS.rule_conj hy hr2) hx)
        · have hy : TS.HoareTriple (TS.impossibleVal y v₁ wrcT3) wrcT3 (.read r₃ x)
              (TS.impossibleVal y v₁ wrcT3) := by
            simpa only [WeakMemoryTS.evalGlobal_impossible] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.impossible y v₁ wrcT3) wrcT3 r₃ x
          have hr2 := TS.rule_readReg hloc
            (LocalPred.not_mem_regs_neVal (v := v₁) hr₂₃.symm) wrcT3 x
          have hr1 := TS.rule_readReg hloc
            (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₃.symm) wrcT3 x
          have hx : TS.HoareTriple (TS.maxVal x v₁ wrcT2) wrcT3 (.read r₃ x)
              (TS.maxVal x v₁ wrcT2) := by
            simpa only [WeakMemoryTS.evalGlobal_maxVal] using
              TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v₁ wrcT2) wrcT3 r₃ x
          exact TS.rule_mono Set.inter_subset_left Set.Subset.rfl
            (TS.rule_conj (TS.rule_conj hy hr2) (TS.rule_disj hr1 hx))
        · exact TS.rule_true _ wrcT3 _
    · -- Thread 3 assertions vs Thread 1 commands
      fin_cases i
      fin_cases j
      · exact TS.rule_mono (fun _ ⟨_, ⟨_, hr1⟩⟩ ↦ hr1) Set.subset_union_left
          (TS.rule_writeReg hloc (LocalPred.neVal r₁ v₁) wrcT1 x (LocalExpr.const v₁))
      · exact TS.rule_mono (fun _ ⟨_, ⟨_, hr1⟩⟩ ↦ hr1)
          (Set.subset_union_left.trans Set.subset_union_left)
          (TS.rule_writeReg hloc (LocalPred.neVal r₁ v₁) wrcT1 x (LocalExpr.const v₁))
      · exact TS.rule_mono (fun _ ⟨_, ⟨_, hr1⟩⟩ ↦ hr1)
          (Set.subset_union_left.trans Set.subset_union_left)
          (TS.rule_writeReg hloc (LocalPred.neVal r₁ v₁) wrcT1 x (LocalExpr.const v₁))
    · -- Thread 3 assertions vs Thread 2 commands
      fin_cases i
      · -- Command `r₁ :=_2 x`
        fin_cases j
        · exact wrc_global_t2_read_p31 TS x y r₁ r₂ v₀ v₁ hC3 hSV1 hSV2 hRW2 hRW3
        · exact TS.rule_mono (fun _ ⟨_, ⟨⟨_, hr2⟩, _⟩⟩ ↦ hr2)
            (Set.subset_union_right.trans Set.subset_union_left)
            (TS.rule_readReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂) wrcT2 x)
        · exact TS.rule_mono (fun _ ⟨_, ⟨⟨_, hr2⟩, _⟩⟩ ↦ hr2)
            (Set.subset_union_right.trans Set.subset_union_left)
            (TS.rule_readReg hloc (LocalPred.not_mem_regs_neVal (v := v₁) hr₁₂) wrcT2 x)
      · -- Command `y :=^WS_2 1`
        fin_cases j
        · exact wrc_global_t2_write_p31 TS x y r₁ r₂ v₁ hloc hxy hC2 hC3 hSV1 hSV2 hRW2 hRW3 hMP
        · exact TS.rule_mono (fun _ ⟨_, ⟨⟨_, hr2⟩, _⟩⟩ ↦ hr2)
            (Set.subset_union_right.trans Set.subset_union_left)
            (TS.rule_writeSyncReg hloc (LocalPred.neVal r₂ v₁) wrcT2 y (LocalExpr.const v₁))
        · exact TS.rule_mono (fun _ ⟨_, ⟨⟨_, hr2⟩, _⟩⟩ ↦ hr2)
            (Set.subset_union_right.trans Set.subset_union_left)
            (TS.rule_writeSyncReg hloc (LocalPred.neVal r₂ v₁) wrcT2 y (LocalExpr.const v₁))
    · exact absurd rfl htt'

/-- Operational corollary of Lemma 5 (`th:proofoutline`): in any memory model satisfying
`HasLocalSemantics` and the 11 axioms of Lemma 5, every terminating interleaved execution of the
WRC litmus test starting in `wrcPre` ends with `r₁ ≠ v₁ ∨ r₂ ≠ v₁ ∨ r₃ = v₁`. -/
theorem wrc_terminating_post [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (hxy : x ≠ y) (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) (hv : v₀ ≠ v₁)
    (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7)
    (hMP : TS.AxiomMP)
    {σ₀ : State} (hpre : σ₀ ∈ wrcPre TS x y r₁ r₂ v₀)
    {trace : List (Fin 3 × ℕ)} {pc : Fin 3 → ℕ} {σ : State}
    (hmtr : ((wrcOutline TS x y r₁ r₂ r₃ v₀ v₁).interleavedLTS TS).MTr
      (fun _ ↦ 0, σ₀) trace (pc, σ))
    (hterm : ∀ t : Fin 3, pc t = ((wrcOutline TS x y r₁ r₂ r₃ v₀ v₁).threads t).cmds.length) :
    TS.regVal σ r₁ ≠ v₁ ∨ TS.regVal σ r₂ ≠ v₁ ∨ TS.regVal σ r₃ = v₁ := by
  have hval := wrc_proofOutline_valid TS x y r₁ r₂ r₃ v₀ v₁ hloc hxy hr₁₂ hr₁₃ hr₂₃ hv
    hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7 hMP
  have hpost := (wrcOutline TS x y r₁ r₂ r₃ v₀ v₁).terminating_post hval hpre hmtr hterm
  rcases hpost with (h1 | h2) | h3
  · exact Or.inl (LocalPred.mem_neVal.mp (TS.mem_evalLocal.mp h1))
  · exact Or.inr (Or.inl (LocalPred.mem_neVal.mp (TS.mem_evalLocal.mp h2)))
  · exact Or.inr (Or.inr (LocalPred.mem_eqVal.mp (TS.mem_evalLocal.mp h3)))

end WRC

end Papers.arxiv_2309_01433
