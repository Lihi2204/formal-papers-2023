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

public import Papers.arxiv_2309_01433.Axioms
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Proof Outlines, Owicki-Gries Soundness, and High-Level Proof Rules

Formalizes Section 3.2, Section 4 (`sec:rul`), Figures 5–8 (`fig:genrules`, `fig:fencerules`,
`fig:readrules`, `fig:writerules`), and the Appendix soundness proofs (`sec:proofs`) of Lara
Bargmann and Heike Wehrheim, *"Lifting the Reasoning Level in Generic Weak Memory Verification
(Extended Version)"* (`arXiv:2309.01433`).

## Main definitions

- `WeakMemoryTS.cmdRel`, `WeakMemoryTS.HoareTriple`: single-command transition semantics and Hoare
  triples `{P} com_t {Q}` (`P ⊆ wlp(cmdRel t com, Q)`).
- `ThreadOutline`, `ProofOutline`, `WeakMemoryTS.LocallyCorrect`, `WeakMemoryTS.GloballyCorrect`,
  `WeakMemoryTS.ValidProofOutline`: Owicki-Gries proof outlines (Definition 4, `def:correct`).
- `ProofOutline.interleavedLTS`: interleaved multi-thread operational semantics on `Cslib.LTS`.

## Main results

- `ProofOutline.invariant_of_mTr`, `ProofOutline.terminating_post`: operational Owicki-Gries
  soundness for valid proof outlines via `Cslib.LTS.MTr`.
- `WeakMemoryTS.general_rules_sound` (Theorem 1, `th:general`, Figure 5): soundness of `True`,
  `False`, `Mono`, `Conj`, `Disj`.
- `WeakMemoryTS.global_fence` (Lemma 3, `lem:globalfence`) and
  `WeakMemoryTS.fence_rules_sound` (Theorem 2, `th:fence`, Figure 6): soundness of `Fence1`,
  `Fence2`, `Fence3` (`Fence3` holds without `RW6`, generalizing Figure 6).
- `WeakMemoryTS.global_read` (Lemma 4, `lem:globalread`) and
  `WeakMemoryTS.read_rules_sound` (Theorem 3, `th:read`, Figure 7): soundness of `Read1`, `Read2`,
  `Read3`, `ConRead1`, `ConRead2`, `ReadReg`, `LocRead`.
- `WeakMemoryTS.write_rules_sound` (Theorem 4, `th:write`, Figure 8): soundness of `Write1`–
  `Write6`, `ConWrite1`, `ConWrite2` (`ConWrite2` holds without `RW6`, generalizing Figure 8),
  `WriteReg`.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w z s

namespace WeakMemoryTS

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}
variable (TS : WeakMemoryTS Tid VarG VarL Val State)

/-! ### Command semantics and Hoare triples (Section 3.2 & Section 4) -/

/-- State-to-state transition relation `cmdRel(t, com)` of an atomic command `com` executed by
thread `t`. -/
def cmdRel (t : Tid) : AtomCmd VarG VarL Val → SetRel State State
  | .skip => TS.transExt t .tau
  | .fnc => TS.trans t .fence
  | .locAssign r e => { p | (p.1, p.2) ∈ TS.transExt t (.locAssign r (e (TS.regVal p.1))) }
  | .read r x => { p | ∃ v : Val, (p.1, p.2) ∈ TS.trans t (.rd x r v) }
  | .readSync r x => { p | ∃ v : Val, (p.1, p.2) ∈ TS.trans t (.rdRS x r v) }
  | .write x e => { p | (p.1, p.2) ∈ TS.trans t (.wr x (e (TS.regVal p.1))) }
  | .writeSync x e => { p | (p.1, p.2) ∈ TS.trans t (.wrWS x (e (TS.regVal p.1))) }

/-- Hoare triple `{P} com_t {Q}` defined via weakest liberal precondition:
`P ⊆ wlp(cmdRel(t, com), Q)` (Section 3.2 & Section 4). -/
def HoareTriple (P : Set State) (t : Tid) (c : AtomCmd VarG VarL Val) (Q : Set State) : Prop :=
  P ⊆ wlp (TS.cmdRel t c) Q

/-- Characterization of `{P} fnc_t {Q}`. -/
theorem hoareTriple_fnc_iff {P Q : Set State} {t : Tid} :
    TS.HoareTriple P t .fnc Q ↔ P ⊆ wlp (TS.trans t .fence) Q :=
  Iff.rfl

/-- Characterization of `{P} r :=_t x {Q}`. -/
theorem hoareTriple_read_iff {P Q : Set State} {t : Tid} {r : VarL} {x : VarG} :
    TS.HoareTriple P t (.read r x) Q ↔ ∀ v : Val, P ⊆ wlp (TS.trans t (.rd x r v)) Q := by
  constructor
  · intro h v σ hσ σ' htr
    exact h hσ ⟨v, htr⟩
  · intro h σ hσ σ' ⟨v, htr⟩
    exact h v hσ htr

/-- Characterization of `{P} r :=^RS_t x {Q}`. -/
theorem hoareTriple_readSync_iff {P Q : Set State} {t : Tid} {r : VarL} {x : VarG} :
    TS.HoareTriple P t (.readSync r x) Q ↔ ∀ v : Val, P ⊆ wlp (TS.trans t (.rdRS x r v)) Q := by
  constructor
  · intro h v σ hσ σ' htr
    exact h hσ ⟨v, htr⟩
  · intro h σ hσ σ' ⟨v, htr⟩
    exact h v hσ htr

/-- Characterization of `{P} x :=_t e {Q}`. -/
theorem hoareTriple_write_iff {P Q : Set State} {t : Tid} {x : VarG} {e : LocalExpr VarL Val} :
    TS.HoareTriple P t (.write x e) Q ↔
      ∀ σ ∈ P, σ ∈ wlp (TS.trans t (.wr x (e (TS.regVal σ)))) Q :=
  Iff.rfl

/-- Characterization of `{P} x :=^WS_t e {Q}`. -/
theorem hoareTriple_writeSync_iff {P Q : Set State} {t : Tid} {x : VarG}
    {e : LocalExpr VarL Val} :
    TS.HoareTriple P t (.writeSync x e) Q ↔
      ∀ σ ∈ P, σ ∈ wlp (TS.trans t (.wrWS x (e (TS.regVal σ)))) Q :=
  Iff.rfl

/-- Characterization of `{P} r :=_t e {Q}`. -/
theorem hoareTriple_locAssign_iff {P Q : Set State} {t : Tid} {r : VarL}
    {e : LocalExpr VarL Val} :
    TS.HoareTriple P t (.locAssign r e) Q ↔
      ∀ σ ∈ P, σ ∈ wlp (TS.transExt t (.locAssign r (e (TS.regVal σ)))) Q :=
  Iff.rfl

/-! ### Backward substitution lemmas (Section 3.2) -/

/-- Backward substitution for unsynchronized reads: `L[r := v] ⊆ wlp(T(t, rd(x, r, v)), L)`. -/
theorem subst_subset_wlp_read [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (t : Tid) (x : VarG) (r : VarL) (v : Val) (L : LocalPred VarL Val) :
    TS.evalLocal (L.subst r v) ⊆ wlp (TS.trans t (.rd x r v)) (TS.evalLocal L) := by
  intro σ hσ σ' htr
  rw [mem_evalLocal, hloc.read_reg t x r v σ σ' htr]
  exact LocalPred.mem_subst.mp (TS.mem_evalLocal.mp hσ)

/-- Backward substitution for synchronized reads:
`L[r := v] ⊆ wlp(T(t, rd^RS(x, r, v)), L)` (Section 3.2). -/
theorem subst_subset_wlp_readSync [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (t : Tid) (x : VarG) (r : VarL) (v : Val) (L : LocalPred VarL Val) :
    TS.evalLocal (L.subst r v) ⊆ wlp (TS.trans t (.rdRS x r v)) (TS.evalLocal L) := by
  intro σ hσ σ' htr
  rw [mem_evalLocal, hloc.readSync_reg t x r v σ σ' htr]
  exact LocalPred.mem_subst.mp (TS.mem_evalLocal.mp hσ)

/-- Backward substitution for local assignments:
`L[r := v] ⊆ wlp(T_ext(t, r := v), L)`. -/
theorem subst_subset_wlp_locAssign [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (t : Tid) (r : VarL) (v : Val) (L : LocalPred VarL Val) :
    TS.evalLocal (L.subst r v) ⊆ wlp (TS.transExt t (.locAssign r v)) (TS.evalLocal L) := by
  intro σ hσ σ' htr
  rw [mem_evalLocal, hloc.locAssign_reg t r v σ σ' htr]
  exact LocalPred.mem_subst.mp (TS.mem_evalLocal.mp hσ)

/-! ### Theorem 1 (`th:general`, Figure 5): General proof rules -/

/-- **Figure 5 (`True`)**: `{P} com_t {true}`. -/
theorem rule_true (P : Set State) (t : Tid) (c : AtomCmd VarG VarL Val) :
    TS.HoareTriple P t c Set.univ := by
  intro σ _ σ' _
  trivial

/-- **Figure 5 (`False`)**: `{false} com_t {P}`. -/
theorem rule_false (P : Set State) (t : Tid) (c : AtomCmd VarG VarL Val) :
    TS.HoareTriple ∅ t c P :=
  Set.empty_subset _

/-- **Figure 5 (`Mono`)**: strengthening preconditions and weakening postconditions preserves
Hoare triples. -/
theorem rule_mono {P₁ P₂ Q₁ Q₂ : Set State} {t : Tid} {c : AtomCmd VarG VarL Val}
    (hP : P₂ ⊆ P₁) (hQ : Q₁ ⊆ Q₂) (h : TS.HoareTriple P₁ t c Q₁) :
    TS.HoareTriple P₂ t c Q₂ :=
  hP.trans (h.trans (wlp_mono Set.Subset.rfl hQ))

/-- **Figure 5 (`Conj`)**: `{P₁} com_t {Q₁}` and `{P₂} com_t {Q₂}` imply
`{P₁ ∩ P₂} com_t {Q₁ ∩ Q₂}`. -/
theorem rule_conj {P₁ P₂ Q₁ Q₂ : Set State} {t : Tid} {c : AtomCmd VarG VarL Val}
    (h₁ : TS.HoareTriple P₁ t c Q₁) (h₂ : TS.HoareTriple P₂ t c Q₂) :
    TS.HoareTriple (P₁ ∩ P₂) t c (Q₁ ∩ Q₂) := by
  rw [HoareTriple, ← wlp_inter]
  exact Set.inter_subset_inter h₁ h₂

/-- **Figure 5 (`Disj`)**: `{P₁} com_t {Q₁}` and `{P₂} com_t {Q₂}` imply
`{P₁ ∪ P₂} com_t {Q₁ ∪ Q₂}`. -/
theorem rule_disj {P₁ P₂ Q₁ Q₂ : Set State} {t : Tid} {c : AtomCmd VarG VarL Val}
    (h₁ : TS.HoareTriple P₁ t c Q₁) (h₂ : TS.HoareTriple P₂ t c Q₂) :
    TS.HoareTriple (P₁ ∪ P₂) t c (Q₁ ∪ Q₂) :=
  (Set.union_subset_union h₁ h₂).trans (wlp_union_subset _ _ _)

/-- **Theorem 1 (`th:general`)**: All five general proof rules in Figure 5 (`True`, `False`,
`Mono`, `Conj`, `Disj`) are sound. -/
theorem general_rules_sound :
    (∀ P t c, TS.HoareTriple P t c Set.univ) ∧
    (∀ P t c, TS.HoareTriple ∅ t c P) ∧
    (∀ P₁ P₂ Q₁ Q₂ t c, P₂ ⊆ P₁ → Q₁ ⊆ Q₂ →
      TS.HoareTriple P₁ t c Q₁ → TS.HoareTriple P₂ t c Q₂) ∧
    (∀ P₁ P₂ Q₁ Q₂ t c,
      TS.HoareTriple P₁ t c Q₁ → TS.HoareTriple P₂ t c Q₂ →
      TS.HoareTriple (P₁ ∩ P₂) t c (Q₁ ∩ Q₂)) ∧
    (∀ P₁ P₂ Q₁ Q₂ t c,
      TS.HoareTriple P₁ t c Q₁ → TS.HoareTriple P₂ t c Q₂ →
      TS.HoareTriple (P₁ ∪ P₂) t c (Q₁ ∪ Q₂)) :=
  ⟨TS.rule_true, TS.rule_false, fun _ _ _ _ _ _ ↦ TS.rule_mono,
    fun _ _ _ _ _ _ ↦ TS.rule_conj, fun _ _ _ _ _ _ ↦ TS.rule_disj⟩

/-! ### Lemma 3 (`lem:globalfence`) and Theorem 2 (`th:fence`, Figure 6): Fence rules -/

/-- **Figure 6 (`Fence1`)**: Under `C3`, `SV1`, `SV2`, `{P} fnc_t {P}` for all `P ∈ 𝒢`. -/
theorem rule_fence1 (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (P : GlobalAssertion Tid VarG Val) (t : Tid) :
    TS.HoareTriple (TS.evalGlobal P) t .fnc (TS.evalGlobal P) :=
  TS.fence_stable hC3 hSV1 hSV2 P t

/-- **Lemma 3 (`lem:globalfence`)**: Under `C3`, `SV1`, `SV2`, fence actions are globally correct
for all `G ∈ 𝒢` and `P ∈ 𝒜`: `{G ∩ P} fnc_t {G}`. -/
theorem global_fence (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (G : GlobalAssertion Tid VarG Val) (P : Assertion Tid VarG VarL Val) (t : Tid) :
    TS.HoareTriple (TS.evalGlobal G ∩ TS.evalAssertion P) t .fnc (TS.evalGlobal G) :=
  TS.rule_mono Set.inter_subset_left Set.Subset.rfl (TS.rule_fence1 hC3 hSV1 hSV2 G t)

/-- **Figure 6 (`Fence2`)**: Under `FNC`, `{x_{↑t}} fnc_t {x_{↑t'}}`. -/
theorem rule_fence2 (hFNC : TS.AxiomFNC) (x : VarG) (t t' : Tid) :
    TS.HoareTriple (TS.maxView x t) t .fnc (TS.maxView x t') := by
  rw [hoareTriple_fnc_iff, maxView_eq_iInter, maxView_eq_iInter, ← wlp_iInter]
  refine Set.iInter_mono fun a ↦ ?_
  rw [← wlp_iInter]
  refine Set.iInter_mono fun _ ↦ (TS.axiomFNC_iff.mp hFNC) a t t'

/-- **Figure 6 (`Fence3`)**: Under `C2`, `C3`, `SV1`, `SV2`, `FNC`,
`{[x = v]_t} fnc_t {[x = v]_{t'}}`.
(Generalizes Figure 6 by showing `RW6` is not required.) -/
theorem rule_fence3 (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (hSV2 : TS.AxiomSV2) (hFNC : TS.AxiomFNC) (x : VarG) (v : Val) (t t' : Tid) :
    TS.HoareTriple (TS.maxVal x v t) t .fnc (TS.maxVal x v t') := by
  have h1 : TS.HoareTriple (TS.maxVal x v t) t .fnc (TS.maxView x t') :=
    TS.rule_mono (TS.maxVal_subset_maxView x v t) Set.Subset.rfl (TS.rule_fence2 hFNC x t t')
  have h2 : TS.HoareTriple (TS.maxVal x v t) t .fnc (TS.maxVal x v t) := by
    simpa only [evalGlobal_maxVal] using TS.rule_fence1 hC3 hSV1 hSV2 (.maxVal x v t) t
  have h12 : TS.HoareTriple (TS.maxVal x v t) t .fnc (TS.maxVal x v t ∩ TS.maxView x t') :=
    TS.rule_mono (Set.subset_inter Set.Subset.rfl Set.Subset.rfl)
      Set.Subset.rfl (TS.rule_conj h2 h1)
  exact TS.rule_mono Set.Subset.rfl (TS.maxVal_inter_maxView_subset hC2 x v t t') h12

/-- **Theorem 2 (`th:fence`)**: All three fence proof rules in Figure 6 (`Fence1`, `Fence2`,
`Fence3`) are sound. -/
theorem fence_rules_sound :
    (TS.AxiomC3 → TS.AxiomSV1 → TS.AxiomSV2 →
      ∀ P t, TS.HoareTriple (TS.evalGlobal P) t .fnc (TS.evalGlobal P)) ∧
    (TS.AxiomFNC →
      ∀ x t t', TS.HoareTriple (TS.maxView x t) t .fnc (TS.maxView x t')) ∧
    (TS.AxiomC2 → TS.AxiomC3 → TS.AxiomSV1 → TS.AxiomSV2 → TS.AxiomFNC →
      ∀ x v t t', TS.HoareTriple (TS.maxVal x v t) t .fnc (TS.maxVal x v t')) :=
  ⟨TS.rule_fence1, TS.rule_fence2, TS.rule_fence3⟩

/-! ### Lemma 4 (`lem:globalread`) and Theorem 3 (`th:read`, Figure 7): Read rules -/

/-- **Figure 7 (`Read1`)**: Under `C3`, `SV1`, `SV2`, `RW2`, `RW3`,
`{P} r :=_t x {P}` for all `P ∈ 𝒢`. -/
theorem rule_read1 (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (P : GlobalAssertion Tid VarG Val) (t : Tid) (r : VarL) (x : VarG) :
    TS.HoareTriple (TS.evalGlobal P) t (.read r x) (TS.evalGlobal P) := by
  rw [hoareTriple_read_iff]
  intro v
  exact TS.read_stable hC3 hSV1 hSV2 hRW2 hRW3 P t (Act.rd_mem_Rd x r v)

/-- Synchronized counterpart of `Read1`: under `C3`, `SV1`, `SV2`, `RW2`, `RW3`,
`{P} r :=^RS_t x {P}` for all `P ∈ 𝒢`. -/
theorem rule_readSync1 (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (P : GlobalAssertion Tid VarG Val) (t : Tid) (r : VarL) (x : VarG) :
    TS.HoareTriple (TS.evalGlobal P) t (.readSync r x) (TS.evalGlobal P) := by
  rw [hoareTriple_readSync_iff]
  intro v
  exact TS.read_stable hC3 hSV1 hSV2 hRW2 hRW3 P t (Act.rdRS_mem_Rd x r v)

/-- **Lemma 4 (`lem:globalread`)**: Under `C3`, `SV1`, `SV2`, `RW2`, `RW3`, unsynchronized read
actions are globally correct for all `G ∈ 𝒢` and `P ∈ 𝒜`: `{G ∩ P} r :=_t x {G}`. -/
theorem global_read (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (G : GlobalAssertion Tid VarG Val) (P : Assertion Tid VarG VarL Val)
    (t : Tid) (r : VarL) (x : VarG) :
    TS.HoareTriple (TS.evalGlobal G ∩ TS.evalAssertion P) t (.read r x) (TS.evalGlobal G) :=
  TS.rule_mono Set.inter_subset_left Set.Subset.rfl
    (TS.rule_read1 hC3 hSV1 hSV2 hRW2 hRW3 G t r x)

/-- Synchronized counterpart of Lemma 4 (`lem:globalread`): `{G ∩ P} r :=^RS_t x {G}`. -/
theorem global_readSync (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (G : GlobalAssertion Tid VarG Val) (P : Assertion Tid VarG VarL Val)
    (t : Tid) (r : VarL) (x : VarG) :
    TS.HoareTriple (TS.evalGlobal G ∩ TS.evalAssertion P) t (.readSync r x) (TS.evalGlobal G) :=
  TS.rule_mono Set.inter_subset_left Set.Subset.rfl
    (TS.rule_readSync1 hC3 hSV1 hSV2 hRW2 hRW3 G t r x)

/-- **Figure 7 (`Read2`)**: `{[x ≉ v]_t} r :=_t x {r ≠ v}`. -/
theorem rule_read2 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x : VarG) (v : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.impossibleVal x v t) t (.read r x) (TS.evalLocal (LocalPred.neVal r v)) := by
  rw [hoareTriple_read_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · subst hv
    exact False.elim ((TS.mem_impossibleVal_iff.mp hσ) (.rd x r v')
      (Act.rd_mem_RdOnVal x r v') htr)
  · rw [mem_evalLocal, LocalPred.mem_neVal, hloc.read_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv

/-- Synchronized counterpart of `Read2`: `{[x ≉ v]_t} r :=^RS_t x {r ≠ v}`. -/
theorem rule_readSync2 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x : VarG) (v : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.impossibleVal x v t) t (.readSync r x)
      (TS.evalLocal (LocalPred.neVal r v)) := by
  rw [hoareTriple_readSync_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · subst hv
    exact False.elim ((TS.mem_impossibleVal_iff.mp hσ) (.rdRS x r v')
      (Act.rdRS_mem_RdOnVal x r v') htr)
  · rw [mem_evalLocal, LocalPred.mem_neVal, hloc.readSync_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv

/-- **Figure 7 (`Read3`)**: `{[x = v]_t} r :=_t x {r = v}`. -/
theorem rule_read3 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x : VarG) (v : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.maxVal x v t) t (.read r x) (TS.evalLocal (LocalPred.eqVal r v)) := by
  rw [hoareTriple_read_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · rw [mem_evalLocal, LocalPred.mem_eqVal, hloc.read_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv
  · have himp : σ ∈ TS.impossibleVal x v' t :=
      TS.definiteVal_subset_impossibleVal hv (TS.maxVal_subset_definiteVal x v t hσ)
    exact False.elim ((TS.mem_impossibleVal_iff.mp himp) (.rd x r v')
      (Act.rd_mem_RdOnVal x r v') htr)

/-- Synchronized counterpart of `Read3`: `{[x = v]_t} r :=^RS_t x {r = v}`. -/
theorem rule_readSync3 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x : VarG) (v : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.maxVal x v t) t (.readSync r x) (TS.evalLocal (LocalPred.eqVal r v)) := by
  rw [hoareTriple_readSync_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · rw [mem_evalLocal, LocalPred.mem_eqVal, hloc.readSync_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv
  · have himp : σ ∈ TS.impossibleVal x v' t :=
      TS.definiteVal_subset_impossibleVal hv (TS.maxVal_subset_definiteVal x v t hσ)
    exact False.elim ((TS.mem_impossibleVal_iff.mp himp) (.rdRS x r v')
      (Act.rdRS_mem_RdOnVal x r v') htr)

/-- **Figure 7 (`ConRead1`)**: `{⟨x = v⟩ [x = v]_t} r :=_t x {r ≠ v ∪ [x = v]_t}`. -/
theorem rule_conRead1 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x : VarG) (v : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.condObs x v t) t (.read r x)
      (TS.evalLocal (LocalPred.neVal r v) ∪ TS.maxVal x v t) := by
  rw [hoareTriple_read_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · subst hv
    exact Or.inr ((TS.mem_condObs_iff.mp hσ) r htr)
  · left
    rw [mem_evalLocal, LocalPred.mem_neVal, hloc.read_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv

/-- **Figure 7 (`ConRead2`)**: `{⟨x = v⟩^S [y = u]_t} r :=^RS_t x {r ≠ v ∪ [y = u]_t}`. -/
theorem rule_conRead2 [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (x y : VarG) (v u : Val) (t : Tid) (r : VarL) :
    TS.HoareTriple (TS.syncCondObs x v y u t) t (.readSync r x)
      (TS.evalLocal (LocalPred.neVal r v) ∪ TS.maxVal y u t) := by
  rw [hoareTriple_readSync_iff]
  intro v' σ hσ σ' htr
  by_cases hv : v' = v
  · subst hv
    exact Or.inr ((TS.mem_syncCondObs_iff.mp hσ) r htr)
  · left
    rw [mem_evalLocal, LocalPred.mem_neVal, hloc.readSync_reg t x r v' σ σ' htr,
      Function.update_self]
    exact hv

/-- **Figure 7 (`ReadReg`)**: For `P ∈ ℒ` with `r ∉ reg(P)`, `{P} r :=_t x {P}`. -/
theorem rule_readReg [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    {P : LocalPred VarL Val} {r : VarL} (hr : r ∉ P.regs) (t : Tid) (x : VarG) :
    TS.HoareTriple (TS.evalLocal P) t (.read r x) (TS.evalLocal P) := by
  rw [hoareTriple_read_iff]
  intro v'
  have hsub := TS.subst_subset_wlp_read hloc t x r v' P
  rwa [LocalPred.subst_eq_of_not_mem_regs hr v'] at hsub

/-- Synchronized counterpart of `ReadReg`: for `P ∈ ℒ` with `r ∉ reg(P)`, `{P} r :=^RS_t x {P}`. -/
theorem rule_readSyncReg [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    {P : LocalPred VarL Val} {r : VarL} (hr : r ∉ P.regs) (t : Tid) (x : VarG) :
    TS.HoareTriple (TS.evalLocal P) t (.readSync r x) (TS.evalLocal P) := by
  rw [hoareTriple_readSync_iff]
  intro v'
  have hsub := TS.subst_subset_wlp_readSync hloc t x r v' P
  rwa [LocalPred.subst_eq_of_not_mem_regs hr v'] at hsub

/-- **Figure 7 (`LocRead`)**: For any assertion `P ∈ 𝒜` with `r ∉ reg(P)`,
`{P} r :=_t E {P}`. -/
theorem rule_locRead [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    {P : Assertion Tid VarG VarL Val} {r : VarL} (hr : r ∉ P.regs)
    (t : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.evalAssertion P) t (.locAssign r e) (TS.evalAssertion P) := by
  induction P with
  | global G =>
      rw [evalAssertion_global, hoareTriple_locAssign_iff]
      intro σ hσ σ' htr
      exact (TS.isBetaStable_iff.mp (TS.evalGlobal_isBetaStable G)) hσ
        (hloc.locAssign_sub_beta t r _ htr)
  | localPred L =>
      rw [Assertion.regs_localPred] at hr
      rw [evalAssertion_localPred, hoareTriple_locAssign_iff]
      intro σ hσ σ' htr
      have hsub := TS.subst_subset_wlp_locAssign hloc t r (e (TS.regVal σ)) L
      rw [LocalPred.subst_eq_of_not_mem_regs hr] at hsub
      exact hsub hσ htr
  | top =>
      rw [evalAssertion_top]
      exact TS.rule_true _ t _
  | bot =>
      rw [evalAssertion_bot]
      exact TS.rule_false _ t _
  | and P Q ihP ihQ =>
      simp only [Assertion.regs_and, Set.mem_union, not_or] at hr
      rw [evalAssertion_and]
      exact TS.rule_conj (ihP hr.1) (ihQ hr.2)
  | or P Q ihP ihQ =>
      simp only [Assertion.regs_or, Set.mem_union, not_or] at hr
      rw [evalAssertion_or]
      exact TS.rule_disj (ihP hr.1) (ihQ hr.2)

/-- **Theorem 3 (`th:read`)**: All seven read proof rules in Figure 7 (`Read1`, `Read2`, `Read3`,
`ConRead1`, `ConRead2`, `ReadReg`, `LocRead`) are sound. -/
theorem read_rules_sound [DecidableEq VarL] (hloc : TS.HasLocalSemantics) :
    (TS.AxiomC3 → TS.AxiomSV1 → TS.AxiomSV2 → TS.AxiomRW2 → TS.AxiomRW3 →
      ∀ P t r x, TS.HoareTriple (TS.evalGlobal P) t (.read r x) (TS.evalGlobal P)) ∧
    (∀ x v t r, TS.HoareTriple (TS.impossibleVal x v t) t (.read r x)
      (TS.evalLocal (LocalPred.neVal r v))) ∧
    (∀ x v t r, TS.HoareTriple (TS.maxVal x v t) t (.read r x)
      (TS.evalLocal (LocalPred.eqVal r v))) ∧
    (∀ x v t r, TS.HoareTriple (TS.condObs x v t) t (.read r x)
      (TS.evalLocal (LocalPred.neVal r v) ∪ TS.maxVal x v t)) ∧
    (∀ x y v u t r, TS.HoareTriple (TS.syncCondObs x v y u t) t (.readSync r x)
      (TS.evalLocal (LocalPred.neVal r v) ∪ TS.maxVal y u t)) ∧
    (∀ (P : LocalPred VarL Val) r t x, r ∉ P.regs →
      TS.HoareTriple (TS.evalLocal P) t (.read r x) (TS.evalLocal P)) ∧
    (∀ (P : Assertion Tid VarG VarL Val) r t e, r ∉ P.regs →
      TS.HoareTriple (TS.evalAssertion P) t (.locAssign r e) (TS.evalAssertion P)) :=
  ⟨TS.rule_read1, TS.rule_read2 hloc, TS.rule_read3 hloc, TS.rule_conRead1 hloc,
    TS.rule_conRead2 hloc, fun _ _ t x hr ↦ TS.rule_readReg hloc hr t x,
    fun _ _ t e hr ↦ TS.rule_locRead hloc hr t e⟩

/-! ### Theorem 4 (`th:write`, Figure 8): Write rules -/

private theorem impossibleVal_write_action {x y : VarG} {u v : Val} {t t' : Tid}
    {a_w : Act VarG VarL Val} (hxy : x ≠ y) (ha_w : a_w ∈ Act.WrOnVal x v)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) :
    TS.impossibleVal y u t' ⊆ wlp (TS.trans t a_w) (TS.impossibleVal y u t') := by
  have hbeta : TS.IsBetaStable (TS.impossibleVal y u t') := by
    simpa only [evalGlobal_impossible] using TS.evalGlobal_isBetaStable (.impossible y u t')
  refine TS.subset_wlp_trans_of_interf hC3 hbeta ?_
  rw [impossibleVal_eq_dis, dis_eq_wlp_empty, wlp_transSet, ← wlp_iInter]
  refine Set.iInter_mono fun a_r ↦ ?_
  rw [← wlp_iInter]
  refine Set.iInter_mono fun ha_r ↦ ?_
  have hvar : a_r.var ≠ a_w.var := by
    have hr := (Act.mem_RdOnVal_iff.mp ha_r).2.2
    have hw := (Act.mem_WrOnVal_iff.mp ha_w).2.2
    rw [hr, hw]
    exact fun h ↦ hxy (Option.some.inj h).symm
  calc
    wlp (TS.trans t' a_r) ∅
      ⊆ wlp (TS.trans t' a_r) (wlp (TS.interf t a_w) ∅) :=
          wlp_mono Set.Subset.rfl (Set.empty_subset _)
    _ = wlp (SetRel.comp (TS.trans t' a_r) (TS.interf t a_w)) ∅ := wlp_comp _ _ _
    _ ⊆ wlp (SetRel.comp (TS.interf t a_w) (TS.trans t' a_r)) ∅ :=
        wlp_mono ((TS.axiomSV1_iff.mp hSV1) a_r a_w t' t hvar) Set.Subset.rfl
    _ = wlp (TS.interf t a_w) (wlp (TS.trans t' a_r) ∅) := (wlp_comp _ _ _).symm

private theorem definiteVal_write_action {x y : VarG} {u v : Val} {t t' : Tid}
    {a_w : Act VarG VarL Val} (hxy : x ≠ y) (ha_w : a_w ∈ Act.WrOnVal x v)
    (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) :
    TS.definiteVal y u t' ⊆ wlp (TS.trans t a_w) (TS.definiteVal y u t') := by
  rw [definiteVal_eq_iInter, ← wlp_iInter]
  refine Set.iInter_mono fun u' ↦ ?_
  rw [← wlp_iInter]
  refine Set.iInter_mono fun _ ↦ TS.impossibleVal_write_action hxy ha_w hC3 hSV1

private theorem maxView_other_write_action {x y : VarG} {v : Val} {t t' : Tid}
    {a_w : Act VarG VarL Val} (hxy : x ≠ y) (ha_w : a_w ∈ Act.WrOnVal x v)
    (hC3 : TS.AxiomC3) (hSV2 : TS.AxiomSV2) :
    TS.maxView y t' ⊆ wlp (TS.trans t a_w) (TS.maxView y t') := by
  have hbeta : TS.IsBetaStable (TS.maxView y t') := by
    simpa only [evalGlobal_maxView] using TS.evalGlobal_isBetaStable (.maxView y t')
  refine TS.subset_wlp_trans_of_interf hC3 hbeta ?_
  rw [maxView_eq_iInter, ← wlp_iInter]
  refine Set.iInter_mono fun a ↦ ?_
  rw [← wlp_iInter]
  refine Set.iInter_mono fun ha ↦ ?_
  have hvar : a.var ≠ a_w.var := by
    have hv := Act.mem_ActOn.mp ha
    have hw := (Act.mem_WrOnVal_iff.mp ha_w).2.2
    rw [hv, hw]
    exact fun h ↦ hxy (Option.some.inj h).symm
  exact (TS.axiomSV2_iff.mp hSV2) a a_w t' t hvar

private theorem maxView_self_write_action {x : VarG} {t : Tid}
    {a_w : Act VarG VarL Val} (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4) :
    TS.maxView x t ⊆ wlp (TS.trans t a_w) (TS.maxView x t) := by
  have hbeta : TS.IsBetaStable (TS.maxView x t) := by
    simpa only [evalGlobal_maxView] using TS.evalGlobal_isBetaStable (.maxView x t)
  refine TS.subset_wlp_trans_of_interf hC3 hbeta ?_
  rw [maxView_eq_iInter, ← wlp_iInter]
  refine Set.iInter_mono fun a ↦ ?_
  rw [← wlp_iInter]
  refine Set.iInter_mono fun _ ↦ (TS.axiomC4_iff.mp hC4) t a a_w

private theorem maxVal_self_write_action {x : VarG} {u v : Val} {t : Tid}
    {a_w : Act VarG VarL Val} (ha_w : a_w ∈ Act.WrOnVal x v)
    (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4) (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) :
    TS.maxVal x u t ⊆ wlp (TS.trans t a_w) (TS.maxVal x v t) := by
  intro σ hσ σ' htr
  have hmv' : σ' ∈ TS.maxView x t :=
    TS.maxView_self_write_action hC3 hC4 (TS.maxVal_subset_maxView x u t hσ) htr
  have hdom' : σ' ∈ SetRel.dom (TS.transSet t (Act.RdOnVal x v)) :=
    (TS.axiomRW5_iff.mp hRW5) x t a_w v ha_w (Set.mem_univ σ) htr
  obtain ⟨u', hu'⟩ := Set.mem_iUnion.mp ((TS.axiomRW6_iff.mp hRW6) x t hmv')
  have heq : u' = v := by
    by_contra hne
    have himp : σ' ∈ TS.impossibleVal x v t :=
      TS.definiteVal_subset_impossibleVal (Ne.symm hne) hu'
    obtain ⟨σ'', htr_r⟩ := SetRel.mem_dom.mp hdom'
    obtain ⟨a_r, ha_r, htr_a⟩ := TS.mem_transSet_iff.mp htr_r
    exact (TS.mem_impossibleVal_iff.mp himp) a_r ha_r htr_a
  subst heq
  exact TS.mem_maxVal_iff.mpr ⟨hu', hmv'⟩

private theorem conWrite1_action {x : VarG} {u v : Val} {t t' : Tid}
    {a_w : Act VarG VarL Val} (htt' : t ≠ t') (ha_w : a_w ∈ Act.WrOnVal x v)
    (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7) :
    TS.impossibleVal x v t' ∩ TS.maxVal x u t ⊆ wlp (TS.trans t a_w) (TS.condObs x v t') := by
  rintro σ ⟨himp, hmval⟩ σ' htr_w
  rw [mem_condObs_iff]
  intro r σ'' htr_r
  have hwrOn : a_w ∈ Act.WrOn x := Act.WrOnVal_subset_WrOn x v ha_w
  have hmv'' : σ'' ∈ TS.maxView x t' := by
    rw [mem_maxView_iff]
    intro a ha
    have hvmax_w : σ ∈ TS.vmax t a_w :=
      (TS.mem_maxView_iff.mp (TS.maxVal_subset_maxView x u t hmval)) a_w
        (Act.mem_ActOn.mpr (Act.mem_WrOnVal_iff.mp ha_w).2.2)
    have hdis_r : σ ∈ dis (TS.trans t' (.rd x r v)) := by
      intro σr htr
      exact (TS.mem_impossibleVal_iff.mp himp) (.rd x r v) (Act.rd_mem_RdOnVal x r v) htr
    have hval_eq : a_w.wrval = (Act.rd x r v).rdval := by
      simp [(Act.mem_WrOnVal_iff.mp ha_w).2.1]
    exact (TS.axiomRW7_iff.mp hRW7) x a_w (.rd x r v) a t t' hwrOn
      (Act.mem_RdOn_iff.mpr ⟨Act.rd_mem_Rd x r v, Act.var_rd x r v⟩) ha hval_eq htt'
      ⟨hvmax_w, hdis_r⟩ htr_w htr_r
  have hmval' : σ' ∈ TS.maxVal x v t :=
    TS.maxVal_self_write_action ha_w hC3 hC4 hRW5 hRW6 hmval htr_w
  have hmval'' : σ'' ∈ TS.maxVal x v t := by
    have hst := TS.read_stable hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal x v t) t' (Act.rd_mem_Rd x r v)
    rw [evalGlobal_maxVal] at hst
    exact hst hmval' htr_r
  exact TS.maxVal_inter_maxView_subset hC2 x v t t' ⟨hmval'', hmv''⟩

/-- **Figure 8 (`Write1`)**: For `x ≠ y` under `C3`, `SV1`,
`{[y ≉ u]_{t'}} x :=_t E {[y ≉ u]_{t'}}`. -/
theorem rule_write1 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.impossibleVal y u t') t (.write x e) (TS.impossibleVal y u t') := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  exact TS.impossibleVal_write_action hxy (Act.wr_mem_WrOnVal x _) hC3 hSV1 hσ

/-- Synchronized counterpart of `Write1`: `{[y ≉ u]_{t'}} x :=^WS_t E {[y ≉ u]_{t'}}`. -/
theorem rule_writeSync1 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.impossibleVal y u t') t (.writeSync x e) (TS.impossibleVal y u t') := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  exact TS.impossibleVal_write_action hxy (Act.wrWS_mem_WrOnVal x _) hC3 hSV1 hσ

/-- **Figure 8 (`Write2`)**: For `x ≠ y` under `C3`, `SV1`,
`{[y ≡ u]_{t'}} x :=_t E {[y ≡ u]_{t'}}`. -/
theorem rule_write2 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.definiteVal y u t') t (.write x e) (TS.definiteVal y u t') := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  exact TS.definiteVal_write_action hxy (Act.wr_mem_WrOnVal x _) hC3 hSV1 hσ

/-- Synchronized counterpart of `Write2`: `{[y ≡ u]_{t'}} x :=^WS_t E {[y ≡ u]_{t'}}`. -/
theorem rule_writeSync2 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.definiteVal y u t') t (.writeSync x e) (TS.definiteVal y u t') := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  exact TS.definiteVal_write_action hxy (Act.wrWS_mem_WrOnVal x _) hC3 hSV1 hσ

/-- **Figure 8 (`Write3`)**: For `x ≠ y` under `C3`, `SV2`,
`{y_{↑t'}} x :=_t E {y_{↑t'}}`. -/
theorem rule_write3 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV2 : TS.AxiomSV2)
    (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxView y t') t (.write x e) (TS.maxView y t') := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  exact TS.maxView_other_write_action hxy (Act.wr_mem_WrOnVal x _) hC3 hSV2 hσ

/-- Synchronized counterpart of `Write3`: `{y_{↑t'}} x :=^WS_t E {y_{↑t'}}`. -/
theorem rule_writeSync3 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV2 : TS.AxiomSV2)
    (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxView y t') t (.writeSync x e) (TS.maxView y t') := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  exact TS.maxView_other_write_action hxy (Act.wrWS_mem_WrOnVal x _) hC3 hSV2 hσ

/-- **Figure 8 (`Write4`)**: For `x ≠ y` under `C3`, `SV1`, `SV2`,
`{[y = u]_{t'}} x :=_t E {[y = u]_{t'}}`. -/
theorem rule_write4 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (hSV2 : TS.AxiomSV2) (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxVal y u t') t (.write x e) (TS.maxVal y u t') := by
  rw [maxVal_eq_inter]
  exact TS.rule_conj (TS.rule_write2 hxy hC3 hSV1 u t t' e) (TS.rule_write3 hxy hC3 hSV2 t t' e)

/-- Synchronized counterpart of `Write4`: `{[y = u]_{t'}} x :=^WS_t E {[y = u]_{t'}}`. -/
theorem rule_writeSync4 {x y : VarG} (hxy : x ≠ y) (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1)
    (hSV2 : TS.AxiomSV2) (u : Val) (t t' : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxVal y u t') t (.writeSync x e) (TS.maxVal y u t') := by
  rw [maxVal_eq_inter]
  exact TS.rule_conj
    (TS.rule_writeSync2 hxy hC3 hSV1 u t t' e) (TS.rule_writeSync3 hxy hC3 hSV2 t t' e)

/-- **Figure 8 (`Write5`)**: Under `C3`, `C4`, `{x_{↑t}} x :=_t E {x_{↑t}}`. -/
theorem rule_write5 (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (x : VarG) (t : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxView x t) t (.write x e) (TS.maxView x t) := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  exact TS.maxView_self_write_action hC3 hC4 hσ

/-- Synchronized counterpart of `Write5`: `{x_{↑t}} x :=^WS_t E {x_{↑t}}`. -/
theorem rule_writeSync5 (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (x : VarG) (t : Tid) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.maxView x t) t (.writeSync x e) (TS.maxView x t) := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  exact TS.maxView_self_write_action hC3 hC4 hσ

/-- **Figure 8 (`Write6`)**: Assuming `⟦E⟧ = v` on `[x = u]_t` and axioms `C3`, `C4`, `RW5`,
`RW6`, `{[x = u]_t} x :=_t E {[x = v]_t}`. -/
theorem rule_write6 {x : VarG} {u v : Val} {t : Tid} {e : LocalExpr VarL Val}
    (he : ∀ σ ∈ TS.maxVal x u t, e (TS.regVal σ) = v)
    (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4) (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) :
    TS.HoareTriple (TS.maxVal x u t) t (.write x e) (TS.maxVal x v t) := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  rw [he σ hσ]
  exact TS.maxVal_self_write_action (Act.wr_mem_WrOnVal x v) hC3 hC4 hRW5 hRW6 hσ

/-- Synchronized counterpart of `Write6`: `{[x = u]_t} x :=^WS_t E {[x = v]_t}`. -/
theorem rule_writeSync6 {x : VarG} {u v : Val} {t : Tid} {e : LocalExpr VarL Val}
    (he : ∀ σ ∈ TS.maxVal x u t, e (TS.regVal σ) = v)
    (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4) (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) :
    TS.HoareTriple (TS.maxVal x u t) t (.writeSync x e) (TS.maxVal x v t) := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  rw [he σ hσ]
  exact TS.maxVal_self_write_action (Act.wrWS_mem_WrOnVal x v) hC3 hC4 hRW5 hRW6 hσ

/-- **Figure 8 (`ConWrite1`)**: Assuming `⟦E⟧ = v`, `t ≠ t'`, and axioms `C2`, `C3`, `C4`,
`SV1`, `SV2`, `RW2`, `RW3`, `RW5`, `RW6`, `RW7`,
`{[x ≉ v]_{t'} ∩ [x = u]_t} x :=_t E {⟨x = v⟩ [x = v]_{t'}}`. -/
theorem rule_conWrite1 {x : VarG} {u v : Val} {t t' : Tid} {e : LocalExpr VarL Val}
    (he : ∀ σ ∈ TS.impossibleVal x v t' ∩ TS.maxVal x u t, e (TS.regVal σ) = v)
    (htt' : t ≠ t') (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2) (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7) :
    TS.HoareTriple (TS.impossibleVal x v t' ∩ TS.maxVal x u t) t (.write x e)
      (TS.condObs x v t') := by
  rw [hoareTriple_write_iff]
  intro σ hσ
  rw [he σ hσ]
  exact TS.conWrite1_action htt' (Act.wr_mem_WrOnVal x v)
    hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7 hσ

/-- Synchronized counterpart of `ConWrite1`. -/
theorem rule_conWriteSync1 {x : VarG} {u v : Val} {t t' : Tid} {e : LocalExpr VarL Val}
    (he : ∀ σ ∈ TS.impossibleVal x v t' ∩ TS.maxVal x u t, e (TS.regVal σ) = v)
    (htt' : t ≠ t') (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3) (hC4 : TS.AxiomC4)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2) (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hRW5 : TS.AxiomRW5) (hRW6 : TS.AxiomRW6) (hRW7 : TS.AxiomRW7) :
    TS.HoareTriple (TS.impossibleVal x v t' ∩ TS.maxVal x u t) t (.writeSync x e)
      (TS.condObs x v t') := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  rw [he σ hσ]
  exact TS.conWrite1_action htt' (Act.wrWS_mem_WrOnVal x v)
    hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7 hσ

/-- **Figure 8 (`ConWrite2`)**: Assuming `⟦E⟧ = v`, `t ≠ t'`, `x ≠ y`, and axioms `C2`, `C3`,
`SV1`, `SV2`, `RW2`, `RW3`, `MP`,
`{[x ≉ v]_{t'} ∩ [y = u]_t} x :=^WS_t E {⟨x = v⟩^S [y = u]_{t'}}`.
(Generalizes Figure 8 by showing `RW6` is not required.) -/
theorem rule_conWrite2 {x y : VarG} {u v : Val} {t t' : Tid} {e : LocalExpr VarL Val}
    (he : ∀ σ ∈ TS.impossibleVal x v t' ∩ TS.maxVal y u t, e (TS.regVal σ) = v)
    (htt' : t ≠ t') (hxy : x ≠ y) (hC2 : TS.AxiomC2) (hC3 : TS.AxiomC3)
    (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2) (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (hMP : TS.AxiomMP) :
    TS.HoareTriple (TS.impossibleVal x v t' ∩ TS.maxVal y u t) t (.writeSync x e)
      (TS.syncCondObs x v y u t') := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ
  rw [he σ hσ]
  rcases hσ with ⟨himp, hmval⟩
  intro σ' htr_w
  rw [mem_syncCondObs_iff]
  intro r σ'' htr_r
  have hmv'' : σ'' ∈ TS.maxView y t' := by
    rw [mem_maxView_iff]
    intro b hb
    have hvmax_b : σ ∈ TS.vmax t b :=
      (TS.mem_maxView_iff.mp (TS.maxVal_subset_maxView y u t hmval)) b hb
    have hwlp_r : σ ∈ wlp (TS.trans t' (.rdRS x r v)) (TS.vmax t' b) := by
      intro σr htr
      exact False.elim ((TS.mem_impossibleVal_iff.mp himp) (.rdRS x r v)
        (Act.rdRS_mem_RdOnVal x r v) htr)
    have hvar_b : b.var ≠ (Act.wrWS x v : Act VarG VarL Val).var := by
      rw [Act.mem_ActOn.mp hb, Act.var_wrWS]
      exact fun h ↦ hxy (Option.some.inj h).symm
    exact (TS.axiomMP_iff.mp hMP) (.wrWS x v) (.rdRS x r v) b t t'
      (Act.isSyncPair_wrWS_rdRS x r v) (by simp) (by simp) hvar_b htt' ⟨hvmax_b, hwlp_r⟩
      htr_w htr_r
  have hmval' : σ' ∈ TS.maxVal y u t :=
    TS.mem_maxVal_iff.mpr
      ⟨TS.definiteVal_write_action hxy (Act.wrWS_mem_WrOnVal x v) hC3 hSV1
        (TS.maxVal_subset_definiteVal y u t hmval) htr_w,
       TS.maxView_other_write_action hxy (Act.wrWS_mem_WrOnVal x v) hC3 hSV2
        (TS.maxVal_subset_maxView y u t hmval) htr_w⟩
  have hmval'' : σ'' ∈ TS.maxVal y u t := by
    have hst := TS.read_stable hC3 hSV1 hSV2 hRW2 hRW3 (.maxVal y u t) t' (Act.rdRS_mem_Rd x r v)
    rw [evalGlobal_maxVal] at hst
    exact hst hmval' htr_r
  exact TS.maxVal_inter_maxView_subset hC2 y u t t' ⟨hmval'', hmv''⟩

/-- **Figure 8 (`WriteReg`)**: For `P ∈ ℒ`, `{P} x :=_t E {P}`. -/
theorem rule_writeReg [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (P : LocalPred VarL Val) (t : Tid) (x : VarG) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.evalLocal P) t (.write x e) (TS.evalLocal P) := by
  rw [hoareTriple_write_iff]
  intro σ hσ σ' htr
  rw [mem_evalLocal, hloc.write_reg t x _ σ σ' htr]
  exact TS.mem_evalLocal.mp hσ

/-- Synchronized counterpart of `WriteReg`: for `P ∈ ℒ`, `{P} x :=^WS_t E {P}`. -/
theorem rule_writeSyncReg [DecidableEq VarL] (hloc : TS.HasLocalSemantics)
    (P : LocalPred VarL Val) (t : Tid) (x : VarG) (e : LocalExpr VarL Val) :
    TS.HoareTriple (TS.evalLocal P) t (.writeSync x e) (TS.evalLocal P) := by
  rw [hoareTriple_writeSync_iff]
  intro σ hσ σ' htr
  rw [mem_evalLocal, hloc.writeSync_reg t x _ σ σ' htr]
  exact TS.mem_evalLocal.mp hσ

/-- **Theorem 4 (`th:write`)**: All nine write proof rules in Figure 8 (`Write1`–`Write6`,
`ConWrite1`, `ConWrite2`, `WriteReg`) are sound. -/
theorem write_rules_sound [DecidableEq VarL] (hloc : TS.HasLocalSemantics) :
    (∀ x y, x ≠ y → TS.AxiomC3 → TS.AxiomSV1 → ∀ u t t' e,
      TS.HoareTriple (TS.impossibleVal y u t') t (.write x e) (TS.impossibleVal y u t')) ∧
    (∀ x y, x ≠ y → TS.AxiomC3 → TS.AxiomSV1 → ∀ u t t' e,
      TS.HoareTriple (TS.definiteVal y u t') t (.write x e) (TS.definiteVal y u t')) ∧
    (∀ x y, x ≠ y → TS.AxiomC3 → TS.AxiomSV2 → ∀ t t' e,
      TS.HoareTriple (TS.maxView y t') t (.write x e) (TS.maxView y t')) ∧
    (∀ x y, x ≠ y → TS.AxiomC3 → TS.AxiomSV1 → TS.AxiomSV2 → ∀ u t t' e,
      TS.HoareTriple (TS.maxVal y u t') t (.write x e) (TS.maxVal y u t')) ∧
    (TS.AxiomC3 → TS.AxiomC4 → ∀ x t e,
      TS.HoareTriple (TS.maxView x t) t (.write x e) (TS.maxView x t)) ∧
    (∀ x u v t e, (∀ σ ∈ TS.maxVal x u t, e (TS.regVal σ) = v) →
      TS.AxiomC3 → TS.AxiomC4 → TS.AxiomRW5 → TS.AxiomRW6 →
      TS.HoareTriple (TS.maxVal x u t) t (.write x e) (TS.maxVal x v t)) ∧
    (∀ x u v t t' e, (∀ σ ∈ TS.impossibleVal x v t' ∩ TS.maxVal x u t, e (TS.regVal σ) = v) →
      t ≠ t' → TS.AxiomC2 → TS.AxiomC3 → TS.AxiomC4 → TS.AxiomSV1 → TS.AxiomSV2 →
      TS.AxiomRW2 → TS.AxiomRW3 → TS.AxiomRW5 → TS.AxiomRW6 → TS.AxiomRW7 →
      TS.HoareTriple (TS.impossibleVal x v t' ∩ TS.maxVal x u t) t (.write x e)
        (TS.condObs x v t')) ∧
    (∀ x y u v t t' e,
      (∀ σ ∈ TS.impossibleVal x v t' ∩ TS.maxVal y u t, e (TS.regVal σ) = v) →
      t ≠ t' → x ≠ y → TS.AxiomC2 → TS.AxiomC3 → TS.AxiomSV1 → TS.AxiomSV2 →
      TS.AxiomRW2 → TS.AxiomRW3 → TS.AxiomMP →
      TS.HoareTriple (TS.impossibleVal x v t' ∩ TS.maxVal y u t) t (.writeSync x e)
        (TS.syncCondObs x v y u t')) ∧
    (∀ P t x e, TS.HoareTriple (TS.evalLocal P) t (.write x e) (TS.evalLocal P)) :=
  ⟨fun _ _ hxy ↦ TS.rule_write1 hxy,
   fun _ _ hxy ↦ TS.rule_write2 hxy,
   fun _ _ hxy ↦ TS.rule_write3 hxy,
   fun _ _ hxy ↦ TS.rule_write4 hxy,
   TS.rule_write5,
   fun _ _ _ _ _ he ↦ TS.rule_write6 he,
   fun _ _ _ _ _ _ he ↦ TS.rule_conWrite1 he,
   fun _ _ _ _ _ _ _ he ↦ TS.rule_conWrite2 he,
   TS.rule_writeReg hloc⟩

end WeakMemoryTS

/-! ### Definition 4 (`def:correct`): Proof outlines and Owicki-Gries soundness -/

/-- An annotated sequential thread proof outline: a list of atomic commands interleaved with
assertions (`assn 0` before the first command, `assn (i + 1)` after command `i`). -/
structure ThreadOutline (VarG : Type u) (VarL : Type v) (Val : Type w) (State : Type s) where
  /-- Sequence of atomic commands executed by the thread. -/
  cmds : List (AtomCmd VarG VarL Val)
  /-- Pre- and post-assertions at every control point `0, ..., cmds.length`. -/
  assn : Fin (cmds.length + 1) → Set State

/-- A concurrent Owicki-Gries proof outline (Definition 4, `def:correct`) consisting of a global
precondition, a global postcondition, and one `ThreadOutline` per thread `t ∈ Tid`. -/
structure ProofOutline (Tid : Type z) (VarG : Type u) (VarL : Type v) (Val : Type w)
    (State : Type s) where
  /-- Overall program precondition. -/
  pre : Set State
  /-- Overall program postcondition. -/
  post : Set State
  /-- Per-thread annotated command sequences. -/
  threads : Tid → ThreadOutline VarG VarL Val State

namespace WeakMemoryTS

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}
variable (TS : WeakMemoryTS Tid VarG VarL Val State)

/-- **Definition 4 (`def:correct`, local correctness)**: Thread `t` is locally correct in its
proof outline iff `{P} com_t {Q}` holds for every command `com` in `t` with pre-assertion `P`
and post-assertion `Q`. -/
def LocallyCorrect (t : Tid) (outline : ThreadOutline VarG VarL Val State) : Prop :=
  ∀ i : Fin outline.cmds.length,
    TS.HoareTriple (outline.assn i.castSucc) t (outline.cmds.get i) (outline.assn i.succ)

/-- Characterization of `LocallyCorrect`. -/
theorem locallyCorrect_iff {t : Tid} {outline : ThreadOutline VarG VarL Val State} :
    TS.LocallyCorrect t outline ↔
      ∀ i : Fin outline.cmds.length,
        TS.HoareTriple (outline.assn i.castSucc) t (outline.cmds.get i) (outline.assn i.succ) :=
  Iff.rfl

/-- **Definition 4 (`def:correct`, global correctness / interference-freedom)**: For every pair
of distinct threads `t ≠ t'`, every assertion `R` in `t`, and every command `com` with
pre-assertion `P` in `t'`, `{R ∩ P} com_{t'} {R}` holds. -/
def GloballyCorrect (po : ProofOutline Tid VarG VarL Val State) : Prop :=
  ∀ t t', t ≠ t' →
    ∀ (j : Fin ((po.threads t).cmds.length + 1)) (i : Fin (po.threads t').cmds.length),
      TS.HoareTriple
        ((po.threads t).assn j ∩ (po.threads t').assn i.castSucc)
        t' ((po.threads t').cmds.get i) ((po.threads t).assn j)

/-- Characterization of `GloballyCorrect`. -/
theorem globallyCorrect_iff {po : ProofOutline Tid VarG VarL Val State} :
    TS.GloballyCorrect po ↔
      ∀ t t', t ≠ t' →
        ∀ (j : Fin ((po.threads t).cmds.length + 1)) (i : Fin (po.threads t').cmds.length),
          TS.HoareTriple
            ((po.threads t).assn j ∩ (po.threads t').assn i.castSucc)
            t' ((po.threads t').cmds.get i) ((po.threads t).assn j) :=
  Iff.rfl

/-- A proof outline is valid iff its precondition entails every thread's initial assertion, the
conjunction of all threads' final assertions entails its postcondition, every thread is locally
correct, and the outline is globally correct (interference-free). -/
structure ValidProofOutline (po : ProofOutline Tid VarG VarL Val State) : Prop where
  /-- Overall precondition entails each thread's initial assertion. -/
  init_entails : ∀ t, po.pre ⊆ (po.threads t).assn 0
  /-- All threads' final assertions together entail the overall postcondition. -/
  post_entails : (⋂ t, (po.threads t).assn (Fin.last (po.threads t).cmds.length)) ⊆ po.post
  /-- Every thread is locally correct. -/
  locallyCorrect : ∀ t, TS.LocallyCorrect t (po.threads t)
  /-- Interference-freedom across all pairs of distinct threads. -/
  globallyCorrect : TS.GloballyCorrect po

end WeakMemoryTS

namespace ProofOutline

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}

/-- Interleaved operational semantics of a concurrent `ProofOutline` as a `Cslib.LTS` over
configurations `(pc, σ)`, where `pc : Tid → ℕ` tracks each thread's program counter. -/
def interleavedLTS [DecidableEq Tid] (po : ProofOutline Tid VarG VarL Val State)
    (TS : WeakMemoryTS Tid VarG VarL Val State) :
    Cslib.LTS ((Tid → ℕ) × State) (Tid × ℕ) where
  Tr cfg lbl cfg' :=
    ∃ hi : lbl.2 < (po.threads lbl.1).cmds.length,
      cfg.1 lbl.1 = lbl.2 ∧
      cfg'.1 = Function.update cfg.1 lbl.1 (lbl.2 + 1) ∧
      (cfg.2, cfg'.2) ∈ TS.cmdRel lbl.1 ((po.threads lbl.1).cmds.get ⟨lbl.2, hi⟩)

/-- Owicki-Gries invariant predicate: every thread's program counter is in bounds and the current
state satisfies every thread's assertion at its current control point. -/
def Inv (po : ProofOutline Tid VarG VarL Val State) (cfg : (Tid → ℕ) × State) : Prop :=
  ∀ t, ∃ h : cfg.1 t < (po.threads t).cmds.length + 1,
    cfg.2 ∈ (po.threads t).assn ⟨cfg.1 t, h⟩

/-- Single-step preservation of the Owicki-Gries invariant under any interleaved step of a valid
proof outline. -/
theorem inv_step [DecidableEq Tid] {po : ProofOutline Tid VarG VarL Val State}
    {TS : WeakMemoryTS Tid VarG VarL Val State} (hval : TS.ValidProofOutline po)
    {cfg cfg' : (Tid → ℕ) × State} {lbl : Tid × ℕ}
    (hinv : po.Inv cfg) (htr : (po.interleavedLTS TS).Tr cfg lbl cfg') :
    po.Inv cfg' := by
  rcases htr with ⟨hi, hpc, hpc', hstep⟩
  intro t
  by_cases ht : t = lbl.1
  · rcases lbl with ⟨t', i⟩
    dsimp only at ht hi hpc hpc' hstep
    subst ht
    have hlt : i + 1 < (po.threads t).cmds.length + 1 := Nat.add_lt_add_right hi 1
    refine ⟨by rw [hpc', Function.update_self]; exact hlt, ?_⟩
    obtain ⟨_, hpre⟩ := hinv t
    have hpre' : cfg.2 ∈ (po.threads t).assn (⟨i, hi⟩ : Fin _).castSucc := by
      convert hpre using 2
      ext
      exact hpc.symm
    have hpost := hval.locallyCorrect t ⟨i, hi⟩ hpre' hstep
    convert hpost using 2
    ext
    simp [hpc']
  · obtain ⟨hlt, hR⟩ := hinv t
    obtain ⟨_, hP⟩ := hinv lbl.1
    have hP' : cfg.2 ∈ (po.threads lbl.1).assn (⟨lbl.2, hi⟩ : Fin _).castSucc := by
      convert hP using 2
      ext
      exact hpc.symm
    have hR' := hval.globallyCorrect t lbl.1 ht ⟨cfg.1 t, hlt⟩ ⟨lbl.2, hi⟩ ⟨hR, hP'⟩ hstep
    refine ⟨by rw [hpc', Function.update_of_ne ht]; exact hlt, ?_⟩
    convert hR' using 2
    ext
    simp [hpc', Function.update_of_ne ht]

/-- **Owicki-Gries operational soundness (multistep invariant)**: Starting from `(fun _ ↦ 0, σ₀)`
with `σ₀ ∈ po.pre`, every configuration reachable via `Cslib.LTS.MTr` satisfies every thread's
assertion at its current program counter. -/
theorem invariant_of_mTr [DecidableEq Tid] {po : ProofOutline Tid VarG VarL Val State}
    {TS : WeakMemoryTS Tid VarG VarL Val State} (hval : TS.ValidProofOutline po)
    {σ₀ : State} (hpre : σ₀ ∈ po.pre) {trace : List (Tid × ℕ)} {cfg : (Tid → ℕ) × State}
    (hmtr : (po.interleavedLTS TS).MTr (fun _ ↦ 0, σ₀) trace cfg) :
    po.Inv cfg := by
  have hinit : po.Inv (fun _ ↦ 0, σ₀) :=
    fun t ↦ ⟨Nat.zero_lt_succ _, hval.init_entails t hpre⟩
  have hpres : ∀ {c₁ c₂ : (Tid → ℕ) × State} {tr : List (Tid × ℕ)},
      (po.interleavedLTS TS).MTr c₁ tr c₂ → po.Inv c₁ → po.Inv c₂ := by
    intro c₁ c₂ tr h
    induction h with
    | refl => exact id
    | stepL htr _ ih => exact fun hc₁ ↦ ih (po.inv_step hval hc₁ htr)
  exact hpres hmtr hinit

/-- **Owicki-Gries terminating postcondition soundness**: Every terminating interleaved execution
of a valid proof outline starting in `po.pre` ends in `po.post`. -/
theorem terminating_post [DecidableEq Tid] {po : ProofOutline Tid VarG VarL Val State}
    {TS : WeakMemoryTS Tid VarG VarL Val State} (hval : TS.ValidProofOutline po)
    {σ₀ : State} (hpre : σ₀ ∈ po.pre) {trace : List (Tid × ℕ)} {pc : Tid → ℕ} {σ : State}
    (hmtr : (po.interleavedLTS TS).MTr (fun _ ↦ 0, σ₀) trace (pc, σ))
    (hterm : ∀ t, pc t = (po.threads t).cmds.length) :
    σ ∈ po.post := by
  have hinv := po.invariant_of_mTr hval hpre hmtr
  apply hval.post_entails
  rw [Set.mem_iInter]
  intro t
  obtain ⟨hlt, hσ⟩ := hinv t
  convert hσ using 2
  ext
  exact (hterm t).symm

end ProofOutline

end Papers.arxiv_2309_01433
