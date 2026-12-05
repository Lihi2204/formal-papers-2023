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

public import Papers.arxiv_2309_01433.WRC

/-!
# Generic Memory-Model Product Lifting and Sequential Consistency (SC)

Formalizes the product combination of a register-independent memory model with local thread
registers (Section 2 of `arXiv:2309.01433`) and instantiates it with **Sequential Consistency**
(SC), proving `HasLocalSemantics`, all 15 memory-model axioms (**C1**–**C4**, **SV1**–**SV2**,
**RW1**–**RW7**, **FNC**, **MP**), and joint non-vacuity of the WRC proof outline.

## Main definitions

- `MemAct`, `MemoryModel`, `MemoryModel.toWeakMemoryTS`: register-independent memory models and
  their product composition with local register valuations `(VarL → Val) × MemState`.
- `scMemoryModel`, `scSystem`: Sequential Consistency transition system.

## Main results

- `MemoryModel.hasLocalSemantics`: every product-lifted memory model satisfies `HasLocalSemantics`.
- `scSystem_all_axioms`: Sequential Consistency satisfies all 15 axioms.
- `scSystem_wrc_valid_and_inhabited`: joint non-vacuity witness for WRC on SC.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w z s

/-! ### Register-independent memory models and product lifting (Section 2) -/

/-- Register-independent shared-memory actions obtained by projecting out target registers from
`Act`. -/
inductive MemAct (VarG : Type u) (Val : Type w) : Type (max u w) where
  /-- Unsynchronized memory read of `x` returning `v`. -/
  | rd (x : VarG) (v : Val)
  /-- Synchronized memory read of `x` returning `v`. -/
  | rdRS (x : VarG) (v : Val)
  /-- Unsynchronized memory write of `v` to `x`. -/
  | wr (x : VarG) (v : Val)
  /-- Synchronized memory write of `v` to `x`. -/
  | wrWS (x : VarG) (v : Val)
  /-- Memory fence. -/
  | fence
  deriving DecidableEq

/-- Forget the local target register of an `Act`. -/
def Act.toMemAct {VarG : Type u} {VarL : Type v} {Val : Type w} :
    Act VarG VarL Val → MemAct VarG Val
  | .rd x _ v => .rd x v
  | .rdRS x _ v => .rdRS x v
  | .wr x v => .wr x v
  | .wrWS x v => .wrWS x v
  | .fence => .fence

@[simp]
theorem Act.toMemAct_rd {VarG : Type u} {VarL : Type v} {Val : Type w}
    (x : VarG) (r : VarL) (v : Val) : (Act.rd x r v).toMemAct = .rd x v := by rfl

@[simp]
theorem Act.toMemAct_rdRS {VarG : Type u} {VarL : Type v} {Val : Type w}
    (x : VarG) (r : VarL) (v : Val) : (Act.rdRS x r v).toMemAct = .rdRS x v := by rfl

@[simp]
theorem Act.toMemAct_wr {VarG : Type u} {VarL : Type v} {Val : Type w}
    (x : VarG) (v : Val) : (Act.wr (VarL := VarL) x v).toMemAct = .wr x v := by rfl

@[simp]
theorem Act.toMemAct_wrWS {VarG : Type u} {VarL : Type v} {Val : Type w}
    (x : VarG) (v : Val) : (Act.wrWS (VarL := VarL) x v).toMemAct = .wrWS x v := by rfl

@[simp]
theorem Act.toMemAct_fence {VarG : Type u} {VarL : Type v} {Val : Type w} :
    (Act.fence : Act VarG VarL Val).toMemAct = .fence := by rfl

/-- Global variable accessed by a `MemAct` (`none` for `fence`). -/
def MemAct.var {VarG : Type u} {Val : Type w} : MemAct VarG Val → Option VarG
  | .rd x _ => some x
  | .rdRS x _ => some x
  | .wr x _ => some x
  | .wrWS x _ => some x
  | .fence => none

@[simp]
theorem MemAct.var_rd {VarG : Type u} {Val : Type w} (x : VarG) (v : Val) :
    (MemAct.rd x v).var = some x := by rfl

@[simp]
theorem MemAct.var_rdRS {VarG : Type u} {Val : Type w} (x : VarG) (v : Val) :
    (MemAct.rdRS x v).var = some x := by rfl

@[simp]
theorem MemAct.var_wr {VarG : Type u} {Val : Type w} (x : VarG) (v : Val) :
    (MemAct.wr x v).var = some x := by rfl

@[simp]
theorem MemAct.var_wrWS {VarG : Type u} {Val : Type w} (x : VarG) (v : Val) :
    (MemAct.wrWS x v).var = some x := by rfl

@[simp]
theorem MemAct.var_fence {VarG : Type u} {Val : Type w} :
    (MemAct.fence : MemAct VarG Val).var = none := by rfl

@[simp]
theorem Act.var_toMemAct {VarG : Type u} {VarL : Type v} {Val : Type w}
    (a : Act VarG VarL Val) : a.toMemAct.var = a.var := by
  cases a <;> simp [MemAct.var]

/-- Local register effect of an `Act`: reads update `r ↦ v`, writes and fences leave registers
unchanged. -/
def Act.updateReg {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) : Act VarG VarL Val → (VarL → Val)
  | .rd _ r v => Function.update ρ r v
  | .rdRS _ r v => Function.update ρ r v
  | .wr _ _ => ρ
  | .wrWS _ _ => ρ
  | .fence => ρ

@[simp]
theorem Act.updateReg_rd {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) (x : VarG) (r : VarL) (v : Val) :
    (Act.rd x r v).updateReg ρ = Function.update ρ r v := by rfl

@[simp]
theorem Act.updateReg_rdRS {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) (x : VarG) (r : VarL) (v : Val) :
    (Act.rdRS x r v).updateReg ρ = Function.update ρ r v := by rfl

@[simp]
theorem Act.updateReg_wr {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) (x : VarG) (v : Val) :
    (Act.wr x v).updateReg ρ = ρ := by rfl

@[simp]
theorem Act.updateReg_wrWS {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) (x : VarG) (v : Val) :
    (Act.wrWS x v).updateReg ρ = ρ := by rfl

@[simp]
theorem Act.updateReg_fence {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL]
    (ρ : VarL → Val) :
    (Act.fence : Act VarG VarL Val).updateReg ρ = ρ := by rfl

/-- A pure register-independent memory-model semantics on `MemState`. -/
@[ext]
structure MemoryModel (Tid : Type z) (VarG : Type u) (Val : Type w) (MemState : Type s) where
  /-- Memory transition relation for each `(t, a)`. -/
  step : Tid → MemAct VarG Val → SetRel MemState MemState
  /-- Initial memory states. -/
  init : Set MemState
  /-- View-maximality predicate on memory states. -/
  vmax : Tid → MemAct VarG Val → Set MemState
  /-- Interference over-approximation relation on memory states. -/
  interf : Tid → MemAct VarG Val → SetRel MemState MemState

namespace MemoryModel

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {MemState : Type s}

/-- Combine a register-independent `MemoryModel` with local register states `VarL → Val` to obtain
a full `WeakMemoryTS` on `(VarL → Val) × MemState` (Section 2). -/
def toWeakMemoryTS (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL] :
    WeakMemoryTS Tid VarG VarL Val ((VarL → Val) × MemState) where
  lts := {
    Tr σ lbl σ' := match lbl.2 with
      | .mem a => (σ.2, σ'.2) ∈ M.step lbl.1 a.toMemAct ∧ σ'.1 = a.updateReg σ.1
      | .locAssign r v => σ'.2 = σ.2 ∧ σ'.1 = Function.update σ.1 r v
      | .tau => σ' = σ
  }
  init := { σ | σ.2 ∈ M.init }
  vmax t a := { σ | σ.2 ∈ M.vmax t a.toMemAct }
  interf t a := { p | (p.1.2, p.2.2) ∈ M.interf t a.toMemAct }
  regVal σ := σ.1

/-- Membership characterization for shared-memory transitions in `M.toWeakMemoryTS`. -/
theorem mem_trans_iff (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : (VarL → Val) × MemState} :
    (σ, σ') ∈ (M.toWeakMemoryTS (VarL := VarL)).trans t a ↔
      (σ.2, σ'.2) ∈ M.step t a.toMemAct ∧ σ'.1 = a.updateReg σ.1 := by
  rw [WeakMemoryTS.mem_trans]
  rfl

/-- Membership characterization for local assignment transitions in `M.toWeakMemoryTS`. -/
theorem mem_transExt_locAssign_iff (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {t : Tid} {r : VarL} {v : Val} {σ σ' : (VarL → Val) × MemState} :
    (σ, σ') ∈ (M.toWeakMemoryTS (VarL := VarL)).transExt t (.locAssign r v) ↔
      σ'.2 = σ.2 ∧ σ'.1 = Function.update σ.1 r v := by
  rw [WeakMemoryTS.mem_transExt]
  rfl

/-- Membership characterization for `init` in `M.toWeakMemoryTS`. -/
theorem mem_init_iff (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {σ : (VarL → Val) × MemState} :
    σ ∈ (M.toWeakMemoryTS (VarL := VarL)).init ↔ σ.2 ∈ M.init := by
  rfl

/-- Membership characterization for `vmax` in `M.toWeakMemoryTS`. -/
theorem mem_vmax_iff (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {t : Tid} {a : Act VarG VarL Val} {σ : (VarL → Val) × MemState} :
    σ ∈ (M.toWeakMemoryTS (VarL := VarL)).vmax t a ↔ σ.2 ∈ M.vmax t a.toMemAct := by
  rfl

/-- Membership characterization for `interf` in `M.toWeakMemoryTS`. -/
theorem mem_interf_iff (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : (VarL → Val) × MemState} :
    (σ, σ') ∈ (M.toWeakMemoryTS (VarL := VarL)).interf t a ↔
      (σ.2, σ'.2) ∈ M.interf t a.toMemAct := by
  rfl

/-- `regVal` projection of `M.toWeakMemoryTS`. -/
@[simp]
theorem regVal_eq (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    (σ : (VarL → Val) × MemState) :
    (M.toWeakMemoryTS (VarL := VarL)).regVal σ = σ.1 := by
  rfl

/-- Lifting any memory-level view-preserving simulation `Rm` (ignoring registers) gives a
subrelation of `beta` on the product `WeakMemoryTS`. -/
theorem liftRel_subset_beta (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL]
    {Rm : SetRel MemState MemState}
    (hcomm : ∀ t a, SetRel.comp Rm (M.step t a) ⊆ SetRel.comp (M.step t a) Rm)
    (hvmax : ∀ t a, M.vmax t a ⊆ wlp Rm (M.vmax t a)) :
    ({ p : ((VarL → Val) × MemState) × ((VarL → Val) × MemState) | (p.1.2, p.2.2) ∈ Rm } :
      SetRel _ _) ⊆ (M.toWeakMemoryTS (VarL := VarL)).beta := by
  refine (M.toWeakMemoryTS (VarL := VarL)).subset_beta_of_isViewPreservingSim ?_
  rw [WeakMemoryTS.isViewPreservingSim_iff]
  refine ⟨?_, ?_⟩
  · intro t a ⟨σ₁, σ₃⟩ ⟨σ₂, hm, htr⟩
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    have hcomp : (σ₁.2, σ₃.2) ∈ SetRel.comp Rm (M.step t a.toMemAct) := ⟨σ₂.2, hm, hstep⟩
    rcases hcomm t a.toMemAct hcomp with ⟨m₂, hstep', hm'⟩
    exact ⟨(a.updateReg σ₁.1, m₂), (M.mem_trans_iff).mpr ⟨hstep', rfl⟩, hm'⟩
  · intro t a σ hσ σ' hrel
    exact (M.mem_vmax_iff).mpr (hvmax t a.toMemAct ((M.mem_vmax_iff).mp hσ) hrel)

/-- Every product-lifted memory model satisfies `HasLocalSemantics`. -/
theorem hasLocalSemantics (M : MemoryModel Tid VarG Val MemState) [DecidableEq VarL] :
    (M.toWeakMemoryTS (VarL := VarL)).HasLocalSemantics where
  read_reg _ _ _ _ _ _ h := ((M.mem_trans_iff).mp h).2
  readSync_reg _ _ _ _ _ _ h := ((M.mem_trans_iff).mp h).2
  write_reg _ _ _ _ _ h := ((M.mem_trans_iff).mp h).2
  writeSync_reg _ _ _ _ _ h := ((M.mem_trans_iff).mp h).2
  locAssign_reg _ _ _ _ _ h := ((M.mem_transExt_locAssign_iff).mp h).2
  locAssign_sub_beta t r v := by
    have hreg : ({ p : ((VarL → Val) × MemState) × ((VarL → Val) × MemState) |
        (p.1.2, p.2.2) ∈ SetRel.id } : SetRel _ _) ⊆ (M.toWeakMemoryTS (VarL := VarL)).beta := by
      refine M.liftRel_subset_beta (VarL := VarL) (fun t a ↦ ?_) (fun t a ↦ ?_)
      · simp [SetRel.id_comp, SetRel.comp_id]
      · rw [wlp_id]
    intro ⟨σ, σ'⟩ hp
    exact hreg (((M.mem_transExt_locAssign_iff).mp hp).1.symm)

end MemoryModel

/-! ### Concrete Model 1: Sequential Consistency (SC) -/

section SC

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w}

/-- Sequential Consistency (SC) memory model on global stores `VarG → Val`. -/
def scMemoryModel [DecidableEq VarG] : MemoryModel Tid VarG Val (VarG → Val) where
  step _
    | .rd x v => { p | p.1 x = v ∧ p.2 = p.1 }
    | .rdRS x v => { p | p.1 x = v ∧ p.2 = p.1 }
    | .wr x v => { p | p.2 = Function.update p.1 x v }
    | .wrWS x v => { p | p.2 = Function.update p.1 x v }
    | .fence => SetRel.id
  init := Set.univ
  vmax _ _ := Set.univ
  interf _
    | .rd _ _ => SetRel.id
    | .rdRS _ _ => SetRel.id
    | .wr x v => { p | p.2 = Function.update p.1 x v }
    | .wrWS x v => { p | p.2 = Function.update p.1 x v }
    | .fence => SetRel.id

/-- Sequential Consistency `WeakMemoryTS` on `(VarL → Val) × (VarG → Val)`. -/
def scSystem [DecidableEq VarG] [DecidableEq VarL] :
    WeakMemoryTS Tid VarG VarL Val ((VarL → Val) × (VarG → Val)) :=
  (scMemoryModel (Tid := Tid) (VarG := VarG) (Val := Val)).toWeakMemoryTS

/-- Sequential Consistency satisfies `HasLocalSemantics`. -/
theorem scSystem_hasLocalSemantics [DecidableEq VarG] [DecidableEq VarL] :
    (scSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).HasLocalSemantics :=
  MemoryModel.hasLocalSemantics _

private theorem sc_id_mem_subset_beta [DecidableEq VarG] [DecidableEq VarL] :
    ({ p : ((VarL → Val) × (VarG → Val)) × ((VarL → Val) × (VarG → Val)) | p.1.2 = p.2.2 } :
      SetRel _ _) ⊆ (scSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).beta := by
  refine (scMemoryModel (Tid := Tid)).liftRel_subset_beta (Rm := SetRel.id) ?_ ?_
  · intro t a; simp [SetRel.id_comp, SetRel.comp_id]
  · intro t a; rw [wlp_id]

private theorem sc_write_comm [DecidableEq VarG]
    {t : Tid} {a : MemAct VarG Val} {y : VarG} {v : Val}
    (hvar : a.var ≠ some y)
    {m₁ m₂ m₃ : VarG → Val}
    (hm : m₂ = Function.update m₁ y v)
    (hstep : (m₂, m₃) ∈ (scMemoryModel (Tid := Tid)).step t a) :
    ∃ m₂', (m₁, m₂') ∈ (scMemoryModel (Tid := Tid)).step t a ∧
      m₃ = Function.update m₂' y v := by
  cases a with
  | rd x u =>
      have hxy : x ≠ y := fun h ↦ hvar (by simp [MemAct.var, h])
      rcases hstep with ⟨hx, h3⟩
      change m₂ x = u at hx
      change m₃ = m₂ at h3
      rw [hm, Function.update_of_ne hxy] at hx
      exact ⟨m₁, ⟨hx, rfl⟩, h3.trans hm⟩
  | rdRS x u =>
      have hxy : x ≠ y := fun h ↦ hvar (by simp [MemAct.var, h])
      rcases hstep with ⟨hx, h3⟩
      change m₂ x = u at hx
      change m₃ = m₂ at h3
      rw [hm, Function.update_of_ne hxy] at hx
      exact ⟨m₁, ⟨hx, rfl⟩, h3.trans hm⟩
  | wr x u =>
      have hxy : x ≠ y := fun h ↦ hvar (by simp [MemAct.var, h])
      change m₃ = Function.update m₂ x u at hstep
      refine ⟨Function.update m₁ x u, rfl, ?_⟩
      rw [hstep, hm, Function.update_comm hxy]
  | wrWS x u =>
      have hxy : x ≠ y := fun h ↦ hvar (by simp [MemAct.var, h])
      change m₃ = Function.update m₂ x u at hstep
      refine ⟨Function.update m₁ x u, rfl, ?_⟩
      rw [hstep, hm, Function.update_comm hxy]
  | fence =>
      have h3 : m₃ = m₂ := hstep.symm
      exact ⟨m₁, rfl, h3.trans hm⟩

/-- Sequential Consistency satisfies all 15 axioms (`C1`–`C4`, `SV1`–`SV2`, `RW1`–`RW7`,
`FNC`, `MP`). -/
theorem scSystem_all_axioms [DecidableEq VarG] [DecidableEq VarL] [Nonempty VarL] :
    let TS := scSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)
    TS.AxiomC1 ∧ TS.AxiomC2 ∧ TS.AxiomC3 ∧ TS.AxiomC4 ∧
    TS.AxiomSV1 ∧ TS.AxiomSV2 ∧
    TS.AxiomRW1 ∧ TS.AxiomRW2 ∧ TS.AxiomRW3 ∧ TS.AxiomRW4 ∧
    TS.AxiomRW5 ∧ TS.AxiomRW6 ∧ TS.AxiomRW7 ∧
    TS.AxiomFNC ∧ TS.AxiomMP := by
  intro TS
  let M := scMemoryModel (Tid := Tid) (VarG := VarG) (Val := Val)
  have hbeta_eq : ∀ {σ₁ σ₂ : (VarL → Val) × (VarG → Val)}, σ₁.2 = σ₂.2 → (σ₁, σ₂) ∈ TS.beta :=
    fun h ↦ sc_id_mem_subset_beta h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- C1
    rw [WeakMemoryTS.axiomC1_iff]
    intro t a σ _
    exact (M.mem_vmax_iff).mpr trivial
  · -- C2
    rw [WeakMemoryTS.axiomC2_iff]
    intro σ σ' t t' a _ htr
    obtain ⟨hstep, hreg⟩ := (M.mem_trans_iff).mp htr
    have htr' : (σ, σ') ∈ TS.trans t' a := (M.mem_trans_iff).mpr ⟨hstep, hreg⟩
    exact ⟨σ', hbeta_eq rfl, ⟨σ', htr', hbeta_eq rfl⟩⟩
  · -- C3
    rw [WeakMemoryTS.axiomC3_iff]
    intro t a ⟨σ, σ'⟩ htr
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    refine ⟨σ, hbeta_eq rfl, ⟨σ', (M.mem_interf_iff).mpr ?_, hbeta_eq rfl⟩⟩
    cases a with
    | rd x r v => exact hstep.2.symm
    | rdRS x r v => exact hstep.2.symm
    | wr x v => exact hstep
    | wrWS x v => exact hstep
    | fence => exact hstep
  · -- C4
    rw [WeakMemoryTS.axiomC4_iff]
    intro t a b σ _ σ' _
    exact (M.mem_vmax_iff).mpr trivial
  · -- SV1
    rw [WeakMemoryTS.axiomSV1_iff]
    intro a b t t' hvar ⟨σ₁, σ₃⟩ ⟨σ₂, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    cases b with
    | rd _ _ _ =>
        have hm : σ₂.2 = σ₁.2 := hi.symm
        exact ⟨(a.updateReg σ₁.1, σ₃.2), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr rfl⟩
    | rdRS _ _ _ =>
        have hm : σ₂.2 = σ₁.2 := hi.symm
        exact ⟨(a.updateReg σ₁.1, σ₃.2), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr rfl⟩
    | fence =>
        have hm : σ₂.2 = σ₁.2 := hi.symm
        exact ⟨(a.updateReg σ₁.1, σ₃.2), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr rfl⟩
    | wr y v =>
        obtain ⟨m₂', h1, h2⟩ := sc_write_comm (t := t) (by simpa using hvar) hi hstep
        exact ⟨(a.updateReg σ₁.1, m₂'), (M.mem_trans_iff).mpr ⟨h1, rfl⟩,
          (M.mem_interf_iff).mpr h2⟩
    | wrWS y v =>
        obtain ⟨m₂', h1, h2⟩ := sc_write_comm (t := t) (by simpa using hvar) hi hstep
        exact ⟨(a.updateReg σ₁.1, m₂'), (M.mem_trans_iff).mpr ⟨h1, rfl⟩,
          (M.mem_interf_iff).mpr h2⟩
  · -- SV2
    rw [WeakMemoryTS.axiomSV2_iff]
    intro a b t t' _ σ _ σ' _
    exact (M.mem_vmax_iff).mpr trivial
  · -- RW1
    rw [WeakMemoryTS.axiomRW1_iff]
    intro t t' x a_r a_w ha_r ha_w hval ⟨σ₁, σ₃⟩ ⟨σ₂, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    have hr := Act.mem_RdOn_iff.mp ha_r
    have hw := Act.mem_WrOn_iff.mp ha_w
    have habsurd : ∀ vw vr, σ₂.2 = Function.update σ₁.2 x vw → σ₂.2 x = vr →
        some vr ≠ some vw → False := by
      intro vw vr hm hxr hne
      rw [hm, Function.update_self] at hxr
      exact hne (congrArg some hxr.symm)
    cases a_w with
    | wr xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            exact False.elim (habsurd vw vr hi hstep.1 (by simpa using hval))
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            exact False.elim (habsurd vw vr hi hstep.1 (by simpa using hval))
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | wrWS xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            exact False.elim (habsurd vw vr hi hstep.1 (by simpa using hval))
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            exact False.elim (habsurd vw vr hi hstep.1 (by simpa using hval))
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | rd _ _ _ => exact False.elim (Act.rd_not_mem_Wr _ _ _ hw.1)
    | rdRS _ _ _ => exact False.elim (Act.rdRS_not_mem_Wr _ _ _ hw.1)
    | fence => exact False.elim (Act.fence_not_mem_Wr hw.1)
  · -- RW2
    rw [WeakMemoryTS.axiomRW2_iff]
    intro a t t' x a_r _ ha_r ⟨σ₁, σ₃⟩ ⟨σ₂, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    have hr := (Act.mem_RdOn_iff.mp ha_r).1
    cases a_r with
    | rd _ _ _ =>
        have hm : σ₂.2 = σ₁.2 := hi.symm
        exact ⟨(a.updateReg σ₁.1, σ₃.2), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr rfl⟩
    | rdRS _ _ _ =>
        have hm : σ₂.2 = σ₁.2 := hi.symm
        exact ⟨(a.updateReg σ₁.1, σ₃.2), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr rfl⟩
    | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr)
    | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr)
    | fence => exact False.elim (Act.fence_not_mem_Rd hr)
  · -- RW3
    rw [WeakMemoryTS.axiomRW3_iff]
    intro a t t' x a_r _ _ σ _ σ' _
    exact (M.mem_vmax_iff).mpr trivial
  · -- RW4
    rw [WeakMemoryTS.axiomRW4_iff]
    intro x t σ _
    obtain ⟨r₀⟩ := ‹Nonempty VarL›
    refine SetRel.mem_dom.mpr ⟨(Function.update σ.1 r₀ (σ.2 x), σ.2), ?_⟩
    exact TS.mem_transSet_iff.mpr
      ⟨.rd x r₀ (σ.2 x), Act.mem_RdOn_iff.mpr ⟨Act.rd_mem_Rd x r₀ _, Act.var_rd x r₀ _⟩,
        (M.mem_trans_iff).mpr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  · -- RW5
    rw [WeakMemoryTS.axiomRW5_iff]
    intro x t a_w v ha_w σ _ σ' htr
    obtain ⟨r₀⟩ := ‹Nonempty VarL›
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    have hw := Act.mem_WrOnVal_iff.mp ha_w
    have hx' : σ'.2 x = v := by
      cases a_w with
      | wr xw vw =>
          have h1 : xw = x := Option.some.inj (by simpa using hw.2.2)
          have h2 : vw = v := Option.some.inj (by simpa using hw.2.1)
          subst h1 h2
          change σ'.2 = Function.update σ.2 xw vw at hstep
          simp [hstep]
      | wrWS xw vw =>
          have h1 : xw = x := Option.some.inj (by simpa using hw.2.2)
          have h2 : vw = v := Option.some.inj (by simpa using hw.2.1)
          subst h1 h2
          change σ'.2 = Function.update σ.2 xw vw at hstep
          simp [hstep]
      | rd _ _ _ => simp at hw
      | rdRS _ _ _ => simp at hw
      | fence => simp at hw
    refine SetRel.mem_dom.mpr ⟨(Function.update σ'.1 r₀ v, σ'.2), ?_⟩
    exact TS.mem_transSet_iff.mpr
      ⟨.rd x r₀ v, Act.rd_mem_RdOnVal x r₀ v, (M.mem_trans_iff).mpr ⟨⟨hx', rfl⟩, rfl⟩⟩
  · -- RW6
    rw [WeakMemoryTS.axiomRW6_iff]
    intro x t σ _
    refine Set.mem_iUnion.mpr ⟨σ.2 x, ?_⟩
    rw [WeakMemoryTS.mem_definiteVal_iff]
    intro u hu
    rw [WeakMemoryTS.mem_impossibleVal_iff]
    intro a ha σ' htr
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    have hrv := Act.mem_RdOnVal_iff.mp ha
    cases a with
    | rd xr rr vr =>
        have h1 : xr = x := Option.some.inj (by simpa using hrv.2.2)
        have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
        subst h1 h2
        exact hu hstep.1.symm
    | rdRS xr rr vr =>
        have h1 : xr = x := Option.some.inj (by simpa using hrv.2.2)
        have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
        subst h1 h2
        exact hu hstep.1.symm
    | wr _ _ => simp at hrv
    | wrWS _ _ => simp at hrv
    | fence => simp at hrv
  · -- RW7
    rw [WeakMemoryTS.axiomRW7_iff]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact (M.mem_vmax_iff).mpr trivial
  · -- FNC
    rw [WeakMemoryTS.axiomFNC_iff]
    intro _ _ _ _ _ _ _
    exact (M.mem_vmax_iff).mpr trivial
  · -- MP
    rw [WeakMemoryTS.axiomMP_iff]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact (M.mem_vmax_iff).mpr trivial

/-- Joint non-vacuity witness on SC: the zero-initialized state satisfies `wrcPre` and the WRC
proof outline is valid on `scSystem` (`Tid = Fin 3`, `VarG = Fin 2`, `VarL = Fin 3`, `Val = ℕ`). -/
theorem scSystem_wrc_valid_and_inhabited :
    let TS := scSystem (Tid := Fin 3) (VarG := Fin 2) (VarL := Fin 3) (Val := ℕ)
    TS.ValidProofOutline (wrcOutline TS 0 1 0 1 2 0 1) ∧
    ((fun _ ↦ (0 : ℕ)), (fun _ ↦ (0 : ℕ))) ∈ wrcPre TS 0 1 0 1 0 := by
  intro TS
  let M := scMemoryModel (Tid := Fin 3) (VarG := Fin 2) (Val := ℕ)
  obtain ⟨_, hC2, hC3, hC4, hSV1, hSV2, _, hRW2, hRW3, _, hRW5, hRW6, hRW7, _, hMP⟩ :=
    scSystem_all_axioms (Tid := Fin 3) (VarG := Fin 2) (VarL := Fin 3) (Val := ℕ)
  refine ⟨wrc_proofOutline_valid TS 0 1 0 1 2 0 1 scSystem_hasLocalSemantics
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7 hMP, ?_⟩
  rw [mem_wrcPre_iff]
  have hzero : ∀ (x : Fin 2) (t : Fin 3),
      ((fun _ : Fin 3 ↦ (0 : ℕ)), (fun _ : Fin 2 ↦ (0 : ℕ))) ∈ TS.maxVal x 0 t := by
    intro x t
    refine TS.mem_maxVal_iff.mpr ⟨?_, ?_⟩
    · rw [WeakMemoryTS.mem_definiteVal_iff]
      intro u hu
      rw [WeakMemoryTS.mem_impossibleVal_iff]
      intro a ha σ' htr
      obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
      have hrv := Act.mem_RdOnVal_iff.mp ha
      cases a with
      | rd xr rr vr =>
          have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
          subst h2
          exact hu hstep.1.symm
      | rdRS xr rr vr =>
          have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
          subst h2
          exact hu hstep.1.symm
      | wr _ _ => simp at hrv
      | wrWS _ _ => simp at hrv
      | fence => simp at hrv
    · rw [WeakMemoryTS.mem_maxView_iff]
      intro _ _
      exact (M.mem_vmax_iff).mpr trivial
  exact ⟨hzero 0 wrcT1, hzero 0 wrcT2, hzero 1 wrcT3, rfl, rfl⟩

end SC

end Papers.arxiv_2309_01433
