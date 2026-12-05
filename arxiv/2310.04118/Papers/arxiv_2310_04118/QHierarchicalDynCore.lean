module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.QHierarchicalVTreeFactor
public import Papers.arxiv_2310_04118.RAMTableOps

import Mathlib.Tactic.Linarith

/-!
# Core `URAM` Memory Layout and Node-Update Primitives for q-Hierarchical Maintenance

This module implements the `URAM` memory layout, shifted `SumMaintainable` wrappers, partial
bottom-up invariant `PartialVTreeInv`, and verified constant-time node-update programs
(`computeLocalWProg`, `updateBoundNodeProg`, `updateFreeNodeProg`, `updateRootProg`) supporting
dynamic maintenance of q-hierarchical conjunctive queries without inequalities over any
sum-maintainable zero-divisor-free commutative semiring (`sections-evaluation.tex`).
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Auxiliary Helpers (`seqFold`, Tuple-Encoding Cast, Shifted `SumMaintainable`) -/

/-- Right-folded sequential composition of `URAMStmt`s (always terminates in `.skip`). -/
@[expose] public def seqFold (l : List URAMStmt) : URAMStmt :=
  l.foldr URAMStmt.seq .skip

public theorem seqFold_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {l : List URAMStmt} (h : ∀ s ∈ l, s.Valid ops) : (seqFold l).Valid ops := by
  induction l with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨h s List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

public theorem encodePNatTuple_cast {m n : ℕ} (h : m = n) (f : Fin n → ℕ+) :
    encodePNatTuple (fun r : Fin m => f (Fin.cast h r)) = encodePNatTuple f := by
  subst h; rfl

/-- Shifted representation invariant for a `SumMaintainable` structure placed at bank `shiftB`. -/
@[expose] public def sumShiftedInv {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftB : ℕ) (M : ℕ → Multiset K) (σ : URAMState K) : Prop :=
  S.Inv M (σ.shiftedView 0 shiftB)

public theorem sumShiftedInv_empty {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftB : ℕ) {σ : URAMState K}
    (h0 : ∀ b < S.bankWidth, ∀ a, σ.nMem (b + shiftB) a = 0 ∧ σ.kMem (b + shiftB) a = 0) :
    sumShiftedInv S shiftB (fun _ => 0) σ :=
  S.inv_empty (σ.shiftedView 0 shiftB) h0

public theorem sumShiftedInv_frame {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftB : ℕ) (M : ℕ → Multiset K) {σ₁ σ₂ : URAMState K}
    (heq : ∀ b, shiftB ≤ b → b < shiftB + S.bankWidth →
      σ₁.nMem b = σ₂.nMem b ∧ σ₁.kMem b = σ₂.kMem b)
    (h : sumShiftedInv S shiftB M σ₁) : sumShiftedInv S shiftB M σ₂ := by
  refine S.inv_frame M (σ₁.shiftedView 0 shiftB) (σ₂.shiftedView 0 shiftB) (fun b hb a => ?_) h
  have hba := heq (b + shiftB) (by omega) (by omega)
  exact ⟨congrFun hba.1 a, congrFun hba.2 a⟩

public theorem sumShiftedIns_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftR shiftB : ℕ) (M : ℕ → Multiset K) {σ : URAMState K}
    (hinv : sumShiftedInv S shiftB M σ) :
    ∃ σ' t, URAMExec ops (S.insProg.shift shiftR shiftB) σ σ' t ∧
      t ≤ S.cost ∧
      sumShiftedInv S shiftB
        (Function.update M (σ.nReg shiftR) (σ.kReg shiftR ::ₘ M (σ.nReg shiftR))) σ' ∧
      (∀ r < shiftR, σ'.nReg r = σ.nReg r) ∧
      (∀ r < shiftR, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b < shiftB ∨ shiftB + S.bankWidth ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  let τ := σ.shiftedView shiftR shiftB
  have hinv_τ : S.Inv M τ :=
    S.inv_frame M (σ.shiftedView 0 shiftB) τ (fun _ _ _ => ⟨rfl, rfl⟩) hinv
  rcases S.ins_spec M τ hinv_τ with ⟨τ', t, hex, ht, hinv'⟩
  have hsh := hex.shift_from shiftR shiftB
  let σ' := σ.spliceShift shiftR shiftB τ'
  refine ⟨σ', t, hsh, ht, ?_, ?_, ?_, ?_⟩
  · have hEq : ∀ b < S.bankWidth, ∀ a,
        τ'.nMem b a = (σ'.shiftedView 0 shiftB).nMem b a ∧
        τ'.kMem b a = (σ'.shiftedView 0 shiftB).kMem b a := fun b _ a => by
      simp [σ', URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hinv'' := S.inv_frame _ τ' (σ'.shiftedView 0 shiftB) hEq hinv'
    have hn0 : τ.nReg 0 = σ.nReg shiftR := by simp [τ, URAMState.shiftedView_eq]
    have hk0 : τ.kReg 0 = σ.kReg shiftR := by simp [τ, URAMState.shiftedView_eq]
    rw [hn0, hk0] at hinv''
    exact hinv''
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · intro b hb
    rcases hb with hlt | hge
    · simp [σ', URAMState.spliceShift_eq, hlt]
    · have hnotlt : ¬ (b < shiftB) := by omega
      have hnotN : b - shiftB ∉ S.insProg.writesNBank := fun hm => by
        have := S.ins_writesN _ hm; omega
      have hnotK : b - shiftB ∉ S.insProg.writesKBank := fun hm => by
        have := S.ins_writesK _ hm; omega
      have hN := URAMExec.nMem_preserved hex hnotN
      have hK := URAMExec.kMem_preserved hex hnotK
      refine ⟨funext fun a => ?_, funext fun a => ?_⟩
      · simp only [σ', URAMState.spliceShift_eq, hnotlt, ↓reduceIte]
        rw [congrFun hN a]; dsimp only [τ, URAMState.shiftedView_eq]
        rw [Nat.sub_add_cancel (by omega)]
      · simp only [σ', URAMState.spliceShift_eq, hnotlt, ↓reduceIte]
        rw [congrFun hK a]; dsimp only [τ, URAMState.shiftedView_eq]
        rw [Nat.sub_add_cancel (by omega)]

public theorem sumShiftedDel_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftR shiftB : ℕ) (M : ℕ → Multiset K) {σ : URAMState K}
    (hinv : sumShiftedInv S shiftB M σ) (m' : Multiset K)
    (hm : M (σ.nReg shiftR) = σ.kReg shiftR ::ₘ m') :
    ∃ σ' t, URAMExec ops (S.delProg.shift shiftR shiftB) σ σ' t ∧
      t ≤ S.cost ∧
      sumShiftedInv S shiftB (Function.update M (σ.nReg shiftR) m') σ' ∧
      (∀ r < shiftR, σ'.nReg r = σ.nReg r) ∧
      (∀ r < shiftR, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b < shiftB ∨ shiftB + S.bankWidth ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  let τ := σ.shiftedView shiftR shiftB
  have hinv_τ : S.Inv M τ :=
    S.inv_frame M (σ.shiftedView 0 shiftB) τ (fun _ _ _ => ⟨rfl, rfl⟩) hinv
  have hm_τ : M (τ.nReg 0) = τ.kReg 0 ::ₘ m' := by
    simpa [τ, URAMState.shiftedView_eq, Nat.zero_add] using hm
  rcases S.del_spec M τ hinv_τ m' hm_τ with ⟨τ', t, hex, ht, hinv'⟩
  have hsh := hex.shift_from shiftR shiftB
  let σ' := σ.spliceShift shiftR shiftB τ'
  refine ⟨σ', t, hsh, ht, ?_, ?_, ?_, ?_⟩
  · have hEq : ∀ b < S.bankWidth, ∀ a,
        τ'.nMem b a = (σ'.shiftedView 0 shiftB).nMem b a ∧
        τ'.kMem b a = (σ'.shiftedView 0 shiftB).kMem b a := fun b _ a => by
      simp [σ', URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hinv'' := S.inv_frame _ τ' (σ'.shiftedView 0 shiftB) hEq hinv'
    have hn0 : τ.nReg 0 = σ.nReg shiftR := by simp [τ, URAMState.shiftedView_eq]
    rw [hn0] at hinv''
    exact hinv''
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · intro b hb
    rcases hb with hlt | hge
    · simp [σ', URAMState.spliceShift_eq, hlt]
    · have hnotlt : ¬ (b < shiftB) := by omega
      have hnotN : b - shiftB ∉ S.delProg.writesNBank := fun hm => by
        have := S.del_writesN _ hm; omega
      have hnotK : b - shiftB ∉ S.delProg.writesKBank := fun hm => by
        have := S.del_writesK _ hm; omega
      have hN := URAMExec.nMem_preserved hex hnotN
      have hK := URAMExec.kMem_preserved hex hnotK
      refine ⟨funext fun a => ?_, funext fun a => ?_⟩
      · simp only [σ', URAMState.spliceShift_eq, hnotlt, ↓reduceIte]
        rw [congrFun hN a]; dsimp only [τ, URAMState.shiftedView_eq]
        rw [Nat.sub_add_cancel (by omega)]
      · simp only [σ', URAMState.spliceShift_eq, hnotlt, ↓reduceIte]
        rw [congrFun hK a]; dsimp only [τ, URAMState.shiftedView_eq]
        rw [Nat.sub_add_cancel (by omega)]

public theorem sumShiftedSum_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (shiftR shiftB : ℕ) (M : ℕ → Multiset K) {σ : URAMState K}
    (hinv : sumShiftedInv S shiftB M σ) :
    ∃ σ' t, URAMExec ops (S.sumProg.shift shiftR shiftB) σ σ' t ∧
      t ≤ S.cost ∧
      σ'.kReg shiftR = (M (σ.nReg shiftR)).sum ∧
      (∀ r < shiftR, σ'.nReg r = σ.nReg r) ∧
      (∀ r < shiftR, σ'.kReg r = σ.kReg r) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem := by
  let τ := σ.shiftedView shiftR shiftB
  have hinv_τ : S.Inv M τ :=
    S.inv_frame M (σ.shiftedView 0 shiftB) τ (fun _ _ _ => ⟨rfl, rfl⟩) hinv
  rcases S.sum_spec M τ hinv_τ with ⟨τ', t, hex, ht, hres, _⟩
  have hsh := hex.shift_from shiftR shiftB
  let σ' := σ.spliceShift shiftR shiftB τ'
  refine ⟨σ', t, hsh, ht, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [σ', τ, URAMState.spliceShift_eq, URAMState.shiftedView_eq, Nat.zero_add] using hres
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · intro r hr; simp [σ', URAMState.spliceShift_eq, hr]
  · ext b a
    by_cases hlt : b < shiftB
    · simp [σ', URAMState.spliceShift_eq, hlt]
    · simp only [σ', URAMState.spliceShift_eq, hlt, ↓reduceIte]
      have hN := URAMExec.nMem_preserved hex (b := b - shiftB) (by rw [S.sum_writesN]; simp)
      rw [congrFun hN a]; dsimp only [τ,
        URAMState.shiftedView_eq]; rw [Nat.sub_add_cancel (by omega)]
  · ext b a
    by_cases hlt : b < shiftB
    · simp [σ', URAMState.spliceShift_eq, hlt]
    · simp only [σ', URAMState.spliceShift_eq, hlt, ↓reduceIte]
      have hK := URAMExec.kMem_preserved hex (b := b - shiftB) (by rw [S.sum_writesK]; simp)
      rw [congrFun hK a]; dsimp only [τ,
        URAMState.shiftedView_eq]; rw [Nat.sub_add_cancel (by omega)]

/-! ## 2. Disjoint Memory Layout for `QHVTree` -/

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-- Bank storing atom `a`'s values keyed by `encodePNatTuple κ`. -/
@[expose] public def atomBank (B0 : ℕ) (a : Fin Q.atoms.length) : ℕ :=
  B0 + a.val

/-- Bank storing `boundVal` at bound node `i` keyed by `encodePNatTuple κ`. -/
@[expose] public def valBank (B0 : ℕ) (i : Fin T.vars.length) : ℕ :=
  B0 + Q.atoms.length + i.val

/-- Bank storing 0/1 activity flag at free node `i` keyed by `encodePNatTuple κ`. -/
@[expose] public def actBank (B0 : ℕ) (i : Fin T.vars.length) : ℕ :=
  B0 + Q.atoms.length + T.vars.length + i.val

/-- Bank storing `activeCount` at free node `c` keyed by `encodePNatTuple pκ`. -/
@[expose] public def cntBank (B0 : ℕ) (c : Fin T.vars.length) : ℕ :=
  B0 + Q.atoms.length + 2 * T.vars.length + c.val

/-- Base bank of the `SumMaintainable` structure for bound node `c` (stride `sumW + 1`). -/
@[expose] public def sumBase (B0 sumW : ℕ) (c : Fin T.vars.length) : ℕ :=
  B0 + Q.atoms.length + 3 * T.vars.length + c.val * (sumW + 1)

/-- Base bank of the root `DLTable` (width `dlWidth 0 = 5`). -/
@[expose] public def rootDLBase (B0 sumW : ℕ) : ℕ :=
  B0 + Q.atoms.length + 3 * T.vars.length + T.vars.length * (sumW + 1)

/-- Base bank of the `idx`-th free variable node's `DLTable` (width `dlWidth 1 = 6`). -/
@[expose] public def freeDLBase (B0 sumW : ℕ) (idx : Fin T.freeVarNodes.length) : ℕ :=
  T.rootDLBase B0 sumW + dlWidth 0 + idx.val * dlWidth 1

public theorem sumBase_lt_rootDLBase (B0 sumW : ℕ) (c : Fin T.vars.length) :
    T.sumBase B0 sumW c + sumW < T.rootDLBase B0 sumW := by
  dsimp only [sumBase, rootDLBase]
  have h1 : (c.val + 1) * (sumW + 1) ≤ T.vars.length * (sumW + 1) :=
    Nat.mul_le_mul_right _ c.isLt
  nlinarith

public theorem sumBase_disjoint (B0 sumW : ℕ) {c₁ c₂ : Fin T.vars.length} (hne : c₁ ≠ c₂)
    {b : ℕ} (h1 : T.sumBase B0 sumW c₁ ≤ b) (h2 : b < T.sumBase B0 sumW c₁ + sumW) :
    b < T.sumBase B0 sumW c₂ ∨ T.sumBase B0 sumW c₂ + sumW ≤ b := by
  dsimp only [sumBase] at h1 h2 ⊢
  have hv : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · left
    have : (c₁.val + 1) * (sumW + 1) ≤ c₂.val * (sumW + 1) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · right
    have : (c₂.val + 1) * (sumW + 1) ≤ c₁.val * (sumW + 1) := Nat.mul_le_mul_right _ hgt
    nlinarith

public theorem freeDLBase_disjoint (B0 sumW : ℕ) {idx₁ idx₂ : Fin T.freeVarNodes.length}
    (hne : idx₁ ≠ idx₂) {b : ℕ} (h1 : T.freeDLBase B0 sumW idx₁ ≤ b)
    (h2 : b < T.freeDLBase B0 sumW idx₁ + dlWidth 1) :
    b < T.freeDLBase B0 sumW idx₂ ∨ T.freeDLBase B0 sumW idx₂ + dlWidth 1 ≤ b := by
  simp only [freeDLBase, dlWidth_eq] at h1 h2 ⊢
  have hv : idx₁.val ≠ idx₂.val := fun h => hne (Fin.ext h)
  omega

/-! ## 3. Semantic Maps and `PartialVTreeInv` / `VTreeMemInv` -/

/-- Multiset family indexed by `encodePNatTuple pκ` for bound node `c`. -/
@[expose] public noncomputable def sumFamily {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false) :
    ℕ → Multiset K :=
  fun s =>
    @dite _ (∃ pκ : Fin (T.anc (T.parent c)).length → ℕ+, encodePNatTuple pκ = s)
      (Classical.propDecidable _)
      (fun h => T.boundMultiset hno hqh A c hb (Classical.choose h)) (fun _ => 0)

public theorem sumFamily_encode {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+) :
    T.sumFamily hno hqh A c hb (encodePNatTuple pκ) = T.boundMultiset hno hqh A c hb pκ := by
  classical
  have hex : ∃ pκ' : Fin (T.anc (T.parent c)).length → ℕ+,
      encodePNatTuple pκ' = encodePNatTuple pκ := ⟨pκ, rfl⟩
  dsimp only [sumFamily]
  simp only [hex, ↓reduceDIte]
  have heq := encodePNatTuple_injective _ (Classical.choose_spec hex)
  rw [heq]

public theorem sumFamily_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false) :
    T.sumFamily hno hqh (0 : T.VTreeState K) c hb = fun _ => 0 := by
  classical
  funext s
  dsimp only [sumFamily]
  split_ifs with h
  · exact T.boundMultiset_zero hno hqh c hb _
  · rfl

public theorem sumFamily_eq_of_not_isAnc {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (hnot : ¬ T.isAnc (some c) (T.owner a₀)) :
    T.sumFamily hno hqh (T.singleAtomUpdate A a₀ κ₀ v) c hb = T.sumFamily hno hqh A c hb := by
  classical
  funext s
  dsimp only [sumFamily]
  split_ifs with h
  · let pκ := Classical.choose h
    have hagree : ∀ x, T.boundVal (T.singleAtomUpdate A a₀ κ₀ v) c (T.snocTuple c pκ x) =
        T.boundVal A c (T.snocTuple c pκ x) := fun x =>
      T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _
        (T.not_onPath_of_not_isAnc _ hnot)
    rcases T.boundVal_finite_support hno hqh A c hb with ⟨S, hS⟩
    let F := S.image (T.selfVal c)
    have hFA : ∀ x, T.boundVal A c (T.snocTuple c pκ x) ≠ 0 → x ∈ F := fun x hx =>
      Finset.mem_image.mpr ⟨T.snocTuple c pκ x, hS _ hx, T.selfVal_snocTuple c pκ x⟩
    have hFA' : ∀ x, T.boundVal (T.singleAtomUpdate A a₀ κ₀ v) c (T.snocTuple c pκ x) ≠ 0 →
        x ∈ F := fun x hx => hFA x (by rwa [← hagree x])
    rw [T.boundMultiset_eq_of_finset hno hqh _ c hb pκ F hFA',
      T.boundMultiset_eq_of_finset hno hqh A c hb pκ F hFA]
    simp only [hagree]
  · rfl

/-- Root `DLTable` semantic map (0-ary key, 0-ary value). -/
@[expose] public noncomputable def rootDLMap {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) : (Fin 0 → ℕ+) → (Fin 0 → ℕ+) → K :=
  fun _ _ => T.activeWeight A none Fin.elim0

/-- Free variable node `DLTable` semantic map (parent key, 1-ary value `x`). -/
@[expose] public noncomputable def freeDLMap {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (i : Fin T.vars.length) :
    (Fin (T.anc (T.parent i)).length → ℕ+) → (Fin 1 → ℕ+) → K :=
  fun pκ x => T.activeWeight A (some i) (T.snocTuple i pκ (x 0))

/-- Partial bottom-up representation invariant during a single-atom transition `A ↦ A'`:
atoms already reflect `A'`, while each node `u` reflects `A'` if `u ∈ done` and `A` otherwise. -/
@[expose] public def PartialVTreeInv {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A A' : T.VTreeState K) (done : Finset (Option (Fin T.vars.length)))
    (σ : URAMState K) : Prop :=
  (∀ (a : Fin Q.atoms.length) (κ : Fin (T.anc (T.owner a)).length → ℕ+),
    σ.kMem (atomBank B0 a) (encodePNatTuple κ) = A' a κ) ∧
  (∀ (i : Fin T.vars.length) (hb : T.isFreeNode (some i) = false),
    (∀ κ, σ.kMem (T.valBank B0 i) (encodePNatTuple κ) =
      T.boundVal (if some i ∈ done then A' else A) i κ) ∧
    sumShiftedInv S (T.sumBase B0 S.bankWidth i)
      (T.sumFamily hno hqh (if some i ∈ done then A' else A) i hb) σ) ∧
  (∀ (idx : Fin T.freeVarNodes.length),
    let i := T.freeVarNodes[idx]
    (∀ κ, σ.nMem (T.actBank B0 i) (encodePNatTuple κ) =
      @ite _ (T.isActiveIdx (if some i ∈ done then A' else A) i κ)
        (Classical.propDecidable _) 1 0) ∧
    (∀ pκ, σ.nMem (T.cntBank B0 i) (encodePNatTuple pκ) =
      T.activeCount (if some i ∈ done then A' else A) i rfl pκ) ∧
    DLInv (T.freeDLBase B0 S.bankWidth idx) (T.anc (T.parent i)).length 1
      (T.freeDLMap (if some i ∈ done then A' else A) i) σ) ∧
  DLInv (T.rootDLBase B0 S.bankWidth) 0 0
    (T.rootDLMap (if none ∈ done then A' else A)) σ

/-- Full quiescent memory invariant representing state `A`. -/
@[expose] public def VTreeMemInv {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (σ : URAMState K) : Prop :=
  T.PartialVTreeInv hno hqh S B0 A A ∅ σ

/-- All-zero memory at banks `≥ B0` satisfies `VTreeMemInv` for the empty state `0`. -/
public theorem vtreeMemInv_zero {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    {σ : URAMState K} (h0 : ∀ b ≥ B0, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    T.VTreeMemInv hno hqh S B0 (0 : T.VTreeState K) σ := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a κ; exact (h0 (atomBank B0 a) (by unfold atomBank; omega) _).2
  · intro i hb
    refine ⟨fun κ => ?_, ?_⟩
    · simp only [Finset.notMem_empty, ↓reduceIte, T.boundVal_zero hno hqh i hb]
      exact (h0 (T.valBank B0 i) (by unfold valBank; omega) _).2
    · simp only [Finset.notMem_empty, ↓reduceIte, T.sumFamily_zero hno hqh i hb]
      exact sumShiftedInv_empty S (T.sumBase B0 S.bankWidth i) fun b _ a =>
        h0 (b + T.sumBase B0 S.bankWidth i) (by unfold sumBase; omega) a
  · intro idx
    refine ⟨fun κ => ?_, fun pκ => ?_, ?_⟩
    · simp only [Finset.notMem_empty, ↓reduceIte]
      have hna := T.isActiveIdx_zero (K := K) hno hqh T.freeVarNodes[idx] κ
      simp only [hna, ↓reduceIte]
      exact (h0 (T.actBank B0 T.freeVarNodes[idx]) (by unfold actBank; omega) _).1
    · simp only [Finset.notMem_empty, ↓reduceIte,
        T.activeCount_zero hno hqh T.freeVarNodes[idx] rfl pκ]
      exact (h0 (T.cntBank B0 T.freeVarNodes[idx]) (by unfold cntBank; omega) _).1
    · simp only [Finset.notMem_empty, ↓reduceIte]
      have hmap : T.freeDLMap (0 : T.VTreeState K) T.freeVarNodes[idx] = fun _ _ => 0 := by
        funext pκ x; exact T.activeWeight_zero hno hqh (some T.freeVarNodes[idx]) _
      rw [hmap]
      exact dlInv_empty _ _ _ fun b hb1 _ a =>
        h0 b (by unfold freeDLBase rootDLBase at hb1; omega) a
  · simp only [Finset.notMem_empty, ↓reduceIte]
    have hmap : T.rootDLMap (0 : T.VTreeState K) = fun _ _ => 0 := by
      funext _ _; exact T.activeWeight_zero hno hqh none Fin.elim0
    rw [hmap]
    exact dlInv_empty _ _ _ fun b hb1 _ a =>
      h0 b (by unfold rootDLBase at hb1; omega) a

/-- Writing `v` to `atomBank B0 a₀` transitions `VTreeMemInv A` to `PartialVTreeInv A A' ∅`. -/
public theorem partialVTreeInv_after_atomWrite {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {σ σ' : URAMState K}
    (hinv : T.VTreeMemInv hno hqh S B0 A σ)
    (hn : σ'.nMem = σ.nMem)
    (hk_other : ∀ b ≠ atomBank B0 a₀, σ'.kMem b = σ.kMem b)
    (hk_same : σ'.kMem (atomBank B0 a₀) =
      Function.update (σ.kMem (atomBank B0 a₀)) (encodePNatTuple κ₀) v) :
    T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) ∅ σ' := by
  classical
  rcases hinv with ⟨hat, hbd, hfr, hrt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a κ
    by_cases ha : a = a₀
    · subst ha
      rw [hk_same]
      simp only [singleAtomUpdate_eq]
      rw [Function.update_self, Finsupp.update_apply]
      by_cases hκ : κ = κ₀
      · subst hκ; simp
      · have hne : encodePNatTuple κ ≠ encodePNatTuple κ₀ :=
          fun h => hκ (encodePNatTuple_injective _ h)
        rw [Function.update_of_ne hne]; simp only [hκ, ↓reduceIte]; exact hat a κ
    · have hne : atomBank B0 a ≠ atomBank B0 a₀ := by
        unfold atomBank; intro h; exact ha (Fin.ext (by omega))
      rw [hk_other _ hne]
      simp only [singleAtomUpdate_eq]; rw [Function.update_of_ne ha]; exact hat a κ
  · intro i hb
    rcases hbd i hb with ⟨hval, hsum⟩
    refine ⟨fun κ => ?_, ?_⟩
    · rw [hk_other _ (by unfold valBank atomBank; omega)]; exact hval κ
    · exact sumShiftedInv_frame S (T.sumBase B0 S.bankWidth i) _
        (fun b hb1 _ => ⟨by rw [hn], by rw [hk_other b (by unfold sumBase atomBank at *; omega)]⟩)
        hsum
  · intro idx
    rcases hfr idx with ⟨hact, hcnt, hdl⟩
    refine ⟨fun κ => by rw [hn]; exact hact κ, fun pκ => by rw [hn]; exact hcnt pκ, ?_⟩
    rcases hdl with ⟨rep⟩
    exact ⟨rep.frame fun b hb1 _ =>
      ⟨by rw [hn], by rw [hk_other b (by unfold freeDLBase rootDLBase atomBank at *; omega)]⟩⟩
  · rcases hrt with ⟨rep⟩
    exact ⟨rep.frame fun b hb1 _ =>
      ⟨by rw [hn], by rw [hk_other b (by unfold rootDLBase atomBank at *; omega)]⟩⟩

/-- Once every ancestor of `T.owner a₀` is in `done`, `PartialVTreeInv` implies `VTreeMemInv A'`. -/
public theorem partialVTreeInv_finish {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))} {σ : URAMState K}
    (hcov : ∀ u, T.isAnc u (T.owner a₀) → u ∈ done)
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ) :
    T.VTreeMemInv hno hqh S B0 (T.singleAtomUpdate A a₀ κ₀ v) σ := by
  classical
  let A' := T.singleAtomUpdate A a₀ κ₀ v
  rcases hinv with ⟨hat, hbd, hfr, hrt⟩
  refine ⟨hat, ?_, ?_, ?_⟩
  · intro i hb
    rcases hbd i hb with ⟨hval, hsum⟩
    by_cases hmem : some i ∈ done
    · simp only [hmem, ↓reduceIte] at hval hsum
      simpa only [Finset.notMem_empty, ↓reduceIte] using ⟨hval, hsum⟩
    · have hnot : ¬ T.isAnc (some i) (T.owner a₀) := fun h => hmem (hcov _ h)
      refine ⟨fun κ => ?_, ?_⟩
      · have hv := hval κ
        simp only [hmem, ↓reduceIte] at hv
        simp only [Finset.notMem_empty, ↓reduceIte]
        rw [hv]
        exact (T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i κ
          (T.not_onPath_of_not_isAnc _ hnot)).symm
      · simp only [hmem, ↓reduceIte] at hsum
        simp only [Finset.notMem_empty, ↓reduceIte]
        rwa [T.sumFamily_eq_of_not_isAnc hno hqh A a₀ κ₀ v i hb hnot]
  · intro idx
    rcases hfr idx with ⟨hact, hcnt, hdl⟩
    by_cases hmem : some T.freeVarNodes[idx] ∈ done
    · simp only [hmem, ↓reduceIte] at hact hcnt hdl
      simpa only [Finset.notMem_empty, ↓reduceIte] using ⟨hact, hcnt, hdl⟩
    · have hnot : ¬ T.isAnc (some T.freeVarNodes[idx]) (T.owner a₀) := fun h => hmem (hcov _ h)
      have hact_eq : ∀ (κ : Fin (T.anc (some T.freeVarNodes[idx])).length → ℕ+),
          T.isActiveIdx A' (T.freeVarNodes[idx]) κ ↔
          T.isActiveIdx A (T.freeVarNodes[idx]) κ := fun κ =>
        T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (T.freeVarNodes[idx]) κ
          (T.not_onPath_of_not_isAnc _ hnot)
      have hlw_eq : ∀ (κ : Fin (T.anc (some T.freeVarNodes[idx])).length → ℕ+),
          T.localW A' (some T.freeVarNodes[idx]) κ =
          T.localW A (some T.freeVarNodes[idx]) κ := fun κ =>
        T.localW_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (some T.freeVarNodes[idx]) κ
          (T.not_onPath_of_not_isAnc _ hnot)
      refine ⟨fun κ => ?_, fun pκ => ?_, ?_⟩
      · have h := hact κ; simp only [hmem, ↓reduceIte] at h
        simp only [Finset.notMem_empty, ↓reduceIte]; rw [h]
        by_cases hc : T.isActiveIdx A T.freeVarNodes[idx] κ
        · have hc' : T.isActiveIdx A' T.freeVarNodes[idx] κ := (hact_eq κ).mpr hc
          simp only [A'] at hc'; simp only [hc, hc', ↓reduceIte]
        · have hc' : ¬ T.isActiveIdx A' T.freeVarNodes[idx] κ := mt (hact_eq κ).mp hc
          simp only [A'] at hc'; simp only [hc, hc', ↓reduceIte]
      · have h := hcnt pκ; simp only [hmem, ↓reduceIte] at h
        simp only [Finset.notMem_empty, ↓reduceIte]; rw [h]
        simp only [activeCount_eq]
        congr 1; ext x; exact (hact_eq _).symm
      · simp only [hmem, ↓reduceIte] at hdl
        simp only [Finset.notMem_empty, ↓reduceIte]
        have hmap : T.freeDLMap A' T.freeVarNodes[idx] = T.freeDLMap A T.freeVarNodes[idx] := by
          funext pκ x
          simp only [freeDLMap, activeWeight_eq, isActive_some]
          by_cases hc : T.isActiveIdx A T.freeVarNodes[idx]
              (T.snocTuple T.freeVarNodes[idx] pκ (x 0))
          · have hc' := (hact_eq _).mpr hc
            simp only [hc, hc', ↓reduceIte, hlw_eq]
          · have hc' := mt (hact_eq _).mp hc
            simp only [hc, hc', ↓reduceIte]
        rwa [hmap]
  · have hmem : (none : Option (Fin T.vars.length)) ∈ done := hcov none trivial
    simp only [hmem, ↓reduceIte] at hrt
    simpa only [Finset.notMem_empty, ↓reduceIte] using hrt

/-! ## 4. Verified Node-Update `URAM` Programs -/

/-- Compute `encodePNatTuple κ_u` into `nReg S0` and `localW A' u κ_u` into `kReg S0`
(where `S0 := baseR +
  T.vars.length`), writing ZERO memory banks and preserving all `nReg r < S0`. -/
@[expose] public noncomputable def computeLocalWProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (u : Option (Fin T.vars.length)) (baseR : ℕ) : URAMStmt :=
  let S0 := baseR + T.vars.length
  let keyRegs : Fin (T.anc u).length → ℕ := fun r => baseR + r.val
  let atomSteps : List URAMStmt := (T.atomsAt u).map fun a =>
    .seq (.instr (.kLoad (S0 + 2) (atomBank B0 a) S0)) (.instr (.kMul S0 S0 (S0 + 2)))
  let boundSteps : List URAMStmt := (T.boundChildren u).map fun c =>
    .seq (.instr (.nCopy (S0 + 16) S0))
      (.seq (S.sumProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth c))
        (.instr (.kMul S0 S0 (S0 + 16))))
  .seq (progEncodeTuple keyRegs S0 (S0 + 6) (S0 + 7))
    (.seq (.instr (.kOne S0)) (.seq (seqFold atomSteps) (seqFold boundSteps)))

public theorem computeLocalWProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (u : Option (Fin T.vars.length)) (baseR : ℕ) :
    (T.computeLocalWProg B0 S u baseR).Valid ops := by
  refine ⟨progEncodeTuple_valid ops _ _ _ _, trivial, ?_, ?_⟩
  · refine seqFold_valid ops fun s hs => ?_
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact ⟨trivial, trivial⟩
  · refine seqFold_valid ops fun s hs => ?_
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
    exact ⟨trivial, URAMStmt.shift_valid _ _ S.sum_valid, trivial⟩

/-- Step bound constant for `computeLocalWProg` at node `u`. -/
@[expose] public noncomputable def computeLocalWBound {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (u : Option (Fin T.vars.length)) : ℕ :=
  7 * (T.anc u).length + 2 + 2 * (T.atomsAt u).length +
    (S.cost + 2) * (T.boundChildren u).length

public theorem computeLocalWProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))}
    (u : Option (Fin T.vars.length)) (hu : T.isAnc u (T.owner a₀))
    (hbc_done : ∀ c ∈ T.boundChildren u, T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (baseR : ℕ) {σ : URAMState K}
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ)
    (hregs : ∀ r : Fin (T.anc u).length, σ.nReg (baseR + r.val) = (T.restrictTuple hu κ₀ r).val) :
    let S0 := baseR + T.vars.length
    let A' := T.singleAtomUpdate A a₀ κ₀ v
    let κu := T.restrictTuple hu κ₀
    ∃ σ' t, URAMExec ops (T.computeLocalWProg B0 S u baseR) σ σ' t ∧
      t ≤ T.computeLocalWBound S u ∧
      σ'.nReg S0 = encodePNatTuple κu ∧
      σ'.kReg S0 = T.localW A' u κu ∧
      (∀ r < S0, σ'.nReg r = σ.nReg r) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem := by
  classical
  intro S0 A' κu
  have hanc_le : (T.anc u).length ≤ T.vars.length := by
    have hnodup := T.anc_nodup u
    have hsub : (T.anc u).toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_fin] at hcard
    exact hcard
  let keyRegs : Fin (T.anc u).length → ℕ := fun r => baseR + r.val
  have hkey_lt : ∀ r : Fin (T.anc u).length, keyRegs r < S0 := fun r => by
    dsimp only [keyRegs, S0]; omega
  -- Step 1: encode `κu` into `nReg S0`
  rcases progEncodeTuple_exec ops keyRegs (dst := S0) (t₁ := S0 + 6) (t₂ := S0 + 7)
      (by omega) (by omega) (by omega)
      (fun r => ⟨by have := hkey_lt r; omega, by have := hkey_lt r; omega,
        by have := hkey_lt r; omega⟩) σ with
    ⟨σ1, hex1, hdst1, hnm1, hkm1, _, hreg1⟩
  have hdst1' : σ1.nReg S0 = encodePNatTuple κu := by
    rw [hdst1]; dsimp only [encodePNatTuple_eq]; congr 1; funext r; exact hregs r
  -- Step 2: `kReg S0 := 1`
  let σ2 := (URAMInstr.kOne S0).step ops σ1
  have h2_nS0 : σ2.nReg S0 = encodePNatTuple κu := hdst1'
  have h2_kS0 : σ2.kReg S0 = 1 := by simp [σ2, URAMInstr.step_eq, URAMState.setKReg_eq]
  have h2_nm : σ2.nMem = σ.nMem := hnm1
  have h2_km : σ2.kMem = σ.kMem := hkm1
  have h2_nr : ∀ r < S0, σ2.nReg r = σ.nReg r := fun r hr =>
    hreg1 r (by omega) (by omega) (by omega)
  -- Step 3: multiply all owned atoms `T.atomsAt u`
  have hat_loop : ∀ (as : List (Fin Q.atoms.length))
      (has : ∀ a ∈ as, a ∈ T.atomsAt u) (τ : URAMState K) (acc : K),
      τ.nReg S0 = encodePNatTuple κu → τ.kReg S0 = acc →
      τ.nMem = σ.nMem → τ.kMem = σ.kMem → (∀ r < S0, τ.nReg r = σ.nReg r) →
      ∃ τ', URAMExec ops (seqFold (as.map fun a =>
          .seq (.instr (.kLoad (S0 + 2) (atomBank B0 a) S0)) (.instr (.kMul S0 S0 (S0 + 2)))))
          τ τ' (2 * as.length) ∧
        τ'.nReg S0 = encodePNatTuple κu ∧
        τ'.kReg S0 = acc * (as.attach.map fun ⟨a, ha⟩ =>
          A' a (fun r => κu (Fin.cast (by rw [T.owner_of_mem_atomsAt (has a ha)]) r))).prod ∧
        τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧ (∀ r < S0, τ'.nReg r = σ.nReg r) := by
    intro as
    induction as with
    | nil =>
      intro _ τ acc hnS0 hkS0 hnm hkm hnr
      exact ⟨τ, .skip τ, hnS0, by simp [hkS0], hnm, hkm, hnr⟩
    | cons a rest ih =>
      intro has τ acc hnS0 hkS0 hnm hkm hnr
      have ha_mem : a ∈ T.atomsAt u := has a List.mem_cons_self
      have ho : T.owner a = u := T.owner_of_mem_atomsAt ha_mem
      let τ1 := (URAMInstr.kLoad (S0 + 2) (atomBank B0 a) S0).step ops τ
      let τ2 := (URAMInstr.kMul S0 S0 (S0 + 2)).step ops τ1
      let aVal := A' a (fun r => κu (Fin.cast (by rw [ho]) r))
      have hk_load : τ1.kReg (S0 + 2) = aVal := by
        simp only [τ1, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self, hkm, hnS0]
        have hlen : (T.anc (T.owner a)).length = (T.anc u).length := by rw [ho]
        rw [← encodePNatTuple_cast hlen κu]
        exact hinv.1 a _
      have hk_mul : τ2.kReg S0 = acc * aVal := by
        simp only [τ2, τ1, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self]
        rw [Function.update_of_ne (by omega : S0 ≠ S0 + 2), hkS0]
        simpa [τ1, URAMInstr.step_eq, URAMState.setKReg_eq] using congrArg (acc * ·) hk_load
      rcases ih (fun b hb => has b (List.mem_cons_of_mem _ hb)) τ2 (acc * aVal)
          hnS0 hk_mul hnm hkm hnr with
        ⟨τ', hex', hnS0', hkS0', hnm', hkm', hnr'⟩
      have hlen : (1 + 1) + 2 * rest.length = 2 * (a :: rest).length := by simp; omega
      refine ⟨τ', hlen ▸ .seq (.seq (.instr _ _) (.instr _ _)) hex', hnS0', ?_, hnm', hkm', hnr'⟩
      rw [hkS0']; simp only [List.attach_cons, List.map_cons, List.map_map, List.prod_cons,
        mul_assoc]; rfl
  rcases hat_loop (T.atomsAt u) (fun _ h => h) σ2 1 h2_nS0 h2_kS0 h2_nm h2_km h2_nr with
    ⟨σ3, hex3, h3_nS0, h3_kS0, h3_nm, h3_km, h3_nr⟩
  have h3_ap : σ3.kReg S0 = T.atomProd A' u κu := by
    rw [h3_kS0, one_mul]; rfl
  -- Step 4: multiply all bound children `T.boundChildren u`
  have hbc_loop : ∀ (cs : List (Fin T.vars.length))
      (hcs : ∀ c ∈ cs, c ∈ T.boundChildren u) (τ : URAMState K) (acc : K),
      τ.nReg S0 = encodePNatTuple κu → τ.kReg S0 = acc →
      τ.nMem = σ.nMem → τ.kMem = σ.kMem → (∀ r < S0, τ.nReg r = σ.nReg r) →
      ∃ τ' t_c, URAMExec ops (seqFold (cs.map fun c =>
          .seq (.instr (.nCopy (S0 + 16) S0))
            (.seq (S.sumProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth c))
              (.instr (.kMul S0 S0 (S0 + 16)))))) τ τ' t_c ∧
        t_c ≤ (S.cost + 2) * cs.length ∧
        τ'.nReg S0 = encodePNatTuple κu ∧
        τ'.kReg S0 = acc * (cs.attach.map fun ⟨c, hc⟩ =>
          T.boundChildSum A' c (T.parent_of_mem_boundChildren (hcs c hc)) κu).prod ∧
        τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧ (∀ r < S0, τ'.nReg r = σ.nReg r) := by
    intro cs
    induction cs with
    | nil =>
      intro _ τ acc hnS0 hkS0 hnm hkm hnr
      exact ⟨τ, 0, .skip τ, by simp, hnS0, by simp [hkS0], hnm, hkm, hnr⟩
    | cons c rest ih =>
      intro hcs τ acc hnS0 hkS0 hnm hkm hnr
      have hc_mem : c ∈ T.boundChildren u := hcs c List.mem_cons_self
      have hpc : T.parent c = u := T.parent_of_mem_boundChildren hc_mem
      have hbc : T.isFreeNode (some c) = false := T.isBound_of_mem_boundChildren hc_mem
      let τ1 := (URAMInstr.nCopy (S0 + 16) S0).step ops τ
      have hsum_inv_σ := (hinv.2.1 c hbc).2
      have hsum_inv_τ1 : sumShiftedInv S (T.sumBase B0 S.bankWidth c)
          (T.sumFamily hno hqh (if some c ∈ done then A' else A) c hbc) τ1 :=
        sumShiftedInv_frame S _ _ (fun b _ _ => ⟨congrFun hnm.symm b, congrFun hkm.symm b⟩)
          hsum_inv_σ
      rcases sumShiftedSum_exec S (S0 + 16) (T.sumBase B0 S.bankWidth c) _ hsum_inv_τ1 with
        ⟨τ2, ts, hexs, hts, hres2, hnr2, hkr2, hnm2, hkm2⟩
      have hsum_eq : τ2.kReg (S0 + 16) = T.boundChildSum A' c hpc κu := by
        have hn16 : τ1.nReg (S0 + 16) = encodePNatTuple κu := by
          simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0]
        rw [hres2, hn16]
        let pκ : Fin (T.anc (T.parent c)).length → ℕ+ := fun r => κu (Fin.cast (by rw [hpc]) r)
        have henc_eq : encodePNatTuple κu = encodePNatTuple pκ :=
          (encodePNatTuple_cast (by rw [hpc]) κu).symm
        rw [henc_eq, T.sumFamily_encode hno hqh _ c hbc pκ, T.boundMultiset_sum hno hqh _ c hbc pκ]
        have hst_eq : T.boundChildSum (if some c ∈ done then A' else A) c rfl pκ =
            T.boundChildSum A' c rfl pκ := by
          by_cases hmem : some c ∈ done
          · simp [hmem]
          · simp only [hmem, ↓reduceIte]
            have hnot : ¬ T.isAnc (some c) (T.owner a₀) := fun h => hmem (hbc_done c hc_mem h)
            simp only [boundChildSum_eq]
            congr 1; funext x
            exact (T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _
              (T.not_onPath_of_not_isAnc _ hnot)).symm
        rw [hst_eq]
        have hcast_sum : ∀ {u' : Option (Fin T.vars.length)} (h : T.parent c = u')
            (κ' : Fin (T.anc u').length → ℕ+),
            T.boundChildSum A' c rfl (fun r => κ' (Fin.cast (by rw [h]) r)) =
              T.boundChildSum A' c h κ' := by
          rintro _ rfl _; rfl
        exact hcast_sum hpc κu
      let τ3 := (URAMInstr.kMul S0 S0 (S0 + 16)).step ops τ2
      have h3_nS0' : τ3.nReg S0 = encodePNatTuple κu := by
        change τ2.nReg S0 = _
        rw [hnr2 S0 (by omega)]
        simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0]
      have h3_kS0' : τ3.kReg S0 = acc * T.boundChildSum A' c hpc κu := by
        simp only [τ3, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self]
        rw [hkr2 S0 (by omega), hsum_eq]; exact congrArg (· * _) hkS0
      have h3_nr' : ∀ r < S0, τ3.nReg r = σ.nReg r := fun r hr => by
        change τ2.nReg r = _
        rw [hnr2 r (by omega)]
        simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : r ≠ S0 + 16),
          hnr r hr]
      rcases ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) τ3
          (acc * T.boundChildSum A' c hpc κu) h3_nS0' h3_kS0' (hnm2.trans hnm) (hkm2.trans hkm)
          h3_nr' with
        ⟨τ', t_rest, hex_rest, ht_rest, hnS0', hkS0', hnm', hkm', hnr'⟩
      refine ⟨τ', (1 + (ts + 1)) + t_rest,
        .seq (.seq (.instr _ _) (.seq hexs (.instr _ _))) hex_rest, ?_, hnS0', ?_, hnm', hkm', hnr'⟩
      · simp only [List.length_cons]; nlinarith
      · rw [hkS0']; simp only [List.attach_cons, List.map_cons, List.map_map, List.prod_cons,
          mul_assoc]; rfl
  rcases hbc_loop (T.boundChildren u) (fun _ h => h) σ3 (T.atomProd A' u κu)
      h3_nS0 h3_ap h3_nm h3_km h3_nr with
    ⟨σ4, t4, hex4, ht4, h4_nS0, h4_kS0, h4_nm, h4_km, h4_nr⟩
  refine ⟨σ4, _, .seq hex1 (.seq (.instr _ _) (.seq hex3 hex4)), ?_, h4_nS0, h4_kS0, h4_nr,
    h4_nm, h4_km⟩
  dsimp only [computeLocalWBound]; omega

/-- Update a bound node `i` (`T.isFreeNode (some i) = false`): recompute `boundVal A' i κ_i`,
store it in `valBank B0 i`, and delete-old / insert-new in `sumBase B0 S.bankWidth i`. -/
@[expose] public noncomputable def updateBoundNodeProg {K : Type*} [CommSemiring K]
  {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (i : Fin T.vars.length) (baseR : ℕ) : URAMStmt :=
  let S0 := baseR + T.vars.length
  let pKeyRegs : Fin (T.anc (T.parent i)).length → ℕ := fun r => baseR + r.val
  let delBranch : URAMStmt :=
    .seq (.instr (.nCopy (S0 + 16) (S0 + 1)))
      (.seq (.instr (.kCopy (S0 + 16) (S0 + 1)))
        (S.delProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth i)))
  let insBranch : URAMStmt :=
    .seq (.instr (.nCopy (S0 + 16) (S0 + 1)))
      (.seq (.instr (.kCopy (S0 + 16) S0))
        (S.insProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth i)))
  .seq (T.computeLocalWProg B0 S (some i) baseR)
    (.seq (.instr (.kLoad (S0 + 1) (T.valBank B0 i) S0))
      (.seq (.instr (.kStore (T.valBank B0 i) S0 S0))
        (.seq (progEncodeTuple pKeyRegs (S0 + 1) (S0 + 6) (S0 + 7))
          (.seq (.instr (.kIsZero (S0 + 5) (S0 + 1)))
            (.seq (.ifnz (S0 + 5) .skip delBranch)
              (.seq (.instr (.kIsZero (S0 + 5) S0))
                (.ifnz (S0 + 5) .skip insBranch)))))))

public theorem updateBoundNodeProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (i : Fin T.vars.length) (baseR : ℕ) :
    (T.updateBoundNodeProg B0 S i baseR).Valid ops :=
  ⟨T.computeLocalWProg_valid B0 S (some i) baseR, trivial, trivial,
    progEncodeTuple_valid ops _ _ _ _, trivial,
    ⟨trivial, ⟨trivial, trivial, URAMStmt.shift_valid _ _ S.del_valid⟩⟩,
    trivial,
    ⟨trivial, ⟨trivial, trivial, URAMStmt.shift_valid _ _ S.ins_valid⟩⟩⟩

/-- Step bound for `updateBoundNodeProg` at bound node `i`. -/
@[expose] public noncomputable def updateBoundNodeBound {K : Type*} [CommSemiring K]
  {ops : URAMOps K}
    (S : SumMaintainable ops) (i : Fin T.vars.length) : ℕ :=
  T.computeLocalWBound S (some i) + 7 * (T.anc (T.parent i)).length + 2 * S.cost + 12

public theorem updateBoundNodeProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))}
    (i : Fin T.vars.length) (hb : T.isFreeNode (some i) = false)
    (hi : T.isAnc (some i) (T.owner a₀)) (hnot_done : some i ∉ done)
    (hbc_done : ∀ c ∈ T.boundChildren (some i), T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (baseR : ℕ) {σ : URAMState K}
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ)
    (hregs : ∀ r : Fin (T.anc (some i)).length,
      σ.nReg (baseR + r.val) = (T.restrictTuple hi κ₀ r).val) :
    let S0 := baseR + T.vars.length
    ∃ σ' t, URAMExec ops (T.updateBoundNodeProg B0 S i baseR) σ σ' t ∧
      t ≤ T.updateBoundNodeBound S i ∧
      T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v)
        (insert (some i) done) σ' ∧
      (∀ r < S0, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B0 → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro S0
  let A' := T.singleAtomUpdate A a₀ κ₀ v
  let κi := T.restrictTuple hi κ₀
  let pκ := T.parentTuple i κi
  let oldV := T.boundVal A i κi
  let newV := T.boundVal A' i κi
  -- Step 1: compute `localW A' (some i) κi = newV` into `kReg S0` and `encode κi` into `nReg S0`
  rcases T.computeLocalWProg_exec hno hqh S B0 A a₀ κ₀ v (some i) hi hbc_done baseR hinv hregs with
    ⟨σ1, t1, hex1, ht1, h1_nS0, h1_kS0, h1_nr, h1_nm, h1_km⟩
  have h1_newV : σ1.kReg S0 = newV := by rw [h1_kS0, ← T.boundVal_eq_localW]
  -- Step 2: load `oldV` from `valBank B0 i` into `kReg (S0 + 1)` and store `newV`
  let σ2 := (URAMInstr.kLoad (S0 + 1) (T.valBank B0 i) S0).step ops σ1
  let σ3 := (URAMInstr.kStore (T.valBank B0 i) S0 S0).step ops σ2
  have h2_oldV : σ2.kReg (S0 + 1) = oldV := by
    simp only [σ2, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self, h1_km]
    rw [show σ1.nReg S0 = encodePNatTuple κi from h1_nS0]
    have hv := (hinv.2.1 i hb).1 κi
    simp only [hnot_done, ↓reduceIte] at hv
    exact hv
  have h3_nS0 : σ3.nReg S0 = encodePNatTuple κi := h1_nS0
  have h3_kS0 : σ3.kReg S0 = newV := by
    change σ2.kReg S0 = newV
    simp [σ2, URAMInstr.step_eq, URAMState.setKReg_eq, h1_newV]
  have h3_kS1 : σ3.kReg (S0 + 1) = oldV := h2_oldV
  have h3_nr : ∀ r < S0, σ3.nReg r = σ.nReg r := h1_nr
  have h3_nm : σ3.nMem = σ.nMem := h1_nm
  have h3_km_other : ∀ b ≠ T.valBank B0 i, σ3.kMem b = σ.kMem b := fun b hne => by
    change Function.update σ2.kMem (T.valBank B0 i) _ b = σ.kMem b
    rw [Function.update_of_ne hne]; exact congrFun h1_km b
  have h3_valBank : ∀ κ, σ3.kMem (T.valBank B0 i) (encodePNatTuple κ) = T.boundVal A' i κ := by
    intro κ
    simp only [σ3, URAMInstr.step_eq, URAMState.setKMem_eq, Function.update_self]
    have h2_nS0 : σ2.nReg S0 = encodePNatTuple κi := h1_nS0
    have h2_kS0 : σ2.kReg S0 = newV := h3_kS0
    rw [h2_nS0, h2_kS0, Function.update_apply]
    by_cases hκ : κ = κi
    · subst hκ; simp [newV]
    · have hne : encodePNatTuple κ ≠ encodePNatTuple κi :=
        fun h => hκ (encodePNatTuple_injective _ h)
      simp only [hne, ↓reduceIte]
      change σ1.kMem (T.valBank B0 i) (encodePNatTuple κ) = _
      rw [h1_km]
      have hv := (hinv.2.1 i hb).1 κ
      simp only [hnot_done, ↓reduceIte] at hv
      rw [hv]
      exact (T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i κ
        fun ⟨_, heq⟩ => hκ heq).symm
  -- Step 3: encode `pκ` into `nReg (S0 + 1)`
  have hp_len : (T.anc (T.parent i)).length < (T.anc (some i)).length := by
    change (T.anc (T.parent i)).length < (T.ancIdx i).length
    rw [T.ancIdx_eq i]; simp
  have hanc_le : (T.anc (some i)).length ≤ T.vars.length := by
    have hnodup := T.anc_nodup (some i)
    have hcard := Finset.card_le_card (Finset.subset_univ (T.anc (some i)).toFinset)
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_fin] at hcard; exact hcard
  let pKeyRegs : Fin (T.anc (T.parent i)).length → ℕ := fun r => baseR + r.val
  rcases progEncodeTuple_exec ops pKeyRegs (dst := S0 + 1) (t₁ := S0 + 6) (t₂ := S0 + 7)
      (by omega) (by omega) (by omega)
      (fun r => ⟨by dsimp [pKeyRegs, S0]; omega, by dsimp [pKeyRegs, S0]; omega,
        by dsimp [pKeyRegs, S0]; omega⟩) σ3 with
    ⟨σ4, hex4, h4_dst, h4_nm, h4_km, h4_kr, h4_reg⟩
  have h4_pκ : σ4.nReg (S0 + 1) = encodePNatTuple pκ := by
    rw [h4_dst]; dsimp only [encodePNatTuple_eq]; congr 1; funext r
    rw [h3_nr (baseR + r.val) (by dsimp [S0]; omega)]
    exact hregs ⟨r.val, lt_trans r.isLt hp_len⟩
  have h4_nr : ∀ r < S0, σ4.nReg r = σ.nReg r := fun r hr =>
    (h4_reg r (by omega) (by omega) (by omega)).trans (h3_nr r hr)
  -- Step 4: delete `oldV` (if nonzero) and insert `newV` (if nonzero) into `sumBase B0 S.bankWidth
  -- i`
  rcases T.boundMultiset_singleAtomUpdate_at hno hqh A a₀ κ₀ v i hb hi with ⟨m₀, hmA, hmA'⟩
  let M0 := T.sumFamily hno hqh A i hb
  let Mmid := Function.update M0 (encodePNatTuple pκ) m₀
  let M1 := T.sumFamily hno hqh A' i hb
  have hM1_eq : M1 = Function.update Mmid (encodePNatTuple pκ)
      (if newV ≠ 0 then newV ::ₘ m₀ else m₀) := by
    funext s
    by_cases hs : s = encodePNatTuple pκ
    · subst hs
      simp only [Function.update_self, M1, T.sumFamily_encode]
      exact hmA'
    · simp only [Function.update_of_ne hs, M1, Mmid, M0]
      dsimp only [sumFamily]
      split_ifs with h
      · let pκ' := Classical.choose h
        have hpne : pκ' ≠ pκ := fun heq => hs ((Classical.choose_spec h).symm.trans
          (congrArg encodePNatTuple heq))
        exact T.boundMultiset_singleAtomUpdate_of_not_onPath hno hqh A a₀ κ₀ v i hb pκ'
          fun ⟨hp_anc, heq⟩ => hpne (heq.trans (by
            have h1 := T.restrictTuple_trans
              (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) hi κ₀
            have h2 : T.parentTuple i κi =
                T.restrictTuple (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) κi :=
              (T.restrictTuple_parent i κi).symm
            exact h1.symm.trans h2.symm))
      · rfl
  have hsum4 : sumShiftedInv S (T.sumBase B0 S.bankWidth i) M0 σ4 := by
    have h0 := (hinv.2.1 i hb).2
    simp only [hnot_done, ↓reduceIte] at h0
    refine sumShiftedInv_frame S _ M0 (fun b hb1 _ => ?_) h0
    exact ⟨by rw [h4_nm, h3_nm], by rw [h4_km,
      h3_km_other b (by unfold sumBase valBank at *; omega)]⟩
  -- Execute delete branch
  let σ5 := (URAMInstr.kIsZero (S0 + 5) (S0 + 1)).step ops σ4
  have hdel_exec : ∃ σ6 t_d,
      URAMExec ops (.ifnz (S0 + 5) .skip
        (.seq (.instr (.nCopy (S0 + 16) (S0 + 1)))
          (.seq (.instr (.kCopy (S0 + 16) (S0 + 1)))
            (S.delProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth i))))) σ5 σ6 t_d ∧
      t_d ≤ S.cost + 3 ∧
      sumShiftedInv S (T.sumBase B0 S.bankWidth i) Mmid σ6 ∧
      σ6.nReg (S0 + 1) = encodePNatTuple pκ ∧
      σ6.kReg S0 = newV ∧
      (∀ r < S0, σ6.nReg r = σ.nReg r) ∧
      (∀ b, b < T.sumBase B0 S.bankWidth i ∨ T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b →
        σ6.nMem b = σ4.nMem b ∧ σ6.kMem b = σ4.kMem b) := by
    by_cases hold0 : oldV = 0
    · have h5_flag : σ5.nReg (S0 + 5) = 1 := by
        simp [σ5, URAMInstr.step_eq, URAMState.setNReg_eq, h4_kr, h3_kS1, hold0]
      have hMmid_eq : Mmid = M0 := by
        funext s; by_cases hs : s = encodePNatTuple pκ
        · subst hs
          simp only [Mmid, Function.update_self, M0, T.sumFamily_encode]
          rw [hmA]; change m₀ = if oldV ≠ 0 then oldV ::ₘ m₀ else m₀
          simp [hold0]
        · simp [Mmid, Function.update_of_ne hs]
      have hsum5 : sumShiftedInv S (T.sumBase B0 S.bankWidth i) Mmid σ5 :=
        hMmid_eq.symm ▸ sumShiftedInv_frame S _ _ (σ₁ := σ4) (fun _ _ _ => ⟨rfl, rfl⟩) hsum4
      refine ⟨σ5, 1, .ifnz_true (by omega) (.skip σ5), by omega, hsum5, ?_, ?_, ?_,
        fun _ _ => ⟨rfl, rfl⟩⟩
      · simp [σ5, URAMInstr.step_eq, URAMState.setNReg_eq, h4_pκ]
      · exact h4_kr.symm ▸ h3_kS0
      · intro r hr; simp [σ5, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : r ≠ S0 + 5), h4_nr r hr]
    · have h5_flag : σ5.nReg (S0 + 5) = 0 := by
        simp [σ5, URAMInstr.step_eq, URAMState.setNReg_eq, h4_kr, h3_kS1, hold0]
      let σ5a := (URAMInstr.nCopy (S0 + 16) (S0 + 1)).step ops σ5
      let σ5b := (URAMInstr.kCopy (S0 + 16) (S0 + 1)).step ops σ5a
      have h5b_n16 : σ5b.nReg (S0 + 16) = encodePNatTuple pκ := by
        change Function.update σ5.nReg (S0 + 16) (σ5.nReg (S0 + 1)) (S0 + 16) = _
        rw [Function.update_self]
        change Function.update σ4.nReg (S0 + 5) _ (S0 + 1) = _
        rw [Function.update_of_ne (by omega : S0 + 1 ≠ S0 + 5), h4_pκ]
      have h5b_k16 : σ5b.kReg (S0 + 16) = oldV := by
        change Function.update σ5a.kReg (S0 + 16) (σ5a.kReg (S0 + 1)) (S0 + 16) = _
        rw [Function.update_self]
        change σ4.kReg (S0 + 1) = _
        rw [h4_kr, h3_kS1]
      have hsum5b : sumShiftedInv S (T.sumBase B0 S.bankWidth i) M0 σ5b :=
        sumShiftedInv_frame S _ _ (σ₁ := σ4) (fun _ _ _ => ⟨rfl, rfl⟩) hsum4
      have hm_eq : M0 (σ5b.nReg (S0 + 16)) = σ5b.kReg (S0 + 16) ::ₘ m₀ := by
        rw [h5b_n16, h5b_k16]
        simp only [M0, T.sumFamily_encode]
        rw [hmA]; change (if oldV ≠ 0 then oldV ::ₘ m₀ else m₀) = oldV ::ₘ m₀
        simp [hold0]
      rcases sumShiftedDel_exec S (S0 + 16) (T.sumBase B0 S.bankWidth i) M0 hsum5b m₀ hm_eq with
        ⟨σ6, td, hexd, htd, hsum6, hnr6, hkr6, hmem6⟩
      refine ⟨σ6, (1 + (1 + td)) + 1,
        .ifnz_false h5_flag (.seq (.instr _ _) (.seq (.instr _ _) hexd)), by omega, ?_, ?_, ?_, ?_,
        hmem6⟩
      · rwa [h5b_n16] at hsum6
      · rw [hnr6 (S0 + 1) (by omega)]
        change Function.update σ5.nReg (S0 + 16) _ (S0 + 1) = _
        rw [Function.update_of_ne (by omega : S0 + 1 ≠ S0 + 16)]
        change Function.update σ4.nReg (S0 + 5) _ (S0 + 1) = _
        rw [Function.update_of_ne (by omega : S0 + 1 ≠ S0 + 5), h4_pκ]
      · rw [hkr6 S0 (by omega)]
        change Function.update σ5a.kReg (S0 + 16) _ S0 = _
        rw [Function.update_of_ne (by omega : S0 ≠ S0 + 16)]
        change σ4.kReg S0 = _
        rw [h4_kr, h3_kS0]
      · intro r hr; rw [hnr6 r (by omega)]
        change Function.update σ5.nReg (S0 + 16) _ r = _
        rw [Function.update_of_ne (by omega : r ≠ S0 + 16)]
        change Function.update σ4.nReg (S0 + 5) _ r = _
        rw [Function.update_of_ne (by omega : r ≠ S0 + 5), h4_nr r hr]
  rcases hdel_exec with ⟨σ6, t_d, hex_d, ht_d, hsum6, h6_pκ, h6_newV, h6_nr, h6_mem⟩
  -- Execute insert branch
  let σ7 := (URAMInstr.kIsZero (S0 + 5) S0).step ops σ6
  have hins_exec : ∃ σ8 t_i,
      URAMExec ops (.ifnz (S0 + 5) .skip
        (.seq (.instr (.nCopy (S0 + 16) (S0 + 1)))
          (.seq (.instr (.kCopy (S0 + 16) S0))
            (S.insProg.shift (S0 + 16) (T.sumBase B0 S.bankWidth i))))) σ7 σ8 t_i ∧
      t_i ≤ S.cost + 3 ∧
      sumShiftedInv S (T.sumBase B0 S.bankWidth i) M1 σ8 ∧
      (∀ r < S0, σ8.nReg r = σ.nReg r) ∧
      (∀ b, b < T.sumBase B0 S.bankWidth i ∨ T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b →
        σ8.nMem b = σ6.nMem b ∧ σ8.kMem b = σ6.kMem b) := by
    by_cases hnew0 : newV = 0
    · have h7_flag : σ7.nReg (S0 + 5) = 1 := by
        simp [σ7, URAMInstr.step_eq, URAMState.setNReg_eq, h6_newV, hnew0]
      have hM1_mid : M1 = Mmid := by
        rw [hM1_eq]; simp [hnew0, Mmid]
      have hsum7 : sumShiftedInv S (T.sumBase B0 S.bankWidth i) M1 σ7 :=
        hM1_mid.symm ▸ sumShiftedInv_frame S _ _ (σ₁ := σ6) (fun _ _ _ => ⟨rfl, rfl⟩) hsum6
      refine ⟨σ7, 1, .ifnz_true (by omega) (.skip σ7), by omega, hsum7, ?_,
        fun _ _ => ⟨rfl, rfl⟩⟩
      intro r hr; simp [σ7, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : r ≠ S0 + 5), h6_nr r hr]
    · have h7_flag : σ7.nReg (S0 + 5) = 0 := by
        simp [σ7, URAMInstr.step_eq, URAMState.setNReg_eq, h6_newV, hnew0]
      let σ7a := (URAMInstr.nCopy (S0 + 16) (S0 + 1)).step ops σ7
      let σ7b := (URAMInstr.kCopy (S0 + 16) S0).step ops σ7a
      have h7b_n16 : σ7b.nReg (S0 + 16) = encodePNatTuple pκ := by
        change Function.update σ7.nReg (S0 + 16) (σ7.nReg (S0 + 1)) (S0 + 16) = _
        rw [Function.update_self]
        change Function.update σ6.nReg (S0 + 5) _ (S0 + 1) = _
        rw [Function.update_of_ne (by omega : S0 + 1 ≠ S0 + 5), h6_pκ]
      have h7b_k16 : σ7b.kReg (S0 + 16) = newV := by
        change Function.update σ7a.kReg (S0 + 16) (σ7a.kReg S0) (S0 + 16) = _
        rw [Function.update_self]
        exact h6_newV
      have hsum7b : sumShiftedInv S (T.sumBase B0 S.bankWidth i) Mmid σ7b :=
        sumShiftedInv_frame S _ _ (σ₁ := σ6) (fun _ _ _ => ⟨rfl, rfl⟩) hsum6
      rcases sumShiftedIns_exec S (S0 + 16) (T.sumBase B0 S.bankWidth i) Mmid hsum7b with
        ⟨σ8, ti, hexi, hti, hsum8, hnr8, _, hmem8⟩
      refine ⟨σ8, (1 + (1 + ti)) + 1,
        .ifnz_false h7_flag (.seq (.instr _ _) (.seq (.instr _ _) hexi)), by omega, ?_, ?_, hmem8⟩
      · rw [hM1_eq]; simp only [ne_eq, hnew0, not_false_eq_true, ↓reduceIte]
        rw [h7b_n16, h7b_k16] at hsum8
        have hm0 : Mmid (encodePNatTuple pκ) = m₀ := by simp [Mmid]
        rwa [hm0] at hsum8
      · intro r hr; rw [hnr8 r (by omega)]
        change Function.update σ7.nReg (S0 + 16) _ r = _
        rw [Function.update_of_ne (by omega : r ≠ S0 + 16)]
        change Function.update σ6.nReg (S0 + 5) _ r = _
        rw [Function.update_of_ne (by omega : r ≠ S0 + 5), h6_nr r hr]
  rcases hins_exec with ⟨σ8, t_i, hex_i, ht_i, hsum8, h8_nr, h8_mem⟩
  -- Combine bank frame facts
  have h8_nMem_other : ∀ b, b < T.sumBase B0 S.bankWidth i ∨
      T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b → σ8.nMem b = σ.nMem b := fun b hb' =>
    (h8_mem b hb').1.trans ((h6_mem b hb').1.trans (h4_nm ▸ h3_nm ▸ rfl))
  have h8_kMem_other : ∀ b, b ≠ T.valBank B0 i →
      (b < T.sumBase B0 S.bankWidth i ∨ T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b) →
      σ8.kMem b = σ.kMem b := fun b hv hb' =>
    (h8_mem b hb').2.trans ((h6_mem b hb').2.trans (h4_km ▸ h3_km_other b hv))
  refine ⟨σ8, _, .seq hex1 (.seq (.instr _ _) (.seq (.instr _ _)
    (.seq hex4 (.seq (.instr _ _) (.seq hex_d (.seq (.instr _ _) hex_i)))))), ?_, ?_, h8_nr, ?_⟩
  · dsimp only [updateBoundNodeBound]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a κ
      rw [h8_kMem_other (atomBank B0 a) (by unfold atomBank valBank; omega)
        (Or.inl (by unfold atomBank sumBase; omega))]
      exact hinv.1 a κ
    · intro j hbj
      by_cases hj : j = i
      · subst hj
        refine ⟨fun κ => ?_, by simpa using hsum8⟩
        simp only [Finset.mem_insert_self, ↓reduceIte]
        have hk := (h8_mem (T.valBank B0 j)
          (Or.inl (by unfold valBank sumBase; omega))).2.trans
          ((h6_mem (T.valBank B0 j) (Or.inl (by unfold valBank sumBase; omega))).2)
        rw [hk, h4_km]; exact h3_valBank κ
      · have hne_some : some j ≠ some i := fun h => hj (Option.some.inj h)
        rcases hinv.2.1 j hbj with ⟨hvj, hsj⟩
        refine ⟨fun κ => ?_, ?_⟩
        · simp only [Finset.mem_insert, hne_some, false_or]
          rw [h8_kMem_other (T.valBank B0 j)
            (by unfold valBank; intro h; exact hj (Fin.ext (by omega)))
            (Or.inl (by unfold valBank sumBase; omega))]
          exact hvj κ
        · simp only [Finset.mem_insert, hne_some, false_or]
          refine sumShiftedInv_frame S (T.sumBase B0 S.bankWidth j) _ (fun b hb1 hb2 => ?_) hsj
          have hdisj := T.sumBase_disjoint B0 S.bankWidth hj hb1 hb2
          exact ⟨(h8_nMem_other b hdisj).symm,
            (h8_kMem_other b (by unfold sumBase valBank at *; omega) hdisj).symm⟩
    · intro idx
      have hne : some T.freeVarNodes[idx] ≠ some i := fun h => by
        have hji : T.freeVarNodes[idx] = i := Option.some.inj h
        have hfree : T.isFreeNode (some T.freeVarNodes[idx]) = true :=
          T.mem_freeVarNodes_iff.mp (List.getElem_mem idx.isLt)
        rw [hji, hb] at hfree; exact Bool.false_ne_true hfree
      rcases hinv.2.2.1 idx with ⟨hact, hcnt, hdl⟩
      refine ⟨fun κ => ?_, fun pκ => ?_, ?_⟩
      · simp only [Finset.mem_insert, hne, false_or]
        rw [h8_nMem_other (T.actBank B0 T.freeVarNodes[idx])
          (Or.inl (by unfold actBank sumBase; omega))]
        exact hact κ
      · simp only [Finset.mem_insert, hne, false_or]
        rw [h8_nMem_other (T.cntBank B0 T.freeVarNodes[idx])
          (Or.inl (by unfold cntBank sumBase; omega))]
        exact hcnt pκ
      · simp only [Finset.mem_insert, hne, false_or]
        rcases hdl with ⟨rep⟩
        refine ⟨rep.frame fun b hb1 _ => ?_⟩
        have hlt := T.sumBase_lt_rootDLBase B0 S.bankWidth i
        have hge : T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b := by
          unfold freeDLBase at hb1; omega
        exact ⟨(h8_nMem_other b (Or.inr hge)).symm,
          (h8_kMem_other b (by unfold freeDLBase rootDLBase valBank at *; omega) (Or.inr hge)).symm⟩
    · simp only [Finset.mem_insert, reduceCtorEq, false_or]
      rcases hinv.2.2.2 with ⟨rep⟩
      refine ⟨rep.frame fun b hb1 _ => ?_⟩
      have hlt := T.sumBase_lt_rootDLBase B0 S.bankWidth i
      have hge : T.sumBase B0 S.bankWidth i + S.bankWidth ≤ b := by omega
      exact ⟨(h8_nMem_other b (Or.inr hge)).symm,
        (h8_kMem_other b (by unfold rootDLBase valBank at *; omega) (Or.inr hge)).symm⟩
  · intro b hb'
    exact ⟨h8_nMem_other b (Or.inl (by unfold sumBase; omega)),
      h8_kMem_other b (by unfold valBank; omega) (Or.inl (by unfold sumBase; omega))⟩


public theorem atomBank_eq (B0 : ℕ) (a : Fin Q.atoms.length) :
    atomBank B0 a = B0 + a.val := rfl
public theorem valBank_eq (B0 : ℕ) (i : Fin T.vars.length) :
    T.valBank B0 i = B0 + Q.atoms.length + i.val := rfl
public theorem actBank_eq (B0 : ℕ) (i : Fin T.vars.length) :
    T.actBank B0 i = B0 + Q.atoms.length + T.vars.length + i.val := rfl
public theorem cntBank_eq (B0 : ℕ) (c : Fin T.vars.length) :
    T.cntBank B0 c = B0 + Q.atoms.length + 2 * T.vars.length + c.val := rfl
public theorem sumBase_eq (B0 sumW : ℕ) (c : Fin T.vars.length) :
    T.sumBase B0 sumW c = B0 + Q.atoms.length + 3 * T.vars.length + c.val * (sumW + 1) := rfl
public theorem rootDLBase_eq (B0 sumW : ℕ) :
    T.rootDLBase B0 sumW =
      B0 + Q.atoms.length + 3 * T.vars.length + T.vars.length * (sumW + 1) := rfl
public theorem freeDLBase_eq (B0 sumW : ℕ) (idx : Fin T.freeVarNodes.length) :
    T.freeDLBase B0 sumW idx = T.rootDLBase B0 sumW + dlWidth 0 + idx.val * dlWidth 1 := rfl
public theorem rootDLMap_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (k : Fin 0 → ℕ+) (v : Fin 0 → ℕ+) :
    T.rootDLMap A k v = T.activeWeight A none Fin.elim0 := rfl
public theorem freeDLMap_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (i : Fin T.vars.length) (pκ : Fin (T.anc (T.parent i)).length → ℕ+) (x : Fin 1 → ℕ+) :
    T.freeDLMap A i pκ x = T.activeWeight A (some i) (T.snocTuple i pκ (x 0)) := rfl

end QHVTree

end

end Papers.arxiv_2310_04118
