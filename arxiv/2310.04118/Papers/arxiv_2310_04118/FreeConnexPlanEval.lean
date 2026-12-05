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

public import Papers.arxiv_2310_04118.FreeConnexPhase1
public import Papers.arxiv_2310_04118.FreeConnexYannakakis
public import Papers.arxiv_2310_04118.RAMIterators

import Mathlib.Tactic.Linarith

/-!
# Inequality-Free Free-Connex CQ Enumeration in `CDoLin`

Assembles the full `URAM` preprocessing + constant-delay enumeration algorithm proving
**Proposition (`prop:upper-bound-notIneq-for-semi-integral`)** and the upper-bound half of
**Theorem (`theo:cqNotIneq-free-connex-cde`)** from `FreeConnexPhase1` (Phase 1 bottom-up
contraction on the head-extended join tree `T'`) and `FreeConnexYannakakis` (Phase 3 two-pass
Yannakakis reduction on the projected join tree `T`), together with Phase 2 (bag table
initialization) and Phase 4 (rekeying + `CursorPlan` constant-delay enumeration).
-/

namespace Papers.arxiv_2310_04118

public section

variable {K : Type*} [CommSemiring K]
variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]

/-- Projected bags `B'(v) = Q.atoms[v].vars ∩ Q.freeVars` form a join tree on the same tree `T`. -/
private theorem projected_isJoinTreeOn {Voc : Vocab arity C} (Q : CQ arity C Voc)
    {T : SimpleGraph (Fin Q.atoms.length)}
    (hT : IsJoinTreeOn (fun i : Fin Q.atoms.length => Q.atoms[i].vars) T) :
    IsJoinTreeOn (fun i : Fin Q.atoms.length => Q.atoms[i].vars ∩ Q.freeVars) T := by
  refine ⟨hT.1, fun z i j hi hj => ?_⟩
  rcases Finset.mem_inter.mp hi with ⟨hi1, hzf⟩
  rcases Finset.mem_inter.mp hj with ⟨hj1, _⟩
  rcases hT.2 z i j hi1 hj1 with ⟨p, hp⟩
  exact ⟨p, fun u hu => Finset.mem_inter.mpr ⟨hp u hu, hzf⟩⟩

/-- Phase 2 helper: given root-child tables `banksC`, build initial bag tables `initB i` for each
`i : Fin m` in linear time (reusing `banksC (cOf i)` at child roots and projecting indicators
elsewhere). -/
private theorem initBags_exists {ι : Type*} (ops : URAMOps K) (sz : ι → ℕ)
    {m nc : ℕ} (bag : Fin m → Finset Var) (bagC : Fin nc → Finset Var)
    (cOf : Fin m → Fin nc) (isRoot : Fin m → Prop) [DecidablePred isRoot]
    (hbag_sub : ∀ i, bag i ⊆ bagC (cOf i))
    (hroot_bag : ∀ i, isRoot i → bag i = bagC (cOf i))
    (fC : Fin nc → ι → (Var → ℕ+) → K)
    (hfC_dep : ∀ ci db, DependsOnlyOn (bagC ci) (fC ci db))
    (minB nextB₁ : ℕ) (banksC : Fin nc → ℕ)
    (hbkC : ∀ ci, minB ≤ banksC ci ∧ banksC ci + dlWidth (varList (bagC ci)).length ≤ nextB₁) :
    let M_init : Fin m → ι → (Var → ℕ+) → K := fun i db ν =>
      if isRoot i then fC (cOf i) db ν
      else @ite _ (∃ μ, (∀ x ∈ bag i, μ x = ν x) ∧ fC (cOf i) db μ ≠ 0)
        (Classical.propDecidable _) 1 0
    ∃ (prog₂ : URAMStmt) (initB : Fin m → ℕ) (nextB₂ C₂ : ℕ),
      prog₂.Valid ops ∧
      nextB₁ ≤ nextB₂ ∧
      (∀ i : Fin m, minB ≤ initB i ∧ initB i + dlWidth (varList (bag i)).length ≤ nextB₂) ∧
      ∀ (db : ι) (σ : URAMState K),
        (∀ ci, BagTable (banksC ci) (bagC ci) (fC ci db) σ) →
        (∀ ci, ∀ hrep : DLRep (banksC ci) 0 (varList (bagC ci)).length
            (fun _ v => fC ci db (extendFrom (bagC ci) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ sz db) →
        (∀ b ≥ nextB₁, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog₂ σ σ' t ∧
          t ≤ C₂ * (sz db + 1) ∧
          (∀ i : Fin m, BagTable (initB i) (bag i) (M_init i db) σ') ∧
          (∀ i : Fin m, ∀ hrep : DLRep (initB i) 0 (varList (bag i)).length
              (fun _ v => M_init i db (extendFrom (bag i) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ sz db) ∧
          (∀ b ≥ nextB₂, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  classical
  intro M_init
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (prog : URAMStmt) (initB : Fin k → ℕ) (nextB C : ℕ),
        prog.Valid ops ∧ nextB₁ ≤ nextB ∧
        (∀ i : Fin k, minB ≤ initB i ∧
          initB i + dlWidth (varList (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length ≤ nextB) ∧
        ∀ (db : ι) (σ : URAMState K),
          (∀ ci, BagTable (banksC ci) (bagC ci) (fC ci db) σ) →
          (∀ ci, ∀ hrep : DLRep (banksC ci) 0 (varList (bagC ci)).length
              (fun _ v => fC ci db (extendFrom (bagC ci) v)) σ,
            (hrep.buckets Fin.elim0).length ≤ sz db) →
          (∀ b ≥ nextB₁, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
          ∃ σ' t, URAMExec ops prog σ σ' t ∧ t ≤ C * (sz db + 1) ∧
            (∀ i : Fin k, BagTable (initB i) (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
              (M_init ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ db) σ') ∧
            (∀ i : Fin k,
              ∀ hrep : DLRep (initB i) 0
                  (varList (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length
                (fun _ v => M_init ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ db
                  (extendFrom (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) v)) σ',
              (hrep.buckets Fin.elim0).length ≤ sz db) ∧
            (∀ b < nextB₁, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨.skip, Fin.elim0, nextB₁, 0, trivial, le_rfl, fun i => i.elim0,
        fun _ σ _ _ hz => ⟨σ, 0, .skip σ, by simp, fun i => i.elim0, fun i => i.elim0,
          fun _ _ => ⟨rfl, rfl⟩, hz⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨prog_p, initB_p, nextB_p, C_p, hval_p, hle_p, hbk_p, hspec_p⟩
      let i₀ : Fin m := ⟨k, hk⟩
      by_cases heq : isRoot i₀
      · have hbe : bag i₀ = bagC (cOf i₀) := hroot_bag i₀ heq
        let initB' : Fin (k + 1) → ℕ := fun j =>
          if hj : j.val < k then initB_p ⟨j.val, hj⟩ else banksC (cOf i₀)
        refine ⟨prog_p, initB', nextB_p, C_p, hval_p, hle_p, fun j => ?_,
          fun db σ hbtC hcardC hz => ?_⟩
        · dsimp only [initB']; split_ifs with hj
          · exact hbk_p ⟨j.val, hj⟩
          · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
              Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
            rw [hj_eq, hbe]
            exact ⟨(hbkC (cOf i₀)).1, le_trans (hbkC (cOf i₀)).2 hle_p⟩
        · rcases hspec_p db σ hbtC hcardC hz with ⟨σ', t, hex, ht, hbt', hcard', hlo, hhi⟩
          refine ⟨σ', t, hex, ht, fun j => ?_, fun j => ?_, hlo, hhi⟩
          · dsimp only [initB']; split_ifs with hj
            · exact hbt' ⟨j.val, hj⟩
            · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              rw [hj_eq]
              have hM : M_init i₀ db = fC (cOf i₀) db := funext fun ν => by
                simp [M_init, heq]
              rw [hM, hbe]
              exact (hbtC (cOf i₀)).frame fun b _ hb2 =>
                hlo b (lt_of_lt_of_le hb2 (hbkC (cOf i₀)).2)
          · intro hrep
            by_cases hj : j.val < k
            · have hb_eq : initB' j = initB_p ⟨j.val, hj⟩ := by
                simp only [initB', hj, ↓reduceDIte]
              revert hrep; rw [hb_eq]; exact hcard' ⟨j.val, hj⟩
            · have hb_eq : initB' j = banksC (cOf i₀) := by
                simp only [initB', hj, ↓reduceDIte]
              have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              have hM : M_init i₀ db = fC (cOf i₀) db := funext fun ν => by
                simp [M_init, heq]
              revert hrep; rw [hb_eq, hj_eq, hM, hbe]; intro hrep
              exact hcardC (cOf i₀) (hrep.frame fun b _ hb2 =>
                hlo b (lt_of_lt_of_le hb2 (hbkC (cOf i₀)).2))
      · let dstB := nextB_p
        let nextB' := dstB + dlWidth (varList (bag i₀)).length
        let prog_s := bagProjectIndProg (banksC (cOf i₀)) dstB (hbag_sub i₀)
        let C_s := (varList (bagC (cOf i₀))).length + 8 * (varList (bag i₀)).length + 38 + 4
        let initB' : Fin (k + 1) → ℕ := fun j =>
          if hj : j.val < k then initB_p ⟨j.val, hj⟩ else dstB
        refine ⟨.seq prog_p prog_s, initB', nextB', C_p + C_s,
          ⟨hval_p, bagProjectIndProg_valid ops _ _ _⟩, by omega, fun j => ?_,
          fun db σ hbtC hcardC hz => ?_⟩
        · dsimp only [initB']; split_ifs with hj
          · have hlt : initB_p ⟨j.val, hj⟩ +
                dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
              (hbk_p ⟨j.val, hj⟩).2
            exact ⟨(hbk_p ⟨j.val, hj⟩).1, by omega⟩
          · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
              Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
            rw [hj_eq]
            exact ⟨by have := (hbkC (cOf i₀)).1; have := (hbkC (cOf i₀)).2; omega, le_rfl⟩
        · rcases hspec_p db σ hbtC hcardC hz with ⟨σ₁, t₁, hex₁, ht₁, hbt₁, hcard₁, hlo₁, hhi₁⟩
          have hbtC₁ : BagTable (banksC (cOf i₀)) (bagC (cOf i₀)) (fC (cOf i₀) db) σ₁ :=
            (hbtC (cOf i₀)).frame fun b _ hb2 => hlo₁ b (lt_of_lt_of_le hb2 (hbkC (cOf i₀)).2)
          have hcardC₁ : ∀ hrep : DLRep (banksC (cOf i₀)) 0 (varList (bagC (cOf i₀))).length
              (fun _ v => fC (cOf i₀) db (extendFrom (bagC (cOf i₀)) v)) σ₁,
              (hrep.buckets Fin.elim0).length ≤ sz db := fun hrep =>
            hcardC (cOf i₀) (hrep.frame fun b _ hb2 =>
              hlo₁ b (lt_of_lt_of_le hb2 (hbkC (cOf i₀)).2))
          rcases bagProjectIndProg_exec ops (hbag_sub i₀)
              (Or.inl (le_trans (hbkC (cOf i₀)).2 hle_p)) (hfC_dep (cOf i₀) db)
              hbtC₁ hcardC₁ (fun b hb1 _ a => hhi₁ b hb1 a) with
            ⟨σ₂, t₂, hex₂, ht₂, hbt₂, hcard₂, hfr₂⟩
          have hM_eq : (fun ν => if ∃ μ, (∀ x ∈ bag i₀, μ x = ν x) ∧
                fC (cOf i₀) db μ ≠ 0 then (1 : K) else 0) = M_init i₀ db :=
            funext fun ν => by simp [M_init, heq]
          have hbt₂' : BagTable dstB (bag i₀) (M_init i₀ db) σ₂ := by
            rw [← hM_eq]; exact hbt₂
          have hcard₂' : ∀ hrep : DLRep dstB 0 (varList (bag i₀)).length
              (fun _ v => M_init i₀ db (extendFrom (bag i₀) v)) σ₂,
              (hrep.buckets Fin.elim0).length ≤ sz db := by
            intro hrep
            have hrep_eq : (fun (_ : Fin 0 → ℕ+) (v : Fin (varList (bag i₀)).length → ℕ+) =>
                if ∃ μ, (∀ x ∈ bag i₀, μ x = extendFrom (bag i₀) v x) ∧
                    fC (cOf i₀) db μ ≠ 0 then (1 : K) else 0) =
                (fun _ v => M_init i₀ db (extendFrom (bag i₀) v)) :=
              funext fun _ => funext fun v => congrFun hM_eq (extendFrom (bag i₀) v)
            revert hrep; rw [← hrep_eq]; exact hcard₂
          refine ⟨σ₂, t₁ + t₂, .seq hex₁ hex₂, ?_, fun j => ?_, fun j => ?_,
            fun b hb => ?_, fun b hb a => ?_⟩
          · have h2' : t₂ ≤ C_s * (sz db + 1) := by dsimp only [C_s]; nlinarith
            nlinarith
          · dsimp only [initB']; split_ifs with hj
            · have hlt : initB_p ⟨j.val, hj⟩ +
                  dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
                (hbk_p ⟨j.val, hj⟩).2
              exact (hbt₁ ⟨j.val, hj⟩).frame fun b _ hb2 => by
                dsimp only at hb2
                exact hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hlt))
            · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              rw [hj_eq]; exact hbt₂'
          · intro hrep
            by_cases hj : j.val < k
            · have hlt : initB_p ⟨j.val, hj⟩ +
                  dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
                (hbk_p ⟨j.val, hj⟩).2
              have hb_eq : initB' j = initB_p ⟨j.val, hj⟩ := by
                simp only [initB', hj, ↓reduceDIte]
              revert hrep; rw [hb_eq]; intro hrep
              exact hcard₁ ⟨j.val, hj⟩ (hrep.frame fun b _ hb2 =>
                hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hlt)))
            · have hb_eq : initB' j = dstB := by
                simp only [initB', hj, ↓reduceDIte]
              have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              revert hrep; rw [hb_eq, hj_eq]; exact hcard₂'
          · have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb hle_p))
            have h1 := hlo₁ b hb
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
          · have h2 := hfr₂ b (Or.inr hb)
            rw [h2.1, h2.2]; exact hhi₁ b (by omega) a
  rcases hstep m le_rfl with ⟨prog₂, initB, nextB₂, C₂, hval₂, hle₂, hbk₂, hspec₂⟩
  exact ⟨prog₂, initB, nextB₂, C₂, hval₂, hle₂, hbk₂, fun db σ h1 h2 h3 =>
    let ⟨σ', t, hex, ht, hb, hc, _, hhi⟩ := hspec₂ db σ h1 h2 h3
    ⟨σ', t, hex, ht, hb, hc, hhi⟩⟩

/-- Phase 4 helper: rekey every reduced bag table `fullB i` (over `bag i`) into a keyed `DLRep`
`cursorB i` (keyed by `keySet i`, valued by `valSet i = bag i \ keySet i`) in linear time. -/
private theorem rekeyBags_exists {ι : Type*} (ops : URAMOps K) (sz : ι → ℕ)
    {m : ℕ} (bag keySet : Fin m → Finset Var)
    (hkey_sub : ∀ i, keySet i ⊆ bag i)
    (M_full : Fin m → ι → (Var → ℕ+) → K)
    (hM_dep : ∀ i db, DependsOnlyOn (bag i) (M_full i db))
    (minB nextB₃ : ℕ) (fullB : Fin m → ℕ)
    (hbk₃ : ∀ i, minB ≤ fullB i ∧ fullB i + dlWidth (varList (bag i)).length ≤ nextB₃) :
    let valSet : Fin m → Finset Var := fun i => bag i \ keySet i
    ∃ (prog₄ : URAMStmt) (cursorB : Fin m → ℕ) (nextB₄ C₄ : ℕ),
      prog₄.Valid ops ∧
      (∀ i : Fin m, nextB₃ ≤ cursorB i ∧
        cursorB i + dlWidth (varList (valSet i)).length ≤ nextB₄) ∧
      ∀ (db : ι) (σ : URAMState K),
        (∀ i : Fin m, BagTable (fullB i) (bag i) (M_full i db) σ) →
        (∀ i : Fin m, ∀ hrep : DLRep (fullB i) 0 (varList (bag i)).length
            (fun _ v => M_full i db (extendFrom (bag i) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ sz db) →
        (∀ b ≥ nextB₃, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ (σ' : URAMState K) (t : ℕ)
          (M_cur : ∀ i : Fin m, (Fin (varList (keySet i)).length → ℕ+) →
            (Fin (varList (valSet i)).length → ℕ+) → K),
          URAMExec ops prog₄ σ σ' t ∧ t ≤ C₄ * (sz db + 1) ∧
          (∀ i : Fin m, DLInv (cursorB i) (varList (keySet i)).length (varList (valSet i)).length
            (M_cur i) σ') ∧
          (∀ (i : Fin m) (ν : Var → ℕ+),
            M_cur i (restrictTo (keySet i) ν) (restrictTo (valSet i) ν) = M_full i db ν) := by
  classical
  intro valSet
  have hval_sub : ∀ i, valSet i ⊆ bag i := fun _ => Finset.sdiff_subset
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (prog : URAMStmt) (cursorB : Fin k → ℕ) (nextB C : ℕ),
        prog.Valid ops ∧ nextB₃ ≤ nextB ∧
        (∀ i : Fin k, nextB₃ ≤ cursorB i ∧
          cursorB i +
            dlWidth (varList (valSet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length ≤ nextB) ∧
        ∀ (db : ι) (σ : URAMState K),
          (∀ i : Fin m, BagTable (fullB i) (bag i) (M_full i db) σ) →
          (∀ i : Fin m, ∀ hrep : DLRep (fullB i) 0 (varList (bag i)).length
              (fun _ v => M_full i db (extendFrom (bag i) v)) σ,
            (hrep.buckets Fin.elim0).length ≤ sz db) →
          (∀ b ≥ nextB₃, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
          ∃ (σ' : URAMState K) (t : ℕ)
            (M_cur : ∀ i : Fin k,
              (Fin (varList (keySet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length → ℕ+) →
              (Fin (varList (valSet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length → ℕ+) → K),
            URAMExec ops prog σ σ' t ∧ t ≤ C * (sz db + 1) ∧
            (∀ i : Fin k, DLInv (cursorB i)
              (varList (keySet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length
              (varList (valSet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length (M_cur i) σ') ∧
            (∀ (i : Fin k) (ν : Var → ℕ+),
              M_cur i (restrictTo (keySet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ν)
                (restrictTo (valSet ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ν) =
                M_full ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ db ν) ∧
            (∀ b < nextB₃, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨.skip, Fin.elim0, nextB₃, 0, trivial, le_rfl, fun i => i.elim0,
        fun _ σ _ _ hz => ⟨σ, 0, fun i => i.elim0, .skip σ, by simp, fun i => i.elim0,
          fun i => i.elim0, fun _ _ => ⟨rfl, rfl⟩, hz⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨prog_p, curB_p, nextB_p, C_p, hval_p, hle_p, hbk_p, hspec_p⟩
      let i₀ : Fin m := ⟨k, hk⟩
      let dstB := nextB_p
      let nextB' := dstB + dlWidth (varList (valSet i₀)).length
      let prog_r := dlRekeyProg (fullB i₀) dstB (subMap (hkey_sub i₀)) (subMap (hval_sub i₀))
      let C_r := (varList (bag i₀)).length + 7 * (varList (keySet i₀)).length +
        8 * (varList (valSet i₀)).length + 38 + 3
      let curB' : Fin (k + 1) → ℕ := fun j =>
        if hj : j.val < k then curB_p ⟨j.val, hj⟩ else dstB
      refine ⟨.seq prog_p prog_r, curB', nextB', C_p + C_r,
        ⟨hval_p, dlRekeyProg_valid ops _ _ _ _⟩, by omega, fun j => ?_,
        fun db σ hfull hfullC hz => ?_⟩
      · dsimp only [curB']; split_ifs with hj
        · have hlt : curB_p ⟨j.val, hj⟩ +
              dlWidth (varList (valSet ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
            (hbk_p ⟨j.val, hj⟩).2
          exact ⟨(hbk_p ⟨j.val, hj⟩).1, by omega⟩
        · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
            Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
          rw [hj_eq]; exact ⟨hle_p, le_rfl⟩
      · rcases hspec_p db σ hfull hfullC hz with
          ⟨σ₁, t₁, M_p, hex₁, ht₁, hinv₁, happ₁, hlo₁, hhi₁⟩
        have hsrc_rep : DLRep (fullB i₀) 0 (varList (bag i₀)).length
            (fun _ v => M_full i₀ db (extendFrom (bag i₀) v)) σ₁ :=
          (Classical.choice (hfull i₀)).frame fun b _ hb2 =>
            let h := hlo₁ b (lt_of_lt_of_le hb2 (hbk₃ i₀).2)
            ⟨h.1.symm, h.2.symm⟩
        have hcover : ∀ v₁ v₂ : Fin (varList (bag i₀)).length → ℕ+,
            (∀ r, v₁ (subMap (hkey_sub i₀) r) = v₂ (subMap (hkey_sub i₀) r)) →
            (∀ q, v₁ (subMap (hval_sub i₀) q) = v₂ (subMap (hval_sub i₀) q)) → v₁ = v₂ := by
          intro v₁ v₂ hk_eq hv_eq
          funext idx
          let x := (varList (bag i₀))[idx]
          have hx_bag : x ∈ bag i₀ := mem_varList.mp (List.getElem_mem idx.isLt)
          by_cases hxk : x ∈ keySet i₀
          · let r : Fin (varList (keySet i₀)).length :=
              ⟨(varList (keySet i₀)).idxOf x, List.idxOf_lt_length_of_mem (mem_varList.mpr hxk)⟩
            have hsm : subMap (hkey_sub i₀) r = idx :=
              Fin.ext ((varList_nodup (bag i₀)).getElem_inj_iff.mp (by
                change (varList (bag i₀))[subMap (hkey_sub i₀) r] = (varList (bag i₀))[idx]
                rw [varList_subMap]; simp [r, x]))
            rw [← hsm]; exact hk_eq r
          · have hxv : x ∈ valSet i₀ := Finset.mem_sdiff.mpr ⟨hx_bag, hxk⟩
            let q : Fin (varList (valSet i₀)).length :=
              ⟨(varList (valSet i₀)).idxOf x, List.idxOf_lt_length_of_mem (mem_varList.mpr hxv)⟩
            have hsm : subMap (hval_sub i₀) q = idx :=
              Fin.ext ((varList_nodup (bag i₀)).getElem_inj_iff.mp (by
                change (varList (bag i₀))[subMap (hval_sub i₀) q] = (varList (bag i₀))[idx]
                rw [varList_subMap]; simp [q, x]))
            rw [← hsm]; exact hv_eq q
        let hdst0 : DLRep dstB (varList (keySet i₀)).length (varList (valSet i₀)).length
            (fun _ _ => 0) σ₁ := dlRep_empty dstB _ _ (fun b hb1 _ a => hhi₁ b hb1 a)
        rcases dlRekeyProg_exec ops (subMap (hkey_sub i₀)) (subMap (hval_sub i₀)) hcover
            (Or.inl (le_trans (hbk₃ i₀).2 hle_p)) hsrc_rep hdst0 with
          ⟨σ₂, t₂, hex₂, ht₂, hinv₂, happ₂, hfr₂⟩
        have hcard_i₀ : (hsrc_rep.buckets Fin.elim0).length ≤ sz db :=
          hfullC i₀ (hsrc_rep.frame fun b _ hb2 =>
            hlo₁ b (lt_of_lt_of_le hb2 (hbk₃ i₀).2))
        let M' : ∀ j : Fin (k + 1),
            (Fin (varList (keySet ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length → ℕ+) →
            (Fin (varList (valSet ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length → ℕ+) → K :=
          fun j kk vv =>
            if hj : j.val < k then M_p ⟨j.val, hj⟩ kk vv
            else
              let hjeq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              if h : ∃ v : Fin (varList (bag i₀)).length → ℕ+,
                  (fun r => v (subMap (hkey_sub i₀) r)) = (hjeq ▸ kk) ∧
                  (fun q => v (subMap (hval_sub i₀) q)) = (hjeq ▸ vv) then
                M_full i₀ db (extendFrom (bag i₀) (Classical.choose h))
              else 0
        refine ⟨σ₂, t₁ + t₂, M', .seq hex₁ hex₂, ?_, fun j => ?_, fun j ν => ?_,
          fun b hb => ?_, fun b hb a => ?_⟩
        · have h2' : t₂ ≤ C_r * (sz db + 1) := by
            have := Nat.mul_le_mul_left ((varList (bag i₀)).length +
              7 * (varList (keySet i₀)).length + 8 * (varList (valSet i₀)).length + 38) hcard_i₀
            dsimp only [C_r]; nlinarith
          nlinarith
        · rcases j with ⟨jv, hjv⟩
          by_cases hj : jv < k
          · simp only [curB', M', hj, ↓reduceDIte]
            have hlt : curB_p ⟨jv, hj⟩ +
                dlWidth (varList (valSet ⟨jv, lt_of_lt_of_le hjv hk⟩)).length ≤ nextB_p :=
              (hbk_p ⟨jv, hj⟩).2
            exact ⟨(Classical.choice (hinv₁ ⟨jv, hj⟩)).frame fun b _ hb2 => by
              dsimp only at hb2
              let h := hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hlt))
              exact ⟨h.1.symm, h.2.symm⟩⟩
          · have hjk : jv = k := by omega
            subst hjk
            simp only [curB', M', lt_irrefl, ↓reduceDIte]
            exact hinv₂
        · rcases j with ⟨jv, hjv⟩
          by_cases hj : jv < k
          · simp only [M', hj, ↓reduceDIte]
            exact happ₁ ⟨jv, hj⟩ ν
          · have hjk : jv = k := by omega
            subst hjk
            simp only [M', lt_irrefl, ↓reduceDIte]
            have h1 := happ₂ (restrictTo (bag i₀) ν)
            rw [restrictTo_subMap, restrictTo_subMap,
              hM_dep i₀ db _ ν (fun x hx => extendFrom_restrictTo_of_mem ν hx)] at h1
            exact h1
        · have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb hle_p))
          have h1 := hlo₁ b hb
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        · have h2 := hfr₂ b (Or.inr hb)
          rw [h2.1, h2.2]; exact hhi₁ b (by omega) a
  rcases hstep m le_rfl with ⟨prog₄, cursorB, nextB₄, C₄, hval₄, _, hbk₄, hspec₄⟩
  exact ⟨prog₄, cursorB, nextB₄, C₄, hval₄, hbk₄, fun db σ h1 h2 h3 =>
    let ⟨σ', t, M_cur, hex, ht, hinv, happ, _, _⟩ := hspec₄ db σ h1 h2 h3
    ⟨σ', t, M_cur, hex, ht, hinv, happ⟩⟩

/-- Pure algebraic product identity: if `cOf` maps `{i | isRoot i}` bijectively onto `Fin nc`,
`M_i i = fC (cOf i)` on roots, and `M_i i = 1` on non-roots whenever all `fC ci ≠ 0`, then
`∏_i M_i i = ∏_ci fC ci`. -/
private theorem mInit_prod_eq {m nc : ℕ} (cOf : Fin m → Fin nc) (isRoot : Fin m → Prop)
    (hbij : ∀ ci : Fin nc, ∃ i : Fin m, isRoot i ∧ cOf i = ci)
    (hinj : ∀ i₁ i₂ : Fin m, isRoot i₁ → isRoot i₂ → cOf i₁ = cOf i₂ → i₁ = i₂)
    (fC : Fin nc → K) (M_i : Fin m → K)
    (hroot : ∀ i, isRoot i → M_i i = fC (cOf i))
    (hnonroot : ∀ i, ¬isRoot i → (∀ ci, fC ci ≠ 0) → M_i i = 1) :
    (List.finRange m).foldl (fun acc i => acc * M_i i) 1 =
      (List.finRange nc).foldl (fun acc ci => acc * fC ci) 1 := by
  classical
  rw [foldl_mul_eq_list_prod, foldl_mul_eq_list_prod]
  by_cases hall : ∀ ci : Fin nc, fC ci ≠ 0
  · have hfin_prod : ∀ {n : ℕ} (f : Fin n → K),
        ((List.finRange n).map f).prod = ∏ i : Fin n, f i := fun f => by
      rw [← List.prod_toFinset f (List.nodup_finRange _), List.toFinset_finRange]
    rw [hfin_prod, hfin_prod]
    let rootSet : Finset (Fin m) := Finset.univ.filter fun i => isRoot i
    rw [← Finset.prod_subset (Finset.subset_univ rootSet) (fun i _ hi => by
      simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hnonroot i hi hall)]
    refine Finset.prod_bij (fun i _ => cOf i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hinj i₁ i₂ hi₁ hi₂ heq
    · intro ci _
      rcases hbij ci with ⟨i, hr, hc⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hc⟩
    · intro i hi
      simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hroot i hi
  · push Not at hall
    rcases hall with ⟨ci₀, hci₀⟩
    rcases hbij ci₀ with ⟨i₀, hr₀, hc₀⟩
    have h0L : M_i i₀ = 0 := by rw [hroot i₀ hr₀, hc₀, hci₀]
    have hL : ((List.finRange m).map M_i).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, h0L⟩)
    have hR : ((List.finRange nc).map fC).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ci₀, List.mem_finRange ci₀, hci₀⟩)
    rw [hL, hR]

/-- Phase 4 + `CursorPlan` assembly: given a linear-time preprocessing program producing
Yannakakis-reduced bag tables `fullB` for a projected join tree `(T, B')` of `Q` whose initial bag
functions multiply to `Q.bodyFormula.eval`, rekey the tables and run `CursorPlan` to obtain
`CQEvalInCDOLIN ops L Q`. -/
private theorem cursorEnum_of_yannakakis [NoZeroDivisors K]
    {Voc : Vocab arity C} (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc) {T : SimpleGraph (Fin Q.atoms.length)}
    (hT_proj : IsJoinTreeOn (fun v : Fin Q.atoms.length => Q.atoms[v].vars ∩ Q.freeVars) T)
    (hm_pos : 0 < Q.atoms.length)
    (M_init : Fin Q.atoms.length → Database K Voc → (Var → ℕ+) → K)
    (hM_init_dep : ∀ i db, DependsOnlyOn
      ((fun v : Fin Q.atoms.length => Q.atoms[v].vars ∩ Q.freeVars)
        ((dfsPreorder hT_proj.1 ⟨0, hm_pos⟩ ⟨0, hm_pos⟩)[i.val]'(by
          have h := dfsPreorder_length hT_proj.1 ⟨0, hm_pos⟩
          simp only [Fintype.card_fin] at h; omega))) (M_init i db))
    (hM_init_prod : ∀ db ν,
      (List.finRange Q.atoms.length).foldl (fun acc i => acc * M_init i db ν) 1 =
        Q.bodyFormula.eval db ν)
    (prog₁₂₃ : URAMStmt) (fullB : Fin Q.atoms.length → ℕ) (nextB₃ C₁₂₃ : ℕ)
    (hval₁₂₃ : prog₁₂₃.Valid ops)
    (hbk₃ : ∀ i : Fin Q.atoms.length, 10 + L.rels.length ≤ fullB i ∧
      fullB i + dlWidth (varList
        ((fun v : Fin Q.atoms.length => Q.atoms[v].vars ∩ Q.freeVars)
          ((dfsPreorder hT_proj.1 ⟨0, hm_pos⟩ ⟨0, hm_pos⟩)[i.val]'(by
            have h := dfsPreorder_length hT_proj.1 ⟨0, hm_pos⟩
            simp only [Fintype.card_fin] at h; omega)))).length ≤ nextB₃)
    (hspec₁₂₃ : ∀ (db : Database K Voc) (σ_in : URAMState K),
      (Database.sparseEncoding L).Encodes db σ_in →
      let bag : Fin Q.atoms.length → Finset Var := fun i =>
        (fun v : Fin Q.atoms.length => Q.atoms[v].vars ∩ Q.freeVars)
          ((dfsPreorder hT_proj.1 ⟨0, hm_pos⟩ ⟨0, hm_pos⟩)[i.val]'(by
            have h := dfsPreorder_length hT_proj.1 ⟨0, hm_pos⟩
            simp only [Fintype.card_fin] at h; omega))
      ∃ σ₃ t₃, URAMExec ops prog₁₂₃ σ_in σ₃ t₃ ∧ t₃ ≤ C₁₂₃ * (db.size + 1) ∧
        (∀ i, BagTable (fullB i) (bag i) (yannakakisFull bag M_init i db) σ₃) ∧
        (∀ i, ∀ hrep : DLRep (fullB i) 0 (varList (bag i)).length
            (fun _ v => yannakakisFull bag M_init i db (extendFrom (bag i) v)) σ₃,
          (hrep.buckets Fin.elim0).length ≤ db.size) ∧
        (∀ b ≥ nextB₃, ∀ a, σ₃.nMem b a = 0 ∧ σ₃.kMem b a = 0)) :
    CQEvalInCDOLIN ops L Q := by
  classical
  let m := Q.atoms.length
  let r₀ : Fin m := ⟨0, hm_pos⟩
  let B' : Fin m → Finset Var := fun v => Q.atoms[v].vars ∩ Q.freeVars
  let pre : List (Fin m) := dfsPreorder hT_proj.1 r₀ r₀
  have hpre_len : pre.length = m := by
    simpa [pre, Fintype.card_fin] using dfsPreorder_length hT_proj.1 r₀
  have hpre_nd : pre.Nodup := dfsPreorder_nodup hT_proj.1 r₀ r₀
  have hpre_mem : ∀ v : Fin m, v ∈ pre := fun v =>
    (mem_dfsPreorder_iff hT_proj.1 r₀ r₀ v).mpr
      (by rw [treeDescendants_root]; exact Finset.mem_univ v)
  let ord : Fin m → Fin m := fun i => pre[i.val]'(by omega)
  let ordInv : Fin m → Fin m := fun v =>
    ⟨pre.idxOf v, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hpre_mem v)) hpre_len⟩
  have hord_inv : ∀ v, ord (ordInv v) = v := fun v => List.getElem_idxOf _
  have hinv_ord : ∀ i, ordInv (ord i) = i := fun i =>
    Fin.ext (hpre_nd.idxOf_getElem i.val (by omega))
  have hord_zero : ord ⟨0, hm_pos⟩ = r₀ := by
    have hh := dfsPreorder_head hT_proj.1 r₀ r₀
    have hget : pre.head? = some (pre[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hget] at hh
    exact Option.some.inj hh
  have hord_ne_r₀ : ∀ i : Fin m, i.val > 0 → ord i ≠ r₀ := fun i hi heq => by
    have h0 : i.val = 0 := congrArg Fin.val (show i = ⟨0, hm_pos⟩ by
      rw [← hinv_ord i, heq, ← hord_zero, hinv_ord])
    omega
  let bag : Fin m → Finset Var := fun i => B' (ord i)
  let M_full := yannakakisFull bag M_init
  have hM_full_dep : ∀ i db, DependsOnlyOn (bag i) (M_full i db) :=
    yannakakisFull_dependsOnlyOn bag hM_init_dep
  let keySet : Fin m → Finset Var := fun i =>
    if hi : i.val = 0 then ∅
    else bag i ∩ B' (treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i (by omega)))
  let valSet : Fin m → Finset Var := fun i => bag i \ keySet i
  have hkey_sub : ∀ i, keySet i ⊆ bag i := fun i => by
    dsimp only [keySet]
    split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hval_sub : ∀ i, valSet i ⊆ bag i := fun _ => Finset.sdiff_subset
  have hbag_sub_fv : ∀ i, bag i ⊆ Q.freeVars := fun _ => Finset.inter_subset_right
  rcases rekeyBags_exists ops Database.size bag keySet hkey_sub M_full hM_full_dep
      (10 + L.rels.length) nextB₃ fullB hbk₃ with
    ⟨prog₄, cursorB, nextB₄, C₄, hval₄, _, hspec₄⟩
  let fvs := varList Q.freeVars
  let nVars := fvs.length
  let outAr := arity Q.head
  have hhead_mem : ∀ j : Fin outAr, Q.headVars j ∈ fvs := fun j =>
    mem_varList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let P : CursorPlan nVars m outAr := {
    level := fun i => {
      bank := cursorB i
      keyAr := (varList (keySet i)).length
      valAr := (varList (valSet i)).length
      keyVars := subMap ((hkey_sub i).trans (hbag_sub_fv i))
      valVars := subMap ((hval_sub i).trans (hbag_sub_fv i))
      valVars_inj := subMap_inj _
    }
    headVars := fun j => ⟨fvs.idxOf (Q.headVars j), List.idxOf_lt_length_of_mem (hhead_mem j)⟩
    key_earlier := fun i r => by
      let x := (varList (keySet i))[r]
      have hxk : x ∈ keySet i := mem_varList.mp (List.getElem_mem r.isLt)
      have hi_nz : i.val ≠ 0 := by intro h0; simp [keySet, h0] at hxk
      have hxp : x ∈ B' (treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i (by omega))) := by
        simp only [keySet, hi_nz, ↓reduceDIte, Finset.mem_inter] at hxk; exact hxk.2
      have hex_j : ∃ n : ℕ, ∃ hn : n < m, x ∈ bag ⟨n, hn⟩ := by
        let jp := ordInv (treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i (by omega)))
        exact ⟨jp.val, jp.isLt, by dsimp only [bag, jp]; rwa [hord_inv]⟩
      let j_val := Nat.find hex_j
      rcases Nat.find_spec hex_j with ⟨hj_lt, hxj⟩
      let j₀ : Fin m := ⟨j_val, hj_lt⟩
      have hj_lt_i : j₀.val < i.val := by
        let p := treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i (by omega))
        have hp_ch := mem_treeChildren_treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i (by omega))
        have hlt_p : (ordInv p).val < i.val := by
          have hne_p : ord i ≠ p := (T.ne_of_adj (mem_treeChildren.mp hp_ch).1).symm
          have hlt := dfsPreorder_idxOf_lt hT_proj.1 r₀ r₀ p (ord i)
            (by rw [treeDescendants_root]; exact Finset.mem_univ _)
            ((mem_treeDescendants_iff hT_proj.1 r₀ p (ord i)).mpr
              (Or.inr ⟨ord i, hp_ch, mem_treeDescendants_self hT_proj.1 r₀ _⟩))
            hne_p
          have h1 : (ordInv (ord i)).val = i.val := congrArg Fin.val (hinv_ord i)
          dsimp only [ordInv, pre] at h1 ⊢; omega
        have hle_p : j_val ≤ (ordInv p).val := Nat.find_min' hex_j ⟨(ordInv p).isLt, by
          dsimp only [bag]; rwa [hord_inv]⟩
        dsimp only [j₀]; omega
      have hx_not_k : x ∉ keySet j₀ := by
        intro hxk'
        dsimp only [keySet] at hxk'
        split_ifs at hxk' with hj0
        · cases hxk'
        · let p' := treeParent hT_proj.1 r₀ (ord j₀) (hord_ne_r₀ j₀ (by omega))
          have hp'_ch :=
            mem_treeChildren_treeParent hT_proj.1 r₀ (ord j₀) (hord_ne_r₀ j₀ (by omega))
          have hlt_p' : (ordInv p').val < j_val := by
            have hne_p' : ord j₀ ≠ p' := (T.ne_of_adj (mem_treeChildren.mp hp'_ch).1).symm
            have hlt := dfsPreorder_idxOf_lt hT_proj.1 r₀ r₀ p' (ord j₀)
              (by rw [treeDescendants_root]; exact Finset.mem_univ _)
              ((mem_treeDescendants_iff hT_proj.1 r₀ p' (ord j₀)).mpr
                (Or.inr ⟨ord j₀, hp'_ch, mem_treeDescendants_self hT_proj.1 r₀ _⟩))
              hne_p'
            have h1 : (ordInv (ord j₀)).val = j_val := congrArg Fin.val (hinv_ord j₀)
            dsimp only [ordInv, pre] at h1 ⊢; omega
          exact Nat.find_min hex_j hlt_p' ⟨(ordInv p').isLt, by
            dsimp only [bag]; rw [hord_inv]; exact (Finset.mem_inter.mp hxk').2⟩
      have hxv : x ∈ valSet j₀ := Finset.mem_sdiff.mpr ⟨hxj, hx_not_k⟩
      let q : Fin (varList (valSet j₀)).length :=
        ⟨(varList (valSet j₀)).idxOf x, List.idxOf_lt_length_of_mem (mem_varList.mpr hxv)⟩
      refine ⟨j₀, hj_lt_i, q, ?_⟩
      dsimp only
      apply Fin.ext
      rw [← (varList_nodup Q.freeVars).getElem_inj_iff (hi := _) (hj := _)]
      change (varList Q.freeVars)[subMap ((hval_sub j₀).trans (hbag_sub_fv j₀)) q] =
        (varList Q.freeVars)[subMap ((hkey_sub i).trans (hbag_sub_fv i)) r]
      rw [varList_subMap, varList_subMap]
      simp [q, x]
    val_disjoint := fun i j p q heq => by
      dsimp only at heq
      by_contra hne
      have hvar_eq : (varList (valSet i))[p] = (varList (valSet j))[q] := by
        have h1 : (varList Q.freeVars)[subMap ((hval_sub i).trans (hbag_sub_fv i)) p] =
            (varList Q.freeVars)[subMap ((hval_sub j).trans (hbag_sub_fv j)) q] :=
          congrArg (fun idx : Fin nVars => (varList Q.freeVars)[idx]) heq
        rwa [varList_subMap, varList_subMap] at h1
      let x := (varList (valSet i))[p]
      have hxi : x ∈ valSet i := mem_varList.mp (List.getElem_mem p.isLt)
      have hxj : x ∈ valSet j := by
        change (varList (valSet i))[p] ∈ valSet j
        rw [hvar_eq]; exact mem_varList.mp (List.getElem_mem q.isLt)
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hbefore : pre.idxOf (ord i) < pre.idxOf (ord j) := by
          have h1 : pre.idxOf (ord i) = i.val := congrArg Fin.val (hinv_ord i)
          have h2 : pre.idxOf (ord j) = j.val := congrArg Fin.val (hinv_ord j)
          omega
        have hxp := joinTree_mem_parent_of_earlier hT_proj r₀ (ord i) (ord j)
          (hord_ne_r₀ j (by omega)) hbefore (Finset.mem_sdiff.mp hxi).1 (Finset.mem_sdiff.mp hxj).1
        have hxk : x ∈ keySet j := by
          simp only [keySet, show j.val ≠ 0 by omega, ↓reduceDIte, Finset.mem_inter]
          exact ⟨(Finset.mem_sdiff.mp hxj).1, hxp⟩
        exact (Finset.mem_sdiff.mp hxj).2 hxk
      · have hbefore : pre.idxOf (ord j) < pre.idxOf (ord i) := by
          have h1 : pre.idxOf (ord i) = i.val := congrArg Fin.val (hinv_ord i)
          have h2 : pre.idxOf (ord j) = j.val := congrArg Fin.val (hinv_ord j)
          omega
        have hxp := joinTree_mem_parent_of_earlier hT_proj r₀ (ord j) (ord i)
          (hord_ne_r₀ i (by omega)) hbefore (Finset.mem_sdiff.mp hxj).1 (Finset.mem_sdiff.mp hxi).1
        have hxk : x ∈ keySet i := by
          simp only [keySet, show i.val ≠ 0 by omega, ↓reduceDIte, Finset.mem_inter]
          exact ⟨(Finset.mem_sdiff.mp hxi).1, hxp⟩
        exact (Finset.mem_sdiff.mp hxi).2 hxk
    val_cover := fun idx => by
      let x := fvs[idx]
      have hxf : x ∈ Q.freeVars := mem_varList.mp (List.getElem_mem idx.isLt)
      have hxb : x ∈ Q.bodyVars := by
        rw [CQ.freeVars_eq, Q.headVars_eq_free] at hxf; exact (Finset.mem_sdiff.mp hxf).1
      rcases mem_atomsVars.mp hxb with ⟨a, ha, hxa⟩
      rcases List.getElem_of_mem ha with ⟨ai, hai, rfl⟩
      have hex_j : ∃ n : ℕ, ∃ hn : n < m, x ∈ bag ⟨n, hn⟩ :=
        ⟨(ordInv ⟨ai, hai⟩).val, (ordInv ⟨ai, hai⟩).isLt, by
          dsimp only [bag, B']; rw [hord_inv]; exact Finset.mem_inter.mpr ⟨hxa, hxf⟩⟩
      let j_val := Nat.find hex_j
      rcases Nat.find_spec hex_j with ⟨hj_lt, hxj⟩
      let j₀ : Fin m := ⟨j_val, hj_lt⟩
      have hx_not_k : x ∉ keySet j₀ := by
        intro hxk'
        dsimp only [keySet] at hxk'
        split_ifs at hxk' with hj0
        · cases hxk'
        · let p' := treeParent hT_proj.1 r₀ (ord j₀) (hord_ne_r₀ j₀ (by omega))
          have hp'_ch :=
            mem_treeChildren_treeParent hT_proj.1 r₀ (ord j₀) (hord_ne_r₀ j₀ (by omega))
          have hlt_p' : (ordInv p').val < j_val := by
            have hne_p' : ord j₀ ≠ p' := (T.ne_of_adj (mem_treeChildren.mp hp'_ch).1).symm
            have hlt := dfsPreorder_idxOf_lt hT_proj.1 r₀ r₀ p' (ord j₀)
              (by rw [treeDescendants_root]; exact Finset.mem_univ _)
              ((mem_treeDescendants_iff hT_proj.1 r₀ p' (ord j₀)).mpr
                (Or.inr ⟨ord j₀, hp'_ch, mem_treeDescendants_self hT_proj.1 r₀ _⟩))
              hne_p'
            have h1 : (ordInv (ord j₀)).val = j_val := congrArg Fin.val (hinv_ord j₀)
            dsimp only [ordInv, pre] at h1 ⊢; omega
          exact Nat.find_min hex_j hlt_p' ⟨(ordInv p').isLt, by
            dsimp only [bag]; rw [hord_inv]; exact (Finset.mem_inter.mp hxk').2⟩
      have hxv : x ∈ valSet j₀ := Finset.mem_sdiff.mpr ⟨hxj, hx_not_k⟩
      let q : Fin (varList (valSet j₀)).length :=
        ⟨(varList (valSet j₀)).idxOf x, List.idxOf_lt_length_of_mem (mem_varList.mpr hxv)⟩
      refine ⟨j₀, q, ?_⟩
      dsimp only
      apply Fin.ext
      rw [← (varList_nodup Q.freeVars).getElem_inj_iff (hi := _) (hj := _)]
      change (varList Q.freeVars)[subMap ((hval_sub j₀).trans (hbag_sub_fv j₀)) q] =
        (varList Q.freeVars)[idx]
      rw [varList_subMap]; simp [q, x, fvs]
  }
  have hhead_surj : ∀ idx : Fin nVars, ∃ j : Fin outAr, P.headVars j = idx := by
    intro idx
    have hxf : fvs[idx] ∈ Q.freeVars := mem_varList.mp (List.getElem_mem idx.isLt)
    rcases Finset.mem_image.mp hxf with ⟨j, _, hj⟩
    refine ⟨j, Fin.ext ?_⟩
    change fvs.idxOf (Q.headVars j) = idx.val
    rw [hj]
    exact (varList_nodup Q.freeVars).idxOf_getElem idx.val idx.isLt
  let preproc : URAMStmt := URAMStmt.seqList [prog₁₂₃, prog₄, P.initProg]
  have hpre_valid : preproc.Valid ops :=
    URAMStmt.seqList_valid ops fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hval₁₂₃
      · exact hval₄
      · exact P.initProg_valid ops
  let A : URAMEnumAlg ops outAr := {
    preproc := preproc
    next := P.nextProg
    preproc_valid := hpre_valid
    next_valid := P.nextProg_valid ops
    doneReg := P.doneReg
    outRegs := P.outReg
    outKReg := P.outKReg
  }
  let C_p := C₁₂₃ + C₄ + (m + 1) * P.levelStepBound
  let C_d := outAr + m + 5 + (m + 1) * ((m + 3) * P.levelStepBound)
  refine ⟨A, C_p, C_d, fun db σ_in hEnc => ?_⟩
  rcases hspec₁₂₃ db σ_in hEnc with ⟨σ₃, t₃, hex₃, ht₃, hfull₃, hfullC₃, hhi₃⟩
  rcases hspec₄ db σ₃ hfull₃ hfullC₃ hhi₃ with
    ⟨σ₄, t₄, M_cur, hex₄, ht₄, hinv_cur, happ_cur⟩
  let hrep_cur : ∀ i : Fin m, DLRep (cursorB i) (varList (keySet i)).length
      (varList (valSet i)).length (M_cur i) σ₄ := fun i => Classical.choice (hinv_cur i)
  have hfull_cur : P.FullReduced M_cur := by
    intro i ν_f hprev hi_pos
    let p := treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i hi_pos)
    have hp_ch := mem_treeChildren_treeParent hT_proj.1 r₀ (ord i) (hord_ne_r₀ i hi_pos)
    let jp := ordInv p
    have hjp_lt : jp.val < i.val := by
      have hne_p : ord i ≠ p := (T.ne_of_adj (mem_treeChildren.mp hp_ch).1).symm
      have hlt := dfsPreorder_idxOf_lt hT_proj.1 r₀ r₀ p (ord i)
        (by rw [treeDescendants_root]; exact Finset.mem_univ _)
        ((mem_treeDescendants_iff hT_proj.1 r₀ p (ord i)).mpr
          (Or.inr ⟨ord i, hp_ch, mem_treeDescendants_self hT_proj.1 r₀ _⟩))
        hne_p
      have h1 : (ordInv (ord i)).val = i.val := congrArg Fin.val (hinv_ord i)
      dsimp only [jp, ordInv, pre] at h1 ⊢; omega
    let ν_ext := extendFrom Q.freeVars ν_f
    have hkey_eq : ∀ j : Fin m,
        (fun r => ν_f ((P.level j).keyVars r)) = restrictTo (keySet j) ν_ext :=
      fun j => funext fun r => by
        dsimp only [P, ν_ext]
        have h1 := congrFun (restrictTo_extendFrom Q.freeVars ν_f)
          (subMap ((hkey_sub j).trans (hbag_sub_fv j)) r)
        simpa only [restrictTo_apply, varList_subMap] using h1.symm
    have hval_eq : ∀ j : Fin m,
        (fun q => ν_f ((P.level j).valVars q)) = restrictTo (valSet j) ν_ext :=
      fun j => funext fun q => by
        dsimp only [P, ν_ext]
        have h1 := congrFun (restrictTo_extendFrom Q.freeVars ν_f)
          (subMap ((hval_sub j).trans (hbag_sub_fv j)) q)
        simpa only [restrictTo_apply, varList_subMap] using h1.symm
    have hjp_ne := hprev jp hjp_lt
    rw [hkey_eq jp, hval_eq jp, happ_cur jp ν_ext] at hjp_ne
    simp only [M_full, yannakakisFull_eq] at hjp_ne
    split_ifs at hjp_ne with hμ_ex
    · rcases hμ_ex with ⟨μ, hμ_eq, hμ_all⟩
      refine ⟨restrictTo (valSet i) μ, ?_⟩
      have hk_agree : restrictTo (keySet i) ν_ext = restrictTo (keySet i) μ :=
        restrictTo_congr fun x hx => by
          have hxp : x ∈ bag jp := by
            dsimp only [bag, jp]; rw [hord_inv]
            simp only [keySet, show i.val ≠ 0 by omega, ↓reduceDIte, Finset.mem_inter] at hx
            exact hx.2
          exact (hμ_eq x hxp).symm
      rw [hkey_eq i, hk_agree, happ_cur i μ]
      simp only [M_full, yannakakisFull_eq]
      have hci : ∃ μ', (∀ x ∈ bag i, μ' x = μ x) ∧ ∀ k : Fin m, M_init k db μ' ≠ 0 :=
        ⟨μ, fun _ _ => rfl, hμ_all⟩
      simp only [hci, ↓reduceIte]
      exact hμ_all i
    · exact absurd rfl hjp_ne
  rcases P.cursor_spec ops hrep_cur hfull_cur hhead_surj with
    ⟨σ_init, t_init, outs, hex_init, ht_init, _, _, htr, hnd_outs, hmem_outs⟩
  refine ⟨σ_init, t₃ + (t₄ + t_init), outs,
    .seq hex₃ (.seq hex₄ hex_init),
    ?_, htr.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)), hnd_outs, ?_⟩
  · have h_init : t_init ≤ (m + 1) * P.levelStepBound * (db.size + 1) :=
      le_trans ht_init (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    dsimp only [C_p, Database.sparseEncoding_size]
    nlinarith
  · rintro ⟨d, kw⟩
    rw [hmem_outs (d, kw)]
    change (∃ ν_f : Fin nVars → ℕ+, (∀ j, d j = ν_f (P.headVars j)) ∧
        (∀ i : Fin m, M_cur i (fun r => ν_f ((P.level i).keyVars r))
          (fun q => ν_f ((P.level i).valVars q)) ≠ 0) ∧
        kw = (List.finRange m).foldl (fun acc i => acc *
          M_cur i (fun r => ν_f ((P.level i).keyVars r))
            (fun q => ν_f ((P.level i).valVars q))) 1) ↔
      Q.toFOQuery.evalHead db d = kw ∧ kw ≠ 0
    rw [Q.toFOQuery.evalHead_apply db d]
    change _ ↔ (if TupleMatchesVars d Q.headVars then
      Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) else 0) = kw ∧ kw ≠ 0
    have hkey_val : ∀ (ν_f : Fin nVars → ℕ+) (i : Fin m),
        M_cur i (fun r => ν_f ((P.level i).keyVars r)) (fun q => ν_f ((P.level i).valVars q)) =
        M_full i db (extendFrom Q.freeVars ν_f) := fun ν_f i => by
      have hk : (fun r => ν_f ((P.level i).keyVars r)) =
          restrictTo (keySet i) (extendFrom Q.freeVars ν_f) :=
        funext fun r => by
          have h1 := congrFun (restrictTo_extendFrom Q.freeVars ν_f)
            (subMap ((hkey_sub i).trans (hbag_sub_fv i)) r)
          simpa only [restrictTo_apply, varList_subMap] using h1.symm
      have hv : (fun q => ν_f ((P.level i).valVars q)) =
          restrictTo (valSet i) (extendFrom Q.freeVars ν_f) :=
        funext fun q => by
          have h1 := congrFun (restrictTo_extendFrom Q.freeVars ν_f)
            (subMap ((hval_sub i).trans (hbag_sub_fv i)) q)
          simpa only [restrictTo_apply, varList_subMap] using h1.symm
      rw [hk, hv, happ_cur i]
    have hfin_ne : ∀ (f : Fin m → K), (List.finRange m).map f ≠ [] := fun f h0 => by
      have hlen := congrArg List.length h0
      simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
      omega
    constructor
    · rintro ⟨ν_f, hd, hne_all, hkw⟩
      have hm : TupleMatchesVars d Q.headVars := fun j₁ j₂ hj => by
        rw [hd j₁, hd j₂]; congr 1; apply Fin.ext; change fvs.idxOf _ = fvs.idxOf _; rw [hj]
      have hν_agree : ∀ x ∈ Q.freeVars,
          extendFrom Q.freeVars ν_f x = valuationOfTuple Q.headVars d x := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [valuationOfTuple_apply hm j, hd j]
        have hmem := hhead_mem j
        simp only [extendFrom_apply, hmem, ↓reduceDIte, P, fvs]
      have hM_eq_init : ∀ i : Fin m,
          M_full i db (extendFrom Q.freeVars ν_f) =
            M_init i db (valuationOfTuple Q.headVars d) := by
        intro i
        have hne_i := hne_all i
        rw [hkey_val ν_f i] at hne_i
        have hf_eq : M_full i db (extendFrom Q.freeVars ν_f) =
            M_init i db (extendFrom Q.freeVars ν_f) := by
          simp only [M_full, yannakakisFull_eq] at hne_i ⊢
          split_ifs at hne_i ⊢
          · rfl
          · exact absurd rfl hne_i
        rw [hf_eq]
        exact hM_init_dep i db _ _ fun x hx => hν_agree x (hbag_sub_fv i hx)
      have hkw_eq : kw = Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) := by
        rw [hkw, ← hM_init_prod db (valuationOfTuple Q.headVars d)]
        have hcongr : ∀ (l : List (Fin m)) (a : K),
            l.foldl (fun acc i => acc * M_cur i (fun r => ν_f ((P.level i).keyVars r))
              (fun q => ν_f ((P.level i).valVars q))) a =
            l.foldl (fun acc i => acc * M_init i db (valuationOfTuple Q.headVars d)) a := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ihx =>
            intro a; simp only [List.foldl_cons, hkey_val ν_f x, hM_eq_init x]; exact ihx _
        exact hcongr (List.finRange m) 1
      have hkw_ne : kw ≠ 0 := by
        rw [hkw_eq, ← hM_init_prod, foldl_mul_eq_list_prod,
          list_prod_ne_zero_iff _ (hfin_ne _)]
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        rw [← hM_eq_init i, ← hkey_val ν_f i]; exact hne_all i
      refine ⟨?_, hkw_ne⟩
      split_ifs
      exact hkw_eq.symm
    · rintro ⟨heval, hkw_ne⟩
      split_ifs at heval with hm
      · subst heval
        let ν := valuationOfTuple Q.headVars d
        let ν_f : Fin nVars → ℕ+ := restrictTo Q.freeVars ν
        have hν_agree : ∀ x ∈ Q.freeVars, extendFrom Q.freeVars ν_f x = ν x := fun x hx =>
          extendFrom_restrictTo_of_mem ν hx
        have hall_init : ∀ i : Fin m, M_init i db ν ≠ 0 := by
          rw [← hM_init_prod db ν, foldl_mul_eq_list_prod,
            list_prod_ne_zero_iff _ (hfin_ne _)] at hkw_ne
          exact fun i => hkw_ne _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        have hM_full_eq : ∀ i : Fin m,
            M_full i db (extendFrom Q.freeVars ν_f) = M_init i db ν := by
          intro i
          rw [hM_full_dep i db _ ν fun x hx => hν_agree x (hbag_sub_fv i hx)]
          simp only [M_full, yannakakisFull_eq]
          have hex : ∃ μ, (∀ x ∈ bag i, μ x = ν x) ∧ ∀ k : Fin m, M_init k db μ ≠ 0 :=
            ⟨ν, fun _ _ => rfl, hall_init⟩
          simp only [hex, ↓reduceIte]
        refine ⟨ν_f, fun j => ?_,
          fun i => by rw [hkey_val ν_f i, hM_full_eq i]; exact hall_init i, ?_⟩
        · simp only [ν_f, restrictTo_apply, P]
          have hidx_lt : fvs.idxOf (Q.headVars j) < fvs.length :=
            List.idxOf_lt_length_of_mem (hhead_mem j)
          change d j = ν (fvs[fvs.idxOf (Q.headVars j)]'hidx_lt)
          rw [List.getElem_idxOf]
          exact (valuationOfTuple_apply hm j).symm
        · rw [← hM_init_prod db ν]
          have hcongr : ∀ (l : List (Fin m)) (a : K),
              l.foldl (fun acc i => acc * M_init i db ν) a =
              l.foldl (fun acc i => acc * M_cur i (fun r => ν_f ((P.level i).keyVars r))
                (fun q => ν_f ((P.level i).valVars q))) a := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro a; simp only [List.foldl_cons, hkey_val ν_f x, hM_full_eq x]; exact ihx _
          exact hcongr (List.finRange m) 1
      · exact absurd heval.symm hkw_ne

/-- Phases 2–4 assembly parameterized over abstract root-child functions `fC`, preventing `whnf`
unfolding of `subtreeFormula` during kernel typechecking. -/
private theorem phases234_of_rootChildren [NoZeroDivisors K]
    {Voc : Vocab arity C} (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc)
    {T : SimpleGraph (Fin Q.atoms.length)}
    (hT : IsJoinTreeOn (fun i : Fin Q.atoms.length => Q.atoms[i].vars) T)
    {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : IsJoinTreeOn Q.headExtBags T')
    (fC : Fin (treeChildren hT'.1 (Fin.last Q.atoms.length)
      (Fin.last Q.atoms.length)).toList.length → Database K Voc → (Var → ℕ+) → K)
    (hfC_dep : ∀ ci db, DependsOnlyOn
      (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars) (fC ci db))
    (hprodC : ∀ db ν,
      (List.finRange (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList.length).foldl (fun acc ci => acc * fC ci db ν) 1 =
        Q.bodyFormula.eval db ν)
    (prog₁ : URAMStmt)
    (banksC : Fin (treeChildren hT'.1 (Fin.last Q.atoms.length)
      (Fin.last Q.atoms.length)).toList.length → ℕ)
    (nextB₁ C₁ : ℕ) (hval₁ : prog₁.Valid ops)
    (hbkC : ∀ ci, 10 + L.rels.length ≤ banksC ci ∧
      banksC ci + dlWidth (varList (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars)).length ≤ nextB₁)
    (hspec₁ : ∀ (db : Database K Voc) (σ : URAMState K),
      RelInputsEnc L db σ →
      (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
      ∃ σ' t, URAMExec ops prog₁ σ σ' t ∧ t ≤ C₁ * (db.size + 1) ∧
        (∀ ci, BagTable (banksC ci)
          (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
            (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars) (fC ci db) σ') ∧
        (∀ ci, ∀ hrep : DLRep (banksC ci) 0
            (varList (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
              (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars)).length
            (fun _ v => fC ci db (extendFrom
              (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
                (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars) v)) σ',
          (hrep.buckets Fin.elim0).length ≤ db.size) ∧
        (∀ b ≥ nextB₁, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0)) :
    CQEvalInCDOLIN ops L Q := by
  classical
  let m := Q.atoms.length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil Q.atoms_nonempty
  let h := Fin.last m
  let cs := (treeChildren hT'.1 h h).toList
  let bagC : Fin cs.length → Finset Var := fun ci => Q.headExtBags cs[ci] ∩ Q.freeVars
  have hcs_ne_h : ∀ c ∈ cs, c ≠ h := fun c hc heq => by
    subst heq; exact T'.loopless.irrefl _ (mem_treeChildren.mp (Finset.mem_toList.mp hc)).1
  let r₀ : Fin m := ⟨0, hm_pos⟩
  let B' : Fin m → Finset Var := fun v => Q.atoms[v].vars ∩ Q.freeVars
  have hT_proj : IsJoinTreeOn B' T := projected_isJoinTreeOn Q hT
  let pre : List (Fin m) := dfsPreorder hT.1 r₀ r₀
  have hpre_len : pre.length = m := by
    simpa [pre, Fintype.card_fin] using dfsPreorder_length hT.1 r₀
  have hpre_nd : pre.Nodup := dfsPreorder_nodup hT.1 r₀ r₀
  have hpre_mem : ∀ v : Fin m, v ∈ pre := fun v =>
    (mem_dfsPreorder_iff hT.1 r₀ r₀ v).mpr (by rw [treeDescendants_root]; exact Finset.mem_univ v)
  let ord : Fin m → Fin m := fun i => pre[i.val]'(by omega)
  let ordInv : Fin m → Fin m := fun v =>
    ⟨pre.idxOf v, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hpre_mem v)) hpre_len⟩
  have hord_inv : ∀ v, ord (ordInv v) = v := fun v => List.getElem_idxOf _
  have hinv_ord : ∀ i, ordInv (ord i) = i := fun i =>
    Fin.ext (hpre_nd.idxOf_getElem i.val (by omega))
  let bag : Fin m → Finset Var := fun i => B' (ord i)
  have hchild_of : ∀ v : Fin m, ∃ ci : Fin cs.length,
      Fin.castSucc v ∈ treeDescendants hT'.1 h cs[ci] := by
    intro v
    have hm_d : Fin.castSucc v ∈ treeDescendants hT'.1 h h := by
      rw [treeDescendants_root]; exact Finset.mem_univ _
    rcases (mem_treeDescendants_iff hT'.1 h h _).mp hm_d with heq | ⟨c, hc, hvc⟩
    · exact absurd (congrArg Fin.val heq) (by simp [h]; omega)
    · exact ⟨⟨cs.idxOf c, List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hc)⟩, by
        simpa [List.getElem_idxOf] using hvc⟩
  let cOf : Fin m → Fin cs.length := fun i => (hchild_of (ord i)).choose
  have hcOf_desc : ∀ i : Fin m, Fin.castSucc (ord i) ∈ treeDescendants hT'.1 h cs[cOf i] :=
    fun i => (hchild_of (ord i)).choose_spec
  have hbag_sub_c : ∀ i : Fin m, bag i ⊆ bagC (cOf i) := by
    intro i x hx
    rcases Finset.mem_inter.mp hx with ⟨hxa, hxf⟩
    refine Finset.mem_inter.mpr ⟨?_, hxf⟩
    have hch : cs[cOf i] ∈ treeChildren hT'.1 h h :=
      Finset.mem_toList.mp (List.getElem_mem (cOf i).isLt)
    have hxh : x ∈ Q.headExtBags h := by
      dsimp only [h, CQ.headExtBags_eq]; rw [Fin.snoc_last]; exact hxf
    have hxv : x ∈ Q.headExtBags (Fin.castSucc (ord i)) := by
      dsimp only [CQ.headExtBags_eq]; rw [Fin.snoc_castSucc]; exact hxa
    exact (joinTree_rooted_separation hT' h h).1 cs[cOf i] hch (Fin.castSucc (ord i))
      (hcOf_desc i) x hxh hxv
  let isRoot : Fin m → Prop := fun i => Fin.castSucc (ord i) = cs[cOf i]
  have hroot_bag : ∀ i, isRoot i → bag i = bagC (cOf i) := fun i heq => by
    dsimp only [bag, B', bagC]
    rw [← heq, CQ.headExtBags_eq, Fin.snoc_castSucc]
  let M_init : Fin m → Database K Voc → (Var → ℕ+) → K := fun i db ν =>
    if isRoot i then fC (cOf i) db ν
    else if ∃ μ, (∀ x ∈ bag i, μ x = ν x) ∧ fC (cOf i) db μ ≠ 0 then 1 else 0
  have hM_init_dep : ∀ i db, DependsOnlyOn (bag i) (M_init i db) := by
    intro i db ν₁ ν₂ hEq
    dsimp only [M_init]
    by_cases heq : isRoot i
    · simp only [heq, ↓reduceIte]
      exact hfC_dep (cOf i) db ν₁ ν₂ fun x hx => hEq x (by rw [hroot_bag i heq]; exact hx)
    · simp only [heq, ↓reduceIte]
      have hiff : (∃ μ, (∀ x ∈ bag i, μ x = ν₁ x) ∧ fC (cOf i) db μ ≠ 0) ↔
          (∃ μ, (∀ x ∈ bag i, μ x = ν₂ x) ∧ fC (cOf i) db μ ≠ 0) :=
        ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, fun x hx => (h1 x hx).trans (hEq x hx), h2⟩,
          fun ⟨μ, h1, h2⟩ => ⟨μ, fun x hx => (h1 x hx).trans (hEq x hx).symm, h2⟩⟩
      exact if_congr hiff rfl rfl
  have hM_init_prod : ∀ db ν,
      (List.finRange m).foldl (fun acc i => acc * M_init i db ν) 1 = Q.bodyFormula.eval db ν := by
    intro db ν
    have huniq_c : ∀ ci : Fin cs.length, ∃ i : Fin m, Fin.castSucc (ord i) = cs[ci] := by
      intro ci
      have hne := hcs_ne_h cs[ci] (List.getElem_mem ci.isLt)
      have hlt : cs[ci].val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp cs[ci].isLt)
        (fun heq => hne (Fin.ext heq))
      refine ⟨ordInv ⟨cs[ci].val, hlt⟩, ?_⟩
      rw [hord_inv]; exact Fin.ext rfl
    have hcOf_eq_of_eq : ∀ (i : Fin m) (ci : Fin cs.length),
        Fin.castSucc (ord i) = cs[ci] → cOf i = ci := by
      intro i ci heq
      by_contra hne
      have hne_c : cs[cOf i] ≠ cs[ci] := fun h0 =>
        hne (Fin.ext ((Finset.nodup_toList _).getElem_inj_iff.mp h0))
      have hdisj := (treeDescendants_child_props hT'.1 h h).2 cs[cOf i]
        (Finset.mem_toList.mp (List.getElem_mem _)) cs[ci]
        (Finset.mem_toList.mp (List.getElem_mem _)) hne_c
      have hself : Fin.castSucc (ord i) ∈ treeDescendants hT'.1 h cs[ci] := by
        rw [heq]; exact mem_treeDescendants_self hT'.1 h cs[ci]
      exact Finset.disjoint_left.mp hdisj (hcOf_desc i) hself
    refine (mInit_prod_eq cOf isRoot ?_ ?_ (fun ci => fC ci db ν)
        (fun i => M_init i db ν) ?_ ?_).trans (hprodC db ν)
    · intro ci
      rcases huniq_c ci with ⟨i, hi⟩
      have hc_eq := hcOf_eq_of_eq i ci hi
      have hcs_eq : cs[cOf i] = cs[ci] := congrArg (fun c => cs[c]) hc_eq
      exact ⟨i, hi.trans hcs_eq.symm, hc_eq⟩
    · intro i₁ i₂ hr₁ hr₂ heq
      have hcs_eq : cs[cOf i₁] = cs[cOf i₂] := congrArg (fun c => cs[c]) heq
      have h1 : Fin.castSucc (ord i₁) = Fin.castSucc (ord i₂) :=
        hr₁.trans (hcs_eq.trans hr₂.symm)
      have h2 : ord i₁ = ord i₂ := Fin.castSucc_injective m h1
      rw [← hinv_ord i₁, ← hinv_ord i₂, h2]
    · intro i hr; simp only [M_init, hr, ↓reduceIte]
    · intro i hnr hall
      have hex : ∃ μ, (∀ x ∈ bag i, μ x = ν x) ∧ fC (cOf i) db μ ≠ 0 :=
        ⟨ν, fun _ _ => rfl, hall (cOf i)⟩
      simp only [M_init, hnr, hex, ↓reduceIte]
  rcases initBags_exists ops Database.size bag bagC cOf isRoot hbag_sub_c hroot_bag
      fC hfC_dep (10 + L.rels.length) nextB₁ banksC hbkC with
    ⟨prog₂, initB, nextB₂, C₂, hval₂, _, hbk₂, hspec₂⟩
  rcases yannakakisReduce_exists ops hm_pos hT_proj r₀ Database.size M_init
      (10 + L.rels.length) nextB₂ initB hbk₂ hM_init_dep with
    ⟨prog₃, fullB, nextB₃, C₃, hval₃, _, hbk₃, hspec₃⟩
  refine cursorEnum_of_yannakakis ops L Q hT_proj hm_pos M_init hM_init_dep hM_init_prod
    (.seq prog₁ (.seq prog₂ prog₃)) fullB nextB₃ (C₁ + C₂ + C₃)
    ⟨hval₁, hval₂, hval₃⟩ hbk₃ fun db σ_in hEnc => ?_
  rcases hspec₁ db σ_in (RelInputsEnc.of_sparseEncoding hEnc) hEnc.2.2.1 with
    ⟨σ₁, t₁, hex₁, ht₁, hbtC₁, hcardC₁, hhi₁⟩
  rcases hspec₂ db σ₁ hbtC₁ hcardC₁ hhi₁ with
    ⟨σ₂, t₂, hex₂, ht₂, hbt₂, hcard₂, hhi₂⟩
  rcases hspec₃ db σ₂ hbt₂ hcard₂ hhi₂ with
    ⟨σ₃, t₃, hex₃, ht₃, hfull₃, hfullC₃, hhi₃⟩
  exact ⟨σ₃, t₁ + (t₂ + t₃), .seq hex₁ (.seq hex₂ hex₃), by nlinarith, hfull₃, hfullC₃, hhi₃⟩

/-- **Proposition (`prop:upper-bound-notIneq-for-semi-integral`, Appendix B)**: Every
inequality-free free-connex CQ `Q` is in `CDoLin` over any commutative semiring `K` with
`[NoZeroDivisors K]` and any `URAMOps K`. -/
public theorem prop_upper_bound_notIneq_for_semi_integral [NoZeroDivisors K]
    {Voc : Vocab arity C} (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (hnoIneq : Q.HasNoIneq) (hfc : Q.IsFreeConnex) :
    CQEvalInCDOLIN ops L Q := by
  classical
  rcases hfc with ⟨⟨T, hT_cq⟩, ⟨T', hT'_cq⟩⟩
  have hT : IsJoinTreeOn (fun i : Fin Q.atoms.length => Q.atoms[i].vars) T := hT_cq
  have hT' : IsJoinTreeOn Q.headExtBags T' := hT'_cq
  rcases evalRootChildren_exists Q ops L hnoIneq hT' with
    ⟨prog₁, banksC, nextB₁, C₁, hval₁, hbkC, hprodC, hspec₁⟩
  refine phases234_of_rootChildren ops L Q hT hT' _ ?_ hprodC prog₁ banksC nextB₁ C₁
    hval₁ hbkC hspec₁
  intro ci db
  have hci_ne : (treeChildren hT'.1 (Fin.last Q.atoms.length)
      (Fin.last Q.atoms.length)).toList[ci] ≠ Fin.last Q.atoms.length := fun heq => by
    have hmem : (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList[ci] ∈ treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length) := Finset.mem_toList.mp (List.getElem_mem ci.isLt)
    rw [heq] at hmem
    exact T'.loopless.irrefl _ (mem_treeChildren.mp hmem).1
  have hfv : (FOFormula.exList (Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
      (Fin.last Q.atoms.length)).toList[ci] \ (Q.headExtBags (treeChildren hT'.1
        (Fin.last Q.atoms.length) (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars)).toList
      (subtreeFormula Q hT'.1 (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList[ci])).freeVars =
      Q.headExtBags (treeChildren hT'.1 (Fin.last Q.atoms.length)
        (Fin.last Q.atoms.length)).toList[ci] ∩ Q.freeVars := by
    rw [FOFormula.exList_freeVars, subtreeFormula_freeVars Q hT'.1 hci_ne, Finset.toList_toFinset]
    exact Finset.sdiff_sdiff_eq_self Finset.inter_subset_left
  rw [← hfv]
  exact dependsOnlyOn_eval db _

/-- **Theorem (`theo:cqNotIneq-free-connex-cde`, upper bound)**: Every inequality-free free-connex
CQ `Q` is in `CDoLin` over any commutative semiring `K` with no zero divisors. -/
public theorem theo_cqNotIneq_free_connex_cde_upper [NoZeroDivisors K]
    {Voc : Vocab arity C} (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (hnoIneq : Q.HasNoIneq) (hfc : Q.IsFreeConnex) :
    CQEvalInCDOLIN ops L Q :=
  prop_upper_bound_notIneq_for_semi_integral ops L Q hnoIneq hfc

end

end Papers.arxiv_2310_04118
