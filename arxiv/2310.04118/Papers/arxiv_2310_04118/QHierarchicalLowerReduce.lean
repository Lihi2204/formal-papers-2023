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

public import Papers.arxiv_2310_04118.URAMTrieAndSim
public import Papers.arxiv_2310_04118.GuardedQP

import Mathlib.Tactic.Linarith

/-!
# Dynamic Lower-Bound Reductions for q-Hierarchical CQs (Appendix C)

Core reduction infrastructure for the Section 6.2 / Appendix C maintainability lower bounds:

1. **Parameterized bounded maintainability (`CQParamBoundedMaintainable`)**: a single uniform
   `URAM` dynamic algorithm `(A, C_p, C_u, C_d)` receiving the active-domain bound `M : ℕ+` as a
   runtime input in `nReg 0` during preprocessing, with conversions from `CQMaintainable` and
   `CQUniformBoundedMaintainable`.
2. **Non-uniform fixed-`M` discrepancy witness (`bounded_nonuniform_maintainable_counterexample`)**:
   proves that if the algorithm and constants are allowed to depend on a fixed bound `M : ℕ+`
   (`CQBoundedMaintainable`), then even the canonical non-q-hierarchical self-join-free CQ
   `Q(x) :- R(x, y), S(y)` is `M`-bounded maintainable for every fixed `M : ℕ+`.
3. **Zero-sum-free semiring-to-Boolean maintenance reduction
   (`prop_maintenance_of_bool_using_zsf_semiring`,
   `prop_maintenance_of_bool_using_zsf_semiring_unbounded`)**:
   if a CQ is maintainable (or parameterized-bounded maintainable) over any nontrivial commutative
   semiring `K` whose prime subsemiring is zero-sum-free (`ops.extraBin = []`), then it is
   maintainable over `BoolSemiring`.
4. **Constant-disjoint inequality-to-relational maintenance reduction
   (`prop_ineq_maintain_implies_relational_maintain`)**:
   if a constant-disjoint CQ `Q` is `CQParamBoundedMaintainable` over `BoolSemiring`, then its
   relational part `Qrel` is `CQParamBoundedMaintainable` over `BoolSemiring`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Parameterized Uniform `M`-Bounded Maintainability -/

/-- Sparse `URAM` encoding of `db` with runtime active-domain bound `M : ℕ+` in `nReg 0` and all
other registers initialized to `0`. -/
@[expose] public def ParamSparseEncodes {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (M : ℕ+) (db : Database K Voc) (σ : URAMState K) : Prop :=
  σ.nReg 0 = M.val ∧ (∀ r, r ≠ 0 → σ.nReg r = 0) ∧
  (Database.sparseEncoding L).Encodes db { σ with nReg := fun _ => 0 }

/-- Uniform `M`-bounded dynamic maintainability with explicit runtime parameter `M : ℕ+` passed in
`nReg 0` at preprocessing time: a single algorithm `A` and fixed constants `(C_p, C_u, C_d)` work
uniformly for every `M : ℕ+`. -/
@[expose] public def CQParamBoundedMaintainable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc)
    (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) : Prop :=
  ∃ (A : URAMDynAlg ops (arity Q.head) maxRelAr) (C_p C_u C_d : ℕ)
    (Inv : ℕ+ → Database K Voc → URAMState K → Prop),
    ∀ M : ℕ+,
      (∀ db σ_in, Database.ActiveDomainBounded M db → ParamSparseEncodes L M db σ_in →
        ∃ σ₀ t_p, URAMExec ops A.preproc σ_in σ₀ t_p ∧
          t_p ≤ C_p * (db.size + 1) ∧ Inv M db σ₀) ∧
      (∀ db σ u, Database.ActiveDomainBounded M db → u.Bounded M → Inv M db σ →
        ∃ σ' t_u,
          URAMExec ops A.update
            (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
          t_u ≤ C_u ∧ Inv M (db.applyUpdate u) σ') ∧
      (∀ db σ, Database.ActiveDomainBounded M db → Inv M db σ →
        ∃ σ_e t_i outs,
          URAMExec ops A.enumInit σ σ_e t_i ∧ t_i ≤ C_d ∧
          EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg C_d σ_e outs ∧
          outs.Nodup ∧ ∀ p, p ∈ outs ↔ p ∈ Q.ansEnum db) ∧
      (∀ db σ σ' t, Database.ActiveDomainBounded M db → Inv M db σ →
        (URAMExec ops A.enumInit σ σ' t ∨ URAMExec ops A.enumNext σ σ' t) → Inv M db σ')

/-- Uniform bounded maintainability implies parameterized bounded maintainability (simply clear
`nReg 0` in one step before running `A.preproc`). -/
public theorem CQUniformBoundedMaintainable.toParamBounded {K R C : Type*} [CommSemiring K]
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {ops : URAMOps K} {L : VocLayout Voc}
    {maxRelAr : ℕ} {hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr} {Q : CQ arity C Voc}
    (h : CQUniformBoundedMaintainable ops L maxRelAr hmax Q) :
    CQParamBoundedMaintainable ops L maxRelAr hmax Q := by
  rcases h with ⟨A, C_p, C_u, C_d, Inv, hM⟩
  refine ⟨{ A with
    preproc := .seq (.instr (.nConst 0 0)) A.preproc
    preproc_valid := ⟨trivial, A.preproc_valid⟩ }, C_p + 1, C_u, C_d, fun _ => Inv, fun M => ?_⟩
  rcases hM M with ⟨hp, hu, he, hpres⟩
  refine ⟨fun db σ_in hB ⟨_, hr0, hEnc⟩ => ?_, hu, he, hpres⟩
  let σ1 := (URAMInstr.nConst 0 0).step ops σ_in
  have hσ1_eq : σ1 = { σ_in with nReg := fun _ => 0 } := by
    cases σ_in
    simp only [σ1, URAMInstr.step_eq, URAMState.setNReg_eq]
    congr 1
    funext r
    by_cases hr : r = 0
    · subst hr; simp
    · rw [Function.update_of_ne hr]; exact hr0 r hr
  rw [← hσ1_eq] at hEnc
  rcases hp db σ1 hB hEnc with ⟨σ₀, t_p, hex, ht, hinv⟩
  exact ⟨σ₀, 1 + t_p, .seq (.instr _ _) hex, by nlinarith, hinv⟩

/-- Unbounded maintainability implies parameterized bounded maintainability. -/
public theorem CQMaintainable.toParamBounded {K R C : Type*} [CommSemiring K]
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {ops : URAMOps K} {L : VocLayout Voc}
    {maxRelAr : ℕ} {hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr} {Q : CQ arity C Voc}
    (h : CQMaintainable ops L maxRelAr hmax Q) :
    CQParamBoundedMaintainable ops L maxRelAr hmax Q :=
  h.toUniformBounded.toParamBounded

/-! ## 3. Zero-Sum-Free Semiring to Boolean Maintenance Reduction -/

/-- Reverse lockstep `URAMExec` simulation under `RelZSF`: any terminating Boolean execution lifts
back to a terminating `K`-execution in the exact same number of steps. -/
public theorem RelZSF.exec_rev {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) (ops : URAMOps K) (hextra : ops.extraBin = [])
    {s : URAMStmt} {σB σB' : URAMState BoolSemiring} {t : ℕ}
    (hex : URAMExec (URAMOps.standard BoolSemiring) s σB σB' t) (hval : s.Valid ops)
    {σK : URAMState K} (hrel : RelZSF σB σK) :
    ∃ σK', URAMExec ops s σK σK' t ∧ RelZSF σB' σK' := by
  induction hex generalizing σK with
  | skip => exact ⟨σK, .skip _, hrel⟩
  | instr i _ =>
    exact ⟨i.step ops σK, .instr _ _, (RelZSF.step hzsf ops hextra hval hrel).2⟩
  | seq _ _ ih1 ih2 =>
    rcases ih1 hval.1 hrel with ⟨σK₁, hex1, hrel1⟩
    rcases ih2 hval.2 hrel1 with ⟨σK₂, hex2, hrel2⟩
    exact ⟨σK₂, .seq hex1 hex2, hrel2⟩
  | ifnz_true hnz _ ih =>
    rcases ih hval.1 hrel with ⟨σK', hex', hrel'⟩
    exact ⟨σK', .ifnz_true (by rw [← hrel.1]; exact hnz) hex', hrel'⟩
  | ifnz_false hz _ ih =>
    rcases ih hval.2 hrel with ⟨σK', hex', hrel'⟩
    exact ⟨σK', .ifnz_false (by rw [← hrel.1]; exact hz) hex', hrel'⟩
  | while_false hz =>
    exact ⟨σK, .while_false (by rw [← hrel.1]; exact hz), hrel⟩
  | while_true hnz _ _ ih1 ih2 =>
    rcases ih1 hval hrel with ⟨σK₁, hex1, hrel1⟩
    rcases ih2 hval hrel1 with ⟨σK₂, hex2, hrel2⟩
    exact ⟨σK₂, .while_true (by rw [← hrel.1]; exact hnz) hex1 hex2, hrel2⟩

/-- Pointwise prime-subsemiring simulation relation between a Boolean database `dbB` and a
`K`-database `dbK`: identical constants, and every `dbK` tuple annotation is a natural number
cast `(n : K)` that is nonzero iff `dbB` has `1`. -/
@[expose] public def DbRelZSF {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (dbB : Database BoolSemiring Voc) (dbK : Database K Voc) : Prop :=
  (∀ c hc, dbK.constVal c hc = dbB.constVal c hc) ∧
  ∀ (r : R) (hr : r ∈ Voc.rels) (d : Fin (arity r) → ℕ+),
    ∃ n : ℕ, dbK.relVal r hr d = (n : K) ∧ (dbB.relVal r hr d = 1 ↔ n ≠ 0)

private def liftUpdateBool {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} :
    Database.Update BoolSemiring Voc → Database.Update K Voc
  | .insert r hr t k => .insert r hr t (BoolSemiring.toSemiring K k)
  | .delete r hr t => .delete r hr t

private theorem DbRelZSF.liftBool {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (dbB : Database BoolSemiring Voc) :
    DbRelZSF dbB (dbB.liftBool K) := by
  refine ⟨fun _ _ => rfl, fun r hr d => ?_⟩
  rw [Database.liftBool_apply]
  rcases BoolSemiring.eq_zero_or_eq_one (dbB.relVal r hr d) with h | h
  · exact ⟨0, by simp [h, BoolSemiring.toSemiring_eq], by simp [h]⟩
  · exact ⟨1, by simp [h, BoolSemiring.toSemiring_eq], by simp [h]⟩

private theorem DbRelZSF.applyUpdate {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {dbB : Database BoolSemiring Voc} {dbK : Database K Voc}
    (hdb : DbRelZSF dbB dbK) (u : Database.Update BoolSemiring Voc) :
    DbRelZSF (dbB.applyUpdate u) (dbK.applyUpdate (liftUpdateBool u)) := by
  cases u with
  | insert r₀ hr₀ t₀ kB =>
    refine ⟨hdb.1, fun r hr d => ?_⟩
    simp only [Database.applyUpdate_eq, liftUpdateBool]
    by_cases hrr : r = r₀
    · subst hrr
      simp only [↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
      rcases hdb.2 r hr d with ⟨n, hK, hB⟩
      by_cases htd : t₀ = d
      · subst htd
        simp only [↓reduceIte]
        rcases BoolSemiring.eq_zero_or_eq_one kB with rfl | rfl
        · refine ⟨n, by simp [hK, BoolSemiring.toSemiring_eq], by simpa using hB⟩
        · refine ⟨n + 1, by simp [hK, BoolSemiring.toSemiring_eq], ?_⟩
          have h1 : dbB.relVal r hr t₀ + 1 = 1 := by
            rcases BoolSemiring.eq_zero_or_eq_one (dbB.relVal r hr t₀) with h | h <;> simp [h]; rfl
          simp [h1]
      · simp only [htd, ↓reduceIte, add_zero]
        exact ⟨n, hK, hB⟩
    · simp only [hrr, ↓reduceDIte]
      exact hdb.2 r hr d
  | delete r₀ hr₀ t₀ =>
    refine ⟨hdb.1, fun r hr d => ?_⟩
    simp only [Database.applyUpdate_eq, liftUpdateBool]
    by_cases hrr : r = r₀
    · subst hrr
      simp only [↓reduceDIte, Finsupp.erase_apply]
      by_cases hdt : d = t₀
      · subst hdt
        simp only [↓reduceIte]
        exact ⟨0, by simp, by simp⟩
      · simp only [hdt, ↓reduceIte]
        exact hdb.2 r hr d
    · simp only [hrr, ↓reduceDIte]
      exact hdb.2 r hr d

private theorem DbRelZSF.activeDomainBounded_iff {K R C : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {dbB : Database BoolSemiring Voc} {dbK : Database K Voc}
    (hdb : DbRelZSF dbB dbK) (M : ℕ+) :
    Database.ActiveDomainBounded M dbB ↔ Database.ActiveDomainBounded M dbK := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  have hne_iff : ∀ r hr d, dbB.relVal r hr d ≠ 0 ↔ dbK.relVal r hr d ≠ 0 := fun r hr d => by
    rcases hdb.2 r hr d with ⟨n, hK, hB⟩
    rw [hK]
    constructor
    · intro hb
      rcases BoolSemiring.eq_zero_or_eq_one (dbB.relVal r hr d) with h | h
      · exact absurd h hb
      · exact hnat n (hB.mp h)
    · intro hk
      have hn : n ≠ 0 := fun h0 => hk (by simp [h0])
      rw [hB.mpr hn]; exact one_ne_zero
  exact ⟨fun h r hr d hd => h r hr d ((hne_iff r hr d).mpr hd),
    fun h r hr d hd => h r hr d ((hne_iff r hr d).mp hd)⟩

private theorem DbRelZSF.fo_eval {K R C : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {dbB : Database BoolSemiring Voc} {dbK : Database K Voc}
    (hdb : DbRelZSF dbB dbK) (φ : FOFormula arity C) (ν : Var → ℕ+) :
    ∃ n : ℕ, φ.eval dbK ν = (n : K) ∧ (φ.eval dbB ν = 1 ↔ n ≠ 0) := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  induction φ generalizing ν with
  | rel r args =>
    simp only [FOFormula.eval_rel]
    by_cases hr : r ∈ Voc.rels
    · simp only [hr, ↓reduceDIte]; exact hdb.2 r hr (ν ∘ args)
    · simp only [hr, ↓reduceDIte]; exact ⟨0, by simp, by simp⟩
  | le x c =>
    simp only [FOFormula.eval_le]
    by_cases hc : c ∈ Voc.consts
    · simp only [hc, ↓reduceDIte, hdb.1 c hc]
      by_cases hle : ν x ≤ dbB.constVal c hc
      · simp only [hle, ↓reduceIte]; exact ⟨1, by simp, by simp⟩
      · simp only [hle, ↓reduceIte]; exact ⟨0, by simp, by simp⟩
    · simp only [hc, ↓reduceDIte]; exact ⟨0, by simp, by simp⟩
  | and φ₁ φ₂ ih1 ih2 =>
    rcases ih1 ν with ⟨n₁, hK1, hB1⟩
    rcases ih2 ν with ⟨n₂, hK2, hB2⟩
    refine ⟨n₁ * n₂, by simp [hK1, hK2], ?_⟩
    simp only [FOFormula.eval_and,
      Nat.mul_ne_zero_iff]
    constructor
    · intro h1
      rcases BoolSemiring.eq_zero_or_eq_one (φ₁.eval dbB ν) with ha | ha
      · rw [ha, zero_mul] at h1; exact absurd h1 zero_ne_one
      · rcases BoolSemiring.eq_zero_or_eq_one (φ₂.eval dbB ν) with hb | hb
        · rw [hb, mul_zero] at h1; exact absurd h1 zero_ne_one
        · exact ⟨hB1.mp ha, hB2.mp hb⟩
    · rintro ⟨h1, h2⟩
      rw [hB1.mpr h1, hB2.mpr h2, mul_one]
  | or φ₁ φ₂ ih1 ih2 =>
    rcases ih1 ν with ⟨n₁, hK1, hB1⟩
    rcases ih2 ν with ⟨n₂, hK2, hB2⟩
    refine ⟨n₁ + n₂, by simp [hK1, hK2], ?_⟩
    simp only [FOFormula.eval_or]
    constructor
    · intro h1
      rcases BoolSemiring.eq_zero_or_eq_one (φ₁.eval dbB ν) with ha | ha
      · rw [ha, zero_add] at h1; have := hB2.mp h1; omega
      · have := hB1.mp ha; omega
    · intro hne
      by_cases h1 : n₁ = 0
      · have h2 : n₂ ≠ 0 := by omega
        rw [hB2.mpr h2]
        rcases BoolSemiring.eq_zero_or_eq_one (φ₁.eval dbB ν) with ha | ha <;> simp [ha]; rfl
      · rw [hB1.mpr h1]
        rcases BoolSemiring.eq_zero_or_eq_one (φ₂.eval dbB ν) with hb | hb <;> simp [hb]; rfl
  | ex y φ ih =>
    simp only [
      FOFormula.eval_ex]
    split_ifs with hy
    · choose fn hKfn hBfn using fun d => ih (Function.update ν y d)
      have hsupp : Function.support (fun d => φ.eval dbK (Function.update ν y d)) =
          Function.support (fun d => φ.eval dbB (Function.update ν y d)) := by
        ext d
        simp only [Function.mem_support, hKfn d]
        constructor
        · intro hk
          have hn : fn d ≠ 0 := fun h0 => hk (by simp [h0])
          rw [(hBfn d).mpr hn]; exact one_ne_zero
        · intro hb
          rcases BoolSemiring.eq_zero_or_eq_one (φ.eval dbB (Function.update ν y d)) with h | h
          · exact absurd h hb
          · exact hnat (fn d) ((hBfn d).mp h)
      by_cases hfin : (Function.support (fun d => φ.eval dbK (Function.update ν y d))).Finite
      · have hfinB : (Function.support (fun d => φ.eval dbB (Function.update ν y d))).Finite :=
          hsupp ▸ hfin
        let S := hfin.toFinset
        have hSeq : hfinB.toFinset = S := by ext d; simp [S, hsupp]
        refine ⟨S.sum fn, ?_, ?_⟩
        · rw [finsum_eq_sum _ hfin, Nat.cast_sum]
          exact Finset.sum_congr rfl fun d _ => hKfn d
        · rw [finsum_eq_sum _ hfinB, hSeq]
          have hsumB : ∀ s : Finset ℕ+,
              s.sum (fun d => φ.eval dbB (Function.update ν y d)) = 1 ↔
                ∃ d ∈ s, φ.eval dbB (Function.update ν y d) = 1 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha]
              rcases BoolSemiring.eq_zero_or_eq_one (φ.eval dbB (Function.update ν y a)) with
                h0 | h1
              · rw [h0, zero_add, ihs]
                constructor
                · rintro ⟨d, hd, h⟩; exact ⟨d, Finset.mem_insert_of_mem hd, h⟩
                · rintro ⟨d, hd, h⟩
                  rcases Finset.mem_insert.mp hd with rfl | hds
                  · rw [h0] at h; exact absurd h zero_ne_one
                  · exact ⟨d, hds, h⟩
              · rw [h1]
                have hone : (1 : BoolSemiring) +
                    s.sum (fun d => φ.eval dbB (Function.update ν y d)) = 1 := by
                  rcases BoolSemiring.eq_zero_or_eq_one
                      (s.sum (fun d => φ.eval dbB (Function.update ν y d))) with h | h <;>
                    simp [h]; rfl
                rw [hone]
                exact ⟨fun _ => ⟨a, Finset.mem_insert_self _ _, h1⟩, fun _ => rfl⟩
          have hsumNat : S.sum fn ≠ 0 ↔ ∃ d ∈ S, fn d ≠ 0 := by
            rw [ne_eq, Finset.sum_eq_zero_iff]; push Not; exact Iff.rfl
          rw [hsumB S, hsumNat]
          exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, (hBfn d).mp h⟩,
            fun ⟨d, hd, h⟩ => ⟨d, hd, (hBfn d).mpr h⟩⟩
      · have hinfB : ¬ (Function.support (fun d => φ.eval dbB (Function.update ν y d))).Finite :=
          fun h => hfin (hsupp ▸ h)
        refine ⟨0, by rw [finsum_of_infinite_support hfin]; simp,
          by rw [finsum_of_infinite_support hinfB]; simp⟩
    · exact ih ν

private theorem DbRelZSF.cq_evalHead_iff {K R C : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {dbB : Database BoolSemiring Voc} {dbK : Database K Voc}
    (hdb : DbRelZSF dbB dbK) (Q : CQ arity C Voc) (d : Fin (arity Q.head) → ℕ+) :
    Q.toFOQuery.evalHead dbK d ≠ 0 ↔ Q.toFOQuery.evalHead dbB d = 1 := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  have hK : Q.toFOQuery.evalHead dbK d =
      if TupleMatchesVars d Q.headVars then
        Q.bodyFormula.eval dbK (valuationOfTuple Q.headVars d)
      else 0 := FOQuery.evalHead_apply Q.toFOQuery dbK d
  have hB : Q.toFOQuery.evalHead dbB d =
      if TupleMatchesVars d Q.headVars then
        Q.bodyFormula.eval dbB (valuationOfTuple Q.headVars d)
      else 0 := FOQuery.evalHead_apply Q.toFOQuery dbB d
  rw [hK, hB]
  by_cases hm : TupleMatchesVars d Q.headVars
  · rw [ite_eq_left hm, ite_eq_left hm]
    rcases hdb.fo_eval hzsf Q.bodyFormula (valuationOfTuple Q.headVars d) with ⟨n, hKn, hBn⟩
    rw [hKn, hBn]
    exact ⟨fun hk hn => hk (by simp [hn]), fun hn => hnat n hn⟩
  · rw [ite_eq_right hm, ite_eq_right hm]; simp

private theorem RelZSF.loadDbUpdate_rel {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (updKindReg updRelReg : ℕ) (updArgRegs : Fin maxRelAr → ℕ) (updKReg : ℕ)
    (u : Database.Update BoolSemiring Voc)
    {σB : URAMState BoolSemiring} {σK : URAMState K} (hrel : RelZSF σB σK) :
    RelZSF
      (loadDbUpdate L hmax updKindReg updRelReg updArgRegs updKReg u σB)
      (loadDbUpdate L hmax updKindReg updRelReg updArgRegs updKReg (liftUpdateBool u) σK) := by
  rcases hrel with ⟨hnR, hnM, hkR, hkM⟩
  cases u with
  | insert r hr t kB =>
    refine ⟨?_, hnM, fun reg => ?_, hkM⟩
    · funext reg
      unfold liftUpdateBool; rw [loadDbUpdate_eq, loadDbUpdate_eq]
      dsimp only [URAMState.setNReg_eq, URAMState.setKReg_eq]
      by_cases h1 : reg = updRelReg
      · subst h1; simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        by_cases h2 : reg = updKindReg
        · subst h2; simp
        · rw [Function.update_of_ne h2, Function.update_of_ne h2]
          split_ifs
          · rfl
          · exact congrFun hnR reg
    · unfold liftUpdateBool; rw [loadDbUpdate_eq, loadDbUpdate_eq]
      dsimp only [URAMState.setNReg_eq, URAMState.setKReg_eq]
      by_cases hk : reg = updKReg
      · subst hk
        simp only [Function.update_self]
        rcases BoolSemiring.eq_zero_or_eq_one kB with rfl | rfl
        · exact ⟨0, by simp [BoolSemiring.toSemiring_eq], by simp⟩
        · exact ⟨1, by simp [BoolSemiring.toSemiring_eq], by simp⟩
      · simp only [Function.update_of_ne hk]
        exact hkR reg
  | delete r hr t =>
    refine ⟨?_, hnM, fun reg => ?_, hkM⟩
    · funext reg
      unfold liftUpdateBool; rw [loadDbUpdate_eq, loadDbUpdate_eq]
      dsimp only [URAMState.setNReg_eq, URAMState.setKReg_eq]
      by_cases h1 : reg = updRelReg
      · subst h1; simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        by_cases h2 : reg = updKindReg
        · subst h2; simp
        · rw [Function.update_of_ne h2, Function.update_of_ne h2]
          split_ifs
          · rfl
          · exact congrFun hnR reg
    · unfold liftUpdateBool; rw [loadDbUpdate_eq, loadDbUpdate_eq]
      dsimp only [URAMState.setNReg_eq, URAMState.setKReg_eq]
      by_cases hk : reg = updKReg
      · subst hk; simp only [Function.update_self]; exact ⟨0, by simp, by simp⟩
      · simp only [Function.update_of_ne hk]; exact hkR reg

private theorem liftBool_encodes_of_encodes {K R C : Type*} [CommSemiring K] [Nontrivial K]
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (dbB : Database BoolSemiring Voc) (σB : URAMState BoolSemiring)
    (hEncB : (Database.sparseEncoding L).Encodes dbB σB) :
    let σK : URAMState K :=
      { nReg := σB.nReg
        kReg := fun r => BoolSemiring.toSemiring K (σB.kReg r)
        nMem := σB.nMem
        kMem := fun b a => BoolSemiring.toSemiring K (σB.kMem b a) }
    RelZSF σB σK ∧ (Database.sparseEncoding L).Encodes (dbB.liftBool K) σK := by
  intro σK
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  rcases hEncB with ⟨hnR, hkR, hhi, hconsts, hrels⟩
  refine ⟨⟨rfl, rfl, fun r => ?_, fun b a => ?_⟩,
    hnR, fun r => by simp [σK, hkR r, BoolSemiring.toSemiring_eq],
    fun b hb a => ⟨(hhi b hb a).1, by simp [σK, (hhi b hb a).2, BoolSemiring.toSemiring_eq]⟩,
    hconsts, fun ri => ?_⟩
  · rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r) with h | h
    · exact ⟨0, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
    · exact ⟨1, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
  · rcases BoolSemiring.eq_zero_or_eq_one (σB.kMem b a) with h | h
    · exact ⟨0, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
    · exact ⟨1, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
  · rcases hrels ri with ⟨ts, hnd, hmem, hlen, hcell⟩
    let hr : L.rels[ri] ∈ Voc.rels := (L.rels_mem _).mp (List.getElem_mem ri.isLt)
    refine ⟨ts, hnd, fun d => ?_, hlen, fun t => ⟨?_, (hcell t).2⟩⟩
    · rw [Database.liftBool_apply, hmem]
      generalize dbB.relVal L.rels[ri] hr d = x
      rcases BoolSemiring.eq_zero_or_eq_one x with rfl | rfl
      · simp [BoolSemiring.toSemiring_eq]
      · simp [BoolSemiring.toSemiring_eq, h10]
    · change BoolSemiring.toSemiring K (σB.kMem (10 + ri.val) t.val) =
        BoolSemiring.toSemiring K (dbB.relVal L.rels[ri] hr ts[t])
      rw [(hcell t).1]

private theorem liftBool_size_eq {K R C : Type*} [CommSemiring K] [Nontrivial K]
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (dbB : Database BoolSemiring Voc) :
    (dbB.liftBool K).size = dbB.size := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  rw [Database.size_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  ext d
  simp only [Finsupp.mem_support_iff, Database.liftBool_apply]
  generalize dbB.relVal r.1 r.2 d = x
  rcases BoolSemiring.eq_zero_or_eq_one x with rfl | rfl
  · simp [BoolSemiring.toSemiring_eq]
  · simp [BoolSemiring.toSemiring_eq, h10]

private def URAMDynAlg.toBool {K : Type} [CommSemiring K] {k maxRelAr : ℕ}
    (ops : URAMOps K) (hextra : ops.extraBin = []) (A : URAMDynAlg ops k maxRelAr) :
    URAMDynAlg (URAMOps.standard BoolSemiring) k maxRelAr where
  preproc := A.preproc
  update := A.update
  enumInit := A.enumInit
  enumNext := A.enumNext
  preproc_valid := URAMStmt.valid_to_bool ops hextra A.preproc_valid
  update_valid := URAMStmt.valid_to_bool ops hextra A.update_valid
  enumInit_valid := URAMStmt.valid_to_bool ops hextra A.enumInit_valid
  enumNext_valid := URAMStmt.valid_to_bool ops hextra A.enumNext_valid
  updKindReg := A.updKindReg
  updRelReg := A.updRelReg
  updArgRegs := A.updArgRegs
  updKReg := A.updKReg
  doneReg := A.doneReg
  outRegs := A.outRegs
  outKReg := A.outKReg

/-- **Proposition (`prop:maintenance-of-bool-using-zsf-semiring`, parameterized bounded form)**:
Let `K` be any nontrivial commutative semiring with a zero-sum-free prime subsemiring and
`ops.extraBin = []`. If `Q` is `CQParamBoundedMaintainable` over `(K, ops)`, then `Q` is
`CQParamBoundedMaintainable` over `(BoolSemiring, URAMOps.standard BoolSemiring)`. -/
public theorem prop_maintenance_of_bool_using_zsf_semiring
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc)
    (hK : CQParamBoundedMaintainable ops L maxRelAr hmax Q) :
    CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q := by
  rcases hK with ⟨A, C_p, C_u, C_d, Inv, hM⟩
  let AB := A.toBool ops hextra
  let InvB : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop := fun M dbB σB =>
    ∃ (dbK : Database K Voc) (σK : URAMState K),
      DbRelZSF dbB dbK ∧ RelZSF σB σK ∧ Inv M dbK σK
  refine ⟨AB, C_p, C_u, C_d, InvB, fun M => ?_⟩
  rcases hM M with ⟨hp, hu, he, hpres⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Preprocessing
    intro dbB σB hB ⟨h0, hnz, hEncB⟩
    rcases liftBool_encodes_of_encodes (K := K) L dbB { σB with nReg := fun _ => 0 } hEncB with
      ⟨hrel0, hEncK0⟩
    let σK : URAMState K :=
      { nReg := σB.nReg
        kReg := fun r => BoolSemiring.toSemiring K (σB.kReg r)
        nMem := σB.nMem
        kMem := fun b a => BoolSemiring.toSemiring K (σB.kMem b a) }
    have hrel : RelZSF σB σK := ⟨rfl, rfl, hrel0.2.2.1, hrel0.2.2.2⟩
    have hParamK : ParamSparseEncodes L M (dbB.liftBool K) σK := ⟨h0, hnz, hEncK0⟩
    have hdb : DbRelZSF dbB (dbB.liftBool K) := DbRelZSF.liftBool dbB
    have hBK : Database.ActiveDomainBounded M (dbB.liftBool K) :=
      (hdb.activeDomainBounded_iff hzsf M).mp hB
    rcases hp (dbB.liftBool K) σK hBK hParamK with ⟨σK₀, t_p, hexK, htp, hinvK⟩
    rcases RelZSF.exec hzsf ops hextra hexK A.preproc_valid hrel with ⟨σB₀, hexB, hrel₀⟩
    rw [liftBool_size_eq] at htp
    exact ⟨σB₀, t_p, hexB, htp, dbB.liftBool K, σK₀, hdb, hrel₀, hinvK⟩
  · -- Update
    intro dbB σB uB hB hBu ⟨dbK, σK, hdb, hrel, hinvK⟩
    have hBK : Database.ActiveDomainBounded M dbK := (hdb.activeDomainBounded_iff hzsf M).mp hB
    have hBuK : (liftUpdateBool (K := K) uB).Bounded M := by cases uB <;> exact hBu
    rcases hu dbK σK (liftUpdateBool uB) hBK hBuK hinvK with ⟨σK', t_u, hexK, htu, hinvK'⟩
    have hrel_u := RelZSF.loadDbUpdate_rel L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg
      uB hrel
    rcases RelZSF.exec hzsf ops hextra hexK A.update_valid hrel_u with ⟨σB', hexB, hrel'⟩
    exact ⟨σB', t_u, hexB, htu, dbK.applyUpdate (liftUpdateBool uB), σK',
      hdb.applyUpdate uB, hrel', hinvK'⟩
  · -- Enumeration
    intro dbB σB hB ⟨dbK, σK, hdb, hrel, hinvK⟩
    have hBK : Database.ActiveDomainBounded M dbK := (hdb.activeDomainBounded_iff hzsf M).mp hB
    rcases he dbK σK hBK hinvK with ⟨σK_e, t_i, outsK, hexK, hti, htrK, hndK, hiffK⟩
    rcases RelZSF.exec hzsf ops hextra hexK A.enumInit_valid hrel with ⟨σB_e, hexB, hrel_e⟩
    rcases RelZSF.enumTrace hzsf ops hextra A.enumNext_valid htrK hrel_e with
      ⟨outsB, hlenB, htrB, hidxB⟩
    have hndB : outsB.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hiK : i < outsK.length := hlenB ▸ hi
      have hjK : j < outsK.length := hlenB ▸ hj
      have h1_eq : outsK[i]'hiK = outsK[j]'hjK := by
        have hfst : (outsK[i]'hiK).1 = (outsK[j]'hjK).1 := by
          have hi' := (hidxB ⟨i, hiK⟩).1
          have hj' := (hidxB ⟨j, hjK⟩).1
          exact hi'.symm.trans ((congrArg Prod.fst heq).trans hj')
        have hmem_i := (hiffK (outsK[i]'hiK)).mp (List.getElem_mem hiK)
        have hmem_j := (hiffK (outsK[j]'hjK)).mp (List.getElem_mem hjK)
        exact Prod.ext hfst (by rw [← hmem_i.1, ← hmem_j.1, hfst])
      have hinj := List.nodup_iff_injective_getElem.mp hndK
      have hij : i = j := congrArg Fin.val (@hinj ⟨i, hiK⟩ ⟨j, hjK⟩ h1_eq)
      exact Fin.ext hij
    refine ⟨σB_e, t_i, outsB, hexB, hti, htrB, hndB, fun p => ?_⟩
    rcases p with ⟨d, b⟩
    simp only [CQ.ansEnum_eq]
    constructor
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      have hkK : k < outsK.length := hlenB ▸ hk
      have hfst : d = (outsK[k]'hkK).1 := by
        have := (hidxB ⟨k, hkK⟩).1
        rw [hget] at this; exact this
      have hsnd : b = 1 ↔ (outsK[k]'hkK).2 ≠ 0 := by
        have := (hidxB ⟨k, hkK⟩).2
        rw [hget] at this; exact this
      have hK_ans := (hiffK (outsK[k]'hkK)).mp (List.getElem_mem hkK)
      have hb1 : b = 1 := hsnd.mpr hK_ans.2
      rw [hb1]
      refine ⟨(hdb.cq_evalHead_iff hzsf Q d).mp ?_, one_ne_zero⟩
      rw [hfst, hK_ans.1]; exact hK_ans.2
    · rintro ⟨heval, hbne⟩
      rcases BoolSemiring.eq_zero_or_eq_one b with rfl | rfl
      · exact absurd rfl hbne
      · have hKne : Q.toFOQuery.evalHead dbK d ≠ 0 := (hdb.cq_evalHead_iff hzsf Q d).mpr heval
        have hmemK : (d, Q.toFOQuery.evalHead dbK d) ∈ outsK :=
          (hiffK _).mpr ⟨rfl, hKne⟩
        rcases List.getElem_of_mem hmemK with ⟨k, hkK, hgetK⟩
        have hkB : k < outsB.length := hlenB.symm ▸ hkK
        have hfst : (outsB[k]'hkB).1 = d :=
          (hidxB ⟨k, hkK⟩).1.trans (congrArg Prod.fst hgetK)
        have hsnd : (outsB[k]'hkB).2 = 1 :=
          (hidxB ⟨k, hkK⟩).2.mpr ((congrArg Prod.snd hgetK).symm ▸ hKne)
        have hp_eq : outsB[k]'hkB = (d, 1) := Prod.ext hfst hsnd
        rw [← hp_eq]
        exact List.getElem_mem hkB
  · -- Interleaved enumeration preserves `InvB` via `RelZSF.exec_rev`
    intro dbB σB σB' t hB ⟨dbK, σK, hdb, hrel, hinvK⟩ hex
    have hBK : Database.ActiveDomainBounded M dbK := (hdb.activeDomainBounded_iff hzsf M).mp hB
    rcases hex with hexI | hexN
    · rcases RelZSF.exec_rev hzsf ops hextra hexI A.enumInit_valid hrel with ⟨σK', hexK', hrel'⟩
      exact ⟨dbK, σK', hdb, hrel', hpres dbK σK σK' t hBK hinvK (Or.inl hexK')⟩
    · rcases RelZSF.exec_rev hzsf ops hextra hexN A.enumNext_valid hrel with ⟨σK', hexK', hrel'⟩
      exact ⟨dbK, σK', hdb, hrel', hpres dbK σK σK' t hBK hinvK (Or.inr hexK')⟩

/-- **Proposition (`prop:maintenance-of-bool-using-zsf-semiring`, unbounded form)**:
If `DynEval(Q, Voc, K) ∈ Maintainable` over a nontrivial commutative semiring `K` whose prime
subsemiring is zero-sum-free (`ops.extraBin = []`), then `DynEval(Q, Voc, 𝔹) ∈ Maintainable`. -/
public theorem prop_maintenance_of_bool_using_zsf_semiring_unbounded
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc)
    (hK : CQMaintainable ops L maxRelAr hmax Q) :
    CQMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q := by
  rcases hK with ⟨A, C_p, C_u, C_d, Inv, hp, hu, he, hpres⟩
  let AB := A.toBool ops hextra
  let InvB : Database BoolSemiring Voc → URAMState BoolSemiring → Prop := fun dbB σB =>
    ∃ (dbK : Database K Voc) (σK : URAMState K),
      DbRelZSF dbB dbK ∧ RelZSF σB σK ∧ Inv dbK σK
  refine ⟨AB, C_p, C_u, C_d, InvB, ?_, ?_, ?_, ?_⟩
  · intro dbB σB _ hEncB
    rcases liftBool_encodes_of_encodes (K := K) L dbB σB hEncB with ⟨hrel, hEncK⟩
    rcases hp (dbB.liftBool K) _ trivial hEncK with ⟨σK₀, t_p, hexK, htp, hinvK⟩
    rcases RelZSF.exec hzsf ops hextra hexK A.preproc_valid hrel with ⟨σB₀, hexB, hrel₀⟩
    rw [liftBool_size_eq] at htp
    exact ⟨σB₀, t_p, hexB, htp, dbB.liftBool K, σK₀, DbRelZSF.liftBool dbB, hrel₀, hinvK⟩
  · intro dbB σB uB _ _ ⟨dbK, σK, hdb, hrel, hinvK⟩
    rcases hu dbK σK (liftUpdateBool uB) trivial trivial hinvK with ⟨σK', t_u, hexK, htu, hinvK'⟩
    have hrel_u := RelZSF.loadDbUpdate_rel L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg
      uB hrel
    rcases RelZSF.exec hzsf ops hextra hexK A.update_valid hrel_u with ⟨σB', hexB, hrel'⟩
    exact ⟨σB', t_u, hexB, htu, dbK.applyUpdate (liftUpdateBool uB), σK',
      hdb.applyUpdate uB, hrel', hinvK'⟩
  · intro dbB σB _ ⟨dbK, σK, hdb, hrel, hinvK⟩
    rcases he dbK σK trivial hinvK with ⟨σK_e, t_i, outsK, hexK, hti, htrK, hndK, hiffK⟩
    rcases RelZSF.exec hzsf ops hextra hexK A.enumInit_valid hrel with ⟨σB_e, hexB, hrel_e⟩
    rcases RelZSF.enumTrace hzsf ops hextra A.enumNext_valid htrK hrel_e with
      ⟨outsB, hlenB, htrB, hidxB⟩
    have hndB : outsB.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hiK : i < outsK.length := hlenB ▸ hi
      have hjK : j < outsK.length := hlenB ▸ hj
      have h1_eq : outsK[i]'hiK = outsK[j]'hjK := by
        have hfst : (outsK[i]'hiK).1 = (outsK[j]'hjK).1 := by
          have hi' := (hidxB ⟨i, hiK⟩).1
          have hj' := (hidxB ⟨j, hjK⟩).1
          exact hi'.symm.trans ((congrArg Prod.fst heq).trans hj')
        have hmem_i := (hiffK (outsK[i]'hiK)).mp (List.getElem_mem hiK)
        have hmem_j := (hiffK (outsK[j]'hjK)).mp (List.getElem_mem hjK)
        exact Prod.ext hfst (by rw [← hmem_i.1, ← hmem_j.1, hfst])
      have hinj := List.nodup_iff_injective_getElem.mp hndK
      have hij : i = j := congrArg Fin.val (@hinj ⟨i, hiK⟩ ⟨j, hjK⟩ h1_eq)
      exact Fin.ext hij
    refine ⟨σB_e, t_i, outsB, hexB, hti, htrB, hndB, fun p => ?_⟩
    rcases p with ⟨d, b⟩
    simp only [CQ.ansEnum_eq]
    constructor
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      have hkK : k < outsK.length := hlenB ▸ hk
      have hfst : d = (outsK[k]'hkK).1 := by
        have := (hidxB ⟨k, hkK⟩).1; rw [hget] at this; exact this
      have hsnd : b = 1 ↔ (outsK[k]'hkK).2 ≠ 0 := by
        have := (hidxB ⟨k, hkK⟩).2; rw [hget] at this; exact this
      have hK_ans := (hiffK (outsK[k]'hkK)).mp (List.getElem_mem hkK)
      have hb1 : b = 1 := hsnd.mpr hK_ans.2
      rw [hb1]
      refine ⟨(hdb.cq_evalHead_iff hzsf Q d).mp ?_, one_ne_zero⟩
      rw [hfst, hK_ans.1]; exact hK_ans.2
    · rintro ⟨heval, hbne⟩
      rcases BoolSemiring.eq_zero_or_eq_one b with rfl | rfl
      · exact absurd rfl hbne
      · have hKne : Q.toFOQuery.evalHead dbK d ≠ 0 := (hdb.cq_evalHead_iff hzsf Q d).mpr heval
        have hmemK : (d, Q.toFOQuery.evalHead dbK d) ∈ outsK := (hiffK _).mpr ⟨rfl, hKne⟩
        rcases List.getElem_of_mem hmemK with ⟨k, hkK, hgetK⟩
        have hkB : k < outsB.length := hlenB.symm ▸ hkK
        have hfst : (outsB[k]'hkB).1 = d :=
          (hidxB ⟨k, hkK⟩).1.trans (congrArg Prod.fst hgetK)
        have hsnd : (outsB[k]'hkB).2 = 1 :=
          (hidxB ⟨k, hkK⟩).2.mpr ((congrArg Prod.snd hgetK).symm ▸ hKne)
        have hp_eq : outsB[k]'hkB = (d, 1) := Prod.ext hfst hsnd
        rw [← hp_eq]
        exact List.getElem_mem hkB
  · intro dbB σB σB' t _ ⟨dbK, σK, hdb, hrel, hinvK⟩ hex
    rcases hex with hexI | hexN
    · rcases RelZSF.exec_rev hzsf ops hextra hexI A.enumInit_valid hrel with ⟨σK', hexK', hrel'⟩
      exact ⟨dbK, σK', hdb, hrel', hpres dbK σK σK' t trivial hinvK (Or.inl hexK')⟩
    · rcases RelZSF.exec_rev hzsf ops hextra hexN A.enumNext_valid hrel with ⟨σK', hexK', hrel'⟩
      exact ⟨dbK, σK', hdb, hrel', hpres dbK σK σK' t trivial hinvK (Or.inr hexK')⟩

/-! ## 4. Constant-Disjoint Inequality-to-Relational Maintenance Reduction -/

/-- Set bank `1` constants from the runtime parameter `M` already stored in `nReg 0`: every
covered constant is assigned `M` (`nReg 0`), every other constant is assigned `1`, and scratch
registers `nReg 1..2` are cleared back to `0` while keeping `nReg 0 = M` intact. -/
@[expose] public noncomputable def setConstsParamProg {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (isCovConst : ConstSym C → Bool) : URAMStmt :=
  URAMStmt.seqList (
    (List.finRange L.consts.length).map (fun ci =>
      if isCovConst L.consts[ci] then
        URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
      else
        URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
          .instr (.nStore 1 1 2)]) ++
    [.instr (.nConst 1 0), .instr (.nConst 2 0)]
  )

private theorem setConstsParamProg_valid {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc) (isCovConst : ConstSym C → Bool) :
    (setConstsParamProg L isCovConst).Valid ops := by
  apply URAMStmt.seqList_valid
  intro s hs
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨ci, _, rfl⟩ | rfl | rfl
  · split_ifs <;> repeat constructor
  · trivial
  · trivial

/-- **Proposition (`prop:ineq-maintain-implies-relational-maintain`, Appendix C)**:
Let `Q` be a constant-disjoint CQ with relational part `Qrel`. If `Q` is
`CQParamBoundedMaintainable` over `BoolSemiring`, then `Qrel` is `CQParamBoundedMaintainable`
over `BoolSemiring`. -/
public theorem prop_ineq_maintain_implies_relational_maintain
    {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) (hcd : Q.IsConstantDisjoint)
    (hQ : CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q) :
    CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Qrel := by
  classical
  let ops := URAMOps.standard BoolSemiring
  let isCovConst : ConstSym C → Bool := fun c =>
    decide (∃ x, CQAtom.le x c ∈ Q.atoms ∧ Q.IsCoveredVar x)
  have hcov_one_false : isCovConst ConstSym.one = false := by
    simp only [isCovConst, decide_eq_false_iff_not, not_exists, not_and]
    intro x hmem hcov
    exact absurd rfl (hcd.1 x ConstSym.one hmem hcov)
  have hrel_mem : ∀ a, a ∈ Qrel.atoms ↔ a ∈ Q.atoms ∧ a.isRel = true := fun a =>
    hrel.1.mem_iff.trans List.mem_filter
  have hexPos : ∀ i : Fin (arity Qrel.head), ∃ j : Fin (arity Q.head),
      Q.headVars j = Qrel.headVars i := fun i => by
    have hm : Qrel.headVars i ∈ Q.freeVars :=
      ((hrel.2 (Qrel.headVars i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).1
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let posOf : Fin (arity Qrel.head) → Fin (arity Q.head) := fun i => Classical.choose (hexPos i)
  have hposOf : ∀ i, Q.headVars (posOf i) = Qrel.headVars i := fun i =>
    Classical.choose_spec (hexPos i)
  let dbExt : ℕ+ → Database BoolSemiring Voc → Database BoolSemiring Voc := fun M db =>
    { relVal := db.relVal
      constVal := fun c _ => if isCovConst c then M else 1
      constVal_one := by rw [hcov_one_false]; simp }
  rcases hQ with ⟨A, C_p, C_u, C_d, Inv, hM⟩
  let A' : URAMDynAlg ops (arity Qrel.head) maxRelAr :=
    { preproc := .seq (setConstsParamProg L isCovConst) A.preproc
      update := A.update
      enumInit := A.enumInit
      enumNext := A.enumNext
      preproc_valid := ⟨setConstsParamProg_valid ops L isCovConst, A.preproc_valid⟩
      update_valid := A.update_valid
      enumInit_valid := A.enumInit_valid
      enumNext_valid := A.enumNext_valid
      updKindReg := A.updKindReg
      updRelReg := A.updRelReg
      updArgRegs := A.updArgRegs
      updKReg := A.updKReg
      doneReg := A.doneReg
      outRegs := fun i => A.outRegs (posOf i)
      outKReg := A.outKReg }
  let Inv' : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop := fun M db σ =>
    Inv M (dbExt M db) σ
  refine ⟨A', C_p + 3 * L.consts.length + 5, C_u, C_d, Inv', fun M => ?_⟩
  rcases hM M with ⟨hp, hu, he, hpres⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Preprocessing: overwrite bank 1 using `nReg 0 = M` and run `A.preproc`.
    intro db σ_in hB ⟨h0, hnz, hEnc⟩
    rcases hEnc with ⟨_, hkR0, hhi0, _, hrels0⟩
    have hsetC : ∀ (cs : List (Fin L.consts.length)) (s : URAMState BoolSemiring),
        s.nReg 0 = M.val → s.kMem = σ_in.kMem → s.kReg = σ_in.kReg →
        (∀ r ≥ 3, s.nReg r = 0) →
        (∀ b ≠ 1, s.nMem b = σ_in.nMem b) →
        ∃ s' t, URAMExec ops (URAMStmt.seqList (cs.map fun ci =>
            if isCovConst L.consts[ci] then
              URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
            else
              URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
                .instr (.nStore 1 1 2)])) s s' t ∧
          t ≤ 3 * cs.length + 1 ∧
          s'.nReg 0 = M.val ∧ s'.kMem = σ_in.kMem ∧ s'.kReg = σ_in.kReg ∧
          (∀ r ≥ 3, s'.nReg r = 0) ∧
          (∀ b ≠ 1, s'.nMem b = σ_in.nMem b) ∧
          (∀ ci ∈ cs, s'.nMem 1 ci.val = if isCovConst L.consts[ci] then M.val else 1) ∧
          (∀ a, (∀ ci ∈ cs, ci.val ≠ a) → s'.nMem 1 a = s.nMem 1 a) := by
      intro cs
      induction cs with
      | nil =>
        intro s hs0 hkm hkr hhi hnb
        exact ⟨s, 0, .skip _, by omega, hs0, hkm, hkr, hhi, hnb,
          fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
      | cons ci rest ih =>
        intro s hs0 hkm hkr hhi hnb
        have hstep : ∃ s1 t1, URAMExec ops (if isCovConst L.consts[ci] then
              URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
            else
              URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
                .instr (.nStore 1 1 2)]) s s1 t1 ∧
            t1 ≤ 3 ∧ s1.nReg 0 = M.val ∧ s1.kMem = σ_in.kMem ∧ s1.kReg = σ_in.kReg ∧
            (∀ r ≥ 3, s1.nReg r = 0) ∧
            (∀ b ≠ 1, s1.nMem b = σ_in.nMem b) ∧
            s1.nMem 1 ci.val = (if isCovConst L.consts[ci] then M.val else 1) ∧
            ∀ a, a ≠ ci.val → s1.nMem 1 a = s.nMem 1 a := by
          cases hc : isCovConst L.consts[ci] with
          | true =>
            simp only [↓reduceIte]
            let sa := (URAMInstr.nConst 1 ci.val).step ops s
            let sb := (URAMInstr.nStore 1 1 0).step ops sa
            refine ⟨sb, 2, .seq (.instr _ _) (.instr _ _), by omega,
              by simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hs0],
              hkm, hkr,
              fun r hr => by
                simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                  show r ≠ 1 by omega, hhi r hr],
              fun b hb => by
                simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hb,
                  hnb b hb],
              by simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hs0],
              fun a ha => by
                simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, ha]⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            let sa := (URAMInstr.nConst 1 ci.val).step ops s
            let sb := (URAMInstr.nConst 2 1).step ops sa
            let sc := (URAMInstr.nStore 1 1 2).step ops sb
            refine ⟨sc, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega,
              by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                hs0],
              hkm, hkr,
              fun r hr => by
                simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                  show r ≠ 1 by omega, show r ≠ 2 by omega, hhi r hr],
              fun b hb => by
                simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                  hb, hnb b hb],
              by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq],
              fun a ha => by
                simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                  ha]⟩
        rcases hstep with ⟨s1, t1, hex1, ht1, h01, hkm1, hkr1, hhi1, hnb1, hci1, hoth1⟩
        cases rest with
        | nil =>
          refine ⟨s1, t1, hex1, by simp; omega, h01, hkm1, hkr1, hhi1, hnb1,
            fun ci' hm => by simp only [List.mem_singleton] at hm; subst hm; exact hci1,
            fun a ha => hoth1 a (fun h => ha ci (List.mem_singleton_self _) h.symm)⟩
        | cons c2 cs' =>
          rcases ih s1 h01 hkm1 hkr1 hhi1 hnb1 with
            ⟨s2, t2, hex2, ht2, h02, hkm2, hkr2, hhi2, hnb2, hall2, hoth2⟩
          refine ⟨s2, t1 + t2, .seq hex1 hex2, by simp only [List.length_cons] at ht2 ⊢; omega,
            h02, hkm2, hkr2, hhi2, hnb2, fun ci' hm => ?_, fun a ha => ?_⟩
          · by_cases hcc : ci' = ci
            · subst hcc
              by_cases hin : ci' ∈ c2 :: cs'
              · exact hall2 ci' hin
              · rw [hoth2 ci'.val (fun c' hc' heq => hin (Fin.ext heq ▸ hc')), hci1]
            · exact hall2 ci' ((List.mem_cons.mp hm).resolve_left hcc)
          · rw [hoth2 a (fun c' hc' => ha c' (List.mem_cons_of_mem _ hc')),
              hoth1 a (fun h => ha ci List.mem_cons_self h.symm)]
    rcases hsetC (List.finRange L.consts.length) σ_in h0 rfl rfl
        (fun r hr => hnz r (by omega)) (fun _ _ => rfl) with
      ⟨σ1, t_c, hex_c, ht_c, h01, hkm1, hkr1, hhi1, hnb1, hconsts1, _⟩
    let σ2a := (URAMInstr.nConst 1 0).step ops σ1
    let σ2 := (URAMInstr.nConst 2 0).step ops σ2a
    have hclr : URAMExec ops (URAMStmt.seqList [.instr (.nConst 1 0), .instr (.nConst 2 0)])
        σ1 σ2 2 := .seq (.instr _ _) (.instr _ _)
    have hseq_append : ∀ {s₁ s₂ : List URAMStmt} {a b c : URAMState BoolSemiring} {t₁ t₂},
        URAMExec ops (URAMStmt.seqList s₁) a b t₁ →
        URAMExec ops (URAMStmt.seqList s₂) b c t₂ →
        URAMExec ops (URAMStmt.seqList (s₁ ++ s₂)) a c (t₁ + t₂) := by
      intro s₁
      induction s₁ with
      | nil => intro s₂ a b c t₁ t₂ h1 h2; cases h1; simpa using h2
      | cons x xs ih =>
        intro s₂ a b c t₁ t₂ h1 h2
        cases xs with
        | nil =>
          cases s₂ with
          | nil => cases h2; simpa using h1
          | cons y ys => exact .seq h1 h2
        | cons y ys =>
          cases h1 with
          | seq ha hb =>
            simpa [Nat.add_assoc] using URAMExec.seq ha (ih hb h2)
    have hex_set : URAMExec ops (setConstsParamProg L isCovConst) σ_in σ2 (t_c + 2) :=
      hseq_append hex_c hclr
    have hParam' : ParamSparseEncodes L M (dbExt M db) σ2 := by
      refine ⟨by simp [σ2, σ2a, URAMInstr.step_eq, URAMState.setNReg_eq, h01],
        fun r hr => ?_,
        fun _ => rfl,
        fun r => by change σ1.kReg r = 0; rw [hkr1]; exact hkR0 r,
        fun b hb a => ⟨by
            change σ1.nMem b a = 0
            rw [congrFun (hnb1 b (by omega)) a]; exact (hhi0 b hb a).1,
          by change σ1.kMem b a = 0; rw [hkm1]; exact (hhi0 b hb a).2⟩,
        fun ci => ?_, fun ri => ?_⟩
      · rcases eq_or_ne r 1 with rfl | h1
        · simp [σ2, σ2a, URAMInstr.step_eq, URAMState.setNReg_eq]
        rcases eq_or_ne r 2 with rfl | h2
        · simp [σ2, σ2a, URAMInstr.step_eq, URAMState.setNReg_eq]
        simp [σ2, σ2a, URAMInstr.step_eq, URAMState.setNReg_eq, h1, h2, hhi1 r (by omega)]
      · change σ1.nMem 1 ci.val = (if isCovConst L.consts[ci] then M else 1).val
        rw [hconsts1 ci (List.mem_finRange ci)]
        split_ifs <;> rfl
      · rcases hrels0 ri with ⟨ts, hnd, hmem, hlen, hcell⟩
        refine ⟨ts, hnd, hmem, ?_, fun t => ⟨?_, fun j => ?_⟩⟩
        · change σ1.nMem 2 ri.val = ts.length
          rw [congrFun (hnb1 2 (by omega)) ri.val]; exact hlen
        · change σ1.kMem (10 + ri.val) t.val = db.relVal L.rels[ri] _ ts[t]
          rw [hkm1]; exact (hcell t).1
        · change σ1.nMem (10 + ri.val) (t.val * arity L.rels[ri] + j.val) = (ts[t] j).val
          rw [congrFun (hnb1 (10 + ri.val) (by omega)) _]; exact (hcell t).2 j
    have hB' : Database.ActiveDomainBounded M (dbExt M db) := hB
    rcases hp (dbExt M db) σ2 hB' hParam' with ⟨σ₀, t_p, hexA, htp, hinv⟩
    have hsz : (dbExt M db).size = db.size := rfl
    rw [hsz] at htp
    rw [List.length_finRange] at ht_c
    exact ⟨σ₀, (t_c + 2) + t_p, .seq hex_set hexA, by nlinarith, hinv⟩
  · -- Update: forward verbatim since `(dbExt M db).applyUpdate u = dbExt M (db.applyUpdate u)`.
    intro db σ u hB hBu hinv
    rcases hu (dbExt M db) σ u hB hBu hinv with ⟨σ', t_u, hex, htu, hinv'⟩
    have hcomm : (dbExt M db).applyUpdate u = dbExt M (db.applyUpdate u) := by
      cases u <;> rfl
    rw [hcomm] at hinv'
    exact ⟨σ', t_u, hex, htu, hinv'⟩
  · -- Enumeration: project `outRegs` via `posOf`.
    intro db σ hB hinv
    rcases he (dbExt M db) σ hB hinv with ⟨σ_e, t_i, outs, hex, hti, htr, hnd, hiff⟩
    have htr_proj : ∀ {s : URAMState BoolSemiring}
        {l : List ((Fin (arity Q.head) → ℕ+) × BoolSemiring)},
        EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg C_d s l →
        EnumTrace ops A.enumNext A.doneReg (fun i => A.outRegs (posOf i)) A.outKReg C_d s
          (l.map fun p => (fun i => p.1 (posOf i), p.2)) := by
      intro s l ht'
      induction ht' with
      | stop hx htl hdn => exact .stop hx htl hdn
      | emit hx htl hdn hpos _ ih => exact .emit hx htl hdn (fun i => hpos (posOf i)) ih
    -- Semantic equivalence between `Q` on `dbExt M db` and `Qrel` on `db`
    have hmem_bv : ∀ (Q₀ : CQ arity C Voc) (x : Var),
        x ∈ Q₀.bodyVars ↔ ∃ a ∈ Q₀.atoms, x ∈ a.vars := fun Q₀ x => by
      rw [CQ.bodyVars_eq]
      induction Q₀.atoms with
      | nil => simp
      | cons a rest ih => simp [ih]
    let db' := dbExt M db
    have hQ_eval_iff : ∀ d : Fin (arity Q.head) → ℕ+,
        Q.toFOQuery.evalHead db' d = 1 ↔
          TupleMatchesVars d Q.headVars ∧
          (∀ j, ¬ Q.IsCoveredVar (Q.headVars j) → d j = 1) ∧
          Qrel.toFOQuery.evalHead db (fun i => d (posOf i)) = 1 := by
      have hbody_iff : ∀ ν : Var → ℕ+,
          Q.bodyFormula.eval db' ν = 1 ↔
            (∀ y ∈ Q.freeVars, ¬ Q.IsCoveredVar y → ν y = 1) ∧
            Qrel.bodyFormula.eval db ν = 1 := by
        have hex_bool : ∀ (db0 : Database BoolSemiring Voc) (ys : List Var) (φ : FOFormula arity C),
            φ.IsSafe → ∀ ν,
            (FOFormula.exList ys φ).eval db0 ν = 1 ↔
              ∃ μ : Var → ℕ+, (∀ x, x ∉ ys → μ x = ν x) ∧ φ.eval db0 μ = 1 := by
          intro db0 ys φ hs
          induction ys with
          | nil =>
            intro ν; simp only [FOFormula.exList_nil, List.not_mem_nil,
              not_false_eq_true, forall_const]
            exact ⟨fun h => ⟨ν, fun _ => rfl, h⟩, fun ⟨μ, hμ, h⟩ => by
              have : μ = ν := funext hμ; rwa [← this]⟩
          | cons y ys ih =>
            intro ν
            by_cases hy : y ∈ (FOFormula.exList ys φ).freeVars
            · simp only [FOFormula.exList_cons]
              rw [FOFormula.eval_ex_eq_sum db0 (FOFormula.exList_isSafe hs) hy ν,
                ← BoolSemiring.ne_zero_iff_eq_one, BoolSemiring.sum_ne_zero_iff]
              constructor
              · rintro ⟨d, _, hdne⟩
                rcases (ih (Function.update ν y ⟨d.val + 1, Nat.succ_pos _⟩)).mp
                    ((BoolSemiring.ne_zero_iff_eq_one _).mp hdne) with ⟨μ, hμ, hφ⟩
                refine ⟨μ, fun x hx => ?_, hφ⟩
                simp only [List.mem_cons, not_or] at hx
                exact (hμ x hx.2).trans (Function.update_of_ne hx.1 _ _)
              · rintro ⟨μ, hμ, hφ⟩
                have h1 : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) = 1 :=
                  (ih _).mpr ⟨μ, fun x hx => by
                    by_cases hxy : x = y
                    · subst hxy; simp
                    · rw [Function.update_of_ne hxy, hμ x (by simp [hxy, hx])], hφ⟩
                have hle : μ y ≤ db0.maxVal := by
                  by_contra hgt; push Not at hgt
                  have h0 := FOFormula.eval_eq_zero_of_gt_maxVal db0
                    (FOFormula.exList_isSafe hs) hy (ν := Function.update ν y (μ y))
                    (by simpa using hgt)
                  exact zero_ne_one (h0.symm.trans h1)
                have hlt : (μ y).val - 1 < db0.maxVal := by
                  have hp := (μ y).pos; have hle' : ((μ y) : ℕ) ≤ db0.maxVal := hle; omega
                let d0 : Fin db0.maxVal := ⟨(μ y).val - 1, hlt⟩
                have hd0 : (⟨d0.val + 1, Nat.succ_pos _⟩ : ℕ+) = μ y :=
                  PNat.eq (by have hp := (μ y).pos; change (μ y).val - 1 + 1 = (μ y).val; omega)
                exact ⟨d0, Finset.mem_univ _, by rw [hd0, h1]; exact one_ne_zero⟩
            · simp only [FOFormula.exList_cons,
              FOFormula.eval_ex, hy,
              ↓reduceIte]
              rw [ih ν]
              constructor
              · rintro ⟨μ, hμ, hφ⟩
                exact ⟨μ, fun x hx => hμ x (fun h => hx (List.mem_cons_of_mem _ h)), hφ⟩
              · rintro ⟨μ, hμ, hφ⟩
                have hcongr : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) =
                    (FOFormula.exList ys φ).eval db0 ν :=
                  FOFormula.eval_congr db0 fun x hx =>
                    Function.update_of_ne (fun (hxy : x = y) => hy (hxy ▸ hx)) _ _
                have h1 : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) = 1 :=
                  (ih _).mpr ⟨μ, fun x hx => by
                    by_cases hxy : x = y
                    · subst hxy; simp
                    · rw [Function.update_of_ne hxy, hμ x (by simp [hxy, hx])], hφ⟩
                exact (ih ν).mp (hcongr.symm.trans h1)
        have hatoms_bool : ∀ (db0 : Database BoolSemiring Voc) (as : List (CQAtom arity C)),
            as ≠ [] → ∀ μ,
            (CQ.atomsFormula as).eval db0 μ = 1 ↔ ∀ a ∈ as, a.eval db0 μ = 1 := by
          intro db0 as hne μ
          rw [CQ.eval_atomsFormula_eq_prod db0 hne]
          have hprod : ∀ l : List (CQAtom arity C),
              (l.map fun a => a.eval db0 μ).prod = 1 ↔ ∀ a ∈ l, a.eval db0 μ = 1 := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
              rcases BoolSemiring.eq_zero_or_eq_one (x.eval db0 μ) with h1 | h1 <;>
                rcases BoolSemiring.eq_zero_or_eq_one ((xs.map fun a => a.eval db0 μ).prod) with
                  h2 | h2
              · simp [h1, h2]
              · simp [h1, h2]
              · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, true_and]
                exact fun hall => zero_ne_one (h2.symm.trans (ih.mpr hall))
              · simp only [h1, h2, mul_one, true_iff, true_and]
                exact ih.mp h2
          exact hprod as
        intro ν
        rw [CQ.bodyFormula_eq, CQ.bodyFormula_eq,
          hex_bool db' Q.boundVars _ (CQ.atomsFormula_isConj Q.atoms).isSafe ν,
          hex_bool db Qrel.boundVars _ (CQ.atomsFormula_isConj Qrel.atoms).isSafe ν]
        constructor
        · rintro ⟨μ, hμ, hat⟩
          rw [hatoms_bool db' Q.atoms Q.atoms_nonempty μ] at hat
          refine ⟨fun y hyF hnc => ?_, ?_⟩
          · have hyF' : y ∈ Q.bodyVars \ Q.boundVars.toFinset := by
              rwa [CQ.freeVars_eq, Q.headVars_eq_free] at hyF
            have hyB : y ∈ Q.bodyVars := (Finset.mem_sdiff.mp hyF').1
            rcases (hmem_bv Q y).mp hyB with ⟨a, ha, hya⟩
            cases a with
            | rel r args => exact absurd ⟨.rel r args, ha, rfl, hya⟩ hnc
            | le y' c =>
              have hy_eq : y = y' := by simpa [CQAtom.vars_eq] using hya
              subst hy_eq
              have hcov_false : isCovConst c = false := by
                simp only [isCovConst, decide_eq_false_iff_not, not_exists, not_and]
                intro x hx hxcov
                exact hcd.2 x c y c hx hxcov ha hnc rfl hyF
              have heva := hat (.le y c) ha
              have hcVoc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
              simp only [CQAtom.eval_eq, hcVoc, ↓reduceDIte, db', dbExt, hcov_false,
                Bool.false_eq_true, ↓reduceIte] at heva
              split_ifs at heva with hle
              · have hμy : μ y = ν y := hμ y (fun hb =>
                  (Finset.mem_sdiff.mp hyF').2 (List.mem_toFinset.mpr hb))
                rw [hμy] at hle
                exact PNat.eq (by
                  have hpos := (ν y).pos; have h1 : (ν y).val ≤ 1 := hle
                  change (ν y).val = 1; omega)
              · exact absurd heva zero_ne_one
          · let μ' : Var → ℕ+ := fun x => if x ∈ Qrel.boundVars then μ x else ν x
            refine ⟨μ', fun x hx => by simp [μ', hx], ?_⟩
            rw [hatoms_bool db Qrel.atoms Qrel.atoms_nonempty μ']
            intro a ha
            have ha_rel : a.isRel = true := ((hrel_mem a).mp ha).2
            have haQ : a ∈ Q.atoms := ((hrel_mem a).mp ha).1
            cases a with
            | le _ _ => simp [CQAtom.isRel_eq] at ha_rel
            | rel r args =>
              have heva := hat (.rel r args) haQ
              have harg_eq : μ' ∘ args = μ ∘ args := by
                funext j
                change μ' (args j) = μ (args j)
                by_cases hjb : args j ∈ Qrel.boundVars
                · simp [μ', hjb]
                · have hbody : args j ∈ Qrel.bodyVars :=
                    (hmem_bv Qrel _).mpr
                      ⟨.rel r args, ha, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
                  have hfvR : args j ∈ Qrel.freeVars := by
                    rw [CQ.freeVars_eq, Qrel.headVars_eq_free]
                    exact Finset.mem_sdiff.mpr ⟨hbody, fun hm => hjb (List.mem_toFinset.mp hm)⟩
                  have hfvQ : args j ∈ Q.freeVars := ((hrel.2 _).mp hfvR).1
                  have hnbQ : args j ∉ Q.boundVars := fun hm => by
                    rw [CQ.freeVars_eq, Q.headVars_eq_free] at hfvQ
                    exact (Finset.mem_sdiff.mp hfvQ).2 (List.mem_toFinset.mpr hm)
                  simp [μ', hjb, hμ _ hnbQ]
              simpa [CQAtom.eval_eq, db', dbExt, harg_eq] using heva
        · rintro ⟨huncov, μ, hμ, hat⟩
          rw [hatoms_bool db Qrel.atoms Qrel.atoms_nonempty μ] at hat
          let μ' : Var → ℕ+ := fun x =>
            if x ∈ Qrel.boundVars ∧ x ∈ Qrel.bodyVars then μ x
            else if x ∈ Q.boundVars then 1 else ν x
          have hμ'_out : ∀ x, x ∉ Q.boundVars → μ' x = ν x := fun x hx => by
            have hnot_and : ¬ (x ∈ Qrel.boundVars ∧ x ∈ Qrel.bodyVars) := by
              rintro ⟨h1, h2⟩
              rcases (hmem_bv Qrel x).mp h2 with ⟨a, ha, hxa⟩
              have haQ : a ∈ Q.atoms := ((hrel_mem a).mp ha).1
              have ha_rel : a.isRel = true := ((hrel_mem a).mp ha).2
              have hcov : Q.IsCoveredVar x := ⟨a, haQ, ha_rel, hxa⟩
              have hxbQ : x ∈ Q.bodyVars := (hmem_bv Q x).mpr ⟨a, haQ, hxa⟩
              have hfvQ : x ∈ Q.freeVars := by
                rw [CQ.freeVars_eq, Q.headVars_eq_free]
                exact Finset.mem_sdiff.mpr ⟨hxbQ, fun hm => hx (List.mem_toFinset.mp hm)⟩
              have hfvR : x ∈ Qrel.freeVars := (hrel.2 x).mpr ⟨hfvQ, hcov⟩
              rw [CQ.freeVars_eq, Qrel.headVars_eq_free] at hfvR
              exact (Finset.mem_sdiff.mp hfvR).2 (List.mem_toFinset.mpr h1)
            simp [μ', hnot_and, hx]
          have hμ'_rel : ∀ x ∈ Qrel.bodyVars, μ' x = μ x := fun x hxb => by
            by_cases hbr : x ∈ Qrel.boundVars
            · simp [μ', hbr, hxb]
            · have hfvR : x ∈ Qrel.freeVars := by
                rw [CQ.freeVars_eq, Qrel.headVars_eq_free]
                exact Finset.mem_sdiff.mpr ⟨hxb, fun hm => hbr (List.mem_toFinset.mp hm)⟩
              have hfvQ : x ∈ Q.freeVars := ((hrel.2 x).mp hfvR).1
              have hnbQ : x ∉ Q.boundVars := fun hm => by
                rw [CQ.freeVars_eq, Q.headVars_eq_free] at hfvQ
                exact (Finset.mem_sdiff.mp hfvQ).2 (List.mem_toFinset.mpr hm)
              rw [hμ'_out x hnbQ, hμ x hbr]
          refine ⟨μ', hμ'_out, ?_⟩
          rw [hatoms_bool db' Q.atoms Q.atoms_nonempty μ']
          intro a ha
          cases a with
          | rel r args =>
            have haR : CQAtom.rel r args ∈ Qrel.atoms := (hrel_mem _).mpr ⟨ha, rfl⟩
            have harg_eq : μ' ∘ args = μ ∘ args := funext fun j =>
              hμ'_rel (args j) ((hmem_bv Qrel _).mpr
                ⟨.rel r args, haR, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
            simpa [CQAtom.eval_eq, db', dbExt, harg_eq] using hat (.rel r args) haR
          | le x c =>
            have hcVoc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
            simp only [CQAtom.eval_eq, hcVoc, ↓reduceDIte, db', dbExt]
            by_cases hcov : Q.IsCoveredVar x
            · have hisCov : isCovConst c = true := by
                simp only [isCovConst, decide_eq_true_eq]; exact ⟨x, ha, hcov⟩
              simp only [hisCov, ↓reduceIte]
              rcases hcov with ⟨a_r, hrat, har_rel, hxr⟩
              cases a_r with
              | le _ _ => simp [CQAtom.isRel_eq] at har_rel
              | rel r args =>
                have hrR : CQAtom.rel r args ∈ Qrel.atoms := (hrel_mem _).mpr ⟨hrat, rfl⟩
                have hrVoc : r ∈ Voc.rels := Q.atoms_overVoc _ hrat
                have hevr := hat (.rel r args) hrR
                simp only [CQAtom.eval_eq, hrVoc, ↓reduceDIte] at hevr
                have hne : db.relVal r hrVoc (μ ∘ args) ≠ 0 := by rw [hevr]; exact one_ne_zero
                rcases Finset.mem_image.mp hxr with ⟨j, _, hj⟩
                have hle : μ (args j) ≤ M := hB r hrVoc (μ ∘ args) hne j
                have hxb : x ∈ Qrel.bodyVars := (hmem_bv Qrel x).mpr ⟨.rel r args, hrR, hxr⟩
                have hμx : μ' x ≤ M := by rw [hμ'_rel x hxb, ← hj]; exact hle
                simp [hμx]
            · have hnotR : x ∉ Qrel.bodyVars := fun hxb => by
                rcases (hmem_bv Qrel x).mp hxb with ⟨a', ha', hxa'⟩
                have haQ' := (hrel_mem a').mp ha'
                exact hcov ⟨a', haQ'.1, haQ'.2, hxa'⟩
              have hμx1 : μ' x = 1 := by
                by_cases hbq : x ∈ Q.boundVars
                · simp [μ', hnotR, hbq]
                · have hfvQ : x ∈ Q.freeVars := by
                    rw [CQ.freeVars_eq, Q.headVars_eq_free]
                    exact Finset.mem_sdiff.mpr
                      ⟨(hmem_bv Q x).mpr ⟨.le x c, ha, by simp [CQAtom.vars_eq]⟩,
                       fun hm => hbq (List.mem_toFinset.mp hm)⟩
                  rw [hμ'_out x hbq, huncov x hfvQ hcov]
              rw [hμx1]
              have h1le : (1 : ℕ+) ≤ (if isCovConst c = true then M else 1) := by
                split_ifs <;> exact one_le
              simp [h1le]
      intro d
      constructor
      · intro hev
        have htm : TupleMatchesVars d Q.headVars := by
          by_contra hnt
          have h0 : Q.toFOQuery.evalHead db' d = 0 :=
            (FOQuery.evalHead_apply Q.toFOQuery db' d).trans
              (by change (if TupleMatchesVars d Q.headVars then _ else 0) = 0; simp [hnt])
          exact zero_ne_one (h0.symm.trans hev)
        have hbody : Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) = 1 := by
          have h1 := (FOQuery.evalHead_apply Q.toFOQuery db' d).symm.trans hev
          change (if TupleMatchesVars d Q.headVars then
            Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) else 0) = 1 at h1
          split_ifs at h1; exact h1
        rcases (hbody_iff _).mp hbody with ⟨huncov, hrelBody⟩
        have hval_j : ∀ j : Fin (arity Q.head),
            valuationOfTuple Q.headVars d (Q.headVars j) = d j := fun j => by
          rw [valuationOfTuple_eq]
          have hex : ∃ j', Q.headVars j' = Q.headVars j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte]
          exact htm _ _ (Classical.choose_spec hex)
        refine ⟨htm, fun j hnc => ?_, ?_⟩
        · rw [← hval_j j]
          exact huncov (Q.headVars j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hnc
        · have htmR : TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars := fun i₁ i₂ heq =>
            htm (posOf i₁) (posOf i₂) ((hposOf i₁).trans (heq.trans (hposOf i₂).symm))
          refine (FOQuery.evalHead_apply Qrel.toFOQuery db _).trans ?_
          change (if TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars then
            Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars fun i => d (posOf i))
            else 0) = 1
          split_ifs
          have hcongr : Qrel.bodyFormula.eval db
              (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) =
              Qrel.bodyFormula.eval db (valuationOfTuple Q.headVars d) := by
            apply FOFormula.eval_congr db
            intro x hx
            have hxR : x ∈ Qrel.freeVars := by
              have h' := Qrel.toFOQuery.headVars_eq_freeVars
              change x ∈ Qrel.toFOQuery.body.freeVars at hx; rw [← h'] at hx; exact hx
            rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
            have h1 : valuationOfTuple Qrel.headVars (fun k => d (posOf k)) (Qrel.headVars i) =
                d (posOf i) := by
              rw [valuationOfTuple_eq]
              have hex : ∃ i', Qrel.headVars i' = Qrel.headVars i := ⟨i, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact htmR _ _ (Classical.choose_spec hex)
            rw [h1, ← hposOf i, hval_j (posOf i)]
          rw [hcongr, hrelBody]
      · rintro ⟨htm, huncov_d, hevR⟩
        have htmR : TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars := fun i₁ i₂ heq =>
          htm (posOf i₁) (posOf i₂) ((hposOf i₁).trans (heq.trans (hposOf i₂).symm))
        have hrelBody : Qrel.bodyFormula.eval db
            (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) = 1 := by
          have h1 := (FOQuery.evalHead_apply Qrel.toFOQuery db _).symm.trans hevR
          change (if TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars then
            Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars fun i => d (posOf i))
            else 0) = 1 at h1
          split_ifs at h1; exact h1
        have hval_j : ∀ j : Fin (arity Q.head),
            valuationOfTuple Q.headVars d (Q.headVars j) = d j := fun j => by
          rw [valuationOfTuple_eq]
          have hex : ∃ j', Q.headVars j' = Q.headVars j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte]
          exact htm _ _ (Classical.choose_spec hex)
        refine (FOQuery.evalHead_apply Q.toFOQuery db' d).trans ?_
        change (if TupleMatchesVars d Q.headVars then
          Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) else 0) = 1
        split_ifs
        refine (hbody_iff _).mpr ⟨fun y hyF hnc => ?_, ?_⟩
        · rcases Finset.mem_image.mp hyF with ⟨j, _, rfl⟩
          rw [hval_j j]; exact huncov_d j hnc
        · have hcongr : Qrel.bodyFormula.eval db (valuationOfTuple Q.headVars d) =
              Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) := by
            apply FOFormula.eval_congr db
            intro x hx
            have hxR : x ∈ Qrel.freeVars := by
              have h' := Qrel.toFOQuery.headVars_eq_freeVars
              change x ∈ Qrel.toFOQuery.body.freeVars at hx; rw [← h'] at hx; exact hx
            rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
            have h1 : valuationOfTuple Qrel.headVars (fun k => d (posOf k)) (Qrel.headVars i) =
                d (posOf i) := by
              rw [valuationOfTuple_eq]
              have hex : ∃ i', Qrel.headVars i' = Qrel.headVars i := ⟨i, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact htmR _ _ (Classical.choose_spec hex)
            rw [h1, ← hposOf i, hval_j (posOf i)]
          rw [hcongr, hrelBody]
    have hnd_proj : (outs.map fun p => (fun i => p.1 (posOf i), p.2)).Nodup := by
      refine List.Nodup.map_on ?_ hnd
      rintro ⟨d₁, v₁⟩ hm₁ ⟨d₂, v₂⟩ hm₂ heq
      have hp₁ := (hiff (d₁, v₁)).mp hm₁
      have hp₂ := (hiff (d₂, v₂)).mp hm₂
      have hv₁ : v₁ = 1 := (BoolSemiring.ne_zero_iff_eq_one v₁).mp hp₁.2
      have hv₂ : v₂ = 1 := (BoolSemiring.ne_zero_iff_eq_one v₂).mp hp₂.2
      have hq₁ := (hQ_eval_iff d₁).mp (hp₁.1.trans hv₁)
      have hq₂ := (hQ_eval_iff d₂).mp (hp₂.1.trans hv₂)
      have hproj : ∀ i, d₁ (posOf i) = d₂ (posOf i) := fun i =>
        congrFun (congrArg Prod.fst heq) i
      refine Prod.ext (funext fun j => ?_) (hv₁.trans hv₂.symm)
      dsimp only
      by_cases hcov : Q.IsCoveredVar (Q.headVars j)
      · have hfvR : Q.headVars j ∈ Qrel.freeVars :=
          (hrel.2 _).mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hcov⟩
        rcases Finset.mem_image.mp hfvR with ⟨i, _, hi⟩
        have hj_eq : Q.headVars j = Q.headVars (posOf i) := hi.symm.trans (hposOf i).symm
        rw [hq₁.1 j (posOf i) hj_eq, hq₂.1 j (posOf i) hj_eq, hproj i]
      · rw [hq₁.2.1 j hcov, hq₂.2.1 j hcov]
    refine ⟨σ_e, t_i, outs.map (fun p => (fun i => p.1 (posOf i), p.2)),
      hex, hti, htr_proj htr, hnd_proj, fun ⟨t, v⟩ => ?_⟩
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨d, v'⟩, hd_mem, hpeq⟩
      have hp := (hiff (d, v')).mp hd_mem
      have hv' : v' = 1 := (BoolSemiring.ne_zero_iff_eq_one v').mp hp.2
      have hq := (hQ_eval_iff d).mp (hp.1.trans hv')
      have ht_eq : (fun i => d (posOf i)) = t := congrArg Prod.fst hpeq
      have hv_eq : v' = v := congrArg Prod.snd hpeq
      refine ⟨by rw [← ht_eq, hq.2.2, ← hv_eq, hv'], by rw [← hv_eq, hv']; exact one_ne_zero⟩
    · rintro ⟨hevR, hvne⟩
      have hv1 : v = 1 := (BoolSemiring.ne_zero_iff_eq_one v).mp hvne
      have hQrel1 : Qrel.toFOQuery.evalHead db t = 1 := hevR.trans hv1
      have htmR : TupleMatchesVars t Qrel.headVars := by
        by_contra hnt
        have h0 : Qrel.toFOQuery.evalHead db t = 0 :=
          (FOQuery.evalHead_apply Qrel.toFOQuery db t).trans
            (by change (if TupleMatchesVars t Qrel.headVars then _ else 0) = 0; simp [hnt])
        exact zero_ne_one (h0.symm.trans hQrel1)
      let d : Fin (arity Q.head) → ℕ+ := fun j =>
        if h : ∃ i : Fin (arity Qrel.head), Qrel.headVars i = Q.headVars j then
          t (Classical.choose h)
        else 1
      have hd_pos : (fun i => d (posOf i)) = t := funext fun i => by
        have hex : ∃ i', Qrel.headVars i' = Q.headVars (posOf i) := ⟨i, (hposOf i).symm⟩
        simp only [d, hex, ↓reduceDIte]
        exact htmR _ _ ((Classical.choose_spec hex).trans (hposOf i))
      have htm_d : TupleMatchesVars d Q.headVars := fun j₁ j₂ heq => by
        by_cases h1 : ∃ i, Qrel.headVars i = Q.headVars j₁
        · have h2 : ∃ i, Qrel.headVars i = Q.headVars j₂ := by
            rcases h1 with ⟨i, hi⟩; exact ⟨i, hi.trans heq⟩
          simp only [d, h1, h2, ↓reduceDIte]
          exact htmR _ _ ((Classical.choose_spec h1).trans
            (heq.trans (Classical.choose_spec h2).symm))
        · have h2 : ¬ ∃ i, Qrel.headVars i = Q.headVars j₂ := fun ⟨i, hi⟩ =>
            h1 ⟨i, hi.trans heq.symm⟩
          simp only [d, h1, h2, ↓reduceDIte]
      have huncov_d : ∀ j, ¬ Q.IsCoveredVar (Q.headVars j) → d j = 1 := fun j hnc => by
        have hno : ¬ ∃ i, Qrel.headVars i = Q.headVars j := by
          rintro ⟨i, hi⟩
          have hcov : Q.IsCoveredVar (Qrel.headVars i) :=
            ((hrel.2 _).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).2
          exact hnc (hi ▸ hcov)
        simp only [d, hno, ↓reduceDIte]
      have hQd1 : Q.toFOQuery.evalHead db' d = 1 :=
        (hQ_eval_iff d).mpr ⟨htm_d, huncov_d, hd_pos ▸ hQrel1⟩
      have hd_mem : (d, (1 : BoolSemiring)) ∈ outs :=
        (hiff (d, 1)).mpr ⟨hQd1, one_ne_zero⟩
      exact List.mem_map.mpr ⟨(d, 1), hd_mem, Prod.ext hd_pos hv1.symm⟩
  · intro db σ σ' t hB hinv hex
    exact hpres (dbExt M db) σ σ' t hB hinv hex

end

end Papers.arxiv_2310_04118
