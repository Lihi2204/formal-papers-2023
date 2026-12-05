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

public import Papers.arxiv_2310_04118.QHierarchicalLowerOMvUpd

/-!
# Conditional Dynamic-Maintenance Lower Bounds for Non-q-Hierarchical CQs

Proves the conditional `OMv`-based lower bounds for dynamic maintenance of conjunctive queries
(Section 6.2 and Appendix C of `arXiv:2310.04118`):

1. **Inequality-free Boolean OMv lower bound (`theo_cqNotIneq_q_hierarchical_cde_lower`)**:
   Under `OMvConjecture`, any self-join-free, inequality-free CQ that is
   `CQParamBoundedMaintainable` over `BoolSemiring` is q-hierarchical
   (Berkholz–Keppeler–Schweikardt 2017 / `theo:cqNotIneq-q-hierarchical-cde-lower`).
2. **General semiring & inequality CQ lower bounds
   (`thm_qh_cq_semiring_lower_bound`, `theo_lower_bound_q_hierarchical`,
   `theo_lower_bound_q_hierarchical_strict`)**:
   Under `OMvConjecture`, over any nontrivial commutative semiring `K` whose prime subsemiring is
   zero-sum-free (`ops.extraBin = []`), any constant-disjoint self-join-free CQ `Q` that is
   `CQParamBoundedMaintainable` (in particular `CQMaintainable`) satisfies
   `Q.IsCoveredQHierarchical` (and `Q.IsQHierarchical` when all free variables are covered).
-/

namespace Papers.arxiv_2310_04118

public section

section OMvLower

variable {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-! ## 1. Common OMv Preprocessing Wrapper and Round-Chaining Contradiction -/

/-- Preprocessing wrapper for OMv reduction: skips on `n = 0`, otherwise builds `omvDb` in shifted
banks and runs `A.preproc.shift sh shiftB`. -/
@[expose] public def omvPreprocProg (L : VocLayout Voc) {outAr maxRelAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (Q : CQ arity C Voc) (x y : Var) (skipRels : List R) (sh shiftB : ℕ) : URAMStmt :=
  .ifnz 0 (.seq (omvBuildDbProg L Q x y skipRels sh shiftB) (A.preproc.shift sh shiftB)) .skip

public theorem omvPreprocProg_valid (L : VocLayout Voc) {outAr maxRelAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (Q : CQ arity C Voc) (x y : Var) (skipRels : List R) (sh shiftB : ℕ) :
    (omvPreprocProg L A Q x y skipRels sh shiftB).Valid (URAMOps.standard BoolSemiring) :=
  ⟨⟨omvBuildDbProg_valid L Q x y skipRels sh shiftB,
    URAMStmt.shift_valid sh shiftB A.preproc_valid⟩, trivial⟩

/-- Shared `OMvConjecture` contradiction helper: given `preproc`, `query`, and per-round execution
preserving `σ.nMem 0 0 = n` and `Inv ⟨n, hn⟩ db0 (σ.shiftedView sh shiftB)` in `O(n + 1)` time per
round, contradicts `OMvConjecture` at `(p, q) = (2, 1)`. -/
private theorem omv_contradiction_from_rounds
    (hOMv : OMvConjecture) (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (C_p : ℕ) (Inv : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop)
    (hp : ∀ (M_dom : ℕ+) db σ_in, Database.ActiveDomainBounded M_dom db →
      ParamSparseEncodes L M_dom db σ_in →
      ∃ σ₀ t_p, URAMExec (URAMOps.standard BoolSemiring) A.preproc σ_in σ₀ t_p ∧
        t_p ≤ C_p * (db.size + 1) ∧ Inv M_dom db σ₀)
    (Q : CQ arity C Voc) (x y : Var) (hxy : x ≠ y) (skipRels : List R)
    (sh shiftB : ℕ) (hsh : 11 ≤ sh) (hsB : 10 ≤ shiftB)
    (query : URAMStmt) (hquery_valid : query.Valid (URAMOps.standard BoolSemiring))
    (C_q : ℕ)
    (hround : ∀ {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
      (σ : URAMState BoolSemiring),
      σ.nMem 0 0 = n →
      (∀ j : Fin n, σ.nMem 2 j.val = if v j then 1 else 0) →
      Inv ⟨n, hn⟩ (omvDb Q x y skipRels M) (σ.shiftedView sh shiftB) →
      ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) query σ σ' t ∧
        t ≤ C_q * (n + 1) ∧
        σ'.nMem 0 0 = n ∧
        Inv ⟨n, hn⟩ (omvDb Q x y skipRels M) (σ'.shiftedView sh shiftB) ∧
        ∀ i : Fin n, σ'.nMem 3 i.val ≠ 0 ↔ ∃ j : Fin n, M i j = true ∧ v j = true) :
    False := by
  let ops := URAMOps.standard BoolSemiring
  let preproc := omvPreprocProg L A Q x y skipRels sh shiftB
  let C_b : ℕ := 3 + 3 * L.consts.length + L.rels.length * (4 * maxRelAr + 30)
  let C_sz : ℕ := Voc.rels.card * (maxRelAr + 1) + Voc.consts.card + 1
  let C_tot : ℕ := C_b + C_p * C_sz + 2 * C_q + 2
  apply hOMv 2 1 (by omega) (by omega)
  refine ⟨preproc, query, C_tot, omvPreprocProg_valid L A Q x y skipRels sh shiftB,
    hquery_valid, fun n M vs => ?_⟩
  let σ_init : URAMState BoolSemiring :=
    { nReg := fun r => if r = 0 then n else 0
      kReg := fun _ => 0
      kMem := fun _ _ => 0
      nMem := fun b a =>
        if b = 1 then
          if h : a / n < n ∧ a % n < n then if M ⟨a / n, h.1⟩ ⟨a % n, h.2⟩ then 1 else 0
          else 0
        else 0 }
  by_cases hn0 : n = 0
  · subst hn0
    have h0z : σ_init.nReg 0 = 0 := rfl
    refine ⟨σ_init, 1, fun _ => σ_init, fun r => Fin.elim0 r, .ifnz_false h0z (.skip _), rfl,
      fun r => Fin.elim0 r, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_one,
      zero_pow (by omega : 2 ≠ 0),
      zero_add, mul_one, C_tot]
    omega
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hM_init : ∀ i j : Fin n, σ_init.nMem 1 (i.val * n + j.val) = if M i j then 1 else 0 := by
      intro i j
      have hdiv : (i.val * n + j.val) / n = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
          Nat.zero_add]
      have hmod : (i.val * n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hbd : (i.val * n + j.val) / n < n ∧ (i.val * n + j.val) % n < n :=
        ⟨hdiv.symm ▸ i.isLt, hmod.symm ▸ j.isLt⟩
      have hi_eq : (⟨(i.val * n + j.val) / n, hbd.1⟩ : Fin n) = i := Fin.ext hdiv
      have hj_eq : (⟨(i.val * n + j.val) % n, hbd.2⟩ : Fin n) = j := Fin.ext hmod
      dsimp only [σ_init]
      rw [ite_eq_left rfl, dite_eq_left hbd, hi_eq, hj_eq]
    rcases omvBuildDbProg_exec L hmax Q x y hxy skipRels sh shiftB hsh hsB hn M σ_init
        rfl (fun r hr => ite_eq_right (Nat.ne_of_gt hr)) (fun _ => rfl) hM_init
        (fun b hb _ => by simp [σ_init, hb]) (fun _ _ => rfl) with
      ⟨σ1, tb, hexb, htb, h1_n00, _, _, hEnc1⟩
    let db0 := omvDb Q x y skipRels M
    have hB0 : Database.ActiveDomainBounded ⟨n, hn⟩ db0 :=
      omvDb_bounded Q x y skipRels hn M
    rcases hp ⟨n, hn⟩ db0 (σ1.shiftedView sh shiftB) hB0 hEnc1 with
      ⟨τ₀, tp, hexp, htp, hinv₀⟩
    let σ₀ := σ1.spliceShift sh shiftB τ₀
    have hex_pre : URAMExec ops preproc σ_init σ₀ ((tb + tp) + 1) :=
      .ifnz_true (by simpa [σ_init] using hn0) (.seq hexb (hexp.shift_from sh shiftB))
    have hσ₀_n00 : σ₀.nMem 0 0 = n := by
      simp only [σ₀, URAMState.spliceShift_eq, show (0 : ℕ) < shiftB by omega, ↓reduceIte, h1_n00]
    have hσ₀_inv : Inv ⟨n, hn⟩ db0 (σ₀.shiftedView sh shiftB) := by
      have hv : σ₀.shiftedView sh shiftB = τ₀ := by
        ext r <;> simp [σ₀, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
      rwa [hv]
    -- Chain all `n` rounds via induction on `k ≤ n`.
    have hchain : ∀ k (hk : k ≤ n),
        ∃ (σs : Fin (k + 1) → URAMState BoolSemiring) (ts : Fin k → ℕ),
          σs 0 = σ₀ ∧
          (σs ⟨k, Nat.lt_succ_self k⟩).nMem 0 0 = n ∧
          Inv ⟨n, hn⟩ db0 ((σs ⟨k, Nat.lt_succ_self k⟩).shiftedView sh shiftB) ∧
          (∀ r : Fin k,
            let σ_in := { σs r.castSucc with
              nMem := Function.update (σs r.castSucc).nMem 2
                (fun j => if hj : j < n then if vs ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ ⟨j, hj⟩
                  then 1 else 0 else 0) }
            URAMExec ops query σ_in (σs r.succ) (ts r) ∧
            ts r ≤ C_q * (n + 1) ∧
            ∀ i : Fin n,
              ((σs r.succ).nMem 3 i.val ≠ 0 ↔
                ∃ j : Fin n, M i j = true ∧ vs ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ j = true)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ => σ₀, fun r => Fin.elim0 r, rfl, hσ₀_n00, hσ₀_inv, fun r => Fin.elim0 r⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨σs_p, ts_p, h0_p, hn00_p, hinv_p, hsteps_p⟩
        let σ_prev := σs_p ⟨k, Nat.lt_succ_self k⟩
        let rk : Fin n := ⟨k, by omega⟩
        let σ_in : URAMState BoolSemiring :=
          { σ_prev with
            nMem := Function.update σ_prev.nMem 2
              (fun j => if hj : j < n then if vs rk ⟨j, hj⟩ then 1 else 0 else 0) }
        have hview_in : σ_in.shiftedView sh shiftB = σ_prev.shiftedView sh shiftB := by
          ext r
          · rfl
          · rfl
          · simp only [URAMState.shiftedView_eq, σ_in]
            rw [Function.update_of_ne (by omega : r + shiftB ≠ 2)]
          · rfl
        have hn00_in : σ_in.nMem 0 0 = n := by
          simp only [σ_in, Function.update_of_ne (by omega : (0 : ℕ) ≠ 2)]
          exact hn00_p
        have hv_in : ∀ j : Fin n, σ_in.nMem 2 j.val = if vs rk j then 1 else 0 := fun j => by
          simp [σ_in, j.isLt]
        rcases hround hn M (vs rk) σ_in hn00_in hv_in (hview_in.symm ▸ hinv_p) with
          ⟨σ_next, t_k, hex_k, ht_k, hn00_next, hinv_next, hans_k⟩
        let σs : Fin (k + 2) → URAMState BoolSemiring :=
          Fin.snoc σs_p σ_next
        let ts : Fin (k + 1) → ℕ :=
          Fin.snoc ts_p t_k
        have hsnoc_lt : ∀ (i : Fin (k + 1)), σs i.castSucc = σs_p i := fun i => by
          simp [σs, Fin.snoc_castSucc]
        have hsnoc_last : σs (Fin.last (k + 1)) = σ_next := by
          simp [σs, Fin.snoc_last]
        refine ⟨σs, ts, ?_, hsnoc_last.symm ▸ hn00_next, hsnoc_last.symm ▸ hinv_next, fun r => ?_⟩
        · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
          rw [this, hsnoc_lt, h0_p]
        · by_cases hrk : r.val < k
          · let r' : Fin k := ⟨r.val, hrk⟩
            have hrc : r = r'.castSucc := Fin.ext rfl
            rw [hrc]
            have h1 : σs r'.castSucc.castSucc = σs_p r'.castSucc := hsnoc_lt r'.castSucc
            have h2 : σs r'.castSucc.succ = σs_p r'.succ := hsnoc_lt r'.succ
            have h3 : ts r'.castSucc = ts_p r' := by simp [ts, Fin.snoc_castSucc]
            rw [h1, h2, h3]
            exact hsteps_p r'
          · have hreq : r.val = k := by omega
            have hr_last : r = Fin.last k := Fin.ext hreq
            rw [hr_last]
            have h1 : σs (Fin.last k).castSucc = σ_prev := hsnoc_lt (Fin.last k)
            have h2 : σs (Fin.last k).succ = σ_next := hsnoc_last
            have h3 : ts (Fin.last k) = t_k := by simp [ts, Fin.snoc_last]
            rw [h1, h2, h3]
            exact ⟨hex_k, ht_k, hans_k⟩
    rcases hchain n le_rfl with ⟨σs, ts, h0_s, _, _, hsteps⟩
    refine ⟨σ₀, (tb + tp) + 1, σs, ts, hex_pre, h0_s,
      fun r => ⟨(hsteps r).1, (hsteps r).2.2⟩, ?_⟩
    simp only [pow_one]
    have htb' : tb ≤ C_b * (n * n + 1) := htb
    have hsz : db0.size + 1 ≤ C_sz * (n * n + 1) := by
      have hle : db0.size ≤ (Voc.rels.card * (maxRelAr + 1) + Voc.consts.card) * (n * n + 1) :=
        omvDb_size_le maxRelAr hmax Q x y skipRels M
      have h1 : 1 ≤ n * n + 1 := Nat.succ_pos _
      have h2 : C_sz * (n * n + 1) =
          (Voc.rels.card * (maxRelAr + 1) + Voc.consts.card) * (n * n + 1) + (n * n + 1) := by
        dsimp only [C_sz]; rw [Nat.add_mul, Nat.one_mul]
      omega
    have htp' : tp ≤ (C_p * C_sz) * (n * n + 1) := by
      calc tp ≤ C_p * (db0.size + 1) := htp
        _ ≤ C_p * (C_sz * (n * n + 1)) := Nat.mul_le_mul_left C_p hsz
        _ = (C_p * C_sz) * (n * n + 1) := (Nat.mul_assoc _ _ _).symm
    have hsum_le : ∑ r : Fin n, ts r ≤ n * (C_q * (n + 1)) := by
      calc ∑ r : Fin n, ts r ≤ ∑ _r : Fin n, C_q * (n + 1) :=
            Finset.sum_le_sum fun r _ => (hsteps r).2.1
        _ = n * (C_q * (n + 1)) := by simp
    have hnq : n * (C_q * (n + 1)) ≤ (2 * C_q) * (n * n + 1) := by
      have h1 : n * (n + 1) ≤ 2 * (n * n + 1) := by
        have hle : n ≤ n * n := Nat.le_mul_of_pos_left n hn
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.two_mul]
        omega
      calc n * (C_q * (n + 1)) = C_q * (n * (n + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm n C_q, Nat.mul_assoc]
        _ ≤ C_q * (2 * (n * n + 1)) := Nat.mul_le_mul_left C_q h1
        _ = (2 * C_q) * (n * n + 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm C_q 2]
    have hpow : n ^ 2 = n * n := Nat.pow_two n
    have hexp_tot : C_tot * (n ^ 2 + 1) =
        C_b * (n * n + 1) + (C_p * C_sz) * (n * n + 1) +
        (2 * C_q) * (n * n + 1) + 2 * (n * n + 1) := by
      rw [hpow]; dsimp only [C_tot]; simp only [Nat.add_mul]
    have h1_le : 1 ≤ 2 * (n * n + 1) := by omega
    omega

/-! ## 2. Case 1 (Non-Hierarchical): Per-Row Insert / Probe-1 / Delete Query Program -/

/-- Case 1 OMv online query program: inserts vector `v` into `r_y`, then for each `i = 0..n-1`
inserts `i+1` into `r_x`, initializes enumeration, runs one `enumNext` step to test nonemptiness
into `nMem 3 i`, and deletes `i+1` from `r_x`; finally deletes `v` from `r_y`. -/
@[expose] public noncomputable def omvCase1QueryProg (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_x r_y : R) (hr_x : r_x ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels)
    (a_x : Fin (arity r_x) → Var) (a_y : Fin (arity r_y) → Var) (x y : Var)
    (sh shiftB : ℕ) : URAMStmt :=
  let regN := sh - 2
  let regI := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  let body := URAMStmt.seqList [
    .instr (.nConst 1 1), .instr (.nBin .add 1 regI 1),
    omvUpdOneProg L hmax A r_x hr_x a_x x true sh shiftB,
    A.enumInit.shift sh shiftB,
    A.enumNext.shift sh shiftB,
    .ifnz (A.doneReg + sh) (.instr (.nConst regF 0)) (.instr (.nConst regF 1)),
    .instr (.nStore 3 regI regF),
    .instr (.nConst 1 1), .instr (.nBin .add 1 regI 1),
    omvUpdOneProg L hmax A r_x hr_x a_x x false sh shiftB,
    .instr (.nConst regF 1), .instr (.nBin .add regI regI regF),
    .instr (.nBin .lt regC regI regN)]
  URAMStmt.seqList [
    omvUpdVecProg L hmax A r_y hr_y a_y y true sh shiftB,
    .instr (.nConst regF 0), .instr (.nLoad regN 0 regF),
    .instr (.nConst regI 0), .instr (.nBin .lt regC regI regN),
    .whileNz regC body,
    omvUpdVecProg L hmax A r_y hr_y a_y y false sh shiftB]

public theorem omvCase1QueryProg_valid (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_x r_y : R) (hr_x : r_x ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels)
    (a_x : Fin (arity r_x) → Var) (a_y : Fin (arity r_y) → Var) (x y : Var)
    (sh shiftB : ℕ) :
    (omvCase1QueryProg L hmax A r_x r_y hr_x hr_y a_x a_y x y sh shiftB).Valid
      (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact omvUpdVecProg_valid L hmax A r_y hr_y a_y y true sh shiftB
  · trivial
  · trivial
  · trivial
  · trivial
  · refine URAMStmt.seqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact omvUpdOneProg_valid L hmax A r_x hr_x a_x x true sh shiftB
    · exact URAMStmt.shift_valid sh shiftB A.enumInit_valid
    · exact URAMStmt.shift_valid sh shiftB A.enumNext_valid
    · exact ⟨trivial, trivial⟩
    · trivial
    · trivial
    · trivial
    · exact omvUpdOneProg_valid L hmax A r_x hr_x a_x x false sh shiftB
    · trivial
    · trivial
    · trivial
  · exact omvUpdVecProg_valid L hmax A r_y hr_y a_y y false sh shiftB

/-- Single-round correctness and `O(n + 1)` time bound for `omvCase1QueryProg`. -/
private theorem omvCase1QueryProg_exec (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) (arity Q.head) maxRelAr)
    (C_u C_d : ℕ) (Inv : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop)
    (x y : Var) (hxy : x ≠ y)
    (r_xy r_x r_y : R) (hr_xy : r_xy ∈ Voc.rels) (hr_x : r_x ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels)
    (h12 : r_xy ≠ r_x) (h13 : r_xy ≠ r_y) (h23 : r_x ≠ r_y)
    (a_xy : Fin (arity r_xy) → Var) (a_x : Fin (arity r_x) → Var) (a_y : Fin (arity r_y) → Var)
    (ha_xy : CQAtom.rel r_xy a_xy ∈ Q.atoms) (ha_x : CQAtom.rel r_x a_x ∈ Q.atoms)
    (ha_y : CQAtom.rel r_y a_y ∈ Q.atoms)
    (hxy_x : ∃ j, a_xy j = x) (hxy_y : ∃ j, a_xy j = y)
    (hx_x : ∃ j, a_x j = x) (hx_ny : ∀ j, a_x j ≠ y)
    (hy_nx : ∀ j, a_y j ≠ x) (hy_y : ∃ j, a_y j = y)
    (sh shiftB : ℕ) (hsh : 2 + maxRelAr + 16 ≤ sh) (hsB : 10 ≤ shiftB)
    {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (hu : ∀ db σ u, Database.ActiveDomainBounded ⟨n, hn⟩ db → u.Bounded ⟨n, hn⟩ →
      Inv ⟨n, hn⟩ db σ →
      ∃ σ' t_u,
        URAMExec (URAMOps.standard BoolSemiring) A.update
          (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u ∧ Inv ⟨n, hn⟩ (db.applyUpdate u) σ')
    (he : ∀ db σ, Database.ActiveDomainBounded ⟨n, hn⟩ db → Inv ⟨n, hn⟩ db σ →
      ∃ σ_e t_i outs,
        URAMExec (URAMOps.standard BoolSemiring) A.enumInit σ σ_e t_i ∧ t_i ≤ C_d ∧
        EnumTrace (URAMOps.standard BoolSemiring) A.enumNext A.doneReg A.outRegs A.outKReg C_d
          σ_e outs ∧
        outs.Nodup ∧ ∀ p, p ∈ outs ↔ p ∈ Q.ansEnum db)
    (hpres : ∀ db σ σ' t, Database.ActiveDomainBounded ⟨n, hn⟩ db → Inv ⟨n, hn⟩ db σ →
      (URAMExec (URAMOps.standard BoolSemiring) A.enumInit σ σ' t ∨
       URAMExec (URAMOps.standard BoolSemiring) A.enumNext σ σ' t) → Inv ⟨n, hn⟩ db σ')
    (σ : URAMState BoolSemiring)
    (hn0 : σ.nMem 0 0 = n)
    (hv : ∀ j : Fin n, σ.nMem 2 j.val = if v j then 1 else 0)
    (hinv : Inv ⟨n, hn⟩ (omvDb Q x y [r_x, r_y] M) (σ.shiftedView sh shiftB)) :
    ∃ σ' t,
      URAMExec (URAMOps.standard BoolSemiring)
        (omvCase1QueryProg L hmax A r_x r_y hr_x hr_y a_x a_y x y sh shiftB) σ σ' t ∧
      t ≤ (8 * maxRelAr + 4 * C_u + 2 * C_d + 68) * (n + 1) ∧
      σ'.nMem 0 0 = n ∧
      Inv ⟨n, hn⟩ (omvDb Q x y [r_x, r_y] M) (σ'.shiftedView sh shiftB) ∧
      ∀ i : Fin n, σ'.nMem 3 i.val ≠ 0 ↔ ∃ j : Fin n, M i j = true ∧ v j = true := by
  let ops := URAMOps.standard BoolSemiring
  let regN := sh - 2
  let regI := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  have har_x : arity r_x ≤ maxRelAr := hmax r_x hr_x
  have har_y : arity r_y ≤ maxRelAr := hmax r_y hr_y
  let db0 := omvDb Q x y [r_x, r_y] M
  have hB0 : Database.ActiveDomainBounded ⟨n, hn⟩ db0 := omvDb_bounded Q x y [r_x, r_y] hn M
  have hempty_y : db0.relVal r_y hr_y = 0 := by
    ext d; simp [db0, omvDb_relVal, omvRelTuples_eq, listToRel_apply]
  have hempty_x : db0.relVal r_x hr_x = 0 := by
    ext d; simp [db0, omvDb_relVal, omvRelTuples_eq, listToRel_apply]
  -- Phase 1: insert vector `v` into `r_y`
  rcases omvUpdVecProg_exec L hmax A C_u Inv hn v hu r_y hr_y a_y y true sh shiftB hsh hsB
      db0 hB0 σ hn0 hv hinv with ⟨σ1, tv1, hex_v1, htv1, hmem1, hinv1⟩
  let dbY := applyUpdates db0 (vecUpdates r_y hr_y y a_y v true)
  have hY_ins := applyUpdates_vec_ins db0 r_y hr_y y a_y hempty_y v
  have hBY : Database.ActiveDomainBounded ⟨n, hn⟩ dbY := by
    intro r hr d hd k
    by_cases hry : r = r_y
    · subst hry
      rw [hY_ins.2.2] at hd
      have hex : ∃ j : Fin n, v j = true ∧
          d = (fun k => if a_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1) := by
        by_contra hnoY; rw [ite_eq_right hnoY] at hd; exact hd rfl
      rcases hex with ⟨j, _, rfl⟩
      change (if a_y k = y then (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+) else 1) ≤ ⟨n, hn⟩
      split_ifs
      · exact Nat.succ_le_of_lt j.isLt
      · exact hn
    · rw [hY_ins.2.1 r hr hry] at hd; exact hB0 r hr d hd k
  have hempty_xY : dbY.relVal r_x hr_x = 0 := by
    rw [hY_ins.2.1 r_x hr_x h23]; exact hempty_x
  -- Phase 2: loop `i = 0 .. n - 1`
  let body := URAMStmt.seqList [
    .instr (.nConst 1 1), .instr (.nBin .add 1 regI 1),
    omvUpdOneProg L hmax A r_x hr_x a_x x true sh shiftB,
    A.enumInit.shift sh shiftB,
    A.enumNext.shift sh shiftB,
    .ifnz (A.doneReg + sh) (.instr (.nConst regF 0)) (.instr (.nConst regF 1)),
    .instr (.nStore 3 regI regF),
    .instr (.nConst 1 1), .instr (.nBin .add 1 regI 1),
    omvUpdOneProg L hmax A r_x hr_x a_x x false sh shiftB,
    .instr (.nConst regF 1), .instr (.nBin .add regI regI regF),
    .instr (.nBin .lt regC regI regN)]
  let C_iter : ℕ := 4 * maxRelAr + 2 * C_u + 2 * C_d + 28
  have hloop : ∀ (rem : ℕ) (i : ℕ) (u : URAMState BoolSemiring),
      i + rem = n → u.nReg regN = n → u.nReg regI = i →
      u.nReg regC = (if i < n then 1 else 0) →
      u.nMem 0 0 = n →
      (∀ j : Fin n, u.nMem 2 j.val = if v j then 1 else 0) →
      (∀ k : Fin n, k.val < i → (u.nMem 3 k.val ≠ 0 ↔ ∃ j : Fin n, M k j = true ∧ v j = true)) →
      Inv ⟨n, hn⟩ dbY (u.shiftedView sh shiftB) →
      ∃ u' t, URAMExec ops (.whileNz regC body) u u' t ∧
        t ≤ C_iter * rem + 1 ∧
        u'.nMem 0 0 = n ∧
        (∀ j : Fin n, u'.nMem 2 j.val = if v j then 1 else 0) ∧
        Inv ⟨n, hn⟩ dbY (u'.shiftedView sh shiftB) ∧
        ∀ k : Fin n, u'.nMem 3 k.val ≠ 0 ↔ ∃ j : Fin n, M k j = true ∧ v j = true := by
    intro rem
    induction rem with
    | zero =>
      intro i u hin _ _ hC hu0 huv hpre huinv
      have hCz : u.nReg regC = 0 := by rw [hC]; simp [show ¬ i < n by omega]
      exact ⟨u, 1, .while_false hCz, by omega, hu0, huv, huinv,
        fun k => hpre k (by have := k.isLt; omega)⟩
    | succ rem ih =>
      intro i u hin hN hI hC hu0 huv hpre huinv
      have hilt : i < n := by omega
      have hCnz : u.nReg regC ≠ 0 := by rw [hC, ite_eq_left hilt]; exact one_ne_zero
      let ifin : Fin n := ⟨i, hilt⟩
      -- Step 1: `nReg 1 := i + 1` and insert `(r_x, i+1)`
      let u1 := (URAMInstr.nConst 1 1).step ops u
      let u2 := (URAMInstr.nBin .add 1 regI 1).step ops u1
      have hu2_1 : u2.nReg 1 = i + 1 := by
        simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : regI ≠ 1), hI]
      have hu2_N : u2.nReg regN = n := by
        simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regN ≠ 1), hN]
      have hu2_I : u2.nReg regI = i := by
        simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regI ≠ 1), hI]
      have hu2_view : u2.shiftedView sh shiftB = u.shiftedView sh shiftB := by
        ext r <;> simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
          Function.update_of_ne (by omega : r + sh ≠ 1)]
      rcases omvUpdOneProg_exec L hmax A C_u Inv ⟨n, hn⟩ hu r_x hr_x a_x x true sh shiftB hsh
          dbY hBY ⟨i + 1, Nat.succ_pos _⟩ hilt u2 hu2_1 (hu2_view.symm ▸ huinv) with
        ⟨u3, t3, hex3, ht3, hmem3, hreg3, hinv3⟩
      let tx : Fin (arity r_x) → ℕ+ := fun k =>
        if a_x k = x then ⟨i + 1, Nat.succ_pos _⟩ else 1
      let dbXY := dbY.applyUpdate (.insert r_x hr_x tx 1)
      have hBtx : (Database.Update.insert r_x hr_x tx 1 : Database.Update BoolSemiring Voc).Bounded
          ⟨n, hn⟩ := fun k => by
        change (if a_x k = x then (⟨i + 1, Nat.succ_pos _⟩ : ℕ+) else 1) ≤ ⟨n, hn⟩
        split_ifs
        · exact hilt
        · exact hn
      have hBXY : Database.ActiveDomainBounded ⟨n, hn⟩ dbXY :=
        activeDomainBounded_applyUpdate ⟨n, hn⟩ hBY hBtx
      -- Step 2: `enumInit.shift` and one `enumNext.shift`
      rcases he dbXY (u3.shiftedView sh shiftB) hBXY hinv3 with
        ⟨τe, te, outs, hexe, hte, htr, _, houts_mem⟩
      let u4 := u3.spliceShift sh shiftB τe
      have hex4 : URAMExec ops (A.enumInit.shift sh shiftB) u3 u4 te := hexe.shift_from sh shiftB
      have hu4_view : u4.shiftedView sh shiftB = τe := by
        ext r <;> simp [u4, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
      have hinv4 : Inv ⟨n, hn⟩ dbXY τe := hpres dbXY _ _ te hBXY hinv3 (Or.inl hexe)
      have hnext_step : ∃ (u5 : URAMState BoolSemiring) (t5 : ℕ),
          URAMExec ops (A.enumNext.shift sh shiftB) u4 u5 t5 ∧
          t5 ≤ C_d ∧
          (∀ b < shiftB, u5.nMem b = u.nMem b) ∧
          u5.nReg regN = n ∧ u5.nReg regI = i ∧
          Inv ⟨n, hn⟩ dbXY (u5.shiftedView sh shiftB) ∧
          (u5.nReg (A.doneReg + sh) = 0 ↔ ∃ p, p ∈ Q.ansEnum dbXY) := by
        cases htr with
        | @stop _ τ₂ t5 hexn htn hdone =>
          let u5 := u4.spliceShift sh shiftB τ₂
          have hex5 : URAMExec ops (A.enumNext.shift sh shiftB) u4 u5 t5 :=
            (hu4_view.symm ▸ hexn).shift_from sh shiftB
          have hview5 : u5.shiftedView sh shiftB = τ₂ := by
            ext r <;> simp [u5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
          refine ⟨u5, t5, hex5, htn, fun b hb => ?_, ?_, ?_, hview5 ▸ hpres dbXY _ _ t5 hBXY hinv4
              (Or.inr hexn), ?_⟩
          · simp only [u5, u4, URAMState.spliceShift_eq, hb, ↓reduceIte, (hmem3 b hb).1]; rfl
          · simp only [u5, u4, URAMState.spliceShift_eq, show regN < sh by omega, ↓reduceIte]
            exact (hreg3 regN (by omega) (by omega)).trans hu2_N
          · simp only [u5, u4, URAMState.spliceShift_eq, show regI < sh by omega, ↓reduceIte]
            exact (hreg3 regI (by omega) (by omega)).trans hu2_I
          · have hd : u5.nReg (A.doneReg + sh) ≠ 0 := by
              have : u5.nReg (A.doneReg + sh) = (u5.shiftedView sh shiftB).nReg A.doneReg := rfl
              rw [this, hview5]; exact hdone
            exact ⟨fun h => absurd h hd, fun ⟨p, hp⟩ => by
              have := (houts_mem p).mpr hp; exact nomatch this⟩
        | @emit _ τ₂ t5 _ hexn htn hnot _ _ =>
          let u5 := u4.spliceShift sh shiftB τ₂
          have hex5 : URAMExec ops (A.enumNext.shift sh shiftB) u4 u5 t5 :=
            (hu4_view.symm ▸ hexn).shift_from sh shiftB
          have hview5 : u5.shiftedView sh shiftB = τ₂ := by
            ext r <;> simp [u5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
          refine ⟨u5, t5, hex5, htn, fun b hb => ?_, ?_, ?_, hview5 ▸ hpres dbXY _ _ t5 hBXY hinv4
              (Or.inr hexn), ?_⟩
          · simp only [u5, u4, URAMState.spliceShift_eq, hb, ↓reduceIte, (hmem3 b hb).1]; rfl
          · simp only [u5, u4, URAMState.spliceShift_eq, show regN < sh by omega, ↓reduceIte]
            exact (hreg3 regN (by omega) (by omega)).trans hu2_N
          · simp only [u5, u4, URAMState.spliceShift_eq, show regI < sh by omega, ↓reduceIte]
            exact (hreg3 regI (by omega) (by omega)).trans hu2_I
          · have hd : u5.nReg (A.doneReg + sh) = 0 := by
              have : u5.nReg (A.doneReg + sh) = (u5.shiftedView sh shiftB).nReg A.doneReg := rfl
              rw [this, hview5]; exact hnot
            exact ⟨fun _ => ⟨_, (houts_mem _).mp (List.mem_cons_self ..)⟩, fun _ => hd⟩
      rcases hnext_step with ⟨u5, t5, hex5, ht5, hmem5, hu5_N, hu5_I, hinv5, hdone5⟩
      -- Step 3: record `(doneReg + sh == 0)` into `nMem 3 i`
      have hif_ans : ∃ (u6 : URAMState BoolSemiring),
          URAMExec ops (.ifnz (A.doneReg + sh) (.instr (.nConst regF 0)) (.instr (.nConst regF 1)))
            u5 u6 2 ∧
          u6.nMem = u5.nMem ∧ u6.kMem = u5.kMem ∧ u6.kReg = u5.kReg ∧
          (∀ r, r ≠ regF → u6.nReg r = u5.nReg r) ∧
          (u6.nReg regF ≠ 0 ↔ ∃ j : Fin n, M ifin j = true ∧ v j = true) := by
        have hans_iff := omv_case1_ansEnum_nonempty_iff M v ifin Q hno hsjf x y hxy
          r_xy r_x r_y hr_xy hr_x hr_y h12 h13 h23 a_xy a_x a_y ha_xy ha_x ha_y
          hxy_x hxy_y hx_x hx_ny hy_nx hy_y
        by_cases hdz : u5.nReg (A.doneReg + sh) = 0
        · let u6 := (URAMInstr.nConst regF 1).step ops u5
          refine ⟨u6, .ifnz_false hdz (.instr _ _), rfl, rfl, rfl,
            fun r hr => by simp [u6, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            ?_⟩
          have h1 : u6.nReg regF ≠ 0 := by simp [u6, URAMInstr.step_eq, URAMState.setNReg_eq]
          exact ⟨fun _ => hans_iff.mp (hdone5.mp hdz), fun _ => h1⟩
        · let u6 := (URAMInstr.nConst regF 0).step ops u5
          refine ⟨u6, .ifnz_true hdz (.instr _ _), rfl, rfl, rfl,
            fun r hr => by simp [u6, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            ?_⟩
          have h0 : u6.nReg regF = 0 := by simp [u6, URAMInstr.step_eq, URAMState.setNReg_eq]
          exact ⟨fun h => absurd h0 h, fun h => absurd (hdone5.mpr (hans_iff.mpr h)) hdz⟩
      rcases hif_ans with ⟨u6, hex6, hnm6, hkm6, hkr6, hreg6, hans6⟩
      let u7 := (URAMInstr.nStore 3 regI regF).step ops u6
      let u8 := (URAMInstr.nConst 1 1).step ops u7
      let u9 := (URAMInstr.nBin .add 1 regI 1).step ops u8
      have hu9_1 : u9.nReg 1 = i + 1 := by
        simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq,
          Function.update_of_ne (by omega : regI ≠ 1), hreg6 regI (by omega), hu5_I]
      have hu9_N : u9.nReg regN = n := by
        simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (by omega : regN ≠ 1), hreg6 regN (by omega), hu5_N]
      have hu9_I : u9.nReg regI = i := by
        simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (by omega : regI ≠ 1), hreg6 regI (by omega), hu5_I]
      have hu9_view : u9.shiftedView sh shiftB = u5.shiftedView sh shiftB := by
        ext r
        · simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, Function.update_of_ne (by omega : r + sh ≠ 1),
            hreg6 (r + sh) (by omega)]
        · simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, hkr6]
        · simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, Function.update_of_ne (by omega : r + shiftB ≠ 3), hnm6]
        · simp [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, hkm6]
      -- Step 4: delete `(r_x, i+1)` to restore `dbY`
      rcases omvUpdOneProg_exec L hmax A C_u Inv ⟨n, hn⟩ hu r_x hr_x a_x x false sh shiftB hsh
          dbXY hBXY ⟨i + 1, Nat.succ_pos _⟩ hilt u9 hu9_1 (hu9_view.symm ▸ hinv5) with
        ⟨u10, t10, hex10, ht10, hmem10, hreg10, hinv10⟩
      have hrest_db : dbXY.applyUpdate (.delete r_x hr_x tx) = dbY :=
        applyUpdate_del_restores_empty dbY r_x hr_x tx hempty_xY
      have hinv10' : Inv ⟨n, hn⟩ dbY (u10.shiftedView sh shiftB) := by
        simpa [hrest_db, tx] using hinv10
      -- Step 5: increment `regI` and test `regI < regN`
      let u11 := (URAMInstr.nConst regF 1).step ops u10
      let u12 := (URAMInstr.nBin .add regI regI regF).step ops u11
      let u13 := (URAMInstr.nBin .lt regC regI regN).step ops u12
      have hu10_N : u10.nReg regN = n := (hreg10 regN (by omega) (by omega)).trans hu9_N
      have hu10_I : u10.nReg regI = i := (hreg10 regI (by omega) (by omega)).trans hu9_I
      have hu13_N : u13.nReg regN = n := by
        simp [u13, u12, u11, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regN ≠ regC),
          Function.update_of_ne (by omega : regN ≠ regI),
          Function.update_of_ne (by omega : regN ≠ regF), hu10_N]
      have hu13_I : u13.nReg regI = i + 1 := by
        simp [u13, u12, u11, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : regI ≠ regC),
          Function.update_of_ne (by omega : regI ≠ regF), hu10_I]
      have hu13_C : u13.nReg regC = if i + 1 < n then 1 else 0 := by
        simp [u13, u12, u11, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : regN ≠ regI),
          Function.update_of_ne (by omega : regN ≠ regF),
          Function.update_of_ne (by omega : regI ≠ regF), hu10_N, hu10_I]
      have hu13_view : u13.shiftedView sh shiftB = u10.shiftedView sh shiftB := by
        ext r <;> simp [u13, u12, u11, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq,
          Function.update_of_ne (by omega : r + sh ≠ regC),
          Function.update_of_ne (by omega : r + sh ≠ regI),
          Function.update_of_ne (by omega : r + sh ≠ regF)]
      have hu13_0 : u13.nMem 0 0 = n := by
        have h1 : u13.nMem 0 = u9.nMem 0 := (hmem10 0 (by omega)).1
        rw [h1]
        simp only [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 3), hnm6, hmem5 0 (by omega), hu0]
      have hu13_2 : ∀ j : Fin n, u13.nMem 2 j.val = if v j then 1 else 0 := fun j => by
        have h1 : u13.nMem 2 = u9.nMem 2 := (hmem10 2 (by omega)).1
        rw [h1]
        simp only [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), hnm6, hmem5 2 (by omega), huv j]
      have hu13_3 : ∀ k : Fin n, k.val < i + 1 →
          (u13.nMem 3 k.val ≠ 0 ↔ ∃ j : Fin n, M k j = true ∧ v j = true) := fun k hk => by
        have h1 : u13.nMem 3 = u9.nMem 3 := (hmem10 3 (by omega)).1
        rw [h1]
        have hu6_I : u6.nReg regI = i := (hreg6 regI (by omega)).trans hu5_I
        simp only [u9, u8, u7, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_self, hu6_I]
        by_cases hki : k.val = i
        · have hkeq : k = ifin := Fin.ext hki
          subst hkeq; simp only [ifin, Function.update_self]; exact hans6
        · rw [Function.update_of_ne hki, hnm6, hmem5 3 (by omega)]
          exact hpre k (by omega)
      have hbody : URAMExec ops body u u13
          (1 + (1 + (t3 + (te + (t5 + (2 + (1 + (1 + (1 + (t10 + (1 + (1 + 1)))))))))))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq hex3 (.seq hex4 (.seq hex5 (.seq hex6
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex10
            (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))))))))
      rcases ih (i + 1) u13 (by omega) hu13_N hu13_I hu13_C hu13_0 hu13_2 hu13_3
          (hu13_view.symm ▸ hinv10') with ⟨u', t', hex', ht', hu'0, hu'2, hinv', hans'⟩
      have hmul : C_iter * (rem + 1) = C_iter * rem + C_iter := Nat.mul_succ _ _
      exact ⟨u', _, .while_true hCnz hbody hex', by rw [hmul]; omega, hu'0, hu'2, hinv', hans'⟩
  let s1 := (URAMInstr.nConst regF 0).step ops σ1
  let s2 := (URAMInstr.nLoad regN 0 regF).step ops s1
  let s3 := (URAMInstr.nConst regI 0).step ops s2
  let s4 := (URAMInstr.nBin .lt regC regI regN).step ops s3
  have hs1_0 : σ1.nMem 0 0 = n := by rw [(hmem1 0 (by omega)).1, hn0]
  have hs1_2 : ∀ j : Fin n, σ1.nMem 2 j.val = if v j then 1 else 0 := fun j => by
    rw [(hmem1 2 (by omega)).1, hv j]
  have hs4_N : s4.nReg regN = n := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regN ≠ regC),
      Function.update_of_ne (by omega : regN ≠ regI), hs1_0]
  have hs4_I : s4.nReg regI = 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regI ≠ regC)]
  have hs4_C : s4.nReg regC = if 0 < n then 1 else 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
      Function.update_of_ne (by omega : regN ≠ regI), hs1_0]
  have hs4_view : s4.shiftedView sh shiftB = σ1.shiftedView sh shiftB := by
    ext r <;> simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.shiftedView_eq,
      Function.update_of_ne (by omega : r + sh ≠ regC),
      Function.update_of_ne (by omega : r + sh ≠ regI),
      Function.update_of_ne (by omega : r + sh ≠ regN),
      Function.update_of_ne (by omega : r + sh ≠ regF)]
  rcases hloop n 0 s4 (Nat.zero_add n) hs4_N hs4_I hs4_C hs1_0 hs1_2
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) (hs4_view.symm ▸ hinv1) with
    ⟨σ2, tl, hexl, htl, h2_0, h2_2, hinv2, hans2⟩
  -- Phase 3: delete vector `v` from `r_y` to restore `db0`
  rcases omvUpdVecProg_exec L hmax A C_u Inv hn v hu r_y hr_y a_y y false sh shiftB hsh hsB
      dbY hBY σ2 h2_0 h2_2 hinv2 with ⟨σ3, tv2, hex_v2, htv2, hmem3, hinv3⟩
  have hrest : applyUpdates dbY (vecUpdates r_y hr_y y a_y v false) = db0 :=
    applyUpdates_vec_del_restores db0 r_y hr_y y a_y hempty_y v
  have hfull : URAMExec ops
      (omvCase1QueryProg L hmax A r_x r_y hr_x hr_y a_x a_y x y sh shiftB)
      σ σ3 (tv1 + (1 + (1 + (1 + (1 + (tl + tv2)))))) :=
    .seq hex_v1 (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq hexl hex_v2)))))
  have ht_tot : tv1 + (1 + (1 + (1 + (1 + (tl + tv2))))) ≤
      (8 * maxRelAr + 4 * C_u + 2 * C_d + 68) * (n + 1) := by
    have h1 : (2 * arity r_y + C_u + 16) * n ≤ (2 * maxRelAr + C_u + 16) * n :=
      Nat.mul_le_mul_right n (by omega)
    have h2 : (2 * maxRelAr + C_u + 16) * n + C_iter * n + (2 * maxRelAr + C_u + 16) * n +
        8 * n + (8 * maxRelAr + 4 * C_u + 2 * C_d + 68) =
        (8 * maxRelAr + 4 * C_u + 2 * C_d + 68) * (n + 1) := by
      have hiter : C_iter * n = (4 * maxRelAr + 2 * C_u + 2 * C_d + 28) * n := rfl
      rw [hiter, Nat.mul_add, Nat.mul_one]
      have hcoef : (2 * maxRelAr + C_u + 16) * n + (4 * maxRelAr + 2 * C_u + 2 * C_d + 28) * n +
          (2 * maxRelAr + C_u + 16) * n + 8 * n =
          (8 * maxRelAr + 4 * C_u + 2 * C_d + 68) * n := by
        simp only [← Nat.add_mul]; congr 1; omega
      rw [hcoef]
    omega
  refine ⟨σ3, _, hfull, ht_tot, by rw [(hmem3 0 (by omega)).1, h2_0],
    by change Inv ⟨n, hn⟩ db0 (σ3.shiftedView sh shiftB); exact hrest ▸ hinv3, fun i => ?_⟩
  rw [(hmem3 3 (by omega)).1]; exact hans2 i

/-! ## 3. Case 2 (Hierarchical Non-q-Hierarchical): Full Enumeration Drain Query Program -/

/-- Case 2 OMv online query program: zeroes `nMem 3 0..n-1`, inserts `v` into `r_y`, enumerates
all output tuples of `Q` and marks `nMem 3 (outRegs k_x - 1) := 1`, then deletes `v` from `r_y`. -/
@[expose] public noncomputable def omvCase2QueryProg (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (k_x : Fin outAr) (r_y : R) (hr_y : r_y ∈ Voc.rels) (a_y : Fin (arity r_y) → Var) (y : Var)
    (sh shiftB : ℕ) : URAMStmt :=
  let regN := sh - 2
  let regI := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  let zeroBody := URAMStmt.seqList [
    .instr (.nConst regF 0), .instr (.nStore 3 regI regF),
    .instr (.nConst regF 1), .instr (.nBin .add regI regI regF),
    .instr (.nBin .lt regC regI regN)]
  let drainBody := URAMStmt.seqList [
    A.enumNext.shift sh shiftB,
    .ifnz (A.doneReg + sh)
      (.instr (.nConst regC 0))
      (URAMStmt.seqList [
        .instr (.nConst regF 1),
        .instr (.nBin .sub regI (A.outRegs k_x + sh) regF),
        .instr (.nStore 3 regI regF)])]
  URAMStmt.seqList [
    .instr (.nConst regF 0), .instr (.nLoad regN 0 regF),
    .instr (.nConst regI 0), .instr (.nBin .lt regC regI regN),
    .whileNz regC zeroBody,
    omvUpdVecProg L hmax A r_y hr_y a_y y true sh shiftB,
    A.enumInit.shift sh shiftB,
    .instr (.nConst regC 1),
    .whileNz regC drainBody,
    omvUpdVecProg L hmax A r_y hr_y a_y y false sh shiftB]

public theorem omvCase2QueryProg_valid (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (k_x : Fin outAr) (r_y : R) (hr_y : r_y ∈ Voc.rels) (a_y : Fin (arity r_y) → Var) (y : Var)
    (sh shiftB : ℕ) :
    (omvCase2QueryProg L hmax A k_x r_y hr_y a_y y sh shiftB).Valid
      (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · refine URAMStmt.seqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl <;> trivial
  · exact omvUpdVecProg_valid L hmax A r_y hr_y a_y y true sh shiftB
  · exact URAMStmt.shift_valid sh shiftB A.enumInit_valid
  · trivial
  · refine URAMStmt.seqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact URAMStmt.shift_valid sh shiftB A.enumNext_valid
    · refine ⟨trivial, URAMStmt.seqList_valid _ fun s'' hs'' => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs''
      rcases hs'' with rfl | rfl | rfl <;> trivial
  · exact omvUpdVecProg_valid L hmax A r_y hr_y a_y y false sh shiftB

/-- Single-round correctness and `O(n + 1)` time bound for `omvCase2QueryProg`. -/
private theorem omvCase2QueryProg_exec (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) (arity Q.head) maxRelAr)
    (C_u C_d : ℕ) (Inv : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop)
    (x y : Var) (hxy : x ≠ y) (k_x : Fin (arity Q.head)) (hkx : Q.headVars k_x = x)
    (hynfv : y ∉ Q.freeVars)
    (r_xy r_y : R) (hr_xy : r_xy ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels) (hne_r : r_xy ≠ r_y)
    (a_xy : Fin (arity r_xy) → Var) (a_y : Fin (arity r_y) → Var)
    (ha_xy : CQAtom.rel r_xy a_xy ∈ Q.atoms) (ha_y : CQAtom.rel r_y a_y ∈ Q.atoms)
    (hxy_x : ∃ j, a_xy j = x) (hxy_y : ∃ j, a_xy j = y)
    (hy_nx : ∀ j, a_y j ≠ x) (hy_y : ∃ j, a_y j = y)
    (hx_imp_y : ∀ (r : R) (args : Fin (arity r) → Var),
      CQAtom.rel r args ∈ Q.atoms → (∃ j, args j = x) → ∃ j, args j = y)
    (sh shiftB : ℕ) (hsh : 2 + maxRelAr + 16 ≤ sh) (hsB : 10 ≤ shiftB)
    {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (hu : ∀ db σ u, Database.ActiveDomainBounded ⟨n, hn⟩ db → u.Bounded ⟨n, hn⟩ →
      Inv ⟨n, hn⟩ db σ →
      ∃ σ' t_u,
        URAMExec (URAMOps.standard BoolSemiring) A.update
          (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u ∧ Inv ⟨n, hn⟩ (db.applyUpdate u) σ')
    (he : ∀ db σ, Database.ActiveDomainBounded ⟨n, hn⟩ db → Inv ⟨n, hn⟩ db σ →
      ∃ σ_e t_i outs,
        URAMExec (URAMOps.standard BoolSemiring) A.enumInit σ σ_e t_i ∧ t_i ≤ C_d ∧
        EnumTrace (URAMOps.standard BoolSemiring) A.enumNext A.doneReg A.outRegs A.outKReg C_d
          σ_e outs ∧
        outs.Nodup ∧ ∀ p, p ∈ outs ↔ p ∈ Q.ansEnum db)
    (hpres : ∀ db σ σ' t, Database.ActiveDomainBounded ⟨n, hn⟩ db → Inv ⟨n, hn⟩ db σ →
      (URAMExec (URAMOps.standard BoolSemiring) A.enumInit σ σ' t ∨
       URAMExec (URAMOps.standard BoolSemiring) A.enumNext σ σ' t) → Inv ⟨n, hn⟩ db σ')
    (σ : URAMState BoolSemiring)
    (hn0 : σ.nMem 0 0 = n)
    (hv : ∀ j : Fin n, σ.nMem 2 j.val = if v j then 1 else 0)
    (hinv : Inv ⟨n, hn⟩ (omvDb Q x y [r_y] M) (σ.shiftedView sh shiftB)) :
    ∃ σ' t,
      URAMExec (URAMOps.standard BoolSemiring)
        (omvCase2QueryProg L hmax A k_x r_y hr_y a_y y sh shiftB) σ σ' t ∧
      t ≤ (4 * maxRelAr + 2 * C_u + 2 * C_d + 54) * (n + 1) ∧
      σ'.nMem 0 0 = n ∧
      Inv ⟨n, hn⟩ (omvDb Q x y [r_y] M) (σ'.shiftedView sh shiftB) ∧
      ∀ i : Fin n, σ'.nMem 3 i.val ≠ 0 ↔ ∃ j : Fin n, M i j = true ∧ v j = true := by
  let ops := URAMOps.standard BoolSemiring
  let regN := sh - 2
  let regI := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  have har_y : arity r_y ≤ maxRelAr := hmax r_y hr_y
  let db0 := omvDb Q x y [r_y] M
  have hB0 : Database.ActiveDomainBounded ⟨n, hn⟩ db0 := omvDb_bounded Q x y [r_y] hn M
  have hempty_y : db0.relVal r_y hr_y = 0 := by
    ext d; simp [db0, omvDb_relVal, omvRelTuples_eq, listToRel_apply]
  -- Phase 1: zero `nMem 3 0 .. n - 1`
  let zeroBody := URAMStmt.seqList [
    .instr (.nConst regF 0), .instr (.nStore 3 regI regF),
    .instr (.nConst regF 1), .instr (.nBin .add regI regI regF),
    .instr (.nBin .lt regC regI regN)]
  have hzero_loop : ∀ (rem i : ℕ) (u : URAMState BoolSemiring),
      i + rem = n → u.nReg regN = n → u.nReg regI = i →
      u.nReg regC = (if i < n then 1 else 0) →
      (∀ k < i, u.nMem 3 k = 0) →
      ∃ u' t, URAMExec ops (.whileNz regC zeroBody) u u' t ∧
        t ≤ 6 * rem + 1 ∧
        (∀ b, b ≠ 3 → u'.nMem b = u.nMem b) ∧
        u'.kMem = u.kMem ∧ u'.kReg = u.kReg ∧
        (∀ r ≥ sh, u'.nReg r = u.nReg r) ∧
        ∀ k < n, u'.nMem 3 k = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro i u hin _ _ hC hpre
      have hCz : u.nReg regC = 0 := by rw [hC]; simp [show ¬ i < n by omega]
      exact ⟨u, 1, .while_false hCz, by omega, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
        fun k hk => hpre k (by omega)⟩
    | succ rem ih =>
      intro i u hin hN hI hC hpre
      have hilt : i < n := by omega
      have hCnz : u.nReg regC ≠ 0 := by rw [hC, ite_eq_left hilt]; exact one_ne_zero
      let u1 := (URAMInstr.nConst regF 0).step ops u
      let u2 := (URAMInstr.nStore 3 regI regF).step ops u1
      let u3 := (URAMInstr.nConst regF 1).step ops u2
      let u4 := (URAMInstr.nBin .add regI regI regF).step ops u3
      let u5 := (URAMInstr.nBin .lt regC regI regN).step ops u4
      have hbody : URAMExec ops zeroBody u u5 (1 + (1 + (1 + (1 + 1)))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))
      have hu5_N : u5.nReg regN = n := by
        simp [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (by omega : regN ≠ regC),
          Function.update_of_ne (by omega : regN ≠ regI),
          Function.update_of_ne (by omega : regN ≠ regF), hN]
      have hu5_I : u5.nReg regI = i + 1 := by
        simp [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq,
          Function.update_of_ne (by omega : regI ≠ regC),
          Function.update_of_ne (by omega : regI ≠ regF), hI]
      have hu5_C : u5.nReg regC = if i + 1 < n then 1 else 0 := by
        simp [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq,
          Function.update_of_ne (by omega : regN ≠ regI),
          Function.update_of_ne (by omega : regN ≠ regF),
          Function.update_of_ne (by omega : regI ≠ regF), hN, hI]
      have hu5_3 : ∀ k < i + 1, u5.nMem 3 k = 0 := fun k hk => by
        simp only [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          Function.update_self, Function.update_of_ne (by omega : regI ≠ regF), hI]
        by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki]; exact hpre k (by omega)
      rcases ih (i + 1) u5 (by omega) hu5_N hu5_I hu5_C hu5_3 with
        ⟨u', t', hex', ht', hnb', hkm', hkr', hhi', h3'⟩
      refine ⟨u', (1 + (1 + (1 + (1 + 1)))) + t' + 1, .while_true hCnz hbody hex', by omega,
        fun b hb => (hnb' b hb).trans (by
          simp only [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq]
          exact Function.update_of_ne hb _ _),
        hkm', hkr',
        fun r hr => (hhi' r hr).trans (by
          simp [u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_of_ne (by omega : r ≠ regC),
            Function.update_of_ne (by omega : r ≠ regI),
            Function.update_of_ne (by omega : r ≠ regF)]),
        h3'⟩
  let s1 := (URAMInstr.nConst regF 0).step ops σ
  let s2 := (URAMInstr.nLoad regN 0 regF).step ops s1
  let s3 := (URAMInstr.nConst regI 0).step ops s2
  let s4 := (URAMInstr.nBin .lt regC regI regN).step ops s3
  have hs4_N : s4.nReg regN = n := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regN ≠ regC),
      Function.update_of_ne (by omega : regN ≠ regI), hn0]
  have hs4_I : s4.nReg regI = 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regI ≠ regC)]
  have hs4_C : s4.nReg regC = if 0 < n then 1 else 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
      Function.update_of_ne (by omega : regN ≠ regI), hn0]
  rcases hzero_loop n 0 s4 (Nat.zero_add n) hs4_N hs4_I hs4_C
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) with
    ⟨σ1, tz, hexz, htz, hnb1, hkm1, hkr1, hhi1, h3_zero⟩
  have h1_view : σ1.shiftedView sh shiftB = σ.shiftedView sh shiftB := by
    ext r
    · simp only [URAMState.shiftedView_eq]
      rw [hhi1 (r + sh) (by omega)]
      simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : r + sh ≠ regC),
        Function.update_of_ne (by omega : r + sh ≠ regI),
        Function.update_of_ne (by omega : r + sh ≠ regN),
        Function.update_of_ne (by omega : r + sh ≠ regF)]
    · simp only [URAMState.shiftedView_eq, hkr1]; rfl
    · simp only [URAMState.shiftedView_eq, hnb1 (r + shiftB) (by omega)]; rfl
    · simp only [URAMState.shiftedView_eq, hkm1]; rfl
  have h1_0 : σ1.nMem 0 0 = n := by rw [hnb1 0 (by omega)]; exact hn0
  have h1_2 : ∀ j : Fin n, σ1.nMem 2 j.val = if v j then 1 else 0 := fun j => by
    rw [hnb1 2 (by omega)]; exact hv j
  -- Phase 2: insert `v` into `r_y`
  rcases omvUpdVecProg_exec L hmax A C_u Inv hn v hu r_y hr_y a_y y true sh shiftB hsh hsB
      db0 hB0 σ1 h1_0 h1_2 (h1_view.symm ▸ hinv) with ⟨σ2, tv1, hex_v1, htv1, hmem2, hinv2⟩
  let dbY := applyUpdates db0 (vecUpdates r_y hr_y y a_y v true)
  have hY_ins := applyUpdates_vec_ins db0 r_y hr_y y a_y hempty_y v
  have hBY : Database.ActiveDomainBounded ⟨n, hn⟩ dbY := by
    intro r hr d hd k
    by_cases hry : r = r_y
    · subst hry
      rw [hY_ins.2.2] at hd
      have hex : ∃ j : Fin n, v j = true ∧
          d = (fun k => if a_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1) := by
        by_contra hnoY; rw [ite_eq_right hnoY] at hd; exact hd rfl
      rcases hex with ⟨j, _, rfl⟩
      change (if a_y k = y then (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+) else 1) ≤ ⟨n, hn⟩
      split_ifs
      · exact Nat.succ_le_of_lt j.isLt
      · exact hn
    · rw [hY_ins.2.1 r hr hry] at hd; exact hB0 r hr d hd k
  -- Phase 3: `enumInit.shift` and drain all outputs into `nMem 3`
  rcases he dbY (σ2.shiftedView sh shiftB) hBY hinv2 with
    ⟨τe, te, outs, hexe, hte, htr, hnd, houts_mem⟩
  let σ3 := σ2.spliceShift sh shiftB τe
  have hex3 : URAMExec ops (A.enumInit.shift sh shiftB) σ2 σ3 te := hexe.shift_from sh shiftB
  let σ4 := (URAMInstr.nConst regC 1).step ops σ3
  have h4_view : σ4.shiftedView sh shiftB = τe := by
    ext r <;> simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
      URAMState.spliceShift_eq, Function.update_of_ne (by omega : r + sh ≠ regC)]
  have hinv_e : Inv ⟨n, hn⟩ dbY τe := hpres dbY _ _ te hBY hinv2 (Or.inl hexe)
  let drainBody := URAMStmt.seqList [
    A.enumNext.shift sh shiftB,
    .ifnz (A.doneReg + sh)
      (.instr (.nConst regC 0))
      (URAMStmt.seqList [
        .instr (.nConst regF 1),
        .instr (.nBin .sub regI (A.outRegs k_x + sh) regF),
        .instr (.nStore 3 regI regF)])]
  have hdrain : ∀ (τ : URAMState BoolSemiring)
      (l : List ((Fin (arity Q.head) → ℕ+) × BoolSemiring)),
      EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg C_d τ l →
      ∀ (u : URAMState BoolSemiring),
        u.shiftedView sh shiftB = τ → u.nReg regC = 1 → Inv ⟨n, hn⟩ dbY τ →
        ∃ u' t, URAMExec ops (.whileNz regC drainBody) u u' t ∧
          t ≤ (C_d + 7) * (l.length + 1) ∧
          (∀ b < shiftB, b ≠ 3 → u'.nMem b = u.nMem b) ∧
          Inv ⟨n, hn⟩ dbY (u'.shiftedView sh shiftB) ∧
          ∀ a : ℕ, u'.nMem 3 a ≠ 0 ↔
            u.nMem 3 a ≠ 0 ∨ ∃ p ∈ l, (p.1 k_x).val - 1 = a := by
    intro τ l htrace
    induction htrace with
    | @stop τ₀ τ₁ tn hexn htn hdone =>
      intro u huv hC hinv_t
      let u1 := u.spliceShift sh shiftB τ₁
      have hex1 : URAMExec ops (A.enumNext.shift sh shiftB) u u1 tn :=
        (huv.symm ▸ hexn).shift_from sh shiftB
      have hdnz : u1.nReg (A.doneReg + sh) ≠ 0 := by
        simpa [u1, URAMState.spliceShift_eq, show ¬ A.doneReg + sh < sh by omega] using hdone
      let u2 := (URAMInstr.nConst regC 0).step ops u1
      have hbody : URAMExec ops drainBody u u2 (tn + 2) :=
        .seq hex1 (.ifnz_true hdnz (.instr _ _))
      have h2_C : u2.nReg regC = 0 := by simp [u2, URAMInstr.step_eq, URAMState.setNReg_eq]
      have h2_view : u2.shiftedView sh shiftB = τ₁ := by
        ext r <;> simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
          URAMState.spliceShift_eq, Function.update_of_ne (by omega : r + sh ≠ regC)]
      refine ⟨u2, (tn + 2) + 1 + 1, .while_true (by rw [hC]; exact one_ne_zero) hbody
          (.while_false h2_C), by simp only [List.length_nil]; omega, fun b hb _ => ?_,
        h2_view.symm ▸ hpres dbY _ _ tn hBY hinv_t (Or.inr hexn), fun a => ?_⟩
      · simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq, hb]
      · have h3 : u2.nMem 3 a = u.nMem 3 a := by
          simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
            show (3 : ℕ) < shiftB by omega]
        simp [h3]
    | @emit τ₀ τ₁ tn rest hexn htn hnot hpos _ ih =>
      intro u huv hC hinv_t
      let d : Fin (arity Q.head) → ℕ+ := fun j => ⟨τ₁.nReg (A.outRegs j), hpos j⟩
      let u1 := u.spliceShift sh shiftB τ₁
      have hex1 : URAMExec ops (A.enumNext.shift sh shiftB) u u1 tn :=
        (huv.symm ▸ hexn).shift_from sh shiftB
      have hdz : u1.nReg (A.doneReg + sh) = 0 := by
        simpa [u1, URAMState.spliceShift_eq, show ¬ A.doneReg + sh < sh by omega] using hnot
      have hout : u1.nReg (A.outRegs k_x + sh) = (d k_x).val := by
        simp [u1, d, URAMState.spliceShift_eq, show ¬ A.outRegs k_x + sh < sh by omega]
      let u2 := (URAMInstr.nConst regF 1).step ops u1
      let u3 := (URAMInstr.nBin .sub regI (A.outRegs k_x + sh) regF).step ops u2
      let u4 := (URAMInstr.nStore 3 regI regF).step ops u3
      have hu3_I : u3.nReg regI = (d k_x).val - 1 := by
        simp [u3, u2, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : A.outRegs k_x + sh ≠ regF), hout]
      have hu3_F : u3.nReg regF = 1 := by
        simp [u3, u2, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regF ≠ regI)]
      have hbody : URAMExec ops drainBody u u4 (tn + ((1 + (1 + 1)) + 1)) :=
        .seq hex1 (.ifnz_false hdz (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))
      have hu4_view : u4.shiftedView sh shiftB = τ₁ := by
        ext r
        · simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, URAMState.spliceShift_eq,
            Function.update_of_ne (by omega : r + sh ≠ regI),
            Function.update_of_ne (by omega : r + sh ≠ regF)]
        · simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, URAMState.spliceShift_eq]
        · simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, URAMState.spliceShift_eq,
            Function.update_of_ne (by omega : r + shiftB ≠ 3)]
        · simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.shiftedView_eq, URAMState.spliceShift_eq]
      have hu4_C : u4.nReg regC = 1 := by
        simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          URAMState.spliceShift_eq, Function.update_of_ne (by omega : regC ≠ regI),
          Function.update_of_ne (by omega : regC ≠ regF), show regC < sh by omega, hC]
      have hinv_next : Inv ⟨n, hn⟩ dbY τ₁ := hpres dbY _ _ tn hBY hinv_t (Or.inr hexn)
      rcases ih u4 hu4_view hu4_C hinv_next with ⟨u', t', hex', ht', hnb', hinv', h3'⟩
      have hmul : (C_d + 7) * (rest.length + 1 + 1) =
          (C_d + 7) * (rest.length + 1) + (C_d + 7) := Nat.mul_succ _ _
      refine ⟨u', (tn + ((1 + (1 + 1)) + 1)) + t' + 1,
        .while_true (by rw [hC]; exact one_ne_zero) hbody hex',
        by simp only [List.length_cons]; rw [hmul]; omega,
        fun b hb hb3 => (hnb' b hb hb3).trans (by
          simp [u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            URAMState.spliceShift_eq, hb, Function.update_of_ne hb3]),
        hinv', fun a => ?_⟩
      rw [h3' a]
      have hu4_3 : u4.nMem 3 a = if a = (d k_x).val - 1 then 1 else u.nMem 3 a := by
        simp only [u4, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self, hu3_I, hu3_F]
        by_cases ha : a = (d k_x).val - 1
        · subst ha; simp
        · rw [Function.update_of_ne ha, ite_eq_right ha]
          simp [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
            show (3 : ℕ) < shiftB by omega]
      rw [hu4_3]
      by_cases ha : a = (d k_x).val - 1
      · subst ha; simp [d]
      · have ha' : a ≠ τ₁.nReg (A.outRegs k_x) - 1 := ha
        rw [ite_eq_right ha]
        simp [ha'.symm]
  rcases hdrain τe outs htr σ4 h4_view (by simp [σ4, URAMInstr.step_eq,
    URAMState.setNReg_eq]) hinv_e with
    ⟨σ5, td, hexd, htd, hnb5, hinv5, h3_5⟩
  -- Bound `outs.length ≤ n` using `outs.Nodup` and `omv_case2_ansEnum_iff`
  have hans_char := omv_case2_ansEnum_iff M v Q hno hsjf x y hxy k_x hkx hynfv
    r_xy r_y hr_xy hr_y hne_r a_xy a_y ha_xy ha_y hxy_x hxy_y hy_nx hy_y hx_imp_y
  have houts_len : outs.length ≤ n := by
    let f : ((Fin (arity Q.head) → ℕ+) × BoolSemiring) → ℕ := fun p => (p.1 k_x).val - 1
    have hmap_nd : (outs.map f).Nodup := by
      refine hnd.map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
      rcases (hans_char p₁).mp ((houts_mem p₁).mp hp₁) with ⟨hw1, i₁, _, hd1⟩
      rcases (hans_char p₂).mp ((houts_mem p₂).mp hp₂) with ⟨hw2, i₂, _, hd2⟩
      have h1 : f p₁ = i₁.val := by simp [f, hd1, hkx]
      have h2 : f p₂ = i₂.val := by simp [f, hd2, hkx]
      have hi : i₁ = i₂ := Fin.ext (h1.symm.trans (heq.trans h2))
      exact Prod.ext (hd1.trans (hi ▸ hd2.symm)) (hw1.trans hw2.symm)
    have hsub : (outs.map f).toFinset ⊆ Finset.range n := by
      intro a ha
      rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨p, hp, rfl⟩
      rcases (hans_char p).mp ((houts_mem p).mp hp) with ⟨_, i, _, hd⟩
      have h1 : f p = i.val := by simp [f, hd, hkx]
      rw [h1]; exact Finset.mem_range.mpr i.isLt
    calc outs.length = (outs.map f).length := (List.length_map f).symm
      _ = (outs.map f).toFinset.card := (List.toFinset_card_of_nodup hmap_nd).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  -- Phase 4: delete `v` from `r_y` to restore `db0`
  have h5_0 : σ5.nMem 0 0 = n := by
    rw [hnb5 0 (by omega) (by omega)]
    simp only [σ4, σ3, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
      show (0 : ℕ) < shiftB by omega, ↓reduceIte, (hmem2 0 (by omega)).1, h1_0]
  have h5_2 : ∀ j : Fin n, σ5.nMem 2 j.val = if v j then 1 else 0 := fun j => by
    rw [hnb5 2 (by omega) (by omega)]
    simp only [σ4, σ3, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
      show (2 : ℕ) < shiftB by omega, ↓reduceIte, (hmem2 2 (by omega)).1, h1_2 j]
  rcases omvUpdVecProg_exec L hmax A C_u Inv hn v hu r_y hr_y a_y y false sh shiftB hsh hsB
      dbY hBY σ5 h5_0 h5_2 hinv5 with ⟨σ6, tv2, hex_v2, htv2, hmem6, hinv6⟩
  have hrest : applyUpdates dbY (vecUpdates r_y hr_y y a_y v false) = db0 :=
    applyUpdates_vec_del_restores db0 r_y hr_y y a_y hempty_y v
  have hfull : URAMExec ops
      (omvCase2QueryProg L hmax A k_x r_y hr_y a_y y sh shiftB)
      σ σ6 (1 + (1 + (1 + (1 + (tz + (tv1 + (te + (1 + (td + tv2))))))))) :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq hexz (.seq hex_v1 (.seq hex3 (.seq (.instr _ _) (.seq hexd hex_v2))))))))
  have ht_tot : 1 + (1 + (1 + (1 + (tz + (tv1 + (te + (1 + (td + tv2)))))))) ≤
      (4 * maxRelAr + 2 * C_u + 2 * C_d + 54) * (n + 1) := by
    have h1 : (2 * arity r_y + C_u + 16) * n ≤ (2 * maxRelAr + C_u + 16) * n :=
      Nat.mul_le_mul_right n (by omega)
    have h2 : (C_d + 7) * (outs.length + 1) ≤ (C_d + 7) * (n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 * maxRelAr + C_u + 16) * n + (2 * maxRelAr + C_u + 16) * n +
        (C_d + 7) * (n + 1) + 6 * n + (C_d + 9) * n +
        (4 * maxRelAr + 2 * C_u + C_d + 47) =
        (4 * maxRelAr + 2 * C_u + 2 * C_d + 54) * (n + 1) := by
      have hcd : (C_d + 7) * (n + 1) = (C_d + 7) * n + (C_d + 7) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hcd, Nat.mul_add, Nat.mul_one]
      have hcoef : (2 * maxRelAr + C_u + 16) * n + (2 * maxRelAr + C_u + 16) * n +
          (C_d + 7) * n + 6 * n + (C_d + 9) * n =
          (4 * maxRelAr + 2 * C_u + 2 * C_d + 54) * n := by
        simp only [← Nat.add_mul]; congr 1; omega
      omega
    omega
  refine ⟨σ6, _, hfull, ht_tot, by rw [(hmem6 0 (by omega)).1, h5_0],
    by change Inv ⟨n, hn⟩ db0 (σ6.shiftedView sh shiftB); exact hrest ▸ hinv6, fun i => ?_⟩
  rw [(hmem6 3 (by omega)).1, h3_5 i.val]
  have h4_3 : σ4.nMem 3 i.val = 0 := by
    simp only [σ4, σ3, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
      show (3 : ℕ) < shiftB by omega, ↓reduceIte, (hmem2 3 (by omega)).1, h3_zero i.val i.isLt]
  rw [h4_3]
  simp only [ne_eq, not_true_eq_false, false_or]
  constructor
  · rintro ⟨p, hp, hpi⟩
    rcases (hans_char p).mp ((houts_mem p).mp hp) with ⟨_, i', hMv, hd⟩
    have hi_eq : i' = i := Fin.ext (by
      have h1 : (p.1 k_x).val - 1 = i'.val := by simp [hd, hkx]
      exact h1.symm.trans hpi)
    exact hi_eq ▸ hMv
  · intro hMv
    let d : Fin (arity Q.head) → ℕ+ :=
      fun k => if Q.headVars k = x then ⟨i.val + 1, Nat.succ_pos _⟩ else 1
    have hp : (d, (1 : BoolSemiring)) ∈ outs :=
      (houts_mem (d, 1)).mpr ((hans_char (d, 1)).mpr ⟨rfl, i, hMv, rfl⟩)
    exact ⟨(d, 1), hp, by simp [d, hkx]⟩

/-! ## 4. Inequality-Free Boolean CQ Lower Bound (`theo:cqNotIneq-q-hierarchical-cde-lower`) -/

/-- **Theorem (`theo:cqNotIneq-q-hierarchical-cde-lower`, Berkholz–Keppeler–Schweikardt 2017)**:
Under `OMvConjecture`, every self-join-free, inequality-free CQ `Q` that is
`CQParamBoundedMaintainable` over `BoolSemiring` is q-hierarchical. -/
public theorem theo_cqNotIneq_q_hierarchical_cde_lower (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (hOMv : OMvConjecture)
    (hM : CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q) :
    Q.IsQHierarchical := by
  by_contra hnqh
  rcases hM with ⟨A, C_p, C_u, C_d, Inv, hA⟩
  let sh : ℕ := 2 + maxRelAr + 16
  let shiftB : ℕ := 10
  rcases extract_non_qh_witness hno hsjf hnqh with hcase1 | hcase2
  · rcases hcase1 with ⟨x, y, r_xy, r_x, r_y, hr_xy, hr_x, hr_y, a_xy, a_x, a_y,
      hxy, h12, h13, h23, ha_xy, ha_x, ha_y, hxy_x, hxy_y, hx_x, hx_ny, hy_nx, hy_y⟩
    exact omv_contradiction_from_rounds hOMv L hmax A C_p Inv (fun M_dom => (hA M_dom).1)
      Q x y hxy [r_x, r_y] sh shiftB (by omega) le_rfl
      (omvCase1QueryProg L hmax A r_x r_y hr_x hr_y a_x a_y x y sh shiftB)
      (omvCase1QueryProg_valid L hmax A r_x r_y hr_x hr_y a_x a_y x y sh shiftB)
      (8 * maxRelAr + 4 * C_u + 2 * C_d + 68)
      (fun {n} hn M v σ hn0 hv hinv =>
        omvCase1QueryProg_exec L hmax Q hno hsjf A C_u C_d Inv x y hxy
          r_xy r_x r_y hr_xy hr_x hr_y h12 h13 h23 a_xy a_x a_y ha_xy ha_x ha_y
          hxy_x hxy_y hx_x hx_ny hy_nx hy_y sh shiftB le_rfl le_rfl hn M v
          (hA ⟨n, hn⟩).2.1 (hA ⟨n, hn⟩).2.2.1 (hA ⟨n, hn⟩).2.2.2 σ hn0 hv hinv)
  · rcases hcase2 with ⟨x, y, k_x, r_xy, r_y, hr_xy, hr_y, a_xy, a_y,
      hxy, hkx, hynfv, hne_r, ha_xy, ha_y, hxy_x, hxy_y, hy_nx, hy_y, hx_imp_y⟩
    exact omv_contradiction_from_rounds hOMv L hmax A C_p Inv (fun M_dom => (hA M_dom).1)
      Q x y hxy [r_y] sh shiftB (by omega) le_rfl
      (omvCase2QueryProg L hmax A k_x r_y hr_y a_y y sh shiftB)
      (omvCase2QueryProg_valid L hmax A k_x r_y hr_y a_y y sh shiftB)
      (4 * maxRelAr + 2 * C_u + 2 * C_d + 54)
      (fun {n} hn M v σ hn0 hv hinv =>
        omvCase2QueryProg_exec L hmax Q hno hsjf A C_u C_d Inv x y hxy k_x hkx hynfv
          r_xy r_y hr_xy hr_y hne_r a_xy a_y ha_xy ha_y hxy_x hxy_y hy_nx hy_y hx_imp_y
          sh shiftB le_rfl le_rfl hn M v
          (hA ⟨n, hn⟩).2.1 (hA ⟨n, hn⟩).2.2.1 (hA ⟨n, hn⟩).2.2.2 σ hn0 hv hinv)

end OMvLower


end

end Papers.arxiv_2310_04118
