module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.HEDAGMaxIdx

/-!
# Shared-Wire Arithmetic DAG Realization of `Low` (`Algorithm 3`)

This module compiles Transformations `transS` and `transTL` together with Algorithm 3 (`Low`)
into shared-wire `DagState ℝ ι` builders (`transSDAG`, `transTLDAG`, `lowApproxDAG`) and proves
plaintext evaluation, well-formedness, monotonic extension, exact depth `+ maxIdxDepth`, and both
upper and lower gate-count bounds matching Section 3.1 (`main.tex:730-731`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

private noncomputable def transSStep {ι : Type*} {n : ℕ} (vs : Fin n → ℕ)
    (S' : DagState ℝ ι) (i : Fin n) : DagState ℝ ι × ℕ :=
  let c := S'.allocConst ((i : ℝ) / n)
  c.1.allocAdd (vs i) c.2

private noncomputable def transTLStep {ι : Type*} {n : ℕ} (vs : Fin n → ℕ)
    (S' : DagState ℝ ι) (i : Fin n) : DagState ℝ ι × ℕ :=
  let c1 := S'.allocConst 1
  let a := c1.1.allocAdd (vs i) c1.2
  a.1.allocSmul (1 / 2) a.2

/-- Transformation `transS v_i = v_i + i / n` in a shared `DagState`. -/
noncomputable def transSDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ) :
    DagState ℝ ι × (Fin n → ℕ) :=
  mapFinDAG S n (transSStep vs)

/-- Transformation `transTL v_i = (1 / 2) * (v_i + 1)` in a shared `DagState`. -/
noncomputable def transTLDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ) :
    DagState ℝ ι × (Fin n → ℕ) :=
  mapFinDAG S n (transTLStep vs)

private lemma transSDAG_spec {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ i : Fin n, vs i < S.gates.length) :
    S.Extends (transSDAG S n vs).1 ∧
      (∀ i : Fin n, (transSDAG S n vs).2 i < (transSDAG S n vs).1.gates.length) ∧
      (S.Wf → (transSDAG S n vs).1.Wf) ∧
      (∀ x (i : Fin n),
        (transSDAG S n vs).1.evalWire x ((transSDAG S n vs).2 i) =
          transS (fun j ↦ S.evalWire x (vs j)) i) ∧
      (∀ i : Fin n,
        (transSDAG S n vs).1.wireDepth ((transSDAG S n vs).2 i) = S.wireDepth (vs i)) ∧
      (transSDAG S n vs).1.maxGateDepth = S.maxGateDepth ∧
      (transSDAG S n vs).1.dagMulCount ≤ S.dagMulCount ∧
      (transSDAG S n vs).1.dagSmulCount = S.dagSmulCount ∧
      (transSDAG S n vs).1.dagAddCount = S.dagAddCount + n := by
  rw [transSDAG]
  have hExt : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (transSStep vs S' i).1 :=
    fun _ _ _ ↦ (extends_allocConst _ _).trans (extends_allocAdd _ _ _)
  have hlt : ∀ S' (i : Fin n), S.Extends S' →
      (transSStep vs S' i).2 < (transSStep vs S' i).1.gates.length :=
    fun _ _ _ ↦ allocAdd_wire_lt _ _ _
  refine ⟨extends_mapFinDAG S n _ hExt, wire_lt_mapFinDAG S n _ hExt hlt, fun hS ↦
    wf_mapFinDAG hS n _ hExt (fun S' i hE hS' ↦ wf_allocAdd (wf_allocConst hS' _)
      (lt_of_lt_of_le (hvs i) (hE.trans (extends_allocConst _ _)).length_le)
      (allocConst_wire_lt _ _)), fun x i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · refine evalWire_mapFinDAG S n _ hExt hlt x _ (fun S' k hE ↦ ?_) i
    rw [transSStep]
    rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add,
      evalWire_of_extends (hE.trans (extends_allocConst _ _)) x (hvs k)]
    rw [allocConst_eq, evalWire_pushGate_self, DagGate.eval_const, transS_apply]
  · refine wireDepth_mapFinDAG S n _ hExt hlt (fun j ↦ S.wireDepth (vs j)) (fun S' k hE ↦ ?_) i
    rw [transSStep]
    rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
      wireDepth_of_extends (hE.trans (extends_allocConst _ _)) (hvs k)]
    rw [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const, Nat.max_zero]
  · rw [maxGateDepth_mapFinDAG S n _ hExt (fun j ↦ S.wireDepth (vs j))]
    · apply max_eq_left; rw [Finset.sup_le_iff]; intro j _; exact S.wireDepth_le_maxGateDepth _
    · intro S' k hE; rw [transSStep]
      rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
        wireDepth_of_extends (hE.trans (extends_allocConst _ _)) (hvs k)]
      simp only [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const, Nat.max_zero,
        maxGateDepth_pushGate]
      have := S.wireDepth_le_maxGateDepth (vs k); have := maxGateDepth_mono hE; omega
  · have hC := counts_mapFinDAG S n _ hExt 0 0 1
      (fun _ _ _ ↦ by simp [transSStep]) (fun _ _ _ ↦ by simp [transSStep])
      (fun _ _ _ ↦ by simp [transSStep])
    simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] using hC

private lemma transTLDAG_spec {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ i : Fin n, vs i < S.gates.length) :
    S.Extends (transTLDAG S n vs).1 ∧
      (∀ i : Fin n, (transTLDAG S n vs).2 i < (transTLDAG S n vs).1.gates.length) ∧
      (S.Wf → (transTLDAG S n vs).1.Wf) ∧
      (∀ x (i : Fin n),
        (transTLDAG S n vs).1.evalWire x ((transTLDAG S n vs).2 i) =
          transTL (fun j ↦ S.evalWire x (vs j)) i) ∧
      (∀ i : Fin n,
        (transTLDAG S n vs).1.wireDepth ((transTLDAG S n vs).2 i) = S.wireDepth (vs i)) ∧
      (transTLDAG S n vs).1.maxGateDepth = S.maxGateDepth ∧
      (transTLDAG S n vs).1.dagMulCount ≤ S.dagMulCount ∧
      (transTLDAG S n vs).1.dagSmulCount = S.dagSmulCount + n ∧
      (transTLDAG S n vs).1.dagAddCount = S.dagAddCount + n := by
  rw [transTLDAG]
  have hExt : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (transTLStep vs S' i).1 :=
    fun _ _ _ ↦
      (extends_allocConst _ _).trans ((extends_allocAdd _ _ _).trans (extends_allocSmul _ _ _))
  have hlt : ∀ S' (i : Fin n), S.Extends S' →
      (transTLStep vs S' i).2 < (transTLStep vs S' i).1.gates.length :=
    fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  refine ⟨extends_mapFinDAG S n _ hExt, wire_lt_mapFinDAG S n _ hExt hlt, fun hS ↦
    wf_mapFinDAG hS n _ hExt (fun S' i hE hS' ↦ wf_allocSmul
      (wf_allocAdd (wf_allocConst hS' _)
        (lt_of_lt_of_le (hvs i) (hE.trans (extends_allocConst _ _)).length_le)
        (allocConst_wire_lt _ _))
      _ (allocAdd_wire_lt _ _ _)), fun x i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · refine evalWire_mapFinDAG S n _ hExt hlt x _ (fun S' k hE ↦ ?_) i
    rw [transTLStep]
    rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul]
    rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add,
      evalWire_of_extends (hE.trans (extends_allocConst _ _)) x (hvs k)]
    rw [allocConst_eq, evalWire_pushGate_self, DagGate.eval_const, transTL_apply]; ring
  · refine wireDepth_mapFinDAG S n _ hExt hlt (fun j ↦ S.wireDepth (vs j)) (fun S' k hE ↦ ?_) i
    rw [transTLStep]
    rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul]
    rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
      wireDepth_of_extends (hE.trans (extends_allocConst _ _)) (hvs k)]
    rw [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const, Nat.max_zero]
  · rw [maxGateDepth_mapFinDAG S n _ hExt (fun j ↦ S.wireDepth (vs j))]
    · apply max_eq_left; rw [Finset.sup_le_iff]; intro j _; exact S.wireDepth_le_maxGateDepth _
    · intro S' k hE; rw [transTLStep]
      rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul]
      simp only [allocAdd_eq, allocConst_eq, wireDepth_pushGate_self, maxGateDepth_pushGate,
        DagGate.depth_add, DagGate.depth_const, Nat.max_zero]
      rw [wireDepth_of_extends (hE.trans (extends_pushGate S' (.const 1))) (hvs k)]
      have := S.wireDepth_le_maxGateDepth (vs k); have := maxGateDepth_mono hE; omega
  · have hC := counts_mapFinDAG S n _ hExt 0 1 1
      (fun _ _ _ ↦ by simp [transTLStep]) (fun _ _ _ ↦ by simp [transTLStep])
      (fun _ _ _ ↦ by simp [transTLStep])
    simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] using hC

private noncomputable def lowApproxPre {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ)
    (d d' m t : ℕ) : DagState ℝ ι × (Fin n → ℕ) :=
  let sVec := transSDAG S n vs
  let tlVec := transTLDAG sVec.1 n sVec.2
  maxIdxApproxDAG tlVec.1 n d d' m t tlVec.2

private lemma extends_lowApproxPre {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ)
    (d d' m t : ℕ) : S.Extends (lowApproxPre S n vs d d' m t).1 := by
  rw [lowApproxPre, transSDAG, transTLDAG]
  exact (extends_mapFinDAG _ _ _ fun _ _ _ ↦
      (extends_allocConst _ _).trans (extends_allocAdd _ _ _)).trans
    ((extends_mapFinDAG _ _ _ fun _ _ _ ↦ (extends_allocConst _ _).trans
        ((extends_allocAdd _ _ _).trans (extends_allocSmul _ _ _))).trans
      (extends_maxIdxApproxDAG _ n d d' m t _))

private lemma lowApproxPre_spec {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) :
    let mVec := lowApproxPre S n vs d d' m t
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (vs j)
    (∀ i : Fin n, mVec.2 i < mVec.1.gates.length) ∧
      (S.Wf → mVec.1.Wf) ∧
      (∀ x (i : Fin n), mVec.1.evalWire x (mVec.2 i) =
        maxIdxApprox (transTL (transS (fun j ↦ S.evalWire x (vs j)))) d d' m t i) ∧
      (2 ≤ n → 1 ≤ m →
        (∀ i : Fin n, mVec.1.wireDepth (mVec.2 i) = sup + maxIdxDepth n d d' m t) ∧
          mVec.1.maxGateDepth = max S.maxGateDepth (sup + maxIdxDepth n d d' m t)) ∧
      (n ≤ 1 →
        (∀ i : Fin n, mVec.1.wireDepth (mVec.2 i) = 0) ∧
          mVec.1.maxGateDepth = S.maxGateDepth) := by
  change (∀ i : Fin n, (lowApproxPre S n vs d d' m t).2 i <
      (lowApproxPre S n vs d d' m t).1.gates.length) ∧
    (S.Wf → (lowApproxPre S n vs d d' m t).1.Wf) ∧
    (∀ x (i : Fin n), (lowApproxPre S n vs d d' m t).1.evalWire x
      ((lowApproxPre S n vs d d' m t).2 i) =
      maxIdxApprox (transTL (transS (fun j ↦ S.evalWire x (vs j)))) d d' m t i) ∧
    (2 ≤ n → 1 ≤ m → (∀ i : Fin n, (lowApproxPre S n vs d d' m t).1.wireDepth
        ((lowApproxPre S n vs d d' m t).2 i) =
        (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (vs j)) +
          maxIdxDepth n d d' m t) ∧
      (lowApproxPre S n vs d d' m t).1.maxGateDepth =
        max S.maxGateDepth ((Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦
          S.wireDepth (vs j)) + maxIdxDepth n d d' m t)) ∧
    (n ≤ 1 → (∀ i : Fin n, (lowApproxPre S n vs d d' m t).1.wireDepth
        ((lowApproxPre S n vs d d' m t).2 i) = 0) ∧
      (lowApproxPre S n vs d d' m t).1.maxGateDepth = S.maxGateDepth)
  rw [lowApproxPre]
  set sVec := transSDAG S n vs
  set tlVec := transTLDAG sVec.1 n sVec.2
  obtain ⟨_, hsLt, hsWf, hsEv, hsD, hsMax, _⟩ := transSDAG_spec S n hvs
  obtain ⟨_, htlLt, htlWf, htlEv, htlD, htlMax, _⟩ := transTLDAG_spec sVec.1 n hsLt
  obtain ⟨hmLt, hmWf⟩ := wf_lt_maxIdxApproxDAG tlVec.1 n d d' m t htlLt
  refine ⟨hmLt, fun hS ↦ hmWf (htlWf (hsWf hS)), fun x i ↦ ?_, fun hn hm ↦ ?_, fun hn ↦ ?_⟩
  · rw [evalWire_maxIdxApproxDAG tlVec.1 n d d' m t htlLt x i]
    congr 1; ext j; rw [htlEv x j]; congr 1; ext k; exact hsEv x k
  · obtain ⟨hmD, hmMax⟩ := depth_maxIdxApproxDAG tlVec.1 hn d d' hm t htlLt
    have hsup : Finset.sup Finset.univ (fun j : Fin n ↦ tlVec.1.wireDepth (tlVec.2 j)) =
        Finset.sup Finset.univ fun j ↦ S.wireDepth (vs j) := by
      congr 1; ext j; rw [htlD j, hsD j]
    change tlVec.1.maxGateDepth = sVec.1.maxGateDepth at htlMax
    change sVec.1.maxGateDepth = S.maxGateDepth at hsMax
    rw [hsup] at hmD hmMax; rw [htlMax, hsMax] at hmMax
    exact ⟨hmD, hmMax⟩
  · obtain ⟨hmD, hmMax⟩ := depth_maxIdxApproxDAG_le_one tlVec.1 hn d d' m t tlVec.2
    change tlVec.1.maxGateDepth = sVec.1.maxGateDepth at htlMax
    change sVec.1.maxGateDepth = S.maxGateDepth at hsMax
    exact ⟨hmD, hmMax.trans (htlMax.trans hsMax)⟩

private lemma lowApproxPre_counts {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (lowApproxPre S n vs d d' m t).1.dagMulCount ≤
        S.dagMulCount + (2 * d' + (n - 1) + t * (2 * n * Nat.log 2 m + 2 * d + (n - 1))) ∧
      (lowApproxPre S n vs d d' m t).1.dagSmulCount ≤ S.dagSmulCount + 2 * n ∧
      (lowApproxPre S n vs d d' m t).1.dagAddCount ≤
        S.dagAddCount + (4 * n + d' + t * (2 * n + d)) := by
  rw [lowApproxPre]
  obtain ⟨_, hsLt, _, _, _, _, hsM, hsS, hsA⟩ := transSDAG_spec S n hvs
  obtain ⟨_, _, _, _, _, _, htlM, htlS, htlA⟩ :=
    transTLDAG_spec (transSDAG S n vs).1 n hsLt
  obtain ⟨hmM, hmS, hmA⟩ :=
    counts_maxIdxApproxDAG (transTLDAG (transSDAG S n vs).1 n (transSDAG S n vs).2).1
      hn d d' hm t (transTLDAG (transSDAG S n vs).1 n (transSDAG S n vs).2).2
  omega

private lemma lowApproxPre_ge {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) :
    S.dagMulCount ≤ (lowApproxPre S n vs d d' m t).1.dagMulCount ∧
      S.dagSmulCount + n ≤ (lowApproxPre S n vs d d' m t).1.dagSmulCount ∧
      S.dagAddCount + 2 * n ≤ (lowApproxPre S n vs d d' m t).1.dagAddCount := by
  rw [lowApproxPre]
  obtain ⟨hsExt, hsLt, _, _, _, _, _, hsS, hsA⟩ := transSDAG_spec S n hvs
  obtain ⟨htlExt, _, _, _, _, _, _, htlS, htlA⟩ :=
    transTLDAG_spec (transSDAG S n vs).1 n hsLt
  have hmExt := extends_maxIdxApproxDAG
    (transTLDAG (transSDAG S n vs).1 n (transSDAG S n vs).2).1 n d d' m t
    (transTLDAG (transSDAG S n vs).1 n (transSDAG S n vs).2).2
  have hm_ge := dagMulCount_mono (hsExt.trans (htlExt.trans hmExt))
  have hs_ge := dagSmulCount_mono hmExt
  have ha_ge := dagAddCount_mono hmExt
  omega

/-- Full `Low` approximation (`Algorithm 3`) in a shared `DagState`. -/
noncomputable def lowApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ)
    (d d' m t : ℕ) : DagState ℝ ι × ℕ :=
  let mVec := lowApproxPre S n vs d d' m t
  let scaled := mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)
  sumFinDAG scaled.1 n scaled.2

/-- `lowApproxDAG` extends `S`. -/
theorem extends_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) (vs : Fin n → ℕ)
    (d d' m t : ℕ) : S.Extends (lowApproxDAG S n vs d d' m t).1 := by
  rw [lowApproxDAG]
  exact (extends_lowApproxPre S n vs d d' m t).trans
    ((extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocSmul _ _ _).trans (extends_sumFinDAG _ n _))

/-- Well-formedness and output-wire bound for `lowApproxDAG`. -/
theorem wf_lt_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) :
    (lowApproxDAG S n vs d d' m t).2 < (lowApproxDAG S n vs d d' m t).1.gates.length ∧
      (S.Wf → (lowApproxDAG S n vs d d' m t).1.Wf) := by
  rw [lowApproxDAG]
  obtain ⟨hmLt, hmWf, _⟩ := lowApproxPre_spec S n hvs d d' m t
  set mVec := lowApproxPre S n vs d d' m t
  have hscExt : ∀ S' (i : Fin n), mVec.1.Extends S' →
      S'.Extends (S'.allocSmul (i : ℝ) (mVec.2 i)).1 := fun _ _ _ ↦ extends_allocSmul _ _ _
  have hscLt := wire_lt_mapFinDAG mVec.1 n _ hscExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  refine ⟨wire_lt_sumFinDAG _ hscLt, fun hS ↦ (wf_sumFinDAG ?_ hscLt).1⟩
  exact wf_mapFinDAG (hmWf hS) n _ hscExt fun S' i hE hS' ↦
    wf_allocSmul hS' _ (lt_of_lt_of_le (hmLt i) hE.length_le)

/-- Plaintext evaluation of `lowApproxDAG` yields `lowApprox (fun j ↦ S.evalWire x (vs j)) ...`. -/
theorem evalWire_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) (x : ι → ℝ) :
    (lowApproxDAG S n vs d d' m t).1.evalWire x (lowApproxDAG S n vs d d' m t).2 =
      lowApprox (fun j ↦ S.evalWire x (vs j)) d d' m t := by
  rw [lowApproxDAG, lowApprox_eq]
  obtain ⟨hmLt, _, hmEv, _⟩ := lowApproxPre_spec S n hvs d d' m t
  set mVec := lowApproxPre S n vs d d' m t
  have hscExt : ∀ S' (i : Fin n), mVec.1.Extends S' →
      S'.Extends (S'.allocSmul (i : ℝ) (mVec.2 i)).1 := fun _ _ _ ↦ extends_allocSmul _ _ _
  have hscLt := wire_lt_mapFinDAG mVec.1 n _ hscExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  rw [evalWire_sumFinDAG _ x hscLt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact evalWire_mapFinDAG mVec.1 n _ hscExt (fun _ _ _ ↦ allocSmul_wire_lt _ _ _) x _
    (fun S' k hE ↦ by
      rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul,
        evalWire_of_extends hE x (hmLt k), hmEv x k]) i

/-- Exact wire depth and maximum gate depth of `lowApproxDAG` for `2 ≤ n` and `1 ≤ m`. -/
theorem depth_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 2 ≤ n) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (vs j)
    (lowApproxDAG S n vs d d' m t).1.wireDepth (lowApproxDAG S n vs d d' m t).2 =
        sup + maxIdxDepth n d d' m t ∧
      (lowApproxDAG S n vs d d' m t).1.maxGateDepth =
        max S.maxGateDepth (sup + maxIdxDepth n d d' m t) := by
  intro sup; rw [lowApproxDAG]
  obtain ⟨hmLt, _, _, hD2, _⟩ := lowApproxPre_spec S n hvs d d' m t
  obtain ⟨hmD, hmMax⟩ := hD2 hn hm
  set mVec := lowApproxPre S n vs d d' m t
  set scaled := mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)
  have hscExt : ∀ S' (i : Fin n), mVec.1.Extends S' →
      S'.Extends (S'.allocSmul (i : ℝ) (mVec.2 i)).1 := fun _ _ _ ↦ extends_allocSmul _ _ _
  have hscLt := wire_lt_mapFinDAG mVec.1 n _ hscExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  have hscD : ∀ i : Fin n, scaled.1.wireDepth (scaled.2 i) = sup + maxIdxDepth n d d' m t :=
    fun i ↦ wireDepth_mapFinDAG mVec.1 n _ hscExt (fun _ _ _ ↦ allocSmul_wire_lt _ _ _) _
      (fun S' k hE ↦ by
        rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul,
          wireDepth_of_extends hE (hmLt k), hmD k]) i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hscMax : scaled.1.maxGateDepth =
      max S.maxGateDepth (sup + maxIdxDepth n d d' m t) := by
    rw [maxGateDepth_mapFinDAG mVec.1 n _ hscExt (fun _ ↦ sup + maxIdxDepth n d d' m t)]
    · change mVec.1.maxGateDepth = max S.maxGateDepth (sup + maxIdxDepth n d d' m t) at hmMax
      rw [Finset.sup_const hne, hmMax]; omega
    · intro S' k hE
      rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul,
        wireDepth_of_extends hE (hmLt k), hmD k, max_comm]
  have hscSup : Finset.sup Finset.univ (fun i ↦ scaled.1.wireDepth (scaled.2 i)) =
      sup + maxIdxDepth n d d' m t := by
    simp only [hscD, Finset.sup_const hne]
  refine ⟨?_, ?_⟩
  · rw [wireDepth_sumFinDAG scaled.1 hscLt]
    exact hscSup
  · rw [maxGateDepth_sumFinDAG scaled.1 hscLt]
    change max scaled.1.maxGateDepth
      (Finset.sup Finset.univ fun i ↦ scaled.1.wireDepth (scaled.2 i)) = _
    rw [hscSup, hscMax]; omega

/-- Depth of `lowApproxDAG` when `n ≤ 1`. -/
theorem depth_lowApproxDAG_le_one {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : n ≤ 1)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) :
    (lowApproxDAG S n vs d d' m t).1.wireDepth (lowApproxDAG S n vs d d' m t).2 = 0 ∧
      (lowApproxDAG S n vs d d' m t).1.maxGateDepth = S.maxGateDepth := by
  rw [lowApproxDAG]
  obtain ⟨hmLt, _, _, _, hD1⟩ := lowApproxPre_spec S n hvs d d' m t
  obtain ⟨hmD, hmMax⟩ := hD1 hn
  set mVec := lowApproxPre S n vs d d' m t
  have hscExt : ∀ S' (i : Fin n), mVec.1.Extends S' →
      S'.Extends (S'.allocSmul (i : ℝ) (mVec.2 i)).1 := fun _ _ _ ↦ extends_allocSmul _ _ _
  have hscLt := wire_lt_mapFinDAG mVec.1 n _ hscExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  have hscD : ∀ i : Fin n,
      (mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)).1.wireDepth
        ((mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)).2 i) = 0 :=
    fun i ↦ wireDepth_mapFinDAG mVec.1 n _ hscExt (fun _ _ _ ↦ allocSmul_wire_lt _ _ _) _
      (fun S' k hE ↦ by
        rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul,
          wireDepth_of_extends hE (hmLt k), hmD k]) i
  have hsup0 : Finset.sup (Finset.univ : Finset (Fin n)) (fun i ↦
      (mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)).1.wireDepth
        ((mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)).2 i)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mpr fun i _ ↦ (hscD i).le)
  have hscMax : (mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)).1.maxGateDepth =
      S.maxGateDepth := by
    rw [maxGateDepth_mapFinDAG mVec.1 n _ hscExt (fun _ ↦ 0)]
    · rw [hmMax]; cases n with
      | zero => simp
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
        rw [Finset.sup_const hne, Nat.max_zero]
    · intro S' k hE
      rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul,
        wireDepth_of_extends hE (hmLt k), hmD k, Nat.zero_max, Nat.max_zero]
  refine ⟨?_, ?_⟩
  · rw [wireDepth_sumFinDAG _ hscLt]; exact hsup0
  · rw [maxGateDepth_sumFinDAG _ hscLt, hsup0, hscMax, Nat.max_zero]

/-- Gate count bounds for `lowApproxDAG` (`1 ≤ n`, `1 ≤ m`). -/
theorem counts_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (lowApproxDAG S n vs d d' m t).1.dagMulCount ≤
        S.dagMulCount + (2 * d' + (n - 1) + t * (2 * n * Nat.log 2 m + 2 * d + (n - 1))) ∧
      (lowApproxDAG S n vs d d' m t).1.dagSmulCount ≤ S.dagSmulCount + 3 * n ∧
      (lowApproxDAG S n vs d d' m t).1.dagAddCount ≤
        S.dagAddCount + (5 * n - 1 + d' + t * (2 * n + d)) := by
  rw [lowApproxDAG]
  obtain ⟨hmM, hmS, hmA⟩ := lowApproxPre_counts S hn hvs d d' hm t
  set mVec := lowApproxPre S n vs d d' m t
  set scaled := mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)
  have hscC := counts_mapFinDAG mVec.1 n (fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i))
    (fun _ _ _ ↦ extends_allocSmul _ _ _) 0 1 0
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hsumC := counts_sumFinDAG scaled.1 n scaled.2
  change scaled.1.dagMulCount ≤ mVec.1.dagMulCount + n * 0 ∧
    scaled.1.dagSmulCount = mVec.1.dagSmulCount + n * 1 ∧
    scaled.1.dagAddCount = mVec.1.dagAddCount + n * 0 at hscC
  omega

/-- Total operation count bound for `lowApproxDAG` (`O(n + d' + t (d + n log m))`, `main.tex:731`).
-/
theorem opCount_lowApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (lowApproxDAG S n vs d d' m t).1.dagOpCount ≤
      S.dagOpCount + (9 * n + 3 * d' + t * (3 * d + 2 * n * Nat.log 2 m + 3 * n)) := by
  obtain ⟨c1, c2, c3⟩ := counts_lowApproxDAG S hn hvs d d' hm t
  rw [dagOpCount_def, dagOpCount_def]
  have hmul : t * (2 * n * Nat.log 2 m + 2 * d + (n - 1)) + t * (2 * n + d) ≤
      t * (3 * d + 2 * n * Nat.log 2 m + 3 * n) :=
    (Nat.mul_add t _ _).symm.trans_le (Nat.mul_le_mul_left t (by omega))
  omega

/-- Lower bound on `lowApproxDAG` gate count (`4 * n ≤` added operations from `transSDAG`,
`transTLDAG`, and index scaling), establishing linear dependence on row dimension `n`. -/
theorem opCount_lowApproxDAG_ge {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (d d' m t : ℕ) :
    S.dagOpCount + 4 * n ≤ (lowApproxDAG S n vs d d' m t).1.dagOpCount := by
  rw [lowApproxDAG]
  obtain ⟨hm_ge, hs_ge0, ha_ge0⟩ := lowApproxPre_ge S n hvs d d' m t
  set mVec := lowApproxPre S n vs d d' m t
  set scaled := mapFinDAG mVec.1 n fun S' i ↦ S'.allocSmul (i : ℝ) (mVec.2 i)
  have hExt : scaled.1.Extends (sumFinDAG scaled.1 n scaled.2).1 :=
    extends_sumFinDAG scaled.1 n scaled.2
  have hExt1 : mVec.1.Extends (sumFinDAG scaled.1 n scaled.2).1 :=
    (extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocSmul _ _ _).trans hExt
  have hscC := counts_mapFinDAG mVec.1 n (fun S' (i : Fin n) ↦ S'.allocSmul (i : ℝ) (mVec.2 i))
    (fun _ _ _ ↦ extends_allocSmul _ _ _) 0 1 0
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hm_ge' := dagMulCount_mono hExt1
  have hs_ge' := dagSmulCount_mono hExt
  have ha_ge' := dagAddCount_mono hExt1
  change scaled.1.dagMulCount ≤ mVec.1.dagMulCount + n * 0 ∧
    scaled.1.dagSmulCount = mVec.1.dagSmulCount + n * 1 ∧
    scaled.1.dagAddCount = mVec.1.dagAddCount + n * 0 at hscC
  rw [dagOpCount_def, dagOpCount_def]
  omega

end DagState

end

end Papers.arxiv_2307_01923
