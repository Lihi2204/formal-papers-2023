module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2301_04090.InapproxReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Inapproximability and `NP`-Completeness of `NMIN-FPE` (Theorem 4.1)

This module completes Theorem 4.1 (`thm:hard-to-approx`, `main.tex:338-413`) on the encoded
`Cslib.Complexity` machine model:
- `IsBipartiteApproxAlgo` and `IsApproxAlgo`: polynomial-time `n^{1 - ε}`-approximation algorithms
  for `NMIN-FPE` on bipartite and general graphs.
- `computableInPolyTime_mvcToSyDS`: polynomial-time computability of the reduction.
- `nmin_fpe_bipartite_inapprox` and `nmin_fpe_inapprox`: existence of a polynomial-time
  `n^{1 - ε}`-approximation algorithm for any `ε > 0` implies `P = NP`.
- `nmin_fpe_mem_NP`, `bipartite_nmin_fpe_npHard`, `nmin_fpe_npComplete`: `NP`-completeness.
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Approximation Algorithm Predicates -/

/-- A polynomial-time `n^{1 - ε}`-approximation algorithm for bipartite `NMIN-FPE`: computable in
polynomial time on `SyDSInstance`, returning for every bipartite instance admitting a nontrivial
fixed point a list of active vertices forming a nontrivial fixed point whose Hamming weight is at
most `n^{1 - ε} · H(C)` for every nontrivial fixed point `C` (`main.tex:338-340`). -/
@[expose]
def IsBipartiteApproxAlgo (ε : ℝ) (A : SyDSInstance → List ℕ) : Prop :=
  ComputableInPolyTime A encSyDS (encList encNat) ∧
  ∀ S : SyDSInstance, S.graph.induced.IsBipartite → S.HasNontrivialFixedPoint →
    S.toThreshSyDS.IsNontrivialFixedPoint (S.configOfList (A S)) ∧
    ∀ C, S.toThreshSyDS.IsNontrivialFixedPoint C →
      (hammingWeight (S.configOfList (A S)) : ℝ) ≤
        (S.numVertices : ℝ) ^ (1 - ε) * (hammingWeight C : ℝ)

/-- A polynomial-time `n^{1 - ε}`-approximation algorithm for general `NMIN-FPE`. -/
@[expose]
def IsApproxAlgo (ε : ℝ) (A : SyDSInstance → List ℕ) : Prop :=
  ComputableInPolyTime A encSyDS (encList encNat) ∧
  ∀ S : SyDSInstance, S.HasNontrivialFixedPoint →
    S.toThreshSyDS.IsNontrivialFixedPoint (S.configOfList (A S)) ∧
    ∀ C, S.toThreshSyDS.IsNontrivialFixedPoint C →
      (hammingWeight (S.configOfList (A S)) : ℝ) ≤
        (S.numVertices : ℝ) ^ (1 - ε) * (hammingWeight C : ℝ)

/-- Any general approximation algorithm restricts to a bipartite approximation algorithm. -/
theorem IsApproxAlgo.toBipartite {ε : ℝ} {A : SyDSInstance → List ℕ} (hA : IsApproxAlgo ε A) :
    IsBipartiteApproxAlgo ε A :=
  ⟨hA.1, fun S _ hnt => hA.2 S hnt⟩

/-- If `ε ≥ 1`, an `n^{1 - ε}`-approximation algorithm is also an `n^{1 - 1/2}`-approximation
algorithm (`main.tex:412`). -/
theorem IsBipartiteApproxAlgo.mono_of_ge_one {ε : ℝ} {A : SyDSInstance → List ℕ}
    (hε : 1 ≤ ε) (hA : IsBipartiteApproxAlgo ε A) :
    IsBipartiteApproxAlgo (1 / 2 : ℝ) A := by
  refine ⟨hA.1, fun S hbip hnt => ?_⟩
  obtain ⟨hfp, hbound⟩ := hA.2 S hbip hnt
  refine ⟨hfp, fun C hC => (hbound C hC).trans ?_⟩
  have hn1 : 1 ≤ S.numVertices := by
    have h1 := hC.2
    have h2 := hammingWeight_le_card C
    rw [S.graph.card_vertexSubtype, ← S.graph.length_distinctVertices] at h2
    exact h1.trans h2
  have hn1' : (1 : ℝ) ≤ (S.numVertices : ℝ) := by exact_mod_cast hn1
  have hpow : (S.numVertices : ℝ) ^ (1 - ε) ≤ (S.numVertices : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)

/-! ### Main Inapproximability Theorem (Theorem 4.1) -/

/-- Core `0 < ε < 1` case of Theorem 4.1: any polynomial-time `n^{1 - ε}`-approximation algorithm
for bipartite `NMIN-FPE` places `VertexCover` in `P`. -/
private theorem vertexCover_mem_P_of_bipartiteApprox {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : SyDSInstance → List ℕ} (hA : IsBipartiteApproxAlgo ε A) :
    VertexCover ∈ Cslib.Complexity.P encVertexCoverInstance := by
  let t : ℕ := Nat.ceil (2 / ε)
  let dec : VertexCoverInstance → Bool := fun M =>
    let S := mvcToSyDS t M
    let out := A S
    let hw := S.graph.distinctVertices.countP fun v => decide (v ∈ out)
    decide (M.k ≤ M.graph.distinctVertices.length) && decide (hw < mvcBeta t M.graph)
  refine ⟨dec, ?_, ?_⟩
  · have hS : ComputableInPolyTime (mvcToSyDS t) encVertexCoverInstance encSyDS :=
      computableInPolyTime_mvcToSyDS t
    have hout : ComputableInPolyTime (fun M => A (mvcToSyDS t M))
        encVertexCoverInstance (encList encNat) := hA.1.comp hS
    have hhw : ComputableInPolyTime
        (fun M => (mvcToSyDS t M).graph.distinctVertices.countP fun v =>
          decide (v ∈ A (mvcToSyDS t M)))
        encVertexCoverInstance encUnary := by
      refine ComputableInPolyTime.countPWithInput (encA := encNat) (by fun_prop) ?_
      exact ComputableInPolyTime.decide_mem (encA := encNat)
        (hout.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hk_le : ComputableInPolyTime
        (fun M : VertexCoverInstance => decide (M.k ≤ M.graph.distinctVertices.length))
        encVertexCoverInstance encBool :=
      ComputableInPolyTime.binary_le' (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    have hlt : ComputableInPolyTime
        (fun M : VertexCoverInstance =>
          decide (((mvcToSyDS t M).graph.distinctVertices.countP fun v =>
            decide (v ∈ A (mvcToSyDS t M))) < mvcBeta t M.graph))
        encVertexCoverInstance encBool :=
      ComputableInPolyTime.unary_lt.comp (hhw.prod (by fun_prop))
    exact ComputableInPolyTime.bool_and' hk_le hlt
  · intro M
    simp only [dec, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : M.k ≤ M.graph.distinctVertices.length
    · simp only [hk, true_and]
      set S := mvcToSyDS t M
      set G' := connectSimpleGraph M.graph
      set β := mvcBeta t M.graph
      set α := mvcAlpha M.graph
      obtain ⟨e, hadj, hthr⟩ := mvcToSyDS_equiv t M
      have hβ1 : 1 ≤ β := one_le_mvcBeta t M.graph
      have hnt : S.HasNontrivialFixedPoint := by
        have hk' : M.k + 1 ≤ Fintype.card (Fin (M.graph.distinctVertices.length + 2)) + 1 := by
          rw [Fintype.card_fin]; omega
        have hall := inapproxSyDS_allOnes_isNontrivialFixedPoint G' β hk' hβ1
        refine ⟨(fun _ => true) ∘ e, ?_⟩
        exact (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr _).2 hall
      obtain ⟨hAfp, hAbound⟩ := hA.2 S (mvcToSyDS_isBipartite t M) hnt
      have hhw_eq : S.graph.distinctVertices.countP (fun v => decide (v ∈ A S)) =
          hammingWeight (S.configOfList (A S)) :=
        (S.hammingWeight_configOfList (A S)).symm
      rw [hhw_eq, mem_VertexCover_iff_connectSimpleGraph hk]
      constructor
      · rintro ⟨T, hTvc, hTcard⟩
        obtain ⟨C, hCfp, hChw⟩ := inapproxSyDS_has_small_fp_of_vc G' β hTvc hTcard
        have hCfp' : S.toThreshSyDS.IsNontrivialFixedPoint (C ∘ e) :=
          (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr C).2 hCfp
        have hbound := hAbound (C ∘ e) hCfp'
        rw [hammingWeight_comp_equiv, hChw] at hbound
        have hcardE : G'.edgeFinset.card = (connectEdges M.graph).length :=
          card_connectSimpleGraph_edgeFinset M.graph
        have hCleα : G'.edgeFinset.card + T.card + 1 ≤ α := by
          rw [hcardE]
          have h1 := card_connectEdges_add_le_mvcAlpha hk
          omega
        have hCleα' : ((G'.edgeFinset.card + T.card + 1 : ℕ) : ℝ) ≤ (α : ℝ) := by
          exact_mod_cast hCleα
        have hgap := inapprox_gap_lt hε0 hε1 (α := α) (two_le_mvcAlpha M.graph)
        have hnumV : S.numVertices = α + β + 1 := numVertices_mvcToSyDS t M
        have hlt_real : (hammingWeight (S.configOfList (A S)) : ℝ) < (β : ℝ) := by
          calc (hammingWeight (S.configOfList (A S)) : ℝ)
              ≤ (S.numVertices : ℝ) ^ (1 - ε) * ((G'.edgeFinset.card + T.card + 1 : ℕ) : ℝ) :=
                hbound
            _ ≤ (S.numVertices : ℝ) ^ (1 - ε) * (α : ℝ) :=
                mul_le_mul_of_nonneg_left hCleα' (by positivity)
            _ = ((α + β + 1 : ℕ) : ℝ) ^ (1 - ε) * (α : ℝ) := by rw [hnumV]
            _ < (β : ℝ) := by
                rw [show β = α ^ Nat.ceil (2 / ε) from mvcBeta_eq_pow t M.graph]
                exact hgap
        exact_mod_cast hlt_real
      · intro hlt
        by_contra hnovc
        push Not at hnovc
        have hAfp' : (inapproxSyDS G' β (M.k + 1)).IsNontrivialFixedPoint
            ((S.configOfList (A S)) ∘ e.symm) := by
          have := (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr
            ((S.configOfList (A S)) ∘ e.symm)).1
          have heq : ((S.configOfList (A S)) ∘ e.symm) ∘ e = S.configOfList (A S) := by
            funext v; simp
          rw [heq] at this
          exact this hAfp
        have hclaim := (claim_3_1_2 G' β (connectSimpleGraph_connected M.graph)
          (connectSimpleGraph_nonempty_edgeFinset M.graph) hnovc hAfp').2
        rw [hammingWeight_comp_equiv] at hclaim
        omega
    · simp only [hk, false_and, iff_false]
      intro hmem
      have hle := (mem_VertexCover_iff_exists_card_le.1 hmem).1
      rw [← M.graph.length_distinctVertices] at hle
      exact hk hle

/-- **Theorem 4.1 (`thm:hard-to-approx`, bipartite case, `main.tex:338-340`)**:
For any constant `ε > 0`, if there exists a polynomial-time `n^{1 - ε}`-approximation algorithm
for `NMIN-FPE` on bipartite `(Bool, Thresh)`-SyDSs, then `P = NP`. -/
theorem nmin_fpe_bipartite_inapprox (ε : ℝ) (hε : 0 < ε) (A : SyDSInstance → List ℕ)
    (hA : IsBipartiteApproxAlgo ε A) :
    ∀ {α : Type} (enc : α ↪ List Bool),
      Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  have hVC : VertexCover ∈ Cslib.Complexity.P encVertexCoverInstance := by
    by_cases hε1 : ε < 1
    · exact vertexCover_mem_P_of_bipartiteApprox hε hε1 hA
    · have hge : 1 ≤ ε := not_lt.1 hε1
      exact vertexCover_mem_P_of_bipartiteApprox (ε := 1 / 2) (by norm_num) (by norm_num)
        (hA.mono_of_ge_one hge)
  exact fun {α} enc => VertexCover_npComplete.P_eq_NP_of_mem_P hVC enc

/-- **Theorem 4.1 (`thm:hard-to-approx`, general case, `main.tex:338-340`)**:
For any constant `ε > 0`, if there exists a polynomial-time `n^{1 - ε}`-approximation algorithm
for `NMIN-FPE`, then `P = NP`. -/
theorem nmin_fpe_inapprox (ε : ℝ) (hε : 0 < ε) (A : SyDSInstance → List ℕ)
    (hA : IsApproxAlgo ε A) :
    ∀ {α : Type} (enc : α ↪ List Bool),
      Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
  nmin_fpe_bipartite_inapprox ε hε A hA.toBipartite

/-! ### `NP`-Completeness of `NMIN-FPE` and `BipartiteNMinFPE` -/

/-- Executable verifier for `NMinFPE`: given `(x, w)`, check that `w` has length `numVertices`,
represents a fixed point (`stepUndir x.syds w = w`), and has `1 ≤ w.count true ≤ x.q`. -/
@[expose]
def nminfpeVerifier (p : NMinFPEInstance × List Bool) : Bool :=
  let S := p.1.syds
  let w := p.2.take S.graph.distinctVertices.length
  decide (w.length = S.graph.distinctVertices.length) &&
    decide (S.stepUndir w = w) &&
    decide (1 ≤ w.count true) &&
    decide (w.count true ≤ p.1.q)

/-- `NMinFPE` belongs to `NP`. -/
theorem nmin_fpe_mem_NP : NMinFPE ∈ Cslib.Complexity.NP encNMinFPE := by
  refine ⟨Polynomial.X, nminfpeVerifier, ?_, ?_⟩
  · unfold nminfpeVerifier
    have hlen : ComputableInPolyTime
        (fun p : NMinFPEInstance × List Bool => p.1.syds.graph.distinctVertices.length)
        (encPair encNMinFPE encBits) encUnary := by fun_prop
    have hw : ComputableInPolyTime
        (fun p : NMinFPEInstance × List Bool =>
          p.2.take p.1.syds.graph.distinctVertices.length)
        (encPair encNMinFPE encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by fun_prop) hlen
    have hstep : ComputableInPolyTime
        (fun p : NMinFPEInstance × List Bool =>
          p.1.syds.stepUndir (p.2.take p.1.syds.graph.distinctVertices.length))
        (encPair encNMinFPE encBits) encBits :=
      SyDSInstance.computableInPolyTime_stepUndir.comp
        ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × List Bool => p.1.syds)
          (encPair encNMinFPE encBits) encSyDS).prod hw)
    have hcnt : ComputableInPolyTime
        (fun p : NMinFPEInstance × List Bool =>
          (p.2.take p.1.syds.graph.distinctVertices.length).count true)
        (encPair encNMinFPE encBits) encUnary :=
      ComputableInPolyTime.bitsCountWithInput hw (ComputableInPolyTime.const true)
    have h1 := ((ComputableInPolyTime.length_bits.comp hw).decide_eq' hlen)
    have h2 := hstep.decide_eq' hw
    have h3 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hcnt)
    have h4 := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp hcnt)
      (by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × List Bool => p.1.q)
        (encPair encNMinFPE encBits) encNat)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4
  · intro x
    rw [mem_NMinFPE_iff]
    simp only [Polynomial.eval_X, nminfpeVerifier, Bool.and_eq_true, decide_eq_true_eq]
    have hlen_le : x.syds.graph.distinctVertices.length ≤ (encNMinFPE x).length := by
      have h := x.syds.length_distinctVertices_le_encSyDS
      enc_len [encNMinFPE_apply]
    constructor
    · rintro ⟨C, ⟨hfp, hnt⟩, hle⟩
      let bits := x.syds.bitsOfConfig C
      let pad := List.replicate ((encNMinFPE x).length - bits.length) false
      have hbits_len : bits.length = x.syds.graph.distinctVertices.length :=
        x.syds.length_bitsOfConfig C
      refine ⟨bits ++ pad, by simp [pad, hbits_len]; omega, ?_⟩
      have htake : (bits ++ pad).take x.syds.graph.distinctVertices.length = bits := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [htake]
      have hcfg : x.syds.configOfBits bits = C := x.syds.configOfBits_bitsOfConfig C
      have hstep_eq : x.syds.stepUndir bits = bits := by
        refine List.ext_getElem
          (by rw [x.syds.length_stepUndir, hbits_len]; rfl) fun i hi1 hi2 => ?_
        have hi : i < x.syds.graph.distinctVertices.length := hbits_len ▸ hi2
        have h1 := congrFun (x.syds.configOfBits_stepUndir bits) (x.syds.graph.vertexEquiv ⟨i, hi⟩)
        rw [x.syds.configOfBits_vertexEquiv, hcfg, hfp, ← hcfg,
          x.syds.configOfBits_vertexEquiv] at h1
        dsimp only [Fin.val_mk] at h1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
        exact h1
      have hcnt : bits.count true = hammingWeight C := by
        rw [← x.syds.hammingWeight_configOfBits hbits_len, hcfg]
      exact ⟨⟨⟨hbits_len, hstep_eq⟩, hcnt ▸ hnt⟩, hcnt ▸ hle⟩
    · rintro ⟨w, -, ⟨⟨hlen, hstep⟩, h1⟩, hq⟩
      let w' := w.take x.syds.graph.distinctVertices.length
      refine ⟨x.syds.configOfBits w', ⟨?_, ?_⟩, ?_⟩
      · rw [ThreshSyDS.isFixedPoint_iff_successor, ← x.syds.configOfBits_stepUndir, hstep]
      · rw [isNontrivial_iff_one_le, x.syds.hammingWeight_configOfBits hlen]
        exact h1
      · rw [x.syds.hammingWeight_configOfBits hlen]
        exact hq

/-- Polynomial-time many-one reduction from `VertexCover` to `BipartiteNMinFPE` (and `NMinFPE`)
obtained by instantiating `mvcToSyDS` at `t = 3`. -/
@[expose]
def mvcToNMinFPE (M : VertexCoverInstance) : NMinFPEInstance :=
  if M.k ≤ M.graph.distinctVertices.length then
    ⟨mvcToSyDS 3 M, mvcAlpha M.graph⟩
  else
    ⟨⟨⟨[0], []⟩, [2]⟩, 1⟩

/-- `mvcToNMinFPE` reduces `VertexCover` to `BipartiteNMinFPE`. -/
theorem mvcToNMinFPE_mem_bipartite_iff (M : VertexCoverInstance) :
    mvcToNMinFPE M ∈ BipartiteNMinFPE ↔ M ∈ VertexCover := by
  unfold mvcToNMinFPE
  split_ifs with hk
  · rw [mem_BipartiteNMinFPE_iff, mem_NMinFPE_iff]
    simp only [mvcToSyDS_isBipartite 3 M, true_and]
    let G' := connectSimpleGraph M.graph
    let α := mvcAlpha M.graph
    let β := mvcBeta 3 M.graph
    obtain ⟨e, hadj, hthr⟩ := mvcToSyDS_equiv 3 M
    rw [mem_VertexCover_iff_connectSimpleGraph hk]
    constructor
    · rintro ⟨C, hCfp, hCle⟩
      by_contra hnovc
      push Not at hnovc
      have hCfp' : (inapproxSyDS G' β (M.k + 1)).IsNontrivialFixedPoint (C ∘ e.symm) := by
        have := (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr (C ∘ e.symm)).1
        have heq : (C ∘ e.symm) ∘ e = C := by funext v; simp
        rw [heq] at this
        exact this hCfp
      have hge := (claim_3_1_2 G' β (connectSimpleGraph_connected M.graph)
        (connectSimpleGraph_nonempty_edgeFinset M.graph) hnovc hCfp').2
      rw [hammingWeight_comp_equiv] at hge
      have hαlt : α < β := mvcAlpha_lt_mvcBeta_three M.graph
      omega
    · rintro ⟨T, hTvc, hTcard⟩
      obtain ⟨C, hCfp, hChw⟩ := inapproxSyDS_has_small_fp_of_vc G' β hTvc hTcard
      refine ⟨C ∘ e,
        (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr C).2 hCfp, ?_⟩
      rw [hammingWeight_comp_equiv, hChw, card_connectSimpleGraph_edgeFinset]
      have h1 := card_connectEdges_add_le_mvcAlpha hk
      omega
  · constructor
    · rintro ⟨_, C, ⟨hfp, hnt⟩, _⟩
      obtain ⟨v, hv⟩ := (isNontrivial_iff_exists C).1 hnt
      have hle := ((ThreshSyDS.isFixedPoint_iff _ _).1 hfp v).1 hv
      have hv0 : v.1 = 0 := by simpa using v.2
      have hthr2 : (⟨⟨[0], []⟩, [2]⟩ : SyDSInstance).toThreshSyDS.threshold v = 2 := by
        rw [SyDSInstance.toThreshSyDS_threshold, SyDSInstance.threshOf_eq_colorOf]
        simp [colorOf, hv0]
      have hcard : (⟨⟨[0], []⟩, [2]⟩ : SyDSInstance).toThreshSyDS.activeCount C v ≤
          ((⟨⟨[0], []⟩, [2]⟩ : SyDSInstance).toThreshSyDS.closedNbhd v).card :=
        Finset.card_filter_le _ _
      have hnb1 : ((⟨⟨[0], []⟩, [2]⟩ : SyDSInstance).toThreshSyDS.closedNbhd v).card ≤ 1 := by
        calc ((⟨⟨[0], []⟩, [2]⟩ : SyDSInstance).toThreshSyDS.closedNbhd v).card
            ≤ Fintype.card {u // u ∈ ([0] : List ℕ)} := Finset.card_le_univ _
          _ = 1 := by simp
      dsimp only at hle
      rw [hthr2] at hle
      omega
    · intro hmem
      have hle := (mem_VertexCover_iff_exists_card_le.1 hmem).1
      rw [← M.graph.length_distinctVertices] at hle
      exact absurd hle hk

/-- `mvcToNMinFPE` reduces `VertexCover` to `NMinFPE`. -/
theorem mvcToNMinFPE_mem_iff (M : VertexCoverInstance) :
    mvcToNMinFPE M ∈ NMinFPE ↔ M ∈ VertexCover := by
  have hb := mvcToNMinFPE_mem_bipartite_iff M
  constructor
  · intro h
    apply hb.1
    refine ⟨?_, h⟩
    by_cases hk : M.k ≤ M.graph.distinctVertices.length
    · have hm : mvcToNMinFPE M = ⟨mvcToSyDS 3 M, mvcAlpha M.graph⟩ := by
        simp [mvcToNMinFPE, hk]
      rw [hm]
      exact mvcToSyDS_isBipartite 3 M
    · have hm : mvcToNMinFPE M = ⟨⟨⟨[0], []⟩, [2]⟩, 1⟩ := by
        simp [mvcToNMinFPE, hk]
      rw [hm]
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun hadj => ?_⟩
      simp [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
  · intro h
    exact (hb.2 h).2

/-- `mvcToNMinFPE` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mvcToNMinFPE :
    ComputableInPolyTime mvcToNMinFPE encVertexCoverInstance encNMinFPE := by
  unfold mvcToNMinFPE
  have hcond : ComputableInPolyTime
      (fun M : VertexCoverInstance => decide (M.k ≤ M.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_le' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  exact ComputableInPolyTime.ite_decide hcond
    (encNMinFPE_mk_polyTime (computableInPolyTime_mvcToSyDS 3)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
    (.const _)

/-- `BipartiteNMinFPE` is `NP`-hard. -/
theorem bipartite_nmin_fpe_npHard : Cslib.Complexity.NPHard encNMinFPE BipartiteNMinFPE :=
  VertexCover_npHard.trans
    ⟨mvcToNMinFPE, computableInPolyTime_mvcToNMinFPE,
      fun M => (mvcToNMinFPE_mem_bipartite_iff M).symm⟩

/-- `NMinFPE` is `NP`-complete. -/
theorem nmin_fpe_npComplete : Cslib.Complexity.NPComplete encNMinFPE NMinFPE :=
  ⟨nmin_fpe_mem_NP, VertexCover_npHard.trans
    ⟨mvcToNMinFPE, computableInPolyTime_mvcToNMinFPE, fun M => (mvcToNMinFPE_mem_iff M).symm⟩⟩

end Papers.arxiv_2301_04090
