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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Graph.DirectedCycle
public import Papers.arxiv_2301_04090.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Algorithms for Special Classes of `NMIN-FPE` (Theorem 5.1)

This module formalizes Theorem 5.1 (`thm:special_poly`, numbered "Theorem 4.1" in `main.tex:483`),
Claims 4.1.1–4.1.4, Algorithms 1 and 2 (`main.tex:483-618`), and the Section 5.2 polynomial-time
nontrivial fixed point existence test (`main.tex:648`):
- `hasNontrivialFixedPoint_mem_P`: deciding whether a `(Bool, Thresh)`-SyDS admits any nontrivial
  fixed point lies in `P`.
- Claim 4.1.1 (`zeroThresh_least_nontrivialFixedPoint`, `nmin_fpe_zeroThresh_mem_P`): when some
  vertex has threshold `0`, evolving from all-`0` yields the unique least nontrivial fixed point.
- Claim 4.1.2 (`progressive_minFixedPoint_correct`, `prog_nmin_fpe_mem_P`): under the progressive
  threshold model, evolving from each singleton configuration yields a minimum nontrivial fixed
  point.
- Claim 4.1.3 & Algorithm 1 (`dag_no_nontrivial_of_ge_two`, `dag_alg1_correct`,
  `dag_nmin_fpe_mem_P`): on directed acyclic graphs, every nontrivial fixed point activates a
  vertex with threshold `≤ 1`, so evolving from each such singleton suffices.
- Claim 4.1.4 & Algorithm 2 (`complete_alg2_optimal`, `complete_nmin_fpe_mem_P`): on complete
  graphs, evolving from the smallest self-sustaining threshold prefix yields the unique least
  nontrivial fixed point.
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper: Subtype Encoding Lifting to `ComputableInPolyTime` -/

private theorem computableInPolyTime_subtype_val {α : Type} {P : α → Prop}
    {enc : α ↪ List Bool} :
    ComputableInPolyTime (Subtype.val : {x : α // P x} → α)
      ((Function.Embedding.subtype P).trans enc) enc :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl

/-! ### Section 5.2: Polynomial-Time Nontrivial Fixed Point Existence (`main.tex:648`) -/

/-- Executable polynomial-time decider testing whether `S` admits a nontrivial fixed point by
evolving from the all-ones configuration (`main.tex:648`). -/
@[expose]
def hasNontrivialFixedPointDecider (S : SyDSInstance) : Bool :=
  let n := S.graph.distinctVertices.length
  let cfg := S.evolveUndir ((List.range n).map fun _ => true)
  decide (1 ≤ cfg.count true)

/-- Deciding whether a `(Bool, Thresh)`-SyDS has a nontrivial fixed point is in `P`
(`main.tex:648`). -/
theorem hasNontrivialFixedPoint_mem_P :
    {S : SyDSInstance | S.HasNontrivialFixedPoint} ∈ Cslib.Complexity.P encSyDS := by
  refine ⟨hasNontrivialFixedPointDecider, ?_, ?_⟩
  · unfold hasNontrivialFixedPointDecider
    have hn : ComputableInPolyTime (fun S : SyDSInstance => S.graph.distinctVertices.length)
        encSyDS encUnary := by fun_prop
    have hall : ComputableInPolyTime
        (fun S : SyDSInstance => (List.range S.graph.distinctVertices.length).map fun _ => true)
        encSyDS encBits :=
      ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
        (ComputableInPolyTime.range.comp hn) (ComputableInPolyTime.const true)
    have hev : ComputableInPolyTime
        (fun S : SyDSInstance =>
          S.evolveUndir ((List.range S.graph.distinctVertices.length).map fun _ => true))
        encSyDS encBits :=
      SyDSInstance.computableInPolyTime_evolveUndir.comp
        (ComputableInPolyTime.id'.prod hall)
    have hcnt : ComputableInPolyTime
        (fun S : SyDSInstance =>
          (S.evolveUndir ((List.range S.graph.distinctVertices.length).map fun _ => true)).count
            true)
        encSyDS encUnary :=
      ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hcnt)
  · intro S
    simp only [Set.mem_ofPred_eq, SyDSInstance.hasNontrivialFixedPoint_iff,
      exists_nontrivialFixedPoint_iff_greatest, hasNontrivialFixedPointDecider,
      decide_eq_true_eq]
    let ones := (List.range S.graph.distinctVertices.length).map fun _ => true
    have hones_cfg : S.configOfBits ones = fun _ => true := by
      funext v
      have hi := (S.graph.vertexEquiv.symm v).2
      have hv : S.graph.vertexEquiv (S.graph.vertexEquiv.symm v) = v :=
        S.graph.vertexEquiv.apply_symm_apply v
      rw [← hv, S.configOfBits_vertexEquiv]
      simp [ones, hi]
    have hlen : (S.evolveUndir ones).length = S.numVertices :=
      S.length_evolveUndir (by simp [ones, SyDSInstance.numVertices_eq])
    have hev_cfg : (S.toThreshSyDS.successor)^[Fintype.card {v // v ∈ S.graph.vertices}]
        (fun _ => true) = S.configOfBits (S.evolveUndir ones) := by
      rw [S.configOfBits_evolveUndir ones, hones_cfg]
    rw [hev_cfg, isNontrivial_iff_one_le, S.hammingWeight_configOfBits hlen]

/-! ### Case 1: Existence of a Zero-Threshold Vertex (Claim 4.1.1, `main.tex:499-507`) -/

section ZeroThreshAbstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Claim 4.1.1** (`claim1:nminfpe_p`, `main.tex:499-507`): if `S` has at least one vertex with
threshold `0`, evolving `S` from the all-zero configuration reaches the unique least nontrivial
fixed point `C₀ = S.successor^[|V|] (fun _ => false)`. -/
theorem zeroThresh_least_nontrivialFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (h0 : S.HasZeroThreshold) :
    let C₀ := (S.successor)^[Fintype.card V] (fun _ => false)
    S.IsNontrivialFixedPoint C₀ ∧
    (∀ C, S.IsFixedPoint C → C₀ ≤ C) ∧
    S.IsNontrivialMinFixedPoint C₀ := by
  intro C₀
  have hle0 : (fun _ : V => false) ≤ S.successor (fun _ => false) := fun _ => Bool.false_le _
  have hfp : S.IsFixedPoint C₀ :=
    iterate_isFixedPoint_of_le S.successor_monotone hle0
  obtain ⟨v₀, hv₀⟩ := h0
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  have hstep1 : S.successor (fun _ => false) v₀ = true := by
    rw [ThreshSyDS.successor_apply, hv₀]
    simp
  have hle1 : S.successor (fun _ => false) ≤ C₀ := by
    have hsplit : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
    dsimp only [C₀]
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    exact le_iterate_of_le S.successor_monotone (S.successor_monotone hle0) (Fintype.card V - 1)
  have hv₀_true : C₀ v₀ = true := by
    have := hle1 v₀
    rw [hstep1] at this
    exact Bool.eq_true_of_true_le this
  have hnt : IsNontrivial C₀ := (isNontrivial_iff_exists C₀).2 ⟨v₀, hv₀_true⟩
  have hmin : ∀ C, S.IsFixedPoint C → C₀ ≤ C := fun C hC =>
    iterate_le_of_isFixedPoint S.successor_monotone (fun _ => Bool.false_le _) hC (Fintype.card V)
  exact ⟨⟨hfp, hnt⟩, hmin, ⟨hfp, hnt⟩, fun C hC => hammingWeight_mono (hmin C hC.1)⟩

end ZeroThreshAbstract

/-- Subtype of `NMinFPEInstance` with at least one threshold-`0` vertex (`main.tex:486`). -/
abbrev ZeroThreshNMinFPEInstance : Type :=
  {x : NMinFPEInstance // x.syds.toThreshSyDS.HasZeroThreshold}

/-- Canonical binary encoding for `ZeroThreshNMinFPEInstance`, inheriting `encNMinFPE`. -/
@[expose]
def encZeroThreshNMinFPE : ZeroThreshNMinFPEInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNMinFPE

/-- `NMIN-FPE` restricted to instances having a zero-threshold vertex (`main.tex:486`). -/
@[expose]
def ZeroThreshNMinFPE : Set ZeroThreshNMinFPEInstance :=
  {x | x.1 ∈ NMinFPE}

/-- Executable polynomial-time decider for Case 1 (Claim 4.1.1): evolve from all-`0` and test
whether the resulting Hamming weight is at most `x.q`. -/
@[expose]
def zeroThreshDecider (x : NMinFPEInstance) : Bool :=
  let n := x.syds.graph.distinctVertices.length
  let cfg := x.syds.evolveUndir ((List.range n).map fun _ => false)
  decide (cfg.count true ≤ x.q)

/-- **Theorem 5.1, Case 1** (`claim1:nminfpe_p`, `main.tex:486, 499-507`): `NMIN-FPE` is in `P`
for instances with at least one threshold-`0` vertex. -/
theorem nmin_fpe_zeroThresh_mem_P :
    ZeroThreshNMinFPE ∈ Cslib.Complexity.P encZeroThreshNMinFPE := by
  refine ⟨fun x => zeroThreshDecider x.1, ?_, ?_⟩
  · have hdec : ComputableInPolyTime zeroThreshDecider encNMinFPE encBool := by
      unfold zeroThreshDecider
      have hn : ComputableInPolyTime
          (fun x : NMinFPEInstance => x.syds.graph.distinctVertices.length)
          encNMinFPE encUnary := by fun_prop
      have hzeros : ComputableInPolyTime
          (fun x : NMinFPEInstance =>
            (List.range x.syds.graph.distinctVertices.length).map fun _ => false)
          encNMinFPE encBits :=
        ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
          (ComputableInPolyTime.range.comp hn) (ComputableInPolyTime.const false)
      have hev : ComputableInPolyTime
          (fun x : NMinFPEInstance =>
            x.syds.evolveUndir
              ((List.range x.syds.graph.distinctVertices.length).map fun _ => false))
          encNMinFPE encBits :=
        SyDSInstance.computableInPolyTime_evolveUndir.comp
          ((by fun_prop : ComputableInPolyTime (·.syds) encNMinFPE encSyDS).prod hzeros)
      have hcnt : ComputableInPolyTime
          (fun x : NMinFPEInstance =>
            (x.syds.evolveUndir
              ((List.range x.syds.graph.distinctVertices.length).map fun _ => false)).count true)
          encNMinFPE encUnary :=
        ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
      exact ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp hcnt) (by fun_prop)
    exact hdec.comp computableInPolyTime_subtype_val
  · intro ⟨x, hx0⟩
    simp only [ZeroThreshNMinFPE, Set.mem_ofPred_eq, mem_NMinFPE_iff, zeroThreshDecider,
      decide_eq_true_eq]
    obtain ⟨hC0_nt, hC0_le, _⟩ := zeroThresh_least_nontrivialFixedPoint x.syds.toThreshSyDS hx0
    let zeros := (List.range x.syds.graph.distinctVertices.length).map fun _ => false
    have hzeros_cfg : x.syds.configOfBits zeros = fun _ => false := by
      funext v
      have hi := (x.syds.graph.vertexEquiv.symm v).2
      have hv : x.syds.graph.vertexEquiv (x.syds.graph.vertexEquiv.symm v) = v :=
        x.syds.graph.vertexEquiv.apply_symm_apply v
      rw [← hv, x.syds.configOfBits_vertexEquiv]
      simp [zeros, hi]
    have hlen : (x.syds.evolveUndir zeros).length = x.syds.numVertices :=
      x.syds.length_evolveUndir (by simp [zeros, SyDSInstance.numVertices_eq])
    have hcnt_eq : (x.syds.evolveUndir zeros).count true =
        hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
          {v // v ∈ x.syds.graph.vertices}] (fun _ => false)) := by
      rw [← x.syds.hammingWeight_configOfBits hlen, x.syds.configOfBits_evolveUndir, hzeros_cfg]
    rw [hcnt_eq]
    constructor
    · rintro ⟨C, hC, hCle⟩
      exact (hammingWeight_mono (hC0_le C hC.1)).trans hCle
    · intro hle
      exact ⟨_, hC0_nt, hle⟩

/-! ### Case 2: Progressive Threshold Model (Claim 4.1.2, `main.tex:510-516`) -/

section ProgAbstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the progressive threshold model, evolving from a singleton `{v}` always yields a
nontrivial progressive fixed point dominated by every progressive fixed point activating `v`. -/
theorem progressive_singleton_isNontrivialFixedPoint (S : ThreshSyDS V)
    [DecidableRel S.graph.Adj] (v : V) :
    let init : V → Bool := fun u => decide (u = v)
    let C_v := (S.progressiveSuccessor)^[Fintype.card V] init
    S.IsProgressiveNontrivialFixedPoint C_v ∧
    (∀ C, S.IsProgressiveFixedPoint C → C v = true → C_v ≤ C) := by
  intro init C_v
  have hle : init ≤ S.progressiveSuccessor init := S.le_progressiveSuccessor init
  have hfp : S.IsProgressiveFixedPoint C_v :=
    iterate_isFixedPoint_of_le S.progressiveSuccessor_monotone hle
  have hge_init : init ≤ C_v :=
    le_iterate_of_le S.progressiveSuccessor_monotone hle (Fintype.card V)
  have hv_true : C_v v = true := by
    have := hge_init v
    simp only [init, decide_true] at this
    exact Bool.eq_true_of_true_le this
  have hnt : IsNontrivial C_v := (isNontrivial_iff_exists C_v).2 ⟨v, hv_true⟩
  refine ⟨⟨hfp, hnt⟩, fun C hC hCv => ?_⟩
  have hinit_le : init ≤ C := by
    intro u
    by_cases hu : u = v
    · subst hu; simp [init, hCv]
    · simp [init, hu]
  exact iterate_le_of_isFixedPoint S.progressiveSuccessor_monotone hinit_le hC (Fintype.card V)

/-- **Claim 4.1.2** (`claim2:nminfpe_p`, `main.tex:510-516`): a progressive threshold SyDS admits
a nontrivial progressive fixed point of Hamming weight at most `q` iff some singleton evolution
`F_prog^[|V|](1_v)` has Hamming weight at most `q`. -/
theorem progressive_minFixedPoint_correct (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (q : ℕ) :
    (∃ C, S.IsProgressiveNontrivialFixedPoint C ∧ hammingWeight C ≤ q) ↔
      ∃ v : V, hammingWeight
        ((S.progressiveSuccessor)^[Fintype.card V] (fun u => decide (u = v))) ≤ q := by
  constructor
  · rintro ⟨C, ⟨hfp, hnt⟩, hle⟩
    obtain ⟨v, hv⟩ := (isNontrivial_iff_exists C).1 hnt
    refine ⟨v, ?_⟩
    have hdom := (progressive_singleton_isNontrivialFixedPoint S v).2 C hfp hv
    exact (hammingWeight_mono hdom).trans hle
  · rintro ⟨v, hle⟩
    exact ⟨_, (progressive_singleton_isNontrivialFixedPoint S v).1, hle⟩

end ProgAbstract

/-- Executable polynomial-time decider for Case 2 (Claim 4.1.2, progressive threshold model). -/
@[expose]
def progDecider (x : NMinFPEInstance) : Bool :=
  let n := x.syds.graph.distinctVertices.length
  (List.range n).any fun i =>
    decide ((x.syds.evolveProg (SyDSInstance.singletonBits n i)).count true ≤ x.q)

/-- **Theorem 5.1, Case 2** (`claim2:nminfpe_p`, `main.tex:488, 510-516`): `NMIN-FPE` under the
progressive threshold model belongs to `P`. -/
theorem prog_nmin_fpe_mem_P : ProgNMinFPE ∈ Cslib.Complexity.P encNMinFPE := by
  refine ⟨progDecider, ?_, ?_⟩
  · unfold progDecider
    have hn : ComputableInPolyTime
        (fun x : NMinFPEInstance => x.syds.graph.distinctVertices.length)
        encNMinFPE encUnary := by fun_prop
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hn) ?_
    have hsing : ComputableInPolyTime
        (fun p : NMinFPEInstance × ℕ =>
          SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)
        (encPair encNMinFPE encUnary) encBits :=
      SyDSInstance.computableInPolyTime_singletonBits.comp
        ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have hev : ComputableInPolyTime
        (fun p : NMinFPEInstance × ℕ =>
          p.1.syds.evolveProg
            (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2))
        (encPair encNMinFPE encUnary) encBits :=
      SyDSInstance.computableInPolyTime_evolveProg.comp
        ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.syds)
          (encPair encNMinFPE encUnary) encSyDS).prod hsing)
    have hcnt : ComputableInPolyTime
        (fun p : NMinFPEInstance × ℕ =>
          (p.1.syds.evolveProg
            (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)).count true)
        (encPair encNMinFPE encUnary) encUnary :=
      ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp hcnt) (by fun_prop)
  · intro x
    rw [mem_ProgNMinFPE_iff]
    simp only [progDecider, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    rw [progressive_minFixedPoint_correct]
    have hstep : ∀ (i : ℕ) (hi : i < x.syds.graph.distinctVertices.length),
        (x.syds.evolveProg
            (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).count true =
          hammingWeight ((x.syds.toThreshSyDS.progressiveSuccessor)^[Fintype.card
            {v // v ∈ x.syds.graph.vertices}]
              (fun u => decide (u = x.syds.graph.vertexEquiv ⟨i, hi⟩))) := by
      intro i hi
      have hlen : (x.syds.evolveProg
            (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).length =
          x.syds.numVertices :=
        x.syds.length_evolveProg
          (by rw [SyDSInstance.length_singletonBits, SyDSInstance.numVertices_eq])
      rw [← x.syds.hammingWeight_configOfBits hlen, x.syds.configOfBits_evolveProg,
        x.syds.configOfBits_singletonBits hi]
    constructor
    · rintro ⟨v, hv⟩
      let i := x.syds.graph.vertexEquiv.symm v
      refine ⟨i.1, i.2, ?_⟩
      rw [hstep i.1 i.2]
      simpa [i] using hv
    · rintro ⟨i, hi, hle⟩
      refine ⟨x.syds.graph.vertexEquiv ⟨i, hi⟩, ?_⟩
      rwa [← hstep i hi]

/-! ### Case 3: Directed Acyclic Graphs (Claim 4.1.3 & Algorithm 1, `main.tex:518-525, 539-571`) -/

section DagAbstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Claim 4.1.3 (impossibility when all thresholds `≥ 2`, `main.tex:522`)**: if `S` is a
directed acyclic threshold SyDS (admitting a strict topological rank) and every vertex has
threshold at least `2`, then `S` has no nontrivial fixed point. -/
theorem dag_no_nontrivial_of_ge_two (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    (hrank : ∃ rank : V → ℕ, ∀ u v, S.digraph.Adj u v → rank u < rank v)
    (hge2 : ∀ v, 2 ≤ S.threshold v) :
    ¬∃ C, S.IsNontrivialFixedPoint C := by
  obtain ⟨rank, hrank⟩ := hrank
  rintro ⟨C, hfp, hnt⟩
  let A : Finset V := Finset.univ.filter fun v => C v = true
  have hA : A.Nonempty := by
    obtain ⟨v, hv⟩ := (isNontrivial_iff_exists C).1 hnt
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨v₀, hv₀A, hmin⟩ := Finset.exists_min_image A rank hA
  have hCv₀ : C v₀ = true := (Finset.mem_filter.1 hv₀A).2
  have hact := ((DirThreshSyDS.isFixedPoint_iff S C).1 hfp v₀).1 hCv₀
  have hsub : (S.closedInNbhd v₀).filter (fun u => C u = true) ⊆ {v₀} := by
    intro u hu
    simp only [Finset.mem_filter, DirThreshSyDS.mem_closedInNbhd, Finset.mem_singleton] at hu ⊢
    rcases hu.1 with rfl | hadj
    · rfl
    · have huA : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ u, hu.2⟩
      have hle := hmin u huA
      have hlt := hrank u v₀ hadj
      omega
  have hcard : S.activeInCount C v₀ ≤ 1 := by
    calc S.activeInCount C v₀ ≤ ({v₀} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v₀
  have := hge2 v₀
  omega

/-- Every nontrivial fixed point `C` of a directed acyclic threshold SyDS activates at least one
vertex with threshold `≤ 1` (`main.tex:524`). -/
theorem dag_exists_thresh_le_one_in_nontrivial (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    (hrank : ∃ rank : V → ℕ, ∀ u v, S.digraph.Adj u v → rank u < rank v)
    {C : V → Bool} (hC : S.IsNontrivialFixedPoint C) :
    ∃ v : V, C v = true ∧ S.threshold v ≤ 1 := by
  obtain ⟨rank, hrank⟩ := hrank
  let A : Finset V := Finset.univ.filter fun v => C v = true
  have hA : A.Nonempty := by
    obtain ⟨v, hv⟩ := (isNontrivial_iff_exists C).1 hC.2
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨v₀, hv₀A, hmin⟩ := Finset.exists_min_image A rank hA
  have hCv₀ : C v₀ = true := (Finset.mem_filter.1 hv₀A).2
  have hact := ((DirThreshSyDS.isFixedPoint_iff S C).1 hC.1 v₀).1 hCv₀
  have hsub : (S.closedInNbhd v₀).filter (fun u => C u = true) ⊆ {v₀} := by
    intro u hu
    simp only [Finset.mem_filter, DirThreshSyDS.mem_closedInNbhd, Finset.mem_singleton] at hu ⊢
    rcases hu.1 with rfl | hadj
    · rfl
    · have huA : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ u, hu.2⟩
      have hle := hmin u huA
      have hlt := hrank u v₀ hadj
      omega
  have hcard : S.activeInCount C v₀ ≤ 1 := by
    calc S.activeInCount C v₀ ≤ ({v₀} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v₀
  exact ⟨v₀, hCv₀, by omega⟩

/-- For any vertex `v` with `S.threshold v ≤ 1` in a directed threshold SyDS, evolving from the
singleton `{v}` reaches a nontrivial fixed point dominated by every fixed point activating `v`. -/
theorem dag_singleton_isNontrivialFixedPoint (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    {v : V} (hv : S.threshold v ≤ 1) :
    let init : V → Bool := fun u => decide (u = v)
    let C_v := (S.successor)^[Fintype.card V] init
    S.IsNontrivialFixedPoint C_v ∧
    (∀ C, S.IsFixedPoint C → C v = true → C_v ≤ C) := by
  intro init C_v
  have hact_v : 1 ≤ S.activeInCount init v := by
    rw [DirThreshSyDS.activeInCount_eq_card_filter]
    refine Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨?_, by simp [init]⟩⟩
    rw [DirThreshSyDS.mem_closedInNbhd]
    exact Or.inl rfl
  have hle : init ≤ S.successor init := by
    intro u
    by_cases hu : u = v
    · subst hu
      rw [DirThreshSyDS.successor_apply]
      simp only [init, decide_true]
      exact decide_eq_true (hv.trans hact_v) ▸ le_rfl
    · simp [init, hu]
  have hfp : S.IsFixedPoint C_v :=
    iterate_isFixedPoint_of_le S.successor_monotone hle
  have hge_init : init ≤ C_v :=
    le_iterate_of_le S.successor_monotone hle (Fintype.card V)
  have hv_true : C_v v = true := by
    have := hge_init v
    simp only [init, decide_true] at this
    exact Bool.eq_true_of_true_le this
  have hnt : IsNontrivial C_v := (isNontrivial_iff_exists C_v).2 ⟨v, hv_true⟩
  refine ⟨⟨hfp, hnt⟩, fun C hC hCv => ?_⟩
  have hinit_le : init ≤ C := by
    intro u
    by_cases hu : u = v
    · subst hu; simp [init, hCv]
    · simp [init, hu]
  exact iterate_le_of_isFixedPoint S.successor_monotone hinit_le hC (Fintype.card V)

/-- **Claim 4.1.3 & Algorithm 1** (`claim4:nminfpe_p`, `alg:nminfpe_dag_supp`,
`main.tex:518-525, 539-571`): on a DAG, `S` has a nontrivial fixed point of weight `≤ q` iff
there exists `v` with `S.threshold v ≤ 1` whose singleton evolution has weight `≤ q`. -/
theorem dag_alg1_correct (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    (hrank : ∃ rank : V → ℕ, ∀ u v, S.digraph.Adj u v → rank u < rank v) (q : ℕ) :
    (∃ C, S.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ q) ↔
      ∃ v : V, S.threshold v ≤ 1 ∧
        hammingWeight ((S.successor)^[Fintype.card V] (fun u => decide (u = v))) ≤ q := by
  constructor
  · rintro ⟨C, hC, hle⟩
    obtain ⟨v, hCv, hv1⟩ := dag_exists_thresh_le_one_in_nontrivial S hrank hC
    refine ⟨v, hv1, ?_⟩
    have hdom := (dag_singleton_isNontrivialFixedPoint S hv1).2 C hC.1 hCv
    exact (hammingWeight_mono hdom).trans hle
  · rintro ⟨v, hv1, hle⟩
    exact ⟨_, (dag_singleton_isNontrivialFixedPoint S hv1).1, hle⟩

/-- Specialized Algorithm 1 statement (`main.tex:550-567`) under the no-zero-threshold standing
assumption `∀ v, 1 ≤ S.threshold v`: iterating strictly over `V' = {v : τ_v = 1}` suffices. -/
theorem dag_alg1_correct_of_pos_threshold (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    (hrank : ∃ rank : V → ℕ, ∀ u v, S.digraph.Adj u v → rank u < rank v)
    (hpos : ∀ v, 1 ≤ S.threshold v) (q : ℕ) :
    (∃ C, S.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ q) ↔
      ∃ v : V, S.threshold v = 1 ∧
        hammingWeight ((S.successor)^[Fintype.card V] (fun u => decide (u = v))) ≤ q := by
  rw [dag_alg1_correct S hrank q]
  refine exists_congr fun v => and_congr_left fun _ => ?_
  have := hpos v
  omega

end DagAbstract

/-- Subtype of `NMinFPEInstance` whose underlying directed graph is acyclic (`main.tex:490`). -/
abbrev DagNMinFPEInstance : Type :=
  {x : NMinFPEInstance // x.syds.graph.IsDirAcyclic}

/-- Canonical binary encoding for `DagNMinFPEInstance`, inheriting `encNMinFPE`. -/
@[expose]
def encDagNMinFPE : DagNMinFPEInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNMinFPE

/-- Directed `NMIN-FPE` restricted to directed acyclic graphs (`main.tex:490`). -/
@[expose]
def DagNMinFPE : Set DagNMinFPEInstance :=
  {x | x.1 ∈ DirNMinFPE}

/-- Executable polynomial-time decider for Case 3 (Claim 4.1.3 & Algorithm 1). -/
@[expose]
def dagDecider (x : NMinFPEInstance) : Bool :=
  let n := x.syds.graph.distinctVertices.length
  (List.range n).any fun i =>
    let v := x.syds.graph.distinctVertices.getD i 0
    decide (x.syds.threshOf v ≤ 1) &&
      decide ((x.syds.evolveDir (SyDSInstance.singletonBits n i)).count true ≤ x.q)

/-- **Theorem 5.1, Case 3** (`claim4:nminfpe_p`, `main.tex:490, 518-525`): `NMIN-FPE` on directed
acyclic graphs belongs to `P`. -/
theorem dag_nmin_fpe_mem_P : DagNMinFPE ∈ Cslib.Complexity.P encDagNMinFPE := by
  refine ⟨fun x => dagDecider x.1, ?_, ?_⟩
  · have hdec : ComputableInPolyTime dagDecider encNMinFPE encBool := by
      unfold dagDecider
      have hn : ComputableInPolyTime
          (fun x : NMinFPEInstance => x.syds.graph.distinctVertices.length)
          encNMinFPE encUnary := by fun_prop
      refine ComputableInPolyTime.anyWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn) ?_
      have hv : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ => p.1.syds.graph.distinctVertices.getD p.2 0)
          (encPair encNMinFPE encUnary) encNat := by fun_prop
      have ht : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            decide (p.1.syds.threshOf (p.1.syds.graph.distinctVertices.getD p.2 0) ≤ 1))
          (encPair encNMinFPE encUnary) encBool :=
        ComputableInPolyTime.binary_le'
          (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) hv)
          (ComputableInPolyTime.const 1)
      have hsing : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)
          (encPair encNMinFPE encUnary) encBits :=
        SyDSInstance.computableInPolyTime_singletonBits.comp
          ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      have hev : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            p.1.syds.evolveDir
              (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2))
          (encPair encNMinFPE encUnary) encBits :=
        SyDSInstance.computableInPolyTime_evolveDir.comp
          ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.syds)
            (encPair encNMinFPE encUnary) encSyDS).prod hsing)
      have hcnt : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            (p.1.syds.evolveDir
              (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)).count true)
          (encPair encNMinFPE encUnary) encUnary :=
        ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
      have hle : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            decide ((p.1.syds.evolveDir
              (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)).count true ≤
              p.1.q))
          (encPair encNMinFPE encUnary) encBool :=
        ComputableInPolyTime.binary_le'
          (ComputableInPolyTime.unary_to_binary.comp hcnt) (by fun_prop)
      exact ComputableInPolyTime.bool_and' ht hle
    exact hdec.comp computableInPolyTime_subtype_val
  · intro ⟨x, hdag⟩
    simp only [DagNMinFPE, Set.mem_ofPred_eq, mem_DirNMinFPE_iff, dagDecider, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨f, _, hf⟩ := x.syds.graph.exists_rank_of_isDirAcyclic hdag
    have hrank : ∃ rank : {v // v ∈ x.syds.graph.vertices} → ℕ,
        ∀ u v, x.syds.toDirThreshSyDS.digraph.Adj u v → rank u < rank v :=
      ⟨fun v => f v.1, fun u v huv => hf u.1 v.1 huv⟩
    rw [dag_alg1_correct x.syds.toDirThreshSyDS hrank x.q]
    have hstep : ∀ (i : ℕ) (hi : i < x.syds.graph.distinctVertices.length),
        (x.syds.evolveDir (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).count
            true =
          hammingWeight ((x.syds.toDirThreshSyDS.successor)^[Fintype.card
            {v // v ∈ x.syds.graph.vertices}]
              (fun u => decide (u = x.syds.graph.vertexEquiv ⟨i, hi⟩))) := by
      intro i hi
      have hlen : (x.syds.evolveDir
            (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).length =
          x.syds.numVertices :=
        x.syds.length_evolveDir
          (by rw [SyDSInstance.length_singletonBits, SyDSInstance.numVertices_eq])
      rw [← x.syds.hammingWeight_configOfBits hlen, x.syds.configOfBits_evolveDir,
        x.syds.configOfBits_singletonBits hi]
    constructor
    · rintro ⟨v, hv1, hle⟩
      let i := x.syds.graph.vertexEquiv.symm v
      refine ⟨i.1, i.2, ?_, ?_⟩
      · have hval : x.syds.graph.distinctVertices.getD i.1 0 = v.1 := by
          have := congrArg Subtype.val (x.syds.graph.vertexEquiv.apply_symm_apply v)
          rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
        rwa [hval]
      · rw [hstep i.1 i.2]
        simpa [i] using hle
    · rintro ⟨i, hi, ht1, hle⟩
      refine ⟨x.syds.graph.vertexEquiv ⟨i, hi⟩, ?_, ?_⟩
      · change x.syds.threshOf (x.syds.graph.vertexEquiv ⟨i, hi⟩).1 ≤ 1
        rwa [Cslib.Complexity.Graph.vertexEquiv_apply]
      · rwa [← hstep i hi]

/-! ### Case 4: Complete Graphs (Claim 4.1.4 & Algorithm 2, `main.tex:526-537, 573-618`) -/

section CompleteAbstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a complete graph (`S.graph = ⊤`), every vertex's closed neighborhood is `Finset.univ`, so
`S.activeCount C v = hammingWeight C` (`main.tex:530`). -/
theorem complete_activeCount_eq_hammingWeight (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) (C : V → Bool) (v : V) :
    S.activeCount C v = hammingWeight C := by
  rw [ThreshSyDS.activeCount_eq_card_filter, hammingWeight_eq_card_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ThreshSyDS.mem_closedNbhd, hcomp]
  simp [eq_or_ne]

/-- Fixed-point characterization on a complete graph: `C` is a fixed point iff
`∀ v, C v = true ↔ S.threshold v ≤ hammingWeight C`. -/
theorem complete_isFixedPoint_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) (C : V → Bool) :
    S.IsFixedPoint C ↔ ∀ v, C v = true ↔ S.threshold v ≤ hammingWeight C := by
  rw [ThreshSyDS.isFixedPoint_iff]
  simp only [complete_activeCount_eq_hammingWeight S hcomp]

/-- Downward closure of thresholds in any fixed point on a complete graph (`main.tex:530, 536`):
if `u` is active and `τ_v ≤ τ_u`, then `v` is also active. -/
theorem complete_downward_closed (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) {C : V → Bool} (hfp : S.IsFixedPoint C)
    {u v : V} (hu : C u = true) (hle : S.threshold v ≤ S.threshold u) :
    C v = true := by
  rw [complete_isFixedPoint_iff S hcomp] at hfp
  exact (hfp v).2 (hle.trans ((hfp u).1 hu))

/-- Lower threshold level set `{u : V | S.threshold u ≤ t}` (`⋃_{l=1}^k V_l` in Algorithm 2,
`main.tex:583-601`). -/
@[expose]
def levelSet (S : ThreshSyDS V) (t : ℕ) : Finset V :=
  Finset.univ.filter fun u => S.threshold u ≤ t

/-- Configuration `I` activating all vertices with threshold at most `t` (Algorithm 2). -/
@[expose]
def levelConfig (S : ThreshSyDS V) (t : ℕ) : V → Bool :=
  fun u => decide (S.threshold u ≤ t)

omit [DecidableEq V] in
/-- `hammingWeight (levelConfig S t) = (levelSet S t).card`. -/
theorem hammingWeight_levelConfig (S : ThreshSyDS V) (t : ℕ) :
    hammingWeight (levelConfig S t) = (levelSet S t).card := by
  rw [hammingWeight_eq_card_filter]
  simp [levelConfig, levelSet]

/-- On a complete graph, if `t ≤ (levelSet S t).card` and some vertex has threshold `≤ t`, then
evolving from `levelConfig S t` produces a nontrivial fixed point (`main.tex:534`). -/
theorem complete_levelConfig_evolves_to_fp (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) {t : ℕ} (hsat : t ≤ (levelSet S t).card)
    (hne : (levelSet S t).Nonempty) :
    S.IsNontrivialFixedPoint ((S.successor)^[Fintype.card V] (levelConfig S t)) := by
  have hle : levelConfig S t ≤ S.successor (levelConfig S t) := by
    intro u
    by_cases hu : S.threshold u ≤ t
    · rw [ThreshSyDS.successor_apply, complete_activeCount_eq_hammingWeight S hcomp,
        hammingWeight_levelConfig]
      simp only [levelConfig, hu, decide_true]
      exact decide_eq_true (hu.trans hsat) ▸ le_rfl
    · simp [levelConfig, hu]
  have hfp := iterate_isFixedPoint_of_le S.successor_monotone hle
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀t : S.threshold v₀ ≤ t := (Finset.mem_filter.1 hv₀).2
  have hge := le_iterate_of_le S.successor_monotone hle (Fintype.card V) v₀
  have htrue : (S.successor)^[Fintype.card V] (levelConfig S t) v₀ = true := by
    simp only [levelConfig, hv₀t, decide_true] at hge
    exact Bool.eq_true_of_true_le hge
  exact ⟨hfp, (isNontrivial_iff_exists _).2 ⟨v₀, htrue⟩⟩

/-- **Claim 4.1.4 & Algorithm 2 optimality** (`alg:nminfpe_complete`, `main.tex:526-537, 573-618`):
on a complete graph, let `v*` have the minimum threshold among all vertices `v` satisfying
`τ_v ≤ |{u : τ_u ≤ τ_v}|`. Then `I* = S.successor^[|V|] (levelConfig S (τ_{v*}))` is the unique
least (hence nontrivial minimum) fixed point of `S`. -/
theorem complete_alg2_optimal (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) {v_star : V}
    (hsat : S.threshold v_star ≤ (levelSet S (S.threshold v_star)).card)
    (hmin : ∀ v : V, S.threshold v ≤ (levelSet S (S.threshold v)).card →
      S.threshold v_star ≤ S.threshold v) :
    let I_star := (S.successor)^[Fintype.card V] (levelConfig S (S.threshold v_star))
    S.IsNontrivialFixedPoint I_star ∧
    (∀ C, S.IsNontrivialFixedPoint C → I_star ≤ C) ∧
    S.IsNontrivialMinFixedPoint I_star := by
  intro I_star
  have hne : (levelSet S (S.threshold v_star)).Nonempty :=
    ⟨v_star, Finset.mem_filter.2 ⟨Finset.mem_univ v_star, le_rfl⟩⟩
  have hnt : S.IsNontrivialFixedPoint I_star :=
    complete_levelConfig_evolves_to_fp S hcomp hsat hne
  have hdom : ∀ C, S.IsNontrivialFixedPoint C → I_star ≤ C := by
    intro C ⟨hCfp, hCnt⟩
    let A : Finset V := Finset.univ.filter fun u => C u = true
    have hA : A.Nonempty := by
      obtain ⟨u, hu⟩ := (isNontrivial_iff_exists C).1 hCnt
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩⟩
    obtain ⟨v_max, hv_max_A, hv_max⟩ := Finset.exists_max_image A S.threshold hA
    have hCv_max : C v_max = true := (Finset.mem_filter.1 hv_max_A).2
    have hA_sub : A ⊆ levelSet S (S.threshold v_max) := by
      intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hv_max u hu⟩
    have hv_max_sat : S.threshold v_max ≤ (levelSet S (S.threshold v_max)).card := by
      have h1 := ((complete_isFixedPoint_iff S hcomp C).1 hCfp v_max).1 hCv_max
      have h2 : hammingWeight C = A.card := rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_le_card hA_sub)
    have htle : S.threshold v_star ≤ S.threshold v_max := hmin v_max hv_max_sat
    have hI_le : levelConfig S (S.threshold v_star) ≤ C := by
      intro u
      by_cases hu : S.threshold u ≤ S.threshold v_star
      · have hCu : C u = true :=
          complete_downward_closed S hcomp hCfp hCv_max (hu.trans htle)
        simp [levelConfig, hu, hCu]
      · simp [levelConfig, hu]
    exact iterate_le_of_isFixedPoint S.successor_monotone hI_le hCfp (Fintype.card V)
  exact ⟨hnt, hdom, hnt, fun C hC => hammingWeight_mono (hdom C hC)⟩

/-- Decision equivalence for Claim 4.1.4 on a complete graph: `S` has a nontrivial fixed point of
Hamming weight `≤ q` iff some vertex `v` satisfies `τ_v ≤ |levelSet S τ_v|` and
`H(S.successor^[|V|] (levelConfig S τ_v)) ≤ q`. -/
theorem complete_nmin_fpe_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hcomp : S.graph = ⊤) (q : ℕ) :
    (∃ C, S.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ q) ↔
      ∃ v : V, S.threshold v ≤ (levelSet S (S.threshold v)).card ∧
        hammingWeight ((S.successor)^[Fintype.card V] (levelConfig S (S.threshold v))) ≤ q := by
  constructor
  · rintro ⟨C, hC, hCle⟩
    let T_sat : Finset V :=
      Finset.univ.filter fun v => S.threshold v ≤ (levelSet S (S.threshold v)).card
    have hT_nonempty : T_sat.Nonempty := by
      let A : Finset V := Finset.univ.filter fun u => C u = true
      have hA : A.Nonempty := by
        obtain ⟨u, hu⟩ := (isNontrivial_iff_exists C).1 hC.2
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩⟩
      obtain ⟨v_max, hv_max_A, hv_max⟩ := Finset.exists_max_image A S.threshold hA
      have hCv_max : C v_max = true := (Finset.mem_filter.1 hv_max_A).2
      have hA_sub : A ⊆ levelSet S (S.threshold v_max) := fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, hv_max u hu⟩
      have h1 := ((complete_isFixedPoint_iff S hcomp C).1 hC.1 v_max).1 hCv_max
      exact ⟨v_max, Finset.mem_filter.2 ⟨Finset.mem_univ v_max,
        h1.trans (Finset.card_le_card hA_sub)⟩⟩
    obtain ⟨v_star, hv_star_mem, hv_star_min⟩ :=
      Finset.exists_min_image T_sat S.threshold hT_nonempty
    have hsat : S.threshold v_star ≤ (levelSet S (S.threshold v_star)).card :=
      (Finset.mem_filter.1 hv_star_mem).2
    have hmin : ∀ v : V, S.threshold v ≤ (levelSet S (S.threshold v)).card →
        S.threshold v_star ≤ S.threshold v := fun v hv =>
      hv_star_min v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    obtain ⟨_, hdom, _⟩ := complete_alg2_optimal S hcomp hsat hmin
    exact ⟨v_star, hsat, (hammingWeight_mono (hdom C hC)).trans hCle⟩
  · rintro ⟨v, hsat, hle⟩
    have hne : (levelSet S (S.threshold v)).Nonempty :=
      ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, le_rfl⟩⟩
    exact ⟨_, complete_levelConfig_evolves_to_fp S hcomp hsat hne, hle⟩

end CompleteAbstract

/-- Subtype of `NMinFPEInstance` whose underlying induced graph is complete (`main.tex:492`). -/
abbrev CompleteNMinFPEInstance : Type :=
  {x : NMinFPEInstance // x.syds.graph.induced = ⊤}

/-- Canonical binary encoding for `CompleteNMinFPEInstance`, inheriting `encNMinFPE`. -/
@[expose]
def encCompleteNMinFPE : CompleteNMinFPEInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNMinFPE

/-- `NMIN-FPE` restricted to complete graphs (`main.tex:492`). -/
@[expose]
def CompleteNMinFPE : Set CompleteNMinFPEInstance :=
  {x | x.1 ∈ NMinFPE}

/-- Executable polynomial-time decider for Case 4 (Claim 4.1.4 & Algorithm 2). -/
@[expose]
def completeDecider (x : NMinFPEInstance) : Bool :=
  let vs := x.syds.graph.distinctVertices
  vs.any fun v =>
    let t := x.syds.threshOf v
    let init := vs.map fun u => decide (x.syds.threshOf u ≤ t)
    decide (t ≤ init.count true) &&
      decide ((x.syds.evolveUndir init).count true ≤ x.q)

/-- **Theorem 5.1, Case 4** (`claim4:nminfpe_p` / Claim 4.1.4, `main.tex:492, 526-537`):
`NMIN-FPE` on complete graphs belongs to `P`. -/
theorem complete_nmin_fpe_mem_P :
    CompleteNMinFPE ∈ Cslib.Complexity.P encCompleteNMinFPE := by
  refine ⟨fun x => completeDecider x.1, ?_, ?_⟩
  · have hdec : ComputableInPolyTime completeDecider encNMinFPE encBool := by
      unfold completeDecider
      have hvs : ComputableInPolyTime
          (fun x : NMinFPEInstance => x.syds.graph.distinctVertices)
          encNMinFPE (encList encNat) := by fun_prop
      refine ComputableInPolyTime.anyWithInput (encA := encNat) hvs ?_
      have ht : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ => p.1.syds.threshOf p.2)
          (encPair encNMinFPE encNat) encNat :=
        SyDSInstance.computableInPolyTime_threshOf (by fun_prop) (by fun_prop)
      have hinit : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            p.1.syds.graph.distinctVertices.map fun u =>
              decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2))
          (encPair encNMinFPE encNat) encBits := by
        refine ComputableInPolyTime.mapToBitsWithInput (enc := encNat)
          (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
        have htu : ComputableInPolyTime
            (fun q : (NMinFPEInstance × ℕ) × ℕ => q.1.1.syds.threshOf q.2)
            (encPair (encPair encNMinFPE encNat) encNat) encNat :=
          SyDSInstance.computableInPolyTime_threshOf (by fun_prop) (by fun_prop)
        exact ComputableInPolyTime.binary_le' htu (ht.comp (ComputableInPolyTime.fst _ _))
      have hinit_cnt : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            (p.1.syds.graph.distinctVertices.map fun u =>
              decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2)).count true)
          (encPair encNMinFPE encNat) encUnary :=
        ComputableInPolyTime.bitsCountWithInput hinit (ComputableInPolyTime.const true)
      have hsat : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            decide (p.1.syds.threshOf p.2 ≤
              (p.1.syds.graph.distinctVertices.map fun u =>
                decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2)).count true))
          (encPair encNMinFPE encNat) encBool :=
        ComputableInPolyTime.binary_le' ht
          (ComputableInPolyTime.unary_to_binary.comp hinit_cnt)
      have hev : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            p.1.syds.evolveUndir
              (p.1.syds.graph.distinctVertices.map fun u =>
                decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2)))
          (encPair encNMinFPE encNat) encBits :=
        SyDSInstance.computableInPolyTime_evolveUndir.comp
          ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.syds)
            (encPair encNMinFPE encNat) encSyDS).prod hinit)
      have hev_cnt : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            (p.1.syds.evolveUndir
              (p.1.syds.graph.distinctVertices.map fun u =>
                decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2))).count true)
          (encPair encNMinFPE encNat) encUnary :=
        ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
      have hle : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            decide ((p.1.syds.evolveUndir
              (p.1.syds.graph.distinctVertices.map fun u =>
                decide (p.1.syds.threshOf u ≤ p.1.syds.threshOf p.2))).count true ≤ p.1.q))
          (encPair encNMinFPE encNat) encBool :=
        ComputableInPolyTime.binary_le'
          (ComputableInPolyTime.unary_to_binary.comp hev_cnt) (by fun_prop)
      exact ComputableInPolyTime.bool_and' hsat hle
    exact hdec.comp computableInPolyTime_subtype_val
  · intro ⟨x, hcomp⟩
    simp only [CompleteNMinFPE, Set.mem_ofPred_eq, mem_NMinFPE_iff, completeDecider,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [complete_nmin_fpe_iff x.syds.toThreshSyDS hcomp x.q]
    have hlevel : ∀ (v : {v // v ∈ x.syds.graph.vertices}),
        let init := x.syds.graph.distinctVertices.map fun u =>
          decide (x.syds.threshOf u ≤ x.syds.threshOf v.1)
        x.syds.configOfBits init = levelConfig x.syds.toThreshSyDS (x.syds.threshOf v.1) ∧
        init.count true = (levelSet x.syds.toThreshSyDS (x.syds.threshOf v.1)).card ∧
        (x.syds.evolveUndir init).count true =
          hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
            {u // u ∈ x.syds.graph.vertices}]
              (levelConfig x.syds.toThreshSyDS (x.syds.threshOf v.1))) := by
      intro v init
      have hcfg : x.syds.configOfBits init =
          levelConfig x.syds.toThreshSyDS (x.syds.threshOf v.1) := by
        funext u
        let j := x.syds.graph.vertexEquiv.symm u
        have hu : x.syds.graph.vertexEquiv j = u := x.syds.graph.vertexEquiv.apply_symm_apply u
        rw [← hu, x.syds.configOfBits_vertexEquiv]
        simp only [init, List.getD_eq_getElem, List.length_map, j.2, List.getElem_map]
        have hval : x.syds.graph.distinctVertices[j.1] = u.1 := by
          have := congrArg Subtype.val hu
          rwa [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ j.2] at this
        simp only [levelConfig, SyDSInstance.toThreshSyDS_threshold, hval, hu]
      have hinit_len : init.length = x.syds.numVertices := by
        rw [SyDSInstance.numVertices_eq]
        exact List.length_map _
      have hcnt1 : init.count true =
          (levelSet x.syds.toThreshSyDS (x.syds.threshOf v.1)).card := by
        rw [← x.syds.hammingWeight_configOfBits hinit_len, hcfg, hammingWeight_levelConfig]
      have hev_len : (x.syds.evolveUndir init).length = x.syds.numVertices :=
        x.syds.length_evolveUndir hinit_len
      have hcnt2 : (x.syds.evolveUndir init).count true =
          hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
            {u // u ∈ x.syds.graph.vertices}]
              (levelConfig x.syds.toThreshSyDS (x.syds.threshOf v.1))) := by
        rw [← x.syds.hammingWeight_configOfBits hev_len, x.syds.configOfBits_evolveUndir, hcfg]
      exact ⟨hcfg, hcnt1, hcnt2⟩
    constructor
    · rintro ⟨v, hsat, hle⟩
      obtain ⟨_, hcnt1, hcnt2⟩ := hlevel v
      refine ⟨v.1, (x.syds.graph.mem_distinctVertices).2 v.2, ?_, ?_⟩
      · rwa [hcnt1]
      · rwa [hcnt2]
    · rintro ⟨v, hv_mem, hsat, hle⟩
      have hv : v ∈ x.syds.graph.vertices := (x.syds.graph.mem_distinctVertices).1 hv_mem
      obtain ⟨_, hcnt1, hcnt2⟩ := hlevel ⟨v, hv⟩
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · change x.syds.threshOf v ≤ (levelSet x.syds.toThreshSyDS (x.syds.threshOf v)).card
        rwa [← hcnt1]
      · change hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
            {u // u ∈ x.syds.graph.vertices}]
              (levelConfig x.syds.toThreshSyDS (x.syds.threshOf v))) ≤ x.q
        rwa [← hcnt2]

/-! ### Combined Theorem 5.1 (`thm:special_poly`, `main.tex:483-493`) -/

/-- **Theorem 5.1** (`thm:special_poly`, numbered "Theorem 4.1" in `main.tex:483-493`):
`NMIN-FPE` for `(Bool, Thresh)`-SyDSs admits polynomial-time algorithms in all four restricted
classes: (1) zero-threshold vertex present, (2) progressive threshold model, (3) directed acyclic
graphs, and (4) complete graphs. -/
theorem nmin_fpe_special_cases_mem_P :
    ZeroThreshNMinFPE ∈ Cslib.Complexity.P encZeroThreshNMinFPE ∧
    ProgNMinFPE ∈ Cslib.Complexity.P encNMinFPE ∧
    DagNMinFPE ∈ Cslib.Complexity.P encDagNMinFPE ∧
    CompleteNMinFPE ∈ Cslib.Complexity.P encCompleteNMinFPE :=
  ⟨nmin_fpe_zeroThresh_mem_P, prog_nmin_fpe_mem_P, dag_nmin_fpe_mem_P, complete_nmin_fpe_mem_P⟩

end Papers.arxiv_2301_04090
