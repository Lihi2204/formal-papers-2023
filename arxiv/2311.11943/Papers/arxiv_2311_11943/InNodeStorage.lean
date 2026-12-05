module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Load-Balanced In-Node Checksum Storage and Optimal Systematic MDS Coding

This module formalizes load-balanced in-node checksum distributions, the surviving-checksum lower
bound, the optimal checksum block count, in-node systematic MDS coding and recovery, equivalence
with conventional MDS encoding, and the 2D QR grid specialization from Quang Minh Nguyen, Iain
Weissburg, and Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR Decomposition"*
(`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.natDivCeil`, `inNodeABar`, `inNodeBBar`, `nodeBlockCount`,
  `IsLoadBalancedChecksumDist`, `isLoadBalancedChecksumDist_iff`, `IsBalancedDataDist`,
  `canonicalProc`: load-balanced checksum and balanced data-block processor distributions.
* `Papers.arxiv_2311_11943.CanRecoverInNode`, `encodeBlockChecksums`,
  `canRecoverInNode_iff_blockRecovery`, `lem_in_node_lb`, `lem_in_node_lb_real`: linear in-node
  fault-recovery model and surviving-checksum lower bound.
* `Papers.arxiv_2311_11943.inNodeMinChecksums`, `forall_surviving_ge_iff_le_K`,
  `thm_in_node_opt`, `thm_in_node_opt_real`: minimum checksum threshold and optimality theorem.
* `Papers.arxiv_2311_11943.inNodeSysMDSMatrix`, `recoverFailedBlock`, `recoverFailedBlock_eq`,
  `recoverFailedMatrixBlock_eq`, `thm_in_node_mds`, `thm_in_node_mds_of_isMDS`,
  `rem_alt_in_node_sub_eq`, `rem_alt_in_node`, `inNodeQRChecksums`, `inNodeMinChecksums_self`,
  `inNodeMinChecksums_is_tight`: in-node systematic MDS coding, explicit linear decoder,
  conventional MDS equivalence, and 2D QR grid specialization.

## Source correspondence

* Section 4 (`in_node.tex:24-66`,
  `\eqref{eq:in_node_main}`, `\eqref{eq:in_node_cksum}`): `IsLoadBalancedChecksumDist`,
  `thm_in_node_opt`, `thm_in_node_opt_real`, `inNodeSysMDSMatrix`,
  `encodeBlockChecksums_inNodeSysMDSMatrix`, `thm_in_node_mds`, `thm_in_node_mds_of_isMDS`,
  `rem_alt_in_node_sub_eq`, `rem_alt_in_node`.
* Section 5.3 (`q_factor_protection.tex:314`): `inNodeQRChecksums`, `inNodeMinChecksums_self`,
  `realCast_inNodeQRChecksums`.
* Appendix D.1--D.2 (`app_in_node.tex:2-70`, `\eqref{eq:in_node_lem}`):
  `lem_in_node_lb`, `lem_in_node_lb_real`, `forall_surviving_ge_iff_le_K`, `recoverFailedBlock_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix

/-! ### Integer Ceiling Arithmetic and Load-Balanced In-Node Distributions -/

/-- Rounded-up natural-number division `(a + b - 1) / b`, equal to `⌈(a : ℝ) / (b : ℝ)⌉₊` when
`0 < b`. -/
def natDivCeil (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Definitional unfolding of `natDivCeil`. -/
theorem natDivCeil_def (a b : ℕ) : natDivCeil a b = (a + b - 1) / b := by rfl

/-- Galois-connection characterization of `natDivCeil` for a positive denominator. -/
theorem natDivCeil_le_iff {a b c : ℕ} (hb : 0 < b) : natDivCeil a b ≤ c ↔ a ≤ c * b := by
  rw [natDivCeil_def, ← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hb, Nat.add_one_mul]; omega

/-- Strict lower-bound characterization of `natDivCeil` for a positive denominator. -/
theorem lt_natDivCeil_iff {a b c : ℕ} (hb : 0 < b) : c < natDivCeil a b ↔ c * b < a := by
  rw [← not_le, natDivCeil_le_iff hb, not_le]

/-- Truncated division never exceeds rounded-up division for `0 < P`. -/
theorem div_le_natDivCeil (K : ℕ) {P : ℕ} (hP : 0 < P) : K / P ≤ natDivCeil K P := by
  rw [natDivCeil_def]; exact Nat.div_le_div_right (by omega)

/-- Rounded-up division equals truncated division if and only if `P` divides `K`. -/
theorem natDivCeil_eq_div_iff_dvd {K P : ℕ} (hP : 0 < P) : natDivCeil K P = K / P ↔ P ∣ K := by
  have hle := div_le_natDivCeil K hP
  have hdiv := Nat.div_add_mod K P
  rw [Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun h ↦ ?_, fun hmod ↦ le_antisymm ?_ hle⟩
  · have hmul : K ≤ K / P * P := (natDivCeil_le_iff hP).mp (by omega)
    rw [Nat.mul_comm] at hmul; omega
  · rw [natDivCeil_le_iff hP, Nat.mul_comm]; omega

/-- When `P` does not divide `K`, rounded-up division equals `(K / P) + 1`. -/
theorem natDivCeil_eq_div_add_one_of_not_dvd {K P : ℕ} (hP : 0 < P) (hndvd : ¬ P ∣ K) :
    natDivCeil K P = K / P + 1 := by
  have h1 := div_le_natDivCeil K hP
  have h2 : natDivCeil K P ≤ K / P + 1 := by
    rw [natDivCeil_le_iff hP, Nat.add_one_mul, Nat.mul_comm]
    have := Nat.div_add_mod K P; have := Nat.mod_lt K hP; omega
  have h3 : natDivCeil K P ≠ K / P := mt (natDivCeil_eq_div_iff_dvd hP).mp hndvd
  omega

/-- Canceling a common positive right factor inside `natDivCeil`. -/
theorem natDivCeil_mul_right (a : ℕ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    natDivCeil (a * c) (b * c) = natDivCeil a b := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  apply le_antisymm
  · rw [natDivCeil_le_iff hbc, ← Nat.mul_assoc, Nat.mul_le_mul_right_iff hc]
    exact (natDivCeil_le_iff hb).mp le_rfl
  · rw [natDivCeil_le_iff hb]
    have h := (natDivCeil_le_iff hbc).mp (le_refl (natDivCeil (a * c) (b * c)))
    rwa [← Nat.mul_assoc, Nat.mul_le_mul_right_iff hc] at h

/-- Integer cast of `natDivCeil K P` agrees with `⌈(K : ℝ) / (P : ℝ)⌉` for `0 < P`. -/
theorem intCast_natDivCeil_eq_ceil (K : ℕ) {P : ℕ} (hP : 0 < P) :
    (natDivCeil K P : ℤ) = ⌈(K : ℝ) / (P : ℝ)⌉ := by
  symm; rw [Int.ceil_eq_iff]
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  refine ⟨(lt_div_iff₀ hPR).mpr ?_, (div_le_iff₀ hPR).mpr ?_⟩
  · rcases Nat.eq_zero_or_pos (natDivCeil K P) with h0 | hpos
    · have hK0 : K = 0 := by have := (natDivCeil_le_iff hP).mp (Nat.le_of_eq h0); omega
      rw [h0]; simp [hK0, hPR]
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hlt : c * P < K := (lt_natDivCeil_iff hP).mp (by omega)
      calc (((natDivCeil K P : ℤ) : ℝ) - 1) * (P : ℝ)
          = (c : ℝ) * (P : ℝ) := by push_cast [hc]; ring
        _ < (K : ℝ) := by exact_mod_cast hlt
  · exact_mod_cast (natDivCeil_le_iff hP).mp le_rfl

/-- Integer cast of `K / P` agrees with `⌊(K : ℝ) / (P : ℝ)⌋` for `0 < P`. -/
theorem intCast_div_eq_floor (K : ℕ) {P : ℕ} (hP : 0 < P) :
    ((K / P : ℕ) : ℤ) = ⌊(K : ℝ) / (P : ℝ)⌋ := by
  symm; rw [Int.floor_eq_iff]
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  refine ⟨(le_div_iff₀ hPR).mpr (by exact_mod_cast Nat.div_mul_le_self K P),
    (div_lt_iff₀ hPR).mpr ?_⟩
  have hlt : K < (K / P + 1) * P := by
    rw [Nat.add_one_mul, Nat.mul_comm]
    have := Nat.div_add_mod K P; have := Nat.mod_lt K hP; omega
  push_cast; exact_mod_cast hlt

/-- `natDivCeil K P` agrees with `⌈(K : ℝ) / (P : ℝ)⌉₊` for `0 < P`. -/
theorem natDivCeil_eq_natCeil (K : ℕ) {P : ℕ} (hP : 0 < P) :
    natDivCeil K P = ⌈(K : ℝ) / (P : ℝ)⌉₊ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [Int.natCast_ceil_eq_ceil (by positivity), intCast_natDivCeil_eq_ceil K hP]

/-- Number of nodes `ā = K - P * (K / P)` holding `⌈K / P⌉` checksum blocks. -/
def inNodeABar (P K : ℕ) : ℕ := K - P * (K / P)

/-- Number of nodes `b̄ = P - K + P * (K / P)` holding `⌊K / P⌋` checksum blocks, written
`P + P * (K / P) - K` to avoid natural-number truncation when `P < K`. -/
def inNodeBBar (P K : ℕ) : ℕ := P + P * (K / P) - K

/-- `inNodeABar P K` equals the remainder `K % P`. -/
theorem inNodeABar_eq_mod (P K : ℕ) : inNodeABar P K = K % P := by
  change K - P * (K / P) = K % P; have := Nat.div_add_mod K P; omega

/-- `inNodeABar P K` and `inNodeBBar P K` partition all `P` nodes for `0 < P`. -/
theorem inNodeABar_add_inNodeBBar {P : ℕ} (hP : 0 < P) (K : ℕ) :
    inNodeABar P K + inNodeBBar P K = P := by
  change (K - P * (K / P)) + (P + P * (K / P) - K) = P
  have := Nat.div_add_mod K P; have := Nat.mod_lt K hP; omega

/-- Integer cast of `inNodeBBar P K` matches `P - K + P * ⌊(K : ℝ) / (P : ℝ)⌋`. -/
theorem intCast_inNodeBBar {P : ℕ} (hP : 0 < P) (K : ℕ) :
    (inNodeBBar P K : ℤ) = (P : ℤ) - (K : ℤ) + (P : ℤ) * ⌊(K : ℝ) / (P : ℝ)⌋ := by
  rw [← intCast_div_eq_floor K hP]; change ((P + P * (K / P) - K : ℕ) : ℤ) = _
  have := Nat.div_add_mod K P; have := Nat.mod_lt K hP; omega

/-- Total checksum block identity `ā * ⌈K / P⌉ + b̄ * ⌊K / P⌋ = K` for `0 < P`. -/
theorem inNodeABar_mul_add_inNodeBBar_mul {P : ℕ} (hP : 0 < P) (K : ℕ) :
    inNodeABar P K * natDivCeil K P + inNodeBBar P K * (K / P) = K := by
  have hab := inNodeABar_add_inNodeBBar hP K
  by_cases hdvd : P ∣ K
  · have ha : inNodeABar P K = 0 := by rw [inNodeABar_eq_mod, Nat.mod_eq_zero_of_dvd hdvd]
    have hb : inNodeBBar P K = P := by omega
    rw [ha, hb, zero_mul, zero_add, Nat.mul_div_cancel' hdvd]
  · rw [natDivCeil_eq_div_add_one_of_not_dvd hP hdvd]
    calc inNodeABar P K * (K / P + 1) + inNodeBBar P K * (K / P)
        = (inNodeABar P K + inNodeBBar P K) * (K / P) + inNodeABar P K := by ring
      _ = P * (K / P) + K % P := by rw [hab, inNodeABar_eq_mod]
      _ = K := Nat.div_add_mod K P

/-- Number of blocks assigned to processor `p : Fin P` under `proc`. -/
def nodeBlockCount {N P : ℕ} (proc : Fin N → Fin P) (p : Fin P) : ℕ :=
  (Finset.univ.filter (fun i ↦ proc i = p)).card

/-- Definitional unfolding of `nodeBlockCount`. -/
theorem nodeBlockCount_def {N P : ℕ} (proc : Fin N → Fin P) (p : Fin P) :
    nodeBlockCount proc p = (Finset.univ.filter (fun i ↦ proc i = p)).card := by rfl

private theorem sum_const_nat {α : Type*} (S : Finset α) (g : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ S, g x = c) : ∑ x ∈ S, g x = S.card * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

private theorem sum_subtype_filter {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (g : α → β) :
    (∑ x : {x : α // p x}, g x.1) = ∑ x ∈ Finset.univ.filter p, g x :=
  (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ Finset.mem_filter_univ _) g).symm

/-- Size of `{x : Fin N // proc x ∈ S}` equals the sum of `nodeBlockCount proc` over `S`. -/
theorem card_subtype_mem_eq_sum_nodeBlockCount {N P : ℕ} (proc : Fin N → Fin P)
    (S : Finset (Fin P)) :
    Fintype.card {x : Fin N // proc x ∈ S} = ∑ p ∈ S, nodeBlockCount proc p := by
  rw [Fintype.card_subtype]
  have hbi : Finset.univ.filter (fun x : Fin N ↦ proc x ∈ S) =
      S.biUnion (fun p ↦ Finset.univ.filter (fun x : Fin N ↦ proc x = p)) := by ext x; simp
  rw [hbi, Finset.card_biUnion]; · rfl
  intro p _ q _ hpq; refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hpq ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  exact hx1.symm.trans hx2

/-- Summing `nodeBlockCount proc` across all processors yields `N`. -/
theorem sum_nodeBlockCount {N P : ℕ} (proc : Fin N → Fin P) :
    ∑ p : Fin P, nodeBlockCount proc p = N := by
  simpa using (card_subtype_mem_eq_sum_nodeBlockCount proc Finset.univ).symm

/-- Load-balanced checksum distribution: `ā` nodes hold `⌈K / P⌉` checksum blocks and `b̄` nodes
hold `⌊K / P⌋` checksum blocks. -/
def IsLoadBalancedChecksumDist {P K : ℕ} (procC : Fin K → Fin P) : Prop :=
  ∃ S_a S_b : Finset (Fin P),
    Disjoint S_a S_b ∧ S_a ∪ S_b = Finset.univ ∧
      S_a.card = inNodeABar P K ∧ S_b.card = inNodeBBar P K ∧
      (∀ p ∈ S_a, nodeBlockCount procC p = natDivCeil K P) ∧
      (∀ p ∈ S_b, nodeBlockCount procC p = K / P)

/-- A checksum assignment on `P > 0` nodes is load-balanced iff every node's block count lies in
`[K / P, natDivCeil K P]`. -/
theorem isLoadBalancedChecksumDist_iff {P K : ℕ} (hP : 0 < P) (procC : Fin K → Fin P) :
    IsLoadBalancedChecksumDist procC ↔
      ∀ p : Fin P, K / P ≤ nodeBlockCount procC p ∧ nodeBlockCount procC p ≤ natDivCeil K P := by
  constructor
  · rintro ⟨S_a, S_b, _, hunion, _, _, ha, hb⟩ p
    have hp : p ∈ S_a ∪ S_b := hunion.symm ▸ Finset.mem_univ p
    rcases Finset.mem_union.mp hp with hpa | hpb
    · rw [ha p hpa]; exact ⟨div_le_natDivCeil K hP, le_rfl⟩
    · rw [hb p hpb]; exact ⟨le_rfl, div_le_natDivCeil K hP⟩
  · intro hbounds
    by_cases hdvd : P ∣ K
    · have hceq := (natDivCeil_eq_div_iff_dvd hP).mpr hdvd
      have ha0 : inNodeABar P K = 0 := by rw [inNodeABar_eq_mod, Nat.mod_eq_zero_of_dvd hdvd]
      have hbP : inNodeBBar P K = P := by have := inNodeABar_add_inNodeBBar hP K; omega
      refine ⟨∅, Finset.univ, Finset.disjoint_empty_left _, Finset.empty_union _,
        by simp [ha0], by simp [hbP], by simp, fun p _ ↦ ?_⟩
      have := hbounds p; omega
    · have hceq := natDivCeil_eq_div_add_one_of_not_dvd hP hdvd
      let S_a := Finset.univ.filter (fun p ↦ nodeBlockCount procC p = natDivCeil K P)
      let S_b := Finset.univ.filter (fun p ↦ nodeBlockCount procC p = K / P)
      have hdisj : Disjoint S_a S_b := Finset.disjoint_left.mpr fun p ha hb ↦ by
        simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
      have hunion : S_a ∪ S_b = Finset.univ := by
        ext p; simp only [S_a, S_b, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; have := hbounds p; omega
      have hcards : S_a.card + S_b.card = P := by
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
      have hsum : S_a.card * (K / P + 1) + S_b.card * (K / P) = K := by
        have h1 := sum_const_nat S_a (nodeBlockCount procC) (K / P + 1) fun p hp ↦ by
          have := (Finset.mem_filter.mp hp).2; omega
        have h2 := sum_const_nat S_b (nodeBlockCount procC) (K / P) fun p hp ↦
          (Finset.mem_filter.mp hp).2
        have hu := Finset.sum_union hdisj (f := nodeBlockCount procC)
        rw [hunion, sum_nodeBlockCount] at hu; omega
      have hSa : S_a.card = inNodeABar P K := by
        change S_a.card = K - P * (K / P)
        have hlin : (S_a.card + S_b.card) * (K / P) + S_a.card = K := by linarith
        rw [hcards] at hlin; omega
      have hSb : S_b.card = inNodeBBar P K := by have := inNodeABar_add_inNodeBBar hP K; omega
      exact ⟨S_a, S_b, hdisj, hunion, hSa, hSb,
        fun _ hp ↦ (Finset.mem_filter.mp hp).2, fun _ hp ↦ (Finset.mem_filter.mp hp).2⟩

/-- Balanced data-block distribution: every processor holds `L / P` data blocks. -/
def IsBalancedDataDist {P L : ℕ} (procD : Fin L → Fin P) : Prop :=
  ∀ p : Fin P, nodeBlockCount procD p = L / P

/-- Any balanced data distribution across `P` processors forces `P ∣ L`. -/
theorem IsBalancedDataDist.dvd {P L : ℕ} {procD : Fin L → Fin P}
    (hD : IsBalancedDataDist procD) : P ∣ L := by
  have h1 := sum_const_nat Finset.univ (nodeBlockCount procD) (L / P) fun p _ ↦ hD p
  rw [sum_nodeBlockCount, Finset.card_univ, Fintype.card_fin] at h1
  exact ⟨L / P, h1⟩

/-- Canonical round-robin block-to-processor assignment `i ↦ i % P`. -/
def canonicalProc {P : ℕ} (hP : 0 < P) (N : ℕ) : Fin N → Fin P :=
  fun i ↦ ⟨i.1 % P, Nat.mod_lt _ hP⟩

/-- Exact fiber-size formula for `canonicalProc`. -/
theorem nodeBlockCount_canonicalProc {P : ℕ} (hP : 0 < P) (N : ℕ) (p : Fin P) :
    nodeBlockCount (canonicalProc hP N) p = if p.1 < N % P then N / P + 1 else N / P := by
  rw [nodeBlockCount_def, ← Fintype.card_subtype]
  have hdiv := Nat.div_add_mod N P
  let m : ℕ := if p.1 < N % P then N / P + 1 else N / P
  suffices Equiv {x : Fin N // canonicalProc hP N x = p} (Fin m) by
    simpa [m] using Fintype.card_congr this
  refine { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1 / P, ?_⟩
           invFun := fun q ↦ ⟨⟨P * q.1 + p.1, ?_⟩, ?_⟩
           left_inv := ?_, right_inv := ?_ }
  · have hxp : x.1 % P = p.1 := congrArg Fin.val hx
    have hxdiv := Nat.div_add_mod x.1 P
    dsimp [m]; split_ifs with hlt <;> by_contra hge
    · have hmul := Nat.mul_le_mul_left P (show N / P + 1 ≤ x.1 / P by omega)
      have := Nat.mod_lt N hP; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    · have hmul := Nat.mul_le_mul_left P (show N / P ≤ x.1 / P by omega); omega
  · have hq := q.2; dsimp [m] at hq; split_ifs at hq with hlt
    · have hmul := Nat.mul_le_mul_left P (show q.1 ≤ N / P by omega); omega
    · have hmul := Nat.mul_le_mul_left P (show q.1 + 1 ≤ N / P by omega)
      have := p.2; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · ext; simp [canonicalProc, Nat.mod_eq_of_lt p.2]
  · rintro ⟨x, hx⟩; ext; dsimp
    rw [← show x.1 % P = p.1 from congrArg Fin.val hx]; exact Nat.div_add_mod x.1 P
  · intro q; ext; dsimp
    rw [Nat.mul_add_div hP, Nat.div_eq_of_lt p.2, add_zero]

/-- Round-robin checksum assignment is load-balanced for every `K` and `0 < P`. -/
theorem isLoadBalancedChecksumDist_canonicalProc {P : ℕ} (hP : 0 < P) (K : ℕ) :
    IsLoadBalancedChecksumDist (canonicalProc hP K) := by
  rw [isLoadBalancedChecksumDist_iff hP]; intro p; rw [nodeBlockCount_canonicalProc]
  split_ifs with hlt
  · have hndvd : ¬ P ∣ K := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [natDivCeil_eq_div_add_one_of_not_dvd hP hndvd]; omega
  · exact ⟨le_rfl, div_le_natDivCeil K hP⟩

/-- Round-robin data assignment is balanced whenever `P ∣ L`. -/
theorem isBalancedDataDist_canonicalProc {P L : ℕ} (hP : 0 < P) (hdvd : P ∣ L) :
    IsBalancedDataDist (canonicalProc hP L) := by
  intro p; rw [nodeBlockCount_canonicalProc, Nat.mod_eq_zero_of_dvd hdvd]
  split_ifs with h; · omega
  · rfl

/-! ### Linear In-Node Recovery Model and Surviving-Checksum Lower Bound -/

/-- In-node `f`-failure recoverability: for every `failed` processor set of size at most `f`,
`D : Fin L → F` is uniquely determined by surviving nodes' data and checksums. -/
def CanRecoverInNode {P L K : ℕ} {F : Type*} [Semiring F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F)
    (f : ℕ) : Prop :=
  ∀ failed : Finset (Fin P), failed.card ≤ f →
    Function.Injective (fun D : Fin L → F ↦
      ((fun j : {j : Fin L // procD j ∉ failed} ↦ D j.1),
       (fun i : {i : Fin K // procC i ∉ failed} ↦ (M *ᵥ D) i.1)))

/-- Definitional unfolding of `CanRecoverInNode`. -/
theorem canRecoverInNode_def {P L K : ℕ} {F : Type*} [Semiring F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F) (f : ℕ) :
    CanRecoverInNode procD procC M f ↔
      ∀ failed : Finset (Fin P), failed.card ≤ f →
        Function.Injective (fun D : Fin L → F ↦
          ((fun j : {j : Fin L // procD j ∉ failed} ↦ D j.1),
           (fun i : {i : Fin K // procC i ∉ failed} ↦ (M *ᵥ D) i.1))) := by rfl

/-- Module-valued (e.g. matrix-block-valued) linear checksum encoding `∑ j, M i j • D j`. -/
def encodeBlockChecksums {L K : ℕ} {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (M : Matrix (Fin K) (Fin L) F) (D : Fin L → V) (i : Fin K) : V :=
  ∑ j : Fin L, M i j • D j

/-- Evaluation of `encodeBlockChecksums` at checksum index `i`. -/
@[simp]
theorem encodeBlockChecksums_apply {L K : ℕ} {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] (M : Matrix (Fin K) (Fin L) F) (D : Fin L → V) (i : Fin K) :
    encodeBlockChecksums M D i = ∑ j : Fin L, M i j • D j := by rfl

/-- For scalar blocks `V = F`, `encodeBlockChecksums M D` coincides with `M *ᵥ D`. -/
@[simp]
theorem encodeBlockChecksums_eq_mulVec {L K : ℕ} {F : Type*} [Semiring F]
    (M : Matrix (Fin K) (Fin L) F) (D : Fin L → F) :
    encodeBlockChecksums M D = M *ᵥ D := by
  ext i; simp [encodeBlockChecksums_apply, Matrix.mulVec, dotProduct]

/-- Linear map sending missing data on `failed` processors to their contribution on surviving
checksums outside `failed`. -/
def inNodeFailedToSurvivingLinMap {P L K : ℕ} {F : Type*} [CommRing F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F)
    (failed : Finset (Fin P)) :
    ({j : Fin L // procD j ∈ failed} → F) →ₗ[F] ({i : Fin K // procC i ∉ failed} → F) where
  toFun x i := ∑ j : {j : Fin L // procD j ∈ failed}, M i.1 j.1 * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem mulVec_split_failed {P L K : ℕ} {F : Type*} [CommRing F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F)
    (failed : Finset (Fin P)) (D : Fin L → F) (i : {i : Fin K // procC i ∉ failed}) :
    (M *ᵥ D) i.1 =
      inNodeFailedToSurvivingLinMap procD procC M failed (fun j ↦ D j.1) i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ procD j ∉ failed), M i.1 j * D j := by
  rw [← encodeBlockChecksums_eq_mulVec, encodeBlockChecksums_apply]
  simp only [smul_eq_mul, inNodeFailedToSurvivingLinMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_subtype_filter (fun j : Fin L ↦ procD j ∈ failed) (fun j ↦ M i.1 j * D j)]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ procD j ∈ failed)
    (fun j ↦ M i.1 j * D j)).symm

/-- Over a commutative ring, `CanRecoverInNode` is equivalent to injectivity of
`inNodeFailedToSurvivingLinMap` for every failed node set of size at most `f`. -/
theorem canRecoverInNode_iff_injective_linMap {P L K : ℕ} {F : Type*} [CommRing F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F) (f : ℕ) :
    CanRecoverInNode procD procC M f ↔
      ∀ failed : Finset (Fin P), failed.card ≤ f →
        Function.Injective (inNodeFailedToSurvivingLinMap procD procC M failed) := by
  constructor
  · intro hrec failed hcard x₁ x₂ hx
    let ext0 : ({j : Fin L // procD j ∈ failed} → F) → (Fin L → F) :=
      fun x j ↦ if hj : procD j ∈ failed then x ⟨j, hj⟩ else 0
    have hmul : ∀ x i,
        (M *ᵥ ext0 x) i.1 = inNodeFailedToSurvivingLinMap procD procC M failed x i := by
      intro x i
      rw [mulVec_split_failed procD procC M failed (ext0 x) i]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ procD j ∉ failed),
          M i.1 j * ext0 x j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [ext0, (Finset.mem_filter.mp hj).2]
      have h1 : (fun j : {j : Fin L // procD j ∈ failed} ↦ ext0 x j.1) = x := by
        ext j; simp [ext0, j.2]
      rw [h0, add_zero, h1]
    have hD : ext0 x₁ = ext0 x₂ := hrec failed hcard <| Prod.ext
      (funext fun j ↦ by change ext0 x₁ j.1 = ext0 x₂ j.1; simp [ext0, j.2])
      (funext fun i ↦ by
        change (M *ᵥ ext0 x₁) i.1 = (M *ᵥ ext0 x₂) i.1
        rw [hmul x₁ i, hmul x₂ i, hx])
    ext j; simpa [ext0, j.2] using congrFun hD j.1
  · intro hinj failed hcard D₁ D₂ hEq
    have hEqD : ∀ j, procD j ∉ failed → D₁ j = D₂ j := fun j hj ↦
      congrFun (congrArg Prod.fst hEq) ⟨j, hj⟩
    have hlin : inNodeFailedToSurvivingLinMap procD procC M failed (fun j ↦ D₁ j.1) =
        inNodeFailedToSurvivingLinMap procD procC M failed (fun j ↦ D₂ j.1) := by
      ext i
      have hc : (M *ᵥ D₁) i.1 = (M *ᵥ D₂) i.1 := congrFun (congrArg Prod.snd hEq) i
      rw [mulVec_split_failed procD procC M failed D₁ i,
        mulVec_split_failed procD procC M failed D₂ i] at hc
      have hsurv : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ procD j ∉ failed), M i.1 j * D₁ j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ procD j ∉ failed), M i.1 j * D₂ j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hEqD j (Finset.mem_filter.mp hj).2]
      rw [hsurv] at hc; exact add_right_cancel hc
    have hfailEq := hinj failed hcard hlin
    ext j; by_cases hj : procD j ∈ failed
    · exact congrFun hfailEq ⟨j, hj⟩
    · exact hEqD j hj

/-- Over a field `F`, scalar in-node recovery (`CanRecoverInNode`) is equivalent to unique
recovery of module-valued blocks `D : Fin L → V` for any nontrivial `F`-vector space `V`. -/
theorem canRecoverInNode_iff_blockRecovery {P L K : ℕ} {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Nontrivial V]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (M : Matrix (Fin K) (Fin L) F) (f : ℕ) :
    CanRecoverInNode procD procC M f ↔
      ∀ failed : Finset (Fin P), failed.card ≤ f →
        Function.Injective (fun D : Fin L → V ↦
          ((fun j : {j : Fin L // procD j ∉ failed} ↦ D j.1),
           (fun i : {i : Fin K // procC i ∉ failed} ↦ encodeBlockChecksums M D i.1))) := by
  constructor
  · intro hrec failed hcard D₁ D₂ hEq
    have hinj := (canRecoverInNode_iff_injective_linMap procD procC M f).mp hrec failed hcard
    have hEqD : ∀ j, procD j ∉ failed → D₁ j = D₂ j := fun j hj ↦
      congrFun (congrArg Prod.fst hEq) ⟨j, hj⟩
    have hEqC : ∀ i, procC i ∉ failed →
        encodeBlockChecksums M D₁ i = encodeBlockChecksums M D₂ i := fun i hi ↦
      congrFun (congrArg Prod.snd hEq) ⟨i, hi⟩
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (inNodeFailedToSurvivingLinMap procD procC M failed) (LinearMap.ker_eq_bot.mpr hinj)
    have hg_basis : ∀ (j₀ j : {j : Fin L // procD j ∈ failed}),
        (∑ i : {i : Fin K // procC i ∉ failed},
          g (Pi.single i (1 : F)) j₀ * M i.1 j.1) = if j₀ = j then 1 else 0 := by
      intro j₀ j
      have hexpand : inNodeFailedToSurvivingLinMap procD procC M failed (Pi.single j 1) =
          ∑ i : {i : Fin K // procC i ∉ failed}, M i.1 j.1 • Pi.single i (1 : F) := by
        ext i₀; simp [inNodeFailedToSurvivingLinMap, Pi.single_apply]
      have h1 : g (inNodeFailedToSurvivingLinMap procD procC M failed (Pi.single j 1)) =
          Pi.single j 1 := LinearMap.congr_fun hg (Pi.single j 1)
      rw [hexpand, map_sum] at h1
      have h2 := congrFun h1 j₀
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
      simpa [mul_comm, eq_comm] using h2
    have hzero_sum : ∀ i : {i : Fin K // procC i ∉ failed},
        ∑ j : {j : Fin L // procD j ∈ failed}, M i.1 j.1 • (D₁ j.1 - D₂ j.1) = 0 := by
      intro i
      rw [sum_subtype_filter (fun j : Fin L ↦ procD j ∈ failed)
        (fun j ↦ M i.1 j • (D₁ j - D₂ j))]
      have hc : ∑ j : Fin L, M i.1 j • (D₁ j - D₂ j) = 0 := by
        simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← encodeBlockChecksums_apply,
          ← encodeBlockChecksums_apply, hEqC i.1 i.2, sub_self]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin L ↦ procD j ∈ failed)] at hc
      have hsurv0 : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ procD j ∉ failed),
          M i.1 j • (D₁ j - D₂ j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [hEqD j (Finset.mem_filter.mp hj).2, sub_self, smul_zero]
      rwa [hsurv0, add_zero] at hc
    ext j; by_cases hj : procD j ∈ failed
    · let j₀ : {j : Fin L // procD j ∈ failed} := ⟨j, hj⟩
      refine sub_eq_zero.mp ?_
      calc D₁ j₀.1 - D₂ j₀.1
          = ∑ j' : {j : Fin L // procD j ∈ failed},
              (if j₀ = j' then (1 : F) else 0) • (D₁ j'.1 - D₂ j'.1) := by simp
        _ = ∑ j' : {j : Fin L // procD j ∈ failed},
              (∑ i : {i : Fin K // procC i ∉ failed},
                g (Pi.single i (1 : F)) j₀ * M i.1 j'.1) • (D₁ j'.1 - D₂ j'.1) :=
              Finset.sum_congr rfl fun j' _ ↦ by rw [hg_basis j₀ j']
        _ = ∑ j' : {j : Fin L // procD j ∈ failed},
              ∑ i : {i : Fin K // procC i ∉ failed},
                g (Pi.single i (1 : F)) j₀ • (M i.1 j'.1 • (D₁ j'.1 - D₂ j'.1)) :=
              Finset.sum_congr rfl fun j' _ ↦ by
                rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = ∑ i : {i : Fin K // procC i ∉ failed},
              g (Pi.single i (1 : F)) j₀ •
                ∑ j' : {j : Fin L // procD j ∈ failed}, M i.1 j'.1 • (D₁ j'.1 - D₂ j'.1) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.smul_sum.symm
        _ = 0 := by simp_rw [hzero_sum, smul_zero, Finset.sum_const_zero]
    · exact hEqD j hj
  · intro hV failed hcard D₁ D₂ hEq
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hsmul : ∀ D : Fin L → F, ∀ i : Fin K,
        encodeBlockChecksums M (fun j ↦ D j • v₀) i = ((M *ᵥ D) i) • v₀ := by
      intro D i
      rw [← encodeBlockChecksums_eq_mulVec, encodeBlockChecksums_apply,
        encodeBlockChecksums_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_smul (M i j) (D j) v₀).symm
    have hV_eq : (fun j ↦ D₁ j • v₀) = (fun j ↦ D₂ j • v₀) := hV failed hcard <| Prod.ext
      (funext fun j ↦ by
        change D₁ j.1 • v₀ = D₂ j.1 • v₀
        exact congrArg (· • v₀) (congrFun (congrArg Prod.fst hEq) j))
      (funext fun i ↦ by
        change encodeBlockChecksums M (fun j ↦ D₁ j • v₀) i.1 =
          encodeBlockChecksums M (fun j ↦ D₂ j • v₀) i.1
        have hi : (M *ᵥ D₁) i.1 = (M *ᵥ D₂) i.1 := congrFun (congrArg Prod.snd hEq) i
        rw [hsmul D₁ i.1, hsmul D₂ i.1, hi])
    ext j
    have hsub : (D₁ j - D₂ j) • v₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact congrFun hV_eq j
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- Under balanced data and load-balanced checksum distributions, `f`-node fault recovery forces
every surviving split `(a, b)` with `a + b = P - f`, `a ≤ ā`, `b ≤ b̄` to carry at least
`f * (L / P)` checksum blocks. -/
theorem lem_in_node_lb {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {M : Matrix (Fin K) (Fin L) F}
    (_hP : 0 < P) (hD : IsBalancedDataDist procD) (hC : IsLoadBalancedChecksumDist procC)
    (hf : f ≤ P) (hrec : CanRecoverInNode procD procC M f)
    {a b : ℕ} (hab : a + b = P - f) (ha : a ≤ inNodeABar P K) (hb : b ≤ inNodeBBar P K) :
    f * (L / P) ≤ a * natDivCeil K P + b * (K / P) := by
  rcases hC with ⟨S_a, S_b, hdisj, _, hSa, hSb, hcnt_a, hcnt_b⟩
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (hSa ▸ ha)
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (hSb ▸ hb)
  have hdisj' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hdisj
  let surv : Finset (Fin P) := A' ∪ B'
  let failed : Finset (Fin P) := survᶜ
  have hsurv_card : surv.card = P - f := by
    rw [Finset.card_union_of_disjoint hdisj', hA'card, hB'card, hab]
  have hfailed_card : failed.card = f := by
    rw [Finset.card_compl, Fintype.card_fin, hsurv_card]; omega
  have hinj := (canRecoverInNode_iff_injective_linMap procD procC M f).mp hrec failed (by omega)
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrank
  have hdom : Fintype.card {j : Fin L // procD j ∈ failed} = f * (L / P) := by
    rw [card_subtype_mem_eq_sum_nodeBlockCount,
      sum_const_nat failed (nodeBlockCount procD) (L / P) fun p _ ↦ hD p, hfailed_card]
  have hcod : Fintype.card {i : Fin K // procC i ∉ failed} =
      a * natDivCeil K P + b * (K / P) := by
    have heqv : {i : Fin K // procC i ∉ failed} ≃ {i : Fin K // procC i ∈ surv} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [failed]
    rw [Fintype.card_congr heqv, card_subtype_mem_eq_sum_nodeBlockCount,
      Finset.sum_union hdisj',
      sum_const_nat A' (nodeBlockCount procC) (natDivCeil K P) fun p hp ↦ hcnt_a p (hA'sub hp),
      sum_const_nat B' (nodeBlockCount procC) (K / P) fun p hp ↦ hcnt_b p (hB'sub hp),
      hA'card, hB'card]
  omega

/-- Real-valued ceiling/floor formulation of `lem_in_node_lb`. -/
theorem lem_in_node_lb_real {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {M : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hD : IsBalancedDataDist procD) (hC : IsLoadBalancedChecksumDist procC)
    (hf : f ≤ P) (hrec : CanRecoverInNode procD procC M f)
    {a b : ℕ} (hab : a + b = P - f) (ha : a ≤ inNodeABar P K) (hb : b ≤ inNodeBBar P K) :
    (f : ℝ) * (L : ℝ) / (P : ℝ) ≤
      (a : ℝ) * (⌈(K : ℝ) / (P : ℝ)⌉ : ℝ) + (b : ℝ) * (⌊(K : ℝ) / (P : ℝ)⌋ : ℝ) := by
  have hnat := lem_in_node_lb hP hD hC hf hrec hab ha hb
  have hPR : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLP : ((L / P : ℕ) : ℝ) = (L : ℝ) / (P : ℝ) := by
    obtain ⟨d, rfl⟩ := hD.dvd
    rw [Nat.mul_div_cancel_left d hP]; push_cast; exact (mul_div_cancel_left₀ (d : ℝ) hPR).symm
  have hceil : (natDivCeil K P : ℝ) = (⌈(K : ℝ) / (P : ℝ)⌉ : ℝ) := by
    rw [← intCast_natDivCeil_eq_ceil K hP, Int.cast_natCast]
  have hfloor : ((K / P : ℕ) : ℝ) = (⌊(K : ℝ) / (P : ℝ)⌋ : ℝ) := by
    rw [← intCast_div_eq_floor K hP, Int.cast_natCast]
  have hcast : ((f * (L / P) : ℕ) : ℝ) ≤
      ((a * natDivCeil K P + b * (K / P) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  rwa [hLP, hceil, hfloor, mul_div_assoc'] at hcast

/-! ### Minimum Checksum Count and Combinatorial Threshold Equivalence -/

/-- Minimum number of checksum blocks `(f * (L / P)) + f * ⌈(f * L) / ((P - f) * P)⌉` required to
recover from any `f` node failures under load-balanced in-node storage. -/
def inNodeMinChecksums (P L f : ℕ) : ℕ :=
  f * (L / P) + f * natDivCeil (f * L) ((P - f) * P)

/-- Definitional unfolding of `inNodeMinChecksums`. -/
theorem inNodeMinChecksums_def (P L f : ℕ) :
    inNodeMinChecksums P L f = f * (L / P) + f * natDivCeil (f * L) ((P - f) * P) := by rfl

/-- Worst-case number of surviving checksum blocks across `P - f` surviving nodes. -/
def worstCaseSurvivingChecksums (P K f : ℕ) : ℕ :=
  if P - f ≤ inNodeBBar P K then (P - f) * (K / P)
  else (P - f - inNodeBBar P K) * natDivCeil K P + inNodeBBar P K * (K / P)

private theorem worstCaseSurvivingChecksums_of_le {P K f : ℕ} (hle : P - f ≤ inNodeBBar P K) :
    worstCaseSurvivingChecksums P K f = (P - f) * (K / P) := by
  unfold worstCaseSurvivingChecksums; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

private theorem worstCaseSurvivingChecksums_of_lt {P K f : ℕ} (hP : 0 < P)
    (hlt : inNodeBBar P K < P - f) :
    f * natDivCeil K P ≤ K ∧ worstCaseSurvivingChecksums P K f = K - f * natDivCeil K P := by
  have hab := inNodeABar_add_inNodeBBar hP K
  have htot := inNodeABar_mul_add_inNodeBBar_mul hP K
  have hfa : f ≤ inNodeABar P K := by omega
  have hfc : f * natDivCeil K P ≤ inNodeABar P K * natDivCeil K P := Nat.mul_le_mul_right _ hfa
  refine ⟨by omega, ?_⟩
  unfold worstCaseSurvivingChecksums
  rw [ite_eq_right_iff.mpr (by omega), show P - f - inNodeBBar P K = inNodeABar P K - f by omega]
  have hmul : (inNodeABar P K - f) * natDivCeil K P + f * natDivCeil K P =
      inNodeABar P K * natDivCeil K P := by rw [← add_mul, Nat.sub_add_cancel hfa]
  omega

/-- Closed-form minimum of `a * ⌈K / P⌉ + b * ⌊K / P⌋` over valid `(a, b)` splits of `P - f`. -/
theorem forall_surviving_ge_iff_worstCase {P K f target : ℕ} (hP : 0 < P) (hf : f ≤ P) :
    (∀ a b : ℕ, a + b = P - f → a ≤ inNodeABar P K → b ≤ inNodeBBar P K →
      target ≤ a * natDivCeil K P + b * (K / P)) ↔
      target ≤ worstCaseSurvivingChecksums P K f := by
  have habar := inNodeABar_add_inNodeBBar hP K
  have hqc := div_le_natDivCeil K hP
  constructor
  · intro hall; unfold worstCaseSurvivingChecksums; split_ifs with hle
    · simpa using hall 0 (P - f) (by omega) (by omega) hle
    · exact hall (P - f - inNodeBBar P K) (inNodeBBar P K) (by omega) (by omega) le_rfl
  · intro hmin a b hab ha hb
    refine le_trans hmin ?_; unfold worstCaseSurvivingChecksums; split_ifs with hle
    · calc (P - f) * (K / P) = a * (K / P) + b * (K / P) := by rw [← hab, add_mul]
        _ ≤ a * natDivCeil K P + b * (K / P) := by gcongr
    · have hd_eq : a - (P - f - inNodeBBar P K) = inNodeBBar P K - b := by omega
      have ha_ge : P - f - inNodeBBar P K ≤ a := by omega
      have hsub1 : b * (K / P) + (inNodeBBar P K - b) * (K / P) = inNodeBBar P K * (K / P) := by
        rw [← add_mul, Nat.add_sub_of_le hb]
      have hsub2 : (P - f - inNodeBBar P K) * natDivCeil K P +
          (a - (P - f - inNodeBBar P K)) * natDivCeil K P = a * natDivCeil K P := by
        rw [← add_mul, Nat.add_sub_of_le ha_ge]
      have hstep : (inNodeBBar P K - b) * (K / P) ≤
          (a - (P - f - inNodeBBar P K)) * natDivCeil K P := by rw [hd_eq]; gcongr
      omega

/-- Exact combinatorial equivalence between the surviving-checksum condition across all `(a, b)`
splits and `inNodeMinChecksums P L f ≤ K`. -/
theorem forall_surviving_ge_iff_le_K {P L K f : ℕ} (hP : 0 < P) (hdvd : P ∣ L) (hf : f < P) :
    (∀ a b : ℕ, a + b = P - f → a ≤ inNodeABar P K → b ≤ inNodeBBar P K →
      f * (L / P) ≤ a * natDivCeil K P + b * (K / P)) ↔
      inNodeMinChecksums P L f ≤ K := by
  rw [forall_surviving_ge_iff_worstCase hP (Nat.le_of_lt hf), inNodeMinChecksums_def]
  obtain ⟨d, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left d hP]
  have hPf : 0 < P - f := by omega
  have hcancel : natDivCeil (f * (P * d)) ((P - f) * P) = natDivCeil (f * d) (P - f) := by
    rw [show f * (P * d) = (f * d) * P by ring]; exact natDivCeil_mul_right (f * d) hPf hP
  rw [hcancel]
  let c₀ := natDivCeil (f * d) (P - f)
  change f * d ≤ worstCaseSurvivingChecksums P K f ↔ f * d + f * c₀ ≤ K
  constructor
  · intro hsurv
    by_cases hle : P - f ≤ inNodeBBar P K
    · rw [worstCaseSurvivingChecksums_of_le hle] at hsurv
      have hc₀_le : c₀ ≤ K / P :=
        (natDivCeil_le_iff hPf).mpr (by rw [Nat.mul_comm (K / P)]; exact hsurv)
      have hfc₀ : f * c₀ ≤ f * (K / P) := Nat.mul_le_mul_left f hc₀_le
      have hsum : f * d + f * c₀ ≤ P * (K / P) := by
        calc f * d + f * c₀ ≤ (P - f) * (K / P) + f * (K / P) := add_le_add hsurv hfc₀
          _ = P * (K / P) := by rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hf)]
      exact le_trans hsum (Nat.mul_div_le K P)
    · have hlt_b : inNodeBBar P K < P - f := by omega
      obtain ⟨hfcK, hw⟩ := worstCaseSurvivingChecksums_of_lt hP hlt_b
      rw [hw] at hsurv
      have hupper : K - f * natDivCeil K P ≤ (P - f) * natDivCeil K P := by
        rw [← hw]; unfold worstCaseSurvivingChecksums; rw [ite_eq_right_iff.mpr (by omega)]
        calc (P - f - inNodeBBar P K) * natDivCeil K P + inNodeBBar P K * (K / P)
            ≤ (P - f - inNodeBBar P K) * natDivCeil K P + inNodeBBar P K * natDivCeil K P := by
              gcongr; exact div_le_natDivCeil K hP
          _ = (P - f) * natDivCeil K P := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hc₀_le : c₀ ≤ natDivCeil K P := (natDivCeil_le_iff hPf).mpr <| by
        rw [Nat.mul_comm (natDivCeil K P)]; exact le_trans hsurv hupper
      have hfc₀ := Nat.mul_le_mul_left f hc₀_le
      omega
  · intro hK
    by_cases hle : P - f ≤ inNodeBBar P K
    · rw [worstCaseSurvivingChecksums_of_le hle]
      by_contra hlt
      have hlt' : (K / P) * (P - f) < f * d := by rw [Nat.mul_comm (K / P)]; omega
      have hq_lt : K / P + 1 ≤ c₀ := (lt_natDivCeil_iff hPf).mpr hlt'
      have hfc₀ : f * (K / P) + f ≤ f * c₀ := by
        have h1 := Nat.mul_le_mul_left f hq_lt; rwa [Nat.mul_add, Nat.mul_one] at h1
      have hK_le : K ≤ P * (K / P) + f := by
        have : inNodeBBar P K = P + P * (K / P) - K := rfl
        have := Nat.mul_div_le K P; omega
      have hPq : (P - f) * (K / P) + f * (K / P) = P * (K / P) := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hf)]
      omega
    · have hlt_b : inNodeBBar P K < P - f := by omega
      obtain ⟨hfcK, hw⟩ := worstCaseSurvivingChecksums_of_lt hP hlt_b
      rw [hw]
      by_cases hc_le : natDivCeil K P ≤ c₀
      · have := Nat.mul_le_mul_left f hc_le; omega
      · have hPqf : P * (K / P) + f < K := by
          have : inNodeBBar P K = P + P * (K / P) - K := rfl
          have := Nat.mul_div_le K P; omega
        have hndvd : ¬ P ∣ K := fun hdvdK ↦ by
          have ha0 : inNodeABar P K = 0 := by
            rw [inNodeABar_eq_mod, Nat.mod_eq_zero_of_dvd hdvdK]
          have := inNodeABar_add_inNodeBBar hP K; omega
        have hceq := natDivCeil_eq_div_add_one_of_not_dvd hP hndvd
        have hc₀_q : c₀ ≤ K / P := by omega
        have hfd_le : f * d ≤ (P - f) * (K / P) := by
          rw [Nat.mul_comm (P - f)]; exact (natDivCeil_le_iff hPf).mp hc₀_q
        have hPq : (P - f) * (K / P) + f * (K / P) = P * (K / P) := by
          rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hf)]
        have hfc_eq : f * natDivCeil K P = f * (K / P) + f := by
          rw [hceq, Nat.mul_add, Nat.mul_one]
        omega

/-- Optimality lower bound on the checksum block count `K` needed to tolerate `f` failed nodes. -/
theorem thm_in_node_opt {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {M : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC) (hrec : CanRecoverInNode procD procC M f) :
    inNodeMinChecksums P L f ≤ K :=
  (forall_surviving_ge_iff_le_K hP hD.dvd hf).mp fun _ _ hab ha hb ↦
    lem_in_node_lb hP hD hC (Nat.le_of_lt hf) hrec hab ha hb

/-- Real-valued ceiling formulation of the optimal in-node checksum lower bound. -/
theorem thm_in_node_opt_real {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {M : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC) (hrec : CanRecoverInNode procD procC M f) :
    ((f * L : ℕ) : ℝ) / (P : ℝ) +
        (f : ℝ) * (⌈((f * L : ℕ) : ℝ) / (((P - f) * P : ℕ) : ℝ)⌉ : ℝ) ≤ (K : ℝ) := by
  have hcast : (inNodeMinChecksums P L f : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast thm_in_node_opt hP hf hD hC hrec
  have hPR : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLP : ((f * (L / P) : ℕ) : ℝ) = ((f * L : ℕ) : ℝ) / (P : ℝ) := by
    obtain ⟨d, rfl⟩ := hD.dvd
    rw [Nat.mul_div_cancel_left d hP]; push_cast; ring_nf
    rw [mul_assoc, mul_inv_cancel₀ hPR, mul_one]
  have hceil : (natDivCeil (f * L) ((P - f) * P) : ℝ) =
      (⌈((f * L : ℕ) : ℝ) / (((P - f) * P : ℕ) : ℝ)⌉ : ℝ) := by
    rw [← intCast_natDivCeil_eq_ceil (f * L) (Nat.mul_pos (by omega) hP), Int.cast_natCast]
  rw [inNodeMinChecksums_def, Nat.cast_add, hLP,
    Nat.cast_mul f (natDivCeil (f * L) ((P - f) * P)), hceil] at hcast
  exact hcast

/-! ### In-Node Systematic MDS Coding, Explicit Recovery, and 2D QR Specialization -/

/-- In-node systematic MDS encoding matrix zeroing entries `(i, j)` where `procD j = procC i`. -/
def inNodeSysMDSMatrix {P L K : ℕ} {R : Type*} [Zero R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R) :
    Matrix (Fin K) (Fin L) R :=
  Matrix.of fun i j ↦ if procD j = procC i then 0 else Gtilde i j

/-- Definitional unfolding of `inNodeSysMDSMatrix`. -/
theorem inNodeSysMDSMatrix_def {P L K : ℕ} {R : Type*} [Zero R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R) :
    inNodeSysMDSMatrix procD procC Gtilde =
      Matrix.of fun i j ↦ if procD j = procC i then 0 else Gtilde i j := by rfl

/-- Entrywise evaluation of `inNodeSysMDSMatrix`. -/
@[simp]
theorem inNodeSysMDSMatrix_apply {P L K : ℕ} {R : Type*} [Zero R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R)
    (i : Fin K) (j : Fin L) :
    inNodeSysMDSMatrix procD procC Gtilde i j =
      if procD j = procC i then 0 else Gtilde i j := by rfl

/-- Module/block checksum formula `C_i = ∑_{procD j ≠ procC i} Gtilde_{i,j} • D_j`. -/
theorem encodeBlockChecksums_inNodeSysMDSMatrix {P L K : ℕ} {R V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R)
    (D : Fin L → V) (i : Fin K) :
    encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ procD j ≠ procC i), Gtilde i j • D j := by
  rw [encodeBlockChecksums_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ procD j ≠ procC i)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ procD j ≠ procC i),
      inNodeSysMDSMatrix procD procC Gtilde i j • D j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have heq : procD j = procC i := not_ne_iff.mp (Finset.mem_filter.mp hj).2
    simp [heq]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.mem_filter.mp hj).2]

/-- Scalar checksum formula summing exclusively over data blocks outside `procC i`'s node. -/
theorem inNodeSysMDSMatrix_mulVec {P L K : ℕ} {R : Type*} [Semiring R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R)
    (D : Fin L → R) (i : Fin K) :
    (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D) i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ procD j ≠ procC i), Gtilde i j * D j := by
  rw [← encodeBlockChecksums_eq_mulVec]
  simpa [smul_eq_mul] using encodeBlockChecksums_inNodeSysMDSMatrix procD procC Gtilde D i

/-- Subtracting surviving nodes' data blocks from a surviving checksum block leaves a pure
`Gtilde`-weighted combination of failed nodes' data blocks. -/
theorem survivingChecksum_sub_survivingData_eq {P L K : ℕ} {R V : Type*} [Ring R]
    [AddCommGroup V] [Module R V]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R)
    (D : Fin L → V) {failed : Finset (Fin P)} {i : Fin K} (hi : procC i ∉ failed) :
    encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D i -
        ∑ j ∈ Finset.univ.filter (fun j ↦ procD j ∉ failed ∧ procD j ≠ procC i),
          Gtilde i j • D j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ procD j ∈ failed), Gtilde i j • D j := by
  rw [encodeBlockChecksums_inNodeSysMDSMatrix]
  have hpart : Finset.univ.filter (fun j ↦ procD j ≠ procC i) =
      Finset.univ.filter (fun j ↦ procD j ∈ failed) ∪
        Finset.univ.filter (fun j ↦ procD j ∉ failed ∧ procD j ≠ procC i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hne ↦ if hj : procD j ∈ failed then Or.inl hj else Or.inr ⟨hj, hne⟩,
      fun h ↦ h.elim (fun hj heq ↦ hi (heq ▸ hj)) And.right⟩
  have hdisj : Disjoint (Finset.univ.filter (fun j ↦ procD j ∈ failed))
      (Finset.univ.filter (fun j ↦ procD j ∉ failed ∧ procD j ≠ procC i)) :=
    Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
      (Finset.mem_filter.mp hj2).2.1 (Finset.mem_filter.mp hj1).2
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_right]

/-- Under `inNodeMinChecksums P L f ≤ K`, any failure pattern `failed` of size `r ≤ f < P` leaves
at least `r * (L / P)` surviving checksum blocks. -/
theorem card_failed_data_le_surviving_checksums {P L K f : ℕ}
    {procD : Fin L → Fin P} {procC : Fin K → Fin P}
    (hP : 0 < P) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC) (hK : inNodeMinChecksums P L f ≤ K)
    {failed : Finset (Fin P)} (hfail : failed.card ≤ f) :
    Fintype.card {j : Fin L // procD j ∈ failed} ≤
      Fintype.card {i : Fin K // procC i ∉ failed} := by
  have hdata : Fintype.card {j : Fin L // procD j ∈ failed} = failed.card * (L / P) := by
    rw [card_subtype_mem_eq_sum_nodeBlockCount,
      sum_const_nat failed (nodeBlockCount procD) (L / P) fun p _ ↦ hD p]
  have hcompl_ge : P - f ≤ failedᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨surv₀, hsurv₀_sub, hsurv₀_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  rcases hC with ⟨S_a, S_b, hdisj, hunion, hSa, hSb, hcnt_a, hcnt_b⟩
  let A' := surv₀ ∩ S_a; let B' := surv₀ ∩ S_b
  have hdisj' : Disjoint A' B' :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have hunion' : A' ∪ B' = surv₀ := by
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
  have hab : A'.card + B'.card = P - f := by
    rw [← Finset.card_union_of_disjoint hdisj', hunion', hsurv₀_card]
  have hlb := (forall_surviving_ge_iff_le_K hP hD.dvd hf).mpr hK A'.card B'.card hab
    (hSa ▸ Finset.card_le_card Finset.inter_subset_right)
    (hSb ▸ Finset.card_le_card Finset.inter_subset_right)
  have hsurv₀_sum : A'.card * natDivCeil K P + B'.card * (K / P) =
      ∑ p ∈ surv₀, nodeBlockCount procC p := by
    rw [← hunion', Finset.sum_union hdisj',
      sum_const_nat A' (nodeBlockCount procC) (natDivCeil K P)
        fun p hp ↦ hcnt_a p (Finset.mem_inter.mp hp).2,
      sum_const_nat B' (nodeBlockCount procC) (K / P)
        fun p hp ↦ hcnt_b p (Finset.mem_inter.mp hp).2]
  have hsurv_all : ∑ p ∈ surv₀, nodeBlockCount procC p ≤
      Fintype.card {i : Fin K // procC i ∉ failed} := by
    have heqv : {i : Fin K // procC i ∉ failed} ≃ {i : Fin K // procC i ∈ failedᶜ} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    rw [Fintype.card_congr heqv, card_subtype_mem_eq_sum_nodeBlockCount]
    exact Finset.sum_le_sum_of_subset hsurv₀_sub
  have hfl := Nat.mul_le_mul_right (L / P) hfail
  omega

/-- Explicit linear decoder reconstructing failed data blocks via the inverse of an `m × m`
submatrix of `Gtilde`. -/
noncomputable def recoverFailedBlock {P L K m : ℕ} {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) F)
    (failed : Finset (Fin P))
    (rowEmb : Fin m ↪ {i : Fin K // procC i ∉ failed})
    (colEquiv : Fin m ≃ {j : Fin L // procD j ∈ failed})
    (survData : {j : Fin L // procD j ∉ failed} → V)
    (survChecksums : {i : Fin K // procC i ∉ failed} → V) (v : Fin m) : V :=
  let Gsub : Matrix (Fin m) (Fin m) F :=
    Gtilde.submatrix (fun u ↦ (rowEmb u).1) (fun w ↦ (colEquiv w).1)
  ∑ u : Fin m, Gsub⁻¹ v u •
    (survChecksums (rowEmb u) -
      ∑ j : {j : Fin L // procD j ∉ failed},
        if procD j.1 ≠ procC (rowEmb u).1 then Gtilde (rowEmb u).1 j.1 • survData j else 0)

/-- Correctness of `recoverFailedBlock` for arbitrary module-valued blocks `D : Fin L → V`. -/
theorem recoverFailedBlock_eq {P L K m : ℕ} {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) {Gtilde : Matrix (Fin K) (Fin L) F}
    (hMDS : IsTotallyNonsingular Gtilde) (failed : Finset (Fin P))
    (rowEmb : Fin m ↪ {i : Fin K // procC i ∉ failed})
    (colEquiv : Fin m ≃ {j : Fin L // procD j ∈ failed}) (D : Fin L → V) (v : Fin m) :
    recoverFailedBlock procD procC Gtilde failed rowEmb colEquiv
        (fun j ↦ D j.1)
        (fun i ↦ encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D i.1) v =
      D (colEquiv v).1 := by
  let Gsub : Matrix (Fin m) (Fin m) F :=
    Gtilde.submatrix (fun u ↦ (rowEmb u).1) (fun w ↦ (colEquiv w).1)
  have hdet : Gsub.det ≠ 0 := isTotallyNonsingular_iff.mp hMDS m
    ⟨fun u ↦ (rowEmb u).1, fun _ _ h ↦ rowEmb.injective (Subtype.ext h)⟩
    ⟨fun w ↦ (colEquiv w).1, fun _ _ h ↦ colEquiv.injective (Subtype.ext h)⟩
  have hinv : Gsub⁻¹ * Gsub = 1 := Matrix.nonsing_inv_mul Gsub (isUnit_iff_ne_zero.mpr hdet)
  have hred : ∀ u : Fin m,
      encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D (rowEmb u).1 -
        (∑ j : {j : Fin L // procD j ∉ failed},
          if procD j.1 ≠ procC (rowEmb u).1 then Gtilde (rowEmb u).1 j.1 • D j.1 else 0) =
        ∑ w : Fin m, Gsub u w • D (colEquiv w).1 := by
    intro u
    have hsurv_sum : (∑ j : {j : Fin L // procD j ∉ failed},
        if procD j.1 ≠ procC (rowEmb u).1 then Gtilde (rowEmb u).1 j.1 • D j.1 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ procD j ∉ failed ∧ procD j ≠ procC (rowEmb u).1),
          Gtilde (rowEmb u).1 j • D j := by
      rw [sum_subtype_filter (fun j : Fin L ↦ procD j ∉ failed)
        (fun j ↦ if procD j ≠ procC (rowEmb u).1 then Gtilde (rowEmb u).1 j • D j else 0),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp
    rw [hsurv_sum, survivingChecksum_sub_survivingData_eq procD procC Gtilde D (rowEmb u).2,
      ← sum_subtype_filter (fun j : Fin L ↦ procD j ∈ failed)
        (fun j ↦ Gtilde (rowEmb u).1 j • D j)]
    exact (Equiv.sum_comp colEquiv (fun j ↦ Gtilde (rowEmb u).1 j.1 • D j.1)).symm
  unfold recoverFailedBlock
  calc ∑ u : Fin m, Gsub⁻¹ v u •
        (encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D (rowEmb u).1 -
          ∑ j : {j : Fin L // procD j ∉ failed},
            if procD j.1 ≠ procC (rowEmb u).1 then Gtilde (rowEmb u).1 j.1 • D j.1 else 0)
      = ∑ u : Fin m, Gsub⁻¹ v u • ∑ w : Fin m, Gsub u w • D (colEquiv w).1 :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hred u]
    _ = ∑ w : Fin m, (∑ u : Fin m, Gsub⁻¹ v u * Gsub u w) • D (colEquiv w).1 := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ w : Fin m, (Gsub⁻¹ * Gsub) v w • D (colEquiv w).1 := rfl
    _ = ∑ w : Fin m, (1 : Matrix (Fin m) (Fin m) F) v w • D (colEquiv w).1 := by rw [hinv]
    _ = D (colEquiv v).1 := by simp [Matrix.one_apply]

/-- Matrix-block specialization of `recoverFailedBlock_eq` for `b_r × b_c` blocks. -/
theorem recoverFailedMatrixBlock_eq {P L K m b_r b_c : ℕ} {F : Type*} [Field F]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) {Gtilde : Matrix (Fin K) (Fin L) F}
    (hMDS : IsTotallyNonsingular Gtilde) (failed : Finset (Fin P))
    (rowEmb : Fin m ↪ {i : Fin K // procC i ∉ failed})
    (colEquiv : Fin m ≃ {j : Fin L // procD j ∈ failed})
    (D : Fin L → Matrix (Fin b_r) (Fin b_c) F) (v : Fin m) :
    recoverFailedBlock procD procC Gtilde failed rowEmb colEquiv
        (fun j ↦ D j.1)
        (fun i ↦ encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D i.1) v =
      D (colEquiv v).1 :=
  recoverFailedBlock_eq procD procC hMDS failed rowEmb colEquiv D v

/-- In-node systematic MDS coding with totally nonsingular `Gtilde` and
`inNodeMinChecksums P L f ≤ K` tolerates any `f` failed nodes out of `P` nodes. -/
theorem thm_in_node_mds {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {Gtilde : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC) (hMDS : IsTotallyNonsingular Gtilde)
    (hK : inNodeMinChecksums P L f ≤ K) :
    CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC Gtilde) f := by
  intro failed hfail D₁ D₂ hEq
  have hEqD : ∀ j : {j : Fin L // procD j ∉ failed}, D₁ j.1 = D₂ j.1 :=
    fun j ↦ congrFun (congrArg Prod.fst hEq) j
  have hEqC : ∀ i : {i : Fin K // procC i ∉ failed},
      encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D₁ i.1 =
        encodeBlockChecksums (inNodeSysMDSMatrix procD procC Gtilde) D₂ i.1 := by
    intro i; rw [encodeBlockChecksums_eq_mulVec, encodeBlockChecksums_eq_mulVec]
    exact congrFun (congrArg Prod.snd hEq) i
  have hle := card_failed_data_le_surviving_checksums hP hf hD hC hK hfail
  let m := Fintype.card {j : Fin L // procD j ∈ failed}
  let colEquiv : Fin m ≃ {j : Fin L // procD j ∈ failed} := (Fintype.equivFin _).symm
  let rowEmb : Fin m ↪ {i : Fin K // procC i ∉ failed} :=
    (Fin.castLEOrderEmb hle).toEmbedding.trans (Fintype.equivFin _).symm.toEmbedding
  ext j; by_cases hj : procD j ∈ failed
  · let v : Fin m := colEquiv.symm ⟨j, hj⟩
    have hv : (colEquiv v).1 = j := by simp [v]
    rw [← hv, ← recoverFailedBlock_eq procD procC hMDS failed rowEmb colEquiv D₁ v,
      ← recoverFailedBlock_eq procD procC hMDS failed rowEmb colEquiv D₂ v]
    congr 1; · exact funext hEqD
    · exact funext hEqC
  · exact hEqD ⟨j, hj⟩

/-- Bridge version of `thm_in_node_mds` stated in terms of `TauCeti.IsMDS` on
`(PaperLib.Matrix.systematicParityCheck Gtilde).checkedBy`. -/
theorem thm_in_node_mds_of_isMDS {P L K f : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {Gtilde : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hL : 0 < L) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC)
    (hMDS : TauCeti.IsMDS (systematicParityCheck Gtilde).checkedBy)
    (hK : inNodeMinChecksums P L f ≤ K) :
    CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC Gtilde) f :=
  thm_in_node_mds hP hf hD hC
    ((isMDS_checkedBy_systematicParityCheck_iff hL).mp hMDS) hK

/-- Subtracting same-processor data contributions from `(Gtilde *ᵥ D) i` yields
`(inNodeSysMDSMatrix procD procC Gtilde *ᵥ D) i`. -/
theorem rem_alt_in_node_sub_eq {P L K : ℕ} {R : Type*} [Ring R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R)
    (D : Fin L → R) (i : Fin K) :
    (Gtilde *ᵥ D) i - ∑ j ∈ Finset.univ.filter (fun j ↦ procD j = procC i), Gtilde i j * D j =
      (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D) i := by
  rw [inNodeSysMDSMatrix_mulVec, ← encodeBlockChecksums_eq_mulVec, encodeBlockChecksums_apply]
  simp only [smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ procD j = procC i)]
  exact add_sub_cancel_left _ _

/-- Conventional MDS encoding `Gtilde` and `inNodeSysMDSMatrix procD procC Gtilde` have identical
`f`-node fault tolerance in-node. -/
theorem canRecoverInNode_inNodeSysMDSMatrix_iff {P L K f : ℕ} {R : Type*} [Ring R]
    (procD : Fin L → Fin P) (procC : Fin K → Fin P) (Gtilde : Matrix (Fin K) (Fin L) R) :
    CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC Gtilde) f ↔
      CanRecoverInNode procD procC Gtilde f := by
  have hloc : ∀ {failed : Finset (Fin P)} {D₁ D₂ : Fin L → R},
      (∀ j, procD j ∉ failed → D₁ j = D₂ j) → ∀ {i}, procC i ∉ failed →
        ∑ j ∈ Finset.univ.filter (fun j ↦ procD j = procC i), Gtilde i j * D₁ j =
          ∑ j ∈ Finset.univ.filter (fun j ↦ procD j = procC i), Gtilde i j * D₂ j :=
    fun hD _ hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hD j ((Finset.mem_filter.mp hj).2 ▸ hi)]
  constructor
  · intro hsys failed hfail D₁ D₂ hEq
    have hD : ∀ j, procD j ∉ failed → D₁ j = D₂ j := fun j hj ↦
      congrFun (congrArg Prod.fst hEq) ⟨j, hj⟩
    refine hsys failed hfail (Prod.ext (funext fun j ↦ hD j.1 j.2) (funext fun i ↦ ?_))
    change (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D₁) i.1 =
      (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D₂) i.1
    have hc : (Gtilde *ᵥ D₁) i.1 = (Gtilde *ᵥ D₂) i.1 := congrFun (congrArg Prod.snd hEq) i
    rw [← rem_alt_in_node_sub_eq, ← rem_alt_in_node_sub_eq, hc, hloc hD i.2]
  · intro hconv failed hfail D₁ D₂ hEq
    have hD : ∀ j, procD j ∉ failed → D₁ j = D₂ j := fun j hj ↦
      congrFun (congrArg Prod.fst hEq) ⟨j, hj⟩
    refine hconv failed hfail (Prod.ext (funext fun j ↦ hD j.1 j.2) (funext fun i ↦ ?_))
    change (Gtilde *ᵥ D₁) i.1 = (Gtilde *ᵥ D₂) i.1
    have hc : (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D₁) i.1 =
        (inNodeSysMDSMatrix procD procC Gtilde *ᵥ D₂) i.1 := congrFun (congrArg Prod.snd hEq) i
    rw [← rem_alt_in_node_sub_eq, ← rem_alt_in_node_sub_eq, hloc hD i.2] at hc
    exact sub_left_inj.mp hc

/-- Conventional MDS encoding `Gtilde` also tolerates any `f` failed nodes out of `P` nodes under
`inNodeMinChecksums P L f ≤ K`. -/
theorem rem_alt_in_node {P L K f : ℕ} {F : Type*} [Field F]
    {procD : Fin L → Fin P} {procC : Fin K → Fin P} {Gtilde : Matrix (Fin K) (Fin L) F}
    (hP : 0 < P) (hf : f < P) (hD : IsBalancedDataDist procD)
    (hC : IsLoadBalancedChecksumDist procC) (hMDS : IsTotallyNonsingular Gtilde)
    (hK : inNodeMinChecksums P L f ≤ K) :
    CanRecoverInNode procD procC Gtilde f :=
  (canRecoverInNode_inNodeSysMDSMatrix_iff procD procC Gtilde).mp
    (thm_in_node_mds hP hf hD hC hMDS hK)

/-- Minimum checksum block count `f + f * ⌈f / (P - f)⌉` for the 2D QR grid specialization
`L = P`. -/
def inNodeQRChecksums (P f : ℕ) : ℕ := f + f * natDivCeil f (P - f)

/-- Definitional unfolding of `inNodeQRChecksums`. -/
theorem inNodeQRChecksums_def (P f : ℕ) :
    inNodeQRChecksums P f = f + f * natDivCeil f (P - f) := by rfl

/-- Specializing `inNodeMinChecksums P L f` to `L = P` (`0 < P`) gives `inNodeQRChecksums P f`. -/
theorem inNodeMinChecksums_self {P : ℕ} (hP : 0 < P) (f : ℕ) :
    inNodeMinChecksums P P f = inNodeQRChecksums P f := by
  rw [inNodeMinChecksums_def, inNodeQRChecksums_def, Nat.div_self hP, mul_one]
  by_cases hf : f < P
  · rw [natDivCeil_mul_right f (by omega) hP]
  · simp [natDivCeil_def, show P - f = 0 by omega]

/-- Real-valued ceiling expression `f + f * ⌈(f : ℝ) / (P - f)⌉` for `inNodeQRChecksums P f` when
`f < P`. -/
theorem realCast_inNodeQRChecksums {P f : ℕ} (hf : f < P) :
    (inNodeQRChecksums P f : ℝ) =
      (f : ℝ) + (f : ℝ) * (⌈(f : ℝ) / ((P : ℝ) - (f : ℝ))⌉ : ℝ) := by
  have hceil : (natDivCeil f (P - f) : ℝ) = (⌈(f : ℝ) / ((P - f : ℕ) : ℝ)⌉ : ℝ) := by
    simpa using congrArg (Int.cast : ℤ → ℝ) (intCast_natDivCeil_eq_ceil f (by omega))
  rw [inNodeQRChecksums_def, Nat.cast_add, Nat.cast_mul, hceil, Nat.cast_sub (Nat.le_of_lt hf)]

/-- Tightness and joint non-vacuity over `ℝ`: for any `0 < P`, `0 < L` with `P ∣ L`, and `f < P`,
setting `K = inNodeMinChecksums P L f` admits balanced data and load-balanced checksum assignments
and a real totally nonsingular generator `Gtilde` achieving `f`-node in-node recovery. -/
theorem inNodeMinChecksums_is_tight {P L f : ℕ} (hP : 0 < P) (hL : 0 < L) (hdvd : P ∣ L)
    (hf : f < P) :
    ∃ (procD : Fin L → Fin P)
      (procC : Fin (inNodeMinChecksums P L f) → Fin P)
      (Gtilde : Matrix (Fin (inNodeMinChecksums P L f)) (Fin L) ℝ),
      IsBalancedDataDist procD ∧ IsLoadBalancedChecksumDist procC ∧
        IsTotallyNonsingular Gtilde ∧
        CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC Gtilde) f := by
  let K := inNodeMinChecksums P L f
  have hcard : ((K + L - 1 : ℕ) : ENat) ≤ ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]; exact le_top
  obtain ⟨Gtilde, hMDS⟩ := exists_isTotallyNonsingular_of_le_enatCard (F := ℝ) hL hcard
  exact ⟨canonicalProc hP L, canonicalProc hP K, Gtilde,
    isBalancedDataDist_canonicalProc hP hdvd, isLoadBalancedChecksumDist_canonicalProc hP K, hMDS,
    thm_in_node_mds hP hf (isBalancedDataDist_canonicalProc hP hdvd)
      (isLoadBalancedChecksumDist_canonicalProc hP K) hMDS le_rfl⟩

end Papers.arxiv_2311_11943
