module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_12534.HardInstance

import Papers.arxiv_2306_12534.HardInstanceBounds

/-!
# Reduction from Convex Optimization to Correlated Orthogonal Vector Game (Section 3)

This module formalizes the three-round communication protocol of Figure \ref{fig:reduction}
(`main.tex:920-975`) and proves Lemma \ref{lem:reduction} (`main.tex:614-625`, `976-1000`) from
Xi Chen and Binghui Peng, *Memory-Query Tradeoffs for Randomized Convex Optimization*
(`arXiv:2306.12534`):

- `encodeNatBits` / `decodeNatBits` and `packMsg` / `unpackMem` / `unpackTime`: lossless bit
  encoding of `(M_{t_i - 1}, t_i)` into Alice's `d * k`-bit Round 1 message.
- `corrTime_memAt_coupling`: coupling lemma showing that changing only `V (i + 1)` leaves the
  correlation time `t_i` and memory state `M_{t_i}` unchanged whenever `t_i ≤ t_{i+1}` holds
  under both inputs.
- `simOracleVal`, `simOracleGrad`, `simMem`, `simQuery`, `simOutput`: Bob's exact simulation of
  the optimization algorithm from `(M_{t_i}, t_i)`, `V'`, and Alice's `n` Round 3 rows.
- `reductionProtocol`: the deterministic COVG protocol indexed by public randomness `V₀`.
- `reduction_to_covg`: general Lemma \ref{lem:reduction} reducing any `S`-bit, `T`-query
  randomized convex optimization algorithm with accuracy `ε` to a deterministic `(k, n)`-COVG
  protocol solving the `(s, 2 / L)`-game with probability at least `1 / 2`.
-/

public section

noncomputable section

open Metric ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. Lossless Bit Packing for Alice's Round 1 Message -/

/-- Encode the lowest `b` bits of a natural number `n`. -/
def encodeNatBits (b n : ℕ) : Fin b → Bool :=
  fun j => Nat.testBit n j.1

/-- Decode `b` bits (little-endian) back to a natural number. -/
def decodeNatBits (b : ℕ) (bits : Fin b → Bool) : ℕ :=
  ∑ j : Fin b, if bits j then 2 ^ j.1 else 0

/-- `decodeNatBits` is a left inverse of `encodeNatBits` on numbers `< 2 ^ b`. -/
theorem decodeNatBits_encodeNatBits {b n : ℕ} (hn : n < 2 ^ b) :
    decodeNatBits b (encodeNatBits b n) = n := by
  induction b generalizing n with
  | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hn
      subst hn
      simp [decodeNatBits]
  | succ b ih =>
      unfold decodeNatBits encodeNatBits
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
      have hdiv : n / 2 < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ, mul_comm] using hn
      have htail : ∑ i : Fin b, (if n.testBit (i.1 + 1) then 2 ^ i.1 * 2 else 0) =
          (∑ i : Fin b, if (n / 2).testBit i.1 then 2 ^ i.1 else 0) * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_div_two]
        split_ifs <;> ring
      rw [htail]
      have hih : ∑ i : Fin b, (if (n / 2).testBit i.1 then 2 ^ i.1 else 0) = n / 2 := ih hdiv
      rw [hih, Nat.testBit_zero]
      have hmod : (if decide (n % 2 = 1) = true then 1 else 0) = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hmod]
      omega

/-- Pack an `S`-bit memory state `M` and a `b`-bit round index `t` into `d * k` bits. -/
def packMsg {d k S b : ℕ} (M : Fin S → Bool) (t : ℕ) :
    Fin (d * k) → Bool :=
  fun j =>
    if h1 : j.1 < S then M ⟨j.1, h1⟩
    else if h2 : j.1 - S < b then encodeNatBits b t ⟨j.1 - S, h2⟩
    else false

/-- Extract the `S`-bit memory state from a packed `d * k`-bit message. -/
def unpackMem {d k S b : ℕ} (hk : S + b ≤ d * k) (msg : Fin (d * k) → Bool) : Fin S → Bool :=
  fun j => msg ⟨j.1, by omega⟩

/-- Extract the `b`-bit round index from a packed `d * k`-bit message. -/
def unpackTime {d k S b : ℕ} (hk : S + b ≤ d * k) (msg : Fin (d * k) → Bool) : ℕ :=
  decodeNatBits b (fun j => msg ⟨S + j.1, by omega⟩)

/-- `unpackMem` recovers `M` from `packMsg`. -/
theorem unpackMem_packMsg {d k S b : ℕ} (hk : S + b ≤ d * k) (M : Fin S → Bool) (t : ℕ) :
    unpackMem hk (packMsg (d := d) (k := k) (b := b) M t) = M := by
  funext j
  unfold unpackMem packMsg
  simp only [j.2, ↓reduceDIte]

/-- `unpackTime` recovers `t` from `packMsg` whenever `t < 2 ^ b`. -/
theorem unpackTime_packMsg {d k S b : ℕ} (hk : S + b ≤ d * k) (M : Fin S → Bool)
    {t : ℕ} (ht : t < 2 ^ b) :
    unpackTime hk (packMsg (d := d) (k := k) (b := b) M t) = t := by
  unfold unpackTime
  have hbits : (fun j : Fin b => packMsg (d := d) (k := k) (b := b) M t ⟨S + j.1, by omega⟩) =
      encodeNatBits b t := by
    funext j
    unfold packMsg
    have hnot : ¬ S + j.1 < S := by omega
    have hsub : S + j.1 - S < b := by omega
    simp only [hnot, ↓reduceDIte, hsub]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  rw [hbits]
  exact decodeNatBits_encodeNatBits ht

/-! ### 2. Coupling Lemma Between `V₁` and `V₂` Differing Only at `i + 1` -/

/-- If two Nemirovski vector tuples `V₁, V₂` agree at all coordinates other than `i₁ = i + 1` and
both satisfy `t_i ≤ t_{i+1}`, then `alg` reaches the exact same correlation time `t_i` and the
exact same memory states up to `t_i` on both `(A, V₁)` and `(A, V₂)`. -/
theorem corrTime_memAt_coupling {d S T N : ℕ} (hd : 2 ≤ d)
    (alg : DetConvexOptAlg d S T) (A : SignMatrix (d / 2) d)
    {V₁ V₂ : Fin N → Fin d → Bool} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (i : Fin N) (hi : i.1 + 1 < N)
    (hagree : ∀ j : Fin N, j ≠ ⟨i.1 + 1, hi⟩ → V₁ j = V₂ j)
    (hmono₁ : corrTime alg A V₁ γ L i ≤ corrTime alg A V₁ γ L ⟨i.1 + 1, hi⟩)
    (hmono₂ : corrTime alg A V₂ γ L i ≤ corrTime alg A V₂ γ L ⟨i.1 + 1, hi⟩) :
    corrTime alg A V₁ γ L i = corrTime alg A V₂ γ L i ∧
    ∀ (k : ℕ) (hk : k ≤ T), (k : WithTop ℕ) ≤ corrTime alg A V₁ γ L i →
      alg.memAt (hardObj A V₁ γ L) (hardSubgrad A V₁ γ L) k hk =
        alg.memAt (hardObj A V₂ γ L) (hardSubgrad A V₂ γ L) k hk := by
  set i₁ : Fin N := ⟨i.1 + 1, hi⟩
  have hi_ne : i ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this
  set m : WithTop ℕ := min (corrTime alg A V₁ γ L i) (corrTime alg A V₂ γ L i)
  have hmem_le_m : ∀ (k : ℕ) (hk : k ≤ T), (k : WithTop ℕ) ≤ m →
      alg.memAt (hardObj A V₁ γ L) (hardSubgrad A V₁ γ L) k hk =
        alg.memAt (hardObj A V₂ γ L) (hardSubgrad A V₂ γ L) k hk := by
    intro k
    induction k with
    | zero => intro _ _; rw [DetConvexOptAlg.memAt_zero, DetConvexOptAlg.memAt_zero]
    | succ k ih =>
        intro hk hkm
        have hk_lt_m : (k : WithTop ℕ) < m :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hkm
        have hk_le_m : (k : WithTop ℕ) ≤ m := hk_lt_m.le
        have hM : alg.memAt (hardObj A V₁ γ L) (hardSubgrad A V₁ γ L) k (Nat.le_of_succ_le hk) =
            alg.memAt (hardObj A V₂ γ L) (hardSubgrad A V₂ γ L) k (Nat.le_of_succ_le hk) :=
          ih (Nat.le_of_succ_le hk) hk_le_m
        set t : Fin T := ⟨k, hk⟩
        have hq : alg.queryAt (hardObj A V₁ γ L) (hardSubgrad A V₁ γ L) t =
            alg.queryAt (hardObj A V₂ γ L) (hardSubgrad A V₂ γ L) t := by
          rw [DetConvexOptAlg.queryAt_eq, DetConvexOptAlg.queryAt_eq, hM]
        set x := alg.queryAt (hardObj A V₁ γ L) (hardSubgrad A V₁ γ L) t
        have hx_ball : x ∈ unitBall d := alg.queryAt_mem_ball _ _ t
        have ht_lt₁ : (t.1 : WithTop ℕ) < corrTime alg A V₁ γ L i :=
          lt_of_lt_of_le hk_lt_m (min_le_left _ _)
        have ht_lt₂ : (t.1 : WithTop ℕ) < corrTime alg A V₂ γ L i :=
          lt_of_lt_of_le hk_lt_m (min_le_right _ _)
        have hni₁ := (isCorrRound_iff alg A V₁ γ L i t).not.mp
          (not_isCorrRound_of_lt_corrTime alg A V₁ γ L i ht_lt₁)
        have hni1₁ := (isCorrRound_iff alg A V₁ γ L i₁ t).not.mp
          (not_isCorrRound_of_lt_corrTime alg A V₁ γ L i₁ (lt_of_lt_of_le ht_lt₁ hmono₁))
        have hni₂ : ¬ (matMulInfNorm A x ≤ 2 / L ∧
            γ / 4 ≤ |⟪rademacherSphereVec d (V₂ i), x⟫_ℝ|) := by
          have := (isCorrRound_iff alg A V₂ γ L i t).not.mp
            (not_isCorrRound_of_lt_corrTime alg A V₂ γ L i ht_lt₂)
          simpa only [x, hq] using this
        have hni1₂ : ¬ (matMulInfNorm A x ≤ 2 / L ∧
            γ / 4 ≤ |⟪rademacherSphereVec d (V₂ i₁), x⟫_ℝ|) := by
          have := (isCorrRound_iff alg A V₂ γ L i₁ t).not.mp
            (not_isCorrRound_of_lt_corrTime alg A V₂ γ L i₁ (lt_of_lt_of_le ht_lt₂ hmono₂))
          simpa only [x, hq] using this
        have hc₁ := no_subgradient_before_corrTime hd A V₁ hγ hL i hi hx_ball hni₁ hni1₁
        have hc₂ := no_subgradient_before_corrTime hd A V₂ hγ hL i hi hx_ball hni₂ hni1₂
        have hcon := hardObjWithout_congr A γ L i₁ hagree x
        have hF : hardObj A V₁ γ L x = hardObj A V₂ γ L x :=
          hc₁.2.1.trans (hcon.1.trans hc₂.2.1.symm)
        have hg : hardSubgrad A V₁ γ L x = hardSubgrad A V₂ γ L x :=
          hc₁.2.2.trans (hcon.2.trans hc₂.2.2.symm)
        rw [DetConvexOptAlg.memAt_succ, DetConvexOptAlg.memAt_succ, hM, ← hq, hF, hg]
  have hle_dir : ∀ {W₁ W₂ : Fin N → Fin d → Bool},
      (∀ j : Fin N, j ≠ i₁ → W₁ j = W₂ j) →
      (∀ (k : ℕ) (hk : k ≤ T), (k : WithTop ℕ) ≤ min (corrTime alg A W₁ γ L i)
        (corrTime alg A W₂ γ L i) →
        alg.memAt (hardObj A W₁ γ L) (hardSubgrad A W₁ γ L) k hk =
          alg.memAt (hardObj A W₂ γ L) (hardSubgrad A W₂ γ L) k hk) →
      corrTime alg A W₂ γ L i ≤ corrTime alg A W₁ γ L i := by
    intro W₁ W₂ hW hmeq
    by_contra hlt
    push Not at hlt
    have hne_top : corrTime alg A W₁ γ L i ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
    obtain ⟨hkT, hcorr₁, _⟩ := isCorrRound_of_corrTime_eq alg A W₁ γ L i hk.symm
    have hmin_eq : (k : WithTop ℕ) ≤ min (corrTime alg A W₁ γ L i) (corrTime alg A W₂ γ L i) :=
      le_min hk.le (hk.trans_lt hlt).le
    have hM := hmeq k (Nat.le_of_lt hkT) hmin_eq
    have hq : alg.queryAt (hardObj A W₁ γ L) (hardSubgrad A W₁ γ L) ⟨k, hkT⟩ =
        alg.queryAt (hardObj A W₂ γ L) (hardSubgrad A W₂ γ L) ⟨k, hkT⟩ := by
      rw [DetConvexOptAlg.queryAt_eq, DetConvexOptAlg.queryAt_eq, hM]
    have hcorr₂ : IsCorrRound alg A W₂ γ L i ⟨k, hkT⟩ := by
      rw [isCorrRound_iff, ← hq, ← hW i hi_ne]
      exact (isCorrRound_iff alg A W₁ γ L i ⟨k, hkT⟩).mp hcorr₁
    have hle := corrTime_le_of_isCorrRound alg A W₂ γ L i hcorr₂
    dsimp only at hle
    exact not_le_of_gt hlt (hle.trans_eq hk)
  have h12 : corrTime alg A V₂ γ L i ≤ corrTime alg A V₁ γ L i := hle_dir hagree hmem_le_m
  have h21 : corrTime alg A V₁ γ L i ≤ corrTime alg A V₂ γ L i :=
    hle_dir (fun j hj => (hagree j hj).symm) fun k hk hkm =>
      (hmem_le_m k hk (by simpa only [min_comm] using hkm)).symm
  have heq : corrTime alg A V₁ γ L i = corrTime alg A V₂ γ L i := le_antisymm h21 h12
  refine ⟨heq, fun k hk hle => hmem_le_m k hk ?_⟩
  simp only [m, heq, min_self]
  exact hle.trans_eq heq

/-! ### 3. Bob's Exact Simulation and Figure 1 Protocol -/

/-- Reconstructed objective value from an oracle tag `some r` or `none` (`main.tex:960-967`). -/
def simOracleVal {d N : ℕ} (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (tag : Option (Fin d → Bool)) : ℝ :=
  match tag with
  | some r => (Real.sqrt d * L)⁻¹ * (L * |⟪rademacherEuclideanVec (Fin d) r, x⟫_ℝ| - 1)
  | none => (Real.sqrt d * L)⁻¹ * nemMax V γ x

/-- Reconstructed subgradient from an oracle tag `some r` or `none` (`main.tex:960-967`). -/
def simOracleGrad {d N : ℕ} (hN : 1 ≤ N) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (tag : Option (Fin d → Bool)) : EuclideanSpace ℝ (Fin d) :=
  match tag with
  | some r =>
      if 0 ≤ ⟪rademacherEuclideanVec (Fin d) r, x⟫_ℝ then
        (Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) r
      else
        -((Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) r)
  | none => (Real.sqrt d * L)⁻¹ • rademacherSphereVec d (V (argmaxNem hN V γ x))

/-- When supplied with `hardOracleTag A V γ L x`, `simOracleVal` and `simOracleGrad` match
`hardObj` and `hardSubgrad` identically. -/
theorem simOracle_eq_hard {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simOracleVal V γ L x (hardOracleTag A V γ L x) = hardObj A V γ L x ∧
    simOracleGrad hN V γ L x (hardOracleTag A V γ L x) = hardSubgrad A V γ L x := by
  have hrec := hardObj_hardSubgrad_of_tag hd hN A V γ L x
  cases htag : hardOracleTag A V γ L x with
  | none =>
      obtain ⟨hF, hg⟩ := hrec.2 htag
      exact ⟨hF.symm, hg.symm⟩
  | some r =>
      obtain ⟨hF, hg⟩ := hrec.1 r htag
      exact ⟨hF.symm, hg.symm⟩

/-- Bob's simulated memory state after `j` steps starting from `(start, M₀)` using `V` and
Alice's Round 3 tags `R : Fin n → Option (Fin d → Bool)`. -/
def simMem {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) : ℕ → (Fin S → Bool)
  | 0 => M₀
  | j + 1 =>
      let M := simMem hN alg V γ L start M₀ R j
      if h : start + j < T₁ ∧ j < n then
        let x := alg.query ⟨start + j, h.1⟩ M
        alg.update ⟨start + j, h.1⟩ M
          (simOracleVal V γ L x (R ⟨j, h.2⟩))
          (simOracleGrad hN V γ L x (R ⟨j, h.2⟩))
      else
        M

/-- Bob's `j`-th simulated query point (`0` if out of range `start + j ≥ T₁`). -/
def simQuery {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if h : start + j.1 < T₁ then
    alg.query ⟨start + j.1, h⟩ (simMem hN alg V γ L start M₀ R j.1)
  else
    0

/-- Every simulated query lies in `unitBall d`. -/
theorem simQuery_mem_ball {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) (j : Fin n) :
    simQuery hN alg V γ L start M₀ R j ∈ unitBall d := by
  unfold simQuery
  split_ifs with h
  · exact alg.query_mem_ball _ _
  · exact zero_mem_unitBall d

/-- Bob's halting predicate at simulation step `j : Fin n` (`main.tex:968`):
simulated value `≤ 1 / (√d L)` and correlation `|⟨v, x_j⟩| ≥ γ / 4`. -/
def simStops {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (v : Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) (j : Fin n) : Prop :=
  start + j.1 < T₁ ∧
  simOracleVal V γ L (simQuery hN alg V γ L start M₀ R j) (R j) ≤ (Real.sqrt d * L)⁻¹ ∧
  γ / 4 ≤ |⟪rademacherSphereVec d v, simQuery hN alg V γ L start M₀ R j⟫_ℝ|

/-- Bob's final output vector: the first simulated query satisfying `simStops`, or `0` if none
exists. -/
def simOutput {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (v : Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) : EuclideanSpace ℝ (Fin d) :=
  let _ : DecidablePred (simStops hN alg V v γ L start M₀ R) := Classical.decPred _
  let s := Finset.univ.filter (simStops hN alg V v γ L start M₀ R)
  if h : s.Nonempty then simQuery hN alg V γ L start M₀ R (s.min' h) else 0

/-- Bob's simulated output always lies in `unitBall d`. -/
theorem simOutput_mem_ball {d S T₁ N n : ℕ} (hN : 1 ≤ N) (alg : DetConvexOptAlg d S T₁)
    (V : Fin N → Fin d → Bool) (v : Fin d → Bool) (γ L : ℝ) (start : ℕ) (M₀ : Fin S → Bool)
    (R : Fin n → Option (Fin d → Bool)) :
    simOutput hN alg V v γ L start M₀ R ∈ unitBall d := by
  unfold simOutput
  dsimp only
  split_ifs with h
  · exact simQuery_mem_ball hN alg V γ L start M₀ R _
  · exact zero_mem_unitBall d

/-- Exact simulation faithfulness: when initialized with the true memory state at `start` and
fed the true oracle tags `hardOracleTag`, `simMem` matches `alg.memAt` at every step
`start + j ≤ T₁` with `j ≤ n`. -/
theorem simMem_eq_memAt {d S T₁ N n : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (alg : DetConvexOptAlg d S T₁) (A : SignMatrix (d / 2) d)
    (V : Fin N → Fin d → Bool) (γ L : ℝ) (start : ℕ) (hstart : start ≤ T₁)
    (M₀ : Fin S → Bool)
    (hM₀ : M₀ = alg.memAt (hardObj A V γ L) (hardSubgrad A V γ L) start hstart)
    (R : Fin n → Option (Fin d → Bool))
    (hR : ∀ j : Fin n, R j =
      if h : start + j.1 < T₁ then
        hardOracleTag A V γ L
          (alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) ⟨start + j.1, h⟩)
      else
        none) :
    ∀ (j : ℕ), j ≤ n → ∀ (hjT : start + j ≤ T₁),
      simMem hN alg V γ L start M₀ R j =
        alg.memAt (hardObj A V γ L) (hardSubgrad A V γ L) (start + j) hjT := by
  intro j
  induction j with
  | zero =>
      intro _ _
      simpa [simMem] using hM₀
  | succ j ih =>
      intro hjn hjT
      have hltT : start + j < T₁ := by omega
      have hltn : j < n := by omega
      have hprev := ih (Nat.le_of_succ_le hjn) (Nat.le_of_succ_le hjT)
      unfold simMem
      simp only [hltT, hltn, and_self, ↓reduceDIte]
      rw [hprev, hR ⟨j, hltn⟩]
      simp only [hltT, ↓reduceDIte]
      have hq : alg.query ⟨start + j, hltT⟩
          (alg.memAt (hardObj A V γ L) (hardSubgrad A V γ L) (start + j) (Nat.le_of_succ_le hjT)) =
          alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) ⟨start + j, hltT⟩ := by
        rw [DetConvexOptAlg.queryAt_eq]
      rw [hq]
      obtain ⟨hval, hgrad⟩ := simOracle_eq_hard hd hN A V γ L
        (alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) ⟨start + j, hltT⟩)
      rw [hval, hgrad]
      exact (DetConvexOptAlg.memAt_succ alg (hardObj A V γ L) (hardSubgrad A V γ L)
        (start + j) hjT).symm

/-- The deterministic `(k, n)`-COVG protocol from Figure \ref{fig:reduction} (`main.tex:920-975`)
for a fixed deterministic algorithm `alg : DetConvexOptAlg d S T₁`, index `i` (`i + 1 < N`), and
public randomness `V₀ : Fin N → Fin d → Bool`. -/
def reductionProtocol {d S T₁ N k : ℕ} (n : ℕ) (hN : 1 ≤ N)
    (hk : S + Nat.clog 2 (T₁ + 1) ≤ d * k)
    (alg : DetConvexOptAlg d S T₁) (γ L : ℝ)
    (i : Fin N) (hi : i.1 + 1 < N) (V₀ : Fin N → Fin d → Bool) :
    DetCOVGProtocol d k n where
  msg := fun A =>
    let t₀ := min ((corrTime alg A V₀ γ L i).untopD 0) T₁
    packMsg (d := d) (k := k) (b := Nat.clog 2 (T₁ + 1))
      (alg.memAt (hardObj A V₀ γ L) (hardSubgrad A V₀ γ L) t₀ (Nat.min_le_right _ _)) t₀
  rows := fun A v j =>
    let t₀ := min ((corrTime alg A V₀ γ L i).untopD 0) T₁
    let V' := Function.update V₀ ⟨i.1 + 1, hi⟩ v
    if h : t₀ + j.1 < T₁ then
      hardOracleTag A V' γ L
        (alg.queryAt (hardObj A V' γ L) (hardSubgrad A V' γ L) ⟨t₀ + j.1, h⟩)
    else
      none
  rows_mem := fun A v j r hr => by
    dsimp only at hr
    split_ifs at hr with h
    exact hardOracleTag_rows_mem A _ γ L _ hr
  bobOut := fun M v R =>
    let V' := Function.update V₀ ⟨i.1 + 1, hi⟩ v
    simOutput hN alg V' v γ L (unpackTime hk M) (unpackMem hk M) R
  bobOut_mem_ball := fun M v R =>
    simOutput_mem_ball hN alg (Function.update V₀ ⟨i.1 + 1, hi⟩ v) v γ L
      (unpackTime hk M) (unpackMem hk M) R

/-- Deterministic correctness of `reductionProtocol`: whenever `V₀` has `t_i ≤ t_{i+1}` and
`V' = Function.update V₀ (i+1) v` satisfies `t_i = k₁ ≤ k₂ = t_{i+1} < T₁` with `k₂ - k₁ < n`,
the protocol outputs a vector `x` with `‖A x‖_∞ ≤ 2 / L` and `|⟨v, x⟩| ≥ γ / 4`. -/
theorem reductionProtocol_succeedsOn {d S T₁ N k n : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hk : S + Nat.clog 2 (T₁ + 1) ≤ d * k)
    (alg : DetConvexOptAlg d S T₁) {γ L s : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hs : γ / 4 = Real.sqrt (s / (d : ℝ)))
    (i : Fin N) (hi : i.1 + 1 < N) (V₀ : Fin N → Fin d → Bool)
    (A : SignMatrix (d / 2) d) (v : Fin d → Bool)
    (hmono₀ : corrTime alg A V₀ γ L i ≤ corrTime alg A V₀ γ L ⟨i.1 + 1, hi⟩)
    (k₁ k₂ : ℕ)
    (ht₁ : corrTime alg A (Function.update V₀ ⟨i.1 + 1, hi⟩ v) γ L i = k₁)
    (ht₂ : corrTime alg A (Function.update V₀ ⟨i.1 + 1, hi⟩ v) γ L ⟨i.1 + 1, hi⟩ = k₂)
    (hk₁₂ : k₁ ≤ k₂) (hk₂T : k₂ < T₁) (hdiff : k₂ - k₁ < n) :
    (reductionProtocol n hN hk alg γ L i hi V₀).SucceedsOn s (2 / L) A v := by
  classical
  set i₁ : Fin N := ⟨i.1 + 1, hi⟩
  set V' : Fin N → Fin d → Bool := Function.update V₀ i₁ v
  have hagree : ∀ j : Fin N, j ≠ i₁ → V₀ j = V' j := fun j hj => by
    simp [V', Function.update_of_ne hj]
  have hmono' : corrTime alg A V' γ L i ≤ corrTime alg A V' γ L i₁ := by
    rw [ht₁, ht₂]
    exact WithTop.coe_le_coe.mpr hk₁₂
  obtain ⟨ht_eq, hmem_eq⟩ := corrTime_memAt_coupling hd alg A hγ hL i hi hagree hmono₀ hmono'
  have ht₀_eq : corrTime alg A V₀ γ L i = k₁ := ht_eq.trans ht₁
  have hk₁T : k₁ < T₁ := lt_of_le_of_lt hk₁₂ hk₂T
  have ht₀_nat : min ((corrTime alg A V₀ γ L i).untopD 0) T₁ = k₁ := by
    rw [ht₀_eq]
    change min k₁ T₁ = k₁
    exact Nat.min_eq_left (Nat.le_of_lt hk₁T)
  have hk₁_pow : k₁ < 2 ^ Nat.clog 2 (T₁ + 1) :=
    lt_of_lt_of_le (by omega : k₁ < T₁ + 1) (Nat.le_pow_clog (by norm_num) (T₁ + 1))
  have hM_unpack : unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A) =
      alg.memAt (hardObj A V' γ L) (hardSubgrad A V' γ L) k₁ (Nat.le_of_lt hk₁T) := by
    dsimp only [reductionProtocol]
    rw [unpackMem_packMsg]
    have hM' := hmem_eq k₁ (Nat.le_of_lt hk₁T) (by rw [ht₀_eq])
    refine Eq.trans ?_ hM'
    congr 1
  have ht_unpack : unpackTime hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A) = k₁ := by
    dsimp only [reductionProtocol]
    rw [unpackTime_packMsg hk _ (ht₀_nat.symm ▸ hk₁_pow)]
    exact ht₀_nat
  set R : Fin n → Option (Fin d → Bool) := (reductionProtocol n hN hk alg γ L i hi V₀).rows A v
  have hR : ∀ j : Fin n, R j =
      if h : k₁ + j.1 < T₁ then
        hardOracleTag A V' γ L
          (alg.queryAt (hardObj A V' γ L) (hardSubgrad A V' γ L) ⟨k₁ + j.1, h⟩)
      else
        none := fun j => by
    dsimp only [R, reductionProtocol]
    rw [ht₀_nat]
  have hsim := simMem_eq_memAt hd hN alg A V' γ L k₁ (Nat.le_of_lt hk₁T)
    (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) hM_unpack R hR
  -- Every stopping step `j` matches `IsCorrRound alg A V' γ L i₁ ⟨k₁ + j.1, _⟩`.
  have hsim_query_eq : ∀ (j : Fin n) (hjT : k₁ + j.1 < T₁),
      simQuery hN alg V' γ L k₁
        (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R j =
        alg.queryAt (hardObj A V' γ L) (hardSubgrad A V' γ L) ⟨k₁ + j.1, hjT⟩ := by
    intro j hjT
    unfold simQuery
    simp only [hjT, ↓reduceDIte]
    rw [hsim j.1 (Nat.le_of_lt j.2) (Nat.le_of_lt hjT), DetConvexOptAlg.queryAt_eq]
  have hstops_iff : ∀ j : Fin n,
      simStops hN alg V' v γ L k₁
        (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R j ↔
        ∃ hjT : k₁ + j.1 < T₁, IsCorrRound alg A V' γ L i₁ ⟨k₁ + j.1, hjT⟩ := by
    intro j
    unfold simStops
    constructor
    · rintro ⟨hjT, hval, hcorr⟩
      refine ⟨hjT, ?_⟩
      rw [hsim_query_eq j hjT] at hval hcorr
      rw [hR j] at hval
      simp only [hjT, ↓reduceDIte] at hval
      rw [(simOracle_eq_hard hd hN A V' γ L _).1] at hval
      have hball := alg.queryAt_mem_ball (hardObj A V' γ L) (hardSubgrad A V' γ L) ⟨k₁ + j.1, hjT⟩
      have hAx := (hardObj_le_inv_iff_matMulInfNorm_le hd hN A V' hγ hL hball).mp hval
      rw [isCorrRound_iff]
      refine ⟨hAx, ?_⟩
      simpa [V'] using hcorr
    · rintro ⟨hjT, hcorr⟩
      rw [isCorrRound_iff] at hcorr
      refine ⟨hjT, ?_, ?_⟩
      · rw [hsim_query_eq j hjT, hR j]
        simp only [hjT, ↓reduceDIte]
        rw [(simOracle_eq_hard hd hN A V' γ L _).1]
        have hball := alg.queryAt_mem_ball (hardObj A V' γ L) (hardSubgrad A V' γ L)
          ⟨k₁ + j.1, hjT⟩
        exact (hardObj_le_inv_iff_matMulInfNorm_le hd hN A V' hγ hL hball).mpr hcorr.1
      · rw [hsim_query_eq j hjT]
        simpa [V'] using hcorr.2
  -- Show the stopping set is nonempty via `jStar = ⟨k₂ - k₁, hdiff⟩`.
  obtain ⟨_, hcorr₂, _⟩ := isCorrRound_of_corrTime_eq alg A V' γ L i₁ ht₂
  let jStar : Fin n := ⟨k₂ - k₁, hdiff⟩
  have hjStar_add : k₁ + jStar.1 = k₂ := Nat.add_sub_of_le hk₁₂
  have hjStar_stops : simStops hN alg V' v γ L k₁
      (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R jStar := by
    rw [hstops_iff]
    refine ⟨hjStar_add.symm ▸ hk₂T, ?_⟩
    have hfin : (⟨k₁ + jStar.1, hjStar_add.symm ▸ hk₂T⟩ : Fin T₁) = ⟨k₂, hk₂T⟩ :=
      Fin.ext hjStar_add
    rwa [hfin]
  -- Evaluate `output` and read off `SucceedsOn`.
  rw [DetCOVGProtocol.succeedsOn_iff, DetCOVGProtocol.output_eq]
  change matMulInfNorm A
      (simOutput hN alg V' v γ L (unpackTime hk _) (unpackMem hk _) R) ≤ 2 / L ∧
    Real.sqrt (s / (d : ℝ)) ≤ |⟪rademacherSphereVec d v,
      simOutput hN alg V' v γ L (unpackTime hk _) (unpackMem hk _) R⟫_ℝ|
  rw [ht_unpack]
  unfold simOutput
  dsimp only
  let : DecidablePred (simStops hN alg V' v γ L k₁
    (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R) := Classical.decPred _
  set sStops := Finset.univ.filter (simStops hN alg V' v γ L k₁
    (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R)
  have hne : sStops.Nonempty := ⟨jStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjStar_stops⟩⟩
  simp only [hne, ↓reduceDIte]
  have hmin_stops : simStops hN alg V' v γ L k₁
      (unpackMem hk ((reductionProtocol n hN hk alg γ L i hi V₀).msg A)) R (sStops.min' hne) :=
    (Finset.mem_filter.mp (Finset.min'_mem sStops hne)).2
  obtain ⟨hjT, hcorr_min⟩ := (hstops_iff (sStops.min' hne)).mp hmin_stops
  rw [hsim_query_eq (sStops.min' hne) hjT]
  rw [isCorrRound_iff] at hcorr_min
  refine ⟨hcorr_min.1, ?_⟩
  rw [← hs]
  simpa [V'] using hcorr_min.2

/-! ### 4. Lemma 3.1 (`lem:reduction`): Main Reduction Theorem -/

/-- **Lemma \ref{lem:reduction} (`main.tex:614-625`, `976-1000`)**: any randomized `S`-bit,
`T`-query convex optimization algorithm succeeding with probability at least `2 / 3` at accuracy
`ε` yields a deterministic `(k, n)`-COVG protocol solving the `(s, 2 / L)`-game with probability
at least `1 / 2`, under the explicit non-asymptotic parameter inequalities of Section 3. -/
theorem reduction_to_covg {d S T N k n : ℕ} (hd : 2 ≤ d) (hN : 6 ≤ N)
    {s ε L : ℝ} (hs : 0 < s) (hL : 1 ≤ L)
    (hlog : 5 ≤ Real.log d)
    (hparam1 : Real.log d / Real.sqrt d ≤ 1 / 20)
    (hparam2 : Real.sqrt N * (Real.log d) ^ 2 / Real.sqrt d ≤ 1 / 4)
    (hgap : ε < (Real.sqrt d * L)⁻¹ *
      ((Real.sqrt N * (Real.log d) ^ 2)⁻¹ - ((N : ℝ) + 1 / 4) * (4 * Real.sqrt (s / (d : ℝ)))))
    (herr : ((T + 1 : ℕ) : ℝ) * (N : ℝ) *
        (2 * Real.exp (-((d : ℝ) * (Real.sqrt (s / (d : ℝ))) ^ 2 / 2))) +
      ((N : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) +
        2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log d) ^ 2 / 2))) +
      2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2))) ≤ 1 / 200)
    (hk : S + Nat.clog 2 (T + 2) ≤ d * k)
    (hn : 20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ) < (n : ℝ))
    (R : RandConvexOptAlg d S T) (hR : R.Succeeds ε (2 / 3)) :
    ∃ P : DetCOVGProtocol d k n, P.Succeeds s (2 / L) (1 / 2) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hN1 : 1 ≤ N := by omega
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set γ : ℝ := 4 * Real.sqrt (s / (d : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ_div4 : γ / 4 = Real.sqrt (s / (d : ℝ)) := by simp [γ]
  -- Step 1: Apply Yao's minimax averaging to obtain a deterministic `(S, T)`-algorithm `alg₀`,
  -- then append one output query to get `alg : DetConvexOptAlg d S (T + 1)`.
  let inst : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) → ValidFirstOrderInstance d :=
    fun p => hardInstance hd hN1 p.1 p.2 γ hL
  obtain ⟨alg₀, halg₀⟩ := R.exists_det_of_succeeds hR inst
  let alg : DetConvexOptAlg d S (T + 1) := alg₀.appendOutputQuery
  have halg_succ : 2 / 3 ≤ uniformProb
      (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
        alg.IsEpsOptimal (hardObj p.1 p.2 γ L) (hardSubgrad p.1 p.2 γ L) ε) := by
    refine halg₀.trans_eq (uniformProb_congr fun p => ?_)
    rw [DetConvexOptAlg.isEpsOptimal_iff, DetConvexOptAlg.isEpsOptimal_iff]
    simp only [inst, hardInstance_obj, hardInstance_subgrad, alg,
      DetConvexOptAlg.appendOutputQuery_outputOn]
  have halg_last : ∀ (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool),
      alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) ⟨T + 1 - 1, by omega⟩ =
        alg.outputOn (hardObj A V γ L) (hardSubgrad A V γ L) := fun A V => by
    dsimp only [alg]
    rw [DetConvexOptAlg.appendOutputQuery_outputOn]
    simpa using alg₀.appendOutputQuery_last_query (hardObj A V γ L) (hardSubgrad A V γ L)
  -- Helper to average slicewise `uniformProb` bounds over `A : SignMatrix (d / 2) d`.
  have havg_A : ∀ (q : SignMatrix (d / 2) d → (Fin N → Fin d → Bool) → Prop) (b : ℝ),
      (∀ A, uniformProb (q A) ≤ b) →
      uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) => q p.1 p.2) ≤ b := by
    intro q b hq
    rw [uniformProb_eq_div, countPred_eq_card_filter, Fintype.card_prod, Nat.cast_mul]
    have hcard : (Finset.univ.filter fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
        q p.1 p.2).card =
        ∑ A : SignMatrix (d / 2) d, countPred (q A) := by
      simp_rw [countPred_eq_card_filter]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
        (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    rw [hcard, Nat.cast_sum]
    have htot : (0 : ℝ) < (Fintype.card (SignMatrix (d / 2) d) : ℝ) *
        (Fintype.card (Fin N → Fin d → Bool) : ℝ) := by positivity
    rw [div_le_iff₀ htot]
    have hVpos : (0 : ℝ) < Fintype.card (Fin N → Fin d → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    calc
      ∑ A : SignMatrix (d / 2) d, (countPred (q A) : ℝ)
          ≤ ∑ _A : SignMatrix (d / 2) d, b * (Fintype.card (Fin N → Fin d → Bool) : ℝ) := by
            refine Finset.sum_le_sum fun A _ => ?_
            have hA := hq A
            rw [uniformProb_eq_div] at hA
            exact (div_le_iff₀ hVpos).mp hA
      _ = b * ((Fintype.card (SignMatrix (d / 2) d) : ℝ) *
            (Fintype.card (Fin N → Fin d → Bool) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Step 2: Combine Lemmas 3.2, 3.4, 3.5, and 3.6.
  set p_mono : ℝ := ((T + 1 : ℕ) : ℝ) * (N : ℝ) *
      (2 * Real.exp (-((d : ℝ) * (Real.sqrt (s / (d : ℝ))) ^ 2 / 2)))
  set p_obj : ℝ := (N : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) *
        min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) +
      2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) +
      2 * Real.exp (-((Real.log d) ^ 2 / 2))) +
    2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2))
  have hp_mono_nonneg : 0 ≤ p_mono := by positivity
  have hp_obj_nonneg : 0 ≤ p_obj := by positivity
  have hmono_prob : uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      ¬ ∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b) ≤
      p_mono := by
    refine havg_A (fun A V =>
        ¬ ∀ a b : Fin N, a ≤ b → corrTime alg A V γ L a ≤ corrTime alg A V γ L b) p_mono fun A => ?_
    simpa only [hγ_div4, p_mono] using corrTime_monotone_high_prob hd alg A hγ_pos hL0
  have hobj_prob : uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      ¬ (sInf (hardObj p.1 p.2 γ L '' unitBall d) ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹))) ≤ p_obj :=
    havg_A (fun A V => ¬ (sInf (hardObj A V γ L '' unitBall d) ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹))) p_obj fun A =>
      hardObj_inf_le_high_prob hd hN1 A hγ_pos hL0 hlog hparam1 hparam2
  have hlast_prob := corrTime_last_le_high_prob hd (by omega : 1 ≤ T + 1) hN1 alg hγ_pos hL0
    halg_last hgap halg_succ hobj_prob
  have hgood_prob : 2 / 3 - (p_mono + p_obj) ≤
      uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
        (∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b) ∧
        corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤) := by
    have hcov : ∀ p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool),
        corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤ →
        ((∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b) ∧
          corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤) ∨
        ¬ ∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b := by
      intro p hl
      by_cases hm : ∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b
      · exact Or.inl ⟨hm, hl⟩
      · exact Or.inr hm
    have hun := (uniformProb_mono hcov).trans (uniformProb_or_le _ _)
    linarith
  obtain ⟨i, hi, hgap_i⟩ := exists_index_small_corrTime_gap hN alg herr hgood_prob
  set i₁ : Fin N := ⟨i.1 + 1, hi⟩
  -- Step 3: Joint probability bound over `(V₀, A, v)` for `reductionProtocol ... V₀`.
  let ι := (Fin N → Fin d → Bool) × SignMatrix (d / 2) d × (Fin d → Bool)
  let Mono : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) → Prop := fun p =>
    ∀ a b : Fin N, a ≤ b → corrTime alg p.1 p.2 γ L a ≤ corrTime alg p.1 p.2 γ L b
  let GapI : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) → Prop := fun p =>
    ∃ k₁ k₂ : ℕ, corrTime alg p.1 p.2 γ L i = k₁ ∧
      corrTime alg p.1 p.2 γ L i₁ = k₂ ∧
      k₁ ≤ k₂ ∧ k₂ < T + 1 ∧ ((k₂ - k₁ : ℕ) : ℝ) ≤ 20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ)
  -- Marginal preservation for `(V₀, A, v) ↦ (A, V₀)` and `(V₀, A, v) ↦ (A, update V₀ i₁ v)`.
  let e₀ : ι ≃ (SignMatrix (d / 2) d × (Fin N → Fin d → Bool)) × (Fin d → Bool) :=
    { toFun := fun q => ((q.2.1, q.1), q.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₁ : ι ≃ (SignMatrix (d / 2) d × (Fin N → Fin d → Bool)) × (Fin d → Bool) :=
    { toFun := fun q => ((q.2.1, Function.update q.1 i₁ q.2.2), q.1 i₁)
      invFun := fun r => (Function.update r.1.2 i₁ r.2, (r.1.1, r.1.2 i₁))
      left_inv := fun ⟨V₀, A, v⟩ => by
        refine Prod.ext ?_ (Prod.ext rfl (by simp))
        funext j
        by_cases hj : j = i₁
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun ⟨⟨A, V'⟩, u⟩ => by
        refine Prod.ext (Prod.ext rfl ?_) (by simp)
        funext j
        by_cases hj : j = i₁
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hmarg_equiv : ∀ (e : ι ≃ (SignMatrix (d / 2) d × (Fin N → Fin d → Bool)) × (Fin d → Bool))
      (P : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) → Prop),
      uniformProb (fun q : ι => P (e q).1) = uniformProb P := by
    intro e P
    rw [uniformProb_eq_div, uniformProb_eq_div, countPred_eq_card_filter, countPred_eq_card_filter]
    have hcard_bij : (Finset.univ.filter fun q : ι => P (e q).1).card =
        (Finset.univ.filter P).card * Fintype.card (Fin d → Bool) := by
      rw [← Finset.card_univ (α := Fin d → Bool), ← Finset.card_product]
      refine Finset.card_bij (fun q _ => e q) (fun q hq => ?_)
        (fun _ _ _ _ h => e.injective h) (fun r hr => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
          Finset.mem_univ _⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hr.1⟩,
          e.apply_symm_apply r⟩
    rw [hcard_bij, Fintype.card_congr e, Fintype.card_prod]
    push_cast
    have hne : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_mul_right _ _ hne]
  have hjoint_lb : (1 / 2 : ℝ) ≤ uniformProb (fun q : ι =>
      (reductionProtocol n hN1 hk alg γ L i hi q.1).SucceedsOn s (2 / L) q.2.1 q.2.2) := by
    have hcov : ∀ q : ι, GapI (e₁ q).1 →
        (reductionProtocol n hN1 hk alg γ L i hi q.1).SucceedsOn s (2 / L) q.2.1 q.2.2 ∨
          ¬ Mono (e₀ q).1 := by
      intro ⟨V₀, A, v⟩ hgap_v
      by_cases hm₀ : Mono (A, V₀)
      · left
        obtain ⟨k₁, k₂, ht₁, ht₂, hk₁₂, hk₂T, hle_gap⟩ := hgap_v
        have hdiff : k₂ - k₁ < n := by
          have hlt : ((k₂ - k₁ : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt hle_gap hn
          exact_mod_cast hlt
        have hmono₀ : corrTime alg A V₀ γ L i ≤ corrTime alg A V₀ γ L i₁ :=
          hm₀ i i₁ (by change i.1 ≤ i.1 + 1; omega)
        exact reductionProtocol_succeedsOn hd hN1 hk alg hγ_pos hL0 hγ_div4 i hi V₀ A v
          hmono₀ k₁ k₂ ht₁ ht₂ hk₁₂ hk₂T hdiff
      · exact Or.inr hm₀
    have hun := (uniformProb_mono hcov).trans (uniformProb_or_le _ _)
    rw [hmarg_equiv e₁ GapI, hmarg_equiv e₀ (fun p => ¬ Mono p)] at hun
    linarith
  -- Step 4: Average over public randomness `V₀` to pick a single deterministic protocol.
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ V₀ : Fin N → Fin d → Bool,
      (countPred (fun p : SignMatrix (d / 2) d × (Fin d → Bool) =>
        (reductionProtocol n hN1 hk alg γ L i hi V₀).SucceedsOn s (2 / L) p.1 p.2) : ℝ) <
      (1 / 2 : ℝ) * (Fintype.card ι : ℝ) := by
    have hpair_pos : (0 : ℝ) < Fintype.card (SignMatrix (d / 2) d × (Fin d → Bool)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hV_ne : (Finset.univ : Finset (Fin N → Fin d → Bool)).Nonempty := Finset.univ_nonempty
    have hterm : ∀ V₀ : Fin N → Fin d → Bool,
        (countPred (fun p : SignMatrix (d / 2) d × (Fin d → Bool) =>
          (reductionProtocol n hN1 hk alg γ L i hi V₀).SucceedsOn s (2 / L) p.1 p.2) : ℝ) <
          (1 / 2 : ℝ) * (Fintype.card (SignMatrix (d / 2) d × (Fin d → Bool)) : ℝ) := by
      intro V₀
      have hlt := hnone (reductionProtocol n hN1 hk alg γ L i hi V₀)
      rw [DetCOVGProtocol.succeeds_iff, DetCOVGProtocol.successProb_eq, uniformProb_eq_div] at hlt
      exact (div_lt_iff₀ hpair_pos).mp (lt_of_not_ge hlt)
    calc
      ∑ V₀ : Fin N → Fin d → Bool,
          (countPred (fun p : SignMatrix (d / 2) d × (Fin d → Bool) =>
            (reductionProtocol n hN1 hk alg γ L i hi V₀).SucceedsOn s (2 / L) p.1 p.2) : ℝ)
          < ∑ _V₀ : Fin N → Fin d → Bool,
              (1 / 2 : ℝ) * (Fintype.card (SignMatrix (d / 2) d × (Fin d → Bool)) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hV_ne fun V₀ _ => hterm V₀
      _ = (1 / 2 : ℝ) * (Fintype.card ι : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change _ = (1 / 2 : ℝ) *
              (Fintype.card ((Fin N → Fin d → Bool) ×
                (SignMatrix (d / 2) d × (Fin d → Bool))) : ℝ)
            simp only [Fintype.card_prod, Nat.cast_mul]
            ring
  have hsum_eq : (countPred (fun q : ι =>
      (reductionProtocol n hN1 hk alg γ L i hi q.1).SucceedsOn s (2 / L) q.2.1 q.2.2) : ℝ) =
      ∑ V₀ : Fin N → Fin d → Bool,
        (countPred (fun p : SignMatrix (d / 2) d × (Fin d → Bool) =>
          (reductionProtocol n hN1 hk alg γ L i hi V₀).SucceedsOn s (2 / L) p.1 p.2) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [countPred_eq_card_filter]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) (fun q hq => ?_)
      (fun a b _ _ h => Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
      (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      exact ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  rw [uniformProb_eq_div, hsum_eq, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hjoint_lb
  linarith

end Papers.arxiv_2306_12534
