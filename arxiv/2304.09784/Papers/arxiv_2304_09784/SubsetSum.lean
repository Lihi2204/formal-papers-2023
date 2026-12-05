module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_09784.CoupledGame
public import Papers.arxiv_2304_09784.QuantumZK
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Prover Zero-Knowledge Protocol for the Subset Sum Problem

Formalization of Section 4 of Claude Crépeau and John Stuart,
*Zero-Knowledge MIPs using Homomorphic Commitment Schemes* (`arXiv:2304.09784`), covering the
protocol (Tables 1–2), perfect completeness (Proposition 3, ), quantum
soundness (Proposition 4, `main.tex:355-413`), and perfect zero knowledge against malicious
quantum verifiers in both query orders (Proposition 5, `main.tex:415-511`).

## Main definitions

* `Papers.arxiv_2304_09784.IsSubsetSumSolution`, `Papers.arxiv_2304_09784.HasSubsetSumSolution`:
  binary-vector solutions to the Subset Sum Problem, linked to `Cslib.Complexity.SubsetSum`.
* `Papers.arxiv_2304_09784.SSPBobOutput`, `Papers.arxiv_2304_09784.sspP1`,
  `Papers.arxiv_2304_09784.sspP2`, `Papers.arxiv_2304_09784.sspVerify`,
  `Papers.arxiv_2304_09784.sspGame`: the two-prover Subset Sum protocol and associated game
  $G^{SS}$.
* `Papers.arxiv_2304_09784.sspHonestViewCase1`, `Papers.arxiv_2304_09784.sspSimViewCase1`,
  `Papers.arxiv_2304_09784.sspHonestViewCase2`, `Papers.arxiv_2304_09784.sspSimViewCase2`:
  honest and witness-independent black-box simulated quantum verifier views for both query orders.

## Main results

* `Papers.arxiv_2304_09784.hasSubsetSumSolution_iff_mem_cslib`: equivalence with
  `Cslib.Complexity.SubsetSum`.
* `Papers.arxiv_2304_09784.ssp_honest_accepts`,
  `Papers.arxiv_2304_09784.ssp_perfect_completeness`,
  `Papers.arxiv_2304_09784.ssp_perfect_completeness_quantum`: Proposition 3.
* `Papers.arxiv_2304_09784.sspGame_isProjective`,
  `Papers.arxiv_2304_09784.sspCoupled_quantumValue_le`,
  `Papers.arxiv_2304_09784.ssp_quantum_soundness`,
  `Papers.arxiv_2304_09784.ssp_quantum_soundness_exp`: Proposition 4 (`main.tex:355-413`).
* `Papers.arxiv_2304_09784.ssp_perfect_zk_case1` and
  `Papers.arxiv_2304_09784.ssp_perfect_zk_case2`: Proposition 5 (`main.tex:415-511`) in both
  verifier query orders.
-/

public section

namespace Papers.arxiv_2304_09784

open Cslib.PCP Cslib.Quantum Finset
open scoped BigOperators

/-! ### Subset Sum instances and bridge to `Cslib.Complexity.SubsetSum` -/

/-- A binary vector `v : Fin n → Bool` is a solution to Subset Sum instance `(s, k)` if
`∑ i, v_i s_i = k` (`main.tex:253`). -/
@[expose] def IsSubsetSumSolution {n : ℕ} (s : Fin n → ℕ) (k : ℕ) (v : Fin n → Bool) : Prop :=
  (∑ i : Fin n, if v i then s i else 0) = k

/-- Existence of a Subset Sum solution for `(s, k)`. -/
@[expose] def HasSubsetSumSolution {n : ℕ} (s : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ v : Fin n → Bool, IsSubsetSumSolution s k v

private theorem list_sum_filter_ofFn {n : ℕ} (s : Fin n → ℕ) (v : Fin n → Bool) :
    (((List.finRange n).filter v).map s).sum = ∑ i : Fin n, if v i then s i else 0 := by
  have hnodup : ((List.finRange n).filter v).Nodup := (List.nodup_finRange n).filter v
  have htoFinset :
      ((List.finRange n).filter v).toFinset = univ.filter (fun i : Fin n => v i = true) := by
    ext i
    simp
  rw [← List.sum_toFinset _ hnodup, htoFinset, Finset.sum_filter]

private theorem exists_mask_of_sublist_ofFn :
    ∀ {n : ℕ} (s : Fin n → ℕ) (t : List ℕ), List.Sublist t (List.ofFn s) →
      ∃ v : Fin n → Bool, t = ((List.finRange n).filter v).map s := by
  intro n
  induction n with
  | zero =>
    intro s t ht
    simp only [List.ofFn_zero, List.sublist_nil] at ht
    subst ht
    exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    intro s t ht
    rw [List.ofFn_succ] at ht
    cases ht with
    | cons _ hsub =>
      obtain ⟨v, hv⟩ := ih (fun i => s i.succ) t hsub
      refine ⟨Fin.cons false v, ?_⟩
      simp only [List.finRange_succ, List.filter_cons, Fin.cons_zero, Bool.false_eq_true,
        ↓reduceIte, List.filter_map, List.map_map, hv]
      rfl
    | cons_cons _ hsub =>
      rename_i t'
      obtain ⟨v, hv⟩ := ih (fun i => s i.succ) t' hsub
      refine ⟨Fin.cons true v, ?_⟩
      simp only [List.finRange_succ, List.filter_cons, Fin.cons_zero, ↓reduceIte, List.map_cons,
        List.filter_map, List.map_map, hv]
      rfl

/-- Equivalence between `HasSubsetSumSolution s k` and membership of `⟨List.ofFn s, k⟩` in
`Cslib.Complexity.SubsetSum`. -/
theorem hasSubsetSumSolution_iff_mem_cslib {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :
    HasSubsetSumSolution s k ↔
      (⟨List.ofFn s, k⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum := by
  rw [Cslib.Complexity.mem_SubsetSum_iff_sublist]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨((List.finRange n).filter v).map s, ?_, ?_⟩
    · rw [List.ofFn_eq_map]
      exact (List.filter_sublist).map s
    · rw [list_sum_filter_ofFn, hv]
  · rintro ⟨t, hsub, hsum⟩
    obtain ⟨v, rfl⟩ := exists_mask_of_sublist_ofFn s t hsub
    exact ⟨v, by unfold IsSubsetSumSolution; rwa [← list_sum_filter_ofFn]⟩

/-! ### Subset Sum ZKP protocol definitions (`main.tex`, Tables 1–2) -/

/-- Entry-wise multiplication `s * z` in `𝔽_Q^n` (`main.tex`, Table 1). -/
@[expose] def sspMask {n Q : ℕ} (s : Fin n → ℕ) (z : Fin n → Bool) : Fin n → ZMod Q :=
  fun i => if z i then (s i : ZMod Q) else 0

/-- Bob's (P2's) output space in the Subset Sum ZKP (`main.tex:324, 370`):
for `chall = false` (`0`), P2 outputs `(z, c₀, c₁)`; for `chall = true` (`1`), P2 outputs
`(x, c')`. -/
inductive SSPBobOutput (n Q : ℕ) where
  /-- Response to challenge `0`: empty-cup indicators `z` and both key rows `c₀, c₁`. -/
  | resp0 (z : Fin n → Bool) (c₀ c₁ : Fin n → ZMod Q) : SSPBobOutput n Q
  /-- Response to challenge `1`: selected-cup indicators `x` and combined key `c'`. -/
  | resp1 (x : Fin n → Bool) (c' : ZMod Q) : SSPBobOutput n Q
  deriving DecidableEq

/-- Equivalence between `SSPBobOutput n Q` and the disjoint sum of its two response types. -/
def sspBobOutputEquiv {n Q : ℕ} :
    SSPBobOutput n Q ≃
      (((Fin n → Bool) × (Fin n → ZMod Q) × (Fin n → ZMod Q)) ⊕ ((Fin n → Bool) × ZMod Q)) where
  toFun
    | .resp0 z c₀ c₁ => Sum.inl (z, c₀, c₁)
    | .resp1 x c' => Sum.inr (x, c')
  invFun
    | Sum.inl (z, c₀, c₁) => .resp0 z c₀ c₁
    | Sum.inr (x, c') => .resp1 x c'
  left_inv b := by cases b <;> rfl
  right_inv s := by rcases s with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

instance instFintypeSSPBobOutput (n Q : ℕ) [NeZero Q] : Fintype (SSPBobOutput n Q) :=
  Fintype.ofEquiv _ (sspBobOutputEquiv (n := n) (Q := Q)).symm

instance instNonemptySSPBobOutput (n Q : ℕ) : Nonempty (SSPBobOutput n Q) :=
  ⟨.resp1 (fun _ => false) 0⟩

/-- Shared classical randomness of the two honest provers in the Subset Sum ZKP (`main.tex:313`):
`(z, c₀, c₁) ∈ 𝔽₂ⁿ × 𝔽_Qⁿ × 𝔽_Qⁿ`. -/
abbrev SSPRandomness (n Q : ℕ) := (Fin n → Bool) × (Fin n → ZMod Q) × (Fin n → ZMod Q)

/-- Honest P1's commitment message `(w₀, w₁) = (a · (s * z) + c₀, a · (s * ¬z) + c₁)`
(`main.tex`, Table 2, Step 2). -/
@[expose] def sspP1 {n Q : ℕ} (s : Fin n → ℕ) (ω : SSPRandomness n Q) (a : ZMod Q) :
    (Fin n → ZMod Q) × (Fin n → ZMod Q) :=
  (fun i => a * sspMask s ω.1 i + ω.2.1 i,
   fun i => a * sspMask s (fun j => !ω.1 j) i + ω.2.2 i)

/-- Honest P2's response (`main.tex`, Table 2, Step 4):
on `chall = false`, reveals `(z, c₀, c₁)`; on `chall = true`, sends `x = v ⊕ z` and
`c' = ∑_i (c_{x_i})_i`. -/
@[expose] def sspP2 {n Q : ℕ} (v : Fin n → Bool) (ω : SSPRandomness n Q) (chall : Bool) :
    SSPBobOutput n Q :=
  match chall with
  | false => .resp0 ω.1 ω.2.1 ω.2.2
  | true =>
    let x : Fin n → Bool := fun i => xor (v i) (ω.1 i)
    .resp1 x (∑ i : Fin n, if x i then ω.2.2 i else ω.2.1 i)

/-- Verification predicate of the Subset Sum ZKP (`main.tex`, Table 2, Step 5; `main.tex:371`). -/
@[expose] def sspVerify {n Q : ℕ} (s : Fin n → ℕ) (k : ℕ) (a : ZMod Q) (chall : Bool)
    (w : (Fin n → ZMod Q) × (Fin n → ZMod Q)) (b : SSPBobOutput n Q) : Prop :=
  match chall, b with
  | false, .resp0 z c₀ c₁ =>
      w.1 = (fun i => a * sspMask s z i + c₀ i) ∧
      w.2 = (fun i => a * sspMask s (fun j => !z j) i + c₁ i)
  | true, .resp1 x c' =>
      (∑ i : Fin n, if x i then w.2 i else w.1 i) = a * (k : ZMod Q) + c'
  | _, _ => False

instance instDecidableSSPVerify {n Q : ℕ} (s : Fin n → ℕ) (k : ℕ)
    (a : ZMod Q) (chall : Bool) (w : (Fin n → ZMod Q) × (Fin n → ZMod Q))
    (b : SSPBobOutput n Q) : Decidable (sspVerify s k a chall w b) := by
  unfold sspVerify
  cases chall <;> cases b <;> infer_instance

/-- The two-prover game $G^{SS}$ for the Subset Sum ZKP (`main.tex:367-372`). -/
@[expose] noncomputable def sspGame {n Q : ℕ} [NeZero Q] (s : Fin n → ℕ) (k : ℕ) :
    TwoProverGame (ZMod Q) Bool ((Fin n → ZMod Q) × (Fin n → ZMod Q)) (SSPBobOutput n Q) :=
  uniformGame (sspVerify s k)

/-! ### Proposition 3: Perfect Completeness -/

private theorem ssp_bit_select {Q : ℕ} (a s c₀ c₁ : ZMod Q) (b z : Bool) :
    (if xor b z then (a * if !z then s else 0) + c₁ else (a * if z then s else 0) + c₀) =
      a * (if b then s else 0) + (if xor b z then c₁ else c₀) := by
  cases b <;> cases z <;> simp

private theorem ssp_bit_select_xor {Q : ℕ} (a s c₀ c₁ : ZMod Q) (x z : Bool) :
    (if x then (a * if !z then s else 0) + c₁ else (a * if z then s else 0) + c₀) =
      a * (if xor x z then s else 0) + (if x then c₁ else c₀) := by
  cases x <;> cases z <;> simp

/-- Key algebraic identity for challenge `1` (`main.tex:341-348`): for any `x, z, v` with
`x = v ⊕ z`, selecting row `x_i` of `sspP1 s (z, c₀, c₁) a` sums to
`a * (∑_i v_i s_i) + ∑_i (c_{x_i})_i`. -/
theorem ssp_sum_selected_eq {n Q : ℕ} (s : Fin n → ℕ) (v : Fin n → Bool)
    (ω : SSPRandomness n Q) (a : ZMod Q) :
    let w := sspP1 s ω a
    let x : Fin n → Bool := fun i => xor (v i) (ω.1 i)
    (∑ i : Fin n, if x i then w.2 i else w.1 i) =
      a * ((∑ i : Fin n, if v i then s i else 0 : ℕ) : ZMod Q) +
        ∑ i : Fin n, if x i then ω.2.2 i else ω.2.1 i := by
  intro w x
  have hterm (i : Fin n) :
      (if x i then w.2 i else w.1 i) =
        a * (if v i then (s i : ZMod Q) else 0) + (if x i then ω.2.2 i else ω.2.1 i) := by
    simp only [w, x, sspP1, sspMask]
    exact ssp_bit_select a (s i : ZMod Q) (ω.2.1 i) (ω.2.2 i) (v i) (ω.1 i)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp

/-- **Proposition 3 (`main.tex:335-352`, )**: given any Subset Sum witness
`v`, honest provers pass verification for every shared randomness `ω` and every query pair
`(a, chall)`. -/
theorem ssp_honest_accepts {n Q : ℕ} {s : Fin n → ℕ} {k : ℕ} {v : Fin n → Bool}
    (hv : IsSubsetSumSolution s k v) (ω : SSPRandomness n Q) (a : ZMod Q) (chall : Bool) :
    sspVerify s k a chall (sspP1 s ω a) (sspP2 v ω chall) := by
  cases chall with
  | false =>
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [sspVerify, sspP2]
    rw [ssp_sum_selected_eq s v ω a, hv]

/-- **Proposition 3 (, game value)**: whenever a Subset Sum solution exists,
the classical value of $G^{SS}$ is `1`. -/
theorem ssp_perfect_completeness {n Q : ℕ} [NeZero Q] {s : Fin n → ℕ} {k : ℕ}
    (hsol : HasSubsetSumSolution s k) :
    (sspGame (Q := Q) s k).value = 1 := by
  classical
  obtain ⟨v, hv⟩ := hsol
  let ω₀ : SSPRandomness n Q := (fun _ => false, fun _ => 0, fun _ => 0)
  have hwin : (sspGame (Q := Q) s k).winProb (sspP1 s ω₀) (sspP2 v ω₀) = 1 := by
    rw [uniform_winProb_eq (sspGame s k) rfl]
    have hacc : ∀ (a : ZMod Q) (chall : Bool),
        (sspGame (Q := Q) s k).accepts a chall (sspP1 s ω₀ a) (sspP2 v ω₀ chall) :=
      fun a chall => ssp_honest_accepts hv ω₀ a chall
    simp only [hacc, ↓reduceIte, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hQ : (0 : ℝ) < Fintype.card (ZMod Q) := Nat.cast_pos.mpr Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card Bool := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hQ.ne', hB.ne']
  have hle := (sspGame (Q := Q) s k).winProb_le_value (sspP1 s ω₀) (sspP2 v ω₀)
  have hge := (sspGame (Q := Q) s k).value_le_one
  linarith

/-- **Proposition 3 (, quantum value)**: whenever a Subset Sum solution
exists, the entangled value of $G^{SS}$ is `1`. -/
theorem ssp_perfect_completeness_quantum {n Q : ℕ} [NeZero Q] {s : Fin n → ℕ} {k : ℕ}
    (hsol : HasSubsetSumSolution s k) :
    (sspGame (Q := Q) s k).quantumValue = 1 := by
  have h1 : (1 : ℝ) ≤ (sspGame (Q := Q) s k).quantumValue := by
    rw [← ssp_perfect_completeness (Q := Q) hsol]
    exact (sspGame (Q := Q) s k).value_le_quantumValue
  exact le_antisymm (sspGame (Q := Q) s k).quantumValue_le_one h1

/-! ### Proposition 4 (`main.tex:355-413`): Quantum Soundness -/

/-- $G^{SS}$ is $2^n$-projective (`main.tex:374`): fixing `(a, chall, w₀, w₁)`, every choice of
`z ∈ 𝔽₂ⁿ` (for `chall = 0`) or `x ∈ 𝔽₂ⁿ` (for `chall = 1`) uniquely determines the remaining
output field elements. -/
theorem sspGame_isProjective {n Q : ℕ} [NeZero Q] (s : Fin n → ℕ) (k : ℕ) :
    IsProjectiveGame (sspGame (Q := Q) s k) (2 ^ n) := by
  classical
  refine isProjectiveGame_of_card_filter_le (sspGame (Q := Q) s k) fun a chall w => ?_
  cases chall with
  | false =>
    let f : (Fin n → Bool) → SSPBobOutput n Q := fun z =>
      .resp0 z (fun i => w.1 i - a * sspMask s z i)
        (fun i => w.2 i - a * sspMask s (fun j => !z j) i)
    have hsub : (univ.filter fun b : SSPBobOutput n Q =>
        (sspGame (Q := Q) s k).accepts a false w b) ⊆ univ.image f := by
      intro b hb
      rw [Finset.mem_filter] at hb
      cases b with
      | resp0 z c₀ c₁ =>
        rcases hb.2 with ⟨hw1, hw2⟩
        refine Finset.mem_image.mpr ⟨z, Finset.mem_univ z, ?_⟩
        simp only [f]
        congr 1
        · funext i; have := congrFun hw1 i; rw [this]; ring
        · funext i; have := congrFun hw2 i; rw [this]; ring
      | resp1 _ _ =>
        exact False.elim hb.2
    calc
      (univ.filter fun b => (sspGame (Q := Q) s k).accepts a false w b).card
        ≤ (univ.image f).card := Finset.card_le_card hsub
      _ ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  | true =>
    let f : (Fin n → Bool) → SSPBobOutput n Q := fun x =>
      .resp1 x ((∑ i : Fin n, if x i then w.2 i else w.1 i) - a * (k : ZMod Q))
    have hsub : (univ.filter fun b : SSPBobOutput n Q =>
        (sspGame (Q := Q) s k).accepts a true w b) ⊆ univ.image f := by
      intro b hb
      rw [Finset.mem_filter] at hb
      cases b with
      | resp0 _ _ _ =>
        exact False.elim hb.2
      | resp1 x c' =>
        refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
        simp only [f]
        congr 1
        have h : (∑ i : Fin n, if x i then w.2 i else w.1 i) = a * (k : ZMod Q) + c' := hb.2
        rw [h]; ring
    calc
      (univ.filter fun b => (sspGame (Q := Q) s k).accepts a true w b).card
        ≤ (univ.image f).card := Finset.card_le_card hsub
      _ ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp

private noncomputable def sspExtractPair {n Q : ℕ} [Fact (Nat.Prime Q)] (s : Fin n → ℕ) (k : ℕ)
    (b₀ b₁ : SSPBobOutput n Q) : ZMod Q :=
  match b₀, b₁ with
  | .resp0 z c₀ c₁, .resp1 x c' =>
    let v' : Fin n → Bool := fun i => xor (x i) (z i)
    let num : ZMod Q := c' - ∑ i : Fin n, if x i then c₁ i else c₀ i
    let den : ZMod Q := ((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) - (k : ZMod Q)
    num * den⁻¹
  | _, _ => 0

/-- Bob's local challenge-extraction function in $G^{SS}_{\mathrm{coup}}$ (`main.tex:403`):
combining Bob's answers to `chall = 0` and `chall = 1` produces a guess for Alice's input `a`
using only Bob's input and outputs. -/
noncomputable def sspExtractChallenge {n Q : ℕ} [Fact (Nat.Prime Q)] (s : Fin n → ℕ) (k : ℕ)
    (yy' : DistinctPair Bool) (bb' : SSPBobOutput n Q × SSPBobOutput n Q) : ZMod Q :=
  if yy'.fst = false then sspExtractPair s k bb'.1 bb'.2 else sspExtractPair s k bb'.2 bb'.1

/-- Algebraic extraction lemma (`main.tex:375-404`): if the Subset Sum instance `(s, k)` has no
solution and `∑_i s_i < Q`, `k < Q` with prime `Q`, then any winning transcript of
$G^{SS}_{\mathrm{coup}}$ satisfies `sspExtractChallenge s k yy' bb' = a`. -/
theorem sspCoupled_extract_challenge {n Q : ℕ} [Fact (Nat.Prime Q)]
    {s : Fin n → ℕ} {k : ℕ}
    (hno : ¬ HasSubsetSumSolution s k)
    (hsQ : (∑ i : Fin n, s i) < Q) (hkQ : k < Q)
    (a : ZMod Q) (yy' : DistinctPair Bool)
    (w : (Fin n → ZMod Q) × (Fin n → ZMod Q)) (bb' : SSPBobOutput n Q × SSPBobOutput n Q)
    (hwin : (coupledGame (sspGame (Q := Q) s k)).accepts a yy' w bb') :
    sspExtractChallenge s k yy' bb' = a := by
  have hcore (b₀ b₁ : SSPBobOutput n Q)
      (h0 : sspVerify s k a false w b₀) (h1 : sspVerify s k a true w b₁) :
      sspExtractPair s k b₀ b₁ = a := by
    cases b₀ with
    | resp1 _ _ => exact False.elim h0
    | resp0 z c₀ c₁ =>
      cases b₁ with
      | resp0 _ _ _ => exact False.elim h1
      | resp1 x c' =>
        rcases h0 with ⟨hw1, hw2⟩
        let v' : Fin n → Bool := fun i => xor (x i) (z i)
        have hsum_lt : (∑ i : Fin n, if v' i then s i else 0) < Q := by
          have hle : (∑ i : Fin n, if v' i then s i else 0) ≤ ∑ i : Fin n, s i :=
            Finset.sum_le_sum fun i _ => by cases v' i <;> simp
          exact lt_of_le_of_lt hle hsQ
        have hden_ne :
            (((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) - (k : ZMod Q)) ≠ 0 := by
          intro hzero
          have hmod : (((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q)) = (k : ZMod Q) :=
            sub_eq_zero.mp hzero
          have hnat : (∑ i : Fin n, if v' i then s i else 0) = k := by
            have hval := congrArg ZMod.val hmod
            rwa [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt hkQ] at hval
          exact hno ⟨v', hnat⟩
        have hcomb :
            a * (((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) - (k : ZMod Q)) =
              c' - ∑ i : Fin n, if x i then c₁ i else c₀ i := by
          have hw_eq : (∑ i : Fin n, if x i then w.2 i else w.1 i) =
              a * ((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) +
                ∑ i : Fin n, if x i then c₁ i else c₀ i := by
            have hpt (i : Fin n) :
                (if x i then w.2 i else w.1 i) =
                  a * (if v' i then (s i : ZMod Q) else 0) +
                    (if x i then c₁ i else c₀ i) := by
              rw [congrFun hw1 i, congrFun hw2 i]
              simp only [v', sspMask]
              exact ssp_bit_select_xor a (s i : ZMod Q) (c₀ i) (c₁ i) (x i) (z i)
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
            congr 2
            exact Finset.sum_congr rfl fun i _ => by cases v' i <;> simp
          have h1' : (∑ i : Fin n, if x i then w.2 i else w.1 i) = a * (k : ZMod Q) + c' := h1
          rw [hw_eq] at h1'
          calc
            a * (((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) - (k : ZMod Q))
              = (a * ((∑ i : Fin n, if v' i then s i else 0 : ℕ) : ZMod Q) +
                  ∑ i : Fin n, if x i then c₁ i else c₀ i) -
                  (a * (k : ZMod Q) + ∑ i : Fin n, if x i then c₁ i else c₀ i) := by ring
            _ = (a * (k : ZMod Q) + c') -
                  (a * (k : ZMod Q) + ∑ i : Fin n, if x i then c₁ i else c₀ i) := by rw [h1']
            _ = c' - ∑ i : Fin n, if x i then c₁ i else c₀ i := by ring
        simp only [sspExtractPair]
        rw [← hcomb, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  rcases hwin with ⟨hw1, hw2⟩
  unfold sspExtractChallenge
  cases hf : yy'.fst <;> cases hs : yy'.snd
  · exact absurd (hf.trans hs.symm) yy'.ne
  · simp only [↓reduceIte]
    rw [hf] at hw1
    rw [hs] at hw2
    exact hcore bb'.1 bb'.2 hw1 hw2
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [hf] at hw1
    rw [hs] at hw2
    exact hcore bb'.2 bb'.1 hw2 hw1
  · exact absurd (hf.trans hs.symm) yy'.ne

/-- Coupled-game quantum soundness bound $\omega^*(G^{SS}_{\mathrm{coup}}) \le 1 / Q$
(`main.tex:406`). -/
theorem sspCoupled_quantumValue_le {n Q : ℕ} [Fact (Nat.Prime Q)]
    {s : Fin n → ℕ} {k : ℕ}
    (hno : ¬ HasSubsetSumSolution s k)
    (hsQ : (∑ i : Fin n, s i) < Q) (hkQ : k < Q) :
    (coupledGame (sspGame (Q := Q) s k)).quantumValue ≤ (Q : ℝ)⁻¹ := by
  have h := quantumValue_le_inv_card_of_bob_determines_alice
    (coupledGame (sspGame (Q := Q) s k)) rfl (sspExtractChallenge s k)
    (fun a yy' w bb' hwin => sspCoupled_extract_challenge hno hsQ hkQ a yy' w bb' hwin)
  simpa [ZMod.card] using h

/-- **Proposition 4 (`main.tex:355-408`)**: when the Subset Sum instance `(s, k)` has no solution
and prime `Q` satisfies `∑_i s_i < Q` and `k < Q`, the quantum winning probability of $G^{SS}$
satisfies
$$\omega^*(G^{SS}) \le \frac{1}{2} + \left(\frac{64 \cdot 2^n}{Q}\right)^{1/3}.$$ -/
theorem ssp_quantum_soundness {n Q : ℕ} [Fact (Nat.Prime Q)]
    {s : Fin n → ℕ} {k : ℕ}
    (hno : ¬ HasSubsetSumSolution s k)
    (hsQ : (∑ i : Fin n, s i) < Q) (hkQ : k < Q) :
    (sspGame (Q := Q) s k).quantumValue ≤
      (1 : ℝ) / 2 + ((64 * (2 : ℝ) ^ n) / (Q : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Fact.out : Nat.Prime Q).pos
  have hbd := quantumValue_le_of_coupled_le (sspGame (Q := Q) s k) rfl
    (S := 2 ^ n) (by positivity) (sspGame_isProjective s k)
    (ε := (Q : ℝ)⁻¹) (by positivity) (sspCoupled_quantumValue_le hno hsQ hkQ)
  simpa [Fintype.card_bool, div_eq_mul_inv] using hbd

/-- **Proposition 4, exponential soundness specialization (`main.tex:411`)**: if in addition
$Q \ge 64 \cdot 2^{n + 3 K}$, then the single-round quantum soundness error is at most
$\frac{1}{2} + 2^{-K}$. -/
theorem ssp_quantum_soundness_exp {n Q K : ℕ} [Fact (Nat.Prime Q)]
    {s : Fin n → ℕ} {k : ℕ}
    (hno : ¬ HasSubsetSumSolution s k)
    (hsQ : (∑ i : Fin n, s i) < Q) (hkQ : k < Q)
    (hQlarge : 64 * 2 ^ (n + 3 * K) ≤ Q) :
    (sspGame (Q := Q) s k).quantumValue ≤ (1 : ℝ) / 2 + (2 : ℝ) ^ (-(K : ℤ)) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Fact.out : Nat.Prime Q).pos
  have hbase := ssp_quantum_soundness hno hsQ hkQ
  have hQcast : (64 : ℝ) * (2 : ℝ) ^ n * ((2 : ℝ) ^ K) ^ 3 ≤ (Q : ℝ) := by
    have hnat : ((64 * 2 ^ (n + 3 * K) : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQlarge
    have heq : ((64 * 2 ^ (n + 3 * K) : ℕ) : ℝ) = 64 * (2 : ℝ) ^ n * ((2 : ℝ) ^ K) ^ 3 := by
      push_cast
      rw [pow_add, mul_comm 3 K, pow_mul, mul_assoc]
    linarith
  have hfrac : (64 * (2 : ℝ) ^ n) / (Q : ℝ) ≤ ((2 : ℝ) ^ (-(K : ℤ))) ^ 3 := by
    rw [div_le_iff₀ hQpos]
    have hinv : ((2 : ℝ) ^ (-(K : ℤ))) ^ 3 * ((2 : ℝ) ^ K) ^ 3 = 1 := by
      rw [← mul_pow, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_pow]
    calc
      64 * (2 : ℝ) ^ n
        = (64 * (2 : ℝ) ^ n * ((2 : ℝ) ^ K) ^ 3) * ((2 : ℝ) ^ (-(K : ℤ))) ^ 3 := by
          rw [mul_assoc, mul_comm (((2 : ℝ) ^ K) ^ 3), hinv, mul_one]
      _ ≤ (Q : ℝ) * ((2 : ℝ) ^ (-(K : ℤ))) ^ 3 :=
          mul_le_mul_of_nonneg_right hQcast (by positivity)
      _ = ((2 : ℝ) ^ (-(K : ℤ))) ^ 3 * (Q : ℝ) := mul_comm _ _
  have hrpow : ((64 * (2 : ℝ) ^ n) / (Q : ℝ)) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
    have hcancel : (((2 : ℝ) ^ (-(K : ℤ))) ^ 3) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (-(K : ℤ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hcancel]
    exact Real.rpow_le_rpow (by positivity) hfrac (by norm_num)
  linarith

/-! ### Proposition 5 (`main.tex:415-511`): Perfect Zero Knowledge -/

section SubsetSumZK

variable {n Q : ℕ} [NeZero Q]

/-- Case 1 (P1 queried first, then P2): honest-prover final view $\sigma_4$ (`main.tex:454-456`). -/
noncomputable def sspHonestViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (v : Fin n → Bool)
    (V : MaliciousQuantumVerifier (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q))
      Bool (SSPBobOutput n Q) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundHonestView (Ω := SSPRandomness n Q) V ρV
    (fun ω a => sspP1 s ω a) (fun ω _ chall => sspP2 v ω chall)

/-- `sspHonestViewCase1` maps every density matrix to a valid density matrix. -/
theorem isDensityMatrix_sspHonestViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (v : Fin n → Bool)
    (V : MaliciousQuantumVerifier (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q))
      Bool (SSPBobOutput n Q) ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV) :
    IsDensityMatrix (sspHonestViewCase1 s v V ρV) :=
  isDensityMatrix_twoRoundHonestView V hρV _ _

/-- Case 1 (P1 queried first, then P2): witness-independent black-box simulated view $\sigma_4'$
(`main.tex:482-504`). The simulator uses only `(s, k)` and query access to `V`, never `v`. -/
noncomputable def sspSimViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (k : ℕ)
    (V : MaliciousQuantumVerifier (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q))
      Bool (SSPBobOutput n Q) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundSimView
    (Ω₁ := fun _ => (Fin n → ZMod Q) × (Fin n → ZMod Q))
    (Ω₂ := fun _ => Fin n → Bool)
    V ρV
    (fun _ w => w)
    (fun a chall w u =>
      match chall with
      | false =>
        .resp0 u (fun i => w.1 i - a * sspMask s u i)
          (fun i => w.2 i - a * sspMask s (fun j => !u j) i)
      | true =>
        .resp1 u ((∑ i : Fin n, if u i then w.2 i else w.1 i) - a * (k : ZMod Q)))

/-- **Proposition 5, Case 1 (`main.tex:415-507`)**: for any Subset Sum solution `v`, any adaptive
malicious quantum verifier `V` querying P1 before P2, and any auxiliary quantum state `ρV`, the
honest final view equals the witness-independent simulated view identically:
$\sigma_4 = \sigma_4'$. -/
theorem ssp_perfect_zk_case1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    {s : Fin n → ℕ} {k : ℕ} {v : Fin n → Bool} (hv : IsSubsetSumSolution s k v)
    (V : MaliciousQuantumVerifier (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q))
      Bool (SSPBobOutput n Q) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :
    sspHonestViewCase1 s v V ρV = sspSimViewCase1 s k V ρV := by
  let e (a : ZMod Q) (chall : Bool) :
      SSPRandomness n Q ≃ ((Fin n → ZMod Q) × (Fin n → ZMod Q)) × (Fin n → Bool) :=
    match chall with
    | false =>
      { toFun := fun ω => (sspP1 s ω a, ω.1)
        invFun := fun wu =>
          (wu.2, fun i => wu.1.1 i - a * sspMask s wu.2 i,
                 fun i => wu.1.2 i - a * sspMask s (fun j => !wu.2 j) i)
        left_inv := fun ⟨z, c₀, c₁⟩ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · funext i; simp only [sspP1]; ring
          · funext i; simp only [sspP1]; ring
        right_inv := fun ⟨⟨w₀, w₁⟩, u⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) rfl
          · funext i; simp only [sspP1]; ring
          · funext i; simp only [sspP1]; ring }
    | true =>
      { toFun := fun ω => (sspP1 s ω a, fun i => xor (v i) (ω.1 i))
        invFun := fun wu =>
          let z : Fin n → Bool := fun i => xor (v i) (wu.2 i)
          (z, fun i => wu.1.1 i - a * sspMask s z i,
              fun i => wu.1.2 i - a * sspMask s (fun j => !z j) i)
        left_inv := fun ⟨z, c₀, c₁⟩ => by
          have hz_pt (j : Fin n) : xor (v j) (xor (v j) (z j)) = z j := by
            cases v j <;> cases z j <;> rfl
          have hz : (fun i => xor (v i) (xor (v i) (z i))) = z := funext hz_pt
          refine Prod.ext hz (Prod.ext ?_ ?_)
          · funext i; dsimp only; simp only [hz_pt, sspP1]; ring
          · funext i; dsimp only; simp only [hz_pt, sspP1]; ring
        right_inv := fun ⟨⟨w₀, w₁⟩, u⟩ => by
          have hu : (fun i => xor (v i) (xor (v i) (u i))) = u := by
            funext i; cases v i <;> cases u i <;> rfl
          refine Prod.ext (Prod.ext ?_ ?_) hu
          · funext i; simp only [sspP1]; ring
          · funext i; simp only [sspP1]; ring }
  refine twoRoundHonestView_eq_simView_of_equiv
    (fun _ => (Fin n → ZMod Q) × (Fin n → ZMod Q))
    (fun _ => Fin n → Bool) V ρV _ _ _ _ e ?_ ?_
  · intro a chall ω
    cases chall <;> rfl
  · intro a chall ω
    cases chall with
    | false =>
      simp only [sspP2, e, Equiv.coe_fn_mk, sspP1]
      congr 1
      · funext i; ring
      · funext i; ring
    | true =>
      simp only [sspP2, e, Equiv.coe_fn_mk]
      congr 1
      have hsum := ssp_sum_selected_eq s v ω a
      rw [hv] at hsum
      rw [hsum]
      ring

/-- Case 2 (P2 queried first, then P1): honest-prover final view (`main.tex:423, 508`). -/
noncomputable def sspHonestViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (v : Fin n → Bool)
    (V : MaliciousQuantumVerifier Bool (SSPBobOutput n Q)
      (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundHonestView (Ω := SSPRandomness n Q) V ρV
    (fun ω chall => sspP2 v ω chall) (fun ω _ a => sspP1 s ω a)

/-- `sspHonestViewCase2` maps every density matrix to a valid density matrix. -/
theorem isDensityMatrix_sspHonestViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (v : Fin n → Bool)
    (V : MaliciousQuantumVerifier Bool (SSPBobOutput n Q)
      (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q)) ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV) :
    IsDensityMatrix (sspHonestViewCase2 s v V ρV) :=
  isDensityMatrix_twoRoundHonestView V hρV _ _

end SubsetSumZK

/-- Case 2 simulator round-1 randomness type, parametrized by `chall : Bool` and `n : ℕ`. -/
abbrev SSPSimCase2Ω₁ (n Q : ℕ) : Bool → Type
  | false => SSPRandomness n Q
  | true => match n with
    | 0 => PUnit
    | _ + 1 => (Fin n → Bool) × ZMod Q

/-- Case 2 simulator round-2 randomness type, parametrized by `chall : Bool` and `n : ℕ`. -/
abbrev SSPSimCase2Ω₂ (n Q : ℕ) : Bool → Type
  | false => PUnit
  | true => match n with
    | 0 => PUnit
    | m + 1 => (Fin m → ZMod Q) × (Fin (m + 1) → ZMod Q)

instance instFintypeSSPSimCase2Ω₁ (n Q : ℕ) [NeZero Q] (chall : Bool) :
    Fintype (SSPSimCase2Ω₁ n Q chall) := by
  cases chall
  · exact inferInstanceAs (Fintype (SSPRandomness n Q))
  · cases n
    · exact inferInstanceAs (Fintype PUnit)
    · exact inferInstanceAs (Fintype ((Fin _ → Bool) × ZMod Q))

instance instNonemptySSPSimCase2Ω₁ (n Q : ℕ) (chall : Bool) :
    Nonempty (SSPSimCase2Ω₁ n Q chall) := by
  cases chall
  · exact ⟨(fun _ => false, fun _ => 0, fun _ => 0)⟩
  · cases n
    · exact ⟨PUnit.unit⟩
    · exact ⟨(fun _ => false, 0)⟩

instance instFintypeSSPSimCase2Ω₂ (n Q : ℕ) [NeZero Q] (chall : Bool) :
    Fintype (SSPSimCase2Ω₂ n Q chall) := by
  cases chall
  · exact inferInstanceAs (Fintype PUnit)
  · cases n
    · exact inferInstanceAs (Fintype PUnit)
    · exact inferInstanceAs (Fintype ((Fin _ → ZMod Q) × (Fin _ → ZMod Q)))

instance instNonemptySSPSimCase2Ω₂ (n Q : ℕ) (chall : Bool) :
    Nonempty (SSPSimCase2Ω₂ n Q chall) := by
  cases chall
  · exact ⟨PUnit.unit⟩
  · cases n
    · exact ⟨PUnit.unit⟩
    · exact ⟨(fun _ => 0, fun _ => 0)⟩

section SubsetSumZK

variable {n Q : ℕ} [NeZero Q]

/-- Case 2 (P2 queried first, then P1): witness-independent black-box simulated view
(`main.tex:423, 508-509`). For `chall = 0`, the simulator samples `(z, c₀, c₁)` and answers P1
honestly; for `chall = 1`, it samples uniform `(x, c')` (or `(Fin.elim0, 0)` when `n = 0`) and
after learning `a` samples `(w₀, w₁)` uniformly conditioned on `∑_i (w_{x_i})_i = a k + c'`. -/
noncomputable def sspSimViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (s : Fin n → ℕ) (k : ℕ)
    (V : MaliciousQuantumVerifier Bool (SSPBobOutput n Q)
      (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundSimView (SSPSimCase2Ω₁ n Q) (SSPSimCase2Ω₂ n Q) V ρV
    (fun chall ω₁ =>
      match chall, n, ω₁ with
      | false, _, ω => .resp0 ω.1 ω.2.1 ω.2.2
      | true, 0, _ => .resp1 Fin.elim0 0
      | true, _ + 1, (x, c') => .resp1 x c')
    (fun chall a ω₁ ω₂ =>
      match chall, n, ω₁, ω₂ with
      | false, _, ω, _ => sspP1 s ω a
      | true, 0, _, _ => (Fin.elim0, Fin.elim0)
      | true, _ + 1, (x, c'), (tTail, u) =>
        let t0 : ZMod Q := a * (k : ZMod Q) + c' - ∑ j, tTail j
        let t : Fin (_ + 1) → ZMod Q := Fin.cons (α := fun _ => ZMod Q) t0 tTail
        (fun i => if x i then u i else t i, fun i => if x i then t i else u i))

/-- **Proposition 5, Case 2 (`main.tex:423, 508-509`)**: for any Subset Sum solution `v`, any
adaptive malicious quantum verifier `V` querying P2 before P1, and any auxiliary quantum state
`ρV`, the honest final view equals the witness-independent simulated view identically. -/
theorem ssp_perfect_zk_case2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    {s : Fin n → ℕ} {k : ℕ} {v : Fin n → Bool} (hv : IsSubsetSumSolution s k v)
    (V : MaliciousQuantumVerifier Bool (SSPBobOutput n Q)
      (ZMod Q) ((Fin n → ZMod Q) × (Fin n → ZMod Q)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :
    sspHonestViewCase2 s v V ρV = sspSimViewCase2 s k V ρV := by
  cases n with
  | zero =>
    let e (chall : Bool) (_a : ZMod Q) :
        SSPRandomness 0 Q ≃ SSPSimCase2Ω₁ 0 Q chall × SSPSimCase2Ω₂ 0 Q chall :=
      match chall with
      | false =>
        { toFun := fun ω => (ω, PUnit.unit)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, PUnit.unit⟩ => rfl }
      | true =>
        { toFun := fun _ => (PUnit.unit, PUnit.unit)
          invFun := fun _ => (Fin.elim0, Fin.elim0, Fin.elim0)
          left_inv := fun ⟨z, c₀, c₁⟩ => by
            refine Prod.ext (funext fun i => i.elim0)
              (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0))
          right_inv := fun ⟨PUnit.unit, PUnit.unit⟩ => rfl }
    refine twoRoundHonestView_eq_simView_of_equiv
      (SSPSimCase2Ω₁ 0 Q) (SSPSimCase2Ω₂ 0 Q) V ρV _ _ _ _ e ?_ ?_
    · intro chall _ ω
      cases chall with
      | false => rfl
      | true =>
        simp only [sspP2]
        congr 1
        funext i; exact i.elim0
    · intro chall a ω
      cases chall with
      | false => rfl
      | true =>
        exact Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
  | succ m =>
    let e (chall : Bool) (a : ZMod Q) :
        SSPRandomness (m + 1) Q ≃
          SSPSimCase2Ω₁ (m + 1) Q chall × SSPSimCase2Ω₂ (m + 1) Q chall :=
      match chall with
      | false =>
        { toFun := fun ω => (ω, PUnit.unit)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, PUnit.unit⟩ => rfl }
      | true =>
        { toFun := fun ω =>
            let x : Fin (m + 1) → Bool := fun i => xor (v i) (ω.1 i)
            let c' : ZMod Q := ∑ i : Fin (m + 1), if x i then ω.2.2 i else ω.2.1 i
            let w := sspP1 s ω a
            let tTail : Fin m → ZMod Q := fun j =>
              if x j.succ then w.2 j.succ else w.1 j.succ
            let u : Fin (m + 1) → ZMod Q := fun i =>
              if x i then w.1 i else w.2 i
            ((x, c'), (tTail, u))
          invFun := fun ⟨(x, c'), (tTail, u)⟩ =>
            let z : Fin (m + 1) → Bool := fun i => xor (v i) (x i)
            let t0 : ZMod Q := a * (k : ZMod Q) + c' - ∑ j : Fin m, tTail j
            let t : Fin (m + 1) → ZMod Q := Fin.cons (α := fun _ => ZMod Q) t0 tTail
            let w0 : Fin (m + 1) → ZMod Q := fun i => if x i then u i else t i
            let w1 : Fin (m + 1) → ZMod Q := fun i => if x i then t i else u i
            (z, fun i => w0 i - a * sspMask s z i,
                fun i => w1 i - a * sspMask s (fun j => !z j) i)
          left_inv := fun ⟨z, c₀, c₁⟩ => by
            have hz_pt (j : Fin (m + 1)) : xor (v j) (xor (v j) (z j)) = z j := by
              cases v j <;> cases z j <;> rfl
            have hz : (fun i => xor (v i) (xor (v i) (z i))) = z := funext hz_pt
            let x : Fin (m + 1) → Bool := fun i => xor (v i) (z i)
            let w := sspP1 s (z, c₀, c₁) a
            have ht0 : a * (k : ZMod Q) + (∑ i : Fin (m + 1), if x i then c₁ i else c₀ i) -
                ∑ j : Fin m, (if x j.succ then w.2 j.succ else w.1 j.succ) =
                if x 0 then w.2 0 else w.1 0 := by
              have hsum := ssp_sum_selected_eq s v (z, c₀, c₁) a
              rw [hv] at hsum
              have hsplit := Fin.sum_univ_succ (fun i : Fin (m + 1) =>
                if x i then w.2 i else w.1 i)
              dsimp only [w, x] at hsum hsplit ⊢
              rw [← hsum, hsplit]
              ring
            have ht_eq (i : Fin (m + 1)) :
                Fin.cons (α := fun _ => ZMod Q)
                  (a * (k : ZMod Q) + (∑ i : Fin (m + 1), if x i then c₁ i else c₀ i) -
                    ∑ j : Fin m, (if x j.succ then w.2 j.succ else w.1 j.succ))
                  (fun j : Fin m => if x j.succ then w.2 j.succ else w.1 j.succ) i =
                  if x i then w.2 i else w.1 i := by
              refine Fin.cases ?_ ?_ i
              · simpa using ht0
              · intro j; simp
            have hsel0 (i : Fin (m + 1)) :
                (if x i then (if x i then w.1 i else w.2 i) else (if x i then w.2 i else w.1 i)) =
                  w.1 i := by
              by_cases hxi : x i = true <;> simp [hxi]
            have hsel1 (i : Fin (m + 1)) :
                (if x i then (if x i then w.2 i else w.1 i) else (if x i then w.1 i else w.2 i)) =
                  w.2 i := by
              by_cases hxi : x i = true <;> simp [hxi]
            refine Prod.ext hz (Prod.ext ?_ ?_)
            · funext i
              dsimp only
              simp only [hz_pt]
              rw [ht_eq i, hsel0 i]
              dsimp only [w, sspP1]
              ring
            · funext i
              dsimp only
              simp only [hz_pt]
              rw [ht_eq i, hsel1 i]
              dsimp only [w, sspP1]
              ring
          right_inv := fun ⟨(x, c'), (tTail, u)⟩ => by
            let z : Fin (m + 1) → Bool := fun i => xor (v i) (x i)
            let t0 : ZMod Q := a * (k : ZMod Q) + c' - ∑ j : Fin m, tTail j
            let t : Fin (m + 1) → ZMod Q := Fin.cons (α := fun _ => ZMod Q) t0 tTail
            let w0 : Fin (m + 1) → ZMod Q := fun i => if x i then u i else t i
            let w1 : Fin (m + 1) → ZMod Q := fun i => if x i then t i else u i
            let c₀ : Fin (m + 1) → ZMod Q := fun i => w0 i - a * sspMask s z i
            let c₁ : Fin (m + 1) → ZMod Q := fun i => w1 i - a * sspMask s (fun j => !z j) i
            have hx_pt (i : Fin (m + 1)) : xor (v i) (z i) = x i := by
              simp only [z]; cases v i <;> cases x i <;> rfl
            have hx : (fun i => xor (v i) (z i)) = x := funext hx_pt
            have hp1 : sspP1 s (z, c₀, c₁) a = (w0, w1) := by
              refine Prod.ext ?_ ?_
              · funext i; simp only [sspP1, c₀]; ring
              · funext i; simp only [sspP1, c₁]; ring
            have hc' : (∑ i : Fin (m + 1), if x i then c₁ i else c₀ i) = c' := by
              have hsum := ssp_sum_selected_eq s v (z, c₀, c₁) a
              rw [hv] at hsum
              have hsel : (∑ i : Fin (m + 1), if x i then w1 i else w0 i) =
                  a * (k : ZMod Q) + c' := by
                have hpt (i : Fin (m + 1)) : (if x i then w1 i else w0 i) = t i := by
                  simp only [w0, w1]; cases x i <;> simp
                simp_rw [hpt, Fin.sum_univ_succ, t, Fin.cons_zero, Fin.cons_succ, t0]
                ring
              have hsum' : (∑ i : Fin (m + 1), if x i then w1 i else w0 i) =
                  a * (k : ZMod Q) + ∑ i : Fin (m + 1), if x i then c₁ i else c₀ i := by
                simpa only [hx_pt, hp1] using hsum
              rw [hsel] at hsum'
              calc
                (∑ i : Fin (m + 1), if x i then c₁ i else c₀ i)
                  = (a * (k : ZMod Q) + ∑ i : Fin (m + 1), if x i then c₁ i else c₀ i) -
                      a * (k : ZMod Q) := by ring
                _ = (a * (k : ZMod Q) + c') - a * (k : ZMod Q) := by rw [← hsum']
                _ = c' := by ring
            refine Prod.ext (Prod.ext hx ?_) (Prod.ext ?_ ?_)
            · change (∑ i : Fin (m + 1), if xor (v i) (z i) then c₁ i else c₀ i) = c'
              simp only [hx_pt]
              exact hc'
            · funext j
              change (if xor (v j.succ) (z j.succ) then (sspP1 s (z, c₀, c₁) a).2 j.succ
                else (sspP1 s (z, c₀, c₁) a).1 j.succ) = tTail j
              simp only [hx_pt, hp1, w0, w1, t, Fin.cons_succ]
              cases x j.succ <;> simp
            · funext i
              change (if xor (v i) (z i) then (sspP1 s (z, c₀, c₁) a).1 i
                else (sspP1 s (z, c₀, c₁) a).2 i) = u i
              simp only [hx_pt, hp1, w0, w1]
              cases x i <;> simp }
    refine twoRoundHonestView_eq_simView_of_equiv
      (SSPSimCase2Ω₁ (m + 1) Q) (SSPSimCase2Ω₂ (m + 1) Q) V ρV _ _ _ _ e ?_ ?_
    · intro chall a ω
      cases chall <;> rfl
    · intro chall a ω
      cases chall with
      | false => rfl
      | true =>
        simp only [e, Equiv.coe_fn_mk]
        let x : Fin (m + 1) → Bool := fun i => xor (v i) (ω.1 i)
        let w := sspP1 s ω a
        have ht0 : a * (k : ZMod Q) + (∑ i : Fin (m + 1), if x i then ω.2.2 i else ω.2.1 i) -
            ∑ j : Fin m, (if x j.succ then w.2 j.succ else w.1 j.succ) =
            if x 0 then w.2 0 else w.1 0 := by
          have hsum := ssp_sum_selected_eq s v ω a
          rw [hv] at hsum
          have hsplit := Fin.sum_univ_succ (fun i : Fin (m + 1) =>
            if x i then w.2 i else w.1 i)
          dsimp only [w, x] at hsum hsplit ⊢
          rw [← hsum, hsplit]
          ring
        have ht_eq (i : Fin (m + 1)) :
            Fin.cons (α := fun _ => ZMod Q)
              (a * (k : ZMod Q) + (∑ i : Fin (m + 1), if x i then ω.2.2 i else ω.2.1 i) -
                ∑ j : Fin m, (if x j.succ then w.2 j.succ else w.1 j.succ))
              (fun j : Fin m => if x j.succ then w.2 j.succ else w.1 j.succ) i =
              if x i then w.2 i else w.1 i := by
          refine Fin.cases ?_ ?_ i
          · simpa using ht0
          · intro j; simp
        refine Prod.ext ?_ ?_
        · funext i
          dsimp only
          rw [ht_eq i]
          by_cases hxi : xor (v i) (ω.1 i) = true <;>
            simp only [x, w, hxi, Bool.false_eq_true, ↓reduceIte]
        · funext i
          dsimp only
          rw [ht_eq i]
          by_cases hxi : xor (v i) (ω.1 i) = true <;>
            simp only [x, w, hxi, Bool.false_eq_true, ↓reduceIte]

end SubsetSumZK

end Papers.arxiv_2304_09784
