module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.MaxCutRegular

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio

/-!
# Appendix A: Second-Order Validation of the Perturbative Expansions

This module formalizes Appendix A (L491–L505) of Braida–Martiel–Todinca
(`arXiv:2304.12872`), computing the second-order Rayleigh–Schrödinger perturbative energy
corrections for:

1. **Delocalized initial state (A.1, L495)**: exact Walsh–Hadamard eigenbasis `|E_b⟩` of `H_0`
   with eigenvalues `E_b^I = -n + 2|b|` and degeneracies `n.choose k`; exact MaxCut overlaps
   `⟨E_b | H_1 | ψ_0⟩ = 1/2` iff `b` is the indicator of an edge of `G` (and `0` otherwise);
   second-order energy `E_0^(2) = -|E(G)| / 16` and ratio `|E_0^(2)| / |E_0^(1)| = 1 / 8 < 1`.
2. **Target ground state (A.2, L497–L500)**: exact neighbor-sum formula
   `E_gs^(2) = ∑_{x ~ x_gs} 1 / (E_gs - E_x)`, simplifying for `d`-regular bipartite MaxCut
   (`d ≥ 1`) to `E_gs^(2) = -n / d`, `E_gs^(0) = -d * n / 2`, and ratio
   `|E_gs^(2)| / |E_gs^(0)| = 2 / d²` (`< 1` for `d ≥ 2`, `= 1 / 8` for `d = 4`).
3. **Local-minima subspace (A.3, L502–L504)**: boundary-conductance identity
   `d_avg(loc) = n - φ(loc)` and `λ₀(loc) ≥ n - φ(loc)`, a formalization-note counterexample
   (`counterexample_secondOrderLoc_bound`, `counterexample_secondOrderLoc_standing_hypotheses`) on
   `Q_3` / `C_6` showing that L504's unscaled bound `|E_fs^(2)| ≤ φ(loc) / min_x |E_fs - E_x|`
   omits the Cauchy–Schwarz neighborhood-multiplicity factor
   `M = max_{x ∉ locSet} |N_{G_loc}(x)| ≤ n`, and the sharp repaired bound
   `|E_fs^(2)| ≤ M · φ(loc) / δ` (which recovers L504 whenever `M ≤ 1`).

## Main definitions

* `Papers.arxiv_2304_12872.hammingWeight`, `Papers.arxiv_2304_12872.walshState`,
  `Papers.arxiv_2304_12872.walshEigenvalue`: Walsh–Hadamard eigenbasis of `H_0` on `ι → Bool`.
* `Papers.arxiv_2304_12872.secondOrderDeloc`, `Papers.arxiv_2304_12872.secondOrderGround`,
  `Papers.arxiv_2304_12872.secondOrderLoc`: second-order perturbative corrections.
* `Papers.arxiv_2304_12872.locBoundaryCard`, `Papers.arxiv_2304_12872.conductanceLoc`:
  hypercube boundary size `|∂G_loc|` and conductance `φ(loc) = |∂G_loc| / |V(G_loc)|`.

## Main results

* `Papers.arxiv_2304_12872.initialHamiltonian_mulVec_walshState`,
  `Papers.arxiv_2304_12872.dotProduct_walshState`,
  `Papers.arxiv_2304_12872.card_hammingWeight_eq_choose`: spectrum and degeneracies of `H_0`.
* `Papers.arxiv_2304_12872.secondOrderDeloc_maxCut`: `E_0^(2) = -|E(G)| / 16` and ratio `1 / 8`.
* `Papers.arxiv_2304_12872.secondOrderGround_regular_bipartite`: `E_gs^(2) = -n / d` and ratio
  `2 / d²`.
* `Papers.arxiv_2304_12872.locAvgDegree_eq_card_sub_conductanceLoc`: `d_avg(loc) = n - φ(loc)`.
* `Papers.arxiv_2304_12872.counterexample_secondOrderLoc_bound`,
  `Papers.arxiv_2304_12872.counterexample_secondOrderLoc_standing_hypotheses`,
  `Papers.arxiv_2304_12872.abs_secondOrderLoc_le_maxNeighbor_mul_conductance`, and
  `Papers.arxiv_2304_12872.abs_secondOrderLoc_le_conductance_of_maxNeighbor_le_one`:
  counterexample and sharp Cauchy–Schwarz repair for L503–L504.
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2304_12872

/-! ### Appendix A.1: Delocalized State Second-Order Perturbative Expansion -/

section DelocalizedSecondOrder

variable {ι : Type*} [Fintype ι]

/-- Hamming weight `|b|` of a bitstring `b : ι → Bool`. -/
def hammingWeight (b : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ b i = true).card

/-- Unnormalized Walsh–Hadamard sign `(-1)^{b · x}` written as a product over `i : ι`. -/
def walshSign (b x : ι → Bool) : ℝ :=
  ∏ i : ι, if b i && x i then (-1 : ℝ) else 1

/-- Normalized Walsh–Hadamard eigenstate `|E_b⟩ = 2^{-n/2} ∑_x (-1)^{b · x} |x⟩` (L495). -/
noncomputable def walshState (b : ι → Bool) : (ι → Bool) → ℝ :=
  fun x ↦ walshSign b x / Real.sqrt ((2 : ℝ) ^ Fintype.card ι)

/-- Eigenvalue `E_b^I = -n + 2|b|` of `H_0` on `|E_b⟩` (L495). -/
def walshEigenvalue (b : ι → Bool) : ℝ :=
  -(Fintype.card ι : ℝ) + 2 * (hammingWeight b : ℝ)

/-- Semantic expansion of `walshEigenvalue`. -/
theorem walshEigenvalue_eq (b : ι → Bool) :
    walshEigenvalue b = -(Fintype.card ι : ℝ) + 2 * (hammingWeight b : ℝ) := by rfl

/-- The all-zeros Walsh state equals `initialGroundState`: `|E_{0...0}⟩ = |ψ_0⟩` (L495). -/
theorem walshState_false_eq_initialGroundState :
    walshState (fun _ : ι ↦ false) = initialGroundState ι := by
  funext x
  simp [walshState, walshSign, initialGroundState_apply]

variable [DecidableEq ι]

/-- Flipping coordinate `j` multiplies `walshSign b x` by `if b j then -1 else 1`. -/
theorem walshSign_update_not (b x : ι → Bool) (j : ι) :
    walshSign b (Function.update x j (!x j)) = (if b j then (-1 : ℝ) else 1) * walshSign b x := by
  unfold walshSign
  rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j, (if b i && Function.update x j (!x j) i then (-1 : ℝ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b i && x i then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hrest, Function.update_self, ← mul_assoc]
  congr 1
  cases b j <;> cases x j <;> norm_num

/-- **Appendix A.1 (L495) eigenvalue equation**: `H_0 |E_b⟩ = (-n + 2|b|) |E_b⟩`. -/
theorem initialHamiltonian_mulVec_walshState (b : ι → Bool) :
    initialHamiltonian ι *ᵥ walshState b = walshEigenvalue b • walshState b := by
  funext x
  rw [initialHamiltonian_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ j : ι, walshState b (Function.update x j (!x j)) =
      (if b j then (-1 : ℝ) else 1) * walshState b x := by
    intro j
    simp only [walshState, walshSign_update_not]
    ring
  simp_rw [hstep, ← Finset.sum_mul, ← neg_mul]
  congr 1
  have hsum : ∑ j : ι, (if b j then (-1 : ℝ) else 1) =
      (Fintype.card ι : ℝ) - 2 * (hammingWeight b : ℝ) := by
    have hsplit : ∑ j : ι, (if b j then (-1 : ℝ) else 1) =
        ∑ j : ι, ((1 : ℝ) - 2 * if b j = true then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by cases b j <;> norm_num
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_boole]
    rfl
  rw [hsum, walshEigenvalue_eq]
  ring

/-- **Appendix A.1 (L495) orthonormality**: `⟨E_{b₁} | E_{b₂}⟩ = δ_{b₁, b₂}`. -/
theorem dotProduct_walshState (b₁ b₂ : ι → Bool) :
    walshState b₁ ⬝ᵥ walshState b₂ = if b₁ = b₂ then 1 else 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hdot : walshState b₁ ⬝ᵥ walshState b₂ =
      (∑ x : ι → Bool, walshSign b₁ x * walshSign b₂ x) / (2 : ℝ) ^ Fintype.card ι := by
    simp only [dotProduct, walshState, div_mul_div_comm, ← sq, Real.sq_sqrt hpow_pos.le,
      ← Finset.sum_div]
  rw [hdot]
  have hmul : ∀ x : ι → Bool,
      walshSign b₁ x * walshSign b₂ x =
        ∏ i : ι, if (xor (b₁ i) (b₂ i)) && x i then (-1 : ℝ) else 1 := by
    intro x
    unfold walshSign
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases b₁ i <;> cases b₂ i <;> cases x i <;> norm_num
  have hsum_eq : ∑ x : ι → Bool, walshSign b₁ x * walshSign b₂ x =
      ∏ i : ι, ∑ c : Bool, if (xor (b₁ i) (b₂ i)) && c then (-1 : ℝ) else 1 := by
    simp_rw [hmul]
    exact (Fintype.prod_sum (fun i c ↦ if (xor (b₁ i) (b₂ i)) && c then (-1 : ℝ) else 1)).symm
  rw [hsum_eq]
  have hfac : ∀ i : ι,
      (∑ c : Bool, if (xor (b₁ i) (b₂ i)) && c then (-1 : ℝ) else 1) =
        if b₁ i = b₂ i then (2 : ℝ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases b₁ i <;> cases b₂ i <;> norm_num
  simp_rw [hfac]
  by_cases h : b₁ = b₂
  · subst h
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ]
    exact div_self hpow_pos.ne'
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : ι, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod0 : (∏ i : ι, if b₁ i = b₂ i then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    rw [hprod0, zero_div]

/-- **Appendix A.1 (L495) eigenspace degeneracy**: the `k`-th eigenspace (`|b| = k`, eigenvalue
`-n + 2k`) has cardinality `n.choose k`. -/
theorem card_hammingWeight_eq_choose (k : ℕ) :
    (Finset.univ.filter fun b : ι → Bool ↦ hammingWeight b = k).card =
      (Fintype.card ι).choose k := by
  have hbij : (Finset.univ.filter fun b : ι → Bool ↦ hammingWeight b = k).card =
      ((Finset.univ : Finset ι).powersetCard k).card := by
    refine Finset.card_bij (fun b _ ↦ Finset.univ.filter fun i : ι ↦ b i = true) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.2⟩
    · intro b₁ _ b₂ _ heq
      funext i
      have hi := congrArg (i ∈ ·) heq
      simp only [mem_filter, mem_univ, true_and] at hi
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i ↦ decide (i ∈ S), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · unfold hammingWeight
        have hfilt : (Finset.univ.filter fun i : ι ↦ decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hfilt]
        exact (Finset.mem_powersetCard.mp hS).2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

/-- Second-order perturbative correction `E_0^(2)` to the initial delocalized state `|ψ_0⟩`
(Appendix A.1, L495). -/
noncomputable def secondOrderDeloc (E : (ι → Bool) → ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.erase (fun _ : ι ↦ false),
    (walshState b ⬝ᵥ (targetHamiltonian E *ᵥ initialGroundState ι)) ^ 2 /
      (walshEigenvalue (fun _ : ι ↦ false) - walshEigenvalue b)

/-- Indicator bitstring of an unordered pair `{u, v}` (`true` at `u` and `v`, `false` elsewhere). -/
def pairIndicator {V : Type*} [DecidableEq V] (u v : V) : V → Bool :=
  fun w ↦ decide (w = u ∨ w = v)

private lemma pairIndicator_comm {V : Type*} [DecidableEq V] (u v : V) :
    pairIndicator u v = pairIndicator v u := by
  funext w; simp only [pairIndicator, or_comm]

/-- **Appendix A.1 MaxCut matrix element (L495)**: for any `b ≠ 0`,
`⟨E_b | H_1 | ψ_0⟩ = 1 / 2` iff `b` is the indicator of an edge `{u, v} ∈ E(G)`, and `0` otherwise.
(Note: the sign is `+1/2` rather than `-1/2` in L495; squaring yields the identical `1/4`.) -/
theorem walsh_overlap_maxCutEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → Bool} (hb : b ≠ fun _ ↦ false) :
    walshState b ⬝ᵥ (targetHamiltonian (maxCutEnergy G) *ᵥ initialGroundState V) =
      if ∃ u v : V, G.Adj u v ∧ b = pairIndicator u v then (1 / 2 : ℝ) else 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hising : ∀ x : V → Bool, maxCutEnergy G x =
      -(G.edgeFinset.card : ℝ) / 2 +
        (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ walshSign (pairIndicator u v) x,
            fun u v ↦ by
              unfold walshSign pairIndicator
              refine Finset.prod_congr rfl fun w _ ↦ by
                simp only [or_comm]⟩ e := by
    intro x
    rw [maxCutEnergy_eq_ising_sum]
    have hterm : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((1 : ℝ) - (if x u then (-1 : ℝ) else 1) * (if x v then (-1 : ℝ) else 1)) / 2,
          fun u v ↦ by ring⟩ e =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) *
          Sym2.lift ⟨fun u v ↦ walshSign (pairIndicator u v) x,
            fun u v ↦ by
              unfold walshSign pairIndicator
              refine Finset.prod_congr rfl fun w _ ↦ by simp only [or_comm]⟩ e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp he)
        simp only [Sym2.lift_mk]
        have hws : walshSign (pairIndicator u v) x =
            (if x u then (-1 : ℝ) else 1) * (if x v then (-1 : ℝ) else 1) := by
          unfold walshSign pairIndicator
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ u)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase u) _
            (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)]
          have hrest :
              ∏ w ∈ (Finset.univ.erase u).erase v,
                (if decide (w = u ∨ w = v) && x w then (-1 : ℝ) else 1) = 1 :=
            Finset.prod_eq_one fun w hw ↦ by
              have h1 := (mem_erase.mp hw).1
              have h2 := (mem_erase.mp (mem_erase.mp hw).2).1
              simp [h1, h2]
          rw [hrest, mul_one]
          simp [huv]
        rw [hws]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have htarget : ∀ x : V → Bool,
      (targetHamiltonian (maxCutEnergy G) *ᵥ initialGroundState V) x =
        maxCutEnergy G x * initialGroundState V x := fun x ↦ by
    rw [targetHamiltonian_mulVec_apply]
  have hdot_expand :
      walshState b ⬝ᵥ (targetHamiltonian (maxCutEnergy G) *ᵥ initialGroundState V) =
        -(G.edgeFinset.card : ℝ) / 2 * (walshState b ⬝ᵥ walshState (fun _ ↦ false)) +
        (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ walshState b ⬝ᵥ walshState (pairIndicator u v),
            fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ e := by
    simp only [dotProduct, htarget]
    rw [← walshState_false_eq_initialGroundState]
    have hsplit : ∀ x : V → Bool,
        walshState b x * (maxCutEnergy G x * walshState (fun _ ↦ false) x) =
        (-(G.edgeFinset.card : ℝ) / 2) * (walshState b x * walshState (fun _ ↦ false) x) +
        (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ walshState b x * walshState (pairIndicator u v) x,
            fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ e := by
      intro x
      rw [hising x]
      let sgn : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ walshSign (pairIndicator u v) x,
        fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩
      have hconst : ∀ e ∈ G.edgeFinset,
          walshState b x * (sgn e * walshState (fun _ ↦ false) x) =
          Sym2.lift ⟨fun u v ↦ walshState b x * walshState (pairIndicator u v) x,
            fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ e := by
        intro e _
        induction e using Sym2.ind with
        | _ u v =>
          simp only [sgn, Sym2.lift_mk, walshState]
          have h0 : walshSign (fun _ : V ↦ false) x = 1 := by simp [walshSign]
          rw [h0]
          ring
      have hmul_sum :
          walshState b x *
              ((-(G.edgeFinset.card : ℝ) / 2 + (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset, sgn e) *
                walshState (fun _ ↦ false) x) =
            (-(G.edgeFinset.card : ℝ) / 2) * (walshState b x * walshState (fun _ ↦ false) x) +
            (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset,
              walshState b x * (sgn e * walshState (fun _ ↦ false) x) := by
        rw [add_mul, mul_add, mul_assoc (1 / 2 : ℝ), Finset.sum_mul,
          mul_left_comm (walshState b x) (1 / 2 : ℝ), Finset.mul_sum]
        ring
      have hsgn_eq :
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ walshSign (pairIndicator u v) x,
            fun u v ↦ by
              unfold walshSign pairIndicator
              refine Finset.prod_congr rfl fun w _ ↦ by simp only [or_comm]⟩ e) =
          ∑ e ∈ G.edgeFinset, sgn e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => simp only [sgn, Sym2.lift_mk]
      rw [hsgn_eq, hmul_sum, Finset.sum_congr rfl hconst]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp only [Sym2.lift_mk]
  rw [hdot_expand, dotProduct_walshState]
  simp only [hb, ↓reduceIte, mul_zero, zero_add]
  have hsum_ind : ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ walshState b ⬝ᵥ walshState (pairIndicator u v),
        fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ e =
      if ∃ u v : V, G.Adj u v ∧ b = pairIndicator u v then (1 : ℝ) else 0 := by
    by_cases hex : ∃ u v : V, G.Adj u v ∧ b = pairIndicator u v
    · simp only [hex, ↓reduceIte]
      obtain ⟨u₀, v₀, hadj₀, hb_eq⟩ := hex
      have he₀ : s(u₀, v₀) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj₀
      rw [← Finset.add_sum_erase _ _ he₀]
      have hmain : Sym2.lift ⟨fun u v ↦ walshState b ⬝ᵥ walshState (pairIndicator u v),
          fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ s(u₀, v₀) = 1 := by
        simp only [Sym2.lift_mk, dotProduct_walshState, hb_eq, ↓reduceIte]
      have hrest : ∑ e ∈ G.edgeFinset.erase s(u₀, v₀),
          Sym2.lift ⟨fun u v ↦ walshState b ⬝ᵥ walshState (pairIndicator u v),
            fun u v ↦ by dsimp only; rw [pairIndicator_comm]⟩ e = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hne_e : e ≠ s(u₀, v₀) := (mem_erase.mp he).1
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.lift_mk, dotProduct_walshState]
          have hne_b : b ≠ pairIndicator u v := by
            intro h
            apply hne_e
            rw [hb_eq] at h
            have h1 := congrFun h u
            have h2 := congrFun h v
            have h3 := congrFun h u₀
            have h4 := congrFun h v₀
            simp only [pairIndicator, true_or, or_true, decide_true,
              decide_eq_true_eq] at h1 h2 h3 h4
            have hu_uv : u = u₀ ∨ u = v₀ := by simpa [eq_comm] using h1
            have hv_uv : v = u₀ ∨ v = v₀ := by simpa [eq_comm] using h2
            have huv_ne : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp (mem_erase.mp he).2)
            rw [Sym2.eq_iff]
            rcases hu_uv with rfl | rfl <;> rcases hv_uv with rfl | rfl
            · exact (huv_ne rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (huv_ne rfl).elim
          simp [hne_b]
      rw [hmain, hrest, add_zero]
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk, dotProduct_walshState]
        have hne : b ≠ pairIndicator u v := fun h ↦ hex ⟨u, v, mem_edgeFinset.mp he, h⟩
        simp [hne]
  rw [hsum_ind]
  split_ifs <;> ring

/-- **Appendix A.1 main theorem (L495)**: for MaxCut on any finite simple graph `G`:
1. `E_0^(2) = -|E(G)| / 16`.
2. Whenever `0 < |E(G)|`, `|E_0^(2)| / |E_0^(1)| = 1 / 8 < 1`. -/
theorem secondOrderDeloc_maxCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondOrderDeloc (maxCutEnergy G) = -(G.edgeFinset.card : ℝ) / 16 ∧
    (0 < G.edgeFinset.card →
      |secondOrderDeloc (maxCutEnergy G)| / |meanEnergy (maxCutEnergy G)| = 1 / 8 ∧
      |secondOrderDeloc (maxCutEnergy G)| / |meanEnergy (maxCutEnergy G)| < 1) := by
  classical
  have hE2 : secondOrderDeloc (maxCutEnergy G) = -(G.edgeFinset.card : ℝ) / 16 := by
    unfold secondOrderDeloc
    let edgeInd : Sym2 V → (V → Bool) :=
      Sym2.lift ⟨fun u v ↦ pairIndicator u v, fun u v ↦ by funext w; simp [pairIndicator, or_comm]⟩
    have hedgeInd_ne0 : ∀ e ∈ G.edgeFinset, edgeInd e ≠ fun _ ↦ false := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        intro h
        have := congrFun h u
        simp [edgeInd, pairIndicator] at this
    have hedgeInd_wt : ∀ e ∈ G.edgeFinset, hammingWeight (edgeInd e) = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp he)
        unfold hammingWeight
        have hfilt : (Finset.univ.filter fun w : V ↦ edgeInd s(u, v) w = true) = {u, v} := by
          ext w; simp [edgeInd, pairIndicator]
        rw [hfilt, Finset.card_pair huv]
    have hsub : G.edgeFinset.image edgeInd ⊆ Finset.univ.erase (fun _ ↦ false) := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      exact mem_erase.mpr ⟨hedgeInd_ne0 e he, mem_univ _⟩
    have hzero_out : ∀ b ∈ Finset.univ.erase (fun _ ↦ false), b ∉ G.edgeFinset.image edgeInd →
        (walshState b ⬝ᵥ (targetHamiltonian (maxCutEnergy G) *ᵥ initialGroundState V)) ^ 2 /
          (walshEigenvalue (fun _ : V ↦ false) - walshEigenvalue b) = 0 := by
      intro b hb hnot
      rw [walsh_overlap_maxCutEnergy G (mem_erase.mp hb).1]
      have hno : ¬ ∃ u v : V, G.Adj u v ∧ b = pairIndicator u v := by
        rintro ⟨u, v, hadj, rfl⟩
        exact hnot (mem_image.mpr ⟨s(u, v), mem_edgeFinset.mpr hadj, rfl⟩)
      simp [hno]
    rw [← Finset.sum_subset hsub hzero_out]
    have hinj : Set.InjOn edgeInd (G.edgeFinset : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hne1 : u₁ ≠ v₁ := G.ne_of_adj (mem_edgeFinset.mp he₁)
          have h1 := congrFun heq u₁
          have h2 := congrFun heq v₁
          simp only [edgeInd, Sym2.lift_mk, pairIndicator, true_or, or_true, decide_true] at h1 h2
          have h1' : u₁ = u₂ ∨ u₁ = v₂ := decide_eq_true_eq.mp h1.symm
          have h2' : v₁ = u₂ ∨ v₁ = v₂ := decide_eq_true_eq.mp h2.symm
          rw [Sym2.eq_iff]
          rcases h1' with h | h <;> rcases h2' with h' | h'
          · exact (hne1 (h.trans h'.symm)).elim
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
          · exact (hne1 (h.trans h'.symm)).elim
    rw [Finset.sum_image hinj]
    have hterm : ∀ e ∈ G.edgeFinset,
        (walshState (edgeInd e) ⬝ᵥ
            (targetHamiltonian (maxCutEnergy G) *ᵥ initialGroundState V)) ^ 2 /
          (walshEigenvalue (fun _ : V ↦ false) - walshEigenvalue (edgeInd e)) = -(1 / 16 : ℝ) := by
      intro e he
      rw [walsh_overlap_maxCutEnergy G (hedgeInd_ne0 e he)]
      have hex : ∃ u v : V, G.Adj u v ∧ edgeInd e = pairIndicator u v := by
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, v, mem_edgeFinset.mp he, rfl⟩
      simp only [hex, ↓reduceIte]
      have hwt0 : hammingWeight (fun _ : V ↦ false) = 0 := by simp [hammingWeight]
      rw [walshEigenvalue_eq, walshEigenvalue_eq, hwt0, hedgeInd_wt e he]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hE2, fun hE ↦ ?_⟩
  rw [hE2, meanEnergy_maxCutEnergy]
  have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE
  have h1 : |-(G.edgeFinset.card : ℝ) / 16| = (G.edgeFinset.card : ℝ) / 16 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have h2 : |-(G.edgeFinset.card : ℝ) / 2| = (G.edgeFinset.card : ℝ) / 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  rw [h1, h2]
  have hrat : ((G.edgeFinset.card : ℝ) / 16) / ((G.edgeFinset.card : ℝ) / 2) = 1 / 8 := by
    field_simp [hE_pos.ne']
    ring
  exact ⟨hrat, by linarith⟩

end DelocalizedSecondOrder

/-! ### Appendix A.2: Ground State Second-Order Perturbative Expansion -/

section GroundSecondOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-order perturbative correction `E_gs^(2)` to the target ground state `|x_gs⟩`
(Appendix A.2, L498). -/
noncomputable def secondOrderGround (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.erase x_gs,
    (basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ basisVec x_gs)) ^ 2 / (E x_gs - E x)

/-- Exact matrix element `⟨x | H_0 | x_gs⟩ = -1` iff `x` and `x_gs` differ at one bit, else `0`. -/
theorem basisVec_dot_initialHamiltonian_basisVec (x y : ι → Bool)
    [Decidable ((indexedHypercubeGraph ι).Adj x y)] :
    basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ basisVec y) =
      if (indexedHypercubeGraph ι).Adj x y then (-1 : ℝ) else 0 := by
  classical
  have h1 : basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ basisVec y) =
      (initialHamiltonian ι *ᵥ basisVec y) x := by
    simp [dotProduct, basisVec_apply]
  rw [h1, initialHamiltonian_mulVec_apply]
  by_cases hadj : (indexedHypercubeGraph ι).Adj x y
  · simp only [hadj, ↓reduceIte]
    rw [indexedHypercubeGraph_adj_iff_exists_update_not] at hadj
    obtain ⟨j₀, hj₀⟩ := hadj
    rw [← Finset.add_sum_erase _ _ (mem_univ j₀)]
    have hself : basisVec y (Function.update x j₀ (!x j₀)) = 1 := by
      simp [basisVec_apply, hj₀]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, basisVec y (Function.update x j (!x j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : Function.update x j (!x j) ≠ y := by
        intro heq
        have hc := congrFun (heq.trans hj₀) j
        rw [Function.update_self, Function.update_of_ne (mem_erase.mp hj).1] at hc
        exact Bool.not_ne_self _ hc
      simp [basisVec_apply, hne]
    rw [hself, hrest, add_zero]
  · simp only [hadj, ↓reduceIte]
    have h0 : ∑ j : ι, basisVec y (Function.update x j (!x j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Function.update x j (!x j) ≠ y := fun heq ↦
        hadj (indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, heq.symm⟩)
      simp [basisVec_apply, hne]
    rw [h0, neg_zero]

/-- **Appendix A.2 (L499) neighbor-sum formula**:
`E_gs^(2) = ∑_{x ~_{H_0} x_gs} 1 / (E_gs - E_x)`. -/
theorem secondOrderGround_eq_sum_neighbors (E : (ι → Bool) → ℝ) (x_gs : ι → Bool)
    [Fintype ((indexedHypercubeGraph ι).neighborSet x_gs)] :
    secondOrderGround E x_gs =
      ∑ x ∈ (indexedHypercubeGraph ι).neighborFinset x_gs, 1 / (E x_gs - E x) := by
  classical
  unfold secondOrderGround
  have hsub : (indexedHypercubeGraph ι).neighborFinset x_gs ⊆ Finset.univ.erase x_gs := by
    intro x hx
    rw [mem_neighborFinset] at hx
    exact mem_erase.mpr ⟨((indexedHypercubeGraph ι).ne_of_adj hx).symm, mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadj : (indexedHypercubeGraph ι).Adj x x_gs := ((mem_neighborFinset _ _ _).mp hx).symm
    rw [basisVec_dot_initialHamiltonian_basisVec]
    simp only [hadj, ↓reduceIte]
    ring
  · intro x _ hnot
    have hnadj : ¬ (indexedHypercubeGraph ι).Adj x x_gs := fun h ↦
      hnot ((mem_neighborFinset _ _ _).mpr h.symm)
    rw [basisVec_dot_initialHamiltonian_basisVec]
    simp only [hnadj, ↓reduceIte]
    norm_num

/-- **Appendix A.2 main theorem for `d`-regular bipartite MaxCut (L500)**:
For any finite `d`-regular bipartite graph `G` (`d ≥ 1`, `Nonempty V`) and ground state `x_gs`
(`uncutCard G x_gs = 0`):
1. `E_gs^(2) = -n / d`.
2. `E_gs^(0) = -d * n / 2` (so `|E_gs^(0)| = d * n / 2`).
3. `|E_gs^(2)| / |E_gs^(0)| = 2 / d²` (`< 1` for `d ≥ 2`, and `= 1 / 8` for `d = 4`). -/
theorem secondOrderGround_regular_bipartite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {x_gs : V → Bool} (hgs : uncutCard G x_gs = 0) :
    secondOrderGround (maxCutEnergy G) x_gs = -(Fintype.card V : ℝ) / (d : ℝ) ∧
    maxCutEnergy G x_gs = -(d : ℝ) * (Fintype.card V : ℝ) / 2 ∧
    |secondOrderGround (maxCutEnergy G) x_gs| / |maxCutEnergy G x_gs| = 2 / (d : ℝ) ^ 2 ∧
    (2 ≤ d → |secondOrderGround (maxCutEnergy G) x_gs| / |maxCutEnergy G x_gs| < 1) ∧
    (d = 4 → |secondOrderGround (maxCutEnergy G) x_gs| / |maxCutEnergy G x_gs| = 1 / 8) := by
  classical
  have h2E : 2 * G.edgeFinset.card = d * Fintype.card V := two_mul_card_edges_of_regular hreg
  have hE0 : maxCutEnergy G x_gs = -(d : ℝ) * (Fintype.card V : ℝ) / 2 := by
    rw [maxCutEnergy_eq_uncut, hgs, Nat.cast_zero, add_zero]
    have h2E_R : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast h2E
    linarith
  have hE2 : secondOrderGround (maxCutEnergy G) x_gs = -(Fintype.card V : ℝ) / (d : ℝ) := by
    rw [secondOrderGround_eq_sum_neighbors]
    have hterm : ∀ x ∈ (indexedHypercubeGraph V).neighborFinset x_gs,
        1 / (maxCutEnergy G x_gs - maxCutEnergy G x) = -(1 / (d : ℝ)) := by
      intro x hx
      have hadj : (indexedHypercubeGraph V).Adj x_gs x := (mem_neighborFinset _ _ _).mp hx
      obtain ⟨v, hv⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp hadj
      have hu0 : uncutDeg G x_gs v = 0 := by
        rw [uncutDeg_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_uncutNeighbors_iff] at hw
        exact (uncutCard_eq_zero_iff G x_gs).mp hgs v w hw.1 hw.2.symm
      have hc0 : cutDeg G x_gs v = d := by
        have := uncutDeg_add_cutDeg G x_gs v
        have hd_v := hreg v
        omega
      have hx_uncut : uncutCard G x = d := by
        rw [hv]
        have := uncutCard_update_not G x_gs v
        omega
      rw [maxCutEnergy_eq_uncut, maxCutEnergy_eq_uncut, hgs, hx_uncut]
      simp only [Nat.cast_zero, add_zero]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_neighborFinset_eq_degree,
      degree_indexedHypercubeGraph, nsmul_eq_mul]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrat : |secondOrderGround (maxCutEnergy G) x_gs| / |maxCutEnergy G x_gs| =
      2 / (d : ℝ) ^ 2 := by
    rw [hE2, hE0]
    have ha1 : |-(Fintype.card V : ℝ) / (d : ℝ)| = (Fintype.card V : ℝ) / (d : ℝ) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have ha2 : |-(d : ℝ) * (Fintype.card V : ℝ) / 2| = (d : ℝ) * (Fintype.card V : ℝ) / 2 := by
      rw [neg_mul, neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [ha1, ha2]
    field_simp [hd_pos.ne', hn_pos.ne']
  refine ⟨hE2, hE0, hrat, fun hd2 ↦ ?_, fun hd4 ↦ ?_⟩
  · rw [hrat, div_lt_one (by positivity)]
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    nlinarith
  · rw [hrat, hd4]; norm_num

end GroundSecondOrder

/-! ### Appendix A.3: Conductance Identity, Counterexample to L504, and Repaired Bound -/

section LocalMinimaSecondOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of hypercube boundary edges `|∂G_loc|` leaving `locSet E E_fs` (Appendix A.3, L503). -/
noncomputable def locBoundaryCard (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℕ := by
  classical
  exact ∑ y : locSet E E_fs,
    ((indexedHypercubeGraph ι).neighborFinset y.1 |>.filter fun x ↦ x ∉ locSet E E_fs).card

/-- Conductance `φ(loc) = |∂G_loc| / |V(G_loc)|` of the local-minima subgraph (Appendix A.3, L503).
-/
noncomputable def conductanceLoc (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℝ :=
  (locBoundaryCard E E_fs : ℝ) / (Nat.card (locSet E E_fs) : ℝ)

/-- **Appendix A.3 exact conductance identity (L504)**:
`d_avg(loc) = n - φ(loc)` and hence `n - φ(loc) ≤ λ₀(loc)`. -/
theorem locAvgDegree_eq_card_sub_conductanceLoc {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    (hne : (locSet E E_fs).Nonempty) :
    locAvgDegree E E_fs = (Fintype.card ι : ℝ) - conductanceLoc E E_fs ∧
    (Fintype.card ι : ℝ) - conductanceLoc E E_fs ≤ lambdaLoc E E_fs := by
  classical
  have : Nonempty (locSet E E_fs) := hne.to_subtype
  have hpart : ∀ y : locSet E E_fs,
      (locGraph E E_fs).degree y +
        ((indexedHypercubeGraph ι).neighborFinset y.1 |>.filter fun x ↦ x ∉ locSet E E_fs).card =
        Fintype.card ι := by
    intro y
    have hin : (locGraph E E_fs).degree y =
        ((indexedHypercubeGraph ι).neighborFinset y.1 |>.filter
          fun x ↦ x ∈ locSet E E_fs).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
      · intro z hz
        rw [mem_neighborFinset, locGraph_adj] at hz
        exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz, z.2⟩
      · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
      · intro x hx
        rw [mem_filter, mem_neighborFinset] at hx
        exact ⟨⟨x, hx.2⟩, (mem_neighborFinset _ _ _).mpr (by rw [locGraph_adj]; exact hx.1), rfl⟩
    rw [hin]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((indexedHypercubeGraph ι).neighborFinset y.1) (fun x ↦ x ∈ locSet E E_fs) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      degree_indexedHypercubeGraph] at hsplit
    exact hsplit
  have hsum : (∑ y : locSet E E_fs, (locGraph E E_fs).degree y) + locBoundaryCard E E_fs =
      Fintype.card (locSet E E_fs) * Fintype.card ι := by
    unfold locBoundaryCard
    rw [← Finset.sum_add_distrib]
    simp_rw [hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsumR : (∑ y : locSet E E_fs, ((locGraph E E_fs).degree y : ℝ)) +
      (locBoundaryCard E E_fs : ℝ) =
      (Fintype.card (locSet E E_fs) : ℝ) * (Fintype.card ι : ℝ) := by
    have hcast : (((∑ y : locSet E E_fs, (locGraph E E_fs).degree y) +
        locBoundaryCard E E_fs : ℕ) : ℝ) =
        ((Fintype.card (locSet E E_fs) * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hsum
    simpa [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hcast
  have hcard_pos : (0 : ℝ) < (Fintype.card (locSet E E_fs) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hid : locAvgDegree E E_fs = (Fintype.card ι : ℝ) - conductanceLoc E E_fs := by
    rw [locAvgDegree_eq_sum_degree_div, conductanceLoc, Nat.card_eq_fintype_card]
    field_simp [hcard_pos.ne']
    linarith
  refine ⟨hid, ?_⟩
  rw [← hid]
  exact (locAvgDegree_le_lambdaLoc_le_locMaxDegree hne).1

/-- Second-order perturbative correction `E_fs^(2)` for a state `ψ` in the first excited subspace
(Appendix A.3, L503). -/
noncomputable def secondOrderLoc (E : (ι → Bool) → ℝ) (E_fs : ℝ) (ψ : (ι → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter fun x : ι → Bool ↦ x ∉ locSet E E_fs,
    (basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ)) ^ 2 / (E_fs - E x)

/-- **Formalization Note 3 (Sharp Repaired Bound for Appendix A.3, L503–L504)**:
If `ψ` is supported on `locSet E E_fs` with uniform amplitude `|ψ y| = 1 / √|locSet|` (e.g., the
principal eigenvector of any regular `G_loc`), `δ > 0` satisfies `∀ x ∉ locSet, δ ≤ |E_fs - E x|`,
and every outside state `x ∉ locSet` has at most `M` hypercube neighbors in `locSet` (always true
for `M = Fintype.card ι`), then
`|E_fs^(2)| ≤ M · φ(loc) / δ`.
In particular, when `M ≤ 1`, this recovers L504's bound `φ(loc) / δ`. -/
theorem abs_secondOrderLoc_le_maxNeighbor_mul_conductance {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    {ψ : (ι → Bool) → ℝ} {δ : ℝ} {M : ℕ}
    (hne : (locSet E E_fs).Nonempty)
    (hsupp : ∀ x : ι → Bool, x ∉ locSet E E_fs → ψ x = 0)
    (hamp : ∀ y : ι → Bool, y ∈ locSet E E_fs →
      (ψ y) ^ 2 ≤ 1 / (Nat.card (locSet E E_fs) : ℝ))
    (hδ : 0 < δ)
    (hgap : ∀ x : ι → Bool, x ∉ locSet E E_fs → δ ≤ |E_fs - E x|)
    (hM : ∀ x : ι → Bool, x ∉ locSet E E_fs →
      Nat.card {y : ι → Bool // (indexedHypercubeGraph ι).Adj x y ∧ y ∈ locSet E E_fs} ≤ M) :
    |secondOrderLoc E E_fs ψ| ≤ (M : ℝ) * conductanceLoc E E_fs / δ := by
  classical
  have : Nonempty (locSet E E_fs) := hne.to_subtype
  have hcard_pos : (0 : ℝ) < (Nat.card (locSet E E_fs) : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: express `⟨x | H_0 | ψ⟩` as `- ∑_{y ∈ N_loc(x)} ψ y`
  have hmat : ∀ x : ι → Bool,
      basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ) =
        - ∑ y ∈ (indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs,
          ψ y := by
    intro x
    have h1 : basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ) = (initialHamiltonian ι *ᵥ ψ) x := by
      simp [dotProduct, basisVec_apply]
    rw [h1, initialHamiltonian_mulVec_apply, neg_inj]
    have hnb_bij : ∑ j : ι, ψ (Function.update x j (!x j)) =
        ∑ y ∈ (indexedHypercubeGraph ι).neighborFinset x, ψ y := by
      refine Finset.sum_bij (fun j _ ↦ Function.update x j (!x j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j _
        exact (mem_neighborFinset _ _ _).mpr
          (indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩)
      · intro j₁ _ j₂ _ heq
        by_contra hne_j
        have hc := congrFun heq j₁
        rw [Function.update_self, Function.update_of_ne hne_j] at hc
        exact Bool.not_ne_self _ hc
      · intro y hy
        obtain ⟨j, hj⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp
          ((mem_neighborFinset _ _ _).mp hy)
        exact ⟨j, mem_univ j, hj.symm⟩
    rw [hnb_bij]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
    have hnot_loc : y ∉ locSet E E_fs := fun h ↦ hnot (mem_filter.mpr ⟨hy, h⟩)
    exact hsupp y hnot_loc
  -- Step 2: Cauchy–Schwarz on each term
  have hterm_le : ∀ x : ι → Bool, x ∉ locSet E E_fs →
      |(basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ)) ^ 2 / (E_fs - E x)| ≤
        ((M : ℝ) / (Nat.card (locSet E E_fs) : ℝ) / δ) *
          (((indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs).card :
            ℝ) := by
    intro x hx
    set S := (indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs
    rw [hmat x, neg_sq, abs_div, abs_of_nonneg (sq_nonneg _)]
    have hcs : (∑ y ∈ S, ψ y) ^ 2 ≤ (S.card : ℝ) * ∑ y ∈ S, (ψ y) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ y ∈ S, ∑ z ∈ S, (ψ y - ψ z) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ y ∈ S, ∑ z ∈ S, (ψ y - ψ z) ^ 2 =
          2 * ((S.card : ℝ) * (∑ y ∈ S, (ψ y) ^ 2) - (∑ y ∈ S, ψ y) ^ 2) := by
        have h1 : ∀ y ∈ S, ∑ z ∈ S, (ψ y - ψ z) ^ 2 =
            (S.card : ℝ) * (ψ y) ^ 2 - 2 * ψ y * (∑ z ∈ S, ψ z) + ∑ z ∈ S, (ψ z) ^ 2 := by
          intro y _
          have hsub : ∀ z ∈ S, (ψ y - ψ z) ^ 2 = (ψ y) ^ 2 - 2 * ψ y * ψ z + (ψ z) ^ 2 :=
            fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    have hsum_sq : ∑ y ∈ S, (ψ y) ^ 2 ≤ (S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ)) := by
      calc
        ∑ y ∈ S, (ψ y) ^ 2 ≤ ∑ _y ∈ S, (1 / (Nat.card (locSet E E_fs) : ℝ)) :=
          Finset.sum_le_sum fun y hy ↦ hamp y (mem_filter.mp hy).2
        _ = (S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hS_nat : S.card =
        Nat.card {y : ι → Bool // (indexedHypercubeGraph ι).Adj x y ∧ y ∈ locSet E E_fs} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext y; simp [S, mem_neighborFinset]
    have hS_le : (S.card : ℝ) ≤ (M : ℝ) := by
      rw [hS_nat]; exact_mod_cast hM x hx
    have hnum : (∑ y ∈ S, ψ y) ^ 2 ≤
        (M : ℝ) * ((S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ))) := by
      have h1 : (S.card : ℝ) * ∑ y ∈ S, (ψ y) ^ 2 ≤
          (S.card : ℝ) * ((S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      have h2 : (S.card : ℝ) * ((S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ))) ≤
          (M : ℝ) * ((S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ))) :=
        mul_le_mul_of_nonneg_right hS_le (by positivity)
      exact hcs.trans (h1.trans h2)
    calc
      (∑ y ∈ S, ψ y) ^ 2 / |E_fs - E x|
          ≤ (∑ y ∈ S, ψ y) ^ 2 / δ :=
        div_le_div_of_nonneg_left (sq_nonneg _) hδ (hgap x hx)
      _ ≤ ((M : ℝ) * ((S.card : ℝ) * (1 / (Nat.card (locSet E E_fs) : ℝ)))) / δ :=
        div_le_div_of_nonneg_right hnum hδ.le
      _ = ((M : ℝ) / (Nat.card (locSet E E_fs) : ℝ) / δ) * (S.card : ℝ) := by ring
  -- Step 3: double counting `∑_{x ∉ locSet} |N_loc(x)| = locBoundaryCard`
  have hdouble :
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x ∉ locSet E E_fs),
        ((indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs).card =
      locBoundaryCard E E_fs := by
    unfold locBoundaryCard
    simp_rw [Finset.card_filter]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x ∉ locSet E E_fs),
          ∑ y ∈ (indexedHypercubeGraph ι).neighborFinset x, (if y ∈ locSet E E_fs then 1 else 0) =
        ∑ x : ι → Bool, ∑ y : ι → Bool,
          if x ∉ locSet E E_fs ∧ y ∈ locSet E E_fs ∧ (indexedHypercubeGraph ι).Adj x y then 1
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ locSet E E_fs
      · simp only [hx, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hx, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext y; simp [mem_neighborFinset, and_comm]
    have h2 :
        ∑ y : locSet E E_fs,
          ∑ x ∈ (indexedHypercubeGraph ι).neighborFinset y.1, (if x ∉ locSet E E_fs then 1 else 0) =
        ∑ y : ι → Bool, ∑ x : ι → Bool,
          if x ∉ locSet E E_fs ∧ y ∈ locSet E E_fs ∧ (indexedHypercubeGraph ι).Adj x y then 1
          else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun y : ι → Bool ↦ y ∈ locSet E E_fs)
        (fun y ↦ by simp)
        (fun y ↦ ∑ x ∈ (indexedHypercubeGraph ι).neighborFinset y,
          if x ∉ locSet E E_fs then 1 else 0)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ locSet E E_fs
      · simp only [hy, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp [mem_neighborFinset, adj_comm, and_comm]
      · simp only [hy, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [h1, h2, Finset.sum_comm]
  unfold secondOrderLoc
  calc
    |∑ x ∈ Finset.univ.filter fun x : ι → Bool ↦ x ∉ locSet E E_fs,
        (basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ)) ^ 2 / (E_fs - E x)|
        ≤ ∑ x ∈ Finset.univ.filter fun x : ι → Bool ↦ x ∉ locSet E E_fs,
            |(basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ ψ)) ^ 2 / (E_fs - E x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.univ.filter fun x : ι → Bool ↦ x ∉ locSet E E_fs,
          ((M : ℝ) / (Nat.card (locSet E E_fs) : ℝ) / δ) *
            (((indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs).card :
              ℝ) :=
      Finset.sum_le_sum fun x hx ↦ hterm_le x (mem_filter.mp hx).2
    _ = ((M : ℝ) / (Nat.card (locSet E E_fs) : ℝ) / δ) *
          (∑ x ∈ Finset.univ.filter fun x : ι → Bool ↦ x ∉ locSet E E_fs,
            (((indexedHypercubeGraph ι).neighborFinset x |>.filter fun y ↦ y ∈ locSet E E_fs).card :
              ℝ)) := (Finset.mul_sum _ _ _).symm
    _ = ((M : ℝ) / (Nat.card (locSet E E_fs) : ℝ) / δ) * (locBoundaryCard E E_fs : ℝ) := by
      rw [← Nat.cast_sum, hdouble]
    _ = (M : ℝ) * conductanceLoc E E_fs / δ := by
      rw [conductanceLoc]; ring

/-- Specialization of `abs_secondOrderLoc_le_maxNeighbor_mul_conductance` to `M = 1`, recovering
Appendix A.3's stated bound `|E_fs^(2)| ≤ φ(loc) / δ` whenever every outside state `x ∉ locSet`
has at most one hypercube neighbor in `locSet`. -/
theorem abs_secondOrderLoc_le_conductance_of_maxNeighbor_le_one {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    {ψ : (ι → Bool) → ℝ} {δ : ℝ}
    (hne : (locSet E E_fs).Nonempty)
    (hsupp : ∀ x : ι → Bool, x ∉ locSet E E_fs → ψ x = 0)
    (hamp : ∀ y : ι → Bool, y ∈ locSet E E_fs →
      (ψ y) ^ 2 ≤ 1 / (Nat.card (locSet E E_fs) : ℝ))
    (hδ : 0 < δ)
    (hgap : ∀ x : ι → Bool, x ∉ locSet E E_fs → δ ≤ |E_fs - E x|)
    (hM1 : ∀ x : ι → Bool, x ∉ locSet E E_fs →
      Nat.card {y : ι → Bool // (indexedHypercubeGraph ι).Adj x y ∧ y ∈ locSet E E_fs} ≤ 1) :
    |secondOrderLoc E E_fs ψ| ≤ conductanceLoc E E_fs / δ := by
  simpa using abs_secondOrderLoc_le_maxNeighbor_mul_conductance hne hsupp hamp hδ hgap hM1

/-- Concrete `3`-qubit cost function on `Q_3` witnessing the counterexample to Appendix A.3
(L503–L504): `E(000) = 0`, `E = 1` on the `6`-cycle `C_6` (`2`-regular `G_loc`), and `E(111) = 100`.
-/
def appendixA3CounterexampleEnergy : (Fin 3 → Bool) → ℝ :=
  fun x ↦
    if x = fun _ ↦ false then 0
    else if x = fun _ ↦ true then 100
    else 1

/-- Uniform principal eigenvector `|FS, 0⟩` on `C_6 ⊂ Q_3` (`1 / √6` on `locSet`, `0` outside). -/
noncomputable def appendixA3UniformState : (Fin 3 → Bool) → ℝ :=
  fun x ↦ if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then 0 else 1 / Real.sqrt 6

/-- **Formalization Note 3 (Counterexample to Appendix A.3, L503–L504)**:
On `Q_3` with `E = appendixA3CounterexampleEnergy` and `E_fs = 1`:
1. `G_loc` is the `2`-regular `6`-cycle `C_6`, `|∂G_loc| = 6`, `φ(loc) = 1`, and
   `appendixA3UniformState` is a unit principal eigenvector of `G_loc` with uniform amplitude
   `1 / √6`.
2. `min_{x ∉ locSet} |E_fs - E_x| = 1` (`|1 - 0| = 1`, `|1 - 100| = 99`).
3. Yet `secondOrderLoc = 49 / 33`, so `|E_fs^(2)| = 49 / 33 > 1 = φ(loc) / 1` (violating L504,
   while satisfying our repaired bound `≤ 3 · 1 / 1 = 3`). -/
theorem counterexample_secondOrderLoc_bound :
    let E := appendixA3CounterexampleEnergy
    let ψ := appendixA3UniformState
    Nat.card (locSet E 1) = 6 ∧
    conductanceLoc E 1 = 1 ∧
    ψ ⬝ᵥ ψ = 1 ∧
    (∀ x : Fin 3 → Bool, x ∉ locSet E 1 → (1 : ℝ) ≤ |1 - E x|) ∧
    secondOrderLoc E 1 ψ = 49 / 33 ∧
    conductanceLoc E 1 / 1 < |secondOrderLoc E 1 ψ| := by
  classical
  let E := appendixA3CounterexampleEnergy
  let ψ := appendixA3UniformState
  have hne01 : (fun _ : Fin 3 ↦ true) ≠ (fun _ ↦ false) := by decide
  have hloc_iff : ∀ x : Fin 3 → Bool,
      x ∈ locSet E 1 ↔ x ≠ (fun _ ↦ false) ∧ x ≠ (fun _ ↦ true) := by
    intro x
    rw [mem_locSet_iff]
    dsimp only [E, appendixA3CounterexampleEnergy]
    by_cases h0 : x = fun _ ↦ false
    · simp [h0]
    · by_cases h1 : x = fun _ ↦ true
      · simp only [h1, hne01, ↓reduceIte]
        constructor
        · intro h100; norm_num at h100
        · rintro ⟨_, hc⟩; exact (hc rfl).elim
      · simp [h0, h1]
  have hout_eq : (Finset.univ.filter fun x : Fin 3 → Bool ↦ x ∉ locSet E 1) =
      {(fun _ ↦ false), (fun _ ↦ true)} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hloc_iff, mem_insert, mem_singleton]
    tauto
  have hcard_loc : Nat.card (locSet E 1) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : Fin 3 → Bool ↦ x ∈ locSet E 1) =
        Finset.univ \ ({(fun _ : Fin 3 ↦ false), (fun _ : Fin 3 ↦ true)} :
          Finset (Fin 3 → Bool)) := by
      ext x; simp [hloc_iff]
    rw [hfilt]
    decide
  have hunit : ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct]
    have hsplit : ∑ x : Fin 3 → Bool, ψ x * ψ x =
        (∑ x ∈ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)), ψ x * ψ x) +
        (∑ x ∈ Finset.univ \
            ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)), ψ x * ψ x) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    rw [hsplit]
    have h1 : ∑ x ∈ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)), ψ x * ψ x = 0 := by
      rw [Finset.sum_pair hne01.symm]
      simp [ψ, appendixA3UniformState]
    have h2 : ∑ x ∈ Finset.univ \
        ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)), ψ x * ψ x = 1 := by
      have hterm : ∀ x ∈ Finset.univ \ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)),
          ψ x * ψ x = (1 / 6 : ℝ) := by
        intro x hx
        simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hx
        simp only [ψ, appendixA3UniformState, hx.1, hx.2, or_self, ↓reduceIte]
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
      have hcard6 : (Finset.univ \ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool))).card
          = 6 := by decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard6]
      norm_num
    linarith
  have hcond : conductanceLoc E 1 = 1 := by
    rw [conductanceLoc, hcard_loc]
    have hbd : locBoundaryCard E 1 = 6 := by
      unfold locBoundaryCard
      have hsub_eq :
          ∑ y : locSet E 1,
            ((indexedHypercubeGraph (Fin 3)).neighborFinset y.1 |>.filter
              fun x ↦ x ∉ locSet E 1).card =
          ∑ y ∈ Finset.univ \ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)),
            ((indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
              fun x ↦ x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)).card := by
        rw [← Finset.sum_subtype
          (Finset.univ \ ({(fun _ : Fin 3 ↦ false), (fun _ : Fin 3 ↦ true)} :
            Finset (Fin 3 → Bool)))
          (fun y ↦ by simp [hloc_iff])
          (fun y ↦ ((indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            fun x ↦ x ∉ locSet E 1).card)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1; ext x; simp [hloc_iff]; tauto
      rw [hsub_eq]
      have hone : ∀ y ∈ Finset.univ \ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)),
          ((indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            fun x ↦ x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)).card = 1 := by
        intro y hy
        have hdec : ∀ u : Fin 3 → Bool,
            (u ≠ (fun _ ↦ false) ∧ u ≠ (fun _ ↦ true)) →
            (Finset.univ.filter fun j : Fin 3 ↦
              Function.update u j (!u j) = (fun _ ↦ false) ∨
              Function.update u j (!u j) = (fun _ ↦ true)).card = 1 := by decide
        have hbij : ((indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            fun x ↦ x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)).card =
            (Finset.univ.filter fun j : Fin 3 ↦
              Function.update y j (!y j) = (fun _ ↦ false) ∨
              Function.update y j (!y j) = (fun _ ↦ true)).card := by
          symm
          refine Finset.card_bij (fun j _ ↦ Function.update y j (!y j)) ?_ ?_ ?_
          · intro j hj
            rw [mem_filter] at hj ⊢
            exact ⟨(mem_neighborFinset _ _ _).mpr
              (indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩), hj.2⟩
          · intro j₁ _ j₂ _ heq
            by_contra hne_j
            have hc := congrFun heq j₁
            rw [Function.update_self, Function.update_of_ne hne_j] at hc
            exact Bool.not_ne_self _ hc
          · intro x hx
            rw [mem_filter, mem_neighborFinset] at hx
            obtain ⟨j, hj⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp hx.1
            exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj ▸ hx.2⟩, hj.symm⟩
        rw [hbij]
        simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hy
        exact hdec y hy
      have hcard6 : (Finset.univ \ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool))).card
          = 6 := by decide
      rw [Finset.sum_congr rfl hone, Finset.sum_const, hcard6, smul_eq_mul, mul_one]
    rw [hbd]; norm_num
  have hgap : ∀ x : Fin 3 → Bool, x ∉ locSet E 1 → (1 : ℝ) ≤ |1 - E x| := by
    intro x hx
    have hmem : x ∈ ({(fun _ ↦ false), (fun _ ↦ true)} : Finset (Fin 3 → Bool)) := by
      rw [← hout_eq]; exact mem_filter.mpr ⟨mem_univ _, hx⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp [E, appendixA3CounterexampleEnergy]
    · simp only [E, appendixA3CounterexampleEnergy, hne01, ↓reduceIte]
      norm_num
  have hE2_val : secondOrderLoc E 1 ψ = 49 / 33 := by
    unfold secondOrderLoc
    rw [hout_eq, Finset.sum_pair hne01.symm]
    have hdot0 : basisVec (fun _ : Fin 3 ↦ false) ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) =
        -(3 / Real.sqrt 6) := by
      have h1 : basisVec (fun _ : Fin 3 ↦ false) ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) =
          (initialHamiltonian (Fin 3) *ᵥ ψ) (fun _ ↦ false) := by
        simp [dotProduct, basisVec_apply]
      rw [h1, initialHamiltonian_mulVec_apply]
      have hterm : ∀ j : Fin 3, ψ (Function.update (fun _ : Fin 3 ↦ false) j (!false)) =
          1 / Real.sqrt 6 := by
        intro j
        have hne_f : Function.update (fun _ : Fin 3 ↦ false) j true ≠ fun _ ↦ false := by
          intro h; have := congrFun h j; simp at this
        have hne_t : Function.update (fun _ : Fin 3 ↦ false) j true ≠ fun _ ↦ true := by
          intro h
          have hj : ∃ k : Fin 3, k ≠ j := by fin_cases j <;> decide
          obtain ⟨k, hk⟩ := hj
          have := congrFun h k
          simp [Function.update_of_ne hk] at this
        simp [ψ, appendixA3UniformState, hne_f, hne_t]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hdot1 : basisVec (fun _ : Fin 3 ↦ true) ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) =
        -(3 / Real.sqrt 6) := by
      have h1 : basisVec (fun _ : Fin 3 ↦ true) ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) =
          (initialHamiltonian (Fin 3) *ᵥ ψ) (fun _ ↦ true) := by
        simp [dotProduct, basisVec_apply]
      rw [h1, initialHamiltonian_mulVec_apply]
      have hterm : ∀ j : Fin 3, ψ (Function.update (fun _ : Fin 3 ↦ true) j (!true)) =
          1 / Real.sqrt 6 := by
        intro j
        have hne_t : Function.update (fun _ : Fin 3 ↦ true) j false ≠ fun _ ↦ true := by
          intro h; have := congrFun h j; simp at this
        have hne_f : Function.update (fun _ : Fin 3 ↦ true) j false ≠ fun _ ↦ false := by
          intro h
          have hj : ∃ k : Fin 3, k ≠ j := by fin_cases j <;> decide
          obtain ⟨k, hk⟩ := hj
          have := congrFun h k
          simp [Function.update_of_ne hk] at this
        simp [ψ, appendixA3UniformState, hne_f, hne_t]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hE0 : E (fun _ : Fin 3 ↦ false) = 0 := by simp [E, appendixA3CounterexampleEnergy]
    have hE1 : E (fun _ : Fin 3 ↦ true) = 100 := by
      simp [E, appendixA3CounterexampleEnergy, hne01]
    rw [hdot0, hdot1, hE0, hE1, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hcard_loc, hcond, hunit, hgap, hE2_val, ?_⟩
  rw [hcond, hE2_val]
  norm_num

/-- **Formalization Note 3 (Standing hypotheses of the `Q_3` / `C_6` counterexample)**:
The counterexample `(appendixA3CounterexampleEnergy, appendixA3UniformState)` satisfies every
standing assumption of Section 3 and Appendix A.3 (L503–L504):
1. `IsUniqueGroundAndFirstExcited E (fun _ ↦ false) 1` (unique ground state `000`, degenerate
   first excited space at `E_fs = 1`).
2. `G_loc` is `2`-regular (`C_6`), so `λ₀(G_loc) = 2`.
3. `ψ` is supported on `locSet` with uniform amplitude `(ψ y)² = 1 / 6 = 1 / |V(G_loc)|`,
   satisfies `H_1 ψ = 1 • ψ` and `⟨ψ | H_0 | ψ⟩ = -λ₀(G_loc) = -2`.
4. `|1 - E 000| = 1`, so `δ = 1` is the exact minimum `min_{x ∉ locSet} |E_fs - E x|`.
5. The repaired bound holds with `M = 3`: `|E_fs^(2)| ≤ 3 · φ(loc) / 1`. -/
theorem counterexample_secondOrderLoc_standing_hypotheses :
    let E := appendixA3CounterexampleEnergy
    let ψ := appendixA3UniformState
    IsUniqueGroundAndFirstExcited E (fun _ ↦ false) 1 ∧
    (∀ [Fintype (locSet E 1)] [DecidableRel (locGraph E 1).Adj] (y : locSet E 1),
      (locGraph E 1).degree y = 2) ∧
    (∀ x : Fin 3 → Bool, x ∉ locSet E 1 → ψ x = 0) ∧
    (∀ y : Fin 3 → Bool, y ∈ locSet E 1 → (ψ y) ^ 2 = 1 / 6) ∧
    targetHamiltonian E *ᵥ ψ = (1 : ℝ) • ψ ∧
    lambdaLoc E 1 = 2 ∧
    ψ ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) = -lambdaLoc E 1 ∧
    |1 - E (fun _ ↦ false)| = 1 ∧
    |secondOrderLoc E 1 ψ| ≤ (3 : ℝ) * conductanceLoc E 1 / 1 := by
  classical
  let E := appendixA3CounterexampleEnergy
  let ψ := appendixA3UniformState
  have hne01 : (fun _ : Fin 3 ↦ true) ≠ (fun _ ↦ false) := by decide
  have hloc_iff : ∀ x : Fin 3 → Bool,
      x ∈ locSet E 1 ↔ x ≠ (fun _ ↦ false) ∧ x ≠ (fun _ ↦ true) := by
    intro x
    rw [mem_locSet_iff]
    dsimp only [E, appendixA3CounterexampleEnergy]
    by_cases h0 : x = fun _ ↦ false
    · simp [h0]
    · by_cases h1 : x = fun _ ↦ true
      · simp only [h1, hne01, ↓reduceIte]
        constructor
        · intro h100; norm_num at h100
        · rintro ⟨_, hc⟩; exact (hc rfl).elim
      · simp [h0, h1]
  have hspec : IsUniqueGroundAndFirstExcited E (fun _ ↦ false) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [E, appendixA3CounterexampleEnergy]
    · intro x hx
      dsimp only [E, appendixA3CounterexampleEnergy]
      by_cases h1 : x = fun _ ↦ true
      · simp only [h1, hne01, ↓reduceIte]; norm_num
      · simp only [hx, h1, ↓reduceIte, le_refl]
    · let e₀ : Fin 3 → Bool := Function.update (fun _ ↦ false) ⟨0, by decide⟩ true
      let e₁ : Fin 3 → Bool := Function.update (fun _ ↦ false) ⟨1, by decide⟩ true
      have he01 : e₀ ≠ e₁ := by decide
      have he0_val : E e₀ = 1 := by
        have h0 : e₀ ≠ fun _ ↦ false := by decide
        have h1 : e₀ ≠ fun _ ↦ true := by decide
        simp [E, appendixA3CounterexampleEnergy, h0, h1]
      have he1_val : E e₁ = 1 := by
        have h0 : e₁ ≠ fun _ ↦ false := by decide
        have h1 : e₁ ≠ fun _ ↦ true := by decide
        simp [E, appendixA3CounterexampleEnergy, h0, h1]
      exact ⟨e₀, e₁, he01, he0_val, he1_val⟩
  have hreg2 : ∀ [Fintype (locSet E 1)] [DecidableRel (locGraph E 1).Adj] (y : locSet E 1),
      (locGraph E 1).degree y = 2 := by
    intro _ _ y
    have hbij : (locGraph E 1).degree y =
        (Finset.univ.filter fun j : Fin 3 ↦
          Function.update y.1 j (!y.1 j) ∈ locSet E 1).card := by
      rw [← card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun j hj ↦
          ⟨Function.update y.1 j (!y.1 j), (mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro j hj
        rw [mem_neighborFinset, locGraph_adj]
        exact indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩
      · intro j₁ _ j₂ _ heq
        by_contra hne_j
        have hc := congrFun (congrArg Subtype.val heq) j₁
        dsimp only at hc
        rw [Function.update_self, Function.update_of_ne hne_j] at hc
        exact Bool.not_ne_self _ hc
      · intro z hz
        rw [mem_neighborFinset, locGraph_adj] at hz
        obtain ⟨j, hj⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp hz
        refine ⟨j, mem_filter.mpr ⟨mem_univ j, ?_⟩, Subtype.ext hj.symm⟩
        rw [← hj]
        exact z.2
    rw [hbij]
    have hdec : ∀ u : Fin 3 → Bool, (u ≠ (fun _ ↦ false) ∧ u ≠ (fun _ ↦ true)) →
        (Finset.univ.filter fun j : Fin 3 ↦
          Function.update u j (!u j) ≠ (fun _ ↦ false) ∧
          Function.update u j (!u j) ≠ (fun _ ↦ true)).card = 2 := by decide
    have hy_prop := (hloc_iff y.1).mp y.2
    have hcard_eq : (Finset.univ.filter fun j : Fin 3 ↦
        Function.update y.1 j (!y.1 j) ∈ locSet E 1).card =
        (Finset.univ.filter fun j : Fin 3 ↦
          Function.update y.1 j (!y.1 j) ≠ (fun _ ↦ false) ∧
          Function.update y.1 j (!y.1 j) ≠ (fun _ ↦ true)).card := by
      congr 1; ext j; simp [hloc_iff]
    rw [hcard_eq]
    exact hdec y.1 hy_prop
  have hsupp : ∀ x : Fin 3 → Bool, x ∉ locSet E 1 → ψ x = 0 := by
    intro x hx
    rw [hloc_iff] at hx
    have h01 : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by tauto
    simp [ψ, appendixA3UniformState, h01]
  have hamp : ∀ y : Fin 3 → Bool, y ∈ locSet E 1 → (ψ y) ^ 2 = 1 / 6 := by
    intro y hy
    obtain ⟨h0, h1⟩ := (hloc_iff y).mp hy
    simp only [ψ, appendixA3UniformState, h0, h1, or_self, ↓reduceIte]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hH1 : targetHamiltonian E *ᵥ ψ = (1 : ℝ) • ψ := by
    funext x
    rw [targetHamiltonian_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    by_cases hx : x ∈ locSet E 1
    · rw [(mem_locSet_iff E 1 x).mp hx, one_mul]
    · rw [hsupp x hx, mul_zero]
  have hlam : lambdaLoc E 1 = 2 := by
    rw [lambdaLoc_eq_adjSpectralRadius]
    have : Nonempty (locSet E 1) := hspec.locSet_nonempty.to_subtype
    exact_mod_cast adjSpectralRadius_eq_of_isRegularOfDegree (G := locGraph E 1) (d := 2) hreg2
  have hH0 : ψ ⬝ᵥ (initialHamiltonian (Fin 3) *ᵥ ψ) = -lambdaLoc E 1 := by
    rw [hlam]
    have hterm : ∀ y : Fin 3 → Bool,
        ψ y * (initialHamiltonian (Fin 3) *ᵥ ψ) y =
          if y ∈ locSet E 1 then (-2 : ℝ) * (1 / 6 : ℝ) else 0 := by
      intro y
      by_cases hy : y ∈ locSet E 1
      · simp only [hy, ↓reduceIte]
        rw [initialHamiltonian_mulVec_apply]
        have hnb_bij : ∑ j : Fin 3, ψ (Function.update y j (!y j)) =
            ∑ z ∈ (indexedHypercubeGraph (Fin 3)).neighborFinset y, ψ z := by
          refine Finset.sum_bij (fun j _ ↦ Function.update y j (!y j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro j _
            exact (mem_neighborFinset _ _ _).mpr
              (indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩)
          · intro j₁ _ j₂ _ heq
            by_contra hne_j
            have hc := congrFun heq j₁
            rw [Function.update_self, Function.update_of_ne hne_j] at hc
            exact Bool.not_ne_self _ hc
          · intro z hz
            obtain ⟨j, hj⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp
              ((mem_neighborFinset _ _ _).mp hz)
            exact ⟨j, mem_univ j, hj.symm⟩
        rw [hnb_bij]
        have hsplit := Finset.sum_filter_add_sum_filter_not
          ((indexedHypercubeGraph (Fin 3)).neighborFinset y) (fun z ↦ z ∈ locSet E 1) ψ
        have hout0 : ∑ z ∈ (indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            (fun z ↦ z ∉ locSet E 1), ψ z = 0 :=
          Finset.sum_eq_zero fun z hz ↦ hsupp z (mem_filter.mp hz).2
        have hin_card : ((indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            (fun z ↦ z ∈ locSet E 1)).card = 2 := by
          have hdeg := hreg2 ⟨y, hy⟩
          rw [← card_neighborFinset_eq_degree] at hdeg
          rw [← hdeg]
          symm
          refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
          · intro z hz
            rw [mem_neighborFinset, locGraph_adj] at hz
            exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz, z.2⟩
          · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
          · intro z hz
            rw [mem_filter, mem_neighborFinset] at hz
            exact ⟨⟨z, hz.2⟩, (mem_neighborFinset _ _ _).mpr
              (by rw [locGraph_adj]; exact hz.1), rfl⟩
        have hin_sum : ∑ z ∈ (indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
            (fun z ↦ z ∈ locSet E 1), ψ z = 2 * ψ y := by
          have hconst : ∀ z ∈ (indexedHypercubeGraph (Fin 3)).neighborFinset y |>.filter
              (fun z ↦ z ∈ locSet E 1), ψ z = ψ y := by
            intro z hz
            have hz_loc := (mem_filter.mp hz).2
            obtain ⟨hz0, hz1⟩ := (hloc_iff z).mp hz_loc
            obtain ⟨hy0, hy1⟩ := (hloc_iff y).mp hy
            simp [ψ, appendixA3UniformState, hz0, hz1, hy0, hy1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hin_card, nsmul_eq_mul]
          norm_num
        have hsum_eq : ∑ z ∈ (indexedHypercubeGraph (Fin 3)).neighborFinset y, ψ z = 2 * ψ y := by
          linarith
        rw [hsum_eq]
        have hsq := hamp y hy
        calc
          ψ y * -(2 * ψ y) = -2 * (ψ y) ^ 2 := by ring
          _ = -2 * (1 / 6) := by rw [hsq]
      · simp only [hy, ↓reduceIte, hsupp y hy, zero_mul]
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter]
    have hcard_loc : (Finset.univ.filter fun y : Fin 3 → Bool ↦ y ∈ locSet E 1).card = 6 := by
      have hfilt : (Finset.univ.filter fun y : Fin 3 → Bool ↦ y ∈ locSet E 1) =
          Finset.univ \ ({(fun _ : Fin 3 ↦ false), (fun _ : Fin 3 ↦ true)} :
            Finset (Fin 3 → Bool)) := by
        ext x; simp [hloc_iff]
      rw [hfilt]; decide
    rw [Finset.sum_const, hcard_loc, nsmul_eq_mul]
    norm_num
  have hE0_gap : |1 - E (fun _ ↦ false)| = 1 := by
    simp [E, appendixA3CounterexampleEnergy]
  have hce := counterexample_secondOrderLoc_bound
  have hrep : |secondOrderLoc E 1 ψ| ≤ (3 : ℝ) * conductanceLoc E 1 / 1 := by
    rw [hce.2.1, hce.2.2.2.2.1]
    norm_num
  exact ⟨hspec, hreg2, hsupp, hamp, hH1, hlam, hH0, hE0_gap, hrep⟩

end LocalMinimaSecondOrder

end Papers.arxiv_2304_12872
