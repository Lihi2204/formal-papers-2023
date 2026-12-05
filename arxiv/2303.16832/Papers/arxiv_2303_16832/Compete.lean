module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteProtocol
public import Papers.arxiv_2303_16832.GraphClasses

import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline Theorems: `Compete(S)`, Broadcasting, Leader Election, and Growth-Bounded Corollaries

This module formalizes the main theorems and corollaries of Peter Davies, *Uniting General-Graph
and Geometric-Based Radio Networks via Independence Number Parametrization* (`arXiv:2303.16832`,
Section 3):

* **Theorem `thm:compete`** (`thm_compete`): `Compete(S)` informs all nodes of the highest message
  in `S` within `O(D * max 1 (log_D α) + |S| * D^{0.125} + log^{O(1)} n)` rounds w.h.p.
* **Theorem `thm:broadcasting`** (`thm_broadcasting`): `Compete({s})` completes single-source
  broadcasting in `O(D * max 1 (log_D α) + log^{O(1)} n)` rounds w.h.p.
* **Algorithm `alg:LE`** (`leSampleProtocol`, `leaderElectionProtocol`) and
  **Theorem `thm:leader-election`** (`thm_leaderElection`): candidate sampling with probability
  `Θ(log n / n)`, uniform `Θ(log n)`-bit IDs, and `Compete(C)` elect a unique leader in
  `O(D * max 1 (log_D α) + log^{O(1)} n)` rounds w.h.p.
* **Corollary `cor:leader-election`** (`cor_broadcasting_growthBounded`,
  `cor_leaderElection_growthBounded`, and specializations to unit disk graphs, quasi unit disk
  graphs, unit ball graphs, quasi unit ball graphs, and undirected geometric radio networks):
  broadcasting and leader election run in `O(D + log^{O(1)} n)` rounds w.h.p. on every
  polynomially growth-bounded graph class from Section 1.3.
* Concrete non-degenerate joint-hypothesis witnesses on the 4-vertex path graph `P_4` embedded as
  a unit disk graph in `ℝ²`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section CompeteAndBroadcasting

private lemma compete_pmf_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt
    (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum (fun x ↦ Set.indicator_le_self E (⇑μ) x)).trans_eq μ.tsum_coe)
    ENNReal.one_lt_top)

private lemma compete_pmf_toOuterMeasure_toReal_eq_sum {α : Type*} [Fintype α]
    (μ : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    (μ.toOuterMeasure E).toReal =
      ∑ x : α, (μ x).toReal * if x ∈ E then (1 : ℝ) else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top μ x) (Set.indicator_le_self E (⇑μ) x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ E
  · simp [hx]
  · simp [hx]

/-- **Theorem `thm:compete` (`main.tex:396-399`)**:
For all `n ≥ 2`, `1 ≤ D ≤ n`, `α`, `c`, `sBound`, and any linearly ordered message type `Msg`,
there exists a radio-network protocol `P` running in
`T ≤ (10^8 * max 1 ⌈log_D (min α n)⌉ + 2) * D + 2 * sBound * D^{0.125} + (uBase n c)^404 + 6`
rounds (`O(D log_D α + |S| D^{0.125} + log^{O(1)} n)`) that informs every node of the highest
message in `S` (with zero fabricated messages) with failure probability at most `n ^ (-c)`. -/
theorem thm_compete.{u} (Msg : Type u) [LinearOrder Msg]
    (n D α c sBound : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S : Type u) (R : Type) (M : Type u) (_ : Finite R)
      (P : RadioProtocol (Option Msg) S R M (Option Msg)) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 2) * (D : ℝ) +
          2 * (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → G.indepNum ≤ α →
        ∀ (initVal : V → Option Msg),
          (Finset.univ.filter fun v ↦ (initVal v).isSome = true).card ≤ sBound →
          ((P.run G initVal T).toOuterMeasure
            {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
              (∀ v u, optLe (initVal u) (out v)))}).toReal ≤
            (n : ℝ) ^ (-(c : ℝ)) :=
  exists_competeProtocol_whp Msg n D α c sBound hn hD1 hD_le

/-- **Theorem `thm:broadcasting` (`main.tex:405-408`)**:
Running `Compete({s})` from a single source node `s` holding message `msg` completes broadcasting
in `O(D * max 1 (log_D α) + log^{O(1)} n)` rounds with failure probability at most `n ^ (-c)`. -/
theorem thm_broadcasting.{u} (Msg : Type u) [LinearOrder Msg]
    (n D α c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S : Type u) (R : Type) (M : Type u) (_ : Finite R)
      (P : RadioProtocol (Option Msg) S R M (Option Msg)) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 4) * (D : ℝ) +
          (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → G.indepNum ≤ α →
        ∀ (s : V) (msg : Msg),
          ((P.run G (fun v ↦ if v = s then some msg else none) T).toOuterMeasure
            {out | ¬ ∀ v, out v = some msg}).toReal ≤
            (n : ℝ) ^ (-(c : ℝ)) := by
  rcases thm_compete Msg n D α c 1 hn hD1 hD_le with ⟨S, R, M, hR, P, T, hT, hok⟩
  refine ⟨S, R, M, hR, P, T, ?_, ?_⟩
  · have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hD125 : (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) := by
      calc (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1R (by norm_num)
        _ = (D : ℝ) := Real.rpow_one _
    simp only [Nat.cast_one, mul_one] at hT
    linarith only [hT, hD125]
  · intro V _ _ G hconn hcardV hD hα s msg
    let initVal : V → Option Msg := fun v ↦ if v = s then some msg else none
    have hScard : (Finset.univ.filter fun v ↦ (initVal v).isSome = true).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun v ↦ (initVal v).isSome = true) ⊆ {s} := by
        intro v hv
        have his := (Finset.mem_filter.mp hv).2
        by_cases hvs : v = s
        · simp [hvs]
        · simp [initVal, hvs] at his
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsub : {out : V → Option Msg | ¬ ∀ v, out v = some msg} ⊆
        {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
          (∀ v u, optLe (initVal u) (out v)))} := by
      intro out hnot ⟨hsnd, hmax⟩
      apply hnot
      intro v
      have hge := hmax v s
      simp only [initVal, ↓reduceIte] at hge
      cases hv : out v with
      | none =>
        rw [hv] at hge
        have hfalse := optGt_of_optLe (optGt_some_none msg) hge
        rw [optGt_none_left] at hfalse; cases hfalse
      | some m =>
        rcases hsnd v m hv with ⟨u, hu⟩
        dsimp only [initVal] at hu
        by_cases hus : u = s
        · simp only [hus, ↓reduceIte, Option.some.injEq] at hu
          rw [hu]
        · simp [hus] at hu
    exact (ENNReal.toReal_mono (compete_pmf_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)).trans
      (hok hconn hcardV hD hα initVal hScard)

end CompeteAndBroadcasting

section LeaderElection

/-- Logarithmic scale `L = clog 2 n + 2` for Algorithm `alg:LE`. -/
def leL (n : ℕ) : ℕ := Nat.clog 2 n + 2

/-- Candidate-selection probability `min 1 (8 * (c + 3) * L / n)` for Algorithm `alg:LE`. -/
noncomputable def leProb (n c : ℕ) : ℝ :=
  min 1 ((8 * ((c : ℝ) + 3) * (leL n : ℝ)) / (n : ℝ))

theorem leProb_nonneg (n c : ℕ) : 0 ≤ leProb n c := by
  unfold leProb; exact le_min zero_le_one (by positivity)

theorem leProb_le_one (n c : ℕ) : leProb n c ≤ 1 :=
  min_le_left _ _

/-- High-probability upper bound `16 * (c + 3) * L` on the candidate set size `|C|`. -/
def leCandBound (n c : ℕ) : ℕ := 16 * (c + 3) * leL n

/-- Uniform ID bit-length `(c + 5) * L` for candidates in Algorithm `alg:LE`. -/
def leIdBits (n c : ℕ) : ℕ := (c + 5) * leL n

/-- Canonical injective encoding of a `B`-bit vector as a natural number (`∑ i, bit_i * 2^i`). -/
def leBitVal (B : ℕ) (bits : Fin B → Bool) : ℕ :=
  ∑ i : Fin B, if bits i then 2 ^ i.1 else 0

theorem leBitVal_injective (B : ℕ) : Function.Injective (leBitVal B) := by
  induction B with
  | zero =>
    intro f g _; funext i; exact Fin.elim0 i
  | succ B ih =>
    intro f g hfg
    have hsplit : ∀ h : Fin (B + 1) → Bool,
        leBitVal (B + 1) h =
          (if h 0 then 1 else 0) + 2 * leBitVal B (fun i ↦ h i.succ) := fun h ↦ by
      unfold leBitVal
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit f, hsplit g] at hfg
    have h0 : f 0 = g 0 := by
      cases hf0 : f 0 <;> cases hg0 : g 0 <;> simp [hf0, hg0] at hfg ⊢ <;> omega
    have hrest : leBitVal B (fun i ↦ f i.succ) = leBitVal B (fun i ↦ g i.succ) := by
      rw [h0] at hfg; omega
    have hsucc : (fun i : Fin B ↦ f i.succ) = fun i : Fin B ↦ g i.succ := ih hrest
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun hsucc j) i

/-- Per-node finite random coin `(isCand, idBits)` sampled in Algorithm `alg:LE` (Steps 1–2). -/
noncomputable def leNodeCoinPMF (n c : ℕ) : PMF (Bool × (Fin (leIdBits n c) → Bool)) :=
  (bernoulliReal (leProb n c)).bind fun isCand ↦
    (uniformBitsPMF (leIdBits n c)).map fun bits ↦ (isCand, bits)

/-- Deterministic conversion of a node's `(isCand, idBits)` coin into its `Option ℕ` ID. -/
def leCoinToMsg (n c : ℕ) (cb : Bool × (Fin (leIdBits n c) → Bool)) : Option ℕ :=
  if cb.1 then some (leBitVal (leIdBits n c) cb.2) else none

/-- Decision predicate for `alg:LE`: a node is elected iff it was a candidate whose own ID
equals the winning ID returned by `Compete(C)`. -/
def leDecideElected (out : Option ℕ × Option ℕ) : Bool :=
  decide (out.2.isSome ∧ out.1 = out.2)

/-- Per-node candidate-and-ID sampling PMF in Algorithm `alg:LE` (Steps 1–2). -/
noncomputable def leNodeSamplePMF (n c : ℕ) : PMF (Option ℕ) :=
  (leNodeCoinPMF n c).map (leCoinToMsg n c)

/-- Stage 1 of Algorithm `alg:LE` (`1` silent round): each node independently joins candidate set
`C` with probability `leProb n c` and draws a uniform `(leIdBits n c)`-bit ID, outputting
`(myMsg, myMsg)` so `Compete(C)` can carry each node's own candidate ID. -/
noncomputable def leSampleProtocol (n c : ℕ) :=
  localSampleProtocol
    (fun _ : Unit ↦ leNodeCoinPMF n c)
    (fun _ cb ↦ let m := leCoinToMsg n c cb; (m, m))
    (fun _ ↦ (none, none))

/-- **Algorithm `alg:LE` (`main.tex:414-422`)**: given a `Compete(C)` protocol `P` on `Option ℕ`,
runs `leSampleProtocol n c` (`1` round) followed by `P.withCarry (Option ℕ)` and declares a node
elected (`true`) iff it is a candidate whose own ID equals the winning ID returned by `P`. -/
noncomputable def leaderElectionProtocol {S R M : Type*} (n c : ℕ)
    (P : RadioProtocol (Option ℕ) S R M (Option ℕ)) :=
  ((leSampleProtocol n c).seq 1 (P.withCarry (Option ℕ))).mapOutput leDecideElected

private lemma pmf_pi_leNodeCoin_eq {V : Type*} [Fintype V] (n c : ℕ) :
    (Cslib.Probability.PMF.pi fun _ : V ↦ leNodeCoinPMF n c) =
      (Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal (leProb n c)).bind fun isC ↦
        (Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF (leIdBits n c)).map fun bits v ↦
          (isC v, bits v) := by
  classical
  ext cb
  rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, tsum_fintype]
  have hcoord : ∀ v : V, leNodeCoinPMF n c (cb v) =
      bernoulliReal (leProb n c) (cb v).1 * uniformBitsPMF (leIdBits n c) (cb v).2 := fun v ↦ by
    unfold leNodeCoinPMF
    rw [PMF.bind_apply, tsum_eq_single (cb v).1]
    · rw [PMF.map_apply, tsum_eq_single (cb v).2]
      · simp
      · intro b hb
        simp [show cb v ≠ ((cb v).1, b) from fun h ↦ hb (congrArg Prod.snd h).symm]
    · intro b hb
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun bits ↦ ?_, mul_zero]
      simp [show cb v ≠ (b, bits) from fun h ↦ hb (congrArg Prod.fst h).symm]
  simp_rw [hcoord, Finset.prod_mul_distrib]
  rw [Finset.sum_eq_single (fun v ↦ (cb v).1)]
  · rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply, tsum_eq_single (fun v ↦ (cb v).2)]
    · simp [Cslib.Probability.PMF.pi_apply]
    · intro bits hbits
      have hne : cb ≠ fun v ↦ ((cb v).1, bits v) := fun h ↦ hbits (funext fun v ↦
        congrArg Prod.snd (congrFun h v).symm)
      simp [hne]
  · intro isC _ hisC
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun bits ↦ ?_, mul_zero]
    have hne : cb ≠ fun v ↦ (isC v, bits v) := fun h ↦ hisC (funext fun v ↦
      congrArg Prod.fst (congrFun h v).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Stage 1 sampling in Algorithm `alg:LE` succeeds (`1 ≤ |C| ≤ leCandBound n c` and all
candidates receive distinct IDs) with failure probability at most `(3 / 4) * n ^ (-c)`. -/
private theorem leSample_good_whp {V : Type*} [Fintype V] {n c : ℕ}
    (hn : 2 ≤ n) (hcardV : Fintype.card V = n) :
    (((Cslib.Probability.PMF.pi fun _ : V ↦ leNodeCoinPMF n c).map
        fun cb v ↦ leCoinToMsg n c (cb v)).toOuterMeasure
      {msg | ¬ (1 ≤ (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ∧
        (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ≤ leCandBound n c ∧
        ∀ u v m, msg u = some m → msg v = some m → u = v)}).toReal ≤
      (3 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let L := leL n
  let p := leProb n c
  have hp0 : 0 ≤ p := leProb_nonneg n c
  have hp1 : p ≤ 1 := leProb_le_one n c
  let μC : PMF (V → Bool) := Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal p
  let μU : PMF (V → Fin (leIdBits n c) → Bool) :=
    Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF (leIdBits n c)
  let GoodC (isC : V → Bool) : Prop :=
    1 ≤ (Finset.univ.filter fun v ↦ isC v = true).card ∧
    (Finset.univ.filter fun v ↦ isC v = true).card ≤ leCandBound n c
  -- Step 1: bound `ℙ(¬ GoodC)` by `(1 / 2) * n ^ (-c)`:
  have hC_fail : (μC.toOuterMeasure {isC | ¬ GoodC isC}).toReal ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
    let μ_t : ℝ := 8 * ((c : ℝ) + 3) * (L : ℝ)
    by_cases hbig : (n : ℝ) ≤ μ_t
    · -- Deterministic `p = 1`: every node is a candidate (`|C| = n ∈ [1, leCandBound n c]`)!
      have hp_eq1 : p = 1 := min_eq_left ((one_le_div hn_pos).mpr hbig)
      have h0 : μC.toOuterMeasure {isC | ¬ GoodC isC} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun isC ↦ ?_
        by_cases hall : ∀ v, isC v = true
        · have hgood : GoodC isC := by
            have hfilt : (Finset.univ.filter fun v : V ↦ isC v = true) = Finset.univ := by
              ext v; simp [hall v]
            refine ⟨by rw [hfilt, Finset.card_univ, hcardV]; omega, ?_⟩
            rw [hfilt, Finset.card_univ, hcardV]
            have hleR : (n : ℝ) ≤ (leCandBound n c : ℝ) := by
              unfold leCandBound; push_cast; dsimp only [μ_t, L] at hbig; linarith
            exact_mod_cast hleR
          simp [hgood]
        · push Not at hall
          rcases hall with ⟨v₀, hv₀⟩
          have hf : isC v₀ = false := Bool.eq_false_iff.mpr hv₀
          have hμ0 : μC isC = 0 := by
            rw [Cslib.Probability.PMF.pi_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
            rw [hf]
            have htr : (bernoulliReal p false).toReal = 0 := by
              rw [bernoulliReal_false_toReal hp0 hp1, hp_eq1]; ring
            rw [ENNReal.toReal_eq_zero_iff] at htr
            exact htr.resolve_right (PMF.apply_ne_top _ _)
          simp [hμ0]
      rw [h0, ENNReal.toReal_zero]; positivity
    · -- Interior `p = μ_t / n < 1`: lower tail `|C| = 0` + upper tail `|C| > 2 * μ_t`!
      push Not at hbig
      have hp_eq : p = μ_t / (n : ℝ) := min_eq_right (le_of_lt ((div_lt_one hn_pos).mpr hbig))
      have hnp : (n : ℝ) * p = μ_t := by rw [hp_eq]; field_simp [ne_of_gt hn_pos]
      -- Lower tail: `ℙ(|C| = 0) = (1 - p)^n ≤ exp (-μ_t) ≤ (1 / 4) * n ^ (-c)`:
      have hlow : (μC.toOuterMeasure
            {isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0}).toReal ≤
          (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
        have hsingle : ∀ isC : V → Bool,
            ((μC isC).toReal *
              if isC ∈ {isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0} then
                (1 : ℝ) else 0) =
            if isC = fun _ ↦ false then (1 - p) ^ n else 0 := fun isC ↦ by
          by_cases heq : isC = fun _ ↦ false
          · subst heq
            have hcard0 : (Finset.univ.filter fun _ : V ↦ false = true).card = 0 := by simp
            simp only [Set.mem_ofPred_eq, hcard0, ↓reduceIte, mul_one]
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            simp_rw [bernoulliReal_false_toReal hp0 hp1]
            rw [Finset.prod_const, Finset.card_univ, hcardV]
          · have hne0 : (Finset.univ.filter fun v ↦ isC v = true).card ≠ 0 := by
              intro h0
              apply heq; funext v
              by_contra hnv
              have ht : isC v = true := by cases hv : isC v <;> simp [hv] at hnv ⊢
              have hmem : v ∈ Finset.univ.filter fun v ↦ isC v = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩
              have := Finset.card_pos.mpr ⟨v, hmem⟩
              omega
            simp only [Set.mem_ofPred_eq, hne0, ↓reduceIte, mul_zero, heq]
        rw [compete_pmf_toOuterMeasure_toReal_eq_sum]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h1mp : (1 - p) ^ n ≤ Real.exp (-μ_t) := by
          have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
          calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
            _ = Real.exp ((n : ℝ) * (-p)) := (Real.exp_nat_mul (-p) n).symm
            _ = Real.exp (-μ_t) := by congr 1; linarith
        have hexp_le : Real.exp (-μ_t) ≤ (n : ℝ) ^ (-(8 * ((c : ℝ) + 3))) := by
          have heq : -μ_t = -(8 * ((c : ℝ) + 3)) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
            dsimp only [μ_t, L, leL]; ring
          rw [heq]
          exact exp_neg_mul_L_le_rpow hn (k := 8 * ((c : ℝ) + 3)) (by positivity)
        have h14 : (n : ℝ) ^ (-(8 * ((c : ℝ) + 3))) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
          have hsplit : (n : ℝ) ^ (-(8 * ((c : ℝ) + 3))) ≤
              (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := by
            rw [← Real.rpow_add hn_pos]
            exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 4 : ℝ) := by
            rw [Real.rpow_neg (le_of_lt hn_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; nlinarith only [hn2])
          exact hsplit.trans (mul_le_mul_of_nonneg_right hn2_le (by positivity))
        exact h1mp.trans (hexp_le.trans h14)
      -- Upper tail via exponential Markov `𝔼[2 ^ |C|] = (1 + p)^n ≤ exp (μ_t)`:
      have hhigh : (μC.toOuterMeasure
            {isC | leCandBound n c < (Finset.univ.filter fun v ↦ isC v = true).card}).toReal ≤
          (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
        let Ccard (isC : V → Bool) : ℕ := (Finset.univ.filter fun v ↦ isC v = true).card
        have hmgf : (∑ isC : V → Bool, (μC isC).toReal * (2 : ℝ) ^ Ccard isC) = (1 + p) ^ n := by
          have hterm : ∀ isC : V → Bool,
              (μC isC).toReal * (2 : ℝ) ^ Ccard isC =
              ∏ v : V, (bernoulliReal p (isC v)).toReal * if isC v then (2 : ℝ) else 1 := by
            intro isC
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          simp_rw [hterm]
          rw [(Fintype.prod_sum fun (_ : V) (b : Bool) ↦
            (bernoulliReal p b).toReal * if b then (2 : ℝ) else 1).symm]
          have hone : (∑ b : Bool,
              (bernoulliReal p b).toReal * if b then (2 : ℝ) else 1) = 1 + p := by
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one,
              bernoulliReal_true_toReal hp0 hp1, bernoulliReal_false_toReal hp0 hp1]
            ring
          simp_rw [hone]
          rw [Finset.prod_const, Finset.card_univ, hcardV]
        have hmarkov : (2 : ℝ) ^ (leCandBound n c) *
            (μC.toOuterMeasure {isC | leCandBound n c < Ccard isC}).toReal ≤ (1 + p) ^ n := by
          rw [compete_pmf_toOuterMeasure_toReal_eq_sum, Finset.mul_sum, ← hmgf]
          refine Finset.sum_le_sum fun isC _ ↦ ?_
          by_cases hgt : leCandBound n c < Ccard isC
          · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte, mul_one]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (le_of_lt hgt)) ENNReal.toReal_nonneg
          · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte, mul_zero]; positivity
        have hprob_le : (μC.toOuterMeasure {isC | leCandBound n c < Ccard isC}).toReal ≤
            (1 + p) ^ n / (2 : ℝ) ^ (leCandBound n c) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h1pp : (1 + p) ^ n ≤ Real.exp μ_t := by
          calc (1 + p) ^ n ≤ (Real.exp p) ^ n :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) n
            _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
            _ = Real.exp μ_t := by rw [hnp]
        have h2pow : Real.exp (5 / 4 * μ_t) ≤ (2 : ℝ) ^ (leCandBound n c) := by
          have he4 : Real.exp (5 / 4 : ℝ) ≤ 4 := by
            have hlt3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have hpow5 : (Real.exp (5 / 4 : ℝ)) ^ (4 : ℕ) = (Real.exp 1) ^ (5 : ℕ) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
            have hle4 : (Real.exp (5 / 4 : ℝ)) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (4 : ℕ) := by
              rw [hpow5]
              have h35 : (Real.exp 1) ^ (5 : ℕ) ≤ (3 : ℝ) ^ (5 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hlt3 5
              linarith only [h35, show (3 : ℝ) ^ (5 : ℕ) ≤ (4 : ℝ) ^ (4 : ℕ) by norm_num]
            nlinarith [sq_nonneg ((Real.exp (5 / 4 : ℝ)) ^ 2 - 16),
              sq_nonneg (Real.exp (5 / 4 : ℝ) - 4), Real.exp_pos (5 / 4 : ℝ)]
          have hm_nat : leCandBound n c = 2 * (8 * (c + 3) * L) := by
            unfold leCandBound; dsimp only [L]; ring
          have hμ_cast : μ_t = ((8 * (c + 3) * L : ℕ) : ℝ) := by
            dsimp only [μ_t, L]; push_cast; ring
          rw [hm_nat, pow_mul, hμ_cast, mul_comm (5 / 4 : ℝ), Real.exp_nat_mul]
          norm_num
          exact pow_le_pow_left₀ (by positivity) he4 _
        have hratio : (1 + p) ^ n / (2 : ℝ) ^ (leCandBound n c) ≤ Real.exp (-(1 / 4) * μ_t) := by
          rw [div_le_iff₀ (by positivity)]
          calc (1 + p) ^ n ≤ Real.exp μ_t := h1pp
            _ = Real.exp (-(1 / 4) * μ_t) * Real.exp (5 / 4 * μ_t) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 / 4) * μ_t) * (2 : ℝ) ^ (leCandBound n c) :=
                mul_le_mul_of_nonneg_left h2pow (by positivity)
        have hexp_le : Real.exp (-(1 / 4) * μ_t) ≤ (n : ℝ) ^ (-(2 * ((c : ℝ) + 3))) := by
          have heq : -(1 / 4) * μ_t = -(2 * ((c : ℝ) + 3)) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
            dsimp only [μ_t, L, leL]; ring
          rw [heq]
          exact exp_neg_mul_L_le_rpow hn (k := 2 * ((c : ℝ) + 3)) (by positivity)
        have h14 : (n : ℝ) ^ (-(2 * ((c : ℝ) + 3))) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
          have hsplit : (n : ℝ) ^ (-(2 * ((c : ℝ) + 3))) ≤
              (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := by
            rw [← Real.rpow_add hn_pos]
            exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 4 : ℝ) := by
            rw [Real.rpow_neg (le_of_lt hn_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; nlinarith only [hn2])
          exact hsplit.trans (mul_le_mul_of_nonneg_right hn2_le (by positivity))
        exact hprob_le.trans (hratio.trans (hexp_le.trans h14))
      -- Union bound `¬ GoodC ⊆ {|C| = 0} ∪ {|C| > leCandBound n c}`:
      have hsub : {isC : V → Bool | ¬ GoodC isC} ⊆
          {isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0} ∪
          {isC | leCandBound n c < (Finset.univ.filter fun v ↦ isC v = true).card} := by
        intro isC hnot
        by_contra hneither
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hneither
        exact hnot ⟨by omega, by omega⟩
      have hunion : (μC.toOuterMeasure {isC | ¬ GoodC isC}).toReal ≤
          (μC.toOuterMeasure {isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0}).toReal +
          (μC.toOuterMeasure {isC | leCandBound n c <
            (Finset.univ.filter fun v ↦ isC v = true).card}).toReal := by
        rw [← ENNReal.toReal_add (compete_pmf_ne_top _ _) (compete_pmf_ne_top _ _)]
        have hadd_le :
            μC.toOuterMeasure ({isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0} ∪
              {isC | leCandBound n c < (Finset.univ.filter fun v ↦ isC v = true).card}) ≤
            μC.toOuterMeasure {isC | (Finset.univ.filter fun v ↦ isC v = true).card = 0} +
            μC.toOuterMeasure {isC | leCandBound n c <
              (Finset.univ.filter fun v ↦ isC v = true).card} := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
            ← tsum_add]
          refine tsum_le_tsum fun x ↦ ?_
          by_cases h1 : x ∈ ({isC : V → Bool |
                (Finset.univ.filter fun v ↦ isC v = true).card = 0} : Set _) <;>
            by_cases h2 : x ∈ ({isC : V → Bool |
                leCandBound n c < (Finset.univ.filter fun v ↦ isC v = true).card} : Set _) <;>
            simp only [Set.indicator, Set.mem_union, h1, h2, or_true, or_false,
              ↓reduceIte, add_zero, zero_add, le_refl, le_add_self]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨compete_pmf_ne_top _ _, compete_pmf_ne_top _ _⟩)
          ((MeasureTheory.OuterMeasure.mono _ hsub).trans hadd_le)
      linarith only [hunion, hlow, hhigh]
  -- Step 2: bound `ℙ(¬ Function.Injective bits)` by `(1 / 4) * n ^ (-c)`:
  have hU_fail : (μU.toOuterMeasure {bits | ¬ Function.Injective bits}).toReal ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
    have hinj := uniformBits_injective_whp (V := V) (leIdBits n c)
    rw [hcardV] at hinj
    have h2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
    have h2invL : (2 : ℝ) ^ (-(L : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_neg_one]
      exact inv_anti₀ hn_pos h2L
    have h2B : (2 : ℝ) ^ (-(leIdBits n c : ℝ)) ≤ (n : ℝ) ^ (-((c : ℝ) + 5)) := by
      have hpow : (2 : ℝ) ^ (-(leIdBits n c : ℝ)) = ((2 : ℝ) ^ (-(L : ℝ))) ^ (c + 5) := by
        unfold leIdBits; dsimp only [L]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow]
      calc ((2 : ℝ) ^ (-(L : ℝ))) ^ (c + 5)
          ≤ ((n : ℝ) ^ (-(1 : ℝ))) ^ (c + 5) := pow_le_pow_left₀ (by positivity) h2invL _
        _ = (n : ℝ) ^ (-((c : ℝ) + 5)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; push_cast; ring
    have hprod : (n : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-(leIdBits n c : ℝ)) ≤
        (n : ℝ) ^ (-((c : ℝ) + 3)) := by
      calc (n : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-(leIdBits n c : ℝ))
          ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-((c : ℝ) + 5)) :=
            mul_le_mul_of_nonneg_left h2B (by positivity)
        _ = (n : ℝ) ^ (-((c : ℝ) + 3)) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    have h14 : (n : ℝ) ^ (-((c : ℝ) + 3)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
      have hsplit : (n : ℝ) ^ (-((c : ℝ) + 3)) ≤ (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 4 : ℝ) := by
        rw [Real.rpow_neg (le_of_lt hn_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; nlinarith only [hn2])
      exact hsplit.trans (mul_le_mul_of_nonneg_right hn2_le (by positivity))
    exact hinj.trans (hprod.trans h14)
  -- Step 3: combine `μC` and `μU` via `pmf_pi_leNodeCoin_eq` and bind failure bound:
  have hpi_map : ((Cslib.Probability.PMF.pi fun _ : V ↦ leNodeCoinPMF n c).map
        fun cb v ↦ leCoinToMsg n c (cb v)) =
      μC.bind fun isC ↦ μU.map fun bits v ↦
        if isC v then some (leBitVal (leIdBits n c) (bits v)) else none := by
    rw [pmf_pi_leNodeCoin_eq, PMF.map_bind]
    congr 1; funext isC
    rw [PMF.map_comp]; rfl
  rw [hpi_map]
  have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μC
    (fun isC ↦ μU.map fun bits v ↦ if isC v then some (leBitVal (leIdBits n c) (bits v)) else none)
    {isC | GoodC isC}
    {msg | ¬ (1 ≤ (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ∧
      (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ≤ leCandBound n c ∧
      ∀ u v m, msg u = some m → msg v = some m → u = v)}
    (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)))
    (fun isC _ hgc ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : (fun bits v ↦ if isC v then some (leBitVal (leIdBits n c) (bits v)) else none) ⁻¹'
            {msg | ¬ (1 ≤ (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ∧
              (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ≤ leCandBound n c ∧
              ∀ u v m, msg u = some m → msg v = some m → u = v)} ⊆
          {bits | ¬ Function.Injective bits} := by
        intro bits hnot hinj
        apply hnot
        have hfilt : (Finset.univ.filter fun v : V ↦
            (if isC v then some (leBitVal (leIdBits n c) (bits v)) else none).isSome = true) =
            Finset.univ.filter fun v : V ↦ isC v = true := by
          ext v; by_cases hv : isC v = true <;> simp [hv]
        refine ⟨hfilt ▸ hgc.1, hfilt ▸ hgc.2, fun u v m hu hv ↦ ?_⟩
        by_cases hcu : isC u = true
        · by_cases hcv : isC v = true
          · simp only [hcu, ↓reduceIte, Option.some.injEq] at hu
            simp only [hcv, ↓reduceIte, Option.some.injEq] at hv
            exact hinj (leBitVal_injective (leIdBits n c) (hu.trans hv.symm))
          · simp [hcv] at hv
        · simp [hcu] at hu
      exact (ENNReal.toReal_mono (compete_pmf_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)).trans hU_fail)
  have hc : ({isC | GoodC isC} : Set _)ᶜ = {isC | ¬ GoodC isC} := rfl
  rw [hc] at hb
  linarith only [hb, hC_fail]

/-- **Theorem `thm:leader-election` (`main.tex:424-431`)**:
Algorithm `alg:LE` (`leaderElectionProtocol`) elects a unique leader (`∃! v, out v = true`) in any
connected undirected graph within
`T ≤ (10^8 * max 1 ⌈log_D (min α n)⌉ + 3) * D + 2 * (uBase n (c + 2))^404 + 7` rounds
(`O(D * max 1 (log_D α) + log^{O(1)} n)`) with failure probability at most `n ^ (-c)`. -/
theorem thm_leaderElection (n D α c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S R M : Type) (_ : Finite R) (P : RadioProtocol Unit S R M Bool) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 3) * (D : ℝ) +
          2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → G.indepNum ≤ α →
        ((P.run G (fun _ ↦ ()) T).toOuterMeasure
          {out | ¬ ∃! v : V, out v = true}).toReal ≤
          (n : ℝ) ^ (-(c : ℝ)) := by
  classical
  rcases exists_competeProtocol_whp ℕ n D α (c + 2) (leCandBound n c) hn hD1 hD_le with
    ⟨S_c, R_c, M_c, hR_c, P_c, T_c, hTc, hok_c⟩
  refine ⟨_, _, _, inferInstance, leaderElectionProtocol n c P_c, 1 + T_c, ?_, ?_⟩
  · -- Absorb `2 * leCandBound n c * D ^ 0.125` into `D + (uBase n (c + 2)) ^ 404`!
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    let B : ℝ := 2 * (leCandBound n c : ℝ)
    have hB_le_u : B ≤ (uBase n (c + 2) : ℝ) := by
      dsimp only [B]; unfold leCandBound leL
      rw [uBase_eq]; push_cast
      have hL0 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL0, hc0]
    have h1_le_u : (1 : ℝ) ≤ (uBase n (c + 2) : ℝ) := by
      have := uBase_ge_6000 n (c + 2); exact_mod_cast (by omega : 1 ≤ uBase n (c + 2))
    have habsorb : B * (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) + (uBase n (c + 2) : ℝ) ^ (404 : ℕ) := by
      by_cases hle : (D : ℝ) ≤ B ^ (2 : ℕ)
      · have hD125 : (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) := by
          calc (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hD1R (by norm_num)
            _ = (D : ℝ) := Real.rpow_one _
        have hB3 : B * (D : ℝ) ^ (0.125 : ℝ) ≤ B ^ (3 : ℕ) := by
          calc B * (D : ℝ) ^ (0.125 : ℝ) ≤ B * (D : ℝ) :=
                mul_le_mul_of_nonneg_left hD125 (by positivity)
            _ ≤ B * B ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = B ^ (3 : ℕ) := by ring
        have h3_404 : B ^ (3 : ℕ) ≤ (uBase n (c + 2) : ℝ) ^ (404 : ℕ) := by
          calc B ^ (3 : ℕ) ≤ (uBase n (c + 2) : ℝ) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hB_le_u 3
            _ ≤ (uBase n (c + 2) : ℝ) ^ (404 : ℕ) := pow_le_pow_right₀ h1_le_u (by norm_num)
        linarith only [hB3, h3_404, hDpos]
      · push Not at hle
        have hB_le_Dhalf : B ≤ (D : ℝ) ^ (0.5 : ℝ) := by
          have hrp := Real.rpow_le_rpow (by positivity) (le_of_lt hle) (by norm_num : (0 : ℝ) ≤ 0.5)
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul (by positivity)] at hrp
          have h2 : ((2 : ℕ) : ℝ) * (0.5 : ℝ) = 1 := by norm_num
          rwa [h2, Real.rpow_one] at hrp
        have hprod : B * (D : ℝ) ^ (0.125 : ℝ) ≤ (D : ℝ) := by
          calc B * (D : ℝ) ^ (0.125 : ℝ)
              ≤ (D : ℝ) ^ (0.5 : ℝ) * (D : ℝ) ^ (0.125 : ℝ) :=
                mul_le_mul_of_nonneg_right hB_le_Dhalf (by positivity)
            _ = (D : ℝ) ^ (0.625 : ℝ) := by rw [← Real.rpow_add hDpos]; norm_num
            _ ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1R (by norm_num)
            _ = (D : ℝ) := Real.rpow_one _
        have hu0 : (0 : ℝ) ≤ (uBase n (c + 2) : ℝ) ^ (404 : ℕ) := by positivity
        linarith only [hprod, hu0]
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [B] at habsorb
    linarith only [hTc, habsorb]
  · intro V _ G hconn hcardV hD hα
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let μSamp : PMF (V → Option ℕ) :=
      (Cslib.Probability.PMF.pi fun _ : V ↦ leNodeCoinPMF n c).map
        fun cb v ↦ leCoinToMsg n c (cb v)
    let kern : (V → Option ℕ) → PMF (V → Bool) := fun msg ↦
      ((P_c.withCarry (Option ℕ)).run G (fun v ↦ (msg v, msg v)) T_c).map
        (fun out v ↦ leDecideElected (out v))
    let failSet : Set (V → Bool) := {out | ¬ ∃! v : V, out v = true}
    let eps : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ))
    have heps : 0 ≤ eps := by dsimp only [eps]; positivity
    have hrun_le :
        (leaderElectionProtocol n c P_c).run G (fun _ ↦ ()) (1 + T_c) = μSamp.bind kern := by
      rw [leaderElectionProtocol, RadioProtocol.mapOutput_run, RadioProtocol.seq_run,
        leSampleProtocol, localSampleProtocol_run, PMF.map_bind, PMF.bind_map, PMF.bind_map]
      rfl
    rw [hrun_le]
    let GoodSample (msg : V → Option ℕ) : Prop :=
      1 ≤ (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ∧
      (Finset.univ.filter fun v ↦ (msg v).isSome = true).card ≤ leCandBound n c ∧
      ∀ u v m, msg u = some m → msg v = some m → u = v
    have hstep2 : ∀ msg : V → Option ℕ, GoodSample msg →
        ((kern msg).toOuterMeasure failSet).toReal ≤ eps := by
      intro msg ⟨hC1, hCbd, hinj⟩
      dsimp only [kern, failSet, eps]
      rw [RadioProtocol.withCarry_run, PMF.map_comp, PMF.toOuterMeasure_map_apply]
      have hsub :
          ((fun out v ↦ leDecideElected (out v)) ∘
            (fun (out : V → Option ℕ) v ↦ (out v, msg v))) ⁻¹'
              {out | ¬ ∃! v : V, out v = true} ⊆
          {out : V → Option ℕ | ¬ ((∀ v m, out v = some m → ∃ u, msg u = some m) ∧
            (∀ v u, optLe (msg u) (out v)))} := by
        intro out hnot ⟨hsnd, hmax⟩
        apply hnot
        -- Extract unique maximum candidate `v*`:
        let M_set : Finset ℕ := Finset.univ.biUnion fun v ↦
          match msg v with | some m => {m} | none => ∅
        have hM_ne : M_set.Nonempty := by
          rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun v ↦
              (msg v).isSome = true).card) with ⟨u, hu⟩
          have his := (Finset.mem_filter.mp hu).2
          cases hmu : msg u with
          | none => simp [hmu] at his
          | some m => exact ⟨m, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hmu]⟩⟩
        let m_max : ℕ := M_set.max' hM_ne
        rcases Finset.mem_biUnion.mp (Finset.max'_mem M_set hM_ne) with ⟨vStar, _, hvStar_mem⟩
        have hvStar : msg vStar = some m_max := by
          cases hmv : msg vStar with
          | none => simp [hmv] at hvStar_mem
          | some m =>
            simp only [hmv, Finset.mem_singleton] at hvStar_mem
            exact congrArg some hvStar_mem.symm
        have hm_max_ge : ∀ u m, msg u = some m → m ≤ m_max := fun u m hu ↦
          Finset.le_max' M_set m (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hu]⟩)
        have hout_eq : ∀ v, out v = some m_max := fun v ↦ by
          have hge := hmax v vStar
          rw [hvStar] at hge
          cases hov : out v with
          | none =>
            rw [hov] at hge
            have hfalse := optGt_of_optLe (optGt_some_none m_max) hge
            rw [optGt_none_left] at hfalse; cases hfalse
          | some m =>
            rw [hov, optLe_some_iff] at hge
            rcases hsnd v m hov with ⟨u, hu⟩
            have hle := hm_max_ge u m hu
            have : m = m_max := le_antisymm hle hge
            rw [this]
        refine ⟨vStar, ?_, ?_⟩
        · simp [leDecideElected, hout_eq vStar, hvStar]
        · intro u hu
          simp only [Function.comp_def, leDecideElected, decide_eq_true_eq, hout_eq u] at hu
          exact hinj u vStar m_max hu.2.symm hvStar
      have h14 : (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
        have hsplit : (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) =
            (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
        have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg (le_of_lt hn_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; nlinarith only [hn2])
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hn2_le (by positivity)
      exact ((ENNReal.toReal_mono (compete_pmf_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)).trans
        (hok_c hconn hcardV hD hα msg hCbd)).trans h14
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      μSamp kern {msg | GoodSample msg} failSet (error := eps) heps
      (fun msg _ hgs ↦ hstep2 msg hgs)
    have hc : ({msg | GoodSample msg} : Set _)ᶜ = {msg | ¬ GoodSample msg} := rfl
    rw [hc] at hbind
    have hs1 : (μSamp.toOuterMeasure {msg | ¬ GoodSample msg}).toReal ≤
        (3 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := leSample_good_whp (V := V) hn hcardV (c := c)
    have hsum : ((μSamp.bind kern).toOuterMeasure failSet).toReal ≤
        (3 / 4 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) + eps :=
      hbind.trans (add_le_add hs1 le_rfl)
    dsimp only [eps] at hsum
    change ((μSamp.bind kern).toOuterMeasure failSet).toReal ≤ (n : ℝ) ^ (-(c : ℝ))
    linarith only [hsum]

end LeaderElection

section GrowthBoundedCorollaries

/-- Helper: under `IsGrowthBounded G C k` (`1 ≤ C`), `max 1 ⌈log_D (min ⌈C*(D+1)^k⌉ n)⌉` is
bounded by the `(C, k)`-dependent constant `⌈log C / log 2⌉ + 2 * k + 3`. -/
private theorem growthBounded_log_alpha_le {C : ℝ} {k n D : ℕ} (hC : 1 ≤ C) (hD1 : 1 ≤ D) :
    let α : ℕ := Nat.ceil (C * ((D : ℝ) + 1) ^ k)
    (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) ≤
      (Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3 := by
  intro α
  by_cases hD2 : 2 ≤ D
  · have hD_gt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos hD_gt1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hD2)
    have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
    have hα_pos : (0 : ℝ) < (α : ℝ) := by
      have h1 : (1 : ℝ) ≤ C * ((D : ℝ) + 1) ^ k :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
      exact lt_of_lt_of_le zero_lt_one (h1.trans (Nat.le_ceil _))
    have hα_le : (α : ℝ) ≤ 2 * C * ((D : ℝ) ^ (2 * k)) := by
      have hceil_lt : (α : ℝ) < C * ((D : ℝ) + 1) ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
      have hD1_sq : (D : ℝ) + 1 ≤ (D : ℝ) ^ (2 : ℕ) := by
        have hD2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
        nlinarith only [hD2R]
      have hpow : ((D : ℝ) + 1) ^ k ≤ (D : ℝ) ^ (2 * k) := by
        calc ((D : ℝ) + 1) ^ k ≤ ((D : ℝ) ^ (2 : ℕ)) ^ k :=
              pow_le_pow_left₀ (by positivity) hD1_sq k
          _ = (D : ℝ) ^ (2 * k) := by rw [← pow_mul]
      have hge1 : (1 : ℝ) ≤ C * (D : ℝ) ^ (2 * k) :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_of_lt hD_gt1))
      nlinarith only [hceil_lt, hpow, hC, hge1]
    have hlogb_le : Real.logb (D : ℝ) ((min α n : ℕ) : ℝ) ≤
        Real.log C / Real.log 2 + 2 * (k : ℝ) + 1 := by
      by_cases h0 : min α n = 0
      · simp only [h0, Nat.cast_zero, Real.logb_zero]; positivity
      · have hmin_le : ((min α n : ℕ) : ℝ) ≤ (α : ℝ) := by exact_mod_cast min_le_left α n
        have h1 : Real.logb (D : ℝ) ((min α n : ℕ) : ℝ) ≤
            Real.logb (D : ℝ) (2 * C * (D : ℝ) ^ (2 * k)) :=
          Real.logb_le_logb_of_le hD_gt1 (by exact_mod_cast Nat.pos_of_ne_zero h0)
            (hmin_le.trans hα_le)
        have h2 : Real.log (2 * C * (D : ℝ) ^ (2 * k)) =
            Real.log 2 + Real.log C + (2 * (k : ℝ)) * Real.log (D : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
        have hdiv : Real.logb (D : ℝ) (2 * C * (D : ℝ) ^ (2 * k)) =
            Real.log 2 / Real.log (D : ℝ) + Real.log C / Real.log (D : ℝ) + 2 * (k : ℝ) := by
          rw [Real.logb, h2, add_div, add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogD_pos)]
        have h2D : Real.log 2 / Real.log (D : ℝ) ≤ 1 := (div_le_one hlogD_pos).mpr hlog2_le
        have hCD : Real.log C / Real.log (D : ℝ) ≤ Real.log C / Real.log 2 :=
          div_le_div_of_nonneg_left hlogC_nn hlog2_pos hlog2_le
        linarith only [h1, hdiv, h2D, hCD]
    have hceil_le : (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)) : ℝ) ≤
        (Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 2 := by
      have hcast : ((Nat.ceil (Real.log C / Real.log 2) + 2 * k + 1 : ℕ) : ℝ) =
          (Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 1 := by push_cast; ring
      have hnat : Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)) ≤
          Nat.ceil (Real.log C / Real.log 2) + 2 * k + 1 := by
        refine Nat.ceil_le.mpr ?_
        rw [hcast]
        linarith only [hlogb_le, Nat.le_ceil (Real.log C / Real.log 2)]
      have hR : (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)) : ℝ) ≤
          ((Nat.ceil (Real.log C / Real.log 2) + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hcast] at hR; linarith only [hR]
    have h1_le : (1 : ℝ) ≤ (Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log C / Real.log 2)),
        Nat.cast_nonneg (α := ℝ) k]
    exact max_le h1_le (by linarith only [hceil_le])
  · have hDeq1 : D = 1 := by omega
    rw [hDeq1, Nat.cast_one, Real.logb, Real.log_one, div_zero, Nat.ceil_zero]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log C / Real.log 2)),
      Nat.cast_nonneg (α := ℝ) k]

/-- **Corollary `cor:leader-election` — Broadcasting on Growth-Bounded Graphs (`main.tex:435`)**:
On any connected `n`-vertex graph (`n ≥ 2`, `G.diam = D ≥ 1`) satisfying `IsGrowthBounded G C k`
(`1 ≤ C`), single-source broadcasting succeeds w.h.p. in `O_{C, k}(D + log^{O(1)} n)` rounds. -/
theorem cor_broadcasting_growthBounded.{u} (Msg : Type u) [LinearOrder Msg]
    (C : ℝ) (hC : 1 ≤ C) (k n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S : Type u) (R : Type) (M : Type u) (_ : Finite R)
      (P : RadioProtocol (Option Msg) S R M (Option Msg)) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * ((Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3) + 4) * (D : ℝ) +
          (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → IsGrowthBounded G C k →
        ∀ (s : V) (msg : Msg),
          ((P.run G (fun v ↦ if v = s then some msg else none) T).toOuterMeasure
            {out | ¬ ∀ v, out v = some msg}).toReal ≤
            (n : ℝ) ^ (-(c : ℝ)) := by
  let α : ℕ := Nat.ceil (C * ((D : ℝ) + 1) ^ k)
  rcases thm_broadcasting Msg n D α c hn hD1 hD_le with ⟨S, R, M, hR, P, T, hT, hok⟩
  refine ⟨S, R, M, hR, P, T, ?_, ?_⟩
  · have hlog := growthBounded_log_alpha_le (k := k) (n := n) hC hD1
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    nlinarith only [hT, hlog, hD0]
  · intro V _ _ G hconn hcardV hD hgb s msg
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hα_real : (G.indepNum : ℝ) ≤ (α : ℝ) := by
      have hgb_ind := indepNum_le_of_isGrowthBounded hconn hgb
      rw [hD] at hgb_ind
      exact hgb_ind.trans (Nat.le_ceil _)
    exact hok hconn hcardV hD (by exact_mod_cast hα_real) s msg

/-- **Corollary `cor:leader-election` — Leader Election on Growth-Bounded Graphs (`main.tex:435`)**:
On any connected `n`-vertex graph (`n ≥ 2`, `G.diam = D ≥ 1`) satisfying `IsGrowthBounded G C k`
(`1 ≤ C`), leader election succeeds w.h.p. in `O_{C, k}(D + log^{O(1)} n)` rounds. -/
theorem cor_leaderElection_growthBounded
    (C : ℝ) (hC : 1 ≤ C) (k n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S R M : Type) (_ : Finite R) (P : RadioProtocol Unit S R M Bool) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * ((Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3) + 3) * (D : ℝ) +
          2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → IsGrowthBounded G C k →
        ((P.run G (fun _ ↦ ()) T).toOuterMeasure
          {out | ¬ ∃! v : V, out v = true}).toReal ≤
          (n : ℝ) ^ (-(c : ℝ)) := by
  let α : ℕ := Nat.ceil (C * ((D : ℝ) + 1) ^ k)
  rcases thm_leaderElection n D α c hn hD1 hD_le with ⟨S, R, M, hR, P, T, hT, hok⟩
  refine ⟨S, R, M, hR, P, T, ?_, ?_⟩
  · have hlog := growthBounded_log_alpha_le (k := k) (n := n) hC hD1
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    nlinarith only [hT, hlog, hD0]
  · intro V _ G hconn hcardV hD hgb
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hα_real : (G.indepNum : ℝ) ≤ (α : ℝ) := by
      have hgb_ind := indepNum_le_of_isGrowthBounded hconn hgb
      rw [hD] at hgb_ind
      exact hgb_ind.trans (Nat.le_ceil _)
    exact hok hconn hcardV hD (by exact_mod_cast hα_real)

private theorem cor_broadcasting_leaderElection_growthBounded.{u} (Msg : Type u) [LinearOrder Msg]
    (C : ℝ) (hC : 1 ≤ C) (k n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3) + 4) *
          (D : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log C / Real.log 2) : ℝ) + 2 * (k : ℝ) + 3) + 3) *
          (D : ℝ) + 2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → IsGrowthBounded G C k →
        (∀ (s : V) (msg : Msg),
          ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
            {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
        ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
          {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  rcases cor_broadcasting_growthBounded Msg C hC k n D c hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, hTB, hokB⟩
  rcases cor_leaderElection_growthBounded C hC k n D c hn hD1 hD_le with
    ⟨SL, RL, ML, hRL, PL, TL, hTL, hokL⟩
  exact ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL,
    fun hconn hcardV hD hgb ↦ ⟨fun s msg ↦ hokB hconn hcardV hD hgb s msg,
      hokL hconn hcardV hD hgb⟩⟩

/-- Specialization of Corollary `cor:leader-election` (`main.tex:440`) to **unit disk graphs**:
both broadcasting and leader election run in `O(D + log^{O(1)} n)` rounds w.h.p. -/
theorem cor_broadcasting_leaderElection_unitDiskGraph.{u} (Msg : Type u) [LinearOrder Msg]
    (n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log 4 / Real.log 2) : ℝ) + 7) + 4) * (D : ℝ) +
        (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log 4 / Real.log 2) : ℝ) + 7) + 3) * (D : ℝ) +
        2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        ∀ (pos : V → EuclideanSpace ℝ (Fin 2)),
          Fintype.card V = n → G.diam = D → IsUnitDiskGraph G pos →
          (∀ (s : V) (msg : Msg),
            ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
              {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
          ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
            {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  rcases cor_broadcasting_leaderElection_growthBounded Msg 4 (by norm_num) 2 n D c hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL, hok⟩
  refine ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL,
    by norm_num at hTB ⊢; linarith, by norm_num at hTL ⊢; linarith,
    fun hconn _ hcardV hD hudg ↦ hok hconn hcardV hD (isGrowthBounded_of_isUnitDiskGraph hudg)⟩

/-- Specialization of Corollary `cor:leader-election` (`main.tex:440`) to **quasi unit disk graphs**
with parameters `0 < r ≤ R`. -/
theorem cor_broadcasting_leaderElection_quasiUnitDiskGraph.{u} (Msg : Type u) [LinearOrder Msg]
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((2 * R / r) ^ 2) / Real.log 2) : ℝ) + 7) + 4) *
          (D : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((2 * R / r) ^ 2) / Real.log 2) : ℝ) + 7) + 3) *
          (D : ℝ) + 2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        ∀ (pos : V → EuclideanSpace ℝ (Fin 2)),
          Fintype.card V = n → G.diam = D → IsQuasiUnitDiskGraph G pos r R →
          (∀ (s : V) (msg : Msg),
            ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
              {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
          ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
            {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  have hC1 : (1 : ℝ) ≤ (2 * R / r) ^ 2 :=
    one_le_pow₀ (by rw [le_div_iff₀ hr]; linarith)
  rcases cor_broadcasting_leaderElection_growthBounded Msg ((2 * R / r) ^ 2) hC1 2 n D c
      hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL, hok⟩
  refine ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL,
    by norm_num at hTB ⊢; linarith, by norm_num at hTL ⊢; linarith,
    fun hconn _ hcardV hD hqudg ↦
      hok hconn hcardV hD (isGrowthBounded_of_isQuasiUnitDiskGraph hqudg)⟩

/-- Specialization of Corollary `cor:leader-election` (`main.tex:440`) to
**undirected geometric radio networks** with range bounds `0 < rMin ≤ rMax`. -/
theorem cor_broadcasting_leaderElection_undirectedGeometricRadioNetwork.{u}
    (Msg : Type u) [LinearOrder Msg] {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrr : rMin ≤ rMax)
    (n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤
          (10 ^ 8 * ((Nat.ceil (Real.log ((2 * rMax / rMin) ^ 2) / Real.log 2) : ℝ) + 7) + 4) *
          (D : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤
          (10 ^ 8 * ((Nat.ceil (Real.log ((2 * rMax / rMin) ^ 2) / Real.log 2) : ℝ) + 7) + 3) *
          (D : ℝ) + 2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
        ∀ (pos : V → EuclideanSpace ℝ (Fin 2)) (range : V → ℝ),
          Fintype.card V = n → G.diam = D →
          IsUndirectedGeometricRadioNetwork G pos range rMin rMax →
          (∀ (s : V) (msg : Msg),
            ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
              {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
          ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
            {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  have hC1 : (1 : ℝ) ≤ (2 * rMax / rMin) ^ 2 :=
    one_le_pow₀ (by rw [le_div_iff₀ hrMin]; linarith)
  rcases cor_broadcasting_leaderElection_growthBounded Msg ((2 * rMax / rMin) ^ 2) hC1 2 n D c
      hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL, hok⟩
  refine ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL,
    by norm_num at hTB ⊢; linarith, by norm_num at hTL ⊢; linarith,
    fun hconn _ _ hcardV hD hgrn ↦
      hok hconn hcardV hD (isGrowthBounded_of_isUndirectedGeometricRadioNetwork hgrn)⟩

/-- Specialization of Corollary `cor:leader-election` (`main.tex:440`) to
**quasi unit ball graphs** (and hence **unit ball graphs**) in any `b`-doubling metric space. -/
theorem cor_broadcasting_leaderElection_quasiUnitBallGraph.{u} (Msg : Type u) [LinearOrder Msg]
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {b : ℕ} (hb : 1 ≤ b)
    (n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((4 * R / r) ^ Nat.clog 2 b * (b : ℝ)) /
          Real.log 2) : ℝ) + 2 * (Nat.clog 2 b : ℝ) + 3) + 4) *
          (D : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((4 * R / r) ^ Nat.clog 2 b * (b : ℝ)) /
          Real.log 2) : ℝ) + 2 * (Nat.clog 2 b : ℝ) + 3) + 3) *
          (D : ℝ) + 2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
        {G : SimpleGraph V}, G.Connected → IsDoublingMetricSpace X b →
        ∀ (pos : V → X),
          Fintype.card V = n → G.diam = D → IsQuasiUnitBallGraph G pos r R →
          (∀ (s : V) (msg : Msg),
            ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
              {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
          ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
            {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  have hC1 : (1 : ℝ) ≤ (4 * R / r) ^ Nat.clog 2 b * (b : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by rw [le_div_iff₀ hr]; linarith))
      (by exact_mod_cast hb)
  rcases cor_broadcasting_leaderElection_growthBounded Msg
      ((4 * R / r) ^ Nat.clog 2 b * (b : ℝ)) hC1 (Nat.clog 2 b) n D c hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL, hok⟩
  exact ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL,
    fun hconn hd _ hcardV hD hqubg ↦
      hok hconn hcardV hD (isGrowthBounded_of_isQuasiUnitBallGraph hb hd hqubg)⟩

/-- Specialization of Corollary `cor:leader-election` (`main.tex:440`) to **unit ball graphs** in
any `b`-doubling metric space. -/
theorem cor_broadcasting_leaderElection_unitBallGraph.{u} (Msg : Type u) [LinearOrder Msg]
    {b : ℕ} (hb : 1 ≤ b) (n D c : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (SB : Type u) (RB : Type) (MB : Type u) (_ : Finite RB)
      (PB : RadioProtocol (Option Msg) SB RB MB (Option Msg)) (TB : ℕ)
      (SL RL ML : Type) (_ : Finite RL)
      (PL : RadioProtocol Unit SL RL ML Bool) (TL : ℕ),
      (TB : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((4 : ℝ) ^ Nat.clog 2 b * (b : ℝ)) /
          Real.log 2) : ℝ) + 2 * (Nat.clog 2 b : ℝ) + 3) + 4) *
          (D : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      (TL : ℝ) ≤ (10 ^ 8 * ((Nat.ceil (Real.log ((4 : ℝ) ^ Nat.clog 2 b * (b : ℝ)) /
          Real.log 2) : ℝ) + 2 * (Nat.clog 2 b : ℝ) + 3) + 3) *
          (D : ℝ) + 2 * (uBase n (c + 2) : ℝ) ^ (404 : ℕ) + 7 ∧
      ∀ {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
        {G : SimpleGraph V}, G.Connected → IsDoublingMetricSpace X b →
        ∀ (pos : V → X),
          Fintype.card V = n → G.diam = D → IsUnitBallGraph G pos →
          (∀ (s : V) (msg : Msg),
            ((PB.run G (fun v ↦ if v = s then some msg else none) TB).toOuterMeasure
              {out | ¬ ∀ v, out v = some msg}).toReal ≤ (n : ℝ) ^ (-(c : ℝ))) ∧
          ((PL.run G (fun _ ↦ ()) TL).toOuterMeasure
            {out | ¬ ∃! v : V, out v = true}).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
  have hC1 : (1 : ℝ) ≤ (4 : ℝ) ^ Nat.clog 2 b * (b : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hb)
  rcases cor_broadcasting_leaderElection_growthBounded Msg
      ((4 : ℝ) ^ Nat.clog 2 b * (b : ℝ)) hC1 (Nat.clog 2 b) n D c hn hD1 hD_le with
    ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL, hok⟩
  exact ⟨SB, RB, MB, hRB, PB, TB, SL, RL, ML, hRL, PL, TL, hTB, hTL,
    fun hconn hd _ hcardV hD hubg ↦
      hok hconn hcardV hD (isGrowthBounded_of_isUnitBallGraph hb hd hubg)⟩

end GrowthBoundedCorollaries

section NonVacuityWitnesses

/-- Concrete 4-vertex path graph `P_4` (`0 — 1 — 2 — 3`) used as a non-degenerate finite connected
unit-disk witness (`|V| = 4`, `diam = 3`, `indepNum = 2`). -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

private theorem path4Graph_connected : path4Graph.Connected := by
  have h01 : path4Graph.Adj 0 1 := Or.inl rfl
  have h12 : path4Graph.Adj 1 2 := Or.inl rfl
  have h23 : path4Graph.Adj 2 3 := Or.inl rfl
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  have h0 : ∀ k : Fin 4, path4Graph.Reachable 0 k := fun k ↦ by
    fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (h0 i).symm.trans (h0 j)

/-- Unit-disk embedding of `P_4` at integer points `(0, 0), (1, 0), (2, 0), (3, 0)` in `ℝ²`. -/
noncomputable def path4Pos (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i.1 : ℝ), 0]

private theorem path4Graph_isUnitDiskGraph : IsUnitDiskGraph path4Graph path4Pos := by
  intro i j
  have hdist : dist (path4Pos i) (path4Pos j) = |(i.1 : ℝ) - (j.1 : ℝ)| := by
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, path4Pos, Real.dist_eq, Real.sqrt_sq_eq_abs]
  rw [hdist]
  fin_cases i <;> fin_cases j <;> norm_num [path4Graph]

private theorem path4Graph_diam : path4Graph.diam = 3 := by
  have hconn := path4Graph_connected
  have h01 : path4Graph.Adj 0 1 := Or.inl rfl
  have h12 : path4Graph.Adj 1 2 := Or.inl rfl
  have h23 : path4Graph.Adj 2 3 := Or.inl rfl
  have hle3 : ∀ i j : Fin 4, path4Graph.dist i j ≤ 3 := by
    have hstep : ∀ i j : Fin 4, i.1 ≤ j.1 → path4Graph.dist i j ≤ j.1 - i.1 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact le_of_eq (SimpleGraph.dist_self ..)
      all_goals try exact absurd hij (by decide)
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil)
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h01
          (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil))
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h01
          (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil)))
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h12
          (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil))
      · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil)
    intro i j
    by_cases h : i.1 ≤ j.1
    · exact (hstep i j h).trans (by omega)
    · rw [SimpleGraph.dist_comm]; exact (hstep j i (by omega)).trans (by omega)
  have hed_eq_coe : ∀ i j : Fin 4, (path4Graph.dist i j : ℕ∞) = path4Graph.edist i j := fun i j ↦
    ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn i j))
  have hed_le : path4Graph.ediam ≤ 3 := by
    rw [SimpleGraph.ediam_le_iff]
    intro i j
    rw [← hed_eq_coe i j]
    exact_mod_cast hle3 i j
  have hdist03 : 3 ≤ path4Graph.dist 0 3 := by
    by_contra hlt
    push Not at hlt
    rcases (hconn 0 3).exists_walk_length_eq_dist with ⟨p, hp⟩
    have hstep_val : ∀ {a b : Fin 4} (w : path4Graph.Walk a b), b.1 ≤ a.1 + w.length := by
      intro a b w
      induction w with
      | nil => simp
      | @cons u v z huv w' ih =>
        simp only [SimpleGraph.Walk.length_cons]
        rcases huv with h1 | h2 <;> omega
    have h3 := hstep_val p
    simp only [Fin.val_zero] at h3
    change 3 ≤ 0 + p.length at h3
    omega
  have hed_ge : (3 : ℕ∞) ≤ path4Graph.ediam := by
    calc (3 : ℕ∞) ≤ (path4Graph.dist 0 3 : ℕ∞) := by exact_mod_cast hdist03
      _ = path4Graph.edist 0 3 := hed_eq_coe 0 3
      _ ≤ path4Graph.ediam := SimpleGraph.edist_le_ediam
  have hed_eq : path4Graph.ediam = 3 := le_antisymm hed_le hed_ge
  rw [SimpleGraph.diam, hed_eq]; rfl

/-- Unconditional joint non-vacuity witness showing all hypotheses of `thm_compete`,
`thm_broadcasting`, `thm_leaderElection`, `cor_broadcasting_growthBounded`,
`cor_leaderElection_growthBounded`, and `cor_broadcasting_leaderElection_unitDiskGraph` are jointly
inhabited on the concrete 4-vertex unit-disk path graph `P_4`. -/
theorem witness_path4_nonvacuous :
    path4Graph.Connected ∧
    Fintype.card (Fin 4) = 4 ∧
    path4Graph.diam = 3 ∧
    path4Graph.indepNum ≤ 2 ∧
    IsUnitDiskGraph path4Graph path4Pos ∧
    IsGrowthBounded path4Graph 4 2 := by
  refine ⟨path4Graph_connected, Fintype.card_fin 4, path4Graph_diam, ?_,
    path4Graph_isUnitDiskGraph, isGrowthBounded_of_isUnitDiskGraph path4Graph_isUnitDiskGraph⟩
  obtain ⟨S, hS⟩ := path4Graph.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  have h01 : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := fun ⟨h0, h1⟩ ↦
    hS.isIndepSet h0 h1 (by decide) (Or.inl rfl)
  have h23 : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun ⟨h2, h3⟩ ↦
    hS.isIndepSet h2 h3 (by decide) (Or.inl rfl)
  have hsub : S ⊆ ({0, 1} : Finset (Fin 4)) ∪ {2, 3} := by
    intro x _; fin_cases x <;> simp
  have hcard_le : S.card ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := by
    calc S.card = (S ∩ ({0, 1} ∪ {2, 3})).card := by
          rw [Finset.inter_eq_left.mpr hsub]
      _ = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card := by rw [Finset.inter_union_distrib_left]
      _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := Finset.card_union_le _ _
  have hc1 : (S ∩ {0, 1}).card ≤ 1 := by
    by_cases h0 : (0 : Fin 4) ∈ S
    · have h1 : (1 : Fin 4) ∉ S := fun h1 ↦ h01 ⟨h0, h1⟩
      have heq : S ∩ {0, 1} = {0} := by ext x; fin_cases x <;> simp [h0, h1]
      rw [heq]; simp
    · have hsub1 : S ∩ {0, 1} ⊆ {1} := by intro x hx; fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub1).trans (by simp)
  have hc2 : (S ∩ {2, 3}).card ≤ 1 := by
    by_cases h2 : (2 : Fin 4) ∈ S
    · have h3 : (3 : Fin 4) ∉ S := fun h3 ↦ h23 ⟨h2, h3⟩
      have heq : S ∩ {2, 3} = {2} := by ext x; fin_cases x <;> simp [h2, h3]
      rw [heq]; simp
    · have hsub2 : S ∩ {2, 3} ⊆ {3} := by intro x hx; fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub2).trans (by simp)
  omega

end NonVacuityWitnesses

end Papers.arxiv_2303_16832
