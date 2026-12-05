module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.Screening
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Reduction and Shannon Strong Converse for NBS (Section 5)

Formalizes the communication reduction and strong converse lower bounds in Section 5 of Lucas
Gretta and Eric Price, *Sharp Noisy Binary Search with Monotonic Probabilities*
(`arXiv:2311.00840`):

* **Lemma `red:fromcom`** (`reduction_from_communication`): reduces fixed-budget noisy binary search
  over `fixedNoiseProbs` to interactive feedback communication with shared randomness over the
  `(τ, ε)`-binary asymmetric channel (`bacChannel`).
* **Repaired Lemma `shannonconverse`** (`shannonStrongConverse_bac_feedback`): unconditional
  Shannon strong converse for feedback communication with shared randomness over the
  `(τ, ε)`-BAC at any rate `R = lg M / m > C_{τ, ε}` (with blocklength `m`, repairing the paper's
  `n`-vs-blocklength substitution).
* **Repaired Theorem `thm:ipnbslowerboundrevised`** (`strongConverse_repaired`): sharp high-
  probability query lower bound `(1 - γ) lg(n - 1) / C_{τ, ε}` with probability at least
  `1 - δ - (n - 1)^{-γ/2} - exp(-γ² lg(n - 1) / 272)` (for all `ε ≤ min(τ, 1 - τ) / 2`).
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Lemma `red:fromcom`: Reduction from Fixed-Budget NBS to Feedback Communication -/

/-- Follow a deterministic query tree along a list of observed coin flip outcomes. -/
public def QueryTree.follow {n : ℕ} {α : Type*} :
    QueryTree n α → List Bool → QueryTree n α
  | .done a, _ => .done a
  | t, [] => t
  | .query _ f0 f1, b :: bs => (if b then f1 else f0).follow bs

/-- Convert a deterministic query tree of depth `≤ m` into a deterministic `m`-round feedback code
for communicating `xStar : Fin (n - 1)` over the `(τ, ε)`-BAC. -/
public def treeToFeedbackCode {n m : ℕ} (hn : 2 ≤ n) (t : QueryTree n (Fin (n - 1))) :
    FeedbackCode (n - 1) m where
  encode k _ xStar hist :=
    match t.follow (List.ofFn hist) with
    | .done _ => false
    | .query c _ _ => decide (xStar.1 < c.1)
  decode y :=
    match t.follow (List.ofFn y) with
    | .done a => a
    | .query _ _ _ => ⟨0, by omega⟩

private def FeedbackCode.shift {M m : ℕ} (C : FeedbackCode M (m + 1)) (b : Bool) :
    FeedbackCode M m where
  encode k hk x h := C.encode (k + 1) (Nat.succ_lt_succ hk) x (Fin.cons b h)
  decode y := C.decode (Fin.cons b y)

private theorem FeedbackCode.transcriptPrefixPMF_succ_eq_cons {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M (m + 1)) (x : Fin M) :
    ∀ (k : ℕ) (hk : k + 1 ≤ m + 1),
      C.transcriptPrefixPMF W x (k + 1) hk =
        (W (C.encode 0 (Nat.zero_lt_succ m) x Fin.elim0)).bind fun b =>
          ((C.shift b).transcriptPrefixPMF W x k (Nat.le_of_succ_le_succ hk)).map (Fin.cons b)
  | 0, hk => by
    rw [FeedbackCode.transcriptPrefixPMF_succ, FeedbackCode.transcriptPrefixPMF_zero,
      PMF.pure_bind]
    simp only [FeedbackCode.transcriptPrefixPMF_zero, PMF.map, PMF.pure_bind, Function.comp_def]
    congr 1
    funext b
    congr 1
    funext i
    fin_cases i
    simp [Fin.snoc]
  | k + 1, hk => by
    rw [FeedbackCode.transcriptPrefixPMF_succ,
      FeedbackCode.transcriptPrefixPMF_succ_eq_cons W C x k (Nat.le_of_succ_le hk),
      PMF.bind_bind]
    congr 1
    funext b
    rw [FeedbackCode.transcriptPrefixPMF_succ, PMF.bind_map, PMF.map_bind]
    congr 1
    funext h
    rw [PMF.map_comp]
    have hfun : (fun y : Bool => Fin.snoc (α := fun _ => Bool) (Fin.cons b h) y) =
        Fin.cons b ∘ (fun y : Bool => Fin.snoc (α := fun _ => Bool) h y) := by
      funext y i
      change Fin.snoc (α := fun _ => Bool) (Fin.cons b h) y i =
        Fin.cons (α := fun _ => Bool) b (Fin.snoc (α := fun _ => Bool) h y) i
      cases i using Fin.cases with
      | zero => simp [Fin.snoc]
      | succ j =>
        cases j using Fin.lastCases with
        | last => simp [Fin.snoc]
        | cast r =>
          simp [Fin.snoc, show ∀ h, r.castSucc.succ.castPred h = r.succ from
            fun _ => Fin.ext (by simp)]
    simp only [Function.comp_apply, FeedbackCode.shift]
    rw [← hfun]

private theorem FeedbackCode.transcriptPMF_succ_eq_cons {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M (m + 1)) (x : Fin M) :
    C.transcriptPMF W x =
      (W (C.encode 0 (Nat.zero_lt_succ m) x Fin.elim0)).bind fun b =>
        ((C.shift b).transcriptPMF W x).map (Fin.cons b) := by
  simp_rw [FeedbackCode.transcriptPMF_eq_prefix]
  exact FeedbackCode.transcriptPrefixPMF_succ_eq_cons W C x m le_rfl

private theorem treeToFeedbackCode_decode_map {n : ℕ} (hn : 2 ≤ n) {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) :
    ∀ (m : ℕ) (t : QueryTree n (Fin (n - 1))),
      t.depth ≤ m →
      ((treeToFeedbackCode (m := m) hn t).transcriptPMF
          (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar).map
        (treeToFeedbackCode (m := m) hn t).decode =
        t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)
  | 0, .done a, _ => by
    rw [FeedbackCode.transcriptPMF_eq_prefix, FeedbackCode.transcriptPrefixPMF_zero,
      QueryTree.run_done]
    simp [PMF.map, treeToFeedbackCode, QueryTree.follow]
  | 0, .query _ _ _, hd => by
    simp only [QueryTree.depth_query] at hd; omega
  | m + 1, .done a, _ => by
    rw [FeedbackCode.transcriptPMF_succ_eq_cons, PMF.map_bind]
    have hshift : ∀ b, (treeToFeedbackCode (m := m + 1) hn (.done a)).shift b =
        treeToFeedbackCode (m := m) hn (.done a) := by
      intro b; ext k hk x h <;> simp [FeedbackCode.shift, treeToFeedbackCode, QueryTree.follow]
    have heq : ∀ b, ((((treeToFeedbackCode (m := m + 1) hn (.done a)).shift b).transcriptPMF
        (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar).map (Fin.cons b)).map
        (treeToFeedbackCode (m := m + 1) hn (.done a)).decode = PMF.pure a := by
      intro b
      rw [PMF.map_comp]
      change (((treeToFeedbackCode (m := m + 1) hn (.done a)).shift b).transcriptPMF
          (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar).map
          ((treeToFeedbackCode (m := m + 1) hn (.done a)).shift b).decode = PMF.pure a
      rw [hshift b]
      simpa using treeToFeedbackCode_decode_map hn hτ0 hτ1 hε0 hε xStar m (.done a) (by simp)
    simp_rw [heq]
    simp [PMF.bind_const]
  | m + 1, .query c f0 f1, hd => by
    rw [FeedbackCode.transcriptPMF_succ_eq_cons, PMF.map_bind]
    have henc0 : (treeToFeedbackCode (m := m + 1) hn (.query c f0 f1)).encode 0
        (Nat.zero_lt_succ m) xStar Fin.elim0 = decide (xStar.1 < c.1) := by
      simp [treeToFeedbackCode, QueryTree.follow]
    rw [henc0, bacChannel_decide_eq_coin hτ0 hτ1 hε0 hε xStar c, QueryTree.run_query]
    congr 1
    funext b
    rw [PMF.map_comp]
    have hshift : (treeToFeedbackCode (m := m + 1) hn (.query c f0 f1)).shift b =
        treeToFeedbackCode (m := m) hn (if b then f1 else f0) := by
      ext k hk x h
      · simp [FeedbackCode.shift, treeToFeedbackCode, List.ofFn_succ, QueryTree.follow]
      · simp [FeedbackCode.shift, treeToFeedbackCode, List.ofFn_succ, QueryTree.follow]
    change (((treeToFeedbackCode (m := m + 1) hn (.query c f0 f1)).shift b).transcriptPMF
        (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar).map
        ((treeToFeedbackCode (m := m + 1) hn (.query c f0 f1)).shift b).decode = _
    rw [hshift]
    simp only [QueryTree.depth_query] at hd
    cases b
    · simpa using treeToFeedbackCode_decode_map hn hτ0 hτ1 hε0 hε xStar m f0 (by omega)
    · simpa using treeToFeedbackCode_decode_map hn hτ0 hτ1 hε0 hε xStar m f1 (by omega)

/-- **Lemma `red:fromcom`** (Section 5): any randomized noisy binary search algorithm `A` on `n`
coins with worst-case query depth `≤ m` induces a shared-randomness `m`-round feedback
communication protocol over the `(τ, ε)`-BAC for `n - 1` messages whose error probability on every
message `xStar` equals `1 - A.successProb (fixedNoiseProbs ... xStar) τ ε`. -/
theorem reduction_from_communication {n m : ℕ} (hn : 2 ≤ n) {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (A : RandQueryAlg n (Fin (n - 1))) (hdepth : A.maxDepth ≤ m) :
    ∃ P : SharedRandFeedbackProtocol (n - 1) m,
      ∀ xStar : Fin (n - 1),
        P.errorProbOn (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar =
          1 - A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε := by
  let P : SharedRandFeedbackProtocol (n - 1) m :=
    { dist := A.dist.map (treeToFeedbackCode (m := m) hn)
      finite_support := (A.finite_support.image _).subset fun C hC => by
        rw [PMF.mem_support_map_iff] at hC
        rcases hC with ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩ }
  refine ⟨P, fun xStar => ?_⟩
  set W := bacChannel τ ε hτ0 hτ1 hε0 hε
  set p := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar
  have hlaw : P.dist.bind (fun C => (C.transcriptPMF W xStar).map C.decode) = A.run p := by
    simp only [P, PMF.bind_map, Function.comp_def]
    rw [RandQueryAlg.run_eq_bind]
    refine PMF.ext fun a => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun t => ?_
    by_cases ht : t ∈ A.dist.support
    · have hdt : t.depth ≤ m := (A.depth_le_maxDepth ht).trans hdepth
      rw [treeToFeedbackCode_decode_map hn hτ0 hτ1 hε0 hε xStar m t hdt]
    · rw [(A.dist.apply_eq_zero_iff t).2 ht, zero_mul, zero_mul]
  rw [SharedRandFeedbackProtocol.errorProbOn_eq, hlaw]
  have hcompl := toOuterMeasure_toReal_add_compl (A.run p) {x' : Fin (n - 1) | x' = xStar}
  have hset1 : ({x' : Fin (n - 1) | x' = xStar})ᶜ = {x' | x' ≠ xStar} := rfl
  rw [hset1] at hcompl
  have hsucc : A.successProb p τ ε = ((A.run p).toOuterMeasure {x' | x' = xStar}).toReal := by
    rw [RandQueryAlg.successProb_eq, RandQueryAlg.run_eq, PMF.toOuterMeasure_map_apply]
    congr 2
    ext ⟨x', _⟩
    exact isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε xStar x'
  linarith

/-! ### Repaired Lemma `shannonconverse`: Unconditional Strong Converse for the `(τ, ε)`-BAC -/

private noncomputable def bacOptOutputPMF (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) : PMF Bool :=
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 (by linarith) (by linarith)
  coin ⟨τ + (2 * bacOptQ τ ε - 1) * ε, by constructor <;> nlinarith [hq.1, hq.2]⟩

private noncomputable def bacOptOutputProdPMF (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) :
    (t : ℕ) → PMF (Fin t → Bool)
  | 0 => PMF.pure Fin.elim0
  | t + 1 =>
      (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε t).bind fun h =>
        (bacOptOutputPMF τ ε hτ0 hτ1 hε0 hε).map (Fin.snoc h)

private noncomputable def infoDensityPrefix {M m : ℕ} (C : FeedbackCode M m) (x : Fin M)
    (τ ε : ℝ) : (t : ℕ) → t ≤ m → (Fin t → Bool) → ℝ
  | 0, _, _ => 0
  | t + 1, ht, y =>
      infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) (Fin.init y) +
        Real.logb 2 (dFactor τ ε (y (Fin.last t)) (!(C.encode t ht x (Fin.init y))))

private theorem bacChannel_eq_dFactor_mul_optOutput (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) (x y : Bool) :
    (bacChannel τ ε hτ0 hτ1 hε0 hε x y).toReal =
      dFactor τ ε y (!x) * (bacOptOutputPMF τ ε hτ0 hτ1 hε0 hε y).toReal := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 (by linarith) (by linarith)
  have hp1 : 0 < τ + (2 * bacOptQ τ ε - 1) * ε := by nlinarith [hq.1, hq.2]
  have hp0 : 0 < 1 - τ - (2 * bacOptQ τ ε - 1) * ε := by nlinarith [hq.1, hq.2]
  have hp0' : 1 - (τ + (2 * bacOptQ τ ε - 1) * ε) = 1 - τ - (2 * bacOptQ τ ε - 1) * ε := by ring
  cases x <;> cases y <;>
    simp only [bacChannel_apply_toReal, bacOptOutputPMF, coin_apply_toReal, Bool.not_false,
      Bool.not_true, dFactor_false_false, dFactor_false_true, dFactor_true_false,
      dFactor_true_true, ↓reduceIte, Bool.false_eq_true]
  · rw [hp0', div_mul_cancel₀ _ hp0.ne']; ring
  · exact (div_mul_cancel₀ _ hp1.ne').symm
  · rw [hp0', div_mul_cancel₀ _ hp0.ne']; ring
  · exact (div_mul_cancel₀ _ hp1.ne').symm

private theorem bind_snoc_apply {t : ℕ} (μ : PMF (Fin t → Bool)) (ν : (Fin t → Bool) → PMF Bool)
    (y : Fin (t + 1) → Bool) :
    (μ.bind fun h => (ν h).map (Fin.snoc h)) y =
      μ (Fin.init y) * ν (Fin.init y) (y (Fin.last t)) := by
  rw [PMF.bind_apply, tsum_eq_single (Fin.init y)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (y (Fin.last t))]
    · have hsnoc : Fin.snoc (Fin.init y) (y (Fin.last t)) = y := Fin.snoc_init_self y
      simp [hsnoc]
    · intro b hb
      have hne : y ≠ Fin.snoc (Fin.init y) b := by
        intro heq
        apply hb
        have := congrFun heq (Fin.last t)
        simpa [Fin.snoc_last] using this.symm
      simp [hne]
  · intro h hh
    have hzero : ((ν h).map (Fin.snoc h)) y = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro b
      have hne : y ≠ Fin.snoc h b := by
        intro heq
        apply hh
        have := congrArg Fin.init heq
        simpa [Fin.init_snoc] using this.symm
      simp [hne]
    rw [hzero, mul_zero]

private theorem transcriptPrefixPMF_eq_pow_mul_optOutput {M m : ℕ} (C : FeedbackCode M m)
    (x : Fin M) {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    ∀ (t : ℕ) (ht : t ≤ m) (y : Fin t → Bool),
      ((C.transcriptPrefixPMF (bacChannel τ ε hτ0 hτ1 hε0 hε) x t ht) y).toReal =
        (2 : ℝ) ^ (infoDensityPrefix C x τ ε t ht y) *
          (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε t y).toReal
  | 0, ht, y => by
    have hy : y = Fin.elim0 := funext fun i => i.elim0
    subst hy
    simp [FeedbackCode.transcriptPrefixPMF_zero, bacOptOutputProdPMF, infoDensityPrefix]
  | t + 1, ht, y => by
    have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : ε ≤ (1 - τ) / 2 :=
      hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    rw [FeedbackCode.transcriptPrefixPMF_succ, bind_snoc_apply, ENNReal.toReal_mul]
    rw [bacOptOutputProdPMF, bind_snoc_apply, ENNReal.toReal_mul]
    rw [transcriptPrefixPMF_eq_pow_mul_optOutput C x hτ0 hτ1 hε0 hε t (Nat.le_of_succ_le ht)
      (Fin.init y)]
    rw [bacChannel_eq_dFactor_mul_optOutput τ ε hτ0 hτ1 hε0 hε]
    rw [infoDensityPrefix, Real.rpow_add zero_lt_two]
    have hdpos : 0 < dFactor τ ε (y (Fin.last t)) (!(C.encode t ht x (Fin.init y))) :=
      dFactor_pos hε0 (by linarith) (by linarith) _ _
    rw [Real.rpow_logb zero_lt_two (by norm_num) hdpos]
    ring

private theorem bac_one_step_info_mgf {τ ε s : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hs : 0 ≤ s) (x : Bool) :
    ∑ b : Bool, (bacChannel τ ε hτ0 hτ1 hε0 hε x b).toReal *
        Real.exp (s * (Real.logb 2 (dFactor τ ε b (!x)) - bacCapacity τ ε)) ≤
      Real.exp ((34 * bacCapacity τ ε / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hεl : ε < τ := by linarith
  have hεr : ε < 1 - τ := by linarith
  let Wx := bacChannel τ ε hτ0 hτ1 hε0 hε x
  let f : Bool → ℝ := fun b => Real.logb 2 (dFactor τ ε b (!x))
  have hmean : ∑ b : Bool, (Wx b).toReal * f b = bacCapacity τ ε := by
    cases x
    · simp only [Fintype.sum_bool, Wx, bacChannel_apply_toReal, f, Bool.not_false]
      have hkl := bacCapacity_eq_kl_low hτ1 hε0 hεl
      linarith [show 1 - (τ - ε) = 1 - τ + ε by ring]
    · simp only [Fintype.sum_bool, Wx, bacChannel_apply_toReal, f, Bool.not_true]
      have hkl := bacCapacity_eq_kl_high hτ0 hε0 hεr
      linarith [show 1 - (τ + ε) = 1 - τ - ε by ring]
  have hrange : |f true - f false| ≤ 3 * ε / (τ * (1 - τ)) := by
    have hord := dFactor_ordering hτ0 hτ1 hε0 hεl hεr
    have hdpos := fun a b => dFactor_pos hε0 hεl hεr a b
    cases x
    · have hle : f true ≤ f false := by
        dsimp [f]
        exact Real.logb_le_logb_of_le one_lt_two (hdpos true true)
          (hord.2.2.1.le.trans hord.2.1.le)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      exact logb_d01_sub_logb_d11_le hτ0 hτ1 hε0 hε
    · have hle : f false ≤ f true := by
        dsimp [f]
        exact Real.logb_le_logb_of_le one_lt_two (hdpos false false)
          (hord.1.le.trans hord.2.2.2.le)
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      exact logb_d10_sub_logb_d00_le hτ0 hτ1 hε0 hε
  have hrange3 : |f true - f false| ≤ 3 :=
    hrange.trans (by
      have := eps_div_tau_mul_one_sub_tau_le_one hτ0 hτ1 hε
      linarith [show 3 * ε / (τ * (1 - τ)) = 3 * (ε / (τ * (1 - τ))) by ring])
  set pX : ℝ := (Wx true).toReal
  have hpX_eq : (Wx false).toReal = 1 - pX := by
    cases x <;> simp [pX, Wx, bacChannel_apply_toReal]
  have hpX_I : pX ∈ Set.Icc (τ - ε) (τ + ε) := by
    cases x <;> simp only [pX, Wx, bacChannel_apply_toReal,
      Set.mem_Icc] <;> constructor <;> linarith
  have hpX0 : 0 ≤ pX := by linarith [hpX_I.1]
  have hpX1 : pX ≤ 1 := by linarith [hpX_I.2]
  have hmean' : pX * f true + (1 - pX) * f false = bacCapacity τ ε := by
    rw [← hmean, Fintype.sum_bool, hpX_eq]
  have hupper : ∀ b ∈ Wx.support, f b - ∑ a, (Wx a).toReal * f a ≤ 3 := by
    intro b _
    rw [hmean, ← hmean']
    have hab := abs_le.1 hrange3
    cases b
    · have : f false - (pX * f true + (1 - pX) * f false) = pX * (f false - f true) := by ring
      rw [this]; nlinarith
    · have : f true - (pX * f true + (1 - pX) * f false) = (1 - pX) * (f true - f false) := by ring
      rw [this]; nlinarith
  have hvar : ∑ b : Bool, (Wx b).toReal * (f b - ∑ a, (Wx a).toReal * f a) ^ 2 ≤
      34 * bacCapacity τ ε := by
    rw [hmean, ← hmean', Fintype.sum_bool, hpX_eq]
    have hveq : pX * (f true - (pX * f true + (1 - pX) * f false)) ^ 2 +
        (1 - pX) * (f false - (pX * f true + (1 - pX) * f false)) ^ 2 =
        pX * (1 - pX) * (f true - f false) ^ 2 := by ring
    rw [hveq]
    have hp_prod : pX * (1 - pX) ≤ (9 / 4 : ℝ) * (τ * (1 - τ)) := by
      have ha : pX ≤ (3 / 2) * τ := by linarith [hpX_I.2]
      have hb : 1 - pX ≤ (3 / 2) * (1 - τ) := by linarith [hpX_I.1]
      nlinarith
    have hsq : (f true - f false) ^ 2 ≤ (3 * ε / (τ * (1 - τ))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrange 2
    have hden : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.2 hτ1)
    have hstep1 : pX * (1 - pX) * (f true - f false) ^ 2 ≤
        (81 / 4 : ℝ) * (ε ^ 2 / (τ * (1 - τ))) := by
      calc pX * (1 - pX) * (f true - f false) ^ 2
          ≤ (9 / 4 : ℝ) * (τ * (1 - τ)) * (3 * ε / (τ * (1 - τ))) ^ 2 :=
            mul_le_mul hp_prod hsq (sq_nonneg _) (by positivity)
        _ = (81 / 4 : ℝ) * (ε ^ 2 / (τ * (1 - τ))) := by field_simp [hden.ne']; ring
    have hcaplo := bacCapacity_lower_bound hτ0 hτ1 hε0 hε
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2_lt : Real.log 2 < 5 / 6 := log_two_lt_five_sixths
    have hcap_eq : 2 * Real.log 2 * (ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ))) =
        ε ^ 2 / (τ * (1 - τ)) := by field_simp [hl2_pos.ne', hden.ne']
    have hle2 : ε ^ 2 / (τ * (1 - τ)) ≤ 2 * Real.log 2 * bacCapacity τ ε := by
      rw [← hcap_eq]; exact mul_le_mul_of_nonneg_left hcaplo (by positivity)
    have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
    nlinarith
  have hben := sum_mul_exp_sub_mean_le_bennett Wx f (b := 3) (v := 34 * bacCapacity τ ε)
    (by norm_num) hupper hvar hs
  rw [hmean, mul_comm s 3] at hben
  exact hben

private theorem infoDensityPrefix_mgf_le {M m : ℕ} (C : FeedbackCode M m) (x : Fin M)
    {τ ε s : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hs : 0 ≤ s) :
    ∀ (t : ℕ) (ht : t ≤ m),
      ∑ y : Fin t → Bool,
          ((C.transcriptPrefixPMF (bacChannel τ ε hτ0 hτ1 hε0 hε) x t ht) y).toReal *
            Real.exp (s * (infoDensityPrefix C x τ ε t ht y - (t : ℝ) * bacCapacity τ ε)) ≤
        Real.exp ((t : ℝ) * ((34 * bacCapacity τ ε / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)))
  | 0, ht => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim y Fin.elim0
    rw [huniv, Finset.sum_singleton]
    simp [FeedbackCode.transcriptPrefixPMF_zero, infoDensityPrefix]
  | t + 1, ht => by
    set W := bacChannel τ ε hτ0 hτ1 hε0 hε
    set cap := (34 * bacCapacity τ ε / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)
    let e : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun y => (Fin.init y, y (Fin.last t))
        left_inv := fun ⟨h, b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun y => Fin.snoc_init_self y }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ h : Fin t → Bool,
        ∑ b : Bool,
            ((C.transcriptPrefixPMF W x (t + 1) ht) (Fin.snoc h b)).toReal *
              Real.exp (s * (infoDensityPrefix C x τ ε (t + 1) ht (Fin.snoc h b) -
                ((t + 1 : ℕ) : ℝ) * bacCapacity τ ε)) ≤
          ((C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)) h).toReal *
            Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h -
              (t : ℝ) * bacCapacity τ ε)) * Real.exp cap := by
      intro h
      have hterm : ∀ b : Bool,
          ((C.transcriptPrefixPMF W x (t + 1) ht) (Fin.snoc h b)).toReal *
            Real.exp (s * (infoDensityPrefix C x τ ε (t + 1) ht (Fin.snoc h b) -
              ((t + 1 : ℕ) : ℝ) * bacCapacity τ ε)) =
          (((C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)) h).toReal *
            Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h -
              (t : ℝ) * bacCapacity τ ε))) *
          ((W (C.encode t ht x h) b).toReal *
            Real.exp (s * (Real.logb 2 (dFactor τ ε b (!(C.encode t ht x h))) -
              bacCapacity τ ε))) := by
        intro b
        rw [FeedbackCode.transcriptPrefixPMF_succ, bind_snoc_apply, ENNReal.toReal_mul,
          Fin.init_snoc, Fin.snoc_last]
        rw [infoDensityPrefix, Fin.init_snoc, Fin.snoc_last]
        have hexp : Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h +
              Real.logb 2 (dFactor τ ε b (!(C.encode t ht x h))) -
              ((t + 1 : ℕ) : ℝ) * bacCapacity τ ε)) =
            Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h -
              (t : ℝ) * bacCapacity τ ε)) *
            Real.exp (s * (Real.logb 2 (dFactor τ ε b (!(C.encode t ht x h))) -
              bacCapacity τ ε)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (bac_one_step_info_mgf hτ0 hτ1 hε0 hε hs (C.encode t ht x h))
        (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    calc ∑ h : Fin t → Bool, ∑ b : Bool,
            ((C.transcriptPrefixPMF W x (t + 1) ht) (Fin.snoc h b)).toReal *
              Real.exp (s * (infoDensityPrefix C x τ ε (t + 1) ht (Fin.snoc h b) -
                ((t + 1 : ℕ) : ℝ) * bacCapacity τ ε))
        ≤ ∑ h : Fin t → Bool,
            ((C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)) h).toReal *
              Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h -
                (t : ℝ) * bacCapacity τ ε)) * Real.exp cap :=
          Finset.sum_le_sum fun h _ => hinner h
      _ = (∑ h : Fin t → Bool,
            ((C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)) h).toReal *
              Real.exp (s * (infoDensityPrefix C x τ ε t (Nat.le_of_succ_le ht) h -
                (t : ℝ) * bacCapacity τ ε))) * Real.exp cap := by
          rw [← Finset.sum_mul]
      _ ≤ Real.exp ((t : ℝ) * cap) * Real.exp cap :=
          mul_le_mul_of_nonneg_right
            (infoDensityPrefix_mgf_le C x hτ0 hτ1 hε0 hε hs t (Nat.le_of_succ_le ht))
            (Real.exp_pos _).le
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * cap) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem feedbackCode_strongConverse {M m : ℕ} (hM : 2 ≤ M) (hm : 1 ≤ m)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hR : bacCapacity τ ε < Real.logb 2 (M : ℝ) / (m : ℝ))
    (C : FeedbackCode M m) :
    let W := bacChannel τ ε hτ0 hτ1 hε0 hε
    let R := Real.logb 2 (M : ℝ) / (m : ℝ)
    let cap := bacCapacity τ ε
    1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
        Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) ≤
      (∑ x : Fin M, C.errorProbOn W x) / (M : ℝ) := by
  classical
  set W := bacChannel τ ε hτ0 hτ1 hε0 hε
  set R := Real.logb 2 (M : ℝ) / (m : ℝ)
  set cap := bacCapacity τ ε
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hcpos : 0 < cap := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hRgt : cap < R := hR
  have hRpos : 0 < R := hcpos.trans hRgt
  set θ : ℝ := (m : ℝ) * (R + cap) / 2
  set dev : ℝ := (m : ℝ) * (R - cap) / 2
  have hdev_pos : 0 < dev := by dsimp [dev]; have : 0 < R - cap := sub_pos.2 hRgt; positivity
  set v : ℝ := (m : ℝ) * (34 * cap)
  have hv_pos : 0 < v := by dsimp [v]; positivity
  -- Step 1: Bound `Pr[I_m(x, Y) > θ | x]` via Bennett + Bernstein for each `x`
  have htail : ∀ x : Fin M,
      ∑ y : Fin m → Bool,
        (if θ < infoDensityPrefix C x τ ε m le_rfl y then
          ((C.transcriptPMF W x) y).toReal else 0) ≤
        Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
    intro x
    have hlap := Cslib.Probability.bennett_laplace_exponent_eq (b := 3) (v := v) (ε := dev)
      (by norm_num) hv_pos hdev_pos.le
    set s : ℝ := Real.log (1 + 3 * dev / v) / 3
    have hs_nn : 0 ≤ s := div_nonneg (Real.log_nonneg
      (by linarith [show (0 : ℝ) ≤ 3 * dev / v by positivity])) (by norm_num)
    have hmgf := infoDensityPrefix_mgf_le C x hτ0 hτ1 hε0 hε hs_nn m le_rfl
    have hmarkov : (∑ y : Fin m → Bool,
          if θ < infoDensityPrefix C x τ ε m le_rfl y then
            ((C.transcriptPMF W x) y).toReal else 0) * Real.exp (s * dev) ≤
        Real.exp ((v / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) := by
      rw [Finset.sum_mul]
      have hle : ∑ y : Fin m → Bool,
            (if θ < infoDensityPrefix C x τ ε m le_rfl y then
              ((C.transcriptPMF W x) y).toReal else 0) * Real.exp (s * dev) ≤
          ∑ y : Fin m → Bool, ((C.transcriptPMF W x) y).toReal *
            Real.exp (s * (infoDensityPrefix C x τ ε m le_rfl y - (m : ℝ) * cap)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : θ < infoDensityPrefix C x τ ε m le_rfl y
        · simp only [hy, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
          have hge : dev ≤ infoDensityPrefix C x τ ε m le_rfl y - (m : ℝ) * cap := by
            dsimp [θ, dev] at hy ⊢; linarith
          exact mul_le_mul_of_nonneg_left hge hs_nn
        · simp only [hy, ↓reduceIte, zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      refine hle.trans ?_
      have heq : (m : ℝ) * ((34 * cap / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) =
          (v / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s) := by dsimp [v]; ring
      rw [← heq, FeedbackCode.transcriptPMF_eq_prefix]
      exact hmgf
    have hkl : (∑ y : Fin m → Bool,
          if θ < infoDensityPrefix C x τ ε m le_rfl y then
            ((C.transcriptPMF W x) y).toReal else 0) ≤
        Real.exp (-(v / 3 ^ 2) * InformationTheory.klFun (1 + 3 * dev / v)) := by
      have h1 := (le_div_iff₀ (Real.exp_pos (s * dev))).2 hmarkov
      refine h1.trans_eq ?_
      rw [← Real.exp_sub]
      congr 1
      have hlap2 := hlap.2
      have hs_eq : 1 / 3 * Real.log (1 + 3 * dev / v) = s := by dsimp [s]; ring
      rw [hs_eq, mul_comm s 3] at hlap2
      linarith
    have hbern := Cslib.Probability.exp_neg_klFun_le_exp_bernstein (b := 3) (v := v) (ε := dev)
      (by norm_num) hv_pos hdev_pos.le
    refine (hkl.trans hbern).trans (Real.exp_le_exp.2 ?_)
    have hden1 : 0 < 2 * (v + 3 * dev / 3) := by positivity
    have hden_le : 2 * (v + 3 * dev / 3) ≤ 68 * (m : ℝ) * R := by
      dsimp [v, dev]; nlinarith
    have hquot : dev ^ 2 / (68 * (m : ℝ) * R) ≤ dev ^ 2 / (2 * (v + 3 * dev / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden_le
    have heq2 : dev ^ 2 / (68 * (m : ℝ) * R) = (m : ℝ) * (R - cap) ^ 2 / (272 * R) := by
      dsimp [dev]; field_simp [hmpos.ne', hRpos.ne']; ring
    have hneg1 : -dev ^ 2 / (2 * (v + 3 * dev / 3)) = -(dev ^ 2 / (2 * (v + 3 * dev / 3))) :=
      neg_div _ _
    have hneg2 : -(m : ℝ) * (R - cap) ^ 2 / (272 * R) = -((m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
      ring
    linarith
  -- Step 2: Bound average success probability via change of measure to `Q*^{⊗ m}`
  have hsucc_sum : ∑ x : Fin M, (1 - C.errorProbOn W x) ≤
      (2 : ℝ) ^ θ + (M : ℝ) * Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
    have hsucc_eq : ∀ x : Fin M, 1 - C.errorProbOn W x =
        ∑ y : Fin m → Bool, if C.decode y = x then ((C.transcriptPMF W x) y).toReal else 0 := by
      intro x
      have hcompl := toOuterMeasure_toReal_add_compl (C.transcriptPMF W x) {y | C.decode y = x}
      have hset : ({y : Fin m → Bool | C.decode y = x})ᶜ = {y | C.decode y ≠ x} := rfl
      rw [hset] at hcompl
      have hsum : ((C.transcriptPMF W x).toOuterMeasure {y | C.decode y = x}).toReal =
          ∑ y : Fin m → Bool, if C.decode y = x then ((C.transcriptPMF W x) y).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum (fun y _ => by
            by_cases hy : C.decode y = x <;> simp [hy, PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : C.decode y = x <;> simp [hy]
      rw [FeedbackCode.errorProbOn_eq]; linarith
    simp_rw [hsucc_eq]
    have hsplit : ∀ x : Fin M,
        (∑ y : Fin m → Bool, if C.decode y = x then ((C.transcriptPMF W x) y).toReal else 0) ≤
          (2 : ℝ) ^ θ * (∑ y : Fin m → Bool,
            if C.decode y = x then (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal else 0) +
          (∑ y : Fin m → Bool,
            if θ < infoDensityPrefix C x τ ε m le_rfl y then
              ((C.transcriptPMF W x) y).toReal else 0) := by
      intro x
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hdec : C.decode y = x
      · by_cases hinf : θ < infoDensityPrefix C x τ ε m le_rfl y
        · simp only [hdec, hinf, ↓reduceIte]
          have hnn : 0 ≤ (2 : ℝ) ^ θ * (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal :=
            mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le ENNReal.toReal_nonneg
          linarith
        · simp only [hdec, hinf, ↓reduceIte, add_zero]
          rw [FeedbackCode.transcriptPMF_eq_prefix,
            transcriptPrefixPMF_eq_pow_mul_optOutput C x hτ0 hτ1 hε0 hε m le_rfl y]
          have hpow : (2 : ℝ) ^ (infoDensityPrefix C x τ ε m le_rfl y) ≤ (2 : ℝ) ^ θ :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (not_lt.1 hinf)
          exact mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
      · simp only [hdec, ↓reduceIte, mul_zero, zero_add]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    have hsum1 : ∑ x : Fin M, ∑ y : Fin m → Bool,
        (if C.decode y = x then (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal else 0) =
          1 := by
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin m → Bool,
          (∑ x : Fin M, if C.decode y = x then
            (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal else 0) =
          (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal := by
        intro y
        rw [Finset.sum_eq_single (C.decode y)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      have hts := (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m).tsum_coe
      rw [tsum_fintype] at hts
      have := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    calc ∑ x : Fin M, ∑ y : Fin m → Bool,
            (if C.decode y = x then ((C.transcriptPMF W x) y).toReal else 0)
        ≤ ∑ x : Fin M, ((2 : ℝ) ^ θ * (∑ y : Fin m → Bool,
              if C.decode y = x then (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal else 0) +
            (∑ y : Fin m → Bool,
              if θ < infoDensityPrefix C x τ ε m le_rfl y then
                ((C.transcriptPMF W x) y).toReal else 0)) :=
          Finset.sum_le_sum fun x _ => hsplit x
      _ = (2 : ℝ) ^ θ * (∑ x : Fin M, ∑ y : Fin m → Bool,
            if C.decode y = x then (bacOptOutputProdPMF τ ε hτ0 hτ1 hε0 hε m y).toReal else 0) +
          ∑ x : Fin M, ∑ y : Fin m → Bool,
            if θ < infoDensityPrefix C x τ ε m le_rfl y then
              ((C.transcriptPMF W x) y).toReal else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ θ * 1 + ∑ _x : Fin M, Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
          rw [hsum1]
          exact add_le_add le_rfl (Finset.sum_le_sum fun x _ => htail x)
      _ = (2 : ℝ) ^ θ + (M : ℝ) * Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
          simp
  -- Step 3: Divide by `M` and simplify `2^θ / M = 2^(-m (R - cap) / 2)`
  have hθ_div : (2 : ℝ) ^ θ / (M : ℝ) = (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) := by
    have hM_pow : (M : ℝ) = (2 : ℝ) ^ (Real.logb 2 (M : ℝ)) :=
      (Real.rpow_logb zero_lt_two (by norm_num) hMpos).symm
    conv_lhs => rw [hM_pow]
    rw [← Real.rpow_sub zero_lt_two]
    congr 1
    have hmR : (m : ℝ) * R = Real.logb 2 (M : ℝ) := by dsimp [R]; field_simp [hmpos.ne']
    dsimp [θ]
    linarith
  have havg_succ : 1 - (∑ x : Fin M, C.errorProbOn W x) / (M : ℝ) =
      (∑ x : Fin M, (1 - C.errorProbOn W x)) / (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div, div_self hMpos.ne']
  have hdiv : (∑ x : Fin M, (1 - C.errorProbOn W x)) / (M : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) +
        Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
    calc (∑ x : Fin M, (1 - C.errorProbOn W x)) / (M : ℝ)
        ≤ ((2 : ℝ) ^ θ + (M : ℝ) * Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R))) / (M : ℝ) :=
          div_le_div_of_nonneg_right hsucc_sum hMpos.le
      _ = (2 : ℝ) ^ θ / (M : ℝ) + Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by
          field_simp [hMpos.ne']
      _ = (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) +
          Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) := by rw [hθ_div]
  linarith

/-- **Repaired Lemma `shannonconverse`** (Shannon's Strong Converse for the `(τ, ε)`-BAC with
feedback and shared randomness, Section 5):
For any shared-randomness feedback protocol `P` transmitting `M ≥ 2` messages over `m ≥ 1` channel
uses of the `(τ, ε)`-BAC at rate `R = lg M / m > C_{τ, ε}`, the average error probability satisfies
both the exponential strong converse
`P_e ≥ 1 - 2^{-m (R - C) / 2} - exp(-m (R - C)² / (272 R))`
and the polynomial Gallager-style form
`P_e ≥ 1 - 272 R / (m (R - C)²) - 2^{-m (R - C) / 2}`. -/
theorem shannonStrongConverse_bac_feedback {M m : ℕ} (hM : 2 ≤ M) (hm : 1 ≤ m)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hR : bacCapacity τ ε < Real.logb 2 (M : ℝ) / (m : ℝ))
    (P : SharedRandFeedbackProtocol M m) :
    let W := bacChannel τ ε hτ0 hτ1 hε0 hε
    let R := Real.logb 2 (M : ℝ) / (m : ℝ)
    let cap := bacCapacity τ ε
    1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
        Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) ≤
      P.avgErrorProb W ∧
    1 - 272 * R / ((m : ℝ) * (R - cap) ^ 2) - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) ≤
      P.avgErrorProb W := by
  classical
  set W := bacChannel τ ε hτ0 hτ1 hε0 hε
  set R := Real.logb 2 (M : ℝ) / (m : ℝ)
  set cap := bacCapacity τ ε
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hcpos : 0 < cap := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hRpos : 0 < R := hcpos.trans hR
  let S := P.finite_support.toFinset
  have hmass : ∑ C ∈ S, (P.dist C).toReal = 1 := by
    have hts : ∑ C ∈ S, P.dist C = 1 := by
      rw [← P.dist.tsum_coe]
      refine (tsum_eq_sum fun C hC => ?_).symm
      exact (P.dist.apply_eq_zero_iff C).2 fun hm => hC (P.finite_support.mem_toFinset.2 hm)
    have := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have havg_eq : P.avgErrorProb W =
      ∑ C ∈ S, (P.dist C).toReal * ((∑ x : Fin M, C.errorProbOn W x) / (M : ℝ)) := by
    have herr_eq : ∀ x : Fin M, P.errorProbOn W x =
        ∑ C ∈ S, (P.dist C).toReal * C.errorProbOn W x := by
      intro x
      rw [SharedRandFeedbackProtocol.errorProbOn_eq, PMF.toOuterMeasure_bind_apply]
      have hts : ∑' C, P.dist C * ((C.transcriptPMF W x).map C.decode).toOuterMeasure {x' | x' ≠
        x} =
          ∑ C ∈ S, P.dist C * ((C.transcriptPMF W x).map C.decode).toOuterMeasure {x' | x' ≠
            x} := by
        refine tsum_eq_sum fun C hC => ?_
        rw [(P.dist.apply_eq_zero_iff C).2 fun hm => hC (P.finite_support.mem_toFinset.2 hm),
          zero_mul]
      rw [hts, ENNReal.toReal_sum (fun C _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne)]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply, FeedbackCode.errorProbOn_eq]
      rfl
    rw [SharedRandFeedbackProtocol.avgErrorProb_eq]
    simp_rw [herr_eq]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  have hexp_bound : 1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
      Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R)) ≤ P.avgErrorProb W := by
    rw [havg_eq]
    calc 1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
            Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R))
        = (∑ C ∈ S, (P.dist C).toReal) *
            (1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
              Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R))) := by rw [hmass, one_mul]
      _ = ∑ C ∈ S, (P.dist C).toReal *
            (1 - (2 : ℝ) ^ (-(m : ℝ) * (R - cap) / 2) -
              Real.exp (-(m : ℝ) * (R - cap) ^ 2 / (272 * R))) := by rw [Finset.sum_mul]
      _ ≤ ∑ C ∈ S, (P.dist C).toReal * ((∑ x : Fin M, C.errorProbOn W x) / (M : ℝ)) :=
          Finset.sum_le_sum fun C _ =>
            mul_le_mul_of_nonneg_left
              (feedbackCode_strongConverse hM hm hτ0 hτ1 hε0 hε hR C) ENNReal.toReal_nonneg
  refine ⟨hexp_bound, ?_⟩
  -- Deduce the polynomial form from `exp(-u) ≤ 1 / u` (`u ≤ exp u`)
  set u : ℝ := (m : ℝ) * (R - cap) ^ 2 / (272 * R)
  have hu_pos : 0 < u := by
    have : 0 < R - cap := sub_pos.2 hR; dsimp [u]; positivity
  have hexp_inv : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine div_le_div_of_nonneg_left zero_le_one hu_pos ?_
    linarith [Real.add_one_le_exp u]
  have h1u : 1 / u = 272 * R / ((m : ℝ) * (R - cap) ^ 2) := by
    dsimp [u]; rw [one_div_div]
  have hneg : -(m : ℝ) * (R - cap) ^ 2 / (272 * R) = -u := by dsimp [u]; ring
  rw [hneg] at hexp_bound
  linarith

/-! ### Repaired Theorem `thm:ipnbslowerboundrevised` (Strong Converse for NBS) -/

/-- **Repaired Theorem `thm:ipnbslowerboundrevised`** (Strong converse, Section 1 & Section 5):
For every `n ≥ 3`, `0 < τ < 1`, `0 < ε ≤ min(τ, 1 - τ) / 2`, `0 < γ < 1`, `δ : ℝ`, and any
randomized algorithm `A` succeeding with probability at least `1 - δ` on every `fixedNoiseInstance`,
the average (and hence at least one hard input's) probability of making at least
`(1 - γ) lg(n - 1) / C_{τ, ε}` queries is at least
`1 - δ - (n - 1)^{-γ/2} - exp(-γ² lg(n - 1) / 272)`
(and hence at least `1 - δ - (n - 1)^{-γ/2} - 272 / (γ² lg(n - 1))`). -/
theorem strongConverse_repaired {n : ℕ} (hn : 3 ≤ n) {τ ε γ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : RandQueryAlg n (Fin (n - 1)))
    (hsucc : ∀ xStar : Fin (n - 1),
      1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) :
    let B := (1 - γ) * Real.logb 2 ((n - 1 : ℕ) : ℝ) / bacCapacity τ ε
    (1 - δ - ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) -
        Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) ≤
      (∑ xStar : Fin (n - 1),
        A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B) / ((n - 1 : ℕ) : ℝ)) ∧
    (∃ xStar : Fin (n - 1),
      1 - δ - ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) -
        Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) ≤
      A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B) := by
  have hn2 : 2 ≤ n := by omega
  have hM2 : 2 ≤ n - 1 := by omega
  have hMpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - 1 by omega)
    exact Real.logb_pos one_lt_two this
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  set B : ℝ := (1 - γ) * Real.logb 2 ((n - 1 : ℕ) : ℝ) / bacCapacity τ ε
  have hB_pos : 0 < B := by have : 0 < 1 - γ := sub_pos.2 hγ1; positivity
  set m : ℕ := Nat.ceil B - 1
  have hceil_pos : 1 ≤ Nat.ceil B := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hB_pos).ne'
  have hm1_eq : m + 1 = Nat.ceil B := Nat.sub_add_cancel hceil_pos
  have hm_lt_B : (m : ℝ) < B := by
    have hlt : (m : ℝ) < (Nat.ceil B : ℝ) := by exact_mod_cast (show m < Nat.ceil B by omega)
    by_contra hge
    push Not at hge
    have : Nat.ceil B ≤ m := Nat.ceil_le.2 hge
    omega
  have hprob_eq : ∀ xStar : Fin (n - 1),
      A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) ((m : ℝ) + 1) =
        A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B := by
    intro xStar
    simp only [RandQueryAlg.probQueriesGe_eq]
    congr 2
    ext ⟨_, k⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hk
      have hceil_le : (Nat.ceil B : ℝ) ≤ (k : ℝ) := by
        have : ((m : ℝ) + 1) = (Nat.ceil B : ℝ) := by exact_mod_cast hm1_eq
        linarith
      exact (Nat.le_ceil B).trans hceil_le
    · intro hk
      have hk_ge : Nat.ceil B ≤ k := Nat.ceil_le.2 hk
      have : ((m : ℝ) + 1) = (Nat.ceil B : ℝ) := by exact_mod_cast hm1_eq
      rw [this]; exact_mod_cast hk_ge
  let A' := A.truncate ⟨0, by omega⟩ m
  have hA'_depth : A'.maxDepth ≤ m := RandQueryAlg.maxDepth_truncate_le _ m A
  obtain ⟨P, hP⟩ := reduction_from_communication hn2 hτ0 hτ1 hε0 hε A' hA'_depth
  have havg_err_le : P.avgErrorProb (bacChannel τ ε hτ0 hτ1 hε0 hε) ≤
      δ + (∑ xStar : Fin (n - 1),
        A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B) / ((n - 1 : ℕ) : ℝ) := by
    rw [SharedRandFeedbackProtocol.avgErrorProb_eq]
    have hpt : ∀ xStar : Fin (n - 1),
        P.errorProbOn (bacChannel τ ε hτ0 hτ1 hε0 hε) xStar ≤
          δ + A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B := by
      intro xStar
      rw [hP xStar]
      have htr := RandQueryAlg.successProb_truncate_ge A
        (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) ⟨0, by omega⟩ m τ ε
      rw [hprob_eq xStar] at htr
      have hs := hsucc xStar
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun xStar _ => hpt xStar
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hMpos.le
    rw [add_div, mul_div_cancel_left₀ _ hMpos.ne'] at hdiv
    exact hdiv
  have havg_bound : 1 - δ - ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) -
        Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) ≤
      (∑ xStar : Fin (n - 1),
        A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B) / ((n - 1 : ℕ) : ℝ) := by
    by_cases hm0 : m = 0
    · -- `m = 0`: 0-query truncated alg has constant output law, so avg error = `1 - 1/(n-1)`
      have hconst : ∀ x1 x2 : Fin (n - 1),
          A'.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x1) =
            A'.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x2) := by
        intro x1 x2
        rw [RandQueryAlg.run_eq_bind, RandQueryAlg.run_eq_bind]
        refine PMF.ext fun a => ?_
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun t => ?_
        by_cases ht : t ∈ A'.dist.support
        · have hd0 : t.depth = 0 :=
          Nat.eq_zero_of_le_zero ((A'.depth_le_maxDepth ht).trans (by omega))
          cases t with
          | done v => simp
          | query _ _ _ => simp only [QueryTree.depth_query] at hd0; omega
        · rw [(A'.dist.apply_eq_zero_iff t).2 ht, zero_mul, zero_mul]
      let μ0 := A'.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε ⟨0, by omega⟩)
      have hsum_succ : ∑ xStar : Fin (n - 1),
          A'.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε = 1 := by
        have hpt : ∀ xStar : Fin (n - 1),
            A'.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε = (μ0 xStar).toReal := by
          intro xStar
          rw [RandQueryAlg.successProb_eq]
          have hset : {z : Fin (n - 1) × ℕ |
              IsGoodInterval (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε z.1} =
              Prod.fst ⁻¹' {j : Fin (n - 1) | j = xStar} := by
            ext ⟨j, _⟩; exact isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε xStar j
          rw [hset, ← PMF.toOuterMeasure_map_apply, ← RandQueryAlg.run_eq,
            hconst xStar ⟨0, by omega⟩, show ({j : Fin (n - 1) | j = xStar}) = {xStar} by rfl,
            PMF.toOuterMeasure_apply_singleton]
        simp_rw [hpt]
        have hts := μ0.tsum_coe
        rw [tsum_fintype] at hts
        have := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
        exact this
      have hP_avg : P.avgErrorProb (bacChannel τ ε hτ0 hτ1 hε0 hε) =
          1 - 1 / ((n - 1 : ℕ) : ℝ) := by
        rw [SharedRandFeedbackProtocol.avgErrorProb_eq]
        simp_rw [hP]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hsum_succ, sub_div, div_self hMpos.ne']
      have hpow_ge : 1 / ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) := by
        have h1 : 1 / ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, one_div]
        rw [h1]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n - 1 by omega))
          (by linarith)
      have hexp_pos : 0 ≤ Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) :=
        (Real.exp_pos _).le
      linarith
    · -- `m ≥ 1`: apply `shannonStrongConverse_bac_feedback`
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm1
      set R : ℝ := Real.logb 2 ((n - 1 : ℕ) : ℝ) / (m : ℝ)
      have hgap : γ * Real.logb 2 ((n - 1 : ℕ) : ℝ) < (m : ℝ) * (R - bacCapacity τ ε) := by
        have hmC : (m : ℝ) * bacCapacity τ ε < (1 - γ) * Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
          exact (lt_div_iff₀ hcpos).1 hm_lt_B
        have hmR : (m : ℝ) * R = Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
          dsimp [R]; field_simp [hmpos.ne']
        linarith
      have hR_gt : bacCapacity τ ε < R := by
        have : 0 < (m : ℝ) * (R - bacCapacity τ ε) := lt_trans (mul_pos hγ0 hlog_pos) hgap
        nlinarith
      have hsc := (shannonStrongConverse_bac_feedback hM2 hm1 hτ0 hτ1 hε0 hε hR_gt P).1
      have hpow_le : (2 : ℝ) ^ (-(m : ℝ) * (R - bacCapacity τ ε) / 2) ≤
          ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) := by
        have hbase : ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) =
            (2 : ℝ) ^ (-γ * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 2) := by
          conv_lhs => rw [← Real.rpow_logb zero_lt_two (by norm_num) hMpos]
          rw [← Real.rpow_mul zero_lt_two.le]
          congr 1; ring
        rw [hbase]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hexp_le : Real.exp (-(m : ℝ) * (R - bacCapacity τ ε) ^ 2 / (272 * R)) ≤
          Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) := by
        refine Real.exp_le_exp.2 ?_
        have hRpos : 0 < R := hcpos.trans hR_gt
        have hident : (m : ℝ) * (R - bacCapacity τ ε) ^ 2 / (272 * R) =
            ((m : ℝ) * (R - bacCapacity τ ε)) ^ 2 / (272 * Real.logb 2 ((n - 1 : ℕ) : ℝ)) := by
          dsimp [R]; field_simp [hmpos.ne', hlog_pos.ne']
        have hsq : (γ * Real.logb 2 ((n - 1 : ℕ) : ℝ)) ^ 2 ≤
            ((m : ℝ) * (R - bacCapacity τ ε)) ^ 2 :=
          pow_le_pow_left₀ (mul_pos hγ0 hlog_pos).le hgap.le 2
        have hquot : (γ * Real.logb 2 ((n - 1 : ℕ) : ℝ)) ^ 2 /
              (272 * Real.logb 2 ((n - 1 : ℕ) : ℝ)) ≤
            ((m : ℝ) * (R - bacCapacity τ ε)) ^ 2 /
              (272 * Real.logb 2 ((n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have hsimp : (γ * Real.logb 2 ((n - 1 : ℕ) : ℝ)) ^ 2 /
              (272 * Real.logb 2 ((n - 1 : ℕ) : ℝ)) =
            γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272 := by
          field_simp [hlog_pos.ne']
        have hneg1 : -(m : ℝ) * (R - bacCapacity τ ε) ^ 2 / (272 * R) =
            -((m : ℝ) * (R - bacCapacity τ ε) ^ 2 / (272 * R)) := by ring
        have hneg2 : -γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272 =
            -(γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272) := by ring
        rw [hneg1, hneg2, hident]
        linarith
      linarith
  refine ⟨havg_bound, ?_⟩
  -- Average ≥ L implies existence of some `xStar` with value ≥ L
  by_contra hnone
  push Not at hnone
  set L := 1 - δ - ((n - 1 : ℕ) : ℝ) ^ (-γ / 2) -
    Real.exp (-γ ^ 2 * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 272)
  have hsum_lt : ∑ xStar : Fin (n - 1),
      A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B <
      ∑ _xStar : Fin (n - 1), L :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun x _ => hnone x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hdiv_lt : (∑ xStar : Fin (n - 1),
      A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) B) / ((n - 1 : ℕ) : ℝ) < L := by
    rw [div_lt_iff₀ hMpos]; linarith
  linarith


end Papers.arxiv_2311_00840
