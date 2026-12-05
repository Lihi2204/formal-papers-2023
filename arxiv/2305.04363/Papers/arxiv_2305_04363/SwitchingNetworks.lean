module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_04363.Defs
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPowerset
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switching Networks for Sampling Linear Slices

Formalizes Section 5 (Lemmas 5.2, 5.3, and Corollary 5.4) of *"Sampling and Certifying Symmetric
Functions"* (`arXiv:2305.04363`) under standard Lean axioms, together with unconditional
non-degenerate joint-hypothesis witnesses for the core definitions.

## Main results

* `Papers.arxiv_2305_04363.switchingNetwork_to_decisionDepth_sampler`: Lemma 5.2
  (`lem:switching-network-to-generator`, `random.tex:1113`), translating any depth-`d` switching
  network over `weightLayer n ℓ` to a decision depth-`d`, `(2^d)`-input-local sampler supported
  within `weightLayer n ℓ`.
* `Papers.arxiv_2305_04363.local_bounded_influence_linear_slice_lb`: Lemma 5.3
  (`lem:switching-network-lb`, `random.tex:1121`), showing `1 - o(1)` statistical distance from
  `U_{α n}^n` whenever `n / (c * d)^2 = ω(2^(c * d))` for all `α ∈ (0, 1)`.
* `Papers.arxiv_2305_04363.switchingNetwork_linear_slice_depth_lb`: Corollary 5.4
  (`cor:switching-network-lb`, `random.tex:1148`), the `Ω(log log n)` depth lower bound for
  switching networks sampling linear slices `U_{α n}^n`.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Finset
open scoped unitInterval ENNReal Cslib.Probability.PMF

/-! ### Lemma 5.2: From Switching Networks to Local Decision-Tree Samplers -/

/-- Backward-tracing decision tree computing `(permAux layers coins).symm j` in depth `k`. -/
private def traceTree {n : ℕ} :
    ∀ {k : ℕ}, (Fin k → Matching n) → Fin n → DecisionTree (Fin k × Fin n) (Fin n)
  | 0, _, j => DecisionTree.leaf j
  | k + 1, layers, j =>
      let M := layers (Fin.last k)
      let cIdx : Fin (k + 1) × Fin n := (Fin.last k, min j (M.mate j))
      let prev := fun i : Fin k => layers i.castSucc
      DecisionTree.node cIdx
        ((traceTree prev j).mapQueries fun p => (p.1.castSucc, p.2))
        ((traceTree prev (M.mate j)).mapQueries fun p => (p.1.castSucc, p.2))

private theorem eval_traceTree {n : ℕ} :
    ∀ {k : ℕ} (layers : Fin k → Matching n) (j : Fin n) (coins : Fin k → Fin n → Bool),
      (traceTree layers j).eval (fun p => coins p.1 p.2) =
        (SwitchingNetwork.permAux layers coins).symm j
  | 0, layers, j, coins => by simp [traceTree]
  | k + 1, layers, j, coins => by
      simp only [traceTree, DecisionTree.eval_node, SwitchingNetwork.permAux_succ, Equiv.symm_trans,
        Equiv.trans_apply, Matching.toPerm_symm, Matching.toPerm_apply, Matching.applyCoins_eq]
      cases h : coins (Fin.last k) (min j ((layers (Fin.last k)).mate j))
      · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_mapQueries]
        exact eval_traceTree (fun i => layers i.castSucc) j (fun i => coins i.castSucc)
      · simp only [↓reduceIte, DecisionTree.eval_mapQueries]
        exact eval_traceTree (fun i => layers i.castSucc) ((layers (Fin.last k)).mate j)
          (fun i => coins i.castSucc)

private theorem depth_traceTree_le {n : ℕ} :
    ∀ {k : ℕ} (layers : Fin k → Matching n) (j : Fin n),
      (traceTree layers j).depth ≤ k
  | 0, _, _ => by simp [traceTree]
  | k + 1, layers, j => by
      simp only [traceTree, DecisionTree.depth_node, DecisionTree.depth_mapQueries]
      have h0 := depth_traceTree_le (fun i : Fin k => layers i.castSucc) j
      have h1 := depth_traceTree_le (fun i : Fin k => layers i.castSucc)
        ((layers (Fin.last k)).mate j)
      omega

private def fwdStep {n : ℕ} (M : Matching n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.image M.mate

private theorem card_fwdStep_le {n : ℕ} (M : Matching n) (S : Finset (Fin n)) :
    (fwdStep M S).card ≤ 2 * S.card := by
  calc (S ∪ S.image M.mate).card
      ≤ S.card + (S.image M.mate).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by omega

private theorem applyCoins_notMem_of_notMem_fwdStep {n : ℕ} (M : Matching n)
    (c : Fin n → Bool) {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ fwdStep M S) :
    M.applyCoins c j ∉ S := by
  rw [Matching.applyCoins_eq]
  split_ifs
  · intro hm
    apply hj
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨M.mate j, hm, M.mate_involutive j⟩)
  · intro hjS
    exact hj (Finset.mem_union_left _ hjS)

private theorem exists_affected_set_permAux {n : ℕ} :
    ∀ {k : ℕ} (layers : Fin k → Matching n) (r : Fin k) (u : Fin n),
      ∃ R : Finset (Fin n), R.card ≤ 2 ^ (k - r.val) ∧
        ∀ (c₁ c₂ : Fin k → Fin n → Bool),
          (∀ i a, (i, a) ≠ (r, u) → c₁ i a = c₂ i a) →
          ∀ j ∉ R,
            (SwitchingNetwork.permAux layers c₁).symm j =
              (SwitchingNetwork.permAux layers c₂).symm j
  | 0, _, r, _ => r.elim0
  | k + 1, layers, r, u => by
      refine Fin.lastCases ?_ ?_ r
      · set M := layers (Fin.last k)
        refine ⟨{u, M.mate u}, ?_, fun c₁ c₂ hdiff j hj => ?_⟩
        · have hsub : k + 1 - (Fin.last k).val = 1 := by simp
          rw [hsub, pow_one]
          exact (Finset.card_insert_le _ _).trans (by simp)
        · have hju : j ≠ u := fun h => hj (by simp [h])
          have hjm : j ≠ M.mate u := fun h => hj (by simp [h])
          have hmin : min j (M.mate j) ≠ u := by
            intro hm
            rcases min_choice j (M.mate j) with h1 | h2
            · exact hju (h1.symm.trans hm)
            · have hmu : M.mate j = u := h2.symm.trans hm
              exact hjm (by rw [← M.mate_involutive j, hmu])
          have hlast : (layers (Fin.last k)).applyCoins (c₁ (Fin.last k)) j =
              (layers (Fin.last k)).applyCoins (c₂ (Fin.last k)) j := by
            rw [Matching.applyCoins_eq, Matching.applyCoins_eq]
            have hceq : c₁ (Fin.last k) (min j (M.mate j)) =
                c₂ (Fin.last k) (min j (M.mate j)) :=
              hdiff (Fin.last k) (min j (M.mate j)) (by simp [hmin])
            exact congrArg (fun b => if b then M.mate j else j) hceq
          have hprev : (fun i : Fin k => c₁ i.castSucc) = (fun i : Fin k => c₂ i.castSucc) := by
            funext i a
            exact hdiff i.castSucc a (by simp [Fin.castSucc_ne_last])
          simp only [SwitchingNetwork.permAux_succ, Equiv.symm_trans, Equiv.trans_apply,
            Matching.toPerm_symm, Matching.toPerm_apply, hlast, hprev]
      · intro r'
        obtain ⟨R', hR'card, hR'eq⟩ :=
          exists_affected_set_permAux (fun i : Fin k => layers i.castSucc) r' u
        set M := layers (Fin.last k)
        refine ⟨fwdStep M R', ?_, fun c₁ c₂ hdiff j hj => ?_⟩
        · have hsub : k + 1 - r'.castSucc.val = (k - r'.val) + 1 := by
            simp only [Fin.val_castSucc]; omega
          rw [hsub, pow_succ']
          exact (card_fwdStep_le M R').trans (Nat.mul_le_mul_left 2 hR'card)
        · have hlast_eq : c₁ (Fin.last k) = c₂ (Fin.last k) := by
            funext a
            exact hdiff (Fin.last k) a (by simp [(Fin.castSucc_ne_last r').symm])
          have ha_not : M.applyCoins (c₁ (Fin.last k)) j ∉ R' :=
            applyCoins_notMem_of_notMem_fwdStep M (c₁ (Fin.last k)) hj
          simp only [SwitchingNetwork.permAux_succ, Equiv.symm_trans, Equiv.trans_apply,
            Matching.toPerm_symm, Matching.toPerm_apply, hlast_eq]
          refine hR'eq (fun i => c₁ i.castSucc) (fun i => c₂ i.castSucc)
            (fun i a hne => hdiff i.castSucc a fun h => hne (by simpa using h)) _ ?_
          rwa [← hlast_eq]

/-- **Lemma 5.2 (`lem:switching-network-to-generator`, `random.tex:1113`)**: Any depth-`d`
switching network `net` over `weightLayer n ℓ` (`ℓ ≤ n`) can be realized by a decision depth-`d`
sampler `f : BitString (d * n) → BitString n` with `sampledDist f = net.dist ℓ`, where each input
bit affects at most `2^d` output bits and every output has Hamming weight `ℓ`. -/
theorem switchingNetwork_to_decisionDepth_sampler {n d ℓ : ℕ} (hℓ : ℓ ≤ n)
    (net : SwitchingNetwork n d) :
    ∃ (m : ℕ) (f : BitString m → BitString n),
      sampledDist f = net.dist ℓ ∧
      HasDecisionDepth d f ∧
      IsInputLocal (2 ^ d) f ∧
      (∀ x : BitString m, weight (f x) = ℓ) := by
  let e : Fin d × Fin n ≃ Fin (d * n) := finProdFinEquiv
  let decode : BitString (d * n) ≃ (Fin d → Fin n → Bool) :=
    { toFun := fun x i a => x (e (i, a))
      invFun := fun c idx => c (e.symm idx).1 (e.symm idx).2
      left_inv := fun x => funext fun idx => by simp
      right_inv := fun c => funext fun i => funext fun a => by simp }
  let f : BitString (d * n) → BitString n := fun x => net.eval ℓ (decode x)
  refine ⟨d * n, f, ?_, ?_, ?_, fun x => net.weight_eval hℓ (decode x)⟩
  · rw [sampledDist_eq_map, SwitchingNetwork.dist_eq_map,
      ← uniformOfFintype_map_equiv decode, PMF.map_comp]
    rfl
  · rw [hasDecisionDepth_iff]
    intro j
    refine ⟨((traceTree net.layer j).map (SwitchingNetwork.initString n ℓ)).mapQueries e, ?_, ?_⟩
    · intro x
      rw [DecisionTree.eval_mapQueries, DecisionTree.eval_map]
      change SwitchingNetwork.initString n ℓ
          ((traceTree net.layer j).eval (fun p => (decode x) p.1 p.2)) =
        net.eval ℓ (decode x) j
      rw [eval_traceTree, SwitchingNetwork.eval_apply, SwitchingNetwork.toPerm_eq_permAux]
    · rw [DecisionTree.depth_mapQueries, DecisionTree.depth_map]
      exact depth_traceTree_le net.layer j
  · rw [isInputLocal_iff]
    intro idx
    let r : Fin d := (e.symm idx).1
    let u : Fin n := (e.symm idx).2
    obtain ⟨R, hRcard, hReq⟩ := exists_affected_set_permAux net.layer r u
    have hsub : affectedOutputs f idx ⊆ R := by
      intro j hj
      by_contra hjR
      obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f idx j).1 hj)
      apply hx
      dsimp only [f]
      rw [SwitchingNetwork.eval_apply, SwitchingNetwork.eval_apply,
        SwitchingNetwork.toPerm_eq_permAux, SwitchingNetwork.toPerm_eq_permAux]
      congr 1
      refine hReq _ _ (fun i a hne => ?_) j hjR
      have hne_idx : e (i, a) ≠ idx := fun h => hne (by
        have := congrArg e.symm h
        simpa [r, u] using this)
      exact Function.update_of_ne hne_idx (!x idx) x
    calc (affectedOutputs f idx).card ≤ R.card := Finset.card_le_card hsub
      _ ≤ 2 ^ (d - r.val) := hRcard
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (Nat.sub_le d r.val)

/-! ### Lemma 5.3: Lower Bound for Bounded-Locality, Bounded-Influence Slice Samplers -/

/-- Bernoulli's inequality `(1 - x)^k ≥ 1 - k * x` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 - ((k + 1 : ℕ) : ℝ) * x) ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    linarith

/-- Greedy packing of disjoint neighborhoods: if `N : Fin n → Finset (Fin n)` is reflexive
(`i ∈ N i`), symmetric (`a ∈ N b ↔ b ∈ N a`), and bounded in size (`|N i| ≤ M`), then there
exists `L ⊆ Fin n` with pairwise disjoint neighborhoods and `|L| * M^2 ≥ n`. -/
private theorem exists_disjoint_neighborhoods {n M : ℕ} (_hM : 1 ≤ M)
    (N : Fin n → Finset (Fin n)) (hrefl : ∀ i, i ∈ N i)
    (hsym : ∀ a b, a ∈ N b ↔ b ∈ N a) (hcard : ∀ i, (N i).card ≤ M) :
    ∃ L : Finset (Fin n),
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (N i) (N j)) ∧
      n ≤ L.card * M ^ 2 := by
  classical
  -- Maximal pairwise-disjoint collection `L`.
  let valid : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun L => ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (N i) (N j)
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := valid.exists_max_image Finset.card hne
  have hLdisj : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (N i) (N j) := (Finset.mem_filter.1 hLmem).2
  -- Every `j : Fin n` has `N j` intersecting `N i` for some `i ∈ L`, hence `j ∈ (N i).biUnion N`.
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ L.biUnion fun i => (N i).biUnion N := by
    intro j _
    by_cases hjL : j ∈ L
    · exact Finset.mem_biUnion.2 ⟨j, hjL, Finset.mem_biUnion.2 ⟨j, hrefl j, hrefl j⟩⟩
    · have hnot : insert j L ∉ valid := fun hins => by
        have hle := hLmax (insert j L) hins
        rw [Finset.card_insert_of_notMem hjL] at hle
        omega
      have hex : ∃ i ∈ L, ¬Disjoint (N j) (N i) := by
        by_contra hno
        push Not at hno
        apply hnot
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha b hb hab => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | haL <;>
          rcases Finset.mem_insert.1 hb with rfl | hbL
        · exact absurd rfl hab
        · exact hno b hbL
        · exact (hno a haL).symm
        · exact hLdisj a haL b hbL hab
      obtain ⟨i, hiL, hnd⟩ := hex
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨a, haj, hai⟩ := hnd
      exact Finset.mem_biUnion.2 ⟨i, hiL, Finset.mem_biUnion.2 ⟨a, hai, (hsym a j).1 haj⟩⟩
  refine ⟨L, hLdisj, ?_⟩
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (L.biUnion fun i => (N i).biUnion N).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ L, ((N i).biUnion N).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ L, ∑ a ∈ N i, (N a).card := Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
    _ ≤ ∑ i ∈ L, ∑ _a ∈ N i, M := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun a _ => hcard a
    _ = ∑ i ∈ L, (N i).card * M := by simp
    _ ≤ ∑ _i ∈ L, M * M := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right M (hcard i)
    _ = L.card * M ^ 2 := by simp [pow_two]

/-- Downward-closed events have non-increasing probability along the slices `U_0^n, ..., U_n^n`. -/
private theorem uniformSlice_antitone_of_isLowerSet {n : ℕ} {E : Set (BitString n)}
    (hE : IsLowerSet E) :
    ∀ {r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n),
      ((uniformSlice n k hkn).toOuterMeasure E).toReal ≤
        ((uniformSlice n r (hrk.trans hkn)).toOuterMeasure E).toReal := by
  classical
  -- First prove one step `k + 1 → k` using `uniformOfFinset_powersetCard_erase`.
  have hstep : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n),
      ((uniformSlice n t htn).toOuterMeasure E).toReal ≤
        ((uniformSlice n (t - 1) (by omega)).toOuterMeasure E).toReal := by
    intro t ht1 htn
    let toSet : BitString n ≃ Finset (Fin n) :=
      { toFun := fun y => Finset.univ.filter fun i => y i = true
        invFun := fun A i => decide (i ∈ A)
        left_inv := fun y => funext fun i => by simp
        right_inv := fun A => by ext i; simp }
    let E' : Set (Finset (Fin n)) := toSet.symm ⁻¹' E
    have hE'_low : IsLowerSet E' := by
      intro A B hBA hA
      change toSet.symm B ∈ E
      refine hE ?_ hA
      intro i
      change decide (i ∈ B) ≤ decide (i ∈ A)
      by_cases hiB : i ∈ B
      · simp [hiB, hBA hiB]
      · simp [hiB]
    have hmap_slice : ∀ (s : ℕ) (hsn : s ≤ n),
        (uniformSlice n s hsn).map toSet =
          uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard s)
            (Finset.powersetCard_nonempty.2 (by simpa using hsn)) := by
      intro s hsn
      ext A
      rw [PMF.map_apply, tsum_eq_single (toSet.symm A)]
      · have hwt : weight (toSet.symm A) = A.card := by
          rw [weight]
          have : (Finset.univ.filter fun i : Fin n => toSet.symm A i = true) = A := by
            ext i; simp [toSet]
          rw [this]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, uniformSlice_apply, uniformOfFinset_apply,
          Finset.mem_powersetCard, Finset.subset_univ, true_and, hwt, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      · intro y hy
        have hne : A ≠ toSet y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
    have hprob_eq : ∀ (s : ℕ) (hsn : s ≤ n),
        ((uniformSlice n s hsn).toOuterMeasure E).toReal =
          ((uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard s)
              (Finset.powersetCard_nonempty.2 (by simpa using hsn))).toOuterMeasure E').toReal := by
      intro s hsn
      rw [← hmap_slice s hsn, PMF.toOuterMeasure_map_apply]
      congr 2
      ext y; simp [E']
    rw [hprob_eq t htn, hprob_eq (t - 1) (by omega)]
    have herase := uniformOfFinset_powersetCard_erase
      (S := (Finset.univ : Finset (Fin n))) (t := t) ht1 (by simpa using htn)
    rw [← herase]
    let μt := uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
      (Finset.powersetCard_nonempty.2 (by simpa using htn))
    -- Every `U ∈ E'` erases into `E'` with probability 1, so `(μt.bind uniformErase)(E') ≥ μt(E')`.
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    have hbind_ge :
        ∑ U : Finset (Fin n), (if U ∈ E' then (μt U).toReal else 0) ≤
        ∑ V : Finset (Fin n), if V ∈ E' then ((μt.bind uniformErase) V).toReal else 0 := by
      have hterm : ∀ V : Finset (Fin n),
          ((μt.bind uniformErase) V).toReal =
            ∑ U : Finset (Fin n), (μt U).toReal * (uniformErase U V).toReal := by
        intro V
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun U _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        refine Finset.sum_congr rfl fun U _ => ENNReal.toReal_mul
      simp_rw [hterm]
      have hswap :
          (∑ V : Finset (Fin n),
            if V ∈ E' then ∑ U : Finset (Fin n), (μt U).toReal * (uniformErase U V).toReal
            else 0) =
          ∑ U : Finset (Fin n), (μt U).toReal *
            ∑ V : Finset (Fin n), if V ∈ E' then (uniformErase U V).toReal else 0 := by
        calc _ = ∑ V : Finset (Fin n), ∑ U : Finset (Fin n),
                if V ∈ E' then (μt U).toReal * (uniformErase U V).toReal else 0 :=
              Finset.sum_congr rfl fun V _ => by by_cases hV : V ∈ E' <;> simp [hV]
          _ = ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
                if V ∈ E' then (μt U).toReal * (uniformErase U V).toReal else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun U _ => by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun V _ => by by_cases hV : V ∈ E' <;> simp [hV]
      rw [hswap]
      refine Finset.sum_le_sum fun U _ => ?_
      by_cases hUE : U ∈ E'
      · simp only [hUE, ↓reduceIte]
        have hsum1 :
            (∑ V : Finset (Fin n), if V ∈ E' then (uniformErase U V).toReal else 0) = 1 := by
          have hall : ∀ V : Finset (Fin n),
              (if V ∈ E' then (uniformErase U V).toReal else 0) = (uniformErase U V).toReal := by
            intro V
            by_cases hVE : V ∈ E'
            · simp [hVE]
            · simp only [hVE, ↓reduceIte]
              have hzero : uniformErase U V = 0 := by
                rw [uniformErase]
                split_ifs with hUne
                · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
                  intro e _
                  by_cases he : V = U.erase e
                  · exact absurd (he ▸ hE'_low (Finset.erase_subset e U) hUE) hVE
                  · simp [he]
                · rw [Finset.not_nonempty_iff_eq_empty] at hUne
                  subst hUne
                  have hne : V ≠ ∅ := fun h => hVE (h ▸ hUE)
                  simp [PMF.pure_apply, hne]
              simp [hzero]
          rw [Finset.sum_congr rfl fun V _ => hall V, sum_toReal]
        rw [hsum1, mul_one]
      · simp only [hUE, ↓reduceIte]
        refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun V _ => ?_)
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    exact hbind_ge
  -- Induct on `d = k - r`.
  intro r k hrk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hstep (r + d + 1) (by omega) hkn
    have hsub : r + d + 1 - 1 = r + d := by omega
    have h1' : ((uniformSlice n (r + d + 1) hkn).toOuterMeasure E).toReal ≤
        ((uniformSlice n (r + d) (by omega)).toOuterMeasure E).toReal := by
      simpa [hsub] using h1
    exact h1'.trans (ih (by omega) (by omega))

/-- Decomposition of `bernoulliBoolPMF (Fin n) p` over slices: for any downward-closed event `E`
and any `k ≤ n`, `Pr_{U_k^n}[E] * Pr_{Ber(p)}[weight Z ≤ k] ≤ Pr_{Ber(p)}[E]`. -/
private theorem uniformSlice_mul_bernoulli_weight_le' {n k : ℕ} (hkn : k ≤ n) (p : I)
    {E : Set (BitString n)} (hE : IsLowerSet E) :
    ((uniformSlice n k hkn).toOuterMeasure E).toReal *
        ((bernoulliBoolPMF (Fin n) p).toOuterMeasure {z | weight z ≤ k}).toReal ≤
      ((bernoulliBoolPMF (Fin n) p).toOuterMeasure E).toReal := by
  classical
  let μ := bernoulliBoolPMF (Fin n) p
  have hmass_wt : ∀ z : BitString n,
      (μ z).toReal = (p : ℝ) ^ (weight z) * (1 - (p : ℝ)) ^ (n - weight z) := by
    intro z
    rw [show μ = bernoulliBoolPMF (Fin n) p from rfl, bernoulliBoolPMF_eq_product,
      productBoolPMF_apply_toReal]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun i => z i = true) (fun i => if z i then (p : ℝ) else 1 - (p : ℝ))).symm
    rw [hsplit]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => z i = true),
        (if z i then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ (weight z) := by
      rw [Finset.prod_congr (g := fun _ => (p : ℝ)) rfl
        (fun i hi => by simp [(Finset.mem_filter.1 hi).2]), Finset.prod_const]; rfl
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬z i = true),
        (if z i then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (n - weight z) := by
      have hcard : (Finset.univ.filter fun i : Fin n => ¬z i = true).card = n - weight z := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i => z i = true)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        change weight z + _ = n at hadd
        omega
      rw [Finset.prod_congr (g := fun _ => 1 - (p : ℝ)) rfl
        (fun i hi => by simp [(Finset.mem_filter.1 hi).2]), Finset.prod_const, hcard]
    rw [h1, h2]
  have hwt_layer : ∀ (r : ℕ) (hrn : r ≤ n),
      ∑ z ∈ weightLayer n r, (if z ∈ E then (μ z).toReal else 0) =
      ((uniformSlice n r hrn).toOuterMeasure E).toReal * ∑ z ∈ weightLayer n r, (μ z).toReal := by
    intro r hrn
    let w : ℝ := (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)
    have hconst : ∀ z ∈ weightLayer n r, (μ z).toReal = w := fun z hz => by
      rw [hmass_wt z, mem_weightLayer.1 hz]
    have hL : ∑ z ∈ weightLayer n r, (if z ∈ E then (μ z).toReal else 0) =
        (((weightLayer n r).filter fun z => z ∈ E).card : ℝ) * w := by
      rw [← Finset.sum_filter,
        Finset.sum_congr rfl fun z hz => hconst z (Finset.mem_filter.1 hz).1,
        Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ z ∈ weightLayer n r, (μ z).toReal = (n.choose r : ℝ) * w := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_weightLayer, nsmul_eq_mul]
    rw [hL, hR, uniformSlice_eq_uniformOfFinset, toOuterMeasure_uniformOfFinset_toReal,
      card_weightLayer]
    have hc_pos : (0 : ℝ) < n.choose r := Nat.cast_pos.2 (Nat.choose_pos hrn)
    field_simp [hc_pos.ne']
  have hpart_le :
      ((μ.toOuterMeasure {z | weight z ≤ k}).toReal) =
      ∑ r ∈ Finset.range (k + 1), ∑ z ∈ weightLayer n r, (μ z).toReal := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ z ∈ Finset.univ.filter (fun z : BitString n => weight z ≤ k), (μ z).toReal)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : weight z ≤ k <;> simp [h]
    · have hfilt : (Finset.univ.filter fun z : BitString n => weight z ≤ k) =
          (Finset.range (k + 1)).biUnion (weightLayer n) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range, mem_weightLayer]
        constructor
        · intro h; exact ⟨weight z, by omega, rfl⟩
        · rintro ⟨r, hr, hwr⟩; omega
      rw [hfilt, Finset.sum_biUnion]
      intro r₁ _ r₂ _ hne
      change Disjoint (weightLayer n r₁) (weightLayer n r₂)
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact hne ((mem_weightLayer.1 h1).symm.trans (mem_weightLayer.1 h2))
  have hE_ge :
      ∑ r ∈ Finset.range (k + 1), ∑ z ∈ weightLayer n r, (if z ∈ E then (μ z).toReal else 0) ≤
      (μ.toOuterMeasure E).toReal := by
    rw [toOuterMeasure_apply_toReal, ← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · intro r₁ _ r₂ _ hne
      change Disjoint (weightLayer n r₁) (weightLayer n r₂)
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact hne ((mem_weightLayer.1 h1).symm.trans (mem_weightLayer.1 h2))
  have hsum_le :
      ∑ r ∈ Finset.range (k + 1),
          ((uniformSlice n k hkn).toOuterMeasure E).toReal * ∑ z ∈ weightLayer n r, (μ z).toReal ≤
      ∑ r ∈ Finset.range (k + 1), ∑ z ∈ weightLayer n r, (if z ∈ E then (μ z).toReal else 0) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [hwt_layer r (hrk.trans hkn)]
    exact mul_le_mul_of_nonneg_right
      (uniformSlice_antitone_of_isLowerSet hE hrk hkn)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [hpart_le, Finset.mul_sum]
  exact hsum_le.trans hE_ge

/-- Chebyshev tail for the Hamming weight of `bernoulliBoolPMF (Fin n) p`: for any `t > 0`,
`Pr[weight Z > n * p + t] ≤ n / (4 * t^2)`. -/
private theorem bernoulliBoolPMF_weight_gt_le {n : ℕ} (p : I) {t : ℝ} (ht : 0 < t) :
    ((bernoulliBoolPMF (Fin n) p).toOuterMeasure
        {z | (n : ℝ) * (p : ℝ) + t < (weight z : ℝ)}).toReal ≤
      (n : ℝ) / (4 * t ^ 2) := by
  classical
  let μ := bernoulliBoolPMF (Fin n) p
  -- Compute variance `∑ z, μ(z) * (weight z - n * p)^2 = n * p * (1 - p) ≤ n / 4`.
  have hpair : ∀ i j : Fin n,
      ∑ z : BitString n, (μ z).toReal * (((z i).toNat : ℝ) - (p : ℝ)) *
          (((z j).toNat : ℝ) - (p : ℝ)) =
      if i = j then (p : ℝ) * (1 - (p : ℝ)) else 0 := by
    intro i j
    -- Expand via `productBoolPMF_apply_toReal` and factor out coordinate `i` (and `j` if `i ≠ j`).
    have hfactor : ∀ (g : Fin n → Bool → ℝ),
        ∑ z : BitString n, (μ z).toReal * ∏ u : Fin n, g u (z u) =
        ∏ u : Fin n, ((p : ℝ) * g u true + (1 - (p : ℝ)) * g u false) := by
      intro g
      have hprod : ∀ z : BitString n,
          (μ z).toReal * ∏ u : Fin n, g u (z u) =
          ∏ u : Fin n, (if z u then (p : ℝ) else 1 - (p : ℝ)) * g u (z u) := by
        intro z
        rw [show μ = bernoulliBoolPMF (Fin n) p from rfl, bernoulliBoolPMF_eq_product,
          productBoolPMF_apply_toReal, ← Finset.prod_mul_distrib]
      simp_rw [hprod]
      rw [← Fintype.prod_sum (f := fun u b => (if b then (p : ℝ) else 1 - (p : ℝ)) * g u b)]
      refine Finset.prod_congr rfl fun u _ => by simp
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      let g : Fin n → Bool → ℝ := fun u b =>
        if u = i then ((b.toNat : ℝ) - (p : ℝ)) ^ 2 else 1
      have hlhs : ∑ z : BitString n, (μ z).toReal * (((z i).toNat : ℝ) - (p : ℝ)) *
            (((z i).toNat : ℝ) - (p : ℝ)) =
          ∑ z : BitString n, (μ z).toReal * ∏ u : Fin n, g u (z u) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hp : ∏ u : Fin n, g u (z u) = (((z i).toNat : ℝ) - (p : ℝ)) ^ 2 := by
          rw [Finset.prod_eq_single i]
          · simp [g]
          · intro u _ hui; simp [g, hui]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hp]; ring
      rw [hlhs, hfactor g, Finset.prod_eq_single i]
      · simp only [g, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
        ring
      · intro u _ hui; simp only [g, hui, ↓reduceIte]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      let g : Fin n → Bool → ℝ := fun u b =>
        if u = i ∨ u = j then (b.toNat : ℝ) - (p : ℝ) else 1
      have hlhs : ∑ z : BitString n, (μ z).toReal * (((z i).toNat : ℝ) - (p : ℝ)) *
            (((z j).toNat : ℝ) - (p : ℝ)) =
          ∑ z : BitString n, (μ z).toReal * ∏ u : Fin n, g u (z u) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hp : ∏ u : Fin n, g u (z u) =
            (((z i).toNat : ℝ) - (p : ℝ)) * (((z j).toNat : ℝ) - (p : ℝ)) := by
          rw [← Finset.prod_subset (s₁ := ({i, j} : Finset (Fin n))) (Finset.subset_univ _)]
          · rw [Finset.prod_pair hij]; simp [g]
          · intro u _ hu
            have hu1 : u ≠ i := fun h => hu (by simp [h])
            have hu2 : u ≠ j := fun h => hu (by simp [h])
            simp [g, hu1, hu2]
        rw [hp]; ring
      rw [hlhs, hfactor g]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [g, true_or, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
        Nat.cast_zero]
      ring
  have hvar : ∑ z : BitString n, (μ z).toReal * ((weight z : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hdiff : ∀ z : BitString n,
        (weight z : ℝ) - (n : ℝ) * (p : ℝ) = ∑ i : Fin n, (((z i).toNat : ℝ) - (p : ℝ)) := by
      intro z
      rw [weight_eq_sum_toNat, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hdiff, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ i : Fin n, ∑ z : BitString n, ∑ j : Fin n,
          (μ z).toReal * ((((z i).toNat : ℝ) - (p : ℝ)) * (((z j).toNat : ℝ) - (p : ℝ)))) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ z : BitString n,
          (μ z).toReal * (((z i).toNat : ℝ) - (p : ℝ)) * (((z j).toNat : ℝ) - (p : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hswap2]
    simp_rw [hpair]
    simp [mul_assoc]
  have hvar_le : ∑ z : BitString n, (μ z).toReal * ((weight z : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ≤
      (n : ℝ) / 4 := by
    rw [hvar]
    have hp4 : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hcheb : t ^ 2 * (μ.toOuterMeasure {z | (n : ℝ) * (p : ℝ) + t < (weight z : ℝ)}).toReal ≤
      ∑ z : BitString n, (μ z).toReal * ((weight z : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : (n : ℝ) * (p : ℝ) + t < (weight z : ℝ)
    · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte]
      have hsq : t ^ 2 ≤ ((weight z : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := by nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have h4t : (0 : ℝ) < 4 * t ^ 2 := by positivity
  rw [le_div_iff₀ h4t]
  linarith

/-- Under `bernoulliBoolPMF (Fin n) p`, the probability that every set in a pairwise-disjoint
family `{N i | i ∈ J}` contains at least one `false` bit equals `∏_{i ∈ J} (1 - p^|N i|)`. -/
private theorem bernoulliBoolPMF_disjoint_not_all_true {n : ℕ} (p : I)
    (J : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (N i) (N j)) :
    ((bernoulliBoolPMF (Fin n) p).toOuterMeasure
        {z | ∀ i ∈ J, ∃ a ∈ N i, z a = false}).toReal =
      ∏ i ∈ J, (1 - (p : ℝ) ^ (N i).card) := by
  classical
  let μ := bernoulliBoolPMF (Fin n) p
  -- Factor over `J` by induction on `J` using independence of disjoint coordinate blocks.
  have hind : ∀ (S : Finset (Fin n)), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (N i) (N j)) →
      ∀ (U : Finset (Fin n)), (∀ i ∈ S, Disjoint (N i) U) →
      ∀ (P : BitString n → Prop), (∀ x y : BitString n, (∀ a ∈ U, x a = y a) → (P x ↔ P y)) →
      (μ.toOuterMeasure {z | P z ∧ ∀ i ∈ S, ∃ a ∈ N i, z a = false}).toReal =
        (μ.toOuterMeasure {z | P z}).toReal * ∏ i ∈ S, (1 - (p : ℝ) ^ (N i).card) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ _ _ _ _
      simp
    | insert i₀ S hi₀ ih =>
      intro hSdisj U hUdisj P hPdep
      let U' : Finset (Fin n) := U ∪ N i₀
      let P' : BitString n → Prop := fun z => P z ∧ ∃ a ∈ N i₀, z a = false
      have hP'dep : ∀ x y : BitString n, (∀ a ∈ U', x a = y a) → (P' x ↔ P' y) := by
        intro x y hxy
        have h1 : P x ↔ P y := hPdep x y fun a ha => hxy a (Finset.mem_union_left _ ha)
        have h2 : (∃ a ∈ N i₀, x a = false) ↔ (∃ a ∈ N i₀, y a = false) := by
          constructor <;> rintro ⟨a, ha, hza⟩
          · exact ⟨a, ha, (hxy a (Finset.mem_union_right _ ha)).symm.trans hza⟩
          · exact ⟨a, ha, (hxy a (Finset.mem_union_right _ ha)).trans hza⟩
        exact and_congr h1 h2
      have hSdisj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (N i) (N j) :=
        fun i hi j hj hij =>
          hSdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hU'disj : ∀ i ∈ S, Disjoint (N i) U' := fun i hi =>
        Finset.disjoint_union_right.2 ⟨hUdisj i (Finset.mem_insert_of_mem hi),
          hSdisj i (Finset.mem_insert_of_mem hi) i₀ (Finset.mem_insert_self _ _)
            (fun h => hi₀ (h ▸ hi))⟩
      have hev_eq : {z : BitString n | P z ∧ ∀ i ∈ insert i₀ S, ∃ a ∈ N i, z a = false} =
          {z | P' z ∧ ∀ i ∈ S, ∃ a ∈ N i, z a = false} := by
        ext z; simp [P', and_assoc]
      rw [hev_eq, ih hSdisj' U' hU'disj P' hP'dep, Finset.prod_insert hi₀]
      -- Now factor `(μ.toOuterMeasure {z | P z ∧ ∃ a ∈ N i₀, z a = false}).toReal`
      -- `= (μ.toOuterMeasure {z | P z}).toReal * (1 - p^|N i₀|)`!
      suffices hsingle : (μ.toOuterMeasure {z | P z ∧ ∃ a ∈ N i₀, z a = false}).toReal =
          (μ.toOuterMeasure {z | P z}).toReal * (1 - (p : ℝ) ^ (N i₀).card) by
        rw [hsingle]; ring
      -- Split `{P}` into `{P ∧ ∀ a ∈ N i₀, z a = true}` and `{P ∧ ∃ a ∈ N i₀, z a = false}`.
      have hadd : (μ.toOuterMeasure {z | P z ∧ ∃ a ∈ N i₀, z a = false}).toReal +
          (μ.toOuterMeasure {z | P z ∧ ∀ a ∈ N i₀, z a = true}).toReal =
          (μ.toOuterMeasure {z | P z}).toReal := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hPz : P z
        · by_cases hall : ∀ a ∈ N i₀, z a = true
          · have hno : ¬∃ a ∈ N i₀, z a = false := by
              rintro ⟨a, ha, hfa⟩; exact Bool.false_ne_true (hfa.symm.trans (hall a ha))
            simp [hPz, hno]
          · have hex : ∃ a ∈ N i₀, z a = false := by
              push Not at hall
              obtain ⟨a, ha, hne⟩ := hall
              exact ⟨a, ha, Bool.eq_false_iff.2 hne⟩
            simp [hPz, hall, hex]
        · simp [hPz]
      -- Compute `Pr[P ∧ ∀ a ∈ N i₀, z a = true] = Pr[P] * p^|N i₀|` by factoring `BitString n`
      -- over `N i₀` and `(N i₀)ᶜ`!
      have hall_eq : (μ.toOuterMeasure {z | P z ∧ ∀ a ∈ N i₀, z a = true}).toReal =
          (μ.toOuterMeasure {z | P z}).toReal * (p : ℝ) ^ (N i₀).card := by
        let A := N i₀
        let e : BitString n ≃ ({a : Fin n // a ∈ A} → Bool) × ({a : Fin n // a ∉ A} → Bool) :=
          { toFun := fun z => (fun a => z a.1, fun a => z a.1)
            invFun := fun pq a => if ha : a ∈ A then pq.1 ⟨a, ha⟩ else pq.2 ⟨a, ha⟩
            left_inv := fun z => funext fun a => by by_cases ha : a ∈ A <;> simp [ha]
            right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨a, ha⟩ => by simp [ha])
              (funext fun ⟨a, ha⟩ => by simp [ha]) }
        have hP_indep : ∀ (x : {a : Fin n // a ∈ A} → Bool) (y : {a : Fin n // a ∉ A} → Bool),
            P (e.symm (x, y)) ↔ P (e.symm (fun _ => true, y)) := by
          intro x y
          refine hPdep _ _ fun a haU => ?_
          have hnotA : a ∉ A := Finset.disjoint_right.1 (hUdisj i₀ (Finset.mem_insert_self _ _)) haU
          simp [e, hnotA]
        have hmass_prod : ∀ (x : {a : Fin n // a ∈ A} → Bool) (y : {a : Fin n // a ∉ A} → Bool),
            (μ (e.symm (x, y))).toReal =
              (∏ a : {a : Fin n // a ∈ A}, if x a then (p : ℝ) else 1 - (p : ℝ)) *
              (∏ a : {a : Fin n // a ∉ A}, if y a then (p : ℝ) else 1 - (p : ℝ)) := by
          intro x y
          rw [show μ = bernoulliBoolPMF (Fin n) p from rfl, bernoulliBoolPMF_eq_product,
            productBoolPMF_apply_toReal]
          have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
            (fun a => a ∈ A)
            (fun a => if e.symm (x, y) a then (p : ℝ) else 1 - (p : ℝ))).symm
          rw [hsplit]
          congr 1
          · refine Finset.prod_bij (fun a ha => ⟨a, (Finset.mem_filter.1 ha).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨a, ha⟩ _ => ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)
              (fun a ha => by simp [e, (Finset.mem_filter.1 ha).2])
          · refine Finset.prod_bij (fun a ha => ⟨a, (Finset.mem_filter.1 ha).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨a, ha⟩ _ => ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)
              (fun a ha => by simp [e, (Finset.mem_filter.1 ha).2])
        have hsum_x : ∑ x : ({a : Fin n // a ∈ A} → Bool),
            (∏ a : {a : Fin n // a ∈ A}, if x a then (p : ℝ) else 1 - (p : ℝ)) = 1 := by
          rw [← Fintype.prod_sum (f := fun (_ : {a : Fin n // a ∈ A}) (b : Bool) =>
            if b then (p : ℝ) else 1 - (p : ℝ))]
          refine Finset.prod_eq_one fun _ _ => by simp
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
        rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hL :
            (∑ x : {a : Fin n // a ∈ A} → Bool, ∑ y : {a : Fin n // a ∉ A} → Bool,
              if e.symm (x, y) ∈ ({z | P z ∧ ∀ a ∈ N i₀, z a = true} : Set _) then
                (μ (e.symm (x, y))).toReal else 0) =
            (p : ℝ) ^ A.card *
              ∑ y : {a : Fin n // a ∉ A} → Bool,
                if P (e.symm (fun _ => true, y)) then
                  ∏ a : {a : Fin n // a ∉ A}, if y a then (p : ℝ) else 1 - (p : ℝ) else 0 := by
          rw [Finset.sum_eq_single (fun _ => true)]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hall_t : ∀ a ∈ A, e.symm (fun _ => true, y) a = true := fun a ha => by simp [e, ha]
            by_cases hPy : P (e.symm (fun _ => true, y))
            · have hmem : e.symm (fun _ => true, y) ∈
                  ({z | P z ∧ ∀ a ∈ N i₀, z a = true} : Set _) := ⟨hPy, hall_t⟩
              simp only [hmem, hPy, ↓reduceIte, hmass_prod, Finset.prod_const,
                Finset.card_univ, Fintype.card_coe]
            · simp [hPy]
          · intro x _ hx
            refine Finset.sum_eq_zero fun y _ => ?_
            have hnotall : ¬∀ a ∈ A, e.symm (x, y) a = true := by
              intro hall; apply hx; funext ⟨a, ha⟩
              simpa [e, ha] using hall a ha
            simp [A, hnotall]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR :
            (∑ x : {a : Fin n // a ∈ A} → Bool, ∑ y : {a : Fin n // a ∉ A} → Bool,
              if e.symm (x, y) ∈ ({z | P z} : Set _) then (μ (e.symm (x, y))).toReal else 0) =
            ∑ y : {a : Fin n // a ∉ A} → Bool,
              if P (e.symm (fun _ => true, y)) then
                ∏ a : {a : Fin n // a ∉ A}, if y a then (p : ℝ) else 1 - (p : ℝ) else 0 := by
          have hstep : ∀ x : {a : Fin n // a ∈ A} → Bool,
              (∑ y : {a : Fin n // a ∉ A} → Bool,
                if e.symm (x, y) ∈ ({z | P z} : Set _) then (μ (e.symm (x, y))).toReal else 0) =
              (∏ a : {a : Fin n // a ∈ A}, if x a then (p : ℝ) else 1 - (p : ℝ)) *
                ∑ y : {a : Fin n // a ∉ A} → Bool,
                  if P (e.symm (fun _ => true, y)) then
                    ∏ a : {a : Fin n // a ∉ A}, if y a then (p : ℝ) else 1 - (p : ℝ) else 0 := by
            intro x
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Set.mem_ofPred_eq, hP_indep x y]
            by_cases hPy : P (e.symm (fun _ => true, y))
            · simp [hPy, hmass_prod]
            · simp [hPy]
          simp_rw [hstep]
          rw [← Finset.sum_mul, hsum_x, one_mul]
        calc _ = (p : ℝ) ^ A.card *
              ∑ y : {a : Fin n // a ∉ A} → Bool,
                if P (e.symm (fun _ => true, y)) then
                  ∏ a : {a : Fin n // a ∉ A}, if y a then (p : ℝ) else 1 - (p : ℝ) else 0 :=
              (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                by_cases h : e.symm (x, y) ∈ ({z | P z ∧ ∀ a ∈ N i₀, z a = true} : Set _) <;>
                  simp [h]).trans hL
          _ = _ * (p : ℝ) ^ (N i₀).card := by
              rw [mul_comm]; congr 1
              exact hR.symm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                by by_cases h : e.symm (x, y) ∈ ({z | P z} : Set _) <;> simp [h])
      linarith
  have h0 := hind J hdisj ∅ (fun _ _ => Finset.disjoint_empty_right _) (fun _ => True)
    (fun _ _ _ => Iff.rfl)
  have hμuniv : (μ.toOuterMeasure {z : BitString n | True}).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal]
    simp [sum_toReal]
  have hset : {z : BitString n | True ∧ ∀ i ∈ J, ∃ a ∈ N i, z a = false} =
      {z | ∀ i ∈ J, ∃ a ∈ N i, z a = false} := by ext z; simp
  rw [hset, hμuniv, one_mul] at h0
  exact h0

/-- Core of Lemma 5.3 for upper-half slices `k ≥ n / 2` with `n - k ≥ β * n` (`β > 0`). -/
private theorem local_bounded_influence_upper_half_lb {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 < K ∧
      ∀ (n m c d k : ℕ) (hkn : k ≤ n),
        N₀ ≤ n →
        1 ≤ c → 1 ≤ d →
        (n : ℝ) / 2 ≤ (k : ℝ) →
        β * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) →
        K * ((c * d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c * d) ≤ (n : ℝ) →
        ∀ f : BitString m → BitString n,
          IsLocal d f →
          IsInputLocal c f →
          (∀ x : BitString m, weight (f x) = k) →
          1 - ε ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
  classical
  let K : ℝ := max 16 (max (4 * (4 / (3 * ε) + 1)) (2 * (1 / (β * ε) + 1)))
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _)
  let N₀ : ℕ := 16
  refine ⟨K, N₀, hK_pos, fun n m c d k hkn hn hc hd hk_half hnk_ge hcond f hloc hiloc hwt => ?_⟩
  have hcd1 : 1 ≤ c * d := Nat.mul_le_mul hc hd
  have hcd_pos : (0 : ℝ) < (c * d : ℕ) := Nat.cast_pos.2 hcd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let N (i : Fin n) : Finset (Fin n) :=
    insert i ((affectingInputs f i).biUnion (affectedOutputs f))
  have hN_refl : ∀ i : Fin n, i ∈ N i := fun i => Finset.mem_insert_self i _
  have hN_sym : ∀ a b : Fin n, a ∈ N b ↔ b ∈ N a := by
    intro a b
    simp only [N, Finset.mem_insert, Finset.mem_biUnion, mem_affectingInputs, mem_affectedOutputs]
    constructor
    · rintro (rfl | ⟨u, hub, hua⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hua, hub⟩
    · rintro (rfl | ⟨u, hua, hub⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hub, hua⟩
  have hN_card : ∀ i : Fin n, (N i).card ≤ c * d := by
    intro i
    by_cases hemp : affectingInputs f i = ∅
    · have hNi : N i = {i} := by simp [N, hemp]
      rw [hNi, Finset.card_singleton]; exact hcd1
    · have hne : (affectingInputs f i).Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
      obtain ⟨u, hu⟩ := hne
      have hi_mem : i ∈ (affectingInputs f i).biUnion (affectedOutputs f) :=
        Finset.mem_biUnion.2 ⟨u, hu,
          (mem_affectedOutputs f u i).2 ((mem_affectingInputs f u i).1 hu)⟩
      have hNi : N i = (affectingInputs f i).biUnion (affectedOutputs f) :=
        Finset.insert_eq_of_mem hi_mem
      rw [hNi]
      calc ((affectingInputs f i).biUnion (affectedOutputs f)).card
          ≤ ∑ u ∈ affectingInputs f i, (affectedOutputs f u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ affectingInputs f i, c := Finset.sum_le_sum fun u _ => isInputLocal_iff.1 hiloc u
        _ = (affectingInputs f i).card * c := by simp
        _ ≤ d * c := Nat.mul_le_mul_right c (isLocal_iff.1 hloc i)
        _ = c * d := Nat.mul_comm d c
  obtain ⟨L, hLdisj, hLcard⟩ := exists_disjoint_neighborhoods hcd1 N hN_refl hN_sym hN_card
  have hL_ge : K * (2 : ℝ) ^ (c * d) ≤ (L.card : ℝ) := by
    have h1 : (n : ℝ) ≤ (L.card : ℝ) * ((c * d : ℕ) : ℝ) ^ 2 := by exact_mod_cast hLcard
    have h2 : K * ((c * d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c * d) ≤
        (L.card : ℝ) * ((c * d : ℕ) : ℝ) ^ 2 := hcond.trans h1
    have hsq : (0 : ℝ) < ((c * d : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  -- Key structural contradiction: no `i : Fin n` can have both `∃ x₀, f x₀ i = false` and
  -- `∃ x₁, ∀ a ∈ N i, f x₁ a = true`.
  have hno_both : ∀ i : Fin n,
      (∀ x : BitString m, f x i = true) ∨ (∀ x : BitString m, ∃ a ∈ N i, f x a = false) := by
    intro i
    by_cases htrue : ∀ x : BitString m, f x i = true
    · exact Or.inl htrue
    · refine Or.inr fun x₁ => ?_
      push Not at htrue
      obtain ⟨x₀, hx₀⟩ := htrue
      have hx₀f : f x₀ i = false := Bool.eq_false_iff.2 hx₀
      by_contra hno
      push Not at hno
      have hall1 : ∀ a ∈ N i, f x₁ a = true := fun a ha => Bool.eq_true_of_not_eq_false (hno a ha)
      let x' : BitString m := fun u => if u ∈ affectingInputs f i then x₀ u else x₁ u
      have hfx'_i : f x' i = false := by
        rw [← hx₀f]
        exact eval_eq_of_eq_on_affectingInputs f i fun u hu => by simp only [x', hu, ↓reduceIte]
      have hfx'_le : ∀ j : Fin n, f x' j ≤ f x₁ j := by
        intro j
        by_cases hjN : j ∈ N i
        · rw [hall1 j hjN]; exact Bool.le_true _
        · have heq : f x' j = f x₁ j := by
            refine eval_eq_of_eq_on_affectingInputs f j fun u hu => ?_
            have hunot : u ∉ affectingInputs f i := fun hui =>
              hjN (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨u, hui,
                (mem_affectedOutputs f u j).2 ((mem_affectingInputs f u j).1 hu)⟩))
            simp only [x', hunot, ↓reduceIte]
          rw [heq]
      have hlt : weight (f x') < weight (f x₁) := by
        rw [weight, weight]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun heq => ?_⟩)
        · have hj1 : f x' j = true := (Finset.mem_filter.1 hj).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            le_antisymm (Bool.le_true _) (hj1 ▸ hfx'_le j)⟩
        · have hi_in : i ∈ Finset.univ.filter fun j : Fin n => f x₁ j = true :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hall1 i (hN_refl i)⟩
          rw [← heq, Finset.mem_filter] at hi_in
          exact Bool.false_ne_true (hfx'_i.symm.trans hi_in.2)
      rw [hwt x', hwt x₁] at hlt
      omega
  let Iset : Finset (Fin n) := L.filter fun i => ∀ x : BitString m, f x i = true
  let Jset : Finset (Fin n) := L.filter fun i => ¬∀ x : BitString m, f x i = true
  have hIJ_card : Iset.card + Jset.card = L.card :=
    Finset.card_filter_add_card_filter_not (s := L) (fun i => ∀ x : BitString m, f x i = true)
  by_cases hIbig : (L.card : ℝ) / 2 ≤ (Iset.card : ℝ)
  · -- Case 1: `|Iset| ≥ |L| / 2`, distinguish via `E = {y | ∀ i ∈ Iset, y i = true}`.
    let E : Set (BitString n) := {y | ∀ i ∈ Iset, y i = true}
    have htv := abs_toOuterMeasure_toReal_sub_le_dist (sampledDist f) (uniformSlice n k hkn) E
    have hfE : ((sampledDist f).toOuterMeasure E).toReal = 1 := by
      rw [sampledDist_eq_map, PMF.toOuterMeasure_map_apply]
      have huniv : f ⁻¹' E = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        intro i hi; exact (Finset.mem_filter.1 hi).2 x
      rw [huniv, toOuterMeasure_apply_toReal]
      simp
    have hUE : ((uniformSlice n k hkn).toOuterMeasure E).toReal ≤ ε := by
      -- Map `y ↦ !y` to reduce `{∀ i ∈ Iset, y i = true}` on weight `k` to
      -- `{∀ i ∈ Iset, y i = false}` on weight `n - k`.
      rw [uniformSlice_eq_uniformOfFinset, toOuterMeasure_uniformOfFinset_toReal, card_weightLayer]
      have hcard_eq :
          ((weightLayer n k).filter (fun y => y ∈ E)).card = (n - Iset.card).choose (n - k) := by
        have hbij : ((weightLayer n k).filter (fun y => y ∈ E)).card =
            ((Finset.univ \ Iset).powersetCard (n - k)).card := by
          refine Finset.card_bij (fun y _ => Finset.univ.filter fun i => y i = false) ?_ ?_ ?_
          · intro y hy
            have hy' := Finset.mem_filter.1 hy
            refine Finset.mem_powersetCard.2 ⟨fun i hi => ?_, ?_⟩
            · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ i, fun hiI => ?_⟩
              exact Bool.false_ne_true ((Finset.mem_filter.1 hi).2.symm.trans (hy'.2 i hiI))
            · have hadd := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin n))) (fun i => y i = true)
              have hf : (Finset.univ.filter fun i : Fin n => ¬y i = true) =
                  Finset.univ.filter fun i : Fin n => y i = false := by ext i; simp
              rw [hf, Finset.card_univ, Fintype.card_fin] at hadd
              have hwy : weight y = k := mem_weightLayer.1 hy'.1
              change weight y + _ = n at hadd
              omega
          · intro y₁ _ y₂ _ heq
            funext i
            have hiff : y₁ i = false ↔ y₂ i = false := by
              have := Finset.ext_iff.1 heq i
              simpa using this
            cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
          · intro A hA
            obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hA
            let y : BitString n := fun i => decide (i ∉ A)
            have hfiltF : (Finset.univ.filter fun i : Fin n => y i = false) = A := by
              ext i; simp [y]
            have hwy : weight y = k := by
              have hadd := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin n))) (fun i => y i = true)
              have hf : (Finset.univ.filter fun i : Fin n => ¬y i = true) = A := by
                have h1 : (Finset.univ.filter fun i : Fin n => ¬y i = true) =
                    Finset.univ.filter fun i : Fin n => y i = false := by ext i; simp
                rw [h1, hfiltF]
              rw [hf, hAcard, Finset.card_univ, Fintype.card_fin] at hadd
              change weight y + (n - k) = n at hadd
              omega
            refine ⟨y, Finset.mem_filter.2 ⟨mem_weightLayer.2 hwy, fun i hiI => ?_⟩, hfiltF⟩
            have hnotA : i ∉ A := fun hiA => (Finset.mem_sdiff.1 (hAsub hiA)).2 hiI
            simp [y, hnotA]
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ Iset),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq, ← Nat.choose_symm hkn]
      have hIle : Iset.card ≤ n := (Finset.card_le_univ Iset).trans_eq (Fintype.card_fin n)
      have hexp := choose_sub_le_choose_mul_exp hIle (n - k)
      have hc_pos : (0 : ℝ) < n.choose (n - k) := Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le n k))
      have hdiv_le : ((n - Iset.card).choose (n - k) : ℝ) / (n.choose (n - k) : ℝ) ≤
          Real.exp (-((Iset.card : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) :=
        (div_le_iff₀ hc_pos).2 (by linarith)
      refine hdiv_le.trans ?_
      have hI_ge_K : K / 2 ≤ (Iset.card : ℝ) := by
        have h2cd : (1 : ℝ) ≤ (2 : ℝ) ^ (c * d) := one_le_pow₀ (by norm_num)
        nlinarith
      have harg : 1 / ε ≤ (Iset.card : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        have h1 : (K / 2) * (β * (n : ℝ)) ≤ (Iset.card : ℝ) * ((n - k : ℕ) : ℝ) :=
          mul_le_mul hI_ge_K hnk_ge (by positivity) (Nat.cast_nonneg _)
        have h2 : (K / 2) * β ≤ (Iset.card : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; linarith
        have hK_ge : 2 * (1 / (β * ε) + 1) ≤ K :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h3 : 1 / ε ≤ (K / 2) * β := by
          have hmul : (1 / (β * ε) + 1) * β ≤ (K / 2) * β :=
            mul_le_mul_of_nonneg_right (by linarith) hβ.le
          have hl : (1 / (β * ε) + 1) * β = 1 / ε + β := by field_simp [hβ.ne', hε.ne']
          linarith
        linarith
      have hexp2 : Real.exp (-((Iset.card : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
          Real.exp (-(1 / ε)) := Real.exp_le_exp.2 (by linarith)
      have hexp3 : Real.exp (-(1 / ε)) ≤ ε := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε, ← one_div]
        have hlt := Real.add_one_lt_exp (show (1 / ε) ≠ 0 by positivity)
        linarith
      exact hexp2.trans hexp3
    have habs : ((sampledDist f).toOuterMeasure E).toReal -
        ((uniformSlice n k hkn).toOuterMeasure E).toReal ≤
        |((sampledDist f).toOuterMeasure E).toReal -
          ((uniformSlice n k hkn).toOuterMeasure E).toReal| := le_abs_self _
    linarith
  · -- Case 2: `|Jset| ≥ |L| / 2`, distinguish via `E = {y | ∀ i ∈ Jset, ∃ a ∈ N i, y a = false}`.
    push Not at hIbig
    have hJbig : (L.card : ℝ) / 2 ≤ (Jset.card : ℝ) := by
      have hcast : (Iset.card : ℝ) + (Jset.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hIJ_card
      linarith
    let E : Set (BitString n) := {y | ∀ i ∈ Jset, ∃ a ∈ N i, y a = false}
    have hE_low : IsLowerSet E := by
      intro y z hzy hy i hi
      obtain ⟨a, ha, hya⟩ := hy i hi
      have hza : z a ≤ y a := hzy a
      refine ⟨a, ha, ?_⟩
      cases hza' : z a
      · rfl
      · rw [hya, hza'] at hza; exact absurd hza (by decide)
    have htv := abs_toOuterMeasure_toReal_sub_le_dist (sampledDist f) (uniformSlice n k hkn) E
    have hfE : ((sampledDist f).toOuterMeasure E).toReal = 1 := by
      rw [sampledDist_eq_map, PMF.toOuterMeasure_map_apply]
      have huniv : f ⁻¹' E = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        intro i hi
        have hnot : ¬∀ y : BitString m, f y i = true := (Finset.mem_filter.1 hi).2
        exact (hno_both i).resolve_left hnot x
      rw [huniv, toOuterMeasure_apply_toReal]
      simp
    -- Use `p' = k / n - 1 / √n` and compare `U_k^n` to `bernoulliBoolPMF (Fin n) p'`.
    have hsqrt_ge : 4 * ((c * d : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ K := le_max_left _ _
      have h2cd : (1 : ℝ) ≤ (2 : ℝ) ^ (c * d) := one_le_pow₀ (by norm_num)
      have hsq : (4 * ((c * d : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have h1 : 16 * ((c * d : ℕ) : ℝ) ^ 2 ≤ K * ((c * d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c * d) :=
          calc 16 * ((c * d : ℕ) : ℝ) ^ 2
              ≤ K * ((c * d : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
            _ ≤ K * ((c * d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c * d) :=
                le_mul_of_one_le_right (by positivity) h2cd
        linarith
      exact (Real.le_sqrt (by positivity) hn_pos.le).2 hsq
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hp'_ge0 : 0 ≤ (k : ℝ) / (n : ℝ) - 1 / Real.sqrt (n : ℝ) := by
      have h1 : 1 / 2 ≤ (k : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).2 (by linarith)
      have h2 : 1 / Real.sqrt (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
        have hcd1R : (1 : ℝ) ≤ (c * d : ℕ) := by exact_mod_cast hcd1
        linarith
      linarith
    have hp'_le1 : (k : ℝ) / (n : ℝ) - 1 / Real.sqrt (n : ℝ) ≤ 1 := by
      have h1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (by exact_mod_cast hkn)
      have h2 : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
      linarith
    let p' : I := ⟨(k : ℝ) / (n : ℝ) - 1 / Real.sqrt (n : ℝ), hp'_ge0, hp'_le1⟩
    have hwt_prob : (3 / 4 : ℝ) ≤
        ((bernoulliBoolPMF (Fin n) p').toOuterMeasure {z | weight z ≤ k}).toReal := by
      have hcheb := bernoulliBoolPMF_weight_gt_le (n := n) p' (t := Real.sqrt (n : ℝ)) hsqrt_pos
      have hnp : (n : ℝ) * (p' : ℝ) + Real.sqrt (n : ℝ) = (k : ℝ) := by
        change (n : ℝ) * ((k : ℝ) / (n : ℝ) - 1 / Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) = (k : ℝ)
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_pos.ne']
        nlinarith
      rw [hnp, Real.sq_sqrt hn_pos.le] at hcheb
      have hdiv4 : (n : ℝ) / (4 * (n : ℝ)) = 1 / 4 := by field_simp [hn_pos.ne']
      rw [hdiv4] at hcheb
      have hcompl := toOuterMeasure_toReal_add_compl (bernoulliBoolPMF (Fin n) p')
        {z : BitString n | weight z ≤ k}
      have hset : ({z : BitString n | weight z ≤ k}ᶜ : Set (BitString n)) =
          {z | (k : ℝ) < (weight z : ℝ)} := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Nat.cast_lt]
      rw [hset] at hcompl
      linarith
    have hdecomp := uniformSlice_mul_bernoulli_weight_le' hkn p' hE_low
    have hJdisj : ∀ i ∈ Jset, ∀ j ∈ Jset, i ≠ j → Disjoint (N i) (N j) :=
      fun i hi j hj hij => hLdisj i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
    have hprod_eq := bernoulliBoolPMF_disjoint_not_all_true p' Jset N hJdisj
    -- Lower bound `(p')^(c * d) ≥ 1 / (2 * 2^(c * d))`.
    have hp'_pow : 1 / (2 * (2 : ℝ) ^ (c * d)) ≤ (p' : ℝ) ^ (c * d) := by
      have hbase : (1 / 2 : ℝ) * (1 - 2 / Real.sqrt (n : ℝ)) ≤ (p' : ℝ) := by
        have h1 : 1 / 2 ≤ (k : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).2 (by linarith)
        have hlhs : (1 / 2 : ℝ) * (1 - 2 / Real.sqrt (n : ℝ)) = 1 / 2 - 1 / Real.sqrt (n : ℝ) := by
          ring
        change (1 / 2 : ℝ) * (1 - 2 / Real.sqrt (n : ℝ)) ≤
          (k : ℝ) / (n : ℝ) - 1 / Real.sqrt (n : ℝ)
        linarith
      have h2sqrt : 2 / Real.sqrt (n : ℝ) ≤ 1 := by
        rw [div_le_one hsqrt_pos]
        have hcd1R : (1 : ℝ) ≤ (c * d : ℕ) := by exact_mod_cast hcd1
        linarith
      have hbern := one_sub_mul_le_one_sub_pow
        (x := 2 / Real.sqrt (n : ℝ)) (by positivity) h2sqrt (c * d)
      have hhalf : 1 / 2 ≤ 1 - ((c * d : ℕ) : ℝ) * (2 / Real.sqrt (n : ℝ)) := by
        have h1 : ((c * d : ℕ) : ℝ) * (2 / Real.sqrt (n : ℝ)) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hsqrt_pos (by norm_num)]
          linarith
        linarith
      calc 1 / (2 * (2 : ℝ) ^ (c * d))
          = (1 / 2 : ℝ) ^ (c * d) * (1 / 2 : ℝ) := by rw [one_div_pow]; ring
        _ ≤ (1 / 2 : ℝ) ^ (c * d) * (1 - 2 / Real.sqrt (n : ℝ)) ^ (c * d) :=
            mul_le_mul_of_nonneg_left (hhalf.trans hbern) (by positivity)
        _ = ((1 / 2 : ℝ) * (1 - 2 / Real.sqrt (n : ℝ))) ^ (c * d) := (mul_pow _ _ _).symm
        _ ≤ (p' : ℝ) ^ (c * d) :=
            pow_le_pow_left₀ (by positivity) hbase (c * d)
    have hber_le : ((bernoulliBoolPMF (Fin n) p').toOuterMeasure E).toReal ≤
        Real.exp (-((Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d)))) := by
      rw [hprod_eq]
      have hterm : ∀ i ∈ Jset, 1 - (p' : ℝ) ^ (N i).card ≤
          Real.exp (-(1 / (2 * (2 : ℝ) ^ (c * d)))) := by
        intro i _
        have hp_le : (p' : ℝ) ^ (c * d) ≤ (p' : ℝ) ^ (N i).card :=
          pow_le_pow_of_le_one p'.2.1 p'.2.2 (hN_card i)
        have h1 : 1 - (p' : ℝ) ^ (N i).card ≤ 1 - 1 / (2 * (2 : ℝ) ^ (c * d)) := by linarith
        exact h1.trans (Real.one_sub_le_exp_neg _)
      have hprod_le : ∏ i ∈ Jset, (1 - (p' : ℝ) ^ (N i).card) ≤
          (Real.exp (-(1 / (2 * (2 : ℝ) ^ (c * d))))) ^ Jset.card := by
        have h0 : ∀ i ∈ Jset, 0 ≤ 1 - (p' : ℝ) ^ (N i).card := fun i _ =>
          sub_nonneg.2 (pow_le_one₀ p'.2.1 p'.2.2)
        have hgen : ∀ S : Finset (Fin n),
            (∀ i ∈ S, 1 - (p' : ℝ) ^ (N i).card ≤ Real.exp (-(1 / (2 * (2 : ℝ) ^ (c * d))))) →
            (∀ i ∈ S, 0 ≤ 1 - (p' : ℝ) ^ (N i).card) →
            ∏ i ∈ S, (1 - (p' : ℝ) ^ (N i).card) ≤
              (Real.exp (-(1 / (2 * (2 : ℝ) ^ (c * d))))) ^ S.card := by
          intro S
          induction S using Finset.induction with
          | empty => intros; simp
          | insert a s ha ih =>
            intro ht hnn
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (ht a (Finset.mem_insert_self a s))
              (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
                (fun i hi => hnn i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi))
              (Real.exp_pos _).le
        exact hgen Jset hterm h0
      calc ∏ i ∈ Jset, (1 - (p' : ℝ) ^ (N i).card)
          ≤ (Real.exp (-(1 / (2 * (2 : ℝ) ^ (c * d))))) ^ Jset.card := hprod_le
        _ = Real.exp (-((Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : 4 / (3 * ε) ≤ (Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d)) := by
      have h1 : (K / 2) * (2 : ℝ) ^ (c * d) ≤ (Jset.card : ℝ) := by linarith
      have h2 : K / 4 ≤ (Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hK_ge : 4 * (4 / (3 * ε) + 1) ≤ K :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hexp_le : Real.exp (-((Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d)))) ≤ (3 / 4 : ℝ) * ε := by
      have h1 := Real.exp_le_exp.2 (show -((Jset.card : ℝ) / (2 * (2 : ℝ) ^ (c * d))) ≤
        -(4 / (3 * ε)) by linarith)
      refine h1.trans ?_
      rw [Real.exp_neg]
      have h34 : 0 < (3 / 4 : ℝ) * ε := by positivity
      rw [inv_le_comm₀ (Real.exp_pos _) h34]
      have hinv : ((3 / 4 : ℝ) * ε)⁻¹ = 4 / (3 * ε) := by field_simp [hε.ne']
      rw [hinv]
      have hlt := Real.add_one_lt_exp (show (4 / (3 * ε)) ≠ 0 by positivity)
      linarith
    have hUE : ((uniformSlice n k hkn).toOuterMeasure E).toReal ≤ ε := by
      have h1 :
          ((uniformSlice n k hkn).toOuterMeasure E).toReal * (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) * ε := by
        calc _ ≤ ((uniformSlice n k hkn).toOuterMeasure E).toReal *
                ((bernoulliBoolPMF (Fin n) p').toOuterMeasure {z | weight z ≤ k}).toReal :=
              mul_le_mul_of_nonneg_left hwt_prob ENNReal.toReal_nonneg
          _ ≤ ((bernoulliBoolPMF (Fin n) p').toOuterMeasure E).toReal := hdecomp
          _ ≤ (3 / 4 : ℝ) * ε := hber_le.trans hexp_le
      linarith
    have habs : ((sampledDist f).toOuterMeasure E).toReal -
        ((uniformSlice n k hkn).toOuterMeasure E).toReal ≤
        |((sampledDist f).toOuterMeasure E).toReal -
          ((uniformSlice n k hkn).toOuterMeasure E).toReal| := le_abs_self _
    linarith

/-- **Lemma 5.3 (`lem:switching-network-lb`, `random.tex:1121`)**: For every constant `α ∈ (0, 1)`
and every `ε > 0`, there exist `K > 0` and `N₀` such that whenever `n ≥ N₀`, `|k - α n| ≤ 1`,
`c ≥ 1`, `d ≥ 1`, and `K * (c * d)^2 * 2^(c * d) ≤ n` (i.e., `n / (cd)^2 = ω(2^(cd))`), every
`d`-local, `c`-input-local sampler supported within `weightLayer n k` produces a distribution at
statistical distance at least `1 - ε` from `U_k^n`. -/
theorem local_bounded_influence_linear_slice_lb (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (K : ℝ) (N₀ : ℕ), 0 < K ∧
        ∀ (n m c d k : ℕ) (hkn : k ≤ n),
          N₀ ≤ n →
          1 ≤ c → 1 ≤ d →
          |(k : ℝ) - α * (n : ℝ)| ≤ 1 →
          K * ((c * d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (c * d) ≤ (n : ℝ) →
          ∀ f : BitString m → BitString n,
            IsLocal d f →
            IsInputLocal c f →
            (∀ y ∈ (sampledDist f).support, weight y = k) →
            1 - ε ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
  intro ε hε
  let β : ℝ := min α (1 - α) / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨K, N₁, hK, hupper⟩ := local_bounded_influence_upper_half_lb hβ hε
  let N₀ : ℕ := max N₁ (Nat.ceil (1 / β) + 1)
  refine ⟨K, N₀, hK, fun n m c d k hkn hn hc hd hkα hcond f hloc hiloc hsupp => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hβn : 1 ≤ β * (n : ℝ) := by
    have h1 : Nat.ceil (1 / β) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : (Nat.ceil (1 / β) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : 1 / β ≤ (n : ℝ) := by linarith [Nat.le_ceil (1 / β)]
    exact (div_le_iff₀ hβ).1 h3 |> fun h => by linarith
  have hwt : ∀ x : BitString m, weight (f x) = k := fun x =>
    hsupp (f x) ((mem_support_sampledDist_iff f (f x)).2 ⟨x, rfl⟩)
  by_cases hhalf : (n : ℝ) / 2 ≤ (k : ℝ)
  · have hnk_ge : β * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]
      have h1 : (k : ℝ) - α * (n : ℝ) ≤ 1 := (abs_le.1 hkα).2
      have h2 : 2 * β ≤ 1 - α := by dsimp [β]; linarith [min_le_right α (1 - α)]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact hupper n m c d k hkn hn1 hc hd hhalf hnk_ge hcond f hloc hiloc hwt
  · -- Flip all output bits to move from weight `k < n / 2` to weight `n - k > n / 2`.
    push Not at hhalf
    let flip : BitString n ≃ BitString n :=
      { toFun := fun y j => !y j
        invFun := fun y j => !y j
        left_inv := fun y => funext fun j => Bool.not_not (y j)
        right_inv := fun y => funext fun j => Bool.not_not (y j) }
    let f' : BitString m → BitString n := fun x => flip (f x)
    have hhalf' : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]; linarith
    have hnk'_ge : β * (n : ℝ) ≤ ((n - (n - k) : ℕ) : ℝ) := by
      have heq : n - (n - k) = k := Nat.sub_sub_self hkn
      rw [heq]
      have h1 : -(1 : ℝ) ≤ (k : ℝ) - α * (n : ℝ) := (abs_le.1 hkα).1
      have h2 : 2 * β ≤ α := by dsimp [β]; linarith [min_le_left α (1 - α)]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hwt' : ∀ x : BitString m, weight (f' x) = n - k := fun x => by
      have hfeq : f' x = fun j => !f x j := rfl
      rw [hfeq, weight_not, hwt x]
      simp
    have hmain := hupper n m c d (n - k) (Nat.sub_le n k) hn1 hc hd hhalf' hnk'_ge hcond f'
      (IsLocal.neg_outputs hloc) (IsInputLocal.neg_outputs hiloc) hwt'
    have hmap_f : sampledDist f' = (sampledDist f).map flip := by
      rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]; rfl
    have hmap_U : (uniformSlice n k hkn).map flip = uniformSlice n (n - k) (Nat.sub_le n k) := by
      ext z
      rw [PMF.map_apply, tsum_eq_single (flip z)]
      · have hwf : weight (flip z) = n - weight z := by simpa [flip] using weight_not z
        have hwl : weight z ≤ n := weight_le_length z
        have hiff : weight (flip z) = k ↔ weight z = n - k := by rw [hwf]; omega
        simp only [show flip (flip z) = z from flip.apply_symm_apply z, ↓reduceIte,
          uniformSlice_apply, hiff, Nat.choose_symm hkn]
      · intro y hy
        have hne : z ≠ flip y := fun h => hy (by rw [h]; exact (flip.symm_apply_apply y).symm)
        simp [hne]
    have hle : dist (sampledDist f') (uniformSlice n (n - k) (Nat.sub_le n k)) ≤
        dist (sampledDist f) (uniformSlice n k hkn) := by
      rw [hmap_f, ← hmap_U]
      exact dist_map_le _ _ flip
    exact hmain.trans hle

/-! ### Corollary 5.4: `Ω(log log n)` Depth Lower Bound for Switching Networks -/

/-- **Corollary 5.4 (`cor:switching-network-lb`, `random.tex:1148`)**: For every constant
`α ∈ (0, 1)` and every `ε > 0`, there exist `τ > 0` and `N₀` such that for all `n ≥ N₀` and
`k ≤ n` with `|k - α n| ≤ 1`, any switching network `net` of depth `d ≤ τ * log (log n)` generates
a distribution at statistical distance at least `1 - ε` from `U_k^n`. -/
theorem switchingNetwork_linear_slice_depth_lb (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (τ : ℝ) (N₀ : ℕ), 0 < τ ∧
        ∀ (n d k : ℕ) (hkn : k ≤ n),
          N₀ ≤ n →
          (d : ℝ) ≤ τ * Real.log (Real.log (n : ℝ)) →
          |(k : ℝ) - α * (n : ℝ)| ≤ 1 →
          ∀ net : SwitchingNetwork n d,
            1 - ε ≤ dist (net.dist k) (uniformSlice n k hkn) := by
  intro ε hε
  obtain ⟨K, N₁, hK, hlb⟩ := local_bounded_influence_linear_slice_lb α hα0 hα1 ε hε
  -- Pick `τ = 1 / 4`: then `4^d ≤ (log n)^(1/2)`, so `K * (4^d)^2 * 2^(4^d) ≤ n` for large `n`.
  let L₀ : ℝ := max 16 ((max (Real.log K) 0 + 16) ^ 2)
  let N₀ : ℕ := max (max N₁ 16) (Nat.ceil (Real.exp L₀) + 1)
  refine ⟨1 / 4, N₀, by norm_num, fun n d k hkn hn hd hkα net => ?_⟩
  obtain ⟨m, f, hdist, hdd, hiloc, hwt⟩ := switchingNetwork_to_decisionDepth_sampler hkn net
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogn_ge : L₀ ≤ Real.log (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp L₀ ≤ (n : ℝ) := by
      have h3 : (Nat.ceil (Real.exp L₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp L₀)]
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hlog
  have hlogn_16 : (16 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_log_ge : max (Real.log K) 0 + 16 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : (max (Real.log K) 0 + 16) ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) hlogn_ge
    exact (Real.le_sqrt (by positivity) hlogn_pos.le).2 h1
  -- Bound `c * d' = 2^d * 2^d = 4^d ≤ √(log n)`.
  have h4d_le : ((2 ^ d * 2 ^ d : ℕ) : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hcast : ((2 ^ d * 2 ^ d : ℕ) : ℝ) = (4 : ℝ) ^ d := by
      push_cast; rw [← mul_pow]; norm_num
    rw [hcast, ← Real.exp_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ d), Real.log_pow]
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
        norm_num at this; linarith
      have h := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at h
    have hexp_le : (d : ℝ) * Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith
    calc Real.exp ((d : ℝ) * Real.log 4)
        ≤ Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) := Real.exp_le_exp.2 hexp_le
      _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hlogn_pos, mul_comm]
      _ = Real.sqrt (Real.log (n : ℝ)) := (Real.sqrt_eq_rpow _).symm
  have hcond : K * ((2 ^ d * 2 ^ d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ d * 2 ^ d) ≤ (n : ℝ) := by
    let u : ℝ := Real.sqrt (Real.log (n : ℝ))
    have hu_ge : max (Real.log K) 0 + 16 ≤ u := hsqrt_log_ge
    have hu_sq : u ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogn_pos.le
    have h1 : K * ((2 ^ d * 2 ^ d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ d * 2 ^ d) ≤
        K * u ^ 2 * (2 : ℝ) ^ u := by
      have h2rpow : (2 : ℝ) ^ (2 ^ d * 2 ^ d) ≤ (2 : ℝ) ^ u := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h4d_le
      have hsq_le : ((2 ^ d * 2 ^ d : ℕ) : ℝ) ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h4d_le 2
      have hK_nn : 0 ≤ K := hK.le
      calc K * ((2 ^ d * 2 ^ d : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ d * 2 ^ d)
          ≤ K * u ^ 2 * (2 : ℝ) ^ (2 ^ d * 2 ^ d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hK_nn) (by positivity)
        _ ≤ K * u ^ 2 * (2 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_left h2rpow (by positivity)
    refine h1.trans ?_
    rw [← Real.exp_log (by positivity : (0 : ℝ) < K * u ^ 2 * (2 : ℝ) ^ u),
      ← Real.exp_log hn_pos]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hK.ne' (by positivity),
      Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hu_ge16 : (16 : ℝ) ≤ u := by linarith [le_max_right (Real.log K) 0]
    have hlogK : Real.log K ≤ u := (le_max_left _ _).trans (by linarith)
    have hlogu : Real.log u ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < u); linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hu_nn : 0 ≤ u := by linarith
    have h4u : 4 * u ≤ u ^ 2 := by nlinarith
    push_cast
    nlinarith
  rw [← hdist]
  exact hlb n m (2 ^ d) (2 ^ d) k hkn hn1 (Nat.one_le_pow _ _ (by omega))
    (Nat.one_le_pow _ _ (by omega)) hkα hcond f (IsLocal.of_hasDecisionDepth hdd) hiloc
    (fun y hy => by
      obtain ⟨x, rfl⟩ := (mem_support_sampledDist_iff f y).1 hy
      exact hwt x)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness that `SwitchingNetwork.IsPerfect` is inhabited on `n = 4, d = 2` with
nontrivial layers generating distributions on `weightLayer 4 2`. -/
theorem witness_switchingNetwork_perfect :
    ∃ net : SwitchingNetwork 4 2,
      net.IsPerfect ∧
      ∀ coins : Fin 2 → Fin 4 → Bool, weight (net.eval 2 coins) = 2 := by
  let mate0 : Fin 4 → Fin 4 := fun i =>
    if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  let mate1 : Fin 4 → Fin 4 := fun i =>
    if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 3 else 1
  let M₀ : Matching 4 := ⟨mate0, by intro i; fin_cases i <;> decide⟩
  let M₁ : Matching 4 := ⟨mate1, by intro i; fin_cases i <;> decide⟩
  let net : SwitchingNetwork 4 2 := ⟨fun r => if r = 0 then M₀ else M₁⟩
  refine ⟨net, ?_, fun coins => net.weight_eval (by omega) coins⟩
  rw [SwitchingNetwork.isPerfect_iff]
  intro i a
  fin_cases i <;> fin_cases a <;> decide

/-- Non-degenerate witness that `IsRobustSunflower` is inhabited on `Fin 4` with nonempty kernel
`{0}` and disjoint petals `{0, 1}`, `{0, 2}`, `{0, 3}`. -/
theorem witness_robustSunflower_nonempty_kernel :
    let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
    ∃ hℱ : ℱ.Nonempty,
      setFamilyKernel ℱ hℱ = {0} ∧
      IsRobustSunflower ⟨1 / 2, by norm_num, by norm_num⟩ (1 / 8) ℱ := by
  let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  have hℱ : ℱ.Nonempty := by decide
  have hK : setFamilyKernel ℱ hℱ = {0} := by
    ext x
    simp only [mem_setFamilyKernel, ℱ, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  refine ⟨hℱ, hK, isRobustSunflower_iff.2 ⟨hℱ, ?_, ?_⟩⟩
  · rw [hK]; decide
  · rw [hK]
    let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hcompl := toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (Fin 4) p_half)
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ {0}}
    suffices hmiss : ((bernoulliSubsetPMF (Fin 4) p_half).toOuterMeasure
        ({R | ∃ S ∈ ℱ, S ⊆ R ∪ {0}}ᶜ)).toReal ≤ 1 / 8 by linarith
    have hsub : ({R : Finset (Fin 4) | ∃ S ∈ ℱ, S ⊆ R ∪ {0}}ᶜ : Set _) ⊆ ({∅} ∪ {{0}}) := by
      intro R hR
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and] at hR
      have h1 : (1 : Fin 4) ∉ R := fun h => hR {0, 1} (by decide) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h])
      have h2 : (2 : Fin 4) ∉ R := fun h => hR {0, 2} (by decide) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h])
      have h3 : (3 : Fin 4) ∉ R := fun h => hR {0, 3} (by decide) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h])
      by_cases h0 : (0 : Fin 4) ∈ R
      · refine Set.mem_union_right _ (Set.mem_singleton_iff.2 ?_)
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · refine Set.mem_union_left _ (Set.mem_singleton_iff.2 ?_)
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    calc ((bernoulliSubsetPMF (Fin 4) p_half).toOuterMeasure
            ({R | ∃ S ∈ ℱ, S ⊆ R ∪ {0}}ᶜ)).toReal
        ≤ ((bernoulliSubsetPMF (Fin 4) p_half).toOuterMeasure ({∅} ∪ {{0}})).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            ((bernoulliSubsetPMF _ _).toOuterMeasure.mono hsub)
      _ = ((bernoulliSubsetPMF (Fin 4) p_half).toOuterMeasure {∅}).toReal +
          ((bernoulliSubsetPMF (Fin 4) p_half).toOuterMeasure {{0}}).toReal := by
          rw [toOuterMeasure_union_of_disjoint _ (Set.disjoint_singleton.2 (by decide)),
            ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
      _ = (bernoulliSubsetPMF (Fin 4) p_half ∅).toReal +
          (bernoulliSubsetPMF (Fin 4) p_half {0}).toReal := by simp
      _ = 1 / 8 := by
          rw [bernoulliSubsetPMF_apply_toReal, bernoulliSubsetPMF_apply_toReal]
          simp [p_half]
          norm_num

/-- Non-degenerate witness that a `2`-local, `2`-input-local, decision depth-`2` sampler exists on
`BitString 4 → BitString 4` sampling the even-parity canonical support. -/
theorem witness_parity_local_sampler :
    let f : BitString 4 → BitString 4 := fun x j =>
      match j with
      | ⟨0, _⟩ => x 0
      | ⟨1, _⟩ => xor (x 0) (x 1)
      | ⟨2, _⟩ => xor (x 1) (x 2)
      | ⟨3, _⟩ => x 2
    IsLocal 2 f ∧ IsInputLocal 2 f ∧ HasDecisionDepth 2 f ∧
      CanonicalSymmetricSupport 4 ((Finset.range 5).filter Even) ∧
      ∀ x : BitString 4, Even (weight (f x)) := by
  let f : BitString 4 → BitString 4 := fun x j =>
    match j with
    | ⟨0, _⟩ => x 0
    | ⟨1, _⟩ => xor (x 0) (x 1)
    | ⟨2, _⟩ => xor (x 1) (x 2)
    | ⟨3, _⟩ => x 2
  have hloc : IsLocal 2 f := by
    rw [isLocal_iff]
    intro j
    fin_cases j
    · refine (Finset.card_le_card (t := ({0} : Finset (Fin 4))) ?_).trans (by decide)
      intro i hi; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectingInputs f i 0).1 hi)
      fin_cases i <;> simp_all [f]
    · refine (Finset.card_le_card (t := ({0, 1} : Finset (Fin 4))) ?_).trans (by decide)
      intro i hi; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectingInputs f i 1).1 hi)
      fin_cases i <;> simp_all [f]
    · refine (Finset.card_le_card (t := ({1, 2} : Finset (Fin 4))) ?_).trans (by decide)
      intro i hi; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectingInputs f i 2).1 hi)
      fin_cases i <;> simp_all [f]
    · refine (Finset.card_le_card (t := ({2} : Finset (Fin 4))) ?_).trans (by decide)
      intro i hi; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectingInputs f i 3).1 hi)
      fin_cases i <;> simp_all [f]
  have hiloc : IsInputLocal 2 f := by
    rw [isInputLocal_iff]
    intro i
    fin_cases i
    · refine (Finset.card_le_card (t := ({0, 1} : Finset (Fin 4))) ?_).trans (by decide)
      intro j hj; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f 0 j).1 hj)
      fin_cases j <;> simp_all [f]
    · refine (Finset.card_le_card (t := ({1, 2} : Finset (Fin 4))) ?_).trans (by decide)
      intro j hj; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f 1 j).1 hj)
      fin_cases j <;> simp_all [f]
    · refine (Finset.card_le_card (t := ({2, 3} : Finset (Fin 4))) ?_).trans (by decide)
      intro j hj; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f 2 j).1 hj)
      fin_cases j <;> simp_all [f]
    · refine (Finset.card_le_card (t := (∅ : Finset (Fin 4))) ?_).trans (by decide)
      intro j hj; obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f 3 j).1 hj)
      fin_cases j <;> simp_all [f]
  refine ⟨hloc, hiloc, HasDecisionDepth.of_isLocal hloc,
    canonicalSymmetricSupport_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun x => ?_⟩
  rw [weight_eq_sum_toNat, Fin.sum_univ_four]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp only [h0, h1, h2, Fin.isValue] <;> decide

end Papers.arxiv_2305_04363
