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

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Sampling and Certifying Symmetric Functions

Core definitions and basic API for the formalization of Yuval Filmus, Itai Leigh, Artur Riazanov,
and Dmitry Sokolov, *"Sampling and Certifying Symmetric Functions"* (`arXiv:2305.04363`).

All carriers reuse `Cslib` (`BitString`, `PMF.uniformOfFinset`, `PMF.uniformOfFintype`,
statistical distance `dist`), `CslibFrontier` (`BitString.weight`, `BitString.weightLayer`,
`majority`, `DecisionTree`, `Logic.PL.DNF`, `PMF.coin`, `PMF.pi`), and `Mathlib`.

## Main definitions

* `Papers.arxiv_2305_04363.uniformSlice`: the uniform distribution `U_k^n` over `n`-bit
  strings of Hamming weight `k` (§1.1, §2).
* `Papers.arxiv_2305_04363.weightUnion`, `Papers.arxiv_2305_04363.uniformWeightUnion`: the
  uniform distribution `U_S^n` over `n`-bit strings with Hamming weight in `S` (§1, §3.5).
* `Papers.arxiv_2305_04363.sampledDist`: distribution `f(Y)` for uniform `Y : BitString m`.
* `Papers.arxiv_2305_04363.Affects`, `Papers.arxiv_2305_04363.IsLocal`,
  `Papers.arxiv_2305_04363.IsInputLocal`: input-output influence and locality (§2, §4, §5).
* `Papers.arxiv_2305_04363.HasDecisionDepth`, `Papers.arxiv_2305_04363.HasDNFRep`: decision
  forest depth and DNF representations (§2, §3).
* `Papers.arxiv_2305_04363.productBoolPMF`, `Papers.arxiv_2305_04363.bernoulliSubsetPMF`,
  `Papers.arxiv_2305_04363.IsRobustSunflower`, `Papers.arxiv_2305_04363.IsSatisfying`:
  product Boolean distributions and `(α, β)`-robust sunflowers (Definition 2.2, `random.tex:493`).
* `Papers.arxiv_2305_04363.Matching`, `Papers.arxiv_2305_04363.SwitchingNetwork`: depth-`d`
  switching networks and their induced distributions (Definition 5.1, `random.tex:1104`).
* `Papers.arxiv_2305_04363.MainConjecture`: Conjecture 1.1 (`cnj:main`, `random.tex:196`).
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Cslib.Logic.PL Finset
open scoped unitInterval Cslib.Probability.PMF

/-! ### Uniform Distributions on Slices and Symmetric Supports -/

/-- The uniform distribution `U_k^n` over all `n`-bit strings of Hamming weight `k`. -/
noncomputable def uniformSlice (n k : ℕ) (hk : k ≤ n) : PMF (BitString n) :=
  uniformOfFinset (weightLayer n k) (weightLayer_nonempty hk)

/-- `uniformSlice` is the uniform distribution on `weightLayer n k`. -/
theorem uniformSlice_eq_uniformOfFinset {n k : ℕ} (hk : k ≤ n) :
    uniformSlice n k hk = uniformOfFinset (weightLayer n k) (weightLayer_nonempty hk) := by
  rw [uniformSlice]

/-- The mass of a string under `uniformSlice n k hk`. -/
theorem uniformSlice_apply {n k : ℕ} (hk : k ≤ n) (x : BitString n) :
    uniformSlice n k hk x =
      if weight x = k then ((n.choose k : ℕ) : ENNReal)⁻¹ else 0 := by
  classical
  simp only [uniformSlice, uniformOfFinset_apply, mem_weightLayer, card_weightLayer]

/-- The support of `uniformSlice n k hk` is the set of strings of Hamming weight `k`. -/
theorem mem_support_uniformSlice_iff {n k : ℕ} (hk : k ≤ n) (x : BitString n) :
    x ∈ (uniformSlice n k hk).support ↔ weight x = k := by
  rw [uniformSlice, mem_support_uniformOfFinset_iff, mem_weightLayer]

/-- The set of `n`-bit strings whose Hamming weight lies in `S`. -/
def weightUnion (n : ℕ) (S : Finset ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => weight x ∈ S

/-- Membership in `weightUnion n S`. -/
@[simp]
theorem mem_weightUnion {n : ℕ} {S : Finset ℕ} {x : BitString n} :
    x ∈ weightUnion n S ↔ weight x ∈ S := by
  simp [weightUnion]

/-- Cardinality of `weightUnion n S` as a sum of binomial coefficients. -/
theorem card_weightUnion (n : ℕ) (S : Finset ℕ) :
    (weightUnion n S).card = ∑ i ∈ S, n.choose i := by
  classical
  rw [weightUnion, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [weightLayer] using card_weightLayer n i

/-- `weightUnion n S` is nonempty whenever `S` contains some weight `k ≤ n`. -/
theorem weightUnion_nonempty {n k : ℕ} {S : Finset ℕ} (hkS : k ∈ S) (hkn : k ≤ n) :
    (weightUnion n S).Nonempty := by
  obtain ⟨x, hx⟩ := weightLayer_nonempty hkn
  exact ⟨x, mem_weightUnion.2 ((mem_weightLayer.1 hx).symm ▸ hkS)⟩

/-- The uniform distribution `U_S^n` over `n`-bit strings with Hamming weight in `S`. -/
noncomputable def uniformWeightUnion (n : ℕ) (S : Finset ℕ)
    (hS : (weightUnion n S).Nonempty) : PMF (BitString n) :=
  uniformOfFinset (weightUnion n S) hS

/-- `uniformWeightUnion` is the uniform distribution on `weightUnion n S`. -/
theorem uniformWeightUnion_eq_uniformOfFinset (n : ℕ) (S : Finset ℕ)
    (hS : (weightUnion n S).Nonempty) :
    uniformWeightUnion n S hS = uniformOfFinset (weightUnion n S) hS := by
  rw [uniformWeightUnion]

/-- A singleton weight union coincides with `uniformSlice`. -/
theorem uniformWeightUnion_singleton {n k : ℕ} (hk : k ≤ n) :
    uniformWeightUnion n {k} (weightUnion_nonempty (mem_singleton_self k) hk) =
      uniformSlice n k hk := by
  unfold uniformWeightUnion uniformSlice
  congr 1
  ext x
  simp [weightLayer]

/-- The output distribution sampled by `f : BitString m → BitString n` on uniform input bits. -/
noncomputable def sampledDist {m n : ℕ} (f : BitString m → BitString n) : PMF (BitString n) :=
  (uniformOfFintype (BitString m)).map f

/-- `sampledDist f` is the pushforward of the uniform distribution on `BitString m` along `f`. -/
theorem sampledDist_eq_map {m n : ℕ} (f : BitString m → BitString n) :
    sampledDist f = (uniformOfFintype (BitString m)).map f := by
  rw [sampledDist]

/-- Support of `sampledDist f` is `Set.range f`. -/
theorem mem_support_sampledDist_iff {m n : ℕ} (f : BitString m → BitString n) (y : BitString n) :
    y ∈ (sampledDist f).support ↔ ∃ x : BitString m, f x = y := by
  simp [sampledDist, PMF.support_map]

/-- Real-valued probability of an event under `sampledDist f`. -/
theorem toOuterMeasure_sampledDist_toReal {m n : ℕ} (f : BitString m → BitString n)
    (event : Set (BitString n)) [DecidablePred (· ∈ event)] :
    ((sampledDist f).toOuterMeasure event).toReal =
      ((Finset.univ.filter fun x : BitString m => f x ∈ event).card : ℝ) / (2 ^ m : ℝ) := by
  classical
  have hmap : (sampledDist f).toOuterMeasure event =
      (uniformOfFintype (BitString m)).toOuterMeasure (f ⁻¹' event) := by
    rw [sampledDist, PMF.toOuterMeasure_map_apply]
  rw [hmap, toOuterMeasure_uniformOfFintype_toReal]
  simp [Fintype.card_bool, Fintype.card_fin]

/-! ### Locality, Decision Depth, and DNF Representations -/

/-- Input bit `i` affects output bit `j` of `f` if flipping bit `i` can change output bit `j`. -/
def Affects {m n : ℕ} (f : BitString m → BitString n) (i : Fin m) (j : Fin n) : Prop :=
  ∃ x : BitString m, f (Function.update x i (!x i)) j ≠ f x j

/-- Characterization of `Affects`. -/
theorem affects_iff {m n : ℕ} {f : BitString m → BitString n} {i : Fin m} {j : Fin n} :
    Affects f i j ↔ ∃ x : BitString m, f (Function.update x i (!x i)) j ≠ f x j :=
  Iff.rfl

/-- `Affects` is equivalent to the existence of inputs differing only at `i` with distinct
`j`-th output bits. -/
theorem affects_iff_exists_diff_at {m n : ℕ} (f : BitString m → BitString n)
    (i : Fin m) (j : Fin n) :
    Affects f i j ↔
      ∃ x x' : BitString m, (∀ k, k ≠ i → x k = x' k) ∧ f x j ≠ f x' j := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Function.update x i (!x i), x, fun k hk => Function.update_of_ne hk _ _, hx⟩
  · rintro ⟨x, x', hdiff, hne⟩
    refine ⟨x, ?_⟩
    have hxi : x' i = !x i := by
      by_contra h
      have heq : x' = x := funext fun k => by
        by_cases hk : k = i
        · subst hk; cases hx' : x' k <;> cases hx : x k <;> simp_all
        · exact (hdiff k hk).symm
      exact hne (by rw [heq])
    have hupd : Function.update x i (!x i) = x' := funext fun k => by
      by_cases hk : k = i
      · subst hk; simp [hxi]
      · simp [hk, hdiff k hk]
    rw [hupd]
    exact hne.symm

/-- The finite set of input bits that affect output bit `j`. -/
noncomputable def affectingInputs {m n : ℕ} (f : BitString m → BitString n)
    (j : Fin n) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun i => Affects f i j

/-- Membership in `affectingInputs f j`. -/
@[simp]
theorem mem_affectingInputs {m n : ℕ} (f : BitString m → BitString n) (i : Fin m) (j : Fin n) :
    i ∈ affectingInputs f j ↔ Affects f i j := by
  classical simp [affectingInputs]

/-- The finite set of output bits affected by input bit `i`. -/
noncomputable def affectedOutputs {m n : ℕ} (f : BitString m → BitString n)
    (i : Fin m) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun j => Affects f i j

/-- Membership in `affectedOutputs f i`. -/
@[simp]
theorem mem_affectedOutputs {m n : ℕ} (f : BitString m → BitString n) (i : Fin m) (j : Fin n) :
    j ∈ affectedOutputs f i ↔ Affects f i j := by
  classical simp [affectedOutputs]

/-- Two inputs agreeing on all coordinates affecting output bit `j` produce the same `j`-th bit. -/
theorem eval_eq_of_eq_on_affectingInputs {m n : ℕ} (f : BitString m → BitString n)
    (j : Fin n) {x y : BitString m}
    (h : ∀ i ∈ affectingInputs f j, x i = y i) : f x j = f y j := by
  classical
  set D : Finset (Fin m) := Finset.univ.filter fun i => x i ≠ y i
  have hD : ∀ i ∈ D, ¬Affects f i j := fun i hi ha =>
    (Finset.mem_filter.1 hi).2 (h i (mem_affectingInputs f i j |>.2 ha))
  suffices ∀ (S : Finset (Fin m)) (x y : BitString m),
      (∀ i, x i ≠ y i → i ∈ S) → (∀ i ∈ S, ¬Affects f i j) → f x j = f y j from
    this D x y (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hD
  intro S
  induction S using Finset.induction with
  | empty =>
    intro x y hdiff _
    have hxy : x = y := funext fun i => by_contra fun hne => Finset.notMem_empty i (hdiff i hne)
    rw [hxy]
  | insert a s ha ih =>
    intro x y hdiff hna
    let z : BitString m := Function.update x a (y a)
    have hxz : f x j = f z j := by
      by_cases hxa : x a = y a
      · have : z = x := by
          funext k
          by_cases hk : k = a
          · subst hk; simp [z, hxa]
          · simp [z, hk]
        rw [this]
      · have hya : y a = !x a := by cases hx : x a <;> cases hy : y a <;> simp_all
        have hna' : ¬Affects f a j := hna a (Finset.mem_insert_self a s)
        have hz : z = Function.update x a (!x a) := by simp [z, hya]
        rw [hz]
        exact (not_exists.1 hna' x |> not_not.1).symm
    have hzy : f z j = f y j := by
      refine ih z y (fun i hi => ?_) (fun i hi => hna i (Finset.mem_insert_of_mem hi))
      by_cases hia : i = a
      · subst hia; simp [z] at hi
      · have hxi : x i ≠ y i := by simpa [z, hia] using hi
        exact Finset.mem_of_mem_insert_of_ne (hdiff i hxi) hia
    exact hxz.trans hzy

/-- `f : BitString m → BitString n` is `d`-local if each output bit depends on at most `d`
input bits (§2, §4). -/
def IsLocal {m n : ℕ} (d : ℕ) (f : BitString m → BitString n) : Prop :=
  ∀ j : Fin n, (affectingInputs f j).card ≤ d

/-- Characterization of `IsLocal`. -/
theorem isLocal_iff {m n d : ℕ} {f : BitString m → BitString n} :
    IsLocal d f ↔ ∀ j : Fin n, (affectingInputs f j).card ≤ d :=
  Iff.rfl

/-- Each input bit of `f` affects at most `c` output bits (§4.2, §5). -/
def IsInputLocal {m n : ℕ} (c : ℕ) (f : BitString m → BitString n) : Prop :=
  ∀ i : Fin m, (affectedOutputs f i).card ≤ c

/-- Characterization of `IsInputLocal`. -/
theorem isInputLocal_iff {m n c : ℕ} {f : BitString m → BitString n} :
    IsInputLocal c f ↔ ∀ i : Fin m, (affectedOutputs f i).card ≤ c :=
  Iff.rfl

/-- Double-counting identity for input-output dependency pairs. -/
theorem sum_card_affectedOutputs_eq_sum_card_affectingInputs {m n : ℕ}
    (f : BitString m → BitString n) :
    ∑ i : Fin m, (affectedOutputs f i).card = ∑ j : Fin n, (affectingInputs f j).card := by
  classical
  simp only [affectedOutputs, affectingInputs, Finset.card_filter]
  exact Finset.sum_comm

/-- A `d`-local function has at most `n * d` input-output dependency pairs. -/
theorem sum_card_affectedOutputs_le_of_isLocal {m n d : ℕ} {f : BitString m → BitString n}
    (hf : IsLocal d f) :
    ∑ i : Fin m, (affectedOutputs f i).card ≤ n * d := by
  rw [sum_card_affectedOutputs_eq_sum_card_affectingInputs]
  calc ∑ j : Fin n, (affectingInputs f j).card
      ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hf j
    _ = n * d := by simp

/-- `f` has decision depth at most `d` if every output bit is computed by a `Cslib.DecisionTree`
of depth at most `d` (§2). -/
def HasDecisionDepth {m n : ℕ} (d : ℕ) (f : BitString m → BitString n) : Prop :=
  ∀ j : Fin n, ∃ t : DecisionTree (Fin m) Bool, t.Computes (fun x => f x j) ∧ t.depth ≤ d

/-- Characterization of `HasDecisionDepth`. -/
theorem hasDecisionDepth_iff {m n d : ℕ} {f : BitString m → BitString n} :
    HasDecisionDepth d f ↔
      ∀ j : Fin n, ∃ t : DecisionTree (Fin m) Bool, t.Computes (fun x => f x j) ∧ t.depth ≤ d :=
  Iff.rfl

/-- `f` has a `(s, d)`-DNF representation if every output bit is computed by a `Cslib.Logic.PL.DNF`
of size at most `s` and term width at most `d` (§3.1, §3.2). -/
def HasDNFRep {m n : ℕ} (s d : ℕ) (f : BitString m → BitString n) : Prop :=
  ∀ j : Fin n, ∃ φ : DNF (Fin m),
    φ.length ≤ s ∧ (∀ t ∈ φ, t.length ≤ d) ∧ ∀ x : BitString m, φ.eval x = f x j

/-- Characterization of `HasDNFRep`. -/
theorem hasDNFRep_iff {m n s d : ℕ} {f : BitString m → BitString n} :
    HasDNFRep s d f ↔
      ∀ j : Fin n, ∃ φ : DNF (Fin m),
        φ.length ≤ s ∧ (∀ t ∈ φ, t.length ≤ d) ∧ ∀ x : BitString m, φ.eval x = f x j :=
  Iff.rfl

/-- Every `d`-local function has decision depth at most `d` (§2, `random.tex:469`). -/
theorem HasDecisionDepth.of_isLocal {m n d : ℕ} {f : BitString m → BitString n}
    (hf : IsLocal d f) : HasDecisionDepth d f := by
  classical
  intro j
  let S := affectingInputs f j
  let t := DecisionTree.queryAll (fun x => f x j) S.toList (fun _ => false)
  refine ⟨t, fun x => ?_, ?_⟩
  · rw [DecisionTree.eval_queryAll]
    refine eval_eq_of_eq_on_affectingInputs f j fun i hi => ?_
    simp [S, hi]
  · calc t.depth ≤ S.toList.length := DecisionTree.depth_queryAll_le _ _ _
      _ = S.card := Finset.length_toList S
      _ ≤ d := hf j

private theorem length_toDNFAux_le {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) (p : Term ι) :
    (DecisionTree.toDNFAux t p).length ≤ 2 ^ t.depth := by
  induction t generalizing p with
  | leaf b => cases b <;> simp [DecisionTree.toDNFAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.toDNFAux, DecisionTree.depth_node]
    cases p.lookup i with
    | some b =>
      cases b
      · exact (ih₀ p).trans (Nat.pow_le_pow_right (by omega)
          ((le_max_left _ _).trans (Nat.le_succ _)))
      · exact (ih₁ p).trans (Nat.pow_le_pow_right (by omega)
          ((le_max_right _ _).trans (Nat.le_succ _)))
    | none =>
      rw [List.length_append, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add
        ((ih₀ _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        ((ih₁ _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

private theorem length_toDNF_le {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool) :
    t.toDNF.length ≤ 2 ^ t.depth :=
  length_toDNFAux_le t []

/-- A decision forest of depth `d` admits a `(2 ^ d, d)`-DNF representation (§3.1,
`random.tex:664`). -/
theorem HasDNFRep.of_hasDecisionDepth {m n d : ℕ} {f : BitString m → BitString n}
    (hf : HasDecisionDepth d f) : HasDNFRep (2 ^ d) d f := by
  intro j
  obtain ⟨t, ht, hd⟩ := hf j
  refine ⟨t.toDNF, (length_toDNF_le t).trans (Nat.pow_le_pow_right (by omega) hd),
    fun q hq => (DecisionTree.length_le_depth_of_mem_toDNF hq).trans hd,
    fun x => (DecisionTree.eval_toDNF t x).trans (ht x)⟩

private def treeVars {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (treeVars t₀ ∪ treeVars t₁)

private theorem card_treeVars_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) :
    (treeVars t).card + 1 ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [treeVars]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeVars, DecisionTree.depth_node, Nat.pow_succ, Nat.mul_two]
    have h0 : (treeVars t₀).card + 1 ≤ 2 ^ max t₀.depth t₁.depth :=
      ih₀.trans (Nat.pow_le_pow_right (by omega) (le_max_left t₀.depth t₁.depth))
    have h1 : (treeVars t₁).card + 1 ≤ 2 ^ max t₀.depth t₁.depth :=
      ih₁.trans (Nat.pow_le_pow_right (by omega) (le_max_right t₀.depth t₁.depth))
    have hcard : (insert i (treeVars t₀ ∪ treeVars t₁)).card ≤
        (treeVars t₀).card + (treeVars t₁).card + 1 := by
      calc (insert i (treeVars t₀ ∪ treeVars t₁)).card
          ≤ (treeVars t₀ ∪ treeVars t₁).card + 1 := Finset.card_insert_le _ _
        _ ≤ (treeVars t₀).card + (treeVars t₁).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
    omega

private theorem eval_eq_of_eq_on_treeVars {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) {x y : ι → Bool} (h : ∀ i ∈ treeVars t, x i = y i) :
    t.eval x = t.eval y := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : x i = y i := h i (by simp [treeVars])
    simp only [DecisionTree.eval_node, hi]
    cases y i
    · exact ih₀ fun k hk => h k (by simp [treeVars, hk])
    · exact ih₁ fun k hk => h k (by simp [treeVars, hk])

/-- Every decision forest of depth `d` is `(2 ^ d)`-local. -/
theorem IsLocal.of_hasDecisionDepth {m n d : ℕ} {f : BitString m → BitString n}
    (hf : HasDecisionDepth d f) : IsLocal (2 ^ d) f := by
  intro j
  obtain ⟨t, ht, hd⟩ := hf j
  have hsub : affectingInputs f j ⊆ treeVars t := by
    intro i hi
    by_contra hnot
    obtain ⟨x, hx⟩ := (mem_affectingInputs f i j).1 hi
    apply hx
    exact (ht _).symm.trans ((eval_eq_of_eq_on_treeVars t fun k hk =>
      Function.update_of_ne (by rintro rfl; exact hnot hk) (!x i) x).trans (ht _))
  have h1 := (Finset.card_le_card hsub).trans (by have := card_treeVars_le t; omega :
    (treeVars t).card ≤ 2 ^ t.depth)
  exact h1.trans (Nat.pow_le_pow_right (by omega) hd)

/-- Flipping every output bit preserves decision depth. -/
theorem HasDecisionDepth.neg_outputs {m n d : ℕ} {f : BitString m → BitString n}
    (hf : HasDecisionDepth d f) :
    HasDecisionDepth d (fun x j => !f x j) := by
  intro j
  obtain ⟨t, ht, hd⟩ := hf j
  exact ⟨t.map not, fun x => by simp [ht x], by simpa using hd⟩

/-- Flipping every output bit preserves `d`-locality. -/
theorem IsLocal.neg_outputs {m n d : ℕ} {f : BitString m → BitString n}
    (hf : IsLocal d f) : IsLocal d (fun x j => !f x j) := by
  intro j
  have heq : affectingInputs (fun x j => !f x j) j = affectingInputs f j := by
    ext i
    simp only [mem_affectingInputs, Affects, ne_eq, Bool.not_inj_iff]
  rw [heq]
  exact hf j

/-- Flipping every output bit preserves `c`-input-locality. -/
theorem IsInputLocal.neg_outputs {m n c : ℕ} {f : BitString m → BitString n}
    (hf : IsInputLocal c f) : IsInputLocal c (fun x j => !f x j) := by
  intro i
  have heq : affectedOutputs (fun x j => !f x j) i = affectedOutputs f i := by
    ext j
    simp only [mem_affectedOutputs, Affects, ne_eq, Bool.not_inj_iff]
  rw [heq]
  exact hf i

/-! ### Product Boolean Distributions and Robust Sunflowers -/

/-- Independent product of biased coins over a finite index type `ι`. -/
noncomputable def productBoolPMF {ι : Type*} [Fintype ι] (p : ι → I) : PMF (ι → Bool) :=
  Cslib.Probability.PMF.pi (fun i => coin (p i))

/-- `productBoolPMF` as a product of coin distributions. -/
theorem productBoolPMF_eq_pi {ι : Type*} [Fintype ι] (p : ι → I) :
    productBoolPMF p = Cslib.Probability.PMF.pi (fun i => coin (p i)) := by
  rw [productBoolPMF]

/-- Mass of a Boolean tuple under `productBoolPMF`. -/
theorem productBoolPMF_apply {ι : Type*} [Fintype ι] (p : ι → I) (x : ι → Bool) :
    productBoolPMF p x = ∏ i, coin (p i) (x i) :=
  pi_apply _ _

/-- Real-valued mass of a Boolean tuple under `productBoolPMF`. -/
theorem productBoolPMF_apply_toReal {ι : Type*} [Fintype ι] (p : ι → I) (x : ι → Bool) :
    (productBoolPMF p x).toReal = ∏ i, if x i then (p i : ℝ) else 1 - (p i : ℝ) := by
  rw [productBoolPMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => coin_apply_toReal (p i) (x i)

/-- Independent i.i.d. `p`-biased Boolean string over `ι`. -/
noncomputable def bernoulliBoolPMF (ι : Type*) [Fintype ι] (p : I) : PMF (ι → Bool) :=
  productBoolPMF (fun _ => p)

/-- `bernoulliBoolPMF` is a constant-parameter `productBoolPMF`. -/
theorem bernoulliBoolPMF_eq_product (ι : Type*) [Fintype ι] (p : I) :
    bernoulliBoolPMF ι p = productBoolPMF (fun _ => p) := by
  rw [bernoulliBoolPMF]

/-- Random `p`-biased subset of `ι`, where each element appears independently with probability
`p`. -/
noncomputable def bernoulliSubsetPMF (ι : Type*) [Fintype ι] (p : I) : PMF (Finset ι) :=
  (bernoulliBoolPMF ι p).map (fun x => Finset.univ.filter fun i => x i = true)

/-- `bernoulliSubsetPMF` as the pushforward of `bernoulliBoolPMF` by indicator filtering. -/
theorem bernoulliSubsetPMF_eq_map (ι : Type*) [Fintype ι] (p : I) :
    bernoulliSubsetPMF ι p =
      (bernoulliBoolPMF ι p).map (fun x => Finset.univ.filter fun i => x i = true) := by
  rw [bernoulliSubsetPMF]

/-- Pushforward of an event under `bernoulliSubsetPMF` to `bernoulliBoolPMF`. -/
theorem bernoulliSubsetPMF_toOuterMeasure {ι : Type*} [Fintype ι] (p : I) (E : Set (Finset ι)) :
    (bernoulliSubsetPMF ι p).toOuterMeasure E =
      (bernoulliBoolPMF ι p).toOuterMeasure
        ((fun x : ι → Bool => Finset.univ.filter fun i => x i = true) ⁻¹' E) := by
  rw [bernoulliSubsetPMF_eq_map, PMF.toOuterMeasure_map_apply]

/-- Mass of a finite subset `R : Finset ι` under `bernoulliSubsetPMF ι p`. -/
theorem bernoulliSubsetPMF_apply_toReal {ι : Type*} [Fintype ι]
    (p : I) (R : Finset ι) :
    (bernoulliSubsetPMF ι p R).toReal =
      (p : ℝ) ^ R.card * (1 - (p : ℝ)) ^ (Fintype.card ι - R.card) := by
  classical
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun x => Finset.univ.filter fun i => x i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun S => by ext i; simp }
  have hmap : bernoulliSubsetPMF ι p R = bernoulliBoolPMF ι p (e.symm R) := by
    change ((bernoulliBoolPMF ι p).map e) R = _
    rw [PMF.map_apply, tsum_eq_single (e.symm R)]
    · simp
    · intro x hx
      rw [ite_eq_right]
      intro h
      exact absurd (e.injective (by simpa [e] using h.symm)) hx
  rw [hmap, bernoulliBoolPMF, productBoolPMF_apply_toReal]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i => i ∈ R) (f := fun i => if e.symm R i then (p : ℝ) else 1 - (p : ℝ))
  rw [← hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ R),
      (if e.symm R i then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ R.card := by
    have hf : Finset.univ.filter (fun i => i ∈ R) = R := by ext i; simp
    rw [hf, Finset.prod_congr (g := fun _ => (p : ℝ)) rfl fun i hi => by simp [e, hi],
      Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ R),
      (if e.symm R i then (p : ℝ) else 1 - (p : ℝ)) =
      (1 - (p : ℝ)) ^ (Fintype.card ι - R.card) := by
    have hf : Finset.univ.filter (fun i => i ∉ R) = Rᶜ := by ext i; simp
    rw [hf, Finset.prod_congr (g := fun _ => 1 - (p : ℝ)) rfl fun i hi => by
      have hni : i ∉ R := Finset.mem_compl.1 hi
      simp [e, hni], Finset.prod_const, Finset.card_compl]
  rw [h1, h2]

/-- The kernel `⋂_{S ∈ ℱ} S` of a nonempty finite set family `ℱ`. -/
def setFamilyKernel {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι))
    (hℱ : ℱ.Nonempty) : Finset ι :=
  ℱ.inf' hℱ id

/-- Membership in `setFamilyKernel ℱ hℱ`. -/
@[simp]
theorem mem_setFamilyKernel {ι : Type*} [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) {x : ι} :
    x ∈ setFamilyKernel ℱ hℱ ↔ ∀ S ∈ ℱ, x ∈ S := by
  simp [setFamilyKernel, Finset.mem_inf']

/-- The kernel is contained in every member of `ℱ`. -/
theorem setFamilyKernel_subset {ι : Type*} [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) {S : Finset ι} (hS : S ∈ ℱ) :
    setFamilyKernel ℱ hℱ ⊆ S :=
  fun _ hx => (mem_setFamilyKernel hℱ).1 hx S hS

/-- A family `ℱ` of subsets of `ι` is an `(α, β)`-robust sunflower (Definition 2.2,
`random.tex:493`) if it is nonempty with kernel `K = ⋂_{S ∈ ℱ} S`, `K ∉ ℱ`, and a random
`α`-subset `R` satisfies `∃ S ∈ ℱ, S ⊆ R ∪ K` with probability at least `1 - β`. -/
def IsRobustSunflower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : I) (β : ℝ) (ℱ : Finset (Finset ι)) : Prop :=
  ∃ hℱ : ℱ.Nonempty,
    setFamilyKernel ℱ hℱ ∉ ℱ ∧
    1 - β ≤ ((bernoulliSubsetPMF ι α).toOuterMeasure
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal

/-- Characterization of `IsRobustSunflower`. -/
theorem isRobustSunflower_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : I} {β : ℝ} {ℱ : Finset (Finset ι)} :
    IsRobustSunflower α β ℱ ↔
      ∃ hℱ : ℱ.Nonempty,
        setFamilyKernel ℱ hℱ ∉ ℱ ∧
        1 - β ≤ ((bernoulliSubsetPMF ι α).toOuterMeasure
          {R | ∃ S ∈ ℱ, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal :=
  Iff.rfl

/-- A set system is `(α, β)`-satisfying if it is an `(α, β)`-robust sunflower with empty kernel
(Definition 2.2, `random.tex:506`). -/
def IsSatisfying {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : I) (β : ℝ) (ℱ : Finset (Finset ι)) : Prop :=
  ∃ hℱ : ℱ.Nonempty, setFamilyKernel ℱ hℱ = ∅ ∧ IsRobustSunflower α β ℱ

/-- Characterization of `IsSatisfying`. -/
theorem isSatisfying_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : I} {β : ℝ} {ℱ : Finset (Finset ι)} :
    IsSatisfying α β ℱ ↔
      ∃ hℱ : ℱ.Nonempty, setFamilyKernel ℱ hℱ = ∅ ∧ IsRobustSunflower α β ℱ :=
  Iff.rfl

/-! ### Switching Networks (Definition 5.1) -/

/-- A (partial) matching on `Fin n`, represented by its involutive mate function: matched pairs
are `{a, mate a}` with `a ≠ mate a`, and unmatched elements are fixed points. -/
@[ext]
structure Matching (n : ℕ) where
  /-- The mate of each coordinate in the matching. -/
  mate : Fin n → Fin n
  /-- Swapping with one's mate is an involution. -/
  mate_involutive : Function.Involutive mate

namespace Matching

/-- Applying a coin vector `c : Fin n → Bool` to a matching swaps every matched pair `{a, mate a}`
whose canonical coin `c (min a (mate a))` is `true`. -/
def applyCoins {n : ℕ} (M : Matching n) (c : Fin n → Bool) (a : Fin n) : Fin n :=
  if c (min a (M.mate a)) then M.mate a else a

/-- Explicit evaluation formula for `Matching.applyCoins`. -/
theorem applyCoins_eq {n : ℕ} (M : Matching n) (c : Fin n → Bool) (a : Fin n) :
    M.applyCoins c a = if c (min a (M.mate a)) then M.mate a else a := by
  rw [applyCoins]

/-- The canonical coin index `min a (mate a)` is invariant under taking the mate. -/
@[simp]
theorem min_mate {n : ℕ} (M : Matching n) (a : Fin n) :
    min (M.mate a) (M.mate (M.mate a)) = min a (M.mate a) := by
  rw [M.mate_involutive a, min_comm]

/-- Applying coins to a matching is an involution on `Fin n`. -/
theorem applyCoins_involutive {n : ℕ} (M : Matching n) (c : Fin n → Bool) :
    Function.Involutive (M.applyCoins c) := by
  intro a
  simp only [applyCoins]
  by_cases h : c (min a (M.mate a)) = true
  · simp [h, M.mate_involutive a, min_comm]
  · simp [h]

/-- Applying coins to a matching defines a permutation of `Fin n`. -/
def toPerm {n : ℕ} (M : Matching n) (c : Fin n → Bool) : Equiv.Perm (Fin n) :=
  (M.applyCoins_involutive c).toPerm

/-- The permutation applied to `a` equals `M.applyCoins c a`. -/
@[simp]
theorem toPerm_apply {n : ℕ} (M : Matching n) (c : Fin n → Bool) (a : Fin n) :
    M.toPerm c a = M.applyCoins c a := by
  rw [toPerm]
  rfl

/-- The inverse of `M.toPerm c` is itself. -/
@[simp]
theorem toPerm_symm {n : ℕ} (M : Matching n) (c : Fin n → Bool) :
    (M.toPerm c).symm = M.toPerm c :=
  Equiv.ext fun a => by
    rw [Equiv.symm_apply_eq, toPerm_apply, toPerm_apply, M.applyCoins_involutive c a]

end Matching

/-- A switching network of depth `d` on `n` wires (Definition 5.1, `random.tex:1104`). -/
@[ext]
structure SwitchingNetwork (n d : ℕ) where
  /-- The sequence of `d` matchings `M_0, ..., M_{d-1}`. -/
  layer : Fin d → Matching n

namespace SwitchingNetwork

/-- A switching network is *perfect* if every layer is a perfect matching (no fixed points). -/
def IsPerfect {n d : ℕ} (net : SwitchingNetwork n d) : Prop :=
  ∀ (i : Fin d) (a : Fin n), (net.layer i).mate a ≠ a

/-- Characterization of `SwitchingNetwork.IsPerfect`. -/
theorem isPerfect_iff {n d : ℕ} {net : SwitchingNetwork n d} :
    net.IsPerfect ↔ ∀ (i : Fin d) (a : Fin n), (net.layer i).mate a ≠ a :=
  Iff.rfl

/-- The permutation induced by a sequence of layer coins, composed from layer `0` to `d - 1`. -/
def permAux {n : ℕ} : ∀ {k : ℕ}, (Fin k → Matching n) → (Fin k → Fin n → Bool) →
    Equiv.Perm (Fin n)
  | 0, _, _ => Equiv.refl (Fin n)
  | _ + 1, layers, coins =>
      (permAux (fun i => layers i.castSucc) (fun i => coins i.castSucc)).trans
        ((layers (Fin.last _)).toPerm (coins (Fin.last _)))

/-- The full permutation of `Fin n` induced by a switching network on coin choices. -/
def toPerm {n d : ℕ} (net : SwitchingNetwork n d) (coins : Fin d → Fin n → Bool) :
    Equiv.Perm (Fin n) :=
  permAux net.layer coins

/-- Equation for `permAux` at depth `0`. -/
@[simp]
theorem permAux_zero {n : ℕ} (layers : Fin 0 → Matching n) (coins : Fin 0 → Fin n → Bool) :
    permAux layers coins = Equiv.refl (Fin n) := by
  rw [permAux]

/-- Equation for `permAux` at depth `k + 1`. -/
@[simp]
theorem permAux_succ {n k : ℕ} (layers : Fin (k + 1) → Matching n)
    (coins : Fin (k + 1) → Fin n → Bool) :
    permAux layers coins =
      (permAux (fun i => layers i.castSucc) (fun i => coins i.castSucc)).trans
        ((layers (Fin.last k)).toPerm (coins (Fin.last k))) := by
  rw [permAux]

/-- `toPerm` equals `permAux net.layer`. -/
theorem toPerm_eq_permAux {n d : ℕ} (net : SwitchingNetwork n d) (coins : Fin d → Fin n → Bool) :
    net.toPerm coins = permAux net.layer coins := by
  rw [toPerm]

/-- The initial string `1^ℓ 0^{n - ℓ}` for a slice of Hamming weight `ℓ`. -/
def initString (n ℓ : ℕ) : BitString n :=
  fun i => decide (i.val < ℓ)

/-- Value of `initString n ℓ` at coordinate `i`. -/
theorem initString_apply (n ℓ : ℕ) (i : Fin n) :
    initString n ℓ i = decide (i.val < ℓ) := by
  rw [initString]

/-- The initial string `1^ℓ 0^{n - ℓ}` has Hamming weight `ℓ` when `ℓ ≤ n`. -/
theorem weight_initString {n ℓ : ℕ} (hℓ : ℓ ≤ n) : weight (initString n ℓ) = ℓ := by
  rw [weight]
  have hfilt : (Finset.univ.filter fun i : Fin n => initString n ℓ i = true) =
      (Finset.range ℓ).attachFin (fun x hx => lt_of_lt_of_le (Finset.mem_range.1 hx) hℓ) := by
    ext i
    simp [initString]
  rw [hfilt, Finset.card_attachFin, Finset.card_range]

/-- Evaluating a switching network on coin choices over initial weight `ℓ`: position `j` receives
the bit that started at `(net.toPerm coins).symm j`. -/
def eval {n d : ℕ} (net : SwitchingNetwork n d) (ℓ : ℕ) (coins : Fin d → Fin n → Bool) :
    BitString n :=
  fun j => initString n ℓ ((net.toPerm coins).symm j)

/-- Output bit `j` of `net.eval ℓ coins`. -/
theorem eval_apply {n d : ℕ} (net : SwitchingNetwork n d) (ℓ : ℕ)
    (coins : Fin d → Fin n → Bool) (j : Fin n) :
    net.eval ℓ coins j = initString n ℓ ((net.toPerm coins).symm j) := by
  rw [eval]

/-- Every output of a switching network preserves the initial Hamming weight `ℓ`. -/
theorem weight_eval {n d ℓ : ℕ} (hℓ : ℓ ≤ n) (net : SwitchingNetwork n d)
    (coins : Fin d → Fin n → Bool) :
    weight (net.eval ℓ coins) = ℓ := by
  change weight (initString n ℓ ∘ (net.toPerm coins).symm) = ℓ
  rw [weight_comp_equiv, weight_initString hℓ]

/-- The distribution over `BitString n` generated by a switching network starting from
`1^ℓ 0^{n - ℓ}` with independent uniform fair coins at every layer. -/
noncomputable def dist {n d : ℕ} (net : SwitchingNetwork n d) (ℓ : ℕ) : PMF (BitString n) :=
  (uniformOfFintype (Fin d → Fin n → Bool)).map (net.eval ℓ)

/-- `net.dist ℓ` is the pushforward of uniform layer coins along `net.eval ℓ`. -/
theorem dist_eq_map {n d : ℕ} (net : SwitchingNetwork n d) (ℓ : ℕ) :
    net.dist ℓ = (uniformOfFintype (Fin d → Fin n → Bool)).map (net.eval ℓ) := by
  rw [dist]

end SwitchingNetwork

/-! ### Conjecture 1.1 (`cnj:main`) -/

/-- The six canonical symmetric support sets appearing in Conjecture 1.1 (`cnj:main`,
`random.tex:201`): `{0}`, `{n}`, `{0, n}`, even weights, odd weights, and all weights
`{0, ..., n}`. -/
def CanonicalSymmetricSupport (n : ℕ) (T : Finset ℕ) : Prop :=
  T = {0} ∨ T = {n} ∨ T = {0, n} ∨
  T = (Finset.range (n + 1)).filter Even ∨
  T = (Finset.range (n + 1)).filter Odd ∨
  T = Finset.range (n + 1)

/-- Characterization of `CanonicalSymmetricSupport`. -/
theorem canonicalSymmetricSupport_iff {n : ℕ} {T : Finset ℕ} :
    CanonicalSymmetricSupport n T ↔
      T = {0} ∨ T = {n} ∨ T = {0, n} ∨
      T = (Finset.range (n + 1)).filter Even ∨
      T = (Finset.range (n + 1)).filter Odd ∨
      T = Finset.range (n + 1) :=
  Iff.rfl

/-- **Conjecture 1.1 (`cnj:main`, `random.tex:196`)**: For every `d ∈ ℕ` and `ε ∈ (0, 1)`, there
exist `C > 0` and `N₀` such that for all `n ≥ N₀`, if a `d`-local sampler produces a distribution
`ε`-close to `U_S^n`, then it is `(C * ε)`-close to `U_T^n` for one of the six canonical
symmetric supports `T`. -/
def MainConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (m : ℕ) (f : BitString m → BitString n)
        (S : Finset ℕ) (hS : (weightUnion n S).Nonempty),
        IsLocal d f →
        dist (sampledDist f) (uniformWeightUnion n S hS) < ε →
        ∃ (T : Finset ℕ) (hT : (weightUnion n T).Nonempty),
          CanonicalSymmetricSupport n T ∧
          dist (sampledDist f) (uniformWeightUnion n T hT) < C * ε

/-- Characterization of `MainConjecture`. -/
theorem mainConjecture_iff :
    MainConjecture ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
          ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (m : ℕ) (f : BitString m → BitString n)
            (S : Finset ℕ) (hS : (weightUnion n S).Nonempty),
            IsLocal d f →
            dist (sampledDist f) (uniformWeightUnion n S hS) < ε →
            ∃ (T : Finset ℕ) (hT : (weightUnion n T).Nonempty),
              CanonicalSymmetricSupport n T ∧
              dist (sampledDist f) (uniformWeightUnion n T hT) < C * ε :=
  Iff.rfl

end Papers.arxiv_2305_04363
