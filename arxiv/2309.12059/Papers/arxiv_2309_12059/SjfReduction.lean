module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Pairing

/-!
# First coNP-hard case: reduction from self-join-free queries

This file formalizes Section 4 (`main.tex:434-500`) of Padmanabha, Segoufin, and Sirangelo
(`arXiv:2309.12059`), together with a self-contained proof of the Kolaitis–Pema (2012) hardness
characterization for two-atom self-join-free queries:

## Main results

* `prop_sjf_to_sj` (`Proposition 4.1` / `prop-sjf-to-sj`): for every non-redundant two-atom query
  `q`, there is a polynomial-time reduction from `SjfCertainLang q` to `CertainLang q`.
* `thm_sjf_to_sj` (`Theorem 4.2` / `thm-sjf-to-sj`): if `q = AB` is non-redundant and satisfies
  conditions (1) and (2) of `main.tex:477-488`, then `CertainLang q` is `coNP`-complete.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

/-! ### Proposition 4.1: Polynomial-time reduction from `certain(sjf(q))` to `certain(q)` -/

private def sjfMapA {S : Schema} (q : Query S) (a : Fact ℕ S.arity) : Fact ℕ S.arity :=
  fun i => Nat.pair (q.atomA i) (a i)

private def sjfMapB {S : Schema} (q : Query S) (b : Fact ℕ S.arity) : Fact ℕ S.arity :=
  fun i => Nat.pair (q.atomB i) (b i)

private def sjfToSj {S : Schema} (q : Query S)
    (p : List (Fact ℕ S.arity) × List (Fact ℕ S.arity)) : List (Fact ℕ S.arity) :=
  p.1.map (sjfMapA q) ++ p.2.map (sjfMapB q)

private theorem sjfMapA_injective {S : Schema} (q : Query S) :
    Function.Injective (sjfMapA q) := by
  intro a₁ a₂ h
  funext i
  exact (Nat.pair_eq_pair.mp (congrFun h i)).2

private theorem sjfMapB_injective {S : Schema} (q : Query S) :
    Function.Injective (sjfMapB q) := by
  intro b₁ b₂ h
  funext i
  exact (Nat.pair_eq_pair.mp (congrFun h i)).2

private theorem keyEq_sjfMapA_iff {S : Schema} {q : Query S} {a₁ a₂ : Fact ℕ S.arity} :
    KeyEq S (sjfMapA q a₁) (sjfMapA q a₂) ↔ KeyEq S a₁ a₂ := by
  constructor
  · intro h
    funext i
    exact (Nat.pair_eq_pair.mp (congrFun h i)).2
  · intro h
    funext i
    simp only [bkey_apply, sjfMapA]
    exact congrArg (Nat.pair _) (congrFun h i)

private theorem keyEq_sjfMapB_iff {S : Schema} {q : Query S} {b₁ b₂ : Fact ℕ S.arity} :
    KeyEq S (sjfMapB q b₁) (sjfMapB q b₂) ↔ KeyEq S b₁ b₂ := by
  constructor
  · intro h
    funext i
    exact (Nat.pair_eq_pair.mp (congrFun h i)).2
  · intro h
    funext i
    simp only [bkey_apply, sjfMapB]
    exact congrArg (Nat.pair _) (congrFun h i)

private theorem not_keyEq_sjfMapA_sjfMapB {S : Schema} {q : Query S}
    (hkey : bkey S q.atomA ≠ bkey S q.atomB) (a b : Fact ℕ S.arity) :
    ¬KeyEq S (sjfMapA q a) (sjfMapB q b) := by
  intro h
  apply hkey
  funext i
  exact (Nat.pair_eq_pair.mp (congrFun h i)).1

private theorem not_matchesPair_sjfMapA_sjfMapA {S : Schema} {q : Query S}
    (hnoA : ¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomA i) ∧ (∀ i, h (q.atomB i) = q.atomA i))
    (a₁ a₂ : Fact ℕ S.arity) : ¬MatchesPair q (sjfMapA q a₁) (sjfMapA q a₂) := by
  rintro ⟨ν, hνA, hνB⟩
  apply hnoA
  refine ⟨fun v => (Nat.unpair (ν v)).1, fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [hνA i, sjfMapA, Nat.unpair_pair]
  · dsimp only; rw [hνB i, sjfMapA, Nat.unpair_pair]

private theorem not_matchesPair_sjfMapB_sjfMapB {S : Schema} {q : Query S}
    (hnoB : ¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomB i) ∧ (∀ i, h (q.atomB i) = q.atomB i))
    (b₁ b₂ : Fact ℕ S.arity) : ¬MatchesPair q (sjfMapB q b₁) (sjfMapB q b₂) := by
  rintro ⟨ν, hνA, hνB⟩
  apply hnoB
  refine ⟨fun v => (Nat.unpair (ν v)).1, fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [hνA i, sjfMapB, Nat.unpair_pair]
  · dsimp only; rw [hνB i, sjfMapB, Nat.unpair_pair]

private theorem matchesPair_sjfMapA_sjfMapB_iff {S : Schema} {q : Query S}
    {a b : Fact ℕ S.arity} :
    MatchesPair q (sjfMapA q a) (sjfMapB q b) ↔ MatchesPair q a b := by
  constructor
  · rintro ⟨ν, hνA, hνB⟩
    refine ⟨fun v => (Nat.unpair (ν v)).2, fun i => ?_, fun i => ?_⟩
    · dsimp only; rw [hνA i, sjfMapA, Nat.unpair_pair]
    · dsimp only; rw [hνB i, sjfMapB, Nat.unpair_pair]
  · rintro ⟨σ, hσA, hσB⟩
    refine ⟨fun v => Nat.pair v (σ v), fun i => ?_, fun i => ?_⟩
    · simp [sjfMapA, hσA i]
    · simp [sjfMapB, hσB i]

private theorem matchesPair_of_sjfMapB_sjfMapA {S : Schema} {q : Query S}
    {a b : Fact ℕ S.arity} (h : MatchesPair q (sjfMapB q b) (sjfMapA q a)) :
    MatchesPair q a b := by
  rcases h with ⟨ν, hνA, hνB⟩
  refine ⟨fun v => (Nat.unpair (ν (Nat.unpair (ν v)).1)).2, fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [hνA i, sjfMapB, Nat.unpair_pair, hνB i, sjfMapA, Nat.unpair_pair]
  · dsimp only; rw [hνB i, sjfMapA, Nat.unpair_pair, hνA i, sjfMapB, Nat.unpair_pair]

private theorem sjfCertain_iff_certain_sjfToSj {S : Schema} {q : Query S} (hnr : NonRedundant q)
    (L₁ L₂ : List (Fact ℕ S.arity)) :
    SjfCertain q L₁.toFinset L₂.toFinset ↔ Certain q (sjfToSj q (L₁, L₂)).toFinset := by
  rcases hnr with ⟨hkey, hnoA, hnoB⟩
  have hD_eq : (sjfToSj q (L₁, L₂)).toFinset =
      L₁.toFinset.image (sjfMapA q) ∪ L₂.toFinset.image (sjfMapB q) := by
    ext x
    simp [sjfToSj]
  rw [hD_eq]
  have hsat_iff : ∀ r₁ r₂ : Database ℕ S.arity,
      Satisfies q (r₁.image (sjfMapA q) ∪ r₂.image (sjfMapB q)) ↔ SjfSatisfies q r₁ r₂ := by
    intro r₁ r₂
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rcases Finset.mem_union.mp hx with hxA | hxB <;>
        rcases Finset.mem_union.mp hy with hyA | hyB
      · rcases Finset.mem_image.mp hxA with ⟨a₁, -, rfl⟩
        rcases Finset.mem_image.mp hyA with ⟨a₂, -, rfl⟩
        exact absurd hxy (not_matchesPair_sjfMapA_sjfMapA hnoA a₁ a₂)
      · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hyB with ⟨b, hb, rfl⟩
        exact ⟨a, ha, b, hb, matchesPair_sjfMapA_sjfMapB_iff.mp hxy⟩
      · rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp hyA with ⟨a, ha, rfl⟩
        exact ⟨a, ha, b, hb, matchesPair_of_sjfMapB_sjfMapA hxy⟩
      · rcases Finset.mem_image.mp hxB with ⟨b₁, -, rfl⟩
        rcases Finset.mem_image.mp hyB with ⟨b₂, -, rfl⟩
        exact absurd hxy (not_matchesPair_sjfMapB_sjfMapB hnoB b₁ b₂)
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨sjfMapA q a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
        sjfMapB q b, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb),
        matchesPair_sjfMapA_sjfMapB_iff.mpr hab⟩
  constructor
  · intro hsjf r hr
    let r₁ := L₁.toFinset.filter fun a => sjfMapA q a ∈ r
    let r₂ := L₂.toFinset.filter fun b => sjfMapB q b ∈ r
    have hr_eq : r = r₁.image (sjfMapA q) ∪ r₂.image (sjfMapB q) := by
      ext x
      constructor
      · intro hxr
        rcases Finset.mem_union.mp ((isRepair_iff.mp hr).1 hxr) with hxA | hxB
        · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hxr⟩))
        · rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hxr⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
          exact (Finset.mem_filter.mp ha).2
        · rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
          exact (Finset.mem_filter.mp hb).2
    have hr₁ : IsRepair S L₁.toFinset r₁ := by
      rw [isRepair_iff]
      refine ⟨Finset.filter_subset _ _, fun a₁ ha₁ a₂ ha₂ heq => ?_, fun a ha => ?_⟩
      · exact sjfMapA_injective q ((isRepair_iff.mp hr).2.1 _ (Finset.mem_filter.mp ha₁).2
          _ (Finset.mem_filter.mp ha₂).2 (keyEq_sjfMapA_iff.mpr heq))
      · obtain ⟨y, hyr, hxy⟩ := (isRepair_iff.mp hr).2.2 (sjfMapA q a)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
        rcases Finset.mem_union.mp ((isRepair_iff.mp hr).1 hyr) with hyA | hyB
        · rcases Finset.mem_image.mp hyA with ⟨a', ha', rfl⟩
          exact ⟨a', Finset.mem_filter.mpr ⟨ha', hyr⟩, keyEq_sjfMapA_iff.mp hxy⟩
        · rcases Finset.mem_image.mp hyB with ⟨b', -, rfl⟩
          exact absurd hxy (not_keyEq_sjfMapA_sjfMapB hkey a b')
    have hr₂ : IsRepair S L₂.toFinset r₂ := by
      rw [isRepair_iff]
      refine ⟨Finset.filter_subset _ _, fun b₁ hb₁ b₂ hb₂ heq => ?_, fun b hb => ?_⟩
      · exact sjfMapB_injective q ((isRepair_iff.mp hr).2.1 _ (Finset.mem_filter.mp hb₁).2
          _ (Finset.mem_filter.mp hb₂).2 (keyEq_sjfMapB_iff.mpr heq))
      · obtain ⟨y, hyr, hxy⟩ := (isRepair_iff.mp hr).2.2 (sjfMapB q b)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        rcases Finset.mem_union.mp ((isRepair_iff.mp hr).1 hyr) with hyA | hyB
        · rcases Finset.mem_image.mp hyA with ⟨a', -, rfl⟩
          exact absurd hxy.symm (not_keyEq_sjfMapA_sjfMapB hkey a' b)
        · rcases Finset.mem_image.mp hyB with ⟨b', hb', rfl⟩
          exact ⟨b', Finset.mem_filter.mpr ⟨hb', hyr⟩, keyEq_sjfMapB_iff.mp hxy⟩
    rw [hr_eq, hsat_iff]
    exact hsjf r₁ r₂ hr₁ hr₂
  · intro hcert r₁ r₂ hr₁ hr₂
    have hr : IsRepair S (L₁.toFinset.image (sjfMapA q) ∪ L₂.toFinset.image (sjfMapB q))
        (r₁.image (sjfMapA q) ∪ r₂.image (sjfMapB q)) := by
      rw [isRepair_iff]
      refine ⟨Finset.union_subset_union
          (Finset.image_subset_image (isRepair_iff.mp hr₁).1)
          (Finset.image_subset_image (isRepair_iff.mp hr₂).1),
        fun x hx y hy hxy => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_union.mp hx with hxA | hxB <;>
          rcases Finset.mem_union.mp hy with hyA | hyB
        · rcases Finset.mem_image.mp hxA with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hyA with ⟨a₂, ha₂, rfl⟩
          exact congrArg _ ((isRepair_iff.mp hr₁).2.1 a₁ ha₁ a₂ ha₂ (keyEq_sjfMapA_iff.mp hxy))
        · rcases Finset.mem_image.mp hxA with ⟨a, -, rfl⟩
          rcases Finset.mem_image.mp hyB with ⟨b, -, rfl⟩
          exact absurd hxy (not_keyEq_sjfMapA_sjfMapB hkey a b)
        · rcases Finset.mem_image.mp hxB with ⟨b, -, rfl⟩
          rcases Finset.mem_image.mp hyA with ⟨a, -, rfl⟩
          exact absurd hxy.symm (not_keyEq_sjfMapA_sjfMapB hkey a b)
        · rcases Finset.mem_image.mp hxB with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hyB with ⟨b₂, hb₂, rfl⟩
          exact congrArg _ ((isRepair_iff.mp hr₂).2.1 b₁ hb₁ b₂ hb₂ (keyEq_sjfMapB_iff.mp hxy))
      · rcases Finset.mem_union.mp hx with hxA | hxB
        · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
          obtain ⟨a', ha', haa'⟩ := (isRepair_iff.mp hr₁).2.2 a ha
          exact ⟨sjfMapA q a', Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha'),
            keyEq_sjfMapA_iff.mpr haa'⟩
        · rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
          obtain ⟨b', hb', hbb'⟩ := (isRepair_iff.mp hr₂).2.2 b hb
          exact ⟨sjfMapB q b', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb'),
            keyEq_sjfMapB_iff.mpr hbb'⟩
    exact (hsat_iff r₁ r₂).mp (hcert _ hr)

private theorem computableInPolyTime_sjfMap {k : ℕ} (A : Atom k) :
    ComputableInPolyTime (fun a : Fact ℕ k => (fun i => Nat.pair (A i) (a i) : Fact ℕ k))
      (encFact k) (encFact k) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have h1 : ComputableInPolyTime (fun _ : Fact ℕ k => A i) (encFact k) encNat :=
    ComputableInPolyTime.const (A i)
  have h2 : ComputableInPolyTime (fun a : Fact ℕ k => a i) (encFact k) encNat :=
    ComputableInPolyTime.pi_apply encNat i
  have hpair : ComputableInPolyTime
      (fun p : ℕ × ℕ => (NatCodec.nat.pair .nat) p) (encPair encNat encNat) encNat := by
    fun_prop
  exact hpair.comp (h1.prod h2)

/-- `Proposition 4.1` (`prop-sjf-to-sj`, `main.tex:449-469`): for every non-redundant two-atom
query `q`, there is a polynomial-time reduction from `certain(sjf(q))` to `certain(q)`. -/
theorem prop_sjf_to_sj {S : Schema} {q : Query S} (hnr : NonRedundant q) :
    PolyTimeReducible (encSjfDB S.arity) (encDB S.arity)
      (SjfCertainLang q) (CertainLang q) := by
  refine ⟨sjfToSj q, ?_, fun p => ?_⟩
  · unfold sjfToSj
    have hA := (ComputableInPolyTime.map (computableInPolyTime_sjfMap q.atomA)).comp
      (ComputableInPolyTime.fst (encDB S.arity) (encDB S.arity))
    have hB := (ComputableInPolyTime.map (computableInPolyTime_sjfMap q.atomB)).comp
      (ComputableInPolyTime.snd (encDB S.arity) (encDB S.arity))
    exact (ComputableInPolyTime.listAppend (encFact S.arity)).comp (hA.prod hB)
  · exact sjfCertain_iff_certain_sjfToSj hnr p.1 p.2

/-! ### Self-contained Kolaitis–Pema (2012) reduction: `SAT ≤_p (SjfCertainLang q)ᶜ` -/

private def tagBool (v : ℕ) (b : Bool) : ℕ :=
  (NatCodec.nat.pair .nat) (v, if b then 1 else 0)

private theorem tagBool_injective {v₁ v₂ : ℕ} {b₁ b₂ : Bool}
    (h : tagBool v₁ b₁ = tagBool v₂ b₂) : v₁ = v₂ ∧ b₁ = b₂ := by
  have hp := (NatCodec.nat.pair .nat).injective h
  cases b₁ <;> cases b₂ <;> simp_all

private theorem matchesPair_of_val_eq {S : Schema} (q : Query S) (val₁ val₂ : ℕ → ℕ) :
    MatchesPair q (fun i => val₁ (q.atomA i)) (fun i => val₂ (q.atomB i)) ↔
      ∀ u ∈ vars q.atomA ∩ vars q.atomB, val₁ u = val₂ u := by
  constructor
  · rintro ⟨μ, hμA, hμB⟩ u hu
    rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
    rcases Finset.mem_image.mp huA with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp huB with ⟨j, -, hj⟩
    have h1 : μ (q.atomA i) = val₁ (q.atomA i) := hμA i
    have h2 : μ (q.atomB j) = val₂ (q.atomB j) := hμB j
    rw [← h1, ← hj, h2]
  · intro h
    refine ⟨fun u => if u ∈ vars q.atomA then val₁ u else val₂ u, fun i => ?_, fun j => ?_⟩
    · have hi : q.atomA i ∈ vars q.atomA := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp [hi]
    · by_cases hj : q.atomB j ∈ vars q.atomA
      · simp only [hj, ↓reduceIte]
        exact h (q.atomB j) (Finset.mem_inter.mpr ⟨hj,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      · simp [hj]

/-! #### Subcase A: shared non-key variable `w ∈ (vars A ∩ vars B) \ (key A ∪ key B)` -/

private def val1A {S : Schema} (q : Query S) (idx v : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  if u ∈ key S q.atomA then
    if u ∈ vars q.atomB then 0 else idx
  else if u ∈ key S q.atomB then v
  else tagBool v b

private def val2A {S : Schema} (q : Query S) (v : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  if u ∈ key S q.atomA then 0
  else if u ∈ key S q.atomB then v
  else tagBool v b

private def fact1A {S : Schema} (q : Query S) (idx v : ℕ) (b : Bool) : Fact ℕ S.arity :=
  fun i => val1A q idx v b (q.atomA i)

private def fact2A {S : Schema} (q : Query S) (v : ℕ) (b : Bool) : Fact ℕ S.arity :=
  fun i => val2A q v b (q.atomB i)

private def satToSjfA {S : Schema} (q : Query S) (φ : CNF ℕ) :
    List (Fact ℕ S.arity) × List (Fact ℕ S.arity) :=
  if φ.any List.isEmpty then
    ([fun _ => 0], [fun _ => 0])
  else
    let D₁ := φ.zipIdx.flatMap fun p => p.1.map fun l => fact1A q p.2 l.1 (!l.2)
    let D₂ := φ.vars.flatMap fun v => [fact2A q v false, fact2A q v true]
    (D₁, D₂)

private theorem satToSjfA_correct {S : Schema} {q : Query S}
    (hx₀ : ∃ x₀ ∈ key S q.atomA, x₀ ∉ vars q.atomB)
    (hy₀ : ∃ y₀ ∈ key S q.atomB, y₀ ∉ key S q.atomA)
    (hw : ∃ w ∈ vars q.atomA ∩ vars q.atomB, w ∉ key S q.atomA ∧ w ∉ key S q.atomB)
    (φ : CNF ℕ) :
    φ ∈ SAT ↔ satToSjfA q φ ∈ (SjfCertainLang q)ᶜ := by
  classical
  rcases hx₀ with ⟨x₀, hx₀K, hx₀B⟩
  rcases hy₀ with ⟨y₀, hy₀K, hy₀A⟩
  rcases hw with ⟨w, hwAB, hwA, hwB⟩
  rcases Finset.mem_image.mp hx₀K with ⟨px, -, hpx⟩
  rcases Finset.mem_image.mp hy₀K with ⟨py, -, hpy⟩
  have hkey1 : ∀ idx₁ idx₂ v₁ v₂ b₁ b₂,
      KeyEq S (fact1A q idx₁ v₁ b₁) (fact1A q idx₂ v₂ b₂) ↔ idx₁ = idx₂ := by
    intro idx₁ idx₂ v₁ v₂ b₁ b₂
    constructor
    · intro h
      have hp : val1A q idx₁ v₁ b₁ (bkey S q.atomA px) =
          val1A q idx₂ v₂ b₂ (bkey S q.atomA px) := congrFun h px
      rw [hpx] at hp
      simp only [val1A, hx₀K, hx₀B, ↓reduceIte] at hp
      exact hp
    · rintro rfl
      funext p
      have hpK : bkey S q.atomA p ∈ key S q.atomA :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      change val1A q idx₁ v₁ b₁ (bkey S q.atomA p) = val1A q idx₁ v₂ b₂ (bkey S q.atomA p)
      simp only [val1A, hpK, ↓reduceIte]
  have hkey2 : ∀ v₁ v₂ b₁ b₂,
      KeyEq S (fact2A q v₁ b₁) (fact2A q v₂ b₂) ↔ v₁ = v₂ := by
    intro v₁ v₂ b₁ b₂
    constructor
    · intro h
      have hp : val2A q v₁ b₁ (bkey S q.atomB py) =
          val2A q v₂ b₂ (bkey S q.atomB py) := congrFun h py
      rw [hpy] at hp
      simp only [val2A, hy₀K, hy₀A, ↓reduceIte] at hp
      exact hp
    · rintro rfl
      funext p
      have hpK : bkey S q.atomB p ∈ key S q.atomB :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      change val2A q v₁ b₁ (bkey S q.atomB p) = val2A q v₁ b₂ (bkey S q.atomB p)
      simp only [val2A, hpK, ↓reduceIte]
  have hmatch : ∀ idx v₁ b₁ v₂ b₂,
      MatchesPair q (fact1A q idx v₁ b₁) (fact2A q v₂ b₂) ↔ v₁ = v₂ ∧ b₁ = b₂ := by
    intro idx v₁ b₁ v₂ b₂
    unfold fact1A fact2A
    rw [matchesPair_of_val_eq]
    constructor
    · intro h
      have hw' := h w hwAB
      simp only [val1A, val2A, hwA, hwB, ↓reduceIte] at hw'
      exact tagBool_injective hw'
    · rintro ⟨rfl, rfl⟩ u hu
      have huB : u ∈ vars q.atomB := (Finset.mem_inter.mp hu).2
      simp only [val1A, val2A, huB]
      split_ifs <;> rfl
  simp only [mem_SAT, Set.mem_compl_iff, mem_sjfCertainLang_iff, sjfCertain_iff]
  push Not
  unfold satToSjfA
  by_cases hemp : φ.any List.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hunsat : ¬φ.Satisfiable := by
      rintro ⟨σ, hσ⟩
      rcases List.any_eq_true.mp hemp with ⟨c, hcφ, hcnil⟩
      have hce : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hcφ
      cases c with
      | nil => simp at hce
      | cons _ _ => simp at hcnil
    refine ⟨fun h => absurd h hunsat, fun ⟨r₁, r₂, hr₁, hr₂, hnsat⟩ => ?_⟩
    exfalso
    apply hnsat
    obtain ⟨a, ha, _⟩ := (isRepair_iff.mp hr₁).2.2 (fun _ => 0) (by simp)
    obtain ⟨b, hb, _⟩ := (isRepair_iff.mp hr₂).2.2 (fun _ => 0) (by simp)
    have ha0 : a = fun _ => 0 := by
      have := (isRepair_iff.mp hr₁).1 ha
      simpa using this
    have hb0 : b = fun _ => 0 := by
      have := (isRepair_iff.mp hr₂).1 hb
      simpa using this
    exact ⟨a, ha, b, hb, fun _ => 0, fun _ => ha0.symm ▸ rfl, fun _ => hb0.symm ▸ rfl⟩
  · have hempf : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    set D₁ := (φ.zipIdx.flatMap fun p => p.1.map fun l => fact1A q p.2 l.1 (!l.2)).toFinset
    set D₂ := (φ.vars.flatMap fun v => [fact2A q v false, fact2A q v true]).toFinset
    have hno_empty : ∀ c ∈ φ, c ≠ [] := by
      intro c hc hnil
      apply hemp
      rw [List.any_eq_true]
      exact ⟨c, hc, by simp [hnil]⟩
    constructor
    · rintro ⟨σ, hσ⟩
      have hpick : ∀ i : Fin φ.length, ∃ l ∈ φ[i.1], σ l.1 = l.2 := fun i =>
        (Clause.eval_eq_true_iff σ φ[i.1]).mp
          ((CNF.eval_eq_true_iff σ φ).mp hσ _ (List.getElem_mem i.2))
      choose pick hpick_mem hpick_eval using hpick
      let r₁ : Database ℕ S.arity :=
        Finset.univ.image fun i : Fin φ.length => fact1A q i.1 (pick i).1 (!(pick i).2)
      let r₂ : Database ℕ S.arity :=
        φ.vars.toFinset.image fun v => fact2A q v (σ v)
      refine ⟨r₁, r₂, ?_, ?_, ?_⟩
      · rw [isRepair_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
          simp only [D₁, List.mem_toFinset, List.mem_flatMap, List.mem_map]
          have hiz : i.1 < φ.zipIdx.length := by simp
          exact ⟨(φ[i.1], i.1), by simpa [List.getElem_zipIdx] using List.getElem_mem hiz,
            pick i, hpick_mem i, rfl⟩
        · intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨i₁, -, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨i₂, -, rfl⟩
          have hi : i₁ = i₂ := Fin.ext ((hkey1 ..).mp hab)
          subst hi; rfl
        · intro a ha
          simp only [D₁, List.mem_toFinset, List.mem_flatMap, List.mem_map] at ha
          rcases ha with ⟨⟨c, idx⟩, hcz, l, -, rfl⟩
          have hidx : idx < φ.length := by have := (List.mem_zipIdx hcz).2.1; omega
          exact ⟨fact1A q idx (pick ⟨idx, hidx⟩).1 (!(pick ⟨idx, hidx⟩).2),
            Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩, (hkey1 ..).mpr rfl⟩
      · rw [isRepair_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
          simp only [D₂, List.mem_toFinset, List.mem_flatMap]
          exact ⟨v, List.mem_toFinset.mp hv, by cases σ v <;> simp⟩
        · intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
          have hv : v₁ = v₂ := (hkey2 ..).mp hab
          subst hv; rfl
        · intro b hb
          simp only [D₂, List.mem_toFinset, List.mem_flatMap] at hb
          rcases hb with ⟨v, hv, hbm⟩
          rcases List.mem_cons.mp hbm with rfl | hbm'
          · exact ⟨fact2A q v (σ v), Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv),
              (hkey2 ..).mpr rfl⟩
          · rw [List.mem_singleton.mp hbm']
            exact ⟨fact2A q v (σ v), Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv),
              (hkey2 ..).mpr rfl⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, -, rfl⟩
        rcases (hmatch ..).mp hab with ⟨hv, hpol⟩
        have hev := hpick_eval i
        rw [hv] at hev
        cases hp : (pick i).2 <;> simp_all
    · rintro ⟨r₁, r₂, hr₁, hr₂, hnsat⟩
      let σ : ℕ → Bool := fun v => decide (fact2A q v true ∈ r₂)
      refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
      obtain ⟨idx, hidx, hci⟩ := List.getElem_of_mem hc
      have hne : c ≠ [] := hno_empty c hc
      cases hcl : c with
      | nil => exact absurd hcl hne
      | cons l₀ ls =>
        have hiz : idx < φ.zipIdx.length := by simpa using hidx
        have hmem_z : (c, idx) ∈ φ.zipIdx := by
          simpa [List.getElem_zipIdx, hci] using List.getElem_mem hiz
        have ha0D : fact1A q idx l₀.1 (!l₀.2) ∈ D₁ := by
          simp only [D₁, List.mem_toFinset, List.mem_flatMap, List.mem_map]
          exact ⟨(c, idx), hmem_z, l₀, hcl ▸ List.mem_cons_self, rfl⟩
        obtain ⟨a, har₁, ha0a⟩ := (isRepair_iff.mp hr₁).2.2 _ ha0D
        have haD := (isRepair_iff.mp hr₁).1 har₁
        simp only [D₁, List.mem_toFinset, List.mem_flatMap, List.mem_map] at haD
        rcases haD with ⟨⟨c', idx'⟩, hcz', l, hlc', rfl⟩
        have hidx_eq : idx = idx' := (hkey1 ..).mp ha0a
        subst hidx_eq
        have hce : c' = l₀ :: ls := by
          have := (List.mem_zipIdx hcz').2.2
          simpa [hci, hcl] using this
        rw [hce] at hlc'
        have hl_var : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨l₀ :: ls, hcl ▸ hc, l.2, hlc'⟩
        have hb0D : fact2A q l.1 false ∈ D₂ := by
          simp only [D₂, List.mem_toFinset, List.mem_flatMap]
          exact ⟨l.1, hl_var, List.mem_cons_self⟩
        obtain ⟨b, hbr₂, hb0b⟩ := (isRepair_iff.mp hr₂).2.2 _ hb0D
        have hbD := (isRepair_iff.mp hr₂).1 hbr₂
        simp only [D₂, List.mem_toFinset, List.mem_flatMap] at hbD
        rcases hbD with ⟨v', -, hbm⟩
        have hv_eq : l.1 = v' := by
          rcases List.mem_cons.mp hbm with rfl | hbm'
          · exact (hkey2 ..).mp hb0b
          · rw [List.mem_singleton.mp hbm'] at hb0b
            exact (hkey2 ..).mp hb0b
        subst hv_eq
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, hlc', ?_⟩
        rcases List.mem_cons.mp hbm with rfl | hbm'
        · have hnotT : fact2A q l.1 true ∉ r₂ := by
            intro hT
            have hft : fact2A q l.1 false = fact2A q l.1 true :=
              (isRepair_iff.mp hr₂).2.1 _ hbr₂ _ hT ((hkey2 ..).mpr rfl)
            have hw_in : w ∈ vars q.atomB := (Finset.mem_inter.mp hwAB).2
            rcases Finset.mem_image.mp hw_in with ⟨jw, -, hjw⟩
            have hjw' := congrFun hft jw
            simp only [fact2A, val2A, hjw, hwA, hwB, ↓reduceIte] at hjw'
            exact absurd (tagBool_injective hjw').2 (by decide)
          have hσl : σ l.1 = false := by simp [σ, hnotT]
          have hneq : (!l.2) ≠ false := fun heq =>
            hnsat ⟨_, har₁, _, hbr₂, (hmatch ..).mpr ⟨rfl, heq⟩⟩
          cases hp : l.2 <;> simp_all
        · rw [List.mem_singleton.mp hbm'] at hbr₂
          have hσl : σ l.1 = true := by simp [σ, hbr₂]
          have hneq : (!l.2) ≠ true := fun heq =>
            hnsat ⟨_, har₁, _, hbr₂, (hmatch ..).mpr ⟨rfl, heq⟩⟩
          cases hp : l.2 <;> simp_all

/-! #### Subcase B: `vars(A) ∩ vars(B) ⊆ key(A) ∪ key(B)` -/

private def val1B {S : Schema} (q : Query S) (bid : ℕ) (b : Bool) (vb : ℕ) (u : ℕ) : ℕ :=
  if u ∈ key S q.atomA then
    if u ∉ vars q.atomB then bid
    else if u ∈ key S q.atomB then 0
    else if b then 1 else 0
  else if u ∈ key S q.atomB then vb
  else 0

private def val2B {S : Schema} (q : Query S) (vb : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  if u ∈ key S q.atomB then
    if u ∈ key S q.atomA then 0 else vb
  else if u ∈ key S q.atomA then
    if b then 1 else 0
  else 0

private def fact1B {S : Schema} (q : Query S) (bid : ℕ) (b : Bool) (vb : ℕ) : Fact ℕ S.arity :=
  fun i => val1B q bid b vb (q.atomA i)

private def fact2B {S : Schema} (q : Query S) (vb : ℕ) (b : Bool) : Fact ℕ S.arity :=
  fun i => val2B q vb b (q.atomB i)

private def bidTag (k x : ℕ) : ℕ :=
  (NatCodec.nat.pair .nat) (k, x)

private theorem bidTag_injective {k₁ k₂ x₁ x₂ : ℕ}
    (h : bidTag k₁ x₁ = bidTag k₂ x₂) : k₁ = k₂ ∧ x₁ = x₂ := by
  have hp := (NatCodec.nat.pair .nat).injective h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private def satToSjfB {S : Schema} (q : Query S) (φ : CNF ℕ) :
    List (Fact ℕ S.arity) × List (Fact ℕ S.arity) :=
  if φ.any List.isEmpty then
    ([fun _ => 0], [fun _ => 0])
  else
    let consD₁ := φ.vars.flatMap fun v =>
      [fact1B q (bidTag 0 v) false (tagBool v true),
       fact1B q (bidTag 0 v) false (tagBool v false),
       fact1B q (bidTag 1 v) true (tagBool v true),
       fact1B q (bidTag 1 v) true (tagBool v false)]
    let clD₁ := φ.zipIdx.flatMap fun p =>
      p.1.map fun l => fact1B q (bidTag 2 p.2) false (tagBool l.1 l.2)
    let D₂ := φ.vars.flatMap fun v =>
      [fact2B q (tagBool v true) false, fact2B q (tagBool v true) true,
       fact2B q (tagBool v false) false, fact2B q (tagBool v false) true]
    (consD₁ ++ clD₁, D₂)

private theorem satToSjfB_correct {S : Schema} {q : Query S}
    (hx₀ : ∃ x₀ ∈ key S q.atomA, x₀ ∉ vars q.atomB)
    (hvA : ∃ vA ∈ vars q.atomA ∩ vars q.atomB, vA ∉ key S q.atomB)
    (hvB : ∃ vB ∈ vars q.atomA ∩ vars q.atomB, vB ∉ key S q.atomA)
    (hsub : vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA ∪ key S q.atomB)
    (φ : CNF ℕ) :
    φ ∈ SAT ↔ satToSjfB q φ ∈ (SjfCertainLang q)ᶜ := by
  classical
  rcases hx₀ with ⟨x₀, hx₀K, hx₀B⟩
  rcases hvA with ⟨vA, hvAAB, hvAnB⟩
  rcases hvB with ⟨vB, hvBAB, hvBnA⟩
  have hvAK : vA ∈ key S q.atomA := by
    rcases Finset.mem_union.mp (hsub hvAAB) with h | h
    · exact h
    · exact absurd h hvAnB
  have hvBK : vB ∈ key S q.atomB := by
    rcases Finset.mem_union.mp (hsub hvBAB) with h | h
    · exact absurd h hvBnA
    · exact h
  rcases Finset.mem_image.mp hx₀K with ⟨px, -, hpx⟩
  rcases Finset.mem_image.mp hvBK with ⟨py, -, hpy⟩
  have hkey1 : ∀ bid₁ bid₂ b₁ b₂ vb₁ vb₂,
      KeyEq S (fact1B q bid₁ b₁ vb₁) (fact1B q bid₂ b₂ vb₂) ↔ bid₁ = bid₂ ∧ b₁ = b₂ := by
    intro bid₁ bid₂ b₁ b₂ vb₁ vb₂
    rcases Finset.mem_image.mp hvAK with ⟨pA, -, hpA⟩
    have hvAB : vA ∈ vars q.atomB := (Finset.mem_inter.mp hvAAB).2
    constructor
    · intro h
      have h1 : val1B q bid₁ b₁ vb₁ (bkey S q.atomA px) =
          val1B q bid₂ b₂ vb₂ (bkey S q.atomA px) := congrFun h px
      rw [hpx] at h1
      simp only [val1B, hx₀K, hx₀B, not_false_eq_true, ↓reduceIte] at h1
      have h2 : val1B q bid₁ b₁ vb₁ (bkey S q.atomA pA) =
          val1B q bid₂ b₂ vb₂ (bkey S q.atomA pA) := congrFun h pA
      rw [hpA] at h2
      simp only [val1B, hvAK, hvAB, not_true_eq_false, hvAnB, ↓reduceIte] at h2
      refine ⟨h1, ?_⟩
      cases b₁ <;> cases b₂ <;> simp_all
    · rintro ⟨rfl, rfl⟩
      funext p
      have hpK : bkey S q.atomA p ∈ key S q.atomA :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      change val1B q bid₁ b₁ vb₁ (bkey S q.atomA p) = val1B q bid₁ b₁ vb₂ (bkey S q.atomA p)
      simp only [val1B, hpK, ↓reduceIte]
  have hkey2 : ∀ vb₁ vb₂ b₁ b₂,
      KeyEq S (fact2B q vb₁ b₁) (fact2B q vb₂ b₂) ↔ vb₁ = vb₂ := by
    intro vb₁ vb₂ b₁ b₂
    constructor
    · intro h
      have hp : val2B q vb₁ b₁ (bkey S q.atomB py) =
          val2B q vb₂ b₂ (bkey S q.atomB py) := congrFun h py
      rw [hpy] at hp
      simp only [val2B, hvBK, hvBnA, ↓reduceIte] at hp
      exact hp
    · rintro rfl
      funext p
      have hpK : bkey S q.atomB p ∈ key S q.atomB :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      change val2B q vb₁ b₁ (bkey S q.atomB p) = val2B q vb₁ b₂ (bkey S q.atomB p)
      simp only [val2B, hpK, ↓reduceIte]
  have hmatch : ∀ bid b₁ vb₁ vb₂ b₂,
      MatchesPair q (fact1B q bid b₁ vb₁) (fact2B q vb₂ b₂) ↔ b₁ = b₂ ∧ vb₁ = vb₂ := by
    intro bid b₁ vb₁ vb₂ b₂
    unfold fact1B fact2B
    rw [matchesPair_of_val_eq]
    constructor
    · intro h
      have hA := h vA hvAAB
      have hB := h vB hvBAB
      have hvAB : vA ∈ vars q.atomB := (Finset.mem_inter.mp hvAAB).2
      simp only [val1B, val2B, hvAK, hvAB, not_true_eq_false, hvAnB, ↓reduceIte] at hA
      simp only [val1B, val2B, hvBK, hvBnA, ↓reduceIte] at hB
      refine ⟨?_, hB⟩
      cases b₁ <;> cases b₂ <;> simp_all
    · rintro ⟨rfl, rfl⟩ u hu
      have huB : u ∈ vars q.atomB := (Finset.mem_inter.mp hu).2
      rcases Finset.mem_union.mp (hsub hu) with huKA | huKB
      · by_cases huKB' : u ∈ key S q.atomB
        · simp [val1B, val2B, huKA, huKB', huB]
        · simp [val1B, val2B, huKA, huKB', huB]
      · by_cases huKA' : u ∈ key S q.atomA
        · simp [val1B, val2B, huKA', huKB, huB]
        · simp [val1B, val2B, huKA', huKB]
  simp only [mem_SAT, Set.mem_compl_iff, mem_sjfCertainLang_iff, sjfCertain_iff]
  push Not
  unfold satToSjfB
  by_cases hemp : φ.any List.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hunsat : ¬φ.Satisfiable := by
      rintro ⟨σ, hσ⟩
      rcases List.any_eq_true.mp hemp with ⟨c, hcφ, hcnil⟩
      have hce : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hcφ
      cases c with
      | nil => simp at hce
      | cons _ _ => simp at hcnil
    refine ⟨fun h => absurd h hunsat, fun ⟨r₁, r₂, hr₁, hr₂, hnsat⟩ => ?_⟩
    exfalso
    apply hnsat
    obtain ⟨a, ha, _⟩ := (isRepair_iff.mp hr₁).2.2 (fun _ => 0) (by simp)
    obtain ⟨b, hb, _⟩ := (isRepair_iff.mp hr₂).2.2 (fun _ => 0) (by simp)
    have ha0 : a = fun _ => 0 := by
      have := (isRepair_iff.mp hr₁).1 ha
      simpa using this
    have hb0 : b = fun _ => 0 := by
      have := (isRepair_iff.mp hr₂).1 hb
      simpa using this
    exact ⟨a, ha, b, hb, fun _ => 0, fun _ => ha0.symm ▸ rfl, fun _ => hb0.symm ▸ rfl⟩
  · have hempf : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    set consL := φ.vars.flatMap fun v =>
      [fact1B q (bidTag 0 v) false (tagBool v true),
       fact1B q (bidTag 0 v) false (tagBool v false),
       fact1B q (bidTag 1 v) true (tagBool v true),
       fact1B q (bidTag 1 v) true (tagBool v false)]
    set clL := φ.zipIdx.flatMap fun p =>
      p.1.map fun l => fact1B q (bidTag 2 p.2) false (tagBool l.1 l.2)
    set D₁ := (consL ++ clL).toFinset
    set D₂ := (φ.vars.flatMap fun v =>
      [fact2B q (tagBool v true) false, fact2B q (tagBool v true) true,
       fact2B q (tagBool v false) false, fact2B q (tagBool v false) true]).toFinset
    have hno_empty : ∀ c ∈ φ, c ≠ [] := by
      intro c hc hnil
      apply hemp
      rw [List.any_eq_true]
      exact ⟨c, hc, by simp [hnil]⟩
    constructor
    · rintro ⟨σ, hσ⟩
      have hpick : ∀ i : Fin φ.length, ∃ l ∈ φ[i.1], σ l.1 = l.2 := fun i =>
        (Clause.eval_eq_true_iff σ φ[i.1]).mp
          ((CNF.eval_eq_true_iff σ φ).mp hσ _ (List.getElem_mem i.2))
      choose pick hpick_mem hpick_eval using hpick
      let r₁_pos : Database ℕ S.arity :=
        φ.vars.toFinset.image fun v => fact1B q (bidTag 0 v) false (tagBool v (σ v))
      let r₁_neg : Database ℕ S.arity :=
        φ.vars.toFinset.image fun v => fact1B q (bidTag 1 v) true (tagBool v (!(σ v)))
      let r₁_cl : Database ℕ S.arity :=
        Finset.univ.image fun i : Fin φ.length =>
          fact1B q (bidTag 2 i.1) false (tagBool (pick i).1 (pick i).2)
      let r₁ := r₁_pos ∪ r₁_neg ∪ r₁_cl
      let r₂ : Database ℕ S.arity :=
        (φ.vars.toFinset.image fun v => fact2B q (tagBool v true) (σ v)) ∪
        (φ.vars.toFinset.image fun v => fact2B q (tagBool v false) (!(σ v)))
      refine ⟨r₁, r₂, ?_, ?_, ?_⟩
      · rw [isRepair_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          simp only [r₁, Finset.mem_union] at ha
          rcases ha with (ha | ha) | ha
          · rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
            simp only [D₁, consL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
              List.mem_flatMap]
            left
            refine ⟨v, List.mem_toFinset.mp hv, ?_⟩
            cases σ v <;> simp
          · rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
            simp only [D₁, consL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
              List.mem_flatMap]
            left
            refine ⟨v, List.mem_toFinset.mp hv, ?_⟩
            cases σ v <;> simp
          · rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
            simp only [D₁, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
              List.mem_flatMap, List.mem_map]
            right
            have hiz : i.1 < φ.zipIdx.length := by simp
            exact ⟨(φ[i.1], i.1), by simpa [List.getElem_zipIdx] using List.getElem_mem hiz,
              pick i, hpick_mem i, rfl⟩
        · intro a ha b hb hab
          simp only [r₁, Finset.mem_union] at ha hb
          rcases ha with (ha | ha) | ha <;> rcases hb with (hb | hb) | hb
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have hv := (bidTag_injective ((hkey1 ..).mp hab).1).2
            subst hv; rfl
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨i₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have hv := (bidTag_injective ((hkey1 ..).mp hab).1).2
            subst hv; rfl
          · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨i₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨i₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨i₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
            have := (bidTag_injective ((hkey1 ..).mp hab).1).1; omega
          · rcases Finset.mem_image.mp ha with ⟨i₁, -, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨i₂, -, rfl⟩
            have hi : i₁ = i₂ := Fin.ext (bidTag_injective ((hkey1 ..).mp hab).1).2
            subst hi; rfl
        · intro a ha
          simp only [D₁, consL, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap, List.mem_map] at ha
          rcases ha with ⟨v, hv, hmem⟩ | ⟨⟨c, idx⟩, hcz, l, -, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact ⟨fact1B q (bidTag 0 v) false (tagBool v (σ v)),
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv))),
                (hkey1 ..).mpr ⟨rfl, rfl⟩⟩
            · exact ⟨fact1B q (bidTag 0 v) false (tagBool v (σ v)),
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv))),
                (hkey1 ..).mpr ⟨rfl, rfl⟩⟩
            · exact ⟨fact1B q (bidTag 1 v) true (tagBool v (!(σ v))),
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv))),
                (hkey1 ..).mpr ⟨rfl, rfl⟩⟩
            · exact ⟨fact1B q (bidTag 1 v) true (tagBool v (!(σ v))),
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv))),
                (hkey1 ..).mpr ⟨rfl, rfl⟩⟩
          · have hidx : idx < φ.length := by have := (List.mem_zipIdx hcz).2.1; omega
            exact ⟨fact1B q (bidTag 2 idx) false
                (tagBool (pick ⟨idx, hidx⟩).1 (pick ⟨idx, hidx⟩).2),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩),
              (hkey1 ..).mpr ⟨rfl, rfl⟩⟩
      · rw [isRepair_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_union.mp hb with hb | hb <;>
            rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
          · simp only [D₂, List.mem_toFinset, List.mem_flatMap]
            exact ⟨v, List.mem_toFinset.mp hv, by cases σ v <;> simp⟩
          · simp only [D₂, List.mem_toFinset, List.mem_flatMap]
            exact ⟨v, List.mem_toFinset.mp hv, by cases σ v <;> simp⟩
        · intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb <;>
            rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩ <;>
            rcases Finset.mem_image.mp hb with ⟨v₂, -, rfl⟩
          · have hv := (tagBool_injective ((hkey2 ..).mp hab)).1
            subst hv; rfl
          · exact absurd (tagBool_injective ((hkey2 ..).mp hab)).2 (by decide)
          · exact absurd (tagBool_injective ((hkey2 ..).mp hab)).2 (by decide)
          · have hv := (tagBool_injective ((hkey2 ..).mp hab)).1
            subst hv; rfl
        · intro b hb
          simp only [D₂, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false] at hb
          rcases hb with ⟨v, hv, rfl | rfl | rfl | rfl⟩
          · exact ⟨fact2B q (tagBool v true) (σ v),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)),
              (hkey2 ..).mpr rfl⟩
          · exact ⟨fact2B q (tagBool v true) (σ v),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)),
              (hkey2 ..).mpr rfl⟩
          · exact ⟨fact2B q (tagBool v false) (!(σ v)),
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)),
              (hkey2 ..).mpr rfl⟩
          · exact ⟨fact2B q (tagBool v false) (!(σ v)),
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)),
              (hkey2 ..).mpr rfl⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        have hb_char : ∀ b ∈ r₂, ∃ v pol, b = fact2B q (tagBool v pol) (σ v == pol) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx <;>
            rcases Finset.mem_image.mp hx with ⟨v, -, rfl⟩
          · exact ⟨v, true, by cases σ v <;> rfl⟩
          · exact ⟨v, false, by cases σ v <;> rfl⟩
        obtain ⟨v₂, pol₂, rfl⟩ := hb_char b hb
        simp only [r₁, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
          rcases (hmatch ..).mp hab with ⟨hb_eq, htag⟩
          rcases tagBool_injective htag with ⟨rfl, hpol⟩
          rw [← hpol] at hb_eq
          simp at hb_eq
        · rcases Finset.mem_image.mp ha with ⟨v₁, -, rfl⟩
          rcases (hmatch ..).mp hab with ⟨hb_eq, htag⟩
          rcases tagBool_injective htag with ⟨rfl, hpol⟩
          rw [← hpol] at hb_eq
          cases σ v₁ <;> simp at hb_eq
        · rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
          rcases (hmatch ..).mp hab with ⟨hb_eq, htag⟩
          rcases tagBool_injective htag with ⟨hv, hpol⟩
          have hev := hpick_eval i
          rw [hv, hpol] at hev
          simp [hev] at hb_eq
    · rintro ⟨r₁, r₂, hr₁, hr₂, hnsat⟩
      have hr₂_bit : ∀ v ∈ φ.vars, ∀ pol : Bool,
          ∃ b : Bool, fact2B q (tagBool v pol) b ∈ r₂ := by
        intro v hv pol
        have hmemD : fact2B q (tagBool v pol) false ∈ D₂ := by
          simp only [D₂, List.mem_toFinset, List.mem_flatMap]
          refine ⟨v, hv, ?_⟩
          cases pol <;> simp
        obtain ⟨x, hxr₂, hkx⟩ := (isRepair_iff.mp hr₂).2.2 _ hmemD
        have hxD := (isRepair_iff.mp hr₂).1 hxr₂
        simp only [D₂, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hxD
        rcases hxD with ⟨v', -, rfl | rfl | rfl | rfl⟩
        · have heq := (hkey2 ..).mp hkx; rw [← heq] at hxr₂; exact ⟨false, hxr₂⟩
        · have heq := (hkey2 ..).mp hkx; rw [← heq] at hxr₂; exact ⟨true, hxr₂⟩
        · have heq := (hkey2 ..).mp hkx; rw [← heq] at hxr₂; exact ⟨false, hxr₂⟩
        · have heq := (hkey2 ..).mp hkx; rw [← heq] at hxr₂; exact ⟨true, hxr₂⟩
      have hr₂_uniq : ∀ v pol b₁ b₂,
          fact2B q (tagBool v pol) b₁ ∈ r₂ → fact2B q (tagBool v pol) b₂ ∈ r₂ → b₁ = b₂ := by
        intro v pol b₁ b₂ h1 h2
        have heq := (isRepair_iff.mp hr₂).2.1 _ h1 _ h2 ((hkey2 ..).mpr rfl)
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hvAAB).2 with ⟨jA, -, hjA⟩
        have hj := congrFun heq jA
        simp only [fact2B, val2B, hjA, hvAnB, hvAK, ↓reduceIte] at hj
        cases b₁ <;> cases b₂ <;> simp_all
      let σ : ℕ → Bool := fun v => decide (fact2B q (tagBool v true) true ∈ r₂)
      have hval_pol : ∀ v ∈ φ.vars, ∀ pol : Bool,
          fact2B q (tagBool v pol) (σ v == pol) ∈ r₂ := by
        intro v hv pol
        obtain ⟨bT, hbT⟩ := hr₂_bit v hv true
        obtain ⟨bF, hbF⟩ := hr₂_bit v hv false
        have hpos_in : fact1B q (bidTag 0 v) false (tagBool v true) ∈ D₁ := by
          simp only [D₁, consL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap]
          exact Or.inl ⟨v, hv, by simp⟩
        obtain ⟨ap, hapr₁, hkap⟩ := (isRepair_iff.mp hr₁).2.2 _ hpos_in
        have hapD := (isRepair_iff.mp hr₁).1 hapr₁
        simp only [D₁, consL, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
          List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hapD
        have hnot_both_false : ¬(bT = false ∧ bF = false) := by
          rintro ⟨rfl, rfl⟩
          rcases hapD with ⟨v', -, rfl | rfl | rfl | rfl⟩ | ⟨⟨_, _⟩, _, _, _, rfl⟩
          · have hv' := (bidTag_injective ((hkey1 ..).mp hkap).1).2
            subst hv'
            exact hnsat ⟨_, hapr₁, _, hbT, (hmatch ..).mpr ⟨rfl, rfl⟩⟩
          · have hv' := (bidTag_injective ((hkey1 ..).mp hkap).1).2
            subst hv'
            exact hnsat ⟨_, hapr₁, _, hbF, (hmatch ..).mpr ⟨rfl, rfl⟩⟩
          · have := (bidTag_injective ((hkey1 ..).mp hkap).1).1; omega
          · have := (bidTag_injective ((hkey1 ..).mp hkap).1).1; omega
          · have := (bidTag_injective ((hkey1 ..).mp hkap).1).1; omega
        have hneg_in : fact1B q (bidTag 1 v) true (tagBool v true) ∈ D₁ := by
          simp only [D₁, consL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap]
          exact Or.inl ⟨v, hv, by simp⟩
        obtain ⟨an, hanr₁, hkan⟩ := (isRepair_iff.mp hr₁).2.2 _ hneg_in
        have hanD := (isRepair_iff.mp hr₁).1 hanr₁
        simp only [D₁, consL, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
          List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hanD
        have hnot_both_true : ¬(bT = true ∧ bF = true) := by
          rintro ⟨rfl, rfl⟩
          rcases hanD with ⟨v', -, rfl | rfl | rfl | rfl⟩ | ⟨⟨_, _⟩, _, _, _, rfl⟩
          · have := (bidTag_injective ((hkey1 ..).mp hkan).1).1; omega
          · have := (bidTag_injective ((hkey1 ..).mp hkan).1).1; omega
          · have hv' := (bidTag_injective ((hkey1 ..).mp hkan).1).2
            subst hv'
            exact hnsat ⟨_, hanr₁, _, hbT, (hmatch ..).mpr ⟨rfl, rfl⟩⟩
          · have hv' := (bidTag_injective ((hkey1 ..).mp hkan).1).2
            subst hv'
            exact hnsat ⟨_, hanr₁, _, hbF, (hmatch ..).mpr ⟨rfl, rfl⟩⟩
          · have := (bidTag_injective ((hkey1 ..).mp hkan).1).1; omega
        have hσ_eq : σ v = bT := by
          cases bT
          · simp only [σ, decide_eq_false_iff_not]
            intro hT
            exact absurd (hr₂_uniq v true false true hbT hT) (by decide)
          · simp [σ, hbT]
        have hbF_eq : bF = !bT := by
          cases bT <;> cases bF <;> simp_all
        cases pol
        · simpa [hσ_eq, hbF_eq] using hbF
        · simpa [hσ_eq] using hbT
      refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
      obtain ⟨idx, hidx, hci⟩ := List.getElem_of_mem hc
      have hne : c ≠ [] := hno_empty c hc
      cases hcl : c with
      | nil => exact absurd hcl hne
      | cons l₀ ls =>
        have hiz : idx < φ.zipIdx.length := by simpa using hidx
        have hmem_z : (c, idx) ∈ φ.zipIdx := by
          simpa [List.getElem_zipIdx, hci] using List.getElem_mem hiz
        have ha0D : fact1B q (bidTag 2 idx) false (tagBool l₀.1 l₀.2) ∈ D₁ := by
          simp only [D₁, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨(c, idx), hmem_z, l₀, hcl ▸ List.mem_cons_self, rfl⟩
        obtain ⟨a, har₁, ha0a⟩ := (isRepair_iff.mp hr₁).2.2 _ ha0D
        have haD := (isRepair_iff.mp hr₁).1 har₁
        simp only [D₁, consL, clL, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
          List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at haD
        rcases haD with ⟨_, -, rfl | rfl | rfl | rfl⟩ | ⟨⟨c', idx'⟩, hcz', l, hlc', rfl⟩
        · have := (bidTag_injective ((hkey1 ..).mp ha0a).1).1; omega
        · have := (bidTag_injective ((hkey1 ..).mp ha0a).1).1; omega
        · have := (bidTag_injective ((hkey1 ..).mp ha0a).1).1; omega
        · have := (bidTag_injective ((hkey1 ..).mp ha0a).1).1; omega
        · have hidx_eq := (bidTag_injective ((hkey1 ..).mp ha0a).1).2
          subst hidx_eq
          have hce : c' = l₀ :: ls := by
            have := (List.mem_zipIdx hcz').2.2
            simpa [hci, hcl] using this
          rw [hce] at hlc'
          have hl_var : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨l₀ :: ls, hcl ▸ hc, l.2, hlc'⟩
          have hb_in := hval_pol l.1 hl_var l.2
          rw [Clause.eval_eq_true_iff]
          refine ⟨l, hlc', ?_⟩
          by_contra hneq
          have hbf : (σ l.1 == l.2) = false := by
            cases h1 : σ l.1 <;> cases h2 : l.2 <;> simp_all
          rw [hbf] at hb_in
          exact hnsat ⟨_, har₁, _, hb_in, (hmatch ..).mpr ⟨rfl, rfl⟩⟩

/-! ### Polynomial-time computability of `satToSjfA` and `satToSjfB` -/

private theorem computableInPolyTime_tagBool :
    ComputableInPolyTime (fun p : ℕ × Bool => tagBool p.1 p.2)
      (encPair encNat encBool) encNat := by
  unfold tagBool
  have hpair : ComputableInPolyTime (NatCodec.nat.pair .nat) (encPair encNat encNat) encNat := by
    fun_prop
  have harg : ComputableInPolyTime (fun p : ℕ × Bool => (p.1, if p.2 then 1 else 0))
      (encPair encNat encBool) (encPair encNat encNat) := by
    refine (ComputableInPolyTime.fst encNat encBool).prod ?_
    have hb : ComputableInPolyTime (fun p : ℕ × Bool => p.2) (encPair encNat encBool) encBool :=
      ComputableInPolyTime.snd encNat encBool
    fun_prop
  exact hpair.comp harg

private theorem computableInPolyTime_bidTag (k : ℕ) :
    ComputableInPolyTime (bidTag k) encNat encNat := by
  unfold bidTag
  have hpair : ComputableInPolyTime (NatCodec.nat.pair .nat) (encPair encNat encNat) encNat := by
    fun_prop
  exact hpair.comp ((ComputableInPolyTime.const k).prod ComputableInPolyTime.id')

private theorem computableInPolyTime_fact1A {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => fact1A q p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encBool)) (encFact S.arity) := by
  classical
  refine ComputableInPolyTime.pi fun i => ?_
  unfold fact1A val1A
  by_cases hKA : q.atomA i ∈ key S q.atomA
  · by_cases hVB : q.atomA i ∈ vars q.atomB
    · simp only [hKA, hVB, ↓reduceIte]
      fun_prop
    · simp only [hKA, hVB, ↓reduceIte]
      fun_prop
  · by_cases hKB : q.atomA i ∈ key S q.atomB
    · simp only [hKA, hKB, ↓reduceIte]
      fun_prop
    · simp only [hKA, hKB, ↓reduceIte]
      exact computableInPolyTime_tagBool.comp
        (ComputableInPolyTime.snd encUnary (encPair encNat encBool))

private theorem computableInPolyTime_fact2A {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : ℕ × Bool => fact2A q p.1 p.2)
      (encPair encNat encBool) (encFact S.arity) := by
  classical
  refine ComputableInPolyTime.pi fun i => ?_
  unfold fact2A val2A
  by_cases hKA : q.atomB i ∈ key S q.atomA
  · simp only [hKA, ↓reduceIte]
    fun_prop
  · by_cases hKB : q.atomB i ∈ key S q.atomB
    · simp only [hKA, hKB, ↓reduceIte]
      fun_prop
    · simp only [hKA, hKB, ↓reduceIte]
      exact computableInPolyTime_tagBool

private theorem computableInPolyTime_satToSjfA {S : Schema} (q : Query S) :
    ComputableInPolyTime (satToSjfA q) encCNF (encSjfDB S.arity) := by
  have h1 := computableInPolyTime_fact1A q
  have h2 := computableInPolyTime_fact2A q
  let encCL := encList (encPair encNat encBool)
  let encCLIdx := encPair encCL encUnary
  let encLit := encPair encNat encBool
  have h1' : ComputableInPolyTime
      (fun p : (Clause ℕ × ℕ) × Literal ℕ => fact1A q p.1.2 p.2.1 (!p.2.2))
      (encPair encCLIdx encLit) (encFact S.arity) := by
    have hidx : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × Literal ℕ => p.1.2)
        (encPair encCLIdx encLit) encUnary :=
      (ComputableInPolyTime.snd encCL encUnary).comp (ComputableInPolyTime.fst encCLIdx encLit)
    have hv : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × Literal ℕ => p.2.1)
        (encPair encCLIdx encLit) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd encCLIdx encLit)
    have hb : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × Literal ℕ => !p.2.2)
        (encPair encCLIdx encLit) encBool := by
      have hb0 := (ComputableInPolyTime.snd encNat encBool).comp
        (ComputableInPolyTime.snd encCLIdx encLit)
      fun_prop
    exact h1.comp (hidx.prod (hv.prod hb))
  have hcl : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ => p.1.map fun l => fact1A q p.2 l.1 (!l.2))
      encCLIdx (encDB S.arity) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.fst encCL encUnary) h1'
  have hD₁ : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.zipIdx.flatMap fun p => p.1.map fun l => fact1A q p.2 l.1 (!l.2))
      encCNF (encDB S.arity) :=
    ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encCL).comp ComputableInPolyTime.id')
      (hcl.comp (ComputableInPolyTime.snd encCNF encCLIdx))
  have h2F : ComputableInPolyTime (fun v : ℕ => fact2A q v false) encNat (encFact S.arity) :=
    h2.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encBool) false))
  have h2T : ComputableInPolyTime (fun v : ℕ => fact2A q v true) encNat (encFact S.arity) :=
    h2.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encBool) true))
  have hD₂ : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.flatMap fun v => [fact2A q v false, fact2A q v true])
      encCNF (encDB S.arity) := by
    have hpair : ComputableInPolyTime
        (fun v : ℕ => [fact2A q v false, fact2A q v true]) encNat (encDB S.arity) := by
      fun_prop
    exact ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_vars
      (hpair.comp (ComputableInPolyTime.snd encCNF encNat))
  have hguard : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    fun_prop
  have hconst : ComputableInPolyTime
      (fun _ : CNF ℕ => ([(fun _ => 0 : Fact ℕ S.arity)], [(fun _ => 0 : Fact ℕ S.arity)]))
      encCNF (encSjfDB S.arity) := ComputableInPolyTime.const _
  have hboth := hD₁.prod hD₂
  unfold satToSjfA
  dsimp only
  fun_prop

private theorem computableInPolyTime_fact1B {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => fact1B q p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encNat) (encFact S.arity) := by
  classical
  refine ComputableInPolyTime.pi fun i => ?_
  unfold fact1B val1B
  by_cases hKA : q.atomA i ∈ key S q.atomA
  · by_cases hVB : q.atomA i ∈ vars q.atomB
    · by_cases hKB : q.atomA i ∈ key S q.atomB
      · simp only [hKA, hVB, hKB, not_true_eq_false, ↓reduceIte]; fun_prop
      · simp only [hKA, hVB, hKB, not_true_eq_false, ↓reduceIte]; fun_prop
    · simp only [hKA, hVB, not_false_eq_true, ↓reduceIte]; fun_prop
  · by_cases hKB : q.atomA i ∈ key S q.atomB
    · simp only [hKA, hKB, ↓reduceIte]; fun_prop
    · simp only [hKA, hKB, ↓reduceIte]; fun_prop

private theorem computableInPolyTime_fact2B {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : ℕ × Bool => fact2B q p.1 p.2)
      (encPair encNat encBool) (encFact S.arity) := by
  classical
  refine ComputableInPolyTime.pi fun i => ?_
  unfold fact2B val2B
  by_cases hKB : q.atomB i ∈ key S q.atomB
  · by_cases hKA : q.atomB i ∈ key S q.atomA
    · simp only [hKB, hKA, ↓reduceIte]; fun_prop
    · simp only [hKB, hKA, ↓reduceIte]; fun_prop
  · by_cases hKA : q.atomB i ∈ key S q.atomA
    · simp only [hKB, hKA, ↓reduceIte]; fun_prop
    · simp only [hKB, hKA, ↓reduceIte]; fun_prop

private theorem computableInPolyTime_satToSjfB {S : Schema} (q : Query S) :
    ComputableInPolyTime (satToSjfB q) encCNF (encSjfDB S.arity) := by
  have h1 := computableInPolyTime_fact1B q
  have h2 := computableInPolyTime_fact2B q
  have htag := computableInPolyTime_tagBool
  have hT : ComputableInPolyTime (fun v : ℕ => tagBool v true) encNat encNat :=
    htag.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const true))
  have hF : ComputableInPolyTime (fun v : ℕ => tagBool v false) encNat encNat :=
    htag.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false))
  have hcons_v : ComputableInPolyTime
      (fun v : ℕ =>
        [fact1B q (bidTag 0 v) false (tagBool v true),
         fact1B q (bidTag 0 v) false (tagBool v false),
         fact1B q (bidTag 1 v) true (tagBool v true),
         fact1B q (bidTag 1 v) true (tagBool v false)])
      encNat (encDB S.arity) := by
    have hb0 := (computableInPolyTime_bidTag 0).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    have hb1 := (computableInPolyTime_bidTag 1).prod
      (ComputableInPolyTime.const (encOut := encBool) true)
    have hf1 := h1.comp (hb0.prod hT)
    have hf2 := h1.comp (hb0.prod hF)
    have hf3 := h1.comp (hb1.prod hT)
    have hf4 := h1.comp (hb1.prod hF)
    fun_prop
  have hconsD₁ : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.flatMap fun v =>
        [fact1B q (bidTag 0 v) false (tagBool v true),
         fact1B q (bidTag 0 v) false (tagBool v false),
         fact1B q (bidTag 1 v) true (tagBool v true),
         fact1B q (bidTag 1 v) true (tagBool v false)])
      encCNF (encDB S.arity) :=
    ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_vars
      (hcons_v.comp (ComputableInPolyTime.snd encCNF encNat))
  let encCL := encList (encPair encNat encBool)
  let encCLIdx := encPair encCL encUnary
  let encLit := encPair encNat encBool
  have hcl_lit : ComputableInPolyTime
      (fun p : (Clause ℕ × ℕ) × Literal ℕ => fact1B q (bidTag 2 p.1.2) false (tagBool p.2.1 p.2.2))
      (encPair encCLIdx encLit) (encFact S.arity) := by
    have htag_l := htag.comp (ComputableInPolyTime.snd encCLIdx encLit)
    have hidx_bin : ComputableInPolyTime
        (fun p : (Clause ℕ × ℕ) × Literal ℕ => p.1.2)
        (encPair encCLIdx encLit) encNat := by
      have hidx_u := (ComputableInPolyTime.snd encCL encUnary).comp
        (ComputableInPolyTime.fst encCLIdx encLit)
      fun_prop
    have hbid := (computableInPolyTime_bidTag 2).comp hidx_bin
    exact h1.comp ((hbid.prod (ComputableInPolyTime.const (encOut := encBool) false)).prod htag_l)
  have hcl : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ => p.1.map fun l => fact1B q (bidTag 2 p.2) false (tagBool l.1 l.2))
      encCLIdx (encDB S.arity) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.fst encCL encUnary) hcl_lit
  have hclD₁ : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.zipIdx.flatMap fun p =>
        p.1.map fun l => fact1B q (bidTag 2 p.2) false (tagBool l.1 l.2))
      encCNF (encDB S.arity) :=
    ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encCL).comp ComputableInPolyTime.id')
      (hcl.comp (ComputableInPolyTime.snd encCNF encCLIdx))
  have hD₁ := (ComputableInPolyTime.listAppend (encFact S.arity)).comp (hconsD₁.prod hclD₁)
  have hD₂_v : ComputableInPolyTime
      (fun v : ℕ =>
        [fact2B q (tagBool v true) false, fact2B q (tagBool v true) true,
         fact2B q (tagBool v false) false, fact2B q (tagBool v false) true])
      encNat (encDB S.arity) := by
    have hf1 := h2.comp (hT.prod (ComputableInPolyTime.const (encOut := encBool) false))
    have hf2 := h2.comp (hT.prod (ComputableInPolyTime.const (encOut := encBool) true))
    have hf3 := h2.comp (hF.prod (ComputableInPolyTime.const (encOut := encBool) false))
    have hf4 := h2.comp (hF.prod (ComputableInPolyTime.const (encOut := encBool) true))
    fun_prop
  have hD₂ : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.flatMap fun v =>
        [fact2B q (tagBool v true) false, fact2B q (tagBool v true) true,
         fact2B q (tagBool v false) false, fact2B q (tagBool v false) true])
      encCNF (encDB S.arity) :=
    ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_vars
      (hD₂_v.comp (ComputableInPolyTime.snd encCNF encNat))
  have hguard : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    fun_prop
  have hconst : ComputableInPolyTime
      (fun _ : CNF ℕ => ([(fun _ => 0 : Fact ℕ S.arity)], [(fun _ => 0 : Fact ℕ S.arity)]))
      encCNF (encSjfDB S.arity) := ComputableInPolyTime.const _
  have hboth := hD₁.prod hD₂
  unfold satToSjfB
  dsimp only
  fun_prop

/-! ### Theorem 4.2 (`thm-sjf-to-sj`) -/

private theorem sat_reducible_compl_sjfCertain_of_left {S : Schema} {q : Query S}
    (h1a : ¬(vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA))
    (h1b : ¬(vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB))
    (h1d : ¬(key S q.atomB ⊆ key S q.atomA))
    (h2L : ¬(key S q.atomA ⊆ vars q.atomB)) :
    PolyTimeReducible encCNF (encSjfDB S.arity) SAT (SjfCertainLang q)ᶜ := by
  have hx₀ : ∃ x₀ ∈ key S q.atomA, x₀ ∉ vars q.atomB := Finset.not_subset.mp h2L
  have hy₀ : ∃ y₀ ∈ key S q.atomB, y₀ ∉ key S q.atomA := Finset.not_subset.mp h1d
  have hvA : ∃ vA ∈ vars q.atomA ∩ vars q.atomB, vA ∉ key S q.atomB := Finset.not_subset.mp h1b
  have hvB : ∃ vB ∈ vars q.atomA ∩ vars q.atomB, vB ∉ key S q.atomA := Finset.not_subset.mp h1a
  by_cases hsub : vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA ∪ key S q.atomB
  · exact ⟨satToSjfB q, computableInPolyTime_satToSjfB q, satToSjfB_correct hx₀ hvA hvB hsub⟩
  · have hw : ∃ w ∈ vars q.atomA ∩ vars q.atomB, w ∉ key S q.atomA ∧ w ∉ key S q.atomB := by
      rcases Finset.not_subset.mp hsub with ⟨w, hwAB, hwn⟩
      exact ⟨w, hwAB, fun h => hwn (Finset.mem_union_left _ h),
        fun h => hwn (Finset.mem_union_right _ h)⟩
    exact ⟨satToSjfA q, computableInPolyTime_satToSjfA q, satToSjfA_correct hx₀ hy₀ hw⟩

private theorem sjfCertain_swap_reducible {S : Schema} (q : Query S) :
    PolyTimeReducible (encSjfDB S.arity) (encSjfDB S.arity)
      (SjfCertainLang q.swap) (SjfCertainLang q) := by
  refine ⟨fun p => (p.2, p.1), by fun_prop, fun ⟨L₁, L₂⟩ => ?_⟩
  simp only [mem_sjfCertainLang_iff, sjfCertain_iff]
  constructor
  · intro h r₁ r₂ hr₁ hr₂
    rcases h r₂ r₁ hr₂ hr₁ with ⟨b, hb, a, ha, μ, hμB, hμA⟩
    exact ⟨a, ha, b, hb, μ, hμA, hμB⟩
  · intro h r₂ r₁ hr₂ hr₁
    rcases h r₁ r₂ hr₁ hr₂ with ⟨a, ha, b, hb, μ, hμA, hμB⟩
    exact ⟨b, hb, a, ha, μ, hμB, hμA⟩

/-- `Theorem 4.2` (`thm-sjf-to-sj`, `main.tex:477-488`): if `q = AB` is non-redundant and
satisfies both conditions (1) and (2), then `CertainLang q` is `coNP`-complete. -/
theorem thm_sjf_to_sj {S : Schema} {q : Query S} (hnr : NonRedundant q)
    (h1a : ¬(vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA))
    (h1b : ¬(vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB))
    (h1c : ¬(key S q.atomA ⊆ key S q.atomB))
    (h1d : ¬(key S q.atomB ⊆ key S q.atomA))
    (h2 : ¬(key S q.atomA ⊆ vars q.atomB) ∨ ¬(key S q.atomB ⊆ vars q.atomA)) :
    coNPComplete (encDB S.arity) (CertainLang q) := by
  have hsat_sjf : PolyTimeReducible encCNF (encSjfDB S.arity) SAT (SjfCertainLang q)ᶜ := by
    rcases h2 with h2L | h2R
    · exact sat_reducible_compl_sjfCertain_of_left h1a h1b h1d h2L
    · have hswap := sat_reducible_compl_sjfCertain_of_left (q := q.swap)
        (by simpa [Finset.inter_comm] using h1b)
        (by simpa [Finset.inter_comm] using h1a)
        (by simpa using h1c)
        (by simpa using h2R)
      exact hswap.trans (sjfCertain_swap_reducible q).compl
  have hunsat : PolyTimeReducible encCNF (encDB S.arity) UNSAT (CertainLang q) := by
    have h1 : PolyTimeReducible encCNF (encSjfDB S.arity) UNSAT (SjfCertainLang q) := by
      simpa [CookLevin.UNSAT_coNPComplete, compl_SAT, compl_compl] using hsat_sjf.compl
    exact h1.trans (prop_sjf_to_sj hnr)
  refine ⟨certain_mem_coNP q, fun {α} enc A hA => ?_⟩
  exact (CookLevin.UNSAT_coNPComplete.2 enc A hA).trans hunsat

end Papers.arxiv_2309_12059
