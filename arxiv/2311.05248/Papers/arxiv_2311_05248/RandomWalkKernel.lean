module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2311_05248.RandomWalk
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Reachability

/-!
# Markov Kernel of Definition 6 (`main.tex:350-388`)

This module formalizes the discrete-time Markov kernel `randomWalkKernel` of Definition 6
(`main.tex:350-388`) on `CutWalkPoint D X` using `PMF` and
`ProbabilityTheory.Kernel.ofPMF`, together with support, pure-step, and n-step transition helpers
used to refute Proposition 6 in
`Papers.arxiv_2311_05248.IrreducibilityDisproof`.

## Main declarations

- `Papers.arxiv_2311_05248.cutWalkPointMeasurableSpace`,
  `Papers.arxiv_2311_05248.cutWalkPointMeasurableSingletonClass`,
  `Papers.arxiv_2311_05248.cutWalkPointCountable`: scoped measurable and countable instances on
  `CutWalkPoint D X`.
- `Papers.arxiv_2311_05248.WalkParams`, `Papers.arxiv_2311_05248.defaultWalkParams`:
  transition probabilities `q₀, ..., q₅ ∈ (0, 1)` and explicit non-vacuity witness.
- `Papers.arxiv_2311_05248.MergePreservesOrder`, `Papers.arxiv_2311_05248.SplitPreservesOrder`:
  untouched-module relative order preservation predicates for Steps 2(a)–(b).
- `Papers.arxiv_2311_05248.step1PMF`, `Papers.arxiv_2311_05248.step2aPMF`,
  `Papers.arxiv_2311_05248.step2bPMF`, `Papers.arxiv_2311_05248.randomWalkPMF`,
  `Papers.arxiv_2311_05248.randomWalkKernel`: Definition 6 Markov kernel.
- `Papers.arxiv_2311_05248.pos_randomWalkKernel_of_split`,
  `Papers.arxiv_2311_05248.randomWalkKernel_pow_of_pure`: positivity of valid Step 2(b)
  transitions and exact absorbing behavior at pure states.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Definition 6 (`main.tex:350-388`): `step1PMF`,
    `MergePreservesOrder`, `step2aMoves`, `step2aPMF`, `validSplitBlocks`, `SplitPreservesOrder`,
    `step2bPMF`, `randomWalkPMF`, `randomWalkKernel`.

## Formalization notes

See `Papers/arxiv_2311_05248/RandomWalkStep1.lean`, `RandomWalkMerge.lean`, and `RandomWalk.lean`
for boundary repairs on Steps 1(a)(ii), 2(a), and 2(b), and
`Papers/arxiv_2311_05248/IrreducibilityDisproof.lean` for the formal disproofs of
Proposition 6 (`main.tex:403-405`).
-/

public section

namespace Papers.arxiv_2311_05248

section CutWalkPointMeasurability

/-- Discrete measurable space on `CutWalkPoint D X`, scoped to `Papers.arxiv_2311_05248` to
avoid global instance pollution. -/
scoped instance cutWalkPointMeasurableSpace
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (X : Finset V) :
    MeasurableSpace (CutWalkPoint D X) := ⊤

/-- Singleton measurability on `CutWalkPoint D X`, scoped to `Papers.arxiv_2311_05248`. -/
scoped instance cutWalkPointMeasurableSingletonClass
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (X : Finset V) :
    MeasurableSingletonClass (CutWalkPoint D X) := ⟨fun _ ↦ trivial⟩

private noncomputable def encodeWalkPoint {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    Finset (Finset V) × Finset (Finset V × Finset V) × List (Finset V) ×
      (V → Option (Finset ℕ × Finset (ℕ × ℕ) × ℕ)) := by
  classical
  exact
    (s.partition.parts,
     Finset.univ.filter fun e : Finset V × Finset V ↦
       ∃ A B : s.partition.parts, A.1 = e.1 ∧ B.1 = e.2 ∧ s.dirGraph.Adj A B,
     List.ofFn fun i : Fin (Fintype.card s.partition.parts) ↦ (s.ordering i).1,
     fun θ ↦
       if h : θ ∉ X ∧ 0 < (moduleSetOfParam D X s.partition θ).card then
         let _ : NeZero (moduleSetOfParam D X s.partition θ).card := ⟨Nat.ne_of_gt h.2⟩
         some
           ((s.decisionSet θ h.1).updateVerts.image Fin.val,
            (Finset.univ.filter fun p : Fin (moduleSetOfParam D X s.partition θ).card ×
              Fin (moduleSetOfParam D X s.partition θ).card ↦
              (s.decisionSet θ h.1).graph.Adj p.1 p.2).image (fun p ↦ (p.1.1, p.2.1)),
            (s.decisionSet θ h.1).keepIdx.1)
       else none)

private lemma encodeWalkPoint_injective {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} :
    Function.Injective (encodeWalkPoint (D := D) (X := X)) := by
  classical
  rintro ⟨P₁, G₁, hG₁, S₁, hS₁, 𝒟₁⟩ ⟨P₂, G₂, hG₂, S₂, hS₂, 𝒟₂⟩ heq
  have hp_parts : P₁.parts = P₂.parts := (congrArg Prod.fst heq)
  have hp : P₁ = P₂ := Finpartition.ext hp_parts
  subst hp
  have h1 := congrArg (fun x ↦ x.2.1) heq
  have h2 := congrArg (fun x ↦ x.2.2.1) heq
  have h3 := congrArg (fun x ↦ x.2.2.2) heq
  dsimp only [encodeWalkPoint] at h1 h2 h3
  have hG : G₁ = G₂ := by
    ext A B
    have hmem : ((A.1, B.1) ∈ Finset.univ.filter fun e : Finset V × Finset V ↦
        ∃ A' B' : P₁.parts, A'.1 = e.1 ∧ B'.1 = e.2 ∧ G₁.Adj A' B') ↔
        ((A.1, B.1) ∈ Finset.univ.filter fun e : Finset V × Finset V ↦
        ∃ A' B' : P₁.parts, A'.1 = e.1 ∧ B'.1 = e.2 ∧ G₂.Adj A' B') := by
      rw [h1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    constructor
    · intro hAB
      obtain ⟨A', B', hA', hB', hG'⟩ := hmem.mp ⟨A, B, rfl, rfl, hAB⟩
      rwa [Subtype.ext hA', Subtype.ext hB'] at hG'
    · intro hAB
      obtain ⟨A', B', hA', hB', hG'⟩ := hmem.mpr ⟨A, B, rfl, rfl, hAB⟩
      rwa [Subtype.ext hA', Subtype.ext hB'] at hG'
  have hS : S₁ = S₂ := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hi := congrArg (fun l ↦ l[i.1]?) h2
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
    exact hi
  have h𝒟 : 𝒟₁ = 𝒟₂ := by
    funext θ hθX hne
    have hpos : 0 < (moduleSetOfParam D X P₁ θ).card := Nat.pos_of_ne_zero hne.out
    have hθ := congrFun h3 θ
    rw [dite_eq_left ⟨hθX, hpos⟩, dite_eq_left ⟨hθX, hpos⟩] at hθ
    injection hθ with hθ'
    have h1' : (𝒟₁ θ hθX).updateVerts.image Fin.val =
        (𝒟₂ θ hθX).updateVerts.image Fin.val := congrArg Prod.fst hθ'
    have h2' : (Finset.univ.filter fun p : Fin _ × Fin _ ↦
        (𝒟₁ θ hθX).graph.Adj p.1 p.2).image (fun p ↦ (p.1.1, p.2.1)) =
        (Finset.univ.filter fun p : Fin _ × Fin _ ↦
          (𝒟₂ θ hθX).graph.Adj p.1 p.2).image (fun p ↦ (p.1.1, p.2.1)) :=
      congrArg (fun x ↦ x.2.1) hθ'
    have h3' : (𝒟₁ θ hθX).keepIdx.1 = (𝒟₂ θ hθX).keepIdx.1 :=
      congrArg (fun x ↦ x.2.2) hθ'
    apply ParamDecision.ext
    · ext a b
      have hab : (a.1, b.1) ∈ (Finset.univ.filter fun p : Fin _ × Fin _ ↦
          (𝒟₁ θ hθX).graph.Adj p.1 p.2).image (fun p ↦ (p.1.1, p.2.1)) ↔
          (a.1, b.1) ∈ (Finset.univ.filter fun p : Fin _ × Fin _ ↦
          (𝒟₂ θ hθX).graph.Adj p.1 p.2).image (fun p ↦ (p.1.1, p.2.1)) := by
        rw [h2']
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hab
      constructor
      · intro hA
        obtain ⟨⟨p₁, p₂⟩, hpA, hp1, hp2⟩ := hab.mp ⟨(a, b), hA, rfl, rfl⟩
        rwa [Fin.ext hp1, Fin.ext hp2] at hpA
      · intro hA
        obtain ⟨⟨p₁, p₂⟩, hpA, hp1, hp2⟩ := hab.mpr ⟨(a, b), hA, rfl, rfl⟩
        rwa [Fin.ext hp1, Fin.ext hp2] at hpA
    · ext a
      have ha : a.1 ∈ (𝒟₁ θ hθX).updateVerts.image Fin.val ↔
          a.1 ∈ (𝒟₂ θ hθX).updateVerts.image Fin.val := by
        rw [h1']
      simp only [Finset.mem_image] at ha
      constructor
      · intro ha1
        obtain ⟨b, hb, hba⟩ := ha.mp ⟨a, ha1, rfl⟩
        exact (Fin.ext hba) ▸ hb
      · intro ha2
        obtain ⟨b, hb, hba⟩ := ha.mpr ⟨a, ha2, rfl⟩
        exact (Fin.ext hba) ▸ hb
    · exact Fin.ext h3'
  subst hG; subst hS; subst h𝒟; rfl

/-- Countability of `CutWalkPoint D X` for finite vertex types, scoped to
`Papers.arxiv_2311_05248`. -/
noncomputable scoped instance cutWalkPointCountable
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (X : Finset V) :
    Countable (CutWalkPoint D X) :=
  let _ : Finite V := inferInstance
  let _ : Countable V := inferInstance
  encodeWalkPoint_injective.countable

end CutWalkPointMeasurability

section RandomWalkKernel

open scoped Papers.arxiv_2311_05248

/-- Step-selection probabilities `q₀, ..., q₅ ∈ (0, 1)` for Definition 6 (`main.tex:354-390`). -/
structure WalkParams where
  /-- Probability `q₀` of choosing a Step 1 decision perturbation. -/
  q0 : NNReal
  hq0 : 0 < q0 ∧ q0 < 1
  /-- Probability `q₁` within Step 1 of perturbing `D_θ` rather than `x_θ`. -/
  q1 : NNReal
  hq1 : 0 < q1 ∧ q1 < 1
  /-- Probability `q₂` within Step 1(a) of modifying a `C_θ`-incident edge. -/
  q2 : NNReal
  hq2 : 0 < q2 ∧ q2 < 1
  /-- Probability `q₃` within Step 1(a)(i) of moving `v_j ∈ C_θ` to `T_θ`. -/
  q3 : NNReal
  hq3 : 0 < q3 ∧ q3 < 1
  /-- Probability `q₄` within Step 2 of merging an edge in `G_M` rather than splitting. -/
  q4 : NNReal
  hq4 : 0 < q4 ∧ q4 < 1
  /-- Probability `q₅` within Step 2(b)(1) of placing both split modules in `T_θ'`. -/
  q5 : NNReal
  hq5 : 0 < q5 ∧ q5 < 1

/-- Explicit non-vacuous `WalkParams` witness with all step probabilities equal to `1 / 2`. -/
noncomputable def defaultWalkParams : WalkParams where
  q0 := 1 / 2
  hq0 := ⟨by norm_num, by norm_num⟩
  q1 := 1 / 2
  hq1 := ⟨by norm_num, by norm_num⟩
  q2 := 1 / 2
  hq2 := ⟨by norm_num, by norm_num⟩
  q3 := 1 / 2
  hq3 := ⟨by norm_num, by norm_num⟩
  q4 := 1 / 2
  hq4 := ⟨by norm_num, by norm_num⟩
  q5 := 1 / 2
  hq5 := ⟨by norm_num, by norm_num⟩

instance : Nonempty WalkParams := ⟨defaultWalkParams⟩

/-- Bernoulli `PMF` on `Bool` with success probability `q ∈ (0, 1)`. -/
noncomputable def bernoulliPMF (q : NNReal) (hq : 0 < q ∧ q < 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then (q : ENNReal) else ((1 - q : NNReal) : ENNReal))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add,
        add_tsub_cancel_of_le hq.2.le, ENNReal.coe_one])

private lemma mem_support_bernoulliPMF (q : NNReal) (hq : 0 < q ∧ q < 1) (b : Bool) :
    b ∈ (bernoulliPMF q hq).support := by
  rw [bernoulliPMF, PMF.mem_support_ofFintype_iff]
  cases b
  · simpa using ENNReal.coe_ne_zero.mpr (tsub_pos_iff_lt.mpr hq.2).ne'
  · simpa using ENNReal.coe_ne_zero.mpr hq.1.ne'

private noncomputable def bernoulliFamilyPMF {V : Type*} [Fintype V] [DecidableEq V]
    (q : NNReal) (hq : 0 < q ∧ q < 1) : PMF (V → Bool) :=
  PMF.ofFintype
    (fun b : V → Bool ↦ ∏ v : V, if b v then (q : ENNReal) else ((1 - q : NNReal) : ENNReal))
    (by
      rw [← Fintype.prod_sum (fun (_ : V) (c : Bool) ↦
        if c then (q : ENNReal) else ((1 - q : NNReal) : ENNReal))]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add,
        add_tsub_cancel_of_le hq.2.le, ENNReal.coe_one])

private lemma mem_support_bernoulliFamilyPMF {V : Type*} [Fintype V] [DecidableEq V]
    (q : NNReal) (hq : 0 < q ∧ q < 1) (b : V → Bool) :
    b ∈ (bernoulliFamilyPMF (V := V) q hq).support := by
  rw [bernoulliFamilyPMF, PMF.mem_support_ofFintype_iff, Finset.prod_ne_zero_iff]
  intro v _
  cases b v
  · simpa using ENNReal.coe_ne_zero.mpr (tsub_pos_iff_lt.mpr hq.2).ne'
  · simpa using ENNReal.coe_ne_zero.mpr hq.1.ne'

/-- Uniform distribution over a finite set `s`, defaulting to `PMF.pure fallback` when empty. -/
noncomputable def uniformFinsetPick {α : Type*} (s : Finset α) (fallback : α) : PMF α := by
  classical
  exact if hs : s.Nonempty then
    PMF.ofFinset (fun x ↦ if x ∈ s then (s.card : ENNReal)⁻¹ else 0) s
      (by
        have hsum : (∑ x ∈ s, if x ∈ s then (s.card : ENNReal)⁻¹ else 0) =
            ∑ _x ∈ s, (s.card : ENNReal)⁻¹ :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        rw [hsum, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top s.card))
      (fun a ha ↦ by simp [ha])
  else PMF.pure fallback

theorem uniformFinsetPick_of_empty {α : Type*} (fallback : α) :
    uniformFinsetPick (∅ : Finset α) fallback = PMF.pure fallback := by
  classical
  dsimp only [uniformFinsetPick]
  simp only [Finset.not_nonempty_empty, ↓reduceDIte]

theorem mem_support_uniformFinsetPick_of_mem {α : Type*} {s : Finset α} {fallback a : α}
    (ha : a ∈ s) : a ∈ (uniformFinsetPick s fallback).support := by
  classical
  have hs : s.Nonempty := ⟨a, ha⟩
  dsimp only [uniformFinsetPick]
  rw [dite_eq_left hs, PMF.mem_support_ofFinset_iff]
  refine ⟨ha, ?_⟩
  simp only [ha, ↓reduceIte]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top s.card)

theorem mem_support_uniformFinsetPick_imp {α : Type*} {s : Finset α} {fallback a : α}
    (ha : a ∈ (uniformFinsetPick s fallback).support) :
    (s.Nonempty ∧ a ∈ s) ∨ (s = ∅ ∧ a = fallback) := by
  classical
  dsimp only [uniformFinsetPick] at ha
  by_cases hs : s.Nonempty
  · rw [dite_eq_left hs, PMF.mem_support_ofFinset_iff] at ha
    exact Or.inl ⟨hs, ha.1⟩
  · rw [dite_eq_right hs, PMF.mem_support_pure_iff] at ha
    exact Or.inr ⟨Finset.not_nonempty_iff_eq_empty.mp hs, ha⟩

private noncomputable def step1ThetaPMF {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X)
    (θ : V) (hθ : θ ∈ sharedParams D X s.partition) : PMF (CutWalkPoint D X) := by
  classical
  have hθX : θ ∉ X := (mem_sharedParams_iff.mp hθ).1
  let _ : NeZero (moduleSetOfParam D X s.partition θ).card :=
    ⟨by have h2 := (mem_sharedParams_iff.mp hθ).2; omega⟩
  let d := s.decisionSet θ hθX
  let m := (moduleSetOfParam D X s.partition θ).card
  let targets1a1a : Finset (CutWalkPoint D X) :=
    ((Finset.univ : Finset (Fin m)).filter (· ∈ d.condVerts)).attach.image fun j ↦
      s.updateDecision θ fun [NeZero _] ↦ step1a1MoveToT d (Finset.mem_filter.mp j.2).2
  let targets1a1b : Finset (CutWalkPoint D X) :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      fun e ↦ e.1 ∈ d.condVerts ∧ e.2 ∈ d.updateVerts ∧ e.2 < e.1).attach.image fun e ↦
      have he := Finset.mem_filter.mp e.2
      s.updateDecision θ fun [NeZero _] ↦ step1a1Rewire d he.2.1 he.2.2.1 he.2.2.2
  let targets1a2 : Finset (CutWalkPoint D X) :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun e ↦
      e.1 ∈ d.updateVerts ∧ (∀ w, ¬ d.graph.Adj e.1 w) ∧
        e.1 ≠ 0 ∧ e.1 ≠ d.keepIdx ∧ e.2 ∈ d.updateVerts ∧ e.2 < e.1).attach.image fun e ↦
      have he := Finset.mem_filter.mp e.2
      s.updateDecision θ fun [NeZero _] ↦
        step1a2MoveToC d he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2
  let targets1b : Finset (CutWalkPoint D X) :=
    ((Finset.univ : Finset (Fin m)).filter (· ∈ d.updateVerts)).attach.image fun k ↦
      s.updateDecision θ fun [NeZero _] ↦ step1bChangeKeepIdx d (Finset.mem_filter.mp k.2).2
  exact (bernoulliPMF p.q1 p.hq1).bind fun doD ↦
    if doD then
      (bernoulliPMF p.q2 p.hq2).bind fun doC ↦
        if doC then
          (bernoulliPMF p.q3 p.hq3).bind fun doMoveT ↦
            if doMoveT then uniformFinsetPick targets1a1a s
            else uniformFinsetPick targets1a1b s
        else uniformFinsetPick targets1a2 s
    else uniformFinsetPick targets1b s

/-- Step 1 transition kernel (`main.tex:354-366`): uniformly samples a shared parameter
`θ ∈ \underline{\Theta}` and perturbs `(D_θ, x_θ)` (returning `PMF.pure s` when
`sharedParams = ∅`). -/
noncomputable def step1PMF {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X) :
    PMF (CutWalkPoint D X) := by
  classical
  exact if hs : (sharedParams D X s.partition).Nonempty then
    let θ₀ : {θ : V // θ ∈ sharedParams D X s.partition} := ⟨hs.choose, hs.choose_spec⟩
    (uniformFinsetPick (sharedParams D X s.partition).attach θ₀).bind fun θ ↦
      step1ThetaPMF D X p s θ.1 θ.2
  else PMF.pure s

/-- If `sharedParams D X s.partition = ∅`, then `step1PMF D X p s = PMF.pure s`. -/
theorem step1PMF_eq_pure_of_sharedParams_empty {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (p : WalkParams) {s : CutWalkPoint D X}
    (h : sharedParams D X s.partition = ∅) :
    step1PMF D X p s = PMF.pure s := by
  classical
  dsimp only [step1PMF]
  exact dite_eq_right
    (t := fun hs : (sharedParams D X s.partition).Nonempty ↦
      (uniformFinsetPick (sharedParams D X s.partition).attach
        ⟨hs.choose, hs.choose_spec⟩).bind fun θ ↦ step1ThetaPMF D X p s θ.1 θ.2)
    (Finset.not_nonempty_iff_eq_empty.mpr h)

/-- Order-preservation predicate for Step 2(a) (`main.tex:369`): `S'` preserves the relative
order of `s.ordering` on all untouched modules (`C, D ∉ {A, B}`). -/
def MergePreservesOrder {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {X : Finset V}
    (s : CutWalkPoint D X) {A B : s.partition.parts} (hne : A ≠ B)
    (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
      (mergePartition s.partition hne).parts) : Prop :=
  ∀ C D : s.partition.parts, C ≠ A → C ≠ B → D ≠ A → D ≠ B →
    s.ordering.symm C < s.ordering.symm D →
    S'.symm (mergeMap s.partition hne C) < S'.symm (mergeMap s.partition hne D)

/-- Unfolding lemma for `MergePreservesOrder`. -/
theorem mergePreservesOrder_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {X : Finset V} (s : CutWalkPoint D X) {A B : s.partition.parts} (hne : A ≠ B)
    (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
      (mergePartition s.partition hne).parts) :
    MergePreservesOrder s hne S' ↔
      ∀ C D : s.partition.parts, C ≠ A → C ≠ B → D ≠ A → D ≠ B →
        s.ordering.symm C < s.ordering.symm D →
        S'.symm (mergeMap s.partition hne C) < S'.symm (mergeMap s.partition hne D) := by rfl

/-- Order-preservation predicate for Step 2(b) (`main.tex:376-377`): `S'` preserves the
relative order of `s.ordering` on all untouched modules (`U, W ∉ {K₁, K₂}`). -/
def SplitPreservesOrder {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {X : Finset V}
    (s : CutWalkPoint D X) (K : s.partition.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂)
    (hunion : K₁ ∪ K₂ = K.1)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) : Prop :=
  ∀ U W : (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts,
    U ≠ splitBlockLeft s.partition K hK₁ hK₂ hdisj hunion →
    U ≠ splitBlockRight s.partition K hK₁ hK₂ hdisj hunion →
    W ≠ splitBlockLeft s.partition K hK₁ hK₂ hdisj hunion →
    W ≠ splitBlockRight s.partition K hK₁ hK₂ hdisj hunion →
    s.ordering.symm (splitMap s.partition K hK₁ hK₂ hdisj hunion U) <
      s.ordering.symm (splitMap s.partition K hK₁ hK₂ hdisj hunion W) →
    S'.symm U < S'.symm W

/-- Unfolding lemma for `SplitPreservesOrder`. -/
theorem splitPreservesOrder_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {X : Finset V} (s : CutWalkPoint D X) (K : s.partition.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂)
    (hunion : K₁ ∪ K₂ = K.1)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) :
    SplitPreservesOrder s K hK₁ hK₂ hdisj hunion S' ↔
      ∀ U W : (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts,
        U ≠ splitBlockLeft s.partition K hK₁ hK₂ hdisj hunion →
        U ≠ splitBlockRight s.partition K hK₁ hK₂ hdisj hunion →
        W ≠ splitBlockLeft s.partition K hK₁ hK₂ hdisj hunion →
        W ≠ splitBlockRight s.partition K hK₁ hK₂ hdisj hunion →
        s.ordering.symm (splitMap s.partition K hK₁ hK₂ hdisj hunion U) <
          s.ordering.symm (splitMap s.partition K hK₁ hK₂ hdisj hunion W) →
        S'.symm U < S'.symm W := by rfl

/-- Finite set of candidate Step 2(a) merge walk points from `s` (`main.tex:369-375`). -/
noncomputable def step2aMoves {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) : Finset (CutWalkPoint D X) := by
  classical
  exact Finset.univ.biUnion fun e : s.partition.parts × s.partition.parts ↦
    if h : e.1 ≠ e.2 ∧ s.dirGraph.Adj e.1 e.2 then
      if hacyc : (contractDigraph s.dirGraph h.1).IsAcyclic then
        let P' := mergePartition s.partition h.1
        Finset.univ.biUnion fun f : Fin (Fintype.card P'.parts) → P'.parts ↦
          if hf : Function.Bijective f then
            let S' := Equiv.ofBijective f hf
            if hS' : (contractDigraph s.dirGraph h.1).IsTopologicalOrdering S' ∧
                MergePreservesOrder s h.1 S' then
              Finset.univ.image fun keepFirst : V → Bool ↦
                mergeCutWalkPoint s h.1 hacyc S' hS'.1 keepFirst
            else ∅
          else ∅
      else ∅
    else ∅

/-- If `s'` is a candidate Step 2(a) move, it arises by contracting an edge of `s.dirGraph`. -/
theorem mem_step2aMoves_imp {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s s' : CutWalkPoint D X} (hs' : s' ∈ step2aMoves s) :
    ∃ (A B : s.partition.parts) (hne : A ≠ B) (hacyc : (contractDigraph s.dirGraph hne).IsAcyclic)
      (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
        (mergePartition s.partition hne).parts)
      (hS' : (contractDigraph s.dirGraph hne).IsTopologicalOrdering S')
      (keepFirst : V → Bool),
      s.dirGraph.Adj A B ∧ MergePreservesOrder s hne S' ∧
        s' = mergeCutWalkPoint s hne hacyc S' hS' keepFirst := by
  classical
  dsimp only [step2aMoves] at hs'
  rw [Finset.mem_biUnion] at hs'
  obtain ⟨⟨A, B⟩, -, hAB⟩ := hs'
  by_cases h : A ≠ B ∧ s.dirGraph.Adj A B
  · rw [dite_eq_left h] at hAB
    by_cases hacyc : (contractDigraph s.dirGraph h.1).IsAcyclic
    · rw [dite_eq_left hacyc, Finset.mem_biUnion] at hAB
      obtain ⟨f, -, hf_mem⟩ := hAB
      by_cases hf : Function.Bijective f
      · rw [dite_eq_left hf] at hf_mem
        by_cases hS' :
            (contractDigraph s.dirGraph h.1).IsTopologicalOrdering (Equiv.ofBijective f hf) ∧
              MergePreservesOrder s h.1 (Equiv.ofBijective f hf)
        · rw [dite_eq_left hS', Finset.mem_image] at hf_mem
          obtain ⟨keepFirst, -, rfl⟩ := hf_mem
          exact ⟨A, B, h.1, hacyc, Equiv.ofBijective f hf, hS'.1, keepFirst, h.2, hS'.2, rfl⟩
        · rw [dite_eq_right hS'] at hf_mem; exact absurd hf_mem (Finset.notMem_empty _)
      · rw [dite_eq_right hf] at hf_mem; exact absurd hf_mem (Finset.notMem_empty _)
    · rw [dite_eq_right hacyc] at hAB; exact absurd hAB (Finset.notMem_empty _)
  · rw [dite_eq_right h] at hAB; exact absurd hAB (Finset.notMem_empty _)

/-- If `s.dirGraph` has no edges, then `step2aMoves s = ∅`. -/
theorem step2aMoves_eq_empty_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s : CutWalkPoint D X}
    (hnot : ∀ A B : s.partition.parts, ¬ s.dirGraph.Adj A B) :
    step2aMoves s = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s' hs'
  obtain ⟨A, B, -, -, -, -, -, hadj, -, -⟩ := mem_step2aMoves_imp hs'
  exact hnot A B hadj

/-- Step 2(a) transition kernel (`main.tex:369-375`). -/
noncomputable def step2aPMF {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) : PMF (CutWalkPoint D X) :=
  uniformFinsetPick (step2aMoves s) s

/-- Unfolding lemma for `step2aPMF`. -/
theorem step2aPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    step2aPMF s = uniformFinsetPick (step2aMoves s) s := by rfl

/-- If `s.dirGraph` has no edges, then `step2aPMF s = PMF.pure s`. -/
theorem step2aPMF_eq_pure_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s : CutWalkPoint D X}
    (hnot : ∀ A B : s.partition.parts, ¬ s.dirGraph.Adj A B) :
    step2aPMF s = PMF.pure s := by
  dsimp only [step2aPMF]
  rw [step2aMoves_eq_empty_of_not_adj hnot, uniformFinsetPick_of_empty]

/-- Candidate nontrivial block bipartitions `(K, K₁)` for Step 2(b) (`main.tex:376`). -/
noncomputable def validSplitBlocks {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    Finset (s.partition.parts × Finset V) := by
  classical
  exact Finset.univ.biUnion fun K : s.partition.parts ↦
    (K.1.powerset.filter fun K₁ ↦ K₁.Nonempty ∧ (K.1 \ K₁).Nonempty).image fun K₁ ↦ (K, K₁)

/-- Membership characterization for `validSplitBlocks`. -/
theorem mem_validSplitBlocks_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s : CutWalkPoint D X} {x : s.partition.parts × Finset V} :
    x ∈ validSplitBlocks s ↔ x.2 ⊆ x.1.1 ∧ x.2.Nonempty ∧ (x.1.1 \ x.2).Nonempty := by
  classical
  dsimp only [validSplitBlocks]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨K, K₁, ⟨hsub, h1, h2⟩, rfl⟩
    exact ⟨hsub, h1, h2⟩
  · intro ⟨hsub, h1, h2⟩
    exact ⟨x.1, x.2, ⟨hsub, h1, h2⟩, Prod.ext rfl rfl⟩

/-- If every block of `s.partition` has cardinality `≤ 1`, then `validSplitBlocks s = ∅`. -/
theorem validSplitBlocks_eq_empty_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s : CutWalkPoint D X}
    (hle : ∀ K : s.partition.parts, K.1.card ≤ 1) :
    validSplitBlocks s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨K, K₁⟩ hx
  rw [mem_validSplitBlocks_iff] at hx
  have hunion : K₁ ∪ (K.1 \ K₁) = K.1 := Finset.union_sdiff_of_subset hx.1
  have hcard : K₁.card + (K.1 \ K₁).card = K.1.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, hunion]
  have h1 : 1 ≤ K₁.card := hx.2.1.card_pos
  have h2 : 1 ≤ (K.1 \ K₁).card := hx.2.2.card_pos
  have hK := hle K
  omega

private noncomputable def step2bActive {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X)
    (hs : (validSplitBlocks s).Nonempty) : PMF (CutWalkPoint D X) := by
  classical
  let kp₀ : {x : s.partition.parts × Finset V // x ∈ validSplitBlocks s} :=
    ⟨hs.choose, hs.choose_spec⟩
  exact (uniformFinsetPick (validSplitBlocks s).attach kp₀).bind fun kp ↦
    let K := kp.1.1
    let K₁ := kp.1.2
    have hkp := mem_validSplitBlocks_iff.mp kp.2
    have hK₁ : K₁.Nonempty := hkp.2.1
    have hK₂ : (K.1 \ K₁).Nonempty := hkp.2.2
    have hdisj : Disjoint K₁ (K.1 \ K₁) := disjoint_sdiff_self_right
    have hunion : K₁ ∪ (K.1 \ K₁) = K.1 := Finset.union_sdiff_of_subset hkp.1
    let P' := splitPartition s.partition K hK₁ hK₂ hdisj hunion
    let ordPairs := (Finset.univ :
        Finset (Bool × (Fin (Fintype.card P'.parts) → P'.parts))).filter fun x ↦
      ∃ hf : Function.Bijective x.2,
        (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion
          x.1).IsTopologicalOrdering (Equiv.ofBijective x.2 hf) ∧
        SplitPreservesOrder s K hK₁ hK₂ hdisj hunion (Equiv.ofBijective x.2 hf)
    if ho : ordPairs.Nonempty then
      let op₀ : {x // x ∈ ordPairs} := ⟨ho.choose, ho.choose_spec⟩
      (uniformFinsetPick ordPairs.attach op₀).bind fun op ↦
        have hop := (Finset.mem_filter.mp op.2).2
        have hf : Function.Bijective op.1.2 := hop.choose
        have hS' := hop.choose_spec.1
        (bernoulliFamilyPMF (V := V) p.q5 p.hq5).bind fun mode1a ↦
          (uniformFinsetPick (Finset.univ :
              Finset (∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool))
            (fun _ _ ↦ false)).bind fun wireSecond ↦
            (uniformFinsetPick (Finset.univ : Finset (V → Bool))
              (fun _ ↦ false)).bind fun keepSecond ↦
              (uniformFinsetPick (Finset.univ : Finset (V → Bool))
                (fun _ ↦ false)).bind fun firstKeepsOld ↦
                (uniformFinsetPick (Finset.univ :
                    Finset (∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1)))
                  (fun _ ↦ 0)).bind fun parent1b ↦
                  (uniformFinsetPick (Finset.univ :
                      Finset (∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)))
                    (fun _ ↦ ⟨0, by omega⟩)).bind
                    fun parent2 ↦
                      PMF.pure (splitCutWalkPoint s K hK₁ hK₂ hdisj hunion op.1.1
                        (Equiv.ofBijective op.1.2 hf) hS' mode1a wireSecond keepSecond
                        firstKeepsOld parent1b parent2)
    else PMF.pure s

/-- Step 2(b) transition kernel (`main.tex:376-385`). -/
noncomputable def step2bPMF {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X) :
    PMF (CutWalkPoint D X) := by
  classical
  exact if hs : (validSplitBlocks s).Nonempty then step2bActive D X p s hs else PMF.pure s

/-- If every block of `s.partition` has cardinality `≤ 1`, then `step2bPMF D X p s = PMF.pure s`.
-/
theorem step2bPMF_eq_pure_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (p : WalkParams) {s : CutWalkPoint D X}
    (hle : ∀ K : s.partition.parts, K.1.card ≤ 1) :
    step2bPMF D X p s = PMF.pure s := by
  classical
  dsimp only [step2bPMF]
  exact dite_eq_right (t := step2bActive D X p s)
    (Finset.not_nonempty_iff_eq_empty.mpr (validSplitBlocks_eq_empty_of_card_le_one hle))

/-- Full Definition 6 random walk step `PMF` (`main.tex:350-388`). -/
noncomputable def randomWalkPMF {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X) :
    PMF (CutWalkPoint D X) :=
  (bernoulliPMF p.q0 p.hq0).bind fun doStep1 ↦
    cond doStep1 (step1PMF D X p s)
      ((bernoulliPMF p.q4 p.hq4).bind fun doMerge ↦
        cond doMerge (step2aPMF s) (step2bPMF D X p s))

/-- Unfolding lemma for `randomWalkPMF`. -/
theorem randomWalkPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s : CutWalkPoint D X) :
    randomWalkPMF D X p s =
      (bernoulliPMF p.q0 p.hq0).bind fun doStep1 ↦
        cond doStep1 (step1PMF D X p s)
          ((bernoulliPMF p.q4 p.hq4).bind fun doMerge ↦
            cond doMerge (step2aPMF s) (step2bPMF D X p s)) := by rfl

/-- Unfolding characterization for `randomWalkPMF` returning `PMF.pure s`. -/
theorem randomWalkPMF_eq_pure_of_substeps {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {p : WalkParams} {s : CutWalkPoint D X}
    (h1 : step1PMF D X p s = PMF.pure s)
    (h2a : step2aPMF s = PMF.pure s)
    (h2b : step2bPMF D X p s = PMF.pure s) :
    randomWalkPMF D X p s = PMF.pure s := by
  dsimp only [randomWalkPMF]
  have hsub : (fun doStep1 : Bool ↦ cond doStep1 (step1PMF D X p s)
      ((bernoulliPMF p.q4 p.hq4).bind fun doMerge ↦
        cond doMerge (step2aPMF s) (step2bPMF D X p s))) = fun _ ↦ PMF.pure s := by
    funext b
    cases b
    · simp [h2a, h2b, PMF.bind_const]
    · exact h1
  rw [hsub, PMF.bind_const]

/-- Full Definition 6 discrete-time Markov kernel on `CutWalkPoint D X`. -/
noncomputable def randomWalkKernel {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) :
    ProbabilityTheory.Kernel (CutWalkPoint D X) (CutWalkPoint D X) :=
  ProbabilityTheory.Kernel.ofPMF (randomWalkPMF D X p)

/-- Unfolding lemma for `randomWalkKernel`. -/
theorem randomWalkKernel_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) :
    randomWalkKernel D X p = ProbabilityTheory.Kernel.ofPMF (randomWalkPMF D X p) := by rfl

/-- Singleton evaluation of `randomWalkKernel`. -/
@[simp] theorem randomWalkKernel_apply_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) (s t : CutWalkPoint D X) :
    randomWalkKernel D X p s {t} = randomWalkPMF D X p s t := by
  dsimp only [randomWalkKernel]
  exact ProbabilityTheory.Kernel.ofPMF_apply_singleton (randomWalkPMF D X p) s t

/-- `randomWalkKernel` is a Markov kernel. -/
instance instIsMarkovKernelRandomWalkKernel {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (p : WalkParams) :
    ProbabilityTheory.IsMarkovKernel (randomWalkKernel D X p) :=
  ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (randomWalkPMF D X p)

/-- Any valid order-preserving Step 2(b) split walk point has strictly positive 1-step
transition probability under `randomWalkKernel D X p`. -/
theorem pos_randomWalkKernel_of_split {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (p : WalkParams) (s : CutWalkPoint D X)
    (K : s.partition.parts) {K₁ : Finset V} (hsub : K₁ ⊆ K.1)
    (hK₁ : K₁.Nonempty) (hK₂ : (K.1 \ K₁).Nonempty) (leftBeforeRight : Bool)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset hsub)).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset hsub)).parts)
    (hS' : (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset hsub) leftBeforeRight).IsTopologicalOrdering S')
    (hord : SplitPreservesOrder s K hK₁ hK₂ disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset hsub) S')
    (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool)
    (keepSecond firstKeepsOld : V → Bool)
    (parent1b : ∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1))
    (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)) :
    0 < randomWalkKernel D X p s {(splitCutWalkPoint s K hK₁ hK₂ disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset hsub) leftBeforeRight S' hS' mode1a wireSecond keepSecond
      firstKeepsOld parent1b parent2)} := by
  classical
  dsimp only [randomWalkKernel]
  rw [ProbabilityTheory.Kernel.ofPMF_apply_singleton, pos_iff_ne_zero, ← PMF.mem_support_iff]
  dsimp only [randomWalkPMF]
  rw [PMF.mem_support_bind_iff]
  refine ⟨false, mem_support_bernoulliPMF p.q0 p.hq0 false, ?_⟩
  rw [Bool.cond_false, PMF.mem_support_bind_iff]
  refine ⟨false, mem_support_bernoulliPMF p.q4 p.hq4 false, ?_⟩
  rw [Bool.cond_false]
  dsimp only [step2bPMF, step2bActive]
  have hkp_mem : (K, K₁) ∈ validSplitBlocks s :=
    mem_validSplitBlocks_iff.mpr ⟨hsub, hK₁, hK₂⟩
  have hs_ne : (validSplitBlocks s).Nonempty := ⟨(K, K₁), hkp_mem⟩
  rw [dite_eq_left hs_ne, PMF.mem_support_bind_iff]
  refine ⟨⟨(K, K₁), hkp_mem⟩, mem_support_uniformFinsetPick_of_mem (Finset.mem_attach _ _), ?_⟩
  have hS'_eq : Equiv.ofBijective S'.toFun S'.bijective = S' := Equiv.ext fun _ ↦ rfl
  have hop_mem : (leftBeforeRight, S'.toFun) ∈
      ((Finset.univ : Finset (Bool × (Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂
        disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hsub)).parts) →
        (splitPartition s.partition K hK₁ hK₂ disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset hsub)).parts))).filter fun x ↦
        ∃ hf : Function.Bijective x.2,
          (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ disjoint_sdiff_self_right
            (Finset.union_sdiff_of_subset hsub) x.1).IsTopologicalOrdering
            (Equiv.ofBijective x.2 hf) ∧
          SplitPreservesOrder s K hK₁ hK₂ disjoint_sdiff_self_right
            (Finset.union_sdiff_of_subset hsub) (Equiv.ofBijective x.2 hf)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, S'.bijective, by simpa only [hS'_eq] using hS',
      by simpa only [hS'_eq] using hord⟩
  have ho_ne : ((Finset.univ : Finset (Bool × (Fin (Fintype.card (splitPartition s.partition K
      hK₁ hK₂ disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hsub)).parts) →
      (splitPartition s.partition K hK₁ hK₂ disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset hsub)).parts))).filter fun x ↦
      ∃ hf : Function.Bijective x.2,
        (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset hsub) x.1).IsTopologicalOrdering
          (Equiv.ofBijective x.2 hf) ∧
        SplitPreservesOrder s K hK₁ hK₂ disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset hsub) (Equiv.ofBijective x.2 hf)).Nonempty := ⟨_, hop_mem⟩
  rw [dite_eq_left ho_ne, PMF.mem_support_bind_iff]
  refine ⟨⟨(leftBeforeRight, S'.toFun), hop_mem⟩,
    mem_support_uniformFinsetPick_of_mem (Finset.mem_attach _ _), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨mode1a, mem_support_bernoulliFamilyPMF p.q5 p.hq5 mode1a, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨wireSecond, mem_support_uniformFinsetPick_of_mem (Finset.mem_univ _), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨keepSecond, mem_support_uniformFinsetPick_of_mem (Finset.mem_univ _), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨firstKeepsOld, mem_support_uniformFinsetPick_of_mem (Finset.mem_univ _), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨parent1b, mem_support_uniformFinsetPick_of_mem (Finset.mem_univ _), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨parent2, mem_support_uniformFinsetPick_of_mem (Finset.mem_univ _), ?_⟩
  rw [PMF.mem_support_pure_iff]
  have hf_eq : Equiv.ofBijective S'.toFun ((Finset.mem_filter.mp hop_mem).2.choose) = S' :=
    Equiv.ext fun _ ↦ rfl
  simp_rw [hf_eq]

/-- Any pure state `s` (`randomWalkPMF D X p s = PMF.pure s`) remains trapped at `s` under
all `n`-step powers of `randomWalkKernel`. -/
theorem randomWalkKernel_pow_of_pure {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (p : WalkParams) (s : CutWalkPoint D X)
    (hs : randomWalkPMF D X p s = PMF.pure s) :
    ∀ (n : ℕ) (y : CutWalkPoint D X),
      ((randomWalkKernel D X p) ^ n) s {y} = PMF.pure s y := by
  classical
  intro n
  induction n with
  | zero =>
    intro y
    rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply,
      MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton y)]
    simp [Set.indicator_apply, PMF.pure_apply, eq_comm]
  | succ n ih =>
    intro y
    rw [ProbabilityTheory.Kernel.pow_add_apply_singleton]
    have hterm : ∀ c : CutWalkPoint D X,
        ((randomWalkKernel D X p) ^ n) s {c} *
          ((randomWalkKernel D X p) ^ 1) c {y} =
          if c = s then PMF.pure s y else 0 := by
      intro c
      rw [ih c]
      by_cases hcs : c = s
      · subst hcs
        simp [pow_one, randomWalkKernel_apply_singleton, hs]
      · simp [hcs]
    simp_rw [hterm, tsum_ite_eq]

end RandomWalkKernel

end Papers.arxiv_2311_05248
