module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.KnotTheory.BraidWord.PDCode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Wheel Graph Diagrams and Fox Coloring Groups

Formalizes the braid closure presentation `D_n = D(W_n)` of the Tait diagram of the `n`-spoked
wheel graph `SimpleGraph.wheelGraph n` as the closure of `(σ₁ σ₂⁻¹)^n` in `TauCeti.BraidGroup 3`,
together with the Fox `n`-coloring group `Col_n(D)`, the set of diagram arcs `PDArc D`
(`arcs(D)`), the universal Fox coloring group `Col(D)`, and the reduced Fox coloring groups
`Col_n^{red}(D)` and `Col^{red}(D)`.

## Main definitions

- `Papers.arxiv_2310_19979.wheelBraidWord`, `Papers.arxiv_2310_19979.wheelBraid`,
  `Papers.arxiv_2310_19979.wheelDiagram`: the 3-braid word `(σ₁ σ₂⁻¹)^n`, its element in
  `TauCeti.BraidGroup 3`, and its oriented PD-code closure `TauCeti.OrientedPDCode`.
- `Papers.arxiv_2310_19979.FoxColoringMod`,
  `Papers.arxiv_2310_19979.ReducedFoxColoringGroupMod`: the group `Col_n(D)` of Fox
  `n`-colorings and its quotient `Col_n^{red}(D)` modulo trivial colorings (Definition 1.2).
- `Papers.arxiv_2310_19979.PDArc`: the arcs `arcs(D)` of a PD-code `D` (Definition 1.3).
- `Papers.arxiv_2310_19979.FoxColoringGroup`,
  `Papers.arxiv_2310_19979.ReducedFoxColoringGroup`: the universal abelian group `Col(D)` and
  the reduced group `Col(D) / ⟨a_s⟩` (Definitions 1.4–1.5).

## Source correspondence

- `ArXiv-Cheb-Fib.tex` (`arXiv:2310.19979v2`):
  - Definition 1.1: `wheelBraidWord`, `wheelDiagram`,
    `length_wheelBraidWord_eq_card_edgeFinset_wheelGraph`.
  - Definition 1.2: `FoxColoringMod`, `trivialFoxColoringMod`,
    `ReducedFoxColoringGroupMod`.
  - Definition 1.3: `PDArc`, `pdArcMk`, `foxColoringArcGenerator`.
  - Definition 1.4: `FoxColoringGroup`, `foxColoringGenerator`,
    `foxColoringLift`.
  - Definition 1.5: `ReducedFoxColoringGroup`,
    `reducedFoxColoringGroupEquivOfBase`, `sumZeroReducedFoxColoringGroup`.
-/

public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode

/-! ### Wheel Graph Tait Diagrams as Closures of `(σ₁ σ₂⁻¹)^n` -/

/-- The fundamental 2-crossing 3-braid word `σ₁ σ₂⁻¹` (`(0, 1)` followed by `(1, -1)`). -/
@[expose]
def wheelStepWord : BraidWord 3 :=
  [(0, 1), (1, -1)]

theorem wheelStepWord_def : wheelStepWord = [(0, 1), (1, -1)] := by rfl

/-- The 3-braid word `(σ₁ σ₂⁻¹)^n` of length `2 * n`. -/
@[expose]
def wheelBraidWord (n : ℕ) : BraidWord 3 :=
  List.flatten (List.replicate n wheelStepWord)

/-- The 3-braid `(σ₁ σ₂⁻¹)^n` in `TauCeti.BraidGroup 3`. -/
def wheelBraid (n : ℕ) : BraidGroup 3 :=
  (sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹) ^ n

theorem wheelBraid_def (n : ℕ) :
    wheelBraid n = (sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹) ^ n := by rfl

/-- The oriented link diagram `D_n = D(W_n)` obtained as the closure of `(σ₁ σ₂⁻¹)^n`. -/
@[expose]
def wheelDiagram (n : ℕ) : OrientedPDCode (wheelBraidWord n).length :=
  (wheelBraidWord n).closure

@[simp]
theorem wheelBraidWord_zero : wheelBraidWord 0 = [] := by rfl

theorem wheelBraidWord_succ (n : ℕ) :
    wheelBraidWord (n + 1) = wheelStepWord ++ wheelBraidWord n := by rfl

@[simp]
theorem length_wheelBraidWord (n : ℕ) : (wheelBraidWord n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [wheelBraidWord_succ, List.length_append, ih]
    simp [wheelStepWord]
    omega

@[simp]
theorem toBraid_wheelBraidWord (n : ℕ) : (wheelBraidWord n).toBraid = wheelBraid n := by
  induction n with
  | zero =>
    rw [wheelBraidWord_zero, BraidWord.toBraid_nil, wheelBraid, pow_zero]
  | succ k ih =>
    rw [wheelBraidWord_succ, BraidWord.toBraid_append, ih]
    have hstep : wheelStepWord.toBraid = sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹ := by
      rw [wheelStepWord, BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_nil]
      simp
    rw [hstep, wheelBraid, wheelBraid, pow_succ']

/-- For `3 ≤ n`, the wheel graph `SimpleGraph.wheelGraph n` has `2 * n` edges (`n` spokes and `n`
rim edges). -/
theorem card_edgeFinset_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.wheelGraph n).edgeFinset.card = 2 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm 3 m]
  have hcyc : ∀ i : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree i = 2 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (SimpleGraph.cycleGraph (m + 3)).neighborFinset i = {i - 1, i + 1} := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      simp only [SimpleGraph.cycleGraph]
      constructor
      · rintro (h | h)
        · left
          calc
            j = i - (i - j) := by abel
            _ = i - 1 := by rw [h]
        · right
          calc
            j = (j - i) + i := by abel
            _ = 1 + i := by rw [h]
            _ = i + 1 := by abel
      · rintro (rfl | rfl)
        · left
          abel
        · right
          abel
    have hne : i - 1 ≠ i + 1 := by
      intro h
      have h1 : (i - 1) - (i + 1) = 0 := sub_eq_zero.2 h
      have h2 : (-2 : Fin (m + 3)) = 0 := by
        rw [← h1]
        abel
      have h3 : (2 : Fin (m + 3)) = 0 := neg_eq_zero.1 h2
      have hv : (2 : Fin (m + 3)).val = 0 := congrArg Fin.val h3
      simp only [Fin.val_two] at hv
      omega
    rw [hnb, Finset.card_pair hne]
  have hdeg : ∀ v : Option (Fin (m + 3)), (SimpleGraph.wheelGraph (m + 3)).degree v =
      match v with | none => m + 3 | some _ => 3 := by
    intro v
    cases v with
    | none =>
      have hset : (SimpleGraph.wheelGraph (m + 3)).neighborFinset none =
          Finset.univ.image some := by
        ext x
        cases x <;> simp
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
        Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
        Fintype.card_fin]
    | some i =>
      have hset : (SimpleGraph.wheelGraph (m + 3)).neighborFinset (some i) =
          insert none (Finset.image some ((SimpleGraph.cycleGraph (m + 3)).neighborFinset i)) := by
        ext x
        cases x <;> simp
      have hnotmem : none ∉ Finset.image some
          ((SimpleGraph.cycleGraph (m + 3)).neighborFinset i) := by
        simp
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (Option.some_injective _),
        SimpleGraph.card_neighborFinset_eq_degree, hcyc i]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.wheelGraph (m + 3))
  rw [Fintype.sum_option] at hsum
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- For `3 ≤ n`, the number of crossings in `wheelDiagram n` equals the number of edges of
`SimpleGraph.wheelGraph n` (the Tait diagram correspondence, Definition 1.1). -/
theorem length_wheelBraidWord_eq_card_edgeFinset_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (wheelBraidWord n).length = (SimpleGraph.wheelGraph n).edgeFinset.card := by
  rw [length_wheelBraidWord, card_edgeFinset_wheelGraph hn]

theorem crossingsAt_wheelBraidWord_eq_nil_iff (n : ℕ) (p : Fin 3) :
    (wheelBraidWord n).crossingsAt p = [] ↔ n = 0 := by
  cases n with
  | zero =>
    rw [wheelBraidWord_zero, BraidWord.crossingsAt_nil]
    simp
  | succ k =>
    rw [wheelBraidWord_succ, BraidWord.crossingsAt_append_eq_nil_iff]
    have hstep : wheelStepWord.crossingsAt p ≠ [] := by
      simp only [wheelStepWord, BraidWord.crossingsAt_cons_eq_nil_iff, ne_eq, not_and]
      rintro ⟨_, h2, h3⟩ h0 h1
      fin_cases p
      · exact h0 (Fin.ext (by simp [BraidGroup.val_strand]))
      · exact h2 (Fin.ext (by simp [BraidGroup.val_strand]))
      · exact h3 (Fin.ext (by simp [BraidGroup.val_strandSucc]))
    simp [hstep]

@[simp]
theorem crossinglessComponentCount_wheelDiagram {n : ℕ} (hn : 1 ≤ n) :
    (wheelDiagram n).crossinglessComponentCount = 0 := by
  rw [wheelDiagram, BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _
  rw [crossingsAt_wheelBraidWord_eq_nil_iff]
  omega

/-! ### Fox `n`-Colorings and the Fox Coloring Group -/

/-- Generators indexing a PD-code's coloring module: the `4 * m` crossing half-edges together with
the crossing-free circle components. -/
abbrev FoxGen {m : ℕ} (D : PDCode m) : Type :=
  Fin (4 * m) ⊕ Fin D.crossinglessComponentCount

/-- Predicate characterizing a Fox `n`-coloring `f : FoxGen D → ZMod n` (Definition 1.2):
the two half-edges of each segment receive the same color, over-strands continue across each
crossing, and at each crossing `2 * b - a - c = 0` in `ZMod n` for over-arc `b` and under-arcs
`a, c`. -/
def IsFoxColoringMod {m : ℕ} (D : PDCode m) (n : ℕ) (f : FoxGen D → ZMod n) : Prop :=
  (∀ h : Fin (4 * m), f (.inl (D.edgePair.val h)) = f (.inl h)) ∧
    (∀ (i : Fin m) (slot : Fin 4), D.isOver i slot = true →
      f (.inl (D.crossing i (slot + 2))) = f (.inl (D.crossing i slot))) ∧
    (∀ (i : Fin m) (slot : Fin 4), D.isOver i slot = false →
      2 • f (.inl (D.crossing i (slot + 1))) -
        f (.inl (D.crossing i slot)) - f (.inl (D.crossing i (slot + 2))) = 0)

/-- The group `Col_n(D)` of Fox `n`-colorings of a PD-code `D` (Definition 1.2). -/
def FoxColoringMod {m : ℕ} (D : PDCode m) (n : ℕ) : Submodule ℤ (FoxGen D → ZMod n) where
  carrier := {f | IsFoxColoringMod D n f}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun h ↦ ?_, fun i s hs ↦ ?_, fun i s hs ↦ ?_⟩
    · simp only [Pi.add_apply]
      rw [hf.1 h, hg.1 h]
    · simp only [Pi.add_apply]
      rw [hf.2.1 i s hs, hg.2.1 i s hs]
    · have h1 := hf.2.2 i s hs
      have h2 := hg.2.2 i s hs
      simp only [Pi.add_apply, nsmul_eq_mul] at h1 h2 ⊢
      linear_combination h1 + h2
  smul_mem' c {f} hf := by
    refine ⟨fun h ↦ ?_, fun i s hs ↦ ?_, fun i s hs ↦ ?_⟩
    · simp only [Pi.smul_apply]
      rw [hf.1 h]
    · simp only [Pi.smul_apply]
      rw [hf.2.1 i s hs]
    · have h1 := hf.2.2 i s hs
      simp only [Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul] at h1 ⊢
      linear_combination (c : ZMod n) * h1

/-- Constant functions form a Fox `n`-coloring (trivial colorings). -/
def trivialFoxColoring {m : ℕ} (D : PDCode m) (n : ℕ) (c : ZMod n) : FoxColoringMod D n :=
  ⟨fun _ ↦ c, ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp [nsmul_eq_mul]; ring⟩⟩

/-- The subgroup `Col_n^{trivial}(D)` of constant Fox `n`-colorings. -/
def trivialFoxColoringMod {m : ℕ} (D : PDCode m) (n : ℕ) :
    Submodule ℤ (FoxColoringMod D n) :=
  LinearMap.range
    ({ toFun := trivialFoxColoring D n
       map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
       map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) } :
      ZMod n →ₗ[ℤ] FoxColoringMod D n)

/-- The reduced group of Fox `n`-colorings `Col_n^{red}(D) = Col_n(D) / Col_n^{trivial}(D)`
(Definition 1.2). -/
abbrev ReducedFoxColoringGroupMod {m : ℕ} (D : PDCode m) (n : ℕ) : Type :=
  FoxColoringMod D n ⧸ trivialFoxColoringMod D n

/-- The defining relation vectors of the universal Fox coloring group `Col(D)`
(Definition 1.4). -/
def foxRelation {m : ℕ} (D : PDCode m) :
    Fin (4 * m) ⊕ Fin m × Fin 4 → (FoxGen D → ℤ)
  | .inl h => Pi.single (.inl (D.edgePair.val h)) 1 - Pi.single (.inl h) 1
  | .inr (i, slot) =>
      if D.isOver i slot then
        Pi.single (.inl (D.crossing i (slot + 2))) 1 - Pi.single (.inl (D.crossing i slot)) 1
      else
        (2 : ℤ) • Pi.single (.inl (D.crossing i (slot + 1))) 1 -
          Pi.single (.inl (D.crossing i slot)) 1 -
          Pi.single (.inl (D.crossing i (slot + 2))) 1

/-- The universal Fox coloring group `Col(D)` of a PD-code `D` (Definition 1.4). -/
@[expose]
def FoxColoringGroup {m : ℕ} (D : PDCode m) : Type :=
  (FoxGen D → ℤ) ⧸ Submodule.span ℤ (Set.range (foxRelation D))

instance {m : ℕ} (D : PDCode m) : AddCommGroup (FoxColoringGroup D) :=
  inferInstanceAs (AddCommGroup ((FoxGen D → ℤ) ⧸ Submodule.span ℤ (Set.range (foxRelation D))))

instance {m : ℕ} (D : PDCode m) : Module ℤ (FoxColoringGroup D) :=
  inferInstanceAs (Module ℤ ((FoxGen D → ℤ) ⧸ Submodule.span ℤ (Set.range (foxRelation D))))

/-- Quotient map presenting `FoxColoringGroup D`. -/
def foxColoringMk {m : ℕ} (D : PDCode m) : (FoxGen D → ℤ) →ₗ[ℤ] FoxColoringGroup D :=
  (Submodule.span ℤ (Set.range (foxRelation D))).mkQ

/-- Generator of `FoxColoringGroup D` corresponding to a half-edge or crossing-free component. -/
def foxColoringGenerator {m : ℕ} (D : PDCode m) (g : FoxGen D) : FoxColoringGroup D :=
  foxColoringMk D (Pi.single g 1)

theorem foxColoringGenerator_def {m : ℕ} (D : PDCode m) (g : FoxGen D) :
    foxColoringGenerator D g =
      (Submodule.span ℤ (Set.range (foxRelation D))).mkQ (Pi.single g 1) := by rfl

theorem span_range_foxColoringGenerator {m : ℕ} (D : PDCode m) :
    Submodule.span ℤ (Set.range (foxColoringGenerator D)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    have hf : f = ∑ g : FoxGen D, f g • Pi.single g (1 : ℤ) := by
      ext g
      simp [Finset.sum_apply, Pi.single_apply]
    change foxColoringMk D f ∈ _
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

@[ext]
theorem FoxColoringGroup.hom_ext {m : ℕ} {D : PDCode m} {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : FoxColoringGroup D →ₗ[ℤ] M}
    (h : ∀ x, f (foxColoringGenerator D x) = g (foxColoringGenerator D x)) : f = g :=
  LinearMap.ext_on_range (span_range_foxColoringGenerator D) h

@[simp]
theorem foxColoringGenerator_edgePair {m : ℕ} (D : PDCode m) (h : Fin (4 * m)) :
    foxColoringGenerator D (.inl (D.edgePair.val h)) = foxColoringGenerator D (.inl h) := by
  have hr : foxColoringMk D (foxRelation D (.inl h)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨.inl h, rfl⟩)
  simpa [foxRelation, foxColoringGenerator, sub_eq_zero] using hr

theorem foxColoringGenerator_crossing_of_isOver {m : ℕ} (D : PDCode m) (i : Fin m) (slot : Fin 4)
    (hs : D.isOver i slot = true) :
    foxColoringGenerator D (.inl (D.crossing i (slot + 2))) =
      foxColoringGenerator D (.inl (D.crossing i slot)) := by
  have hr : foxColoringMk D (foxRelation D (.inr (i, slot))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨.inr (i, slot), rfl⟩)
  simp only [foxRelation, hs, ↓reduceIte, map_sub] at hr
  exact sub_eq_zero.1 hr

theorem foxColoringGenerator_crossing_of_not_isOver {m : ℕ} (D : PDCode m) (i : Fin m)
    (slot : Fin 4) (hs : D.isOver i slot = false) :
    (2 : ℤ) • foxColoringGenerator D (.inl (D.crossing i (slot + 1))) -
      foxColoringGenerator D (.inl (D.crossing i slot)) -
      foxColoringGenerator D (.inl (D.crossing i (slot + 2))) = 0 := by
  have hr : foxColoringMk D (foxRelation D (.inr (i, slot))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨.inr (i, slot), rfl⟩)
  simp only [foxRelation, hs, Bool.false_eq_true, ↓reduceIte, map_sub, map_smul] at hr
  exact hr

private theorem linearCombination_single {m : ℕ} {D : PDCode m} {M : Type*} [AddCommGroup M]
    [Module ℤ M] (v : FoxGen D → M) (g : FoxGen D) :
    Fintype.linearCombination ℤ v (Pi.single g (1 : ℤ)) = v g := by
  rw [Fintype.linearCombination_apply_single, ← Int.cast_one (R := ℤ), Int.cast_smul_eq_zsmul,
    one_zsmul]

/-- Universal property of `FoxColoringGroup D` into any `ℤ`-module. -/
def foxColoringLift {m : ℕ} (D : PDCode m) {M : Type*} [AddCommGroup M] [Module ℤ M]
    (v : FoxGen D → M)
    (harc : ∀ h, v (.inl (D.edgePair.val h)) = v (.inl h))
    (hover : ∀ i slot, D.isOver i slot = true →
      v (.inl (D.crossing i (slot + 2))) = v (.inl (D.crossing i slot)))
    (hunder : ∀ i slot, D.isOver i slot = false →
      (2 : ℤ) • v (.inl (D.crossing i (slot + 1))) -
        v (.inl (D.crossing i slot)) - v (.inl (D.crossing i (slot + 2))) = 0) :
    FoxColoringGroup D →ₗ[ℤ] M :=
  (Submodule.span ℤ (Set.range (foxRelation D))).liftQ
    (Fintype.linearCombination ℤ v) <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun r ↦ by
      rcases r with h | ⟨i, slot⟩
      · simp [foxRelation, harc]
      · cases hs : D.isOver i slot
        · simp only [foxRelation, hs, Bool.false_eq_true, ↓reduceIte, SetLike.mem_coe,
            LinearMap.mem_ker, map_sub, map_zsmul, linearCombination_single]
          exact hunder i slot hs
        · simp only [foxRelation, hs, ↓reduceIte, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
            linearCombination_single, sub_eq_zero]
          exact hover i slot hs

@[simp]
theorem foxColoringLift_foxColoringGenerator {m : ℕ} (D : PDCode m) {M : Type*} [AddCommGroup M]
    [Module ℤ M] (v : FoxGen D → M)
    (harc : ∀ h, v (.inl (D.edgePair.val h)) = v (.inl h))
    (hover : ∀ i slot, D.isOver i slot = true →
      v (.inl (D.crossing i (slot + 2))) = v (.inl (D.crossing i slot)))
    (hunder : ∀ i slot, D.isOver i slot = false →
      (2 : ℤ) • v (.inl (D.crossing i (slot + 1))) -
        v (.inl (D.crossing i slot)) - v (.inl (D.crossing i (slot + 2))) = 0)
    (g : FoxGen D) :
    foxColoringLift D v harc hover hunder (foxColoringGenerator D g) = v g :=
  linearCombination_single v g

/-- Augmentation map `FoxColoringGroup D →ₗ[ℤ] ℤ` sending every arc generator to `1`. -/
def foxColoringAugmentation {m : ℕ} (D : PDCode m) : FoxColoringGroup D →ₗ[ℤ] ℤ :=
  foxColoringLift D (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by decide)

@[simp]
theorem foxColoringAugmentation_foxColoringGenerator {m : ℕ} (D : PDCode m) (g : FoxGen D) :
    foxColoringAugmentation D (foxColoringGenerator D g) = 1 := by
  simp [foxColoringAugmentation]

/-- The reduced Fox coloring group `Col^{red}(D) = Col(D) / ⟨a_s⟩` obtained by setting a chosen
base arc generator `a_s = 0` (Definition 1.5). -/
abbrev ReducedFoxColoringGroup {m : ℕ} (D : PDCode m) (base : FoxGen D) : Type :=
  FoxColoringGroup D ⧸ Submodule.span ℤ {foxColoringGenerator D base}

/-- Canonical isomorphism `Col(D) / ⟨a_s⟩ ≃ₗ[ℤ] ker(ε)` with the augmentation kernel. -/
def reducedFoxColoringGroupEquivKerAug {m : ℕ} (D : PDCode m) (base : FoxGen D) :
    ReducedFoxColoringGroup D base ≃ₗ[ℤ] LinearMap.ker (foxColoringAugmentation D) where
  toFun :=
    (Submodule.span ℤ {foxColoringGenerator D base}).liftQ
      ({ toFun := fun x ↦
           ⟨x - foxColoringAugmentation D x • foxColoringGenerator D base, by
             simp [LinearMap.mem_ker]⟩
         map_add' := fun x y ↦ by
           ext; simp [add_smul]; abel
         map_smul' := fun r x ↦ by
           ext; simp [mul_smul, smul_sub] } :
        FoxColoringGroup D →ₗ[ℤ] LinearMap.ker (foxColoringAugmentation D))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (by simp))
  invFun y := Submodule.Quotient.mk y.1
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      symm
      rw [Submodule.liftQ_apply, Submodule.Quotient.eq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have : x - (x - foxColoringAugmentation D x • foxColoringGenerator D base) =
          foxColoringAugmentation D x • foxColoringGenerator D base := by abel
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  right_inv y := by
    ext
    rw [Submodule.liftQ_apply]
    simp [LinearMap.mem_ker.1 y.2]
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [← Submodule.Quotient.mk_add, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_add]
  map_smul' r x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.liftQ_apply, Submodule.liftQ_apply, map_smul,
        RingHom.id_apply]

/-- Independence of `ReducedFoxColoringGroup D base` from the choice of base arc generator. -/
def reducedFoxColoringGroupEquivOfBase {m : ℕ} (D : PDCode m) (s t : FoxGen D) :
    ReducedFoxColoringGroup D s ≃ₗ[ℤ] ReducedFoxColoringGroup D t :=
  (reducedFoxColoringGroupEquivKerAug D s).trans (reducedFoxColoringGroupEquivKerAug D t).symm

/-- Universal property identifying `Col_n(D)` with `Hom_ℤ(Col(D), ZMod n)`. -/
def foxColoringModEquivHom {m : ℕ} (D : PDCode m) (n : ℕ) :
    FoxColoringMod D n ≃+ (FoxColoringGroup D →+ ZMod n) where
  toFun f :=
    (foxColoringLift D f.1 f.2.1 f.2.2.1
      (fun i s hs ↦ by simpa [natCast_zsmul] using f.2.2.2 i s hs)).toAddMonoidHom
  invFun φ :=
    ⟨fun g ↦ φ (foxColoringGenerator D g),
      ⟨fun h ↦ by simp,
       fun i s hs ↦ congr_arg φ (foxColoringGenerator_crossing_of_isOver D i s hs),
       fun i s hs ↦ by
         have h0 := congr_arg φ (foxColoringGenerator_crossing_of_not_isOver D i s hs)
         simpa [map_sub, map_nsmul] using h0⟩⟩
  left_inv f := by
    ext g
    simp
  right_inv φ := by
    have hlin : ({ toAddHom := φ.toAddHom
                   map_smul' := fun r x ↦ by simp [zsmul_eq_mul] } :
        FoxColoringGroup D →ₗ[ℤ] ZMod n) =
        foxColoringLift D (fun g ↦ φ (foxColoringGenerator D g))
          (fun h ↦ by simp)
          (fun i s hs ↦ congr_arg φ (foxColoringGenerator_crossing_of_isOver D i s hs))
          (fun i s hs ↦ by
            have h0 := congr_arg φ (foxColoringGenerator_crossing_of_not_isOver D i s hs)
            simpa [map_sub, map_zsmul, natCast_zsmul] using h0) := by
      ext g
      simp
    exact congr_arg LinearMap.toAddMonoidHom hlin.symm
  map_add' f g := AddMonoidHom.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x = ∑ y : FoxGen D, x y • Pi.single y (1 : ℤ) := by
        ext y
        simp [Finset.sum_apply, Pi.single_apply]
      have hmk : (Submodule.Quotient.mk x : FoxColoringGroup D) =
          ∑ y : FoxGen D, x y • foxColoringGenerator D y := by
        conv_lhs => rw [hx]
        rw [← Submodule.mkQ_apply, map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [map_smul]
        rfl
      let Lfg : FoxColoringGroup D →ₗ[ℤ] ZMod n :=
        foxColoringLift D (f + g).1 (f + g).2.1 (f + g).2.2.1
          (fun i s hs ↦ by simpa [natCast_zsmul] using (f + g).2.2.2 i s hs)
      let Lf : FoxColoringGroup D →ₗ[ℤ] ZMod n :=
        foxColoringLift D f.1 f.2.1 f.2.2.1
          (fun i s hs ↦ by simpa [natCast_zsmul] using f.2.2.2 i s hs)
      let Lg : FoxColoringGroup D →ₗ[ℤ] ZMod n :=
        foxColoringLift D g.1 g.2.1 g.2.2.1
          (fun i s hs ↦ by simpa [natCast_zsmul] using g.2.2.2 i s hs)
      change Lfg (Submodule.Quotient.mk x) =
        Lf (Submodule.Quotient.mk x) + Lg (Submodule.Quotient.mk x)
      rw [hmk, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul, map_smul]
      dsimp only [Lfg, Lf, Lg]
      rw [foxColoringLift_foxColoringGenerator, foxColoringLift_foxColoringGenerator,
        foxColoringLift_foxColoringGenerator]
      change x y • (f.1 y + g.1 y) = x y • f.1 y + x y • g.1 y
      rw [smul_add]

@[simp]
theorem foxColoringModEquivHom_apply_generator {m : ℕ} (D : PDCode m) (n : ℕ)
    (f : FoxColoringMod D n) (g : FoxGen D) :
    foxColoringModEquivHom D n f (foxColoringGenerator D g) = f.1 g :=
  foxColoringLift_foxColoringGenerator D f.1 f.2.1 f.2.2.1
    (fun i s hs ↦ by simpa [natCast_zsmul] using f.2.2.2 i s hs) g

/-- Promote an additive group homomorphism `M →+ ZMod n` to a `ℤ`-linear map `M →ₗ[ℤ] ZMod n`. -/
def addMonoidHomToZModLinear {M : Type*} [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (φ : M →+ ZMod n) : M →ₗ[ℤ] ZMod n where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r x := by
    rw [RingHom.id_apply]
    conv_lhs => rw [← Int.cast_id (n := r), Int.cast_smul_eq_zsmul]
    exact map_zsmul φ r x

@[simp]
theorem addMonoidHomToZModLinear_apply {M : Type*} [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (φ : M →+ ZMod n) (x : M) :
    addMonoidHomToZModLinear n φ x = φ x := by rfl

/-- Forward `ℤ`-linear map from `ReducedFoxColoringGroupMod D n` to
`ReducedFoxColoringGroup D base →+ ZMod n`. -/
def reducedFoxColoringGroupModToHomLinear {m : ℕ} (D : PDCode m) (n : ℕ) (base : FoxGen D) :
    ReducedFoxColoringGroupMod D n →ₗ[ℤ] (ReducedFoxColoringGroup D base →+ ZMod n) :=
  (trivialFoxColoringMod D n).liftQ
    { toFun := fun f ↦
        ((Submodule.span ℤ {foxColoringGenerator D base}).liftQ
          (addMonoidHomToZModLinear n
            (foxColoringModEquivHom D n (f - trivialFoxColoring D n (f.1 base))))
          ((Submodule.span_singleton_le_iff_mem _ _).2 (by
            rw [LinearMap.mem_ker, addMonoidHomToZModLinear_apply,
              foxColoringModEquivHom_apply_generator]
            simp [trivialFoxColoring]))).toAddMonoidHom
      map_add' := fun f g ↦ by
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          rw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply,
            addMonoidHomToZModLinear_apply, AddMonoidHom.add_apply,
            LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply,
            addMonoidHomToZModLinear_apply, LinearMap.toAddMonoidHom_coe,
            Submodule.liftQ_apply, addMonoidHomToZModLinear_apply]
          have hdiff : (f + g) - trivialFoxColoring D n ((f + g).1 base) =
              (f - trivialFoxColoring D n (f.1 base)) +
                (g - trivialFoxColoring D n (g.1 base)) := by
            ext y; simp [trivialFoxColoring]; ring
          rw [hdiff, map_add, AddMonoidHom.add_apply]
      map_smul' := fun r f ↦ by
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          rw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply,
            addMonoidHomToZModLinear_apply, RingHom.id_apply, AddMonoidHom.smul_apply,
            LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply,
            addMonoidHomToZModLinear_apply]
          have hdiff : (r • f) - trivialFoxColoring D n ((r • f).1 base) =
              r • (f - trivialFoxColoring D n (f.1 base)) := by
            ext y; simp [trivialFoxColoring, zsmul_eq_mul]; ring
          rw [hdiff, map_zsmul, AddMonoidHom.smul_apply] }
    (LinearMap.range_le_iff_comap.2 (by
      rw [eq_top_iff]
      rintro c -
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply, addMonoidHomToZModLinear_apply]
        have h0 : trivialFoxColoring D n c -
            trivialFoxColoring D n ((trivialFoxColoring D n c).1 base) = 0 := by
          ext y; simp [trivialFoxColoring]
        rw [h0, map_zero, AddMonoidHom.zero_apply]
        rfl))

@[simp]
theorem reducedFoxColoringGroupModToHomLinear_mk {m : ℕ} (D : PDCode m) (n : ℕ) (base : FoxGen D)
    (f : FoxColoringMod D n) :
    reducedFoxColoringGroupModToHomLinear D n base (Submodule.Quotient.mk f) =
      ((Submodule.span ℤ {foxColoringGenerator D base}).liftQ
        (addMonoidHomToZModLinear n
          (foxColoringModEquivHom D n (f - trivialFoxColoring D n (f.1 base))))
        ((Submodule.span_singleton_le_iff_mem _ _).2 (by
          rw [LinearMap.mem_ker, addMonoidHomToZModLinear_apply,
            foxColoringModEquivHom_apply_generator]
          simp [trivialFoxColoring]))).toAddMonoidHom :=
  Submodule.liftQ_apply _ _ _

/-- Universal property identifying `Col_n^{red}(D)` with `Hom_ℤ(Col^{red}(D), ZMod n)`. -/
def reducedFoxColoringGroupModEquivHom {m : ℕ} (D : PDCode m) (n : ℕ) (base : FoxGen D) :
    ReducedFoxColoringGroupMod D n ≃+ (ReducedFoxColoringGroup D base →+ ZMod n) where
  toFun := (reducedFoxColoringGroupModToHomLinear D n base).toAddMonoidHom
  invFun ψ :=
    Submodule.Quotient.mk
      ((foxColoringModEquivHom D n).symm
        (ψ.comp (Submodule.span ℤ {foxColoringGenerator D base}).mkQ.toAddMonoidHom))
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H f =>
      symm
      rw [LinearMap.toAddMonoidHom_coe, reducedFoxColoringGroupModToHomLinear_mk,
        Submodule.Quotient.eq, trivialFoxColoringMod, LinearMap.mem_range]
      refine ⟨f.1 base, ?_⟩
      ext g
      rw [Submodule.coe_sub, Pi.sub_apply]
      conv_rhs =>
        arg 2
        rw [← foxColoringModEquivHom_apply_generator D n _ g, AddEquiv.apply_symm_apply]
      simp [addMonoidHomToZModLinear, trivialFoxColoring]
  right_inv ψ := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      let S := Submodule.span ℤ {foxColoringGenerator D base}
      have hbase : ψ (S.mkQ (foxColoringGenerator D base)) = 0 := by
        have hmk : S.mkQ (foxColoringGenerator D base) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span rfl)
        rw [hmk, map_zero]
      rw [LinearMap.toAddMonoidHom_coe, reducedFoxColoringGroupModToHomLinear_mk,
        LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply, addMonoidHomToZModLinear_apply,
        map_sub, AddMonoidHom.sub_apply, AddEquiv.apply_symm_apply]
      have htriv : foxColoringModEquivHom D n
          (trivialFoxColoring D n
            (((foxColoringModEquivHom D n).symm (ψ.comp S.mkQ.toAddMonoidHom)).1 base)) x = 0 := by
        have hb : ((foxColoringModEquivHom D n).symm (ψ.comp S.mkQ.toAddMonoidHom)).1 base = 0 := by
          rw [← foxColoringModEquivHom_apply_generator D n _ base, AddEquiv.apply_symm_apply]
          exact hbase
        rw [hb]
        have h0 : trivialFoxColoring D n 0 = 0 := by ext y; simp [trivialFoxColoring]
        rw [h0, map_zero, AddMonoidHom.zero_apply]
      rw [htriv, sub_zero]
      rfl
  map_add' := (reducedFoxColoringGroupModToHomLinear D n base).toAddMonoidHom.map_add

/-- One step identifying half-edges belonging to the same diagram arc (Definition 1.3):
either paired by `D.edgePair` or continuing along an over-strand at a crossing. -/
inductive ArcStep {m : ℕ} (D : PDCode m) : FoxGen D → FoxGen D → Prop
  | edgePair (h : Fin (4 * m)) : ArcStep D (.inl h) (.inl (D.edgePair.val h))
  | over (i : Fin m) (slot : Fin 4) (hs : D.isOver i slot = true) :
      ArcStep D (.inl (D.crossing i slot)) (.inl (D.crossing i (slot + 2)))

/-- The arcs `arcs(D)` of a PD-code `D` (Definition 1.3): equivalence classes of half-edges
(under `D.edgePair` and over-strand continuation across crossings) together with crossing-free
circle components. -/
@[expose]
def PDArc {m : ℕ} (D : PDCode m) : Type :=
  Quotient (Relation.EqvGen.setoid (ArcStep D))

noncomputable instance {m : ℕ} (D : PDCode m) : Fintype (PDArc D) := by
  classical
  exact @Quotient.fintype _ _ _ (Classical.decRel _)

/-- Canonical projection from `FoxGen D` to `PDArc D`. -/
@[expose]
def pdArcMk {m : ℕ} (D : PDCode m) : FoxGen D → PDArc D :=
  Quotient.mk (Relation.EqvGen.setoid (ArcStep D))

@[simp]
theorem pdArcMk_edgePair {m : ℕ} (D : PDCode m) (h : Fin (4 * m)) :
    pdArcMk D (.inl (D.edgePair.val h)) = pdArcMk D (.inl h) :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (ArcStep.edgePair h))).symm

theorem pdArcMk_crossing_of_isOver {m : ℕ} (D : PDCode m) (i : Fin m) (slot : Fin 4)
    (hs : D.isOver i slot = true) :
    pdArcMk D (.inl (D.crossing i (slot + 2))) = pdArcMk D (.inl (D.crossing i slot)) :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (ArcStep.over i slot hs))).symm

/-- The generator of `FoxColoringGroup D` indexed by an arc `a : PDArc D`. -/
def foxColoringArcGenerator {m : ℕ} (D : PDCode m) : PDArc D → FoxColoringGroup D :=
  Quotient.lift (foxColoringGenerator D) fun _ _ h ↦ by
    induction h with
    | rel _ _ hr =>
      cases hr with
      | edgePair h => exact (foxColoringGenerator_edgePair D h).symm
      | over i slot hs => exact (foxColoringGenerator_crossing_of_isOver D i slot hs).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

@[simp]
theorem foxColoringArcGenerator_pdArcMk {m : ℕ} (D : PDCode m) (g : FoxGen D) :
    foxColoringArcGenerator D (pdArcMk D g) = foxColoringGenerator D g := by rfl

/-- The literal sum-of-all-arcs quotient `Col(D) / ⟨∑_{a ∈ arcs(D)} a⟩` of Definition 1.5.
Note: on `D_2 = wheelDiagram 2`, there are `4` distinct arcs (`card (PDArc D_2) = 4`), so the
augmentation of the sum of all arcs is `4`, giving a quotient of order `20` that surjects onto
`ZMod 4` and is not isomorphic to `Col(D_2) / ⟨a_s⟩ ≃ ℤ / 5ℤ`. -/
noncomputable abbrev sumZeroReducedFoxColoringGroup {m : ℕ} (D : PDCode m) : Type :=
  FoxColoringGroup D ⧸ Submodule.span ℤ {∑ a : PDArc D, foxColoringArcGenerator D a}

/-- The augmentation of the sum of all `16` half-edge generators of `wheelDiagram 2` is `16`. -/
theorem foxColoringAugmentation_sum_all_wheelDiagram_two :
    foxColoringAugmentation (wheelDiagram 2).toPDCode
      (∑ g : FoxGen (wheelDiagram 2).toPDCode, foxColoringGenerator _ g) = 16 := by
  have hc : (wheelDiagram 2).toPDCode.crossinglessComponentCount = 0 :=
    crossinglessComponentCount_wheelDiagram (by omega)
  have hlen : (wheelBraidWord 2).length = 4 := by rw [length_wheelBraidWord]
  rw [map_sum]
  simp only [foxColoringAugmentation_foxColoringGenerator, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, hc, hlen]
  norm_num

/-- The augmentation of the sum of the `4` distinct arc generators of `wheelDiagram 2` is `4`. -/
theorem foxColoringAugmentation_sum_four_arcs_wheelDiagram_two :
    foxColoringAugmentation (wheelDiagram 2).toPDCode
      (foxColoringGenerator _
          (.inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 0))) +
        foxColoringGenerator _
          (.inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 3))) +
        foxColoringGenerator _
          (.inl (crossingSlotEquiv _ (⟨1, by rw [length_wheelBraidWord]; omega⟩, 0))) +
        foxColoringGenerator _
          (.inl (crossingSlotEquiv _ (⟨2, by rw [length_wheelBraidWord]; omega⟩, 3)))) = 4 := by
  simp

end Papers.arxiv_2310_19979
