module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Graphing.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ProductMeasure

/-!
# The Bernoulli Tree Graphing of Degree $D$

This module constructs the concrete $D$-regular Bernoulli tree graphing for every integer $D \ge 2$
on a standard Borel probability space, realizing the $D$-regular acyclic graphing needed for
Lovász's non-additivity example of the graphing matroid rank function.

## Mathematical construction

1. **Free product group $\Gamma_D = (\mathbb{Z}/2\mathbb{Z})^{*D}$ (`ReducedInvWord`)**:
   elements are reduced lists over `Fin D` with no equal adjacent letters, equipped with the
   involution left-step `consStep` and group multiplication `foldr consStep`.
2. **Fair Bernoulli product measure and shift action (`bernoulliWordMeasure`,
   `bernoulliShift`)**: the countably infinite fair product measure on
   `ReducedInvWord D → Bool` (`Measure.infinitePi`), on which $\Gamma_D$ acts by measure-preserving
   left shifts.
3. **Full-measure free part (`bernoulliFreePart`)**: for every $D \ge 2$, the free
   locus $\{x \mid \forall g \ne 1,\; g \cdot x \ne x\}$ is Borel and has probability $1$ under
   `bernoulliWordMeasure D`.
4. **The $D$-regular Bernoulli tree graphing (`bernoulliTreeGraphing`)**: restricting
   the Schreier graph of the standard involutive generators of $\Gamma_D$ to the standard Borel
   probability space `BernoulliTreeSpace D` yields a $D$-regular acyclic graphing of average degree
   $D$ whose edge set splits into $D$ pairwise disjoint symmetric Borel perfect matchings
   `bernoulliTreeMatching D i` such that the union of any two or more matchings has only infinite
   connected components.

## Main declarations

- `Papers.arxiv_2311_03868.ReducedInvWord`,
  `Papers.arxiv_2311_03868.ReducedInvWord.consStep`,
  `Papers.arxiv_2311_03868.ReducedInvWord.instGroupReducedInvWord`,
  `Papers.arxiv_2311_03868.ReducedInvWord.gen`,
  `Papers.arxiv_2311_03868.ReducedInvWord.altWord`,
  `Papers.arxiv_2311_03868.infinite_reducedInvWord`:
  the free product group $(\mathbb{Z}/2\mathbb{Z})^{*D}$, its canonical involutive generators, and
  infinitude for $D \ge 2$.
- `Papers.arxiv_2311_03868.fairBoolMeasure`,
  `Papers.arxiv_2311_03868.bernoulliWordMeasure`,
  `Papers.arxiv_2311_03868.bernoulliShift`,
  `Papers.arxiv_2311_03868.measurePreserving_bernoulliShift`:
  fair Bernoulli product probability space and measure-preserving shift action.
- `Papers.arxiv_2311_03868.bernoulliFreePart`,
  `Papers.arxiv_2311_03868.measurableSet_bernoulliFreePart`,
  `Papers.arxiv_2311_03868.bernoulliShift_mem_freePart_iff`,
  `Papers.arxiv_2311_03868.bernoulliWordMeasure_freePart_eq_one`:
  Borel measurability, shift invariance, and full measure of the free locus for $D \ge 2$.
- `Papers.arxiv_2311_03868.BernoulliTreeSpace`,
  `Papers.arxiv_2311_03868.bernoulliTreeMeasure`,
  `Papers.arxiv_2311_03868.isProbabilityMeasure_bernoulliTreeMeasure`,
  `Papers.arxiv_2311_03868.bernoulliTreeAction`,
  `Papers.arxiv_2311_03868.bernoulliTreeStep`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.isBorelGraph_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.encard_neighborSet_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.hasBoundedDegree_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.isAcyclic_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_averageDegree`:
  the $D$-regular Bernoulli tree graphing and its regularity, acyclicity, and average degree.
- `Papers.arxiv_2311_03868.bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.isBorelEdgeSet_bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.pairwise_disjoint_bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.iUnion_bernoulliTreeMatching_eq_adjSet`,
  `Papers.arxiv_2311_03868.encard_verticalSection_bernoulliTreeMatching_eq_one`,
  `Papers.arxiv_2311_03868.isBorelEdgeSet_biUnion_bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_unnormEdgeMeasure_matching`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_edgeMeasure_matching_toReal`,
  `Papers.arxiv_2311_03868.infinite_reachableComponent_of_two_le_card`,
  `Papers.arxiv_2311_03868.infinite_reachableComponent_bernoulliTreeGraph`:
  decomposition into $D$ disjoint symmetric Borel matchings and infinitude of every connected
  component of any union of at least two matchings.

## Source correspondence

Supports Example `EXA:TREE-NONADD` of László Lovász, "The matroid of a graphing"
(`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `EXA:TREE-NONADD` (Bernoulli graphing of the $D$-regular infinite tree):
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing`,
  `Papers.arxiv_2311_03868.isAcyclic_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.encard_neighborSet_bernoulliTreeGraph`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_averageDegree`,
  `Papers.arxiv_2311_03868.bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.isBorelEdgeSet_bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.pairwise_disjoint_bernoulliTreeMatching`,
  `Papers.arxiv_2311_03868.iUnion_bernoulliTreeMatching_eq_adjSet`,
  `Papers.arxiv_2311_03868.encard_verticalSection_bernoulliTreeMatching_eq_one`,
  `Papers.arxiv_2311_03868.infinite_reachableComponent_of_two_le_card`,
  `Papers.arxiv_2311_03868.infinite_reachableComponent_bernoulliTreeGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2311_03868

/-! ### Free product group $(\mathbb{Z}/2\mathbb{Z})^{*D}$ via reduced involution words -/

/-- Reduced words over `Fin D` with no equal adjacent letters, forming the free product
$(\mathbb{Z}/2\mathbb{Z})^{*D}$ of $D$ copies of $\mathbb{Z}/2\mathbb{Z}$. -/
@[ext]
structure ReducedInvWord (D : ℕ) where
  /-- The underlying list of generator indices in `Fin D`. -/
  val : List (Fin D)
  /-- Consecutive letters in a reduced word are distinct. -/
  property : val.IsChain (· ≠ ·)

namespace ReducedInvWord

section GroupStructure

variable {D : ℕ}

/-- The underlying list projection `ReducedInvWord.val` is injective. -/
theorem val_injective : Injective (val (D := D)) := fun _ _ h ↦ ReducedInvWord.ext h

/-- `ReducedInvWord D` is countable because `List (Fin D)` is countable. -/
instance instCountableReducedInvWord : Countable (ReducedInvWord D) := val_injective.countable

/-- `ReducedInvWord D` has decidable equality inherited from `List (Fin D)`. -/
instance instDecidableEqReducedInvWord : DecidableEq (ReducedInvWord D) := val_injective.decidableEq

/-- Left multiplication of a reduced word by the $i$-th involutive generator: cancels a leading
`i` if present, and otherwise prepends `i`. -/
def consStep (i : Fin D) (w : ReducedInvWord D) : ReducedInvWord D :=
  match h : w.val with
  | [] => ⟨[i], List.isChain_singleton i⟩
  | j :: rest =>
    if hij : i = j then ⟨rest, (List.isChain_cons.mp (h ▸ w.property)).2⟩
    else ⟨i :: j :: rest, List.isChain_cons_cons.mpr ⟨hij, h ▸ w.property⟩⟩

theorem consStep_def (i : Fin D) (w : ReducedInvWord D) :
    consStep i w =
      match h : w.val with
      | [] => ⟨[i], List.isChain_singleton i⟩
      | j :: rest =>
        if hij : i = j then ⟨rest, (List.isChain_cons.mp (h ▸ w.property)).2⟩
        else ⟨i :: j :: rest, List.isChain_cons_cons.mpr ⟨hij, h ▸ w.property⟩⟩ := rfl

private lemma consStep_cons_eq (i : Fin D) {rest : List (Fin D)}
    (h : (i :: rest).IsChain (· ≠ ·)) : (consStep i ⟨i :: rest, h⟩).val = rest := by
  simp [consStep_def]

private lemma consStep_cons_ne {i j : Fin D} (hij : i ≠ j) {rest : List (Fin D)}
    (h : (j :: rest).IsChain (· ≠ ·)) : (consStep i ⟨j :: rest, h⟩).val = i :: j :: rest := by
  simp [consStep_def, hij]

/-- Left multiplication by the $i$-th generator is an involution on `ReducedInvWord D`. -/
theorem consStep_involutive (i : Fin D) : Involutive (consStep i) := by
  rintro ⟨l, hl⟩
  cases l with
  | nil => ext; simp [consStep_def]
  | cons j rest =>
    by_cases hij : i = j
    · subst hij
      cases rest with
      | nil => ext; simp [consStep_def]
      | cons k rest' =>
        have hik : i ≠ k := (List.isChain_cons_cons.mp hl).1
        ext; simp [consStep_def, hik]
    · ext; simp [consStep_def, hij]

/-- Left multiplication by any generator has no fixed points on `ReducedInvWord D`. -/
theorem consStep_ne_self (i : Fin D) (w : ReducedInvWord D) : consStep i w ≠ w := by
  intro heq
  have hlen := congrArg (fun u : ReducedInvWord D ↦ u.val.length) heq
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [consStep_def] at hlen
  | cons j rest =>
    by_cases hij : i = j
    · subst hij; simp [consStep_def] at hlen
    · simp [consStep_def, hij] at hlen

/-- Distinct generators move any reduced word to distinct reduced words. -/
theorem consStep_inj_letter {i j : Fin D} {w : ReducedInvWord D}
    (h : consStep i w = consStep j w) : i = j := by
  have hval := congrArg val h
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simpa [consStep_def] using hval
  | cons k rest =>
    by_cases hik : i = k <;> by_cases hjk : j = k
    · exact hik.trans hjk.symm
    · have hlen := congrArg List.length hval; simp [consStep_def, hik, hjk] at hlen; omega
    · have hlen := congrArg List.length hval; simp [consStep_def, hik, hjk] at hlen; omega
    · simpa [consStep_def, hik, hjk] using hval

private lemma foldr_consStep_nil (u : ReducedInvWord D) :
    u.val.foldr consStep ⟨[], List.isChain_nil⟩ = u := by
  rcases u with ⟨l, hl⟩
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hrest : rest.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
    have hih : rest.foldr consStep ⟨[], List.isChain_nil⟩ = ⟨rest, hrest⟩ := ih hrest
    simp only [List.foldr_cons, hih]
    cases rest with
    | nil => ext; rfl
    | cons b rest' =>
      exact ReducedInvWord.ext (consStep_cons_ne (List.isChain_cons_cons.mp hl).1 hrest)

private lemma foldr_consStep_consStep (i : Fin D) (u v : ReducedInvWord D) :
    (consStep i u).val.foldr consStep v = consStep i (u.val.foldr consStep v) := by
  rcases u with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons j rest =>
    by_cases hij : i = j
    · subst hij; rw [consStep_cons_eq i hl, List.foldr_cons, consStep_involutive i]
    · simp [consStep_cons_ne hij hl]

private lemma foldr_consStep_assoc :
    ∀ (l : List (Fin D)) (v w : ReducedInvWord D),
      (l.foldr consStep v).val.foldr consStep w = l.foldr consStep (v.val.foldr consStep w)
  | [], _, _ => rfl
  | i :: rest, v, w => by
    simp only [List.foldr_cons, foldr_consStep_consStep, foldr_consStep_assoc rest v w]

private lemma foldr_consStep_reverse_cancel :
    ∀ (l : List (Fin D)) (v : ReducedInvWord D),
      l.reverse.foldr consStep (l.foldr consStep v) = v
  | [], _ => rfl
  | i :: rest, v => by
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      consStep_involutive i, foldr_consStep_reverse_cancel rest v]

/-- Group structure on `ReducedInvWord D`, realizing the free product
$(\mathbb{Z}/2\mathbb{Z})^{*D}$. -/
instance instGroupReducedInvWord : Group (ReducedInvWord D) where
  one := ⟨[], List.isChain_nil⟩
  mul u v := u.val.foldr consStep v
  inv u := ⟨u.val.reverse, List.isChain_reverse.mpr (u.property.imp fun _ _ h ↦ h.symm)⟩
  mul_assoc u v w := by exact foldr_consStep_assoc u.val v w
  one_mul _ := rfl
  mul_one u := by exact foldr_consStep_nil u
  inv_mul_cancel u := by
    change u.val.reverse.foldr consStep u = ⟨[], List.isChain_nil⟩
    have h1 := foldr_consStep_reverse_cancel u.val ⟨[], List.isChain_nil⟩
    rwa [foldr_consStep_nil u] at h1

@[simp, grind =] theorem val_one : (1 : ReducedInvWord D).val = [] := rfl
theorem mul_def (u v : ReducedInvWord D) : u * v = u.val.foldr consStep v := rfl
@[simp, grind =] theorem val_inv (u : ReducedInvWord D) : u⁻¹.val = u.val.reverse := rfl

/-- The $i$-th canonical involutive generator of `ReducedInvWord D`. -/
def gen (i : Fin D) : ReducedInvWord D := ⟨[i], List.isChain_singleton i⟩

theorem gen_def (i : Fin D) : gen i = ⟨[i], List.isChain_singleton i⟩ := rfl
@[simp, grind =] theorem val_gen (i : Fin D) : (gen i).val = [i] := rfl

/-- Multiplying on the left by `gen i` coincides with `consStep i`. -/
@[grind =] theorem gen_mul_eq_consStep (i : Fin D) (w : ReducedInvWord D) :
    gen i * w = consStep i w := rfl

/-- Every generator `gen i` has order dividing $2$: `gen i * gen i = 1`. -/
@[simp, grind =] theorem gen_mul_gen_self (i : Fin D) : gen i * gen i = 1 := by
  ext; simp [gen_mul_eq_consStep, consStep_def]

/-- Every generator `gen i` is self-inverse. -/
@[simp, grind =] theorem gen_inv (i : Fin D) : (gen i)⁻¹ = gen i := by ext; rfl

/-- Every generator `gen i` is nontrivial. -/
theorem gen_ne_one (i : Fin D) : gen i ≠ 1 := fun h ↦ by
  have := congrArg val h; simp at this

/-- Distinct indices in `Fin D` give distinct generators in `ReducedInvWord D`. -/
theorem gen_injective : Injective (gen (D := D)) := fun _ _ h ↦ by
  have := congrArg val h; simpa using this

/-- Folding `consStep` along an arbitrary list `l` onto `v` equals multiplying `v` on the left by
the reduced word of `l`. -/
theorem foldr_consStep_eq_mul (l : List (Fin D)) (v : ReducedInvWord D) :
    l.foldr consStep v = l.foldr consStep 1 * v := by
  induction l with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, ← gen_mul_eq_consStep, ← gen_mul_eq_consStep,
      mul_assoc]

/-- Evaluating `foldr consStep 1` on the underlying list of a reduced word recovers the word. -/
theorem foldr_consStep_val_one (w : ReducedInvWord D) : w.val.foldr consStep 1 = w :=
  foldr_consStep_nil w

/-- Alternating left product of length $n$ built from two generator indices `a, b : Fin D`. -/
def altWord (a b : Fin D) : ℕ → ReducedInvWord D
  | 0 => 1
  | n + 1 => gen (if Even n then a else b) * altWord a b n

@[simp, grind =] theorem altWord_zero (a b : Fin D) : altWord a b 0 = 1 := rfl
@[simp, grind =] theorem altWord_succ (a b : Fin D) (n : ℕ) :
    altWord a b (n + 1) = gen (if Even n then a else b) * altWord a b n := rfl

private lemma val_altWord_succ {a b : Fin D} (hab : a ≠ b) :
    ∀ n : ℕ, (altWord a b (n + 1)).val = (if Even n then a else b) :: (altWord a b n).val
  | 0 => by simp [altWord_succ]
  | n + 1 => by
    have hprev := val_altWord_succ hab n
    have hne : (if Even (n + 1) then a else b) ≠ (if Even n then a else b) := by
      by_cases hn : Even n
      · have hn' : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simpa [hn, hn'] using hab.symm
      · have hn' : Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simpa [hn, hn'] using hab
    rw [altWord_succ, gen_mul_eq_consStep]
    rcases hw : altWord a b (n + 1) with ⟨l, hl⟩
    rw [hw] at hprev; subst hprev
    exact consStep_cons_ne hne hl

/-- When `a ≠ b`, the alternating word `altWord a b n` has exact list length `n`. -/
theorem length_val_altWord {a b : Fin D} (hab : a ≠ b) :
    ∀ n : ℕ, (altWord a b n).val.length = n
  | 0 => rfl
  | n + 1 => by rw [val_altWord_succ hab n, List.length_cons, length_val_altWord hab n]

/-- When `a ≠ b`, the alternating word sequence `altWord a b : ℕ → ReducedInvWord D` is
injective. -/
theorem altWord_injective {a b : Fin D} (hab : a ≠ b) : Injective (altWord a b) := fun _ _ h ↦ by
  simpa [length_val_altWord hab] using congrArg (fun w : ReducedInvWord D ↦ w.val.length) h

end GroupStructure

end ReducedInvWord

/-- For every `D ≥ 2`, the free product group `ReducedInvWord D` is infinite. -/
theorem infinite_reducedInvWord {D : ℕ} (hD : 2 ≤ D) : Infinite (ReducedInvWord D) := by
  let a : Fin D := ⟨0, by omega⟩
  let b : Fin D := ⟨1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; norm_num [a, b] at this
  exact Infinite.of_injective (ReducedInvWord.altWord a b) (ReducedInvWord.altWord_injective hab)

/-! ### Fair Bernoulli product probability space and shift action -/

section BernoulliShift

/-- Fair Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

theorem fairBoolMeasure_def :
    fairBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := rfl

@[simp, grind =]
theorem fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [fairBoolMeasure_def]

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    simp only [fairBoolMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Fair Bernoulli product probability measure on `ReducedInvWord D → Bool`. -/
noncomputable def bernoulliWordMeasure (D : ℕ) : Measure (ReducedInvWord D → Bool) :=
  Measure.infinitePi (fun _ : ReducedInvWord D ↦ fairBoolMeasure)

theorem bernoulliWordMeasure_def (D : ℕ) :
    bernoulliWordMeasure D = Measure.infinitePi (fun _ : ReducedInvWord D ↦ fairBoolMeasure) := rfl

/-- `bernoulliWordMeasure D` is a probability measure on `ReducedInvWord D → Bool`. -/
instance instIsProbabilityMeasureBernoulliWordMeasure (D : ℕ) :
    IsProbabilityMeasure (bernoulliWordMeasure D) := by
  rw [bernoulliWordMeasure_def]; infer_instance

/-- Left Bernoulli shift of a configuration `x : ReducedInvWord D → Bool` by
`g : ReducedInvWord D`. -/
def bernoulliShift {D : ℕ} (g : ReducedInvWord D) (x : ReducedInvWord D → Bool) :
    ReducedInvWord D → Bool := fun w ↦ x (g⁻¹ * w)

theorem bernoulliShift_def {D : ℕ} (g : ReducedInvWord D) (x : ReducedInvWord D → Bool) :
    bernoulliShift g x = fun w ↦ x (g⁻¹ * w) := rfl

@[simp, grind =] theorem bernoulliShift_apply {D : ℕ} (g : ReducedInvWord D)
    (x : ReducedInvWord D → Bool) (w : ReducedInvWord D) :
    bernoulliShift g x w = x (g⁻¹ * w) := rfl

@[simp, grind =] theorem bernoulliShift_one {D : ℕ} (x : ReducedInvWord D → Bool) :
    bernoulliShift (1 : ReducedInvWord D) x = x := by ext w; simp [bernoulliShift_apply]

/-- Composition law for the left Bernoulli shift action. -/
theorem bernoulliShift_mul {D : ℕ} (g h : ReducedInvWord D) (x : ReducedInvWord D → Bool) :
    bernoulliShift (g * h) x = bernoulliShift g (bernoulliShift h x) := by
  ext w; simp [bernoulliShift_apply, mul_assoc]

/-- Each Bernoulli shift `bernoulliShift g` is measurable. -/
theorem measurable_bernoulliShift {D : ℕ} (g : ReducedInvWord D) :
    Measurable (bernoulliShift g) :=
  Measurable.of_eval fun w ↦ measurable_pi_apply (g⁻¹ * w)

/-- Each Bernoulli shift `bernoulliShift g` preserves `bernoulliWordMeasure D`. -/
theorem measurePreserving_bernoulliShift {D : ℕ} (g : ReducedInvWord D) :
    MeasurePreserving (bernoulliShift g) (bernoulliWordMeasure D) (bernoulliWordMeasure D) := by
  refine ⟨measurable_bernoulliShift g, ?_⟩
  have heq : bernoulliShift g =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ReducedInvWord D ↦ Bool) (Equiv.mulLeft g)) := by
    ext x w
    have hw : Equiv.mulLeft g (g⁻¹ * w) = w := mul_inv_cancel_left g w
    simpa [bernoulliShift_apply, hw] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ReducedInvWord D ↦ Bool)
        (Equiv.mulLeft g) x (g⁻¹ * w)).symm
  rw [bernoulliWordMeasure_def, heq]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ReducedInvWord D ↦ fairBoolMeasure)
    (Equiv.mulLeft g)

end BernoulliShift

/-! ### Full-measure free part of the Bernoulli shift -/

section BernoulliFreePart

/-- The free part of the Bernoulli shift on `ReducedInvWord D → Bool`: configurations with trivial
stabilizer under `bernoulliShift`. -/
def bernoulliFreePart (D : ℕ) : Set (ReducedInvWord D → Bool) :=
  {x | ∀ g : ReducedInvWord D, g ≠ 1 → bernoulliShift g x ≠ x}

theorem bernoulliFreePart_def (D : ℕ) :
    bernoulliFreePart D = {x | ∀ g : ReducedInvWord D, g ≠ 1 → bernoulliShift g x ≠ x} := rfl

@[simp, grind =] theorem mem_bernoulliFreePart_iff {D : ℕ} {x : ReducedInvWord D → Bool} :
    x ∈ bernoulliFreePart D ↔ ∀ g : ReducedInvWord D, g ≠ 1 → bernoulliShift g x ≠ x := Iff.rfl

/-- `bernoulliFreePart D` is a measurable (Borel) subset of `ReducedInvWord D → Bool`. -/
theorem measurableSet_bernoulliFreePart (D : ℕ) : MeasurableSet (bernoulliFreePart D) := by
  have heq : bernoulliFreePart D =
      ⋂ g : ReducedInvWord D, ⋂ (_ : g ≠ 1),
        ⋃ w : ReducedInvWord D, {x : ReducedInvWord D → Bool | x (g⁻¹ * w) ≠ x w} := by
    ext x
    simp only [mem_bernoulliFreePart_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine forall_congr' fun g ↦ imp_congr_right fun _ ↦
      ⟨fun hne ↦ by by_contra hall; push Not at hall; exact hne (funext hall),
        fun ⟨w, hw⟩ heq ↦ hw (congrFun heq w)⟩
  rw [heq]
  exact MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun w ↦
    (measurableSet_eq_fun (measurable_pi_apply (g⁻¹ * w)) (measurable_pi_apply w)).compl

/-- Shifting preserves membership in `bernoulliFreePart D`. -/
theorem bernoulliShift_mem_freePart_iff {D : ℕ} (g : ReducedInvWord D)
    {x : ReducedInvWord D → Bool} :
    bernoulliShift g x ∈ bernoulliFreePart D ↔ x ∈ bernoulliFreePart D := by
  have hfwd : ∀ (a : ReducedInvWord D) (y : ReducedInvWord D → Bool),
      y ∈ bernoulliFreePart D → bernoulliShift a y ∈ bernoulliFreePart D := by
    intro a y hy h hh hfix
    have hconj_ne : a⁻¹ * h * a ≠ 1 := fun hc ↦ by
      have h1 : h * a = a := by simpa [mul_assoc] using congrArg (a * ·) hc
      exact hh (mul_right_cancel (h1.trans (one_mul a).symm))
    have hconj_fix : bernoulliShift (a⁻¹ * h * a) y = y := by
      rw [bernoulliShift_mul, bernoulliShift_mul, hfix, ← bernoulliShift_mul, inv_mul_cancel,
        bernoulliShift_one]
    exact hy (a⁻¹ * h * a) hconj_ne hconj_fix
  refine ⟨fun h ↦ ?_, hfwd g x⟩
  have h' := hfwd g⁻¹ (bernoulliShift g x) h
  rwa [← bernoulliShift_mul, inv_mul_cancel, bernoulliShift_one] at h'

private lemma exists_disjoint_shift_tuple {D : ℕ} (hD : 2 ≤ D) {g : ReducedInvWord D} (hg : g ≠ 1) :
    ∀ N : ℕ, ∃ f : Fin N → ReducedInvWord D, Injective f ∧ ∀ i j : Fin N, f i ≠ g⁻¹ * f j
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | N + 1 => by
    classical
    obtain ⟨f, hf_inj, hf_disj⟩ := exists_disjoint_shift_tuple hD hg N
    have : Infinite (ReducedInvWord D) := infinite_reducedInvWord hD
    let forbidden : Finset (ReducedInvWord D) :=
      Finset.univ.image f ∪ Finset.univ.image (fun k ↦ g⁻¹ * f k) ∪
        Finset.univ.image (fun k ↦ g * f k)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset forbidden
    have hw_f : ∀ k : Fin N, w ≠ f k := fun k h ↦ hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)))
    have hw_inv : ∀ k : Fin N, w ≠ g⁻¹ * f k := fun k h ↦ hw (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)))
    have hw_mul : ∀ k : Fin N, w ≠ g * f k := fun k h ↦
      hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩))
    refine ⟨Fin.cons w f, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro hij; exact False.elim (hw_f j' (by simpa using hij))
      · intro hij; exact False.elim (hw_f i' (by simpa using hij.symm))
      · intro hij; exact congrArg Fin.succ (hf_inj (by simpa using hij))
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h0
        simp only [Fin.cons_zero] at h0
        exact hg (inv_eq_one.mp (mul_right_cancel (b := w) (h0.symm.trans (one_mul w).symm)))
      · simpa using hw_inv j'
      · intro h1
        exact hw_mul i' (by simpa [mul_assoc] using (congrArg (g * ·) h1).symm)
      · simpa using hf_disj i' j'

/-- For `D ≥ 2` and any non-identity `g : ReducedInvWord D`, the fixed-point locus of
`bernoulliShift g` has `bernoulliWordMeasure D` measure zero. -/
theorem bernoulliWordMeasure_fixedPoints_eq_zero {D : ℕ} (hD : 2 ≤ D)
    {g : ReducedInvWord D} (hg : g ≠ 1) :
    bernoulliWordMeasure D {x : ReducedInvWord D → Bool | bernoulliShift g x = x} = 0 := by
  classical
  have hle : ∀ N : ℕ,
      bernoulliWordMeasure D {x : ReducedInvWord D → Bool | bernoulliShift g x = x} ≤
        (2⁻¹ : ℝ≥0∞) ^ N := fun N ↦ by
    obtain ⟨f, hf_inj, hf_disj⟩ := exists_disjoint_shift_tuple hD hg N
    let φ : Fin N ⊕ Fin N → ReducedInvWord D := Sum.elim f (fun k ↦ g⁻¹ * f k)
    have hφ_inj : Injective φ := fun p q hpq ↦ by
      cases p <;> cases q
      · exact congrArg Sum.inl (hf_inj hpq)
      · exact False.elim (hf_disj _ _ hpq)
      · exact False.elim (hf_disj _ _ hpq.symm)
      · exact congrArg Sum.inr (hf_inj (mul_left_cancel hpq))
    let U : Finset (ReducedInvWord D) := Finset.univ.image φ
    have hU_card : U.card = N + N := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]
    let box : (Fin N → Bool) → Set (ReducedInvWord D → Bool) := fun b ↦
      (U : Set (ReducedInvWord D)).pi fun w ↦
        if h : ∃ p : Fin N ⊕ Fin N, φ p = w then {Sum.elim b b h.choose} else Set.univ
    have hsub : {x : ReducedInvWord D → Bool | bernoulliShift g x = x} ⊆
        ⋃ b : Fin N → Bool, box b := fun x hx ↦ by
      refine Set.mem_iUnion.mpr ⟨fun k ↦ x (f k), fun w hw ↦ ?_⟩
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw
      have hex : ∃ q : Fin N ⊕ Fin N, φ q = φ p := ⟨p, rfl⟩
      have hchoose : hex.choose = p := hφ_inj hex.choose_spec
      simp only [hex, ↓reduceDIte, hchoose, Set.mem_singleton_iff]
      cases p with
      | inl k => rfl
      | inr k => simpa [φ, bernoulliShift_apply] using congrFun hx (f k)
    have hbox : ∀ b : Fin N → Bool,
        bernoulliWordMeasure D (box b) = (2⁻¹ : ℝ≥0∞) ^ (N + N) := fun b ↦ by
      rw [bernoulliWordMeasure_def, Measure.infinitePi_pi]
      · have hprod : ∀ w ∈ U, fairBoolMeasure (if h : ∃ p : Fin N ⊕ Fin N, φ p = w then
            {Sum.elim b b h.choose} else Set.univ) = (2⁻¹ : ℝ≥0∞) := fun w hw ↦ by
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw
          have hex : ∃ q : Fin N ⊕ Fin N, φ q = φ p := ⟨p, rfl⟩
          simp [hex]
        rw [Finset.prod_congr rfl hprod, Finset.prod_const, hU_card]
      · intro w _; split_ifs; exacts [measurableSet_singleton _, MeasurableSet.univ]
    calc bernoulliWordMeasure D {x : ReducedInvWord D → Bool | bernoulliShift g x = x}
        ≤ bernoulliWordMeasure D (⋃ b : Fin N → Bool, box b) := measure_mono hsub
      _ ≤ ∑ b : Fin N → Bool, bernoulliWordMeasure D (box b) := measure_iUnion_fintype_le _ _
      _ = ∑ _b : Fin N → Bool, (2⁻¹ : ℝ≥0∞) ^ (N + N) := by simp_rw [hbox]
      _ = (2 : ℝ≥0∞) ^ N * (2⁻¹ : ℝ≥0∞) ^ (N + N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2⁻¹ : ℝ≥0∞) ^ N := by
        rw [pow_add, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hle) zero_le

/-- For every `D ≥ 2`, the free part `bernoulliFreePart D` has probability $1$ under
`bernoulliWordMeasure D`. -/
theorem bernoulliWordMeasure_freePart_eq_one {D : ℕ} (hD : 2 ≤ D) :
    bernoulliWordMeasure D (bernoulliFreePart D) = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_bernoulliFreePart D)]
  have hcompl : (bernoulliFreePart D)ᶜ =
      ⋃ g : ReducedInvWord D, ⋃ (_ : g ≠ 1),
        {x : ReducedInvWord D → Bool | bernoulliShift g x = x} := by
    ext x; simp [bernoulliFreePart_def]
  rw [hcompl]
  exact measure_iUnion_null fun g ↦ measure_iUnion_null fun hg ↦
    bernoulliWordMeasure_fixedPoints_eq_zero hD hg

end BernoulliFreePart

/-! ### The $D$-regular Bernoulli tree graphing and Borel matching decomposition -/

section BernoulliTreeGraphing

/-- The vertex space of the $D$-regular Bernoulli tree graphing: the free part of the Bernoulli
shift on `ReducedInvWord D → Bool`. -/
abbrev BernoulliTreeSpace (D : ℕ) : Type :=
  {x : ReducedInvWord D → Bool // x ∈ bernoulliFreePart D}

/-- `BernoulliTreeSpace D` is a standard Borel space, being a Borel subset of the countable product
`ReducedInvWord D → Bool`. -/
instance instStandardBorelSpaceBernoulliTreeSpace (D : ℕ) :
    StandardBorelSpace (BernoulliTreeSpace D) :=
  (measurableSet_bernoulliFreePart D).standardBorel

/-- Probability measure on `BernoulliTreeSpace D` obtained by restricting `bernoulliWordMeasure D`
to the full-measure Borel subspace `bernoulliFreePart D`. -/
noncomputable def bernoulliTreeMeasure (D : ℕ) : Measure (BernoulliTreeSpace D) :=
  (bernoulliWordMeasure D).comap Subtype.val

theorem bernoulliTreeMeasure_def (D : ℕ) :
    bernoulliTreeMeasure D = (bernoulliWordMeasure D).comap Subtype.val := rfl

/-- Evaluation of `bernoulliTreeMeasure D` on any subset of `BernoulliTreeSpace D`. -/
theorem bernoulliTreeMeasure_apply (D : ℕ) (s : Set (BernoulliTreeSpace D)) :
    bernoulliTreeMeasure D s = bernoulliWordMeasure D (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_bernoulliFreePart D)).comap_apply
    (bernoulliWordMeasure D) s

/-- For every `D ≥ 2`, `bernoulliTreeMeasure D` is a probability measure on
`BernoulliTreeSpace D`. -/
theorem isProbabilityMeasure_bernoulliTreeMeasure {D : ℕ} (hD : 2 ≤ D) :
    IsProbabilityMeasure (bernoulliTreeMeasure D) :=
  ⟨by rw [bernoulliTreeMeasure_apply, Set.image_univ, Subtype.range_coe,
    bernoulliWordMeasure_freePart_eq_one hD]⟩

/-- Left action of `ReducedInvWord D` on `BernoulliTreeSpace D` by restricting `bernoulliShift`. -/
def bernoulliTreeAction {D : ℕ} (g : ReducedInvWord D) (x : BernoulliTreeSpace D) :
    BernoulliTreeSpace D :=
  ⟨bernoulliShift g x.1, (bernoulliShift_mem_freePart_iff g).mpr x.2⟩

theorem bernoulliTreeAction_def {D : ℕ} (g : ReducedInvWord D) (x : BernoulliTreeSpace D) :
    bernoulliTreeAction g x =
      ⟨bernoulliShift g x.1, (bernoulliShift_mem_freePart_iff g).mpr x.2⟩ := rfl

@[simp, grind =] theorem val_bernoulliTreeAction {D : ℕ} (g : ReducedInvWord D)
    (x : BernoulliTreeSpace D) : (bernoulliTreeAction g x).1 = bernoulliShift g x.1 := rfl

@[simp, grind =] theorem bernoulliTreeAction_one {D : ℕ} (x : BernoulliTreeSpace D) :
    bernoulliTreeAction (1 : ReducedInvWord D) x = x := by
  ext w; simp [val_bernoulliTreeAction]

/-- Group-action composition law for `bernoulliTreeAction`. -/
theorem bernoulliTreeAction_mul {D : ℕ} (g h : ReducedInvWord D) (x : BernoulliTreeSpace D) :
    bernoulliTreeAction (g * h) x = bernoulliTreeAction g (bernoulliTreeAction h x) :=
  Subtype.ext (bernoulliShift_mul g h x.1)

/-- Freeness of `bernoulliTreeAction`: `g` fixes `x` if and only if `g = 1`. -/
theorem bernoulliTreeAction_eq_self_iff {D : ℕ} {g : ReducedInvWord D} {x : BernoulliTreeSpace D} :
    bernoulliTreeAction g x = x ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bernoulliTreeAction_one x⟩
  by_contra hne
  exact x.2 g hne (congrArg Subtype.val h)

/-- Orbit injectivity of `bernoulliTreeAction`: two group elements send `x` to the same point if
and only if they are equal. -/
theorem bernoulliTreeAction_eq_iff {D : ℕ} {g₁ g₂ : ReducedInvWord D} {x : BernoulliTreeSpace D} :
    bernoulliTreeAction g₁ x = bernoulliTreeAction g₂ x ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : bernoulliTreeAction (g₂⁻¹ * g₁) x = x := by
    rw [bernoulliTreeAction_mul, h, ← bernoulliTreeAction_mul, inv_mul_cancel,
      bernoulliTreeAction_one]
  exact (inv_mul_eq_one.mp (bernoulliTreeAction_eq_self_iff.mp h1)).symm

/-- Each shift `bernoulliTreeAction g` is measurable on `BernoulliTreeSpace D`. -/
theorem measurable_bernoulliTreeAction {D : ℕ} (g : ReducedInvWord D) :
    Measurable (bernoulliTreeAction g) :=
  ((measurable_bernoulliShift g).comp measurable_subtype_coe).subtype_mk

/-- Each shift `bernoulliTreeAction g` preserves `bernoulliTreeMeasure D`. -/
theorem measurePreserving_bernoulliTreeAction {D : ℕ} (g : ReducedInvWord D) :
    MeasurePreserving (bernoulliTreeAction g)
      (bernoulliTreeMeasure D) (bernoulliTreeMeasure D) := by
  refine ⟨measurable_bernoulliTreeAction g, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_bernoulliTreeAction g) hs,
    bernoulliTreeMeasure_apply, bernoulliTreeMeasure_apply]
  have himg : Subtype.val '' (bernoulliTreeAction g ⁻¹' s) =
      bernoulliShift g ⁻¹' (Subtype.val '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨x, hxs, hx⟩ ↦ ⟨bernoulliTreeAction g x, hxs, hx ▸ rfl⟩, fun ⟨z, hzs, hzy⟩ ↦ ?_⟩
    have hy_free : y ∈ bernoulliFreePart D := (bernoulliShift_mem_freePart_iff g).mp (hzy ▸ z.2)
    refine ⟨⟨y, hy_free⟩, ?_, rfl⟩
    have hact : bernoulliTreeAction g ⟨y, hy_free⟩ = z := Subtype.ext hzy.symm
    rwa [hact]
  rw [himg]
  exact (measurePreserving_bernoulliShift g).measure_preimage
    ((MeasurableEmbedding.subtype_coe (measurableSet_bernoulliFreePart D)).measurableSet_image.mpr
      hs).nullMeasurableSet

/-- The $i$-th involutive generator step on `BernoulliTreeSpace D`. -/
def bernoulliTreeStep {D : ℕ} (i : Fin D) (x : BernoulliTreeSpace D) : BernoulliTreeSpace D :=
  bernoulliTreeAction (ReducedInvWord.gen i) x

theorem bernoulliTreeStep_def {D : ℕ} (i : Fin D) (x : BernoulliTreeSpace D) :
    bernoulliTreeStep i x = bernoulliTreeAction (ReducedInvWord.gen i) x := rfl

/-- Each generator step `bernoulliTreeStep i` is an involution. -/
theorem bernoulliTreeStep_involutive {D : ℕ} (i : Fin D) :
    Involutive (bernoulliTreeStep i) := fun x ↦ by
  rw [bernoulliTreeStep_def, bernoulliTreeStep_def, ← bernoulliTreeAction_mul,
    ReducedInvWord.gen_mul_gen_self, bernoulliTreeAction_one]

/-- No generator step `bernoulliTreeStep i` has a fixed point in `BernoulliTreeSpace D`. -/
theorem bernoulliTreeStep_ne_self {D : ℕ} (i : Fin D) (x : BernoulliTreeSpace D) :
    bernoulliTreeStep i x ≠ x := fun h ↦
  ReducedInvWord.gen_ne_one i (bernoulliTreeAction_eq_self_iff.mp h)

/-- Distinct generator steps move every point of `BernoulliTreeSpace D` to distinct neighbors. -/
theorem bernoulliTreeStep_inj_letter {D : ℕ} {i j : Fin D} {x : BernoulliTreeSpace D}
    (h : bernoulliTreeStep i x = bernoulliTreeStep j x) : i = j :=
  ReducedInvWord.gen_injective (bernoulliTreeAction_eq_iff.mp h)

/-- Each generator step `bernoulliTreeStep i` is measurable. -/
theorem measurable_bernoulliTreeStep {D : ℕ} (i : Fin D) : Measurable (bernoulliTreeStep i) :=
  measurable_bernoulliTreeAction (ReducedInvWord.gen i)

/-- Each generator step `bernoulliTreeStep i` preserves `bernoulliTreeMeasure D`. -/
theorem measurePreserving_bernoulliTreeStep {D : ℕ} (i : Fin D) :
    MeasurePreserving (bernoulliTreeStep i) (bernoulliTreeMeasure D) (bernoulliTreeMeasure D) :=
  measurePreserving_bernoulliTreeAction (ReducedInvWord.gen i)

/-- The $D$-regular Bernoulli tree simple graph on `BernoulliTreeSpace D`: `x` and `y` are adjacent
if and only if `y = bernoulliTreeStep i x` for some generator index `i : Fin D`. -/
def bernoulliTreeGraph (D : ℕ) : SimpleGraph (BernoulliTreeSpace D) where
  Adj x y := ∃ i : Fin D, bernoulliTreeStep i x = y
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, by rw [← h, bernoulliTreeStep_involutive i]⟩⟩
  loopless := ⟨fun x ⟨i, h⟩ ↦ bernoulliTreeStep_ne_self i x h⟩

theorem bernoulliTreeGraph_def (D : ℕ) :
    bernoulliTreeGraph D =
      { Adj := fun x y ↦ ∃ i : Fin D, bernoulliTreeStep i x = y
        symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, by rw [← h, bernoulliTreeStep_involutive i]⟩⟩
        loopless := ⟨fun x ⟨i, h⟩ ↦ bernoulliTreeStep_ne_self i x h⟩ } := rfl

@[simp, grind =] theorem bernoulliTreeGraph_adj_iff {D : ℕ} {x y : BernoulliTreeSpace D} :
    (bernoulliTreeGraph D).Adj x y ↔ ∃ i : Fin D, bernoulliTreeStep i x = y := Iff.rfl

/-- The neighbor set of `x` in `bernoulliTreeGraph D` is the range of `i ↦ bernoulliTreeStep i x`.
-/
theorem neighborSet_bernoulliTreeGraph (D : ℕ) (x : BernoulliTreeSpace D) :
    (bernoulliTreeGraph D).neighborSet x = Set.range (fun i : Fin D ↦ bernoulliTreeStep i x) := by
  ext y; simp [SimpleGraph.mem_neighborSet, bernoulliTreeGraph_adj_iff]

/-- Every vertex of `bernoulliTreeGraph D` has exact degree `D`. -/
theorem encard_neighborSet_bernoulliTreeGraph (D : ℕ) (x : BernoulliTreeSpace D) :
    ((bernoulliTreeGraph D).neighborSet x).encard = D := by
  have hinj : Injective (fun i : Fin D ↦ bernoulliTreeStep i x) :=
    fun _ _ h ↦ bernoulliTreeStep_inj_letter h
  rw [neighborSet_bernoulliTreeGraph, hinj.encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- `bernoulliTreeGraph D` has uniformly bounded degree `D`. -/
theorem hasBoundedDegree_bernoulliTreeGraph (D : ℕ) : (bernoulliTreeGraph D).HasBoundedDegree D :=
  fun x ↦ (encard_neighborSet_bernoulliTreeGraph D x).le

/-- The $i$-th symmetric Borel matching `{(x, y) | bernoulliTreeStep i x = y}` inside
`bernoulliTreeGraph D`. -/
def bernoulliTreeMatching (D : ℕ) (i : Fin D) :
    Set (BernoulliTreeSpace D × BernoulliTreeSpace D) :=
  {p | bernoulliTreeStep i p.1 = p.2}

theorem bernoulliTreeMatching_def (D : ℕ) (i : Fin D) :
    bernoulliTreeMatching D i = {p | bernoulliTreeStep i p.1 = p.2} := rfl

@[simp, grind =] theorem mem_bernoulliTreeMatching_iff {D : ℕ} {i : Fin D}
    {p : BernoulliTreeSpace D × BernoulliTreeSpace D} :
    p ∈ bernoulliTreeMatching D i ↔ bernoulliTreeStep i p.1 = p.2 := Iff.rfl

/-- Each matching `bernoulliTreeMatching D i` is a Borel subset of the product space. -/
theorem measurableSet_bernoulliTreeMatching (D : ℕ) (i : Fin D) :
    MeasurableSet (bernoulliTreeMatching D i) :=
  measurableSet_eq_fun ((measurable_bernoulliTreeStep i).comp measurable_fst) measurable_snd

/-- The union of the $D$ matchings `bernoulliTreeMatching D i` equals
`(bernoulliTreeGraph D).adjSet`. -/
theorem iUnion_bernoulliTreeMatching_eq_adjSet (D : ℕ) :
    (⋃ i : Fin D, bernoulliTreeMatching D i) = (bernoulliTreeGraph D).adjSet := by
  ext ⟨x, y⟩
  simp [SimpleGraph.mem_adjSet, bernoulliTreeGraph_adj_iff, mem_bernoulliTreeMatching_iff]

/-- `bernoulliTreeGraph D` is a Borel graph on `BernoulliTreeSpace D`. -/
theorem isBorelGraph_bernoulliTreeGraph (D : ℕ) : (bernoulliTreeGraph D).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have heq : {p : BernoulliTreeSpace D × BernoulliTreeSpace D |
      (bernoulliTreeGraph D).Adj p.1 p.2} = ⋃ i : Fin D, bernoulliTreeMatching D i :=
    (iUnion_bernoulliTreeMatching_eq_adjSet D).symm
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_bernoulliTreeMatching D)

private noncomputable def walkLetters {D : ℕ} :
    ∀ {u v : BernoulliTreeSpace D}, (bernoulliTreeGraph D).Walk u v → List (Fin D)
  | _, _, .nil => []
  | _, _, .cons h q => h.choose :: walkLetters q

private lemma bernoulliTreeAction_walkLetters_reverse {D : ℕ} :
    ∀ {u v : BernoulliTreeSpace D} (p : (bernoulliTreeGraph D).Walk u v),
      bernoulliTreeAction ((walkLetters p).reverse.foldr ReducedInvWord.consStep 1) u = v
  | u, _, .nil => bernoulliTreeAction_one u
  | a, _, .cons (v := b) h q => by
    have hstep : bernoulliTreeAction (ReducedInvWord.gen h.choose) a = b := h.choose_spec
    rw [walkLetters, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      ← ReducedInvWord.gen_mul_eq_consStep, mul_one, ReducedInvWord.foldr_consStep_eq_mul,
      bernoulliTreeAction_mul, hstep, bernoulliTreeAction_walkLetters_reverse q]

private lemma isChain_walkLetters_of_isTrail {D : ℕ} :
    ∀ {u v : BernoulliTreeSpace D} (p : (bernoulliTreeGraph D).Walk u v),
      p.IsTrail → (walkLetters p).IsChain (· ≠ ·)
  | _, _, .nil, _ => List.isChain_nil
  | _, _, .cons _ .nil, _ => List.isChain_singleton _
  | a, _, .cons (v := b) h₁ (.cons (v := c) h₂ q), ht => by
    rw [walkLetters, walkLetters, List.isChain_cons_cons]
    refine ⟨fun heq ↦ ?_, isChain_walkLetters_of_isTrail (.cons h₂ q) ht.of_cons⟩
    let i₁ : Fin D := h₁.choose
    have hb : bernoulliTreeStep i₁ a = b := h₁.choose_spec
    have hc : bernoulliTreeStep i₁ b = c := by simpa [i₁, heq] using h₂.choose_spec
    have hca : c = a := by
      calc c = bernoulliTreeStep i₁ b := hc.symm
        _ = bernoulliTreeStep i₁ (bernoulliTreeStep i₁ a) := congrArg (bernoulliTreeStep i₁) hb.symm
        _ = a := bernoulliTreeStep_involutive i₁ a
    have hmem : s(a, b) ∈ (Walk.cons h₂ q).edges := by simp [hca, Sym2.eq_swap]
    have hnd := ht.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnd
    exact hnd.1 hmem

/-- Every connected component of `bernoulliTreeGraph D` is acyclic (a $D$-regular tree). -/
theorem isAcyclic_bernoulliTreeGraph (D : ℕ) : (bernoulliTreeGraph D).IsAcyclic := by
  intro v c hc
  have hrev : (walkLetters c).reverse.IsChain (· ≠ ·) :=
    List.isChain_reverse.mpr ((isChain_walkLetters_of_isTrail c hc.isTrail).imp fun _ _ h ↦ h.symm)
  let w : ReducedInvWord D := ⟨(walkLetters c).reverse, hrev⟩
  have hfix : bernoulliTreeAction w v = v := by
    have hact := bernoulliTreeAction_walkLetters_reverse c
    have hw : (walkLetters c).reverse.foldr ReducedInvWord.consStep 1 = w :=
      ReducedInvWord.foldr_consStep_val_one w
    rwa [hw] at hact
  have hw1 : w = 1 := bernoulliTreeAction_eq_self_iff.mp hfix
  have hnil : walkLetters c = [] := List.reverse_eq_nil_iff.mp (congrArg ReducedInvWord.val hw1)
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons _ _ => simp [walkLetters] at hnil

private lemma encard_neighborSet_inter_eq_sum_indicator {D : ℕ}
    (B : Set (BernoulliTreeSpace D)) (x : BernoulliTreeSpace D) :
    ((bernoulliTreeGraph D).neighborSet x ∩ B).encard.toENNReal =
      ∑ i : Fin D, Set.indicator (bernoulliTreeStep i ⁻¹' B) 1 x := by
  classical
  have himg : (bernoulliTreeGraph D).neighborSet x ∩ B =
      (fun i : Fin D ↦ bernoulliTreeStep i x) '' {i : Fin D | bernoulliTreeStep i x ∈ B} := by
    ext y
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, bernoulliTreeGraph_adj_iff,
      Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨i, hi⟩, hyB⟩ ↦ ⟨i, hi ▸ hyB, hi⟩, fun ⟨i, hiB, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hiB⟩⟩
  have hinj : Injective (fun i : Fin D ↦ bernoulliTreeStep i x) :=
    fun _ _ h ↦ bernoulliTreeStep_inj_letter h
  have hfin : {i : Fin D | bernoulliTreeStep i x ∈ B} =
      ↑(Finset.univ.filter fun i : Fin D ↦ bernoulliTreeStep i x ∈ B) := by ext i; simp
  rw [himg, hinj.injOn.encard_image, hfin, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : bernoulliTreeStep i x ∈ B <;> simp [hi]

/-- The $D$-regular Bernoulli tree graphing on the standard Borel probability space
`(BernoulliTreeSpace D, bernoulliTreeMeasure D)` for any `D ≥ 2`. -/
noncomputable def bernoulliTreeGraphing (D : ℕ) (hD : 2 ≤ D) :
    Graphing (BernoulliTreeSpace D) where
  graph := bernoulliTreeGraph D
  measure := bernoulliTreeMeasure D
  isProbabilityMeasure := isProbabilityMeasure_bernoulliTreeMeasure hD
  isBorelGraph := isBorelGraph_bernoulliTreeGraph D
  exists_hasBoundedDegree := ⟨D, hasBoundedDegree_bernoulliTreeGraph D⟩
  measure_preserving := by
    intro A B hA hB
    have hcalc : ∀ {U V : Set (BernoulliTreeSpace D)}, MeasurableSet U → MeasurableSet V →
        ∫⁻ x in U, ((bernoulliTreeGraph D).neighborSet x ∩ V).encard.toENNReal
            ∂(bernoulliTreeMeasure D) =
          ∑ i : Fin D, bernoulliTreeMeasure D (U ∩ bernoulliTreeStep i ⁻¹' V) := by
      intro U V hU hV
      simp_rw [encard_neighborSet_inter_eq_sum_indicator V]
      rw [lintegral_finsetSum _ fun i _ ↦
        measurable_one.indicator (hV.preimage (measurable_bernoulliTreeStep i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_indicator (hV.preimage (measurable_bernoulliTreeStep i))]
      simp only [Pi.one_apply, setLIntegral_one,
        Measure.restrict_apply (hV.preimage (measurable_bernoulliTreeStep i)), Set.inter_comm]
    rw [hcalc hA hB, hcalc hB hA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpre : bernoulliTreeStep i ⁻¹' (B ∩ bernoulliTreeStep i ⁻¹' A) =
        A ∩ bernoulliTreeStep i ⁻¹' B := by
      ext x; simp [bernoulliTreeStep_involutive i x, and_comm]
    rw [← hpre]
    exact (measurePreserving_bernoulliTreeStep i).measure_preimage
      (hB.inter (hA.preimage (measurable_bernoulliTreeStep i))).nullMeasurableSet

@[simp, grind =] theorem bernoulliTreeGraphing_graph (D : ℕ) (hD : 2 ≤ D) :
    (bernoulliTreeGraphing D hD).graph = bernoulliTreeGraph D := rfl

@[simp, grind =] theorem bernoulliTreeGraphing_measure (D : ℕ) (hD : 2 ≤ D) :
    (bernoulliTreeGraphing D hD).measure = bernoulliTreeMeasure D := rfl

/-- Every vertex of `bernoulliTreeGraphing D hD` has degree `D`. -/
@[simp, grind =] theorem bernoulliTreeGraphing_deg (D : ℕ) (hD : 2 ≤ D) (x : BernoulliTreeSpace D) :
    (bernoulliTreeGraphing D hD).deg x = D := by
  have h := (bernoulliTreeGraphing D hD).encard_neighborSet_eq_coe_deg x
  rw [bernoulliTreeGraphing_graph, encard_neighborSet_bernoulliTreeGraph] at h
  exact ENat.natCast_inj.mp h.symm

/-- The average degree of `bernoulliTreeGraphing D hD` equals `D`. -/
theorem bernoulliTreeGraphing_averageDegree (D : ℕ) (hD : 2 ≤ D) :
    (bernoulliTreeGraphing D hD).averageDegree = D := by
  have : IsProbabilityMeasure (bernoulliTreeMeasure D) :=
    isProbabilityMeasure_bernoulliTreeMeasure hD
  rw [Graphing.averageDegree_def]; simp_rw [bernoulliTreeGraphing_deg D hD]
  rw [integral_const]; simp

/-- Each matching `bernoulliTreeMatching D i` is a symmetric Borel edge set of
`bernoulliTreeGraphing D hD`. -/
theorem isBorelEdgeSet_bernoulliTreeMatching (D : ℕ) (hD : 2 ≤ D) (i : Fin D) :
    (bernoulliTreeGraphing D hD).IsBorelEdgeSet (bernoulliTreeMatching D i) := by
  refine ⟨measurableSet_bernoulliTreeMatching D i, fun p hp ↦ ⟨i, hp⟩, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_bernoulliTreeMatching_iff]
  exact ⟨fun h ↦ by rw [← h, bernoulliTreeStep_involutive i],
    fun h ↦ by rw [← h, bernoulliTreeStep_involutive i]⟩

/-- The $D$ matchings `bernoulliTreeMatching D i` are pairwise disjoint. -/
theorem pairwise_disjoint_bernoulliTreeMatching (D : ℕ) :
    Pairwise (Disjoint on bernoulliTreeMatching D) := by
  intro i j hij
  change Disjoint (bernoulliTreeMatching D i) (bernoulliTreeMatching D j)
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ hi hj
  exact hij (bernoulliTreeStep_inj_letter (hi.trans hj.symm))

/-- The vertical section of `bernoulliTreeMatching D i` at `x` is the singleton
`{bernoulliTreeStep i x}`. -/
theorem verticalSection_bernoulliTreeMatching (D : ℕ) (i : Fin D) (x : BernoulliTreeSpace D) :
    Descriptive.verticalSection (bernoulliTreeMatching D i) x = {bernoulliTreeStep i x} := by
  ext y; simp [Descriptive.mem_verticalSection, mem_bernoulliTreeMatching_iff, eq_comm]

/-- Every vertex has degree $1$ in each matching `bernoulliTreeMatching D i`. -/
theorem encard_verticalSection_bernoulliTreeMatching_eq_one (D : ℕ) (i : Fin D)
    (x : BernoulliTreeSpace D) :
    (Descriptive.verticalSection (bernoulliTreeMatching D i) x).encard = 1 := by
  rw [verticalSection_bernoulliTreeMatching, Set.encard_singleton]

/-- Any finite union `⋃ i ∈ I, bernoulliTreeMatching D i` is a symmetric Borel edge set of
`bernoulliTreeGraphing D hD`. -/
theorem isBorelEdgeSet_biUnion_bernoulliTreeMatching (D : ℕ) (hD : 2 ≤ D) (I : Finset (Fin D)) :
    (bernoulliTreeGraphing D hD).IsBorelEdgeSet (⋃ i ∈ I, bernoulliTreeMatching D i) := by
  have heq : (⋃ i ∈ I, bernoulliTreeMatching D i) =
      ⋃ i : {j : Fin D // j ∈ I}, bernoulliTreeMatching D i.1 := by ext p; simp
  rw [heq]
  exact (bernoulliTreeGraphing D hD).isBorelEdgeSet_iUnion fun i ↦
    isBorelEdgeSet_bernoulliTreeMatching D hD i.1

/-- Each matching `bernoulliTreeMatching D i` has unnormalized edge measure $1$. -/
theorem bernoulliTreeGraphing_unnormEdgeMeasure_matching (D : ℕ) (hD : 2 ≤ D) (i : Fin D) :
    (bernoulliTreeGraphing D hD).unnormEdgeMeasure (bernoulliTreeMatching D i) = 1 := by
  have hE := isBorelEdgeSet_bernoulliTreeMatching D hD i
  rw [(bernoulliTreeGraphing D hD).unnormEdgeMeasure_apply hE.measurableSet,
    Set.inter_eq_left.mpr hE.subset_adjSet]
  simp_rw [encard_verticalSection_bernoulliTreeMatching_eq_one, ENat.toENNReal_one,
    lintegral_const, one_mul, measure_univ]

/-- Each matching `bernoulliTreeMatching D i` has normalized edge measure $D^{-1}$. -/
theorem bernoulliTreeGraphing_edgeMeasure_matching_toReal (D : ℕ) (hD : 2 ≤ D) (i : Fin D) :
    ((bernoulliTreeGraphing D hD).edgeMeasure (bernoulliTreeMatching D i)).toReal = (D : ℝ)⁻¹ := by
  have hmul := (bernoulliTreeGraphing D hD).averageDegree_mul_edgeMeasure_toReal
    (bernoulliTreeMatching D i)
  rw [bernoulliTreeGraphing_averageDegree D hD,
    bernoulliTreeGraphing_unnormEdgeMeasure_matching D hD i, ENNReal.toReal_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- For any subset of indices `I : Finset (Fin D)` with `2 ≤ I.card`, every connected component of
the subgraphing of `bernoulliTreeGraphing D hD` on `⋃ i ∈ I, bernoulliTreeMatching D i` is
infinite. -/
theorem infinite_reachableComponent_of_two_le_card (D : ℕ) (hD : 2 ≤ D) {I : Finset (Fin D)}
    (hI : 2 ≤ I.card) (x : BernoulliTreeSpace D) :
    (((bernoulliTreeGraphing D hD).subgraphing (⋃ i ∈ I, bernoulliTreeMatching D i)
      (isBorelEdgeSet_biUnion_bernoulliTreeMatching D hD I)).graph.reachableComponent
      x).Infinite := by
  obtain ⟨a, haI, b, hbI, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  let H : SimpleGraph (BernoulliTreeSpace D) :=
    ((bernoulliTreeGraphing D hD).subgraphing (⋃ i ∈ I, bernoulliTreeMatching D i)
      (isBorelEdgeSet_biUnion_bernoulliTreeMatching D hD I)).graph
  let seq : ℕ → BernoulliTreeSpace D := fun n ↦
    bernoulliTreeAction (ReducedInvWord.altWord a b n) x
  have hseq_inj : Injective seq := fun m n hmn ↦
    ReducedInvWord.altWord_injective hab (bernoulliTreeAction_eq_iff.mp hmn)
  have hreach : ∀ n : ℕ, H.Reachable x (seq n) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      let idx : Fin D := if Even n then a else b
      have hidx : idx ∈ I := by dsimp only [idx]; split_ifs <;> assumption
      change (seq n, seq (n + 1)) ∈ ⋃ i ∈ I, bernoulliTreeMatching D i
      refine Set.mem_biUnion hidx ?_
      change bernoulliTreeStep idx (seq n) = seq (n + 1)
      simp only [seq, idx, bernoulliTreeStep_def, ReducedInvWord.altWord_succ,
        bernoulliTreeAction_mul]
  refine (Set.infinite_range_of_injective hseq_inj).mono ?_
  rintro _ ⟨n, rfl⟩; exact hreach n

/-- Every connected component of `bernoulliTreeGraph D` is infinite whenever `D ≥ 2`. -/
theorem infinite_reachableComponent_bernoulliTreeGraph (D : ℕ) (hD : 2 ≤ D)
    (x : BernoulliTreeSpace D) :
    ((bernoulliTreeGraph D).reachableComponent x).Infinite := by
  have hcard : 2 ≤ (Finset.univ : Finset (Fin D)).card := by simpa using hD
  have hle := (bernoulliTreeGraphing D hD).edgeSubgraph_le
    (⋃ i ∈ (Finset.univ : Finset (Fin D)), bernoulliTreeMatching D i)
    (isBorelEdgeSet_biUnion_bernoulliTreeMatching D hD Finset.univ)
  exact (infinite_reachableComponent_of_two_le_card D hD hcard x).mono fun _ hy ↦
    SimpleGraph.Reachable.mono hle hy

end BernoulliTreeGraphing

end Papers.arxiv_2311_03868
