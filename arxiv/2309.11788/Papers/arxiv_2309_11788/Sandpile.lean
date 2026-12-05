module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.Sandpile.Abelian
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.Kernel.ClosedClass.Basic

/-!
# Abelian Sandpile Model on Complete Graphs and the Cori–Rossin Bijection

This module specializes the Abelian sandpile and Dhar burning theory of
`PaperLib.Combinatorics.Sandpile.Abelian` to the complete sinked graph
`(⊤ : SimpleGraph (Option (Fin n)))`, adds the paper-specific ordered `List (Fin n)` toppling
sequence and arbitrary positive-distribution Markov chain equivalence bridges, and formalizes
Dhar's burning theorem (`isRecurrentConfig_iff_burning`,
`stab_add_allOnesConfig_of_isRecurrentConfig`, Theorem 5.1), minimal recurrent configurations and
canonical toppling (`canonTopp`, Proposition 5.2, Example 5.2a), and the Cori–Rossin bijection
(`coriRossinEquiv`, Theorem 5.3). All proofs rely solely on standard Lean axioms.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`),
  Section 5.1 and Section 5.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

open scoped ENNReal
open ProbabilityTheory

/-! ### Configurations, stability, toppling, and stabilisation via `Sandpile.Abelian` -/

/-- A sandpile configuration on `n` vertices assigns a nonnegative grain count to each vertex. -/
abbrev SandpileConfig (n : ℕ) : Type := Fin n → ℕ

/-- Configuration carrying a single grain at vertex `i` and zero grains elsewhere. -/
def singleGrain {n : ℕ} (i : Fin n) : SandpileConfig n :=
  Pi.single i 1

/-- Definitional unfolding of `singleGrain`. -/
theorem singleGrain_def {n : ℕ} (i : Fin n) :
    singleGrain i = Pi.single i 1 := by
  rfl

/-- Evaluation of `singleGrain` at any vertex. -/
@[simp]
theorem singleGrain_apply {n : ℕ} (i j : Fin n) :
    singleGrain i j = if j = i then 1 else 0 := by
  simp [singleGrain, Pi.single_apply]

/-- Configuration carrying a single grain at every vertex, given by `sinkNeighbors` on the complete
sinked graph `(⊤ : SimpleGraph (Option (Fin n)))`. -/
def allOnesConfig (n : ℕ) : SandpileConfig n :=
  (⊤ : SimpleGraph (Option (Fin n))).sinkNeighbors

/-- Definitional unfolding of `allOnesConfig`. -/
theorem allOnesConfig_def (n : ℕ) :
    allOnesConfig n = (⊤ : SimpleGraph (Option (Fin n))).sinkNeighbors := by
  rfl

/-- Evaluation of `allOnesConfig` at any vertex. -/
@[simp]
theorem allOnesConfig_apply {n : ℕ} (i : Fin n) :
    allOnesConfig n i = 1 := by
  simp [allOnesConfig, SimpleGraph.sinkNeighbors_apply]

/-- Summing single-grain configurations over all vertices yields `allOnesConfig`. -/
theorem sum_singleGrain (n : ℕ) :
    (∑ i : Fin n, singleGrain i) = allOnesConfig n := by
  ext j
  simp

private theorem degree_top_option_fin (n : ℕ) (x : Option (Fin n)) :
    (⊤ : SimpleGraph (Option (Fin n))).degree x = n := by
  simp

/-- Vertex `i` is stable in configuration `c` if `c i < n`. -/
def IsStableVertex {n : ℕ} (c : SandpileConfig n) (i : Fin n) : Prop :=
  c i < n

/-- Definitional unfolding of `IsStableVertex`. -/
theorem isStableVertex_def {n : ℕ} (c : SandpileConfig n) (i : Fin n) :
    IsStableVertex c i = (c i < n) := by
  rfl

/-- Vertex stability characterization. -/
@[simp]
theorem isStableVertex_iff {n : ℕ} {c : SandpileConfig n} {i : Fin n} :
    IsStableVertex c i ↔ c i < n := by
  rfl

/-- Vertex `i` is unstable in configuration `c` if `n ≤ c i`. -/
def IsUnstableVertex {n : ℕ} (c : SandpileConfig n) (i : Fin n) : Prop :=
  n ≤ c i

/-- Definitional unfolding of `IsUnstableVertex`. -/
theorem isUnstableVertex_def {n : ℕ} (c : SandpileConfig n) (i : Fin n) :
    IsUnstableVertex c i = (n ≤ c i) := by
  rfl

/-- Vertex instability characterization. -/
@[simp]
theorem isUnstableVertex_iff {n : ℕ} {c : SandpileConfig n} {i : Fin n} :
    IsUnstableVertex c i ↔ n ≤ c i := by
  rfl

/-- A configuration is stable if it is `IsSandpileStable` on the complete sinked graph
`(⊤ : SimpleGraph (Option (Fin n)))`. -/
def IsStableConfig {n : ℕ} (c : SandpileConfig n) : Prop :=
  (⊤ : SimpleGraph (Option (Fin n))).IsSandpileStable c

/-- Definitional unfolding of `IsStableConfig`. -/
theorem isStableConfig_def {n : ℕ} (c : SandpileConfig n) :
    IsStableConfig c = (⊤ : SimpleGraph (Option (Fin n))).IsSandpileStable c := by
  rfl

/-- Configuration stability characterization on `Fin n`. -/
@[simp]
theorem isStableConfig_iff {n : ℕ} {c : SandpileConfig n} :
    IsStableConfig c ↔ ∀ i : Fin n, c i < n := by
  simp [IsStableConfig, SimpleGraph.isSandpileStable_iff]

instance instDecidableIsStableConfig {n : ℕ} (c : SandpileConfig n) :
    Decidable (IsStableConfig c) :=
  decidable_of_iff (∀ i : Fin n, c i < n) isStableConfig_iff.symm

/-- The finite set of all stable configurations on `n` vertices. -/
def stableConfigs (n : ℕ) : Finset (SandpileConfig n) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range n

/-- Definitional unfolding of `stableConfigs`. -/
theorem stableConfigs_def (n : ℕ) :
    stableConfigs n = Fintype.piFinset fun _ : Fin n ↦ Finset.range n := by
  rfl

/-- Membership in `stableConfigs` characterizes `IsStableConfig`. -/
@[simp]
theorem mem_stableConfigs {n : ℕ} {c : SandpileConfig n} :
    c ∈ stableConfigs n ↔ IsStableConfig c := by
  simp [stableConfigs]

/-- Toppling operator at vertex `i` specialized from `SimpleGraph.detToppleAt` on
`(⊤ : SimpleGraph (Option (Fin n)))`: removes `n` grains from `i` and adds `1` to each `j ≠ i`. -/
def topple {n : ℕ} (i : Fin n) (c : SandpileConfig n) : SandpileConfig n :=
  (⊤ : SimpleGraph (Option (Fin n))).detToppleAt c i

/-- Definitional unfolding of `topple`. -/
theorem topple_def {n : ℕ} (i : Fin n) (c : SandpileConfig n) :
    topple i c = (⊤ : SimpleGraph (Option (Fin n))).detToppleAt c i := by
  rfl

/-- Evaluation of `topple` at any vertex. -/
@[simp]
theorem topple_apply {n : ℕ} (i : Fin n) (c : SandpileConfig n) (j : Fin n) :
    topple i c j = if j = i then c i - n else c j + 1 := by
  by_cases hj : j = i
  · simp [topple, hj]
  · rw [topple_def, (⊤ : SimpleGraph (Option (Fin n))).detToppleAt_of_ne c hj]
    simp [hj, Ne.symm hj]

/-- Algebraic expression of `topple` in terms of `singleGrain`. -/
theorem topple_eq_sub_add {n : ℕ} (i : Fin n) (c : SandpileConfig n) :
    topple i c = c - n • singleGrain i + ∑ j ∈ Finset.univ.erase i, singleGrain j := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Local diamond property via `SimpleGraph.detToppleAt_comm`: distinct unstable vertices remain
unstable after each other's toppling and their toppling operators commute. -/
theorem topple_comm_of_le {n : ℕ} {i j : Fin n} {c : SandpileConfig n}
    (hij : i ≠ j) (hi : n ≤ c i) (hj : n ≤ c j) :
    n ≤ topple i c j ∧ n ≤ topple j c i ∧ topple i (topple j c) = topple j (topple i c) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [topple] using
      (⊤ : SimpleGraph (Option (Fin n))).degree_le_detToppleAt_of_ne hij (by simpa using hj)
  · simpa [topple] using
      (⊤ : SimpleGraph (Option (Fin n))).degree_le_detToppleAt_of_ne hij.symm
        (by simpa using hi)
  · simpa [topple] using
      (⊤ : SimpleGraph (Option (Fin n))).detToppleAt_comm hij.symm (by simpa using hj)
        (by simpa using hi)

/-- Legal toppling commutes with adding extra grains. -/
theorem topple_add_of_le {n : ℕ} {i : Fin n} {c d : SandpileConfig n} (hc : n ≤ c i) :
    topple i (c + d) = topple i c + d := by
  rw [topple_def, add_comm c d,
    (⊤ : SimpleGraph (Option (Fin n))).detToppleAt_add_left d (by simpa using hc),
    add_comm d]
  rfl

/-- Stabilisation operator returning the unique stable configuration reached by toppling `c`,
defined as `SimpleGraph.detStab` on `(⊤ : SimpleGraph (Option (Fin n)))`. -/
noncomputable def stab {n : ℕ} (c : SandpileConfig n) : SandpileConfig n :=
  ((⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top c).1

/-- Definitional unfolding of `stab`. -/
theorem stab_def {n : ℕ} (c : SandpileConfig n) :
    stab c = ((⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top c).1 := by
  rfl

/-- The stabilisation of any configuration is stable. -/
theorem isStableConfig_stab {n : ℕ} (c : SandpileConfig n) :
    IsStableConfig (stab c) :=
  ((⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top c).2

/-- Stabilising an already stable configuration leaves it unchanged. -/
theorem stab_of_isStableConfig {n : ℕ} {c : SandpileConfig n} (hc : IsStableConfig c) :
    stab c = c :=
  (⊤ : SimpleGraph (Option (Fin n))).detStab_coe_of_stable SimpleGraph.connected_top
    ((isStableConfig_def c).mp hc)

/-- Abelian sandpile addition law (left): stabilising `a` before adding `b` gives the same
stabilisation as adding `b` directly to `a`. -/
theorem stab_add_stab {n : ℕ} (a b : SandpileConfig n) :
    stab (stab a + b) = stab (a + b) :=
  congrArg Subtype.val
    ((⊤ : SimpleGraph (Option (Fin n))).detStab_add_left SimpleGraph.connected_top a b).symm

/-- Abelian sandpile addition law (right). -/
theorem stab_add_right {n : ℕ} (a b : SandpileConfig n) :
    stab (a + stab b) = stab (a + b) :=
  congrArg Subtype.val
    ((⊤ : SimpleGraph (Option (Fin n))).detStab_add_right SimpleGraph.connected_top a b).symm

/-! ### Ordered toppling sequences and bridge to `SimpleGraph.DetToppleStep` -/

/-- Result of applying a sequence of vertex topplings in order. -/
def applyTopplingSeq {n : ℕ} (c : SandpileConfig n) (S : List (Fin n)) : SandpileConfig n :=
  S.foldl (fun d v ↦ topple v d) c

/-- Definitional unfolding of `applyTopplingSeq`. -/
theorem applyTopplingSeq_def {n : ℕ} (c : SandpileConfig n) (S : List (Fin n)) :
    applyTopplingSeq c S = S.foldl (fun d v ↦ topple v d) c := by
  rfl

@[simp]
theorem applyTopplingSeq_nil {n : ℕ} (c : SandpileConfig n) :
    applyTopplingSeq c [] = c := by
  rfl

@[simp]
theorem applyTopplingSeq_cons {n : ℕ} (c : SandpileConfig n) (v : Fin n) (S : List (Fin n)) :
    applyTopplingSeq c (v :: S) = applyTopplingSeq (topple v c) S := by
  rfl

@[simp]
theorem applyTopplingSeq_append {n : ℕ} (c : SandpileConfig n) (S₁ S₂ : List (Fin n)) :
    applyTopplingSeq c (S₁ ++ S₂) = applyTopplingSeq (applyTopplingSeq c S₁) S₂ := by
  simp [applyTopplingSeq]

/-- A sequence of vertices is legally toppleable from `c` if each vertex is unstable when
toppled. -/
def IsLegalTopplingSeq {n : ℕ} (c : SandpileConfig n) : List (Fin n) → Prop
  | [] => True
  | v :: S => n ≤ c v ∧ IsLegalTopplingSeq (topple v c) S

@[simp]
theorem isLegalTopplingSeq_nil {n : ℕ} (c : SandpileConfig n) :
    IsLegalTopplingSeq c [] := by
  trivial

@[simp]
theorem isLegalTopplingSeq_cons {n : ℕ} (c : SandpileConfig n) (v : Fin n) (S : List (Fin n)) :
    IsLegalTopplingSeq c (v :: S) ↔ n ≤ c v ∧ IsLegalTopplingSeq (topple v c) S := by
  rfl

theorem isLegalTopplingSeq_append {n : ℕ} {c : SandpileConfig n} {S₁ S₂ : List (Fin n)} :
    IsLegalTopplingSeq c (S₁ ++ S₂) ↔
      IsLegalTopplingSeq c S₁ ∧ IsLegalTopplingSeq (applyTopplingSeq c S₁) S₂ := by
  induction S₁ generalizing c with
  | nil => simp
  | cons v S₁ ih =>
    simp only [List.cons_append, isLegalTopplingSeq_cons, applyTopplingSeq_cons, ih, and_assoc]

/-- Prefix characterization of legal toppling sequences. -/
theorem isLegalTopplingSeq_iff_forall_take {n : ℕ} {c : SandpileConfig n} {S : List (Fin n)} :
    IsLegalTopplingSeq c S ↔
      ∀ (j : ℕ) (hj : j < S.length), n ≤ applyTopplingSeq c (S.take j) S[j] := by
  induction S generalizing c with
  | nil => simp
  | cons v S ih =>
    rw [isLegalTopplingSeq_cons, ih]
    constructor
    · rintro ⟨hv, hS⟩ j hj
      cases j with
      | zero => simpa using hv
      | succ j => simpa using hS j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun j hj ↦ ?_⟩
      simpa using h (j + 1) (Nat.succ_lt_succ hj)

/-- A toppling sequence for `c` is a legal toppling sequence whose final configuration is stable. -/
def IsTopplingSeq {n : ℕ} (c : SandpileConfig n) (S : List (Fin n)) : Prop :=
  IsLegalTopplingSeq c S ∧ IsStableConfig (applyTopplingSeq c S)

/-- Definitional unfolding of `IsTopplingSeq`. -/
theorem isTopplingSeq_def {n : ℕ} (c : SandpileConfig n) (S : List (Fin n)) :
    IsTopplingSeq c S = (IsLegalTopplingSeq c S ∧ IsStableConfig (applyTopplingSeq c S)) := by
  rfl

/-- Toppling sequence characterization. -/
@[simp]
theorem isTopplingSeq_iff {n : ℕ} {c : SandpileConfig n} {S : List (Fin n)} :
    IsTopplingSeq c S ↔ IsLegalTopplingSeq c S ∧ IsStableConfig (applyTopplingSeq c S) := by
  rfl

/-- Exact integer grain-balance identity along any legal toppling sequence. -/
theorem applyTopplingSeq_coe_int {n : ℕ} {c : SandpileConfig n} {S : List (Fin n)}
    (hS : IsLegalTopplingSeq c S) (u : Fin n) :
    (applyTopplingSeq c S u : ℤ) =
      (c u : ℤ) + (S.length : ℤ) - ((n : ℤ) + 1) * (S.count u : ℤ) := by
  induction S generalizing c with
  | nil => simp
  | cons v T ih =>
    rw [isLegalTopplingSeq_cons] at hS
    obtain ⟨hv, hT⟩ := hS
    rw [applyTopplingSeq_cons, ih hT, List.length_cons, List.count_cons]
    by_cases huv : u = v
    · subst huv
      simp only [topple_apply, ↓reduceIte, beq_self_eq_true]
      push_cast [Nat.cast_sub hv]
      ring
    · have hne : (v == u) = false := beq_eq_false_iff_ne.mpr fun h ↦ huv h.symm
      simp only [topple_apply, huv, ↓reduceIte, hne]
      push_cast
      ring

/-- Any legal toppling sequence induces a `ReflTransGen` reduction under
`SimpleGraph.DetToppleStep`. -/
theorem reflTransGen_detToppleStep_of_isLegalTopplingSeq {n : ℕ} {c : SandpileConfig n}
    {S : List (Fin n)} (hS : IsLegalTopplingSeq c S) :
    Relation.ReflTransGen (⊤ : SimpleGraph (Option (Fin n))).DetToppleStep c
      (applyTopplingSeq c S) := by
  induction S generalizing c with
  | nil => exact .refl
  | cons v T ih =>
    rw [isLegalTopplingSeq_cons] at hS
    exact .head ⟨v, by simpa using hS.1, rfl⟩ (ih hS.2)

/-- Any `ReflTransGen` reduction under `SimpleGraph.DetToppleStep` can be realized by an explicit
ordered `List (Fin n)` legal toppling sequence. -/
theorem exists_isLegalTopplingSeq_of_reflTransGen {n : ℕ} {c c' : SandpileConfig n}
    (h : Relation.ReflTransGen (⊤ : SimpleGraph (Option (Fin n))).DetToppleStep c c') :
    ∃ S : List (Fin n), IsLegalTopplingSeq c S ∧ applyTopplingSeq c S = c' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl⟩
  | @head a b hstep _ ih =>
    rcases hstep with ⟨v, hv, rfl⟩
    obtain ⟨S, hleg, heq⟩ := ih
    exact ⟨v :: S, ⟨by simpa using hv, hleg⟩, heq⟩

/-- Every configuration admits a toppling sequence (from `SimpleGraph.detStab`). -/
theorem exists_isTopplingSeq {n : ℕ} (c : SandpileConfig n) :
    ∃ S : List (Fin n), IsTopplingSeq c S := by
  obtain ⟨S, hleg, heq⟩ := exists_isLegalTopplingSeq_of_reflTransGen
    ((⊤ : SimpleGraph (Option (Fin n))).reflTransGen_detToppleStep_detStab
      SimpleGraph.connected_top c)
  exact ⟨S, hleg, heq ▸ isStableConfig_stab c⟩

/-- Any toppling sequence for `c` computes `stab c` (from `SimpleGraph.detStab` confluence). -/
theorem stab_eq_of_isTopplingSeq {n : ℕ} {c : SandpileConfig n} {S : List (Fin n)}
    (hS : IsTopplingSeq c S) :
    stab c = applyTopplingSeq c S := by
  have heq :=
    ((⊤ : SimpleGraph (Option (Fin n))).reflTransGen_detToppleStep_iff_eq_detStab
      SimpleGraph.connected_top c ⟨applyTopplingSeq c S, (isStableConfig_def _).mp hS.2⟩).mp
      (reflTransGen_detToppleStep_of_isLegalTopplingSeq hS.1)
  exact (congrArg Subtype.val heq).symm

/-- Any two toppling sequences for `c` produce the same stabilised configuration. -/
theorem applyTopplingSeq_eq_of_isTopplingSeq {n : ℕ} {c : SandpileConfig n} {S₁ S₂ : List (Fin n)}
    (h₁ : IsTopplingSeq c S₁) (h₂ : IsTopplingSeq c S₂) :
    applyTopplingSeq c S₁ = applyTopplingSeq c S₂ :=
  (stab_eq_of_isTopplingSeq h₁).symm.trans (stab_eq_of_isTopplingSeq h₂)

private lemma sum_count_fin_eq_length {n : ℕ} (S : List (Fin n)) :
    ∑ u : Fin n, S.count u = S.length := by
  induction S with
  | nil => simp
  | cons v T ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons,
      Nat.add_left_cancel_iff]
    simp

/-- Any two toppling sequences for `c` are permutations of one another. -/
theorem isTopplingSeq_perm {n : ℕ} {c : SandpileConfig n} {S₁ S₂ : List (Fin n)}
    (h₁ : IsTopplingSeq c S₁) (h₂ : IsTopplingSeq c S₂) :
    S₁.Perm S₂ := by
  have heq := applyTopplingSeq_eq_of_isTopplingSeq h₁ h₂
  have hdiff : ∀ u : Fin n,
      (S₁.length : ℤ) - ((n : ℤ) + 1) * (S₁.count u : ℤ) =
        (S₂.length : ℤ) - ((n : ℤ) + 1) * (S₂.count u : ℤ) := by
    intro u
    have e₁ := applyTopplingSeq_coe_int h₁.1 u
    have e₂ := applyTopplingSeq_coe_int h₂.1 u
    rw [heq] at e₁
    linarith
  have hsum :
      ∑ u : Fin n, ((S₁.length : ℤ) - ((n : ℤ) + 1) * (S₁.count u : ℤ)) =
        ∑ u : Fin n, ((S₂.length : ℤ) - ((n : ℤ) + 1) * (S₂.count u : ℤ)) :=
    Finset.sum_congr rfl fun u _ ↦ hdiff u
  have hsum_eval : ∀ S : List (Fin n),
      ∑ u : Fin n, ((S.length : ℤ) - ((n : ℤ) + 1) * (S.count u : ℤ)) = -(S.length : ℤ) := by
    intro S
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hc : ∑ u : Fin n, (S.count u : ℤ) = (S.length : ℤ) := by
      exact_mod_cast sum_count_fin_eq_length S
    rw [hc]
    ring
  rw [hsum_eval S₁, hsum_eval S₂] at hsum
  have hlen : (S₁.length : ℤ) = (S₂.length : ℤ) := by linarith
  refine List.perm_iff_count.mpr fun u ↦ ?_
  have hu := hdiff u
  rw [hlen] at hu
  have hcnt : (S₁.count u : ℤ) = (S₂.count u : ℤ) := by nlinarith
  exact_mod_cast hcnt

/-- Dhar's Abelian property: any two toppling sequences for the same configuration are permutations
of one another and reach the same stable configuration. -/
theorem isTopplingSeq_perm_and_eq {n : ℕ} {c : SandpileConfig n} {S₁ S₂ : List (Fin n)}
    (h₁ : IsTopplingSeq c S₁) (h₂ : IsTopplingSeq c S₂) :
    S₁.Perm S₂ ∧ applyTopplingSeq c S₁ = applyTopplingSeq c S₂ :=
  ⟨isTopplingSeq_perm h₁ h₂, applyTopplingSeq_eq_of_isTopplingSeq h₁ h₂⟩

/-! ### Markov chain recurrence on `SimpleGraph.StableSandpile` -/

/-- The finite state space of stable sandpile configurations on `n` vertices, inherited from
`SimpleGraph.StableSandpile` on `(⊤ : SimpleGraph (Option (Fin n)))`. -/
abbrev StableState (n : ℕ) : Type :=
  (⊤ : SimpleGraph (Option (Fin n))).StableSandpile

/-- Equivalence between `StableState n` and `Fin n → Fin n`. -/
def stableStateEquiv (n : ℕ) : StableState n ≃ (Fin n → Fin n) where
  toFun s i := ⟨s i, isStableConfig_iff.mp s.2 i⟩
  invFun f := SimpleGraph.StableSandpile.mk _ (fun i ↦ (f i).1)
    ((isStableConfig_def _).mp (isStableConfig_iff.mpr fun i ↦ (f i).2))
  left_inv s := by ext i; rfl
  right_inv f := by ext i; rfl

/-- Single step of the sandpile Markov chain: add one grain at `i` and stabilise via `detStab`. -/
noncomputable def sandpileStep {n : ℕ} (s : StableState n) (i : Fin n) : StableState n :=
  (⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top (s.1 + singleGrain i)

/-- Definitional unfolding of `sandpileStep`. -/
theorem sandpileStep_def {n : ℕ} (s : StableState n) (i : Fin n) :
    sandpileStep s i =
      (⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top
        (s.1 + singleGrain i) := by
  rfl

@[simp]
theorem sandpileStep_coe {n : ℕ} (s : StableState n) (i : Fin n) :
    (sandpileStep s i).1 = stab (s.1 + singleGrain i) := by
  rfl

/-- Transition kernel of the sandpile Markov chain driven by grain-addition distribution `μ`. -/
noncomputable def sandpileKernel {n : ℕ} (μ : PMF (Fin n)) :
    Kernel (StableState n) (StableState n) :=
  Kernel.ofPMF fun s ↦ μ.map (sandpileStep s)

/-- Definitional unfolding of `sandpileKernel`. -/
theorem sandpileKernel_def {n : ℕ} (μ : PMF (Fin n)) :
    sandpileKernel μ = Kernel.ofPMF fun s ↦ μ.map (sandpileStep s) := by
  rfl

instance instIsMarkovKernelSandpileKernel {n : ℕ} (μ : PMF (Fin n)) :
    IsMarkovKernel (sandpileKernel μ) := by
  rw [sandpileKernel_def]
  infer_instance

/-- Uniform grain-addition distribution on `Fin n` for `1 ≤ n`. -/
noncomputable def uniformGrainPMF {n : ℕ} (hn : 1 ≤ n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n))

theorem uniformGrainPMF_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    0 < uniformGrainPMF hn i := by
  rw [uniformGrainPMF, PMF.ofFintype_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)

/-- Under the uniform grain distribution, `sandpileKernel` coincides identically with
`SimpleGraph.asmKernel` on `(⊤ : SimpleGraph (Option (Fin n)))`. -/
theorem sandpileKernel_uniformGrainPMF {n : ℕ} [Nonempty (Fin n)] :
    sandpileKernel (uniformGrainPMF (Fin.pos_iff_nonempty.mpr inferInstance)) =
      (⊤ : SimpleGraph (Option (Fin n))).asmKernel SimpleGraph.connected_top := by
  have hn : 1 ≤ n := Fin.pos_iff_nonempty.mpr inferInstance
  rw [sandpileKernel_def, SimpleGraph.asmKernel_def]
  congr 1
  funext s
  have hpmf : uniformGrainPMF hn =
      PMF.ofFintype (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top n)) := by
    ext i
    simp [uniformGrainPMF]
  rw [SimpleGraph.asmStepPMF_def, ← hpmf]
  rfl

private lemma sandpileKernel_pos_iff {n : ℕ} {μ : PMF (Fin n)}
    (hμ : ∀ i : Fin n, 0 < μ i) (x y : StableState n) :
    0 < sandpileKernel μ x {y} ↔ ∃ i : Fin n, sandpileStep x i = y := by
  rw [sandpileKernel_def, Kernel.ofPMF_apply_singleton, pos_iff_ne_zero, ← PMF.mem_support_iff,
    PMF.mem_support_map_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (PMF.mem_support_iff μ i).mpr (hμ i).ne', hi⟩

private lemma kernel_pow_pos_iff_of_pos_iff {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {κ₁ κ₂ : Kernel α α} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hstep : ∀ x y : α, 0 < κ₁ x {y} ↔ 0 < κ₂ x {y}) :
    ∀ (k : ℕ) (x y : α), 0 < (κ₁ ^ k) x {y} ↔ 0 < (κ₂ ^ k) x {y}
  | 0, x, y => by
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply,
      MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton y)]
  | k + 1, x, y => by
    have : Fintype α := Fintype.ofFinite α
    have ih := kernel_pow_pos_iff_of_pos_iff hstep k
    rw [show k + 1 = 1 + k from Nat.add_comm k 1,
      Kernel.pow_add_apply_singleton, Kernel.pow_add_apply_singleton]
    simp only [pow_one, tsum_fintype]
    have hsum_pos : ∀ {κ : Kernel α α} (m : ℕ),
        (0 < ∑ z : α, κ x {z} * (κ ^ m) z {y}) ↔
          ∃ z : α, 0 < κ x {z} ∧ 0 < (κ ^ m) z {y} := fun {κ} m ↦ by
      constructor
      · intro hpos
        obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        exact ⟨z, pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz).1,
          pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz).2⟩
      · rintro ⟨z, h1, h2⟩
        exact lt_of_lt_of_le (ENNReal.mul_pos h1.ne' h2.ne')
          (Finset.single_le_sum (f := fun z ↦ κ x {z} * (κ ^ m) z {y})
            (fun _ _ ↦ zero_le) (Finset.mem_univ z))
    rw [hsum_pos k, hsum_pos k]
    simp_rw [hstep, ih]

/-- For any strictly positive grain distribution `μ`, reachability under `sandpileKernel μ`
coincides with reachability under `SimpleGraph.asmKernel`. -/
theorem reaches_sandpileKernel_iff_reaches_asmKernel {n : ℕ} [Nonempty (Fin n)]
    {μ : PMF (Fin n)} (hμ : ∀ i : Fin n, 0 < μ i) (x y : StableState n) :
    (sandpileKernel μ).Reaches x y ↔
      ((⊤ : SimpleGraph (Option (Fin n))).asmKernel SimpleGraph.connected_top).Reaches x y := by
  have hstep : ∀ a b : StableState n,
      0 < sandpileKernel μ a {b} ↔
        0 < ((⊤ : SimpleGraph (Option (Fin n))).asmKernel SimpleGraph.connected_top) a {b} := by
    intro a b
    rw [sandpileKernel_pos_iff hμ, SimpleGraph.asmKernel_pos_iff]
    rfl
  simp only [Kernel.reaches_def]
  exact exists_congr fun k ↦ kernel_pow_pos_iff_of_pos_iff hstep k x y

/-- Reachability in `sandpileKernel μ` is equivalent to reaching `y` by adding a sandpile
configuration `a` to `x` and stabilising. -/
theorem reaches_sandpileKernel_iff_exists_add {n : ℕ} (hn : 1 ≤ n) {μ : PMF (Fin n)}
    (hμ : ∀ i : Fin n, 0 < μ i) (x y : StableState n) :
    (sandpileKernel μ).Reaches x y ↔ ∃ a : SandpileConfig n, stab (x.1 + a) = y.1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [reaches_sandpileKernel_iff_reaches_asmKernel hμ x y,
    SimpleGraph.reaches_asmKernel_iff_exists_add]
  exact exists_congr fun a ↦ Subtype.ext_iff

private lemma isRecurrent_iff_closed_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.IsRecurrent x ↔ ∀ y : α, κ.Reaches x y → κ.Reaches y x := by
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro hx y hxy
    exact hx.reaches_of_reaches hxy
  · intro hclosed_reach
    have hmeas : MeasurableSet (κ.communicatingClass x) := κ.measurableSet_communicatingClass x
    have hclosed : κ.IsClosedSet (κ.communicatingClass x) :=
      (κ.isClosedSet_communicatingClass_iff x).mpr hclosed_reach
    have : IsMarkovKernel (κ.subtype hmeas) :=
      (κ.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
    have : Kernel.IsIrreducible MeasureTheory.Measure.count (κ.subtype hmeas) :=
      κ.isIrreducible_subtype_communicatingClass x
    let x₀ : κ.communicatingClass x := ⟨x, (κ.mem_communicatingClass_iff x x).mpr (.refl x)⟩
    have hrec₀ : (κ.subtype hmeas).IsRecurrent x₀ := Kernel.isRecurrent_of_finite x₀
    rw [Kernel.isRecurrent_iff_tsum_eq_top] at hrec₀ ⊢
    convert hrec₀ using 1
    refine tsum_congr fun m ↦ ?_
    rw [κ.subtype_pow_apply hmeas hclosed m x₀ {x₀}, Set.image_singleton]

/-- On the finite state space `StableState n`, Markov chain recurrence of `x` under
`sandpileKernel μ` is equivalent to closedness of its reachability class. -/
theorem isRecurrent_sandpileKernel_iff {n : ℕ} (μ : PMF (Fin n)) (x : StableState n) :
    (sandpileKernel μ).IsRecurrent x ↔
      ∀ y : StableState n, (sandpileKernel μ).Reaches x y → (sandpileKernel μ).Reaches y x :=
  isRecurrent_iff_closed_of_finite (sandpileKernel μ) x

/-- For any strictly positive distribution `μ`, Markov recurrence under `sandpileKernel μ`
coincides with `SimpleGraph.IsDetRecurrent` on `(⊤ : SimpleGraph (Option (Fin n)))`. -/
theorem isRecurrent_sandpileKernel_iff_isDetRecurrent {n : ℕ} [Nonempty (Fin n)]
    {μ : PMF (Fin n)} (hμ : ∀ i : Fin n, 0 < μ i) (x : StableState n) :
    (sandpileKernel μ).IsRecurrent x ↔
      (⊤ : SimpleGraph (Option (Fin n))).IsDetRecurrent SimpleGraph.connected_top x := by
  rw [SimpleGraph.isDetRecurrent_iff,
    isRecurrent_iff_closed_of_finite (sandpileKernel μ) x,
    isRecurrent_iff_closed_of_finite
      ((⊤ : SimpleGraph (Option (Fin n))).asmKernel SimpleGraph.connected_top) x]
  simp_rw [reaches_sandpileKernel_iff_reaches_asmKernel hμ]

/-- A configuration `c` is recurrent for the Abelian sandpile model on `K_{n+1}` if it is stable
and deterministically recurrent (`SimpleGraph.IsDetRecurrent`) on
`(⊤ : SimpleGraph (Option (Fin n)))`. -/
def IsRecurrentConfig {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) : Prop :=
  ∃ hc : IsStableConfig c,
    @SimpleGraph.IsDetRecurrent (Fin n) (⊤) _ _ _ (Fin.pos_iff_nonempty.mp hn)
      SimpleGraph.connected_top ⟨c, (isStableConfig_def c).mp hc⟩

/-- Definitional unfolding of `IsRecurrentConfig`. -/
theorem isRecurrentConfig_def {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) :
    IsRecurrentConfig hn c =
      (∃ hc : IsStableConfig c,
        @SimpleGraph.IsDetRecurrent (Fin n) (⊤) _ _ _ (Fin.pos_iff_nonempty.mp hn)
          SimpleGraph.connected_top ⟨c, (isStableConfig_def c).mp hc⟩) := by
  rfl

/-- Equivalence between `IsRecurrentConfig hn c` and Markov chain recurrence under
`sandpileKernel μ` for any fixed strictly positive grain-addition distribution `μ`. -/
theorem isRecurrentConfig_iff_of_pos {n : ℕ} (hn : 1 ≤ n) {μ : PMF (Fin n)}
    (hμ : ∀ i : Fin n, 0 < μ i) {c : SandpileConfig n} (hc : IsStableConfig c) :
    IsRecurrentConfig hn c ↔
      (sandpileKernel μ).IsRecurrent (⟨c, (isStableConfig_def c).mp hc⟩ : StableState n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let s : StableState n := ⟨c, (isStableConfig_def c).mp hc⟩
  rw [isRecurrent_sandpileKernel_iff_isDetRecurrent hμ s]
  exact ⟨fun ⟨_, hdet⟩ ↦ hdet, fun hdet ↦ ⟨hc, hdet⟩⟩

/-- Characterization of `IsRecurrentConfig` as Markov recurrence under `sandpileKernel μ` for
every strictly positive distribution `μ`. -/
theorem isRecurrentConfig_iff_forall_pos {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsRecurrentConfig hn c ↔
      ∃ hc : IsStableConfig c,
        ∀ μ : PMF (Fin n), (∀ i : Fin n, 0 < μ i) →
          (sandpileKernel μ).IsRecurrent ⟨c, (isStableConfig_def c).mp hc⟩ := by
  constructor
  · rintro hrec
    refine ⟨hrec.1, fun μ hμ ↦ (isRecurrentConfig_iff_of_pos hn hμ hrec.1).mp hrec⟩
  · rintro ⟨hc, h⟩
    exact (isRecurrentConfig_iff_of_pos hn (uniformGrainPMF_pos hn) hc).mpr
      (h (uniformGrainPMF hn) (uniformGrainPMF_pos hn))

/-- Bridge between `IsRecurrentConfig` and `SimpleGraph.IsDharAllowed`. -/
theorem isRecurrentConfig_iff_isDharAllowed {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsRecurrentConfig hn c ↔
      IsStableConfig c ∧ (⊤ : SimpleGraph (Option (Fin n))).IsDharAllowed c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  constructor
  · rintro ⟨hc, hdet⟩
    exact ⟨hc, ((⊤ : SimpleGraph (Option (Fin n))).isDetRecurrent_iff_isDharAllowed
      SimpleGraph.connected_top ⟨c, (isStableConfig_def c).mp hc⟩).mp hdet⟩
  · rintro ⟨hc, hdhar⟩
    exact ⟨hc, ((⊤ : SimpleGraph (Option (Fin n))).isDetRecurrent_iff_isDharAllowed
      SimpleGraph.connected_top ⟨c, (isStableConfig_def c).mp hc⟩).mpr hdhar⟩

/-- Specialization of `SimpleGraph.IsDharAllowed` to `(⊤ : SimpleGraph (Option (Fin n)))`: every
nonempty `U` has a vertex `u ∈ U` with `U.card ≤ c u + 1`. -/
theorem isDharAllowed_top_iff {n : ℕ} {c : SandpileConfig n} :
    (⊤ : SimpleGraph (Option (Fin n))).IsDharAllowed c ↔
      ∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, U.card ≤ c u + 1 := by
  simp only [SimpleGraph.isDharAllowed_iff, SimpleGraph.top_adj, ne_eq, Option.some.injEq]
  refine forall₂_congr fun U _ ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  have hfilt : (U.filter fun w : Fin n ↦ ¬u = w) = U.erase u := by
    ext w
    simp [Finset.mem_erase, ne_comm, and_comm]
  have hcard : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
  rw [hfilt]
  omega

/-- Algebraic reachability characterization of `IsRecurrentConfig`. -/
theorem isRecurrentConfig_iff_forall_add {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsRecurrentConfig hn c ↔
      IsStableConfig c ∧
        ∀ a : SandpileConfig n, ∃ b : SandpileConfig n, stab (stab (c + a) + b) = c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_cases hc : IsStableConfig c
  · simp only [hc, true_and]
    let s : StableState n := ⟨c, (isStableConfig_def c).mp hc⟩
    constructor
    · rintro ⟨_, hdet⟩ a
      let y : StableState n :=
        (⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top (c + a)
      have hxy :
          ((⊤ : SimpleGraph (Option (Fin n))).asmKernel SimpleGraph.connected_top).Reaches s y :=
        ((⊤ : SimpleGraph (Option (Fin n))).reaches_asmKernel_iff_exists_add
          SimpleGraph.connected_top s y).mpr ⟨a, rfl⟩
      have hyx := hdet.reaches_of_reaches hxy
      obtain ⟨b, hb⟩ :=
        ((⊤ : SimpleGraph (Option (Fin n))).reaches_asmKernel_iff_exists_add
          SimpleGraph.connected_top y s).mp hyx
      exact ⟨b, congrArg Subtype.val hb⟩
    · intro h
      let m := (⊤ : SimpleGraph (Option (Fin n))).maxStableSandpile SimpleGraph.connected_top
      have hm_le : ∀ i : Fin n, c i ≤ m.1 i := fun i ↦
        (⊤ : SimpleGraph (Option (Fin n))).le_maxStableSandpile SimpleGraph.connected_top s i
      obtain ⟨b, hb⟩ := h (m.1 - c)
      have hadd : c + (m.1 - c) = m.1 := funext fun i ↦ Nat.add_sub_of_le (hm_le i)
      rw [hadd, stab_of_isStableConfig m.2] at hb
      refine ⟨hc,
        ((⊤ : SimpleGraph (Option (Fin n))).isDetRecurrent_iff_reaches_from_maxStableSandpile
          SimpleGraph.connected_top s).mpr ?_⟩
      exact ((⊤ : SimpleGraph (Option (Fin n))).reaches_asmKernel_iff_exists_add
        SimpleGraph.connected_top m s).mpr ⟨b, Subtype.ext hb⟩
  · refine ⟨fun hrec ↦ absurd hrec.1 hc, fun h ↦ absurd h.1 hc⟩

/-! ### Dhar's burning algorithm (`Theorem 5.1`) -/

private lemma applyTopplingSeq_eq_of_forall_count_eq_one {n : ℕ} {c : SandpileConfig n}
    {S : List (Fin n)} (hleg : IsLegalTopplingSeq (c + allOnesConfig n) S)
    (hcount : ∀ v : Fin n, S.count v = 1) :
    applyTopplingSeq (c + allOnesConfig n) S = c := by
  have hnodup : S.Nodup := List.nodup_iff_count_le_one.mpr fun v ↦ by rw [hcount v]
  have htoFinset : S.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact List.count_pos_iff.mp (by rw [hcount v]; exact Nat.zero_lt_one)
  have hlen : S.length = n := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_univ, Fintype.card_fin]
  ext u
  have hint := applyTopplingSeq_coe_int hleg u
  rw [hlen, hcount u] at hint
  simp only [Pi.add_apply, allOnesConfig_apply, Nat.cast_add, Nat.cast_one, mul_one] at hint
  omega

/-- Stabilising `c + allOnesConfig n` for any recurrent configuration `c` returns `c`
(Theorem 5.1, derived directly from `SimpleGraph.detStab_add_sinkNeighbors`). -/
theorem stab_add_allOnesConfig_of_isRecurrentConfig {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) :
    stab (c + allOnesConfig n) = c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdhar := ((isRecurrentConfig_iff_isDharAllowed hn).mp hc).2
  exact congrArg Subtype.val
    ((⊤ : SimpleGraph (Option (Fin n))).detStab_add_sinkNeighbors SimpleGraph.connected_top
      (c := ⟨c, (isStableConfig_def c).mp hc.1⟩) hdhar)

/-- **Dhar's burning algorithm (Theorem 5.1)**: a stable configuration `c` is recurrent if and only
if `c + 1` admits a toppling sequence in which every vertex appears exactly once. -/
theorem isRecurrentConfig_iff_burning {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsStableConfig c) :
    IsRecurrentConfig hn c ↔
      ∃ S : List (Fin n), IsTopplingSeq (c + allOnesConfig n) S ∧ ∀ v : Fin n, S.count v = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  constructor
  · intro hrec
    have hdhar := ((isRecurrentConfig_iff_isDharAllowed hn).mp hrec).2
    obtain ⟨S, hleg, heq⟩ := exists_isLegalTopplingSeq_of_reflTransGen
      ((⊤ : SimpleGraph (Option (Fin n))).reflTransGen_detToppleStep_add_sinkNeighbors hdhar)
    rw [← allOnesConfig_def] at hleg heq
    refine ⟨S, ⟨hleg, heq.symm ▸ hc⟩, fun v ↦ ?_⟩
    have hbal : ∀ u : Fin n, ((n : ℤ) + 1) * (S.count u : ℤ) = (S.length : ℤ) + 1 := fun u ↦ by
      have hint := applyTopplingSeq_coe_int hleg u
      rw [heq] at hint
      simp only [Pi.add_apply, allOnesConfig_apply, Nat.cast_add, Nat.cast_one] at hint
      linarith
    have hsum : ∑ u : Fin n, ((n : ℤ) + 1) * (S.count u : ℤ) =
        ∑ _u : Fin n, ((S.length : ℤ) + 1) :=
      Finset.sum_congr rfl fun u _ ↦ hbal u
    have hc_sum : ∑ u : Fin n, (S.count u : ℤ) = (S.length : ℤ) := by
      exact_mod_cast sum_count_fin_eq_length S
    rw [← Finset.mul_sum, hc_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hlen : S.length = n := by
      have hlen_z : (S.length : ℤ) = (n : ℤ) := by linarith
      exact_mod_cast hlen_z
    have hv := hbal v
    rw [hlen] at hv
    have hcnt_z : (S.count v : ℤ) = 1 := by nlinarith
    exact_mod_cast hcnt_z
  · rintro ⟨S, hS, hcount⟩
    have hstab1 : stab (c + allOnesConfig n) = c := by
      rw [stab_eq_of_isTopplingSeq hS, applyTopplingSeq_eq_of_forall_count_eq_one hS.1 hcount]
    have hstabk : ∀ k : ℕ, stab (c + (k + 1) • allOnesConfig n) = c := by
      intro k
      induction k with
      | zero => simpa using hstab1
      | succ k ih =>
        have hsplit : c + (k + 2) • allOnesConfig n =
            (c + (k + 1) • allOnesConfig n) + allOnesConfig n := by
          ext i; simp [add_smul]; omega
        rw [hsplit, ← stab_add_stab, ih, hstab1]
    have hk : stab (c + n • allOnesConfig n) = c := by
      have h := hstabk (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    let m := (⊤ : SimpleGraph (Option (Fin n))).maxStableSandpile SimpleGraph.connected_top
    have hm_add : m.1 + (c + allOnesConfig n) = c + n • allOnesConfig n := by
      ext i
      have hm_i : m.1 i = n - 1 := by simp [m]
      simp [hm_i]
      omega
    let s : StableState n := ⟨c, (isStableConfig_def c).mp hc⟩
    have hdet :
        (⊤ : SimpleGraph (Option (Fin n))).detStab SimpleGraph.connected_top
          (m.1 + (c + allOnesConfig n)) = s := by
      rw [hm_add]
      exact Subtype.ext hk
    exact ⟨hc,
      ((⊤ : SimpleGraph (Option (Fin n))).isDetRecurrent_iff_reaches_from_maxStableSandpile
        SimpleGraph.connected_top s).mpr
        (((⊤ : SimpleGraph (Option (Fin n))).reaches_asmKernel_iff_exists_add
          SimpleGraph.connected_top m s).mpr ⟨c + allOnesConfig n, hdet⟩)⟩

/-! ### The Cori–Rossin bijection between recurrent configurations and parking functions -/

/-- The `0`-indexed `n`-complement map sending a stable sandpile configuration `c` to the preference
vector `i ↦ n - 1 - c i`. -/
def coriRossinPF {n : ℕ} (c : SandpileConfig n) (hc : IsStableConfig c) : Fin n → Fin n :=
  fun i ↦ ⟨n - 1 - c i, by have := isStableConfig_iff.mp hc i; omega⟩

/-- Definitional unfolding of `coriRossinPF`. -/
theorem coriRossinPF_def {n : ℕ} (c : SandpileConfig n) (hc : IsStableConfig c) :
    coriRossinPF c hc = fun i ↦ ⟨n - 1 - c i, by have := isStableConfig_iff.mp hc i; omega⟩ := by
  rfl

@[simp]
theorem coriRossinPF_val {n : ℕ} (c : SandpileConfig n) (hc : IsStableConfig c) (i : Fin n) :
    (coriRossinPF c hc i).1 = n - 1 - c i := by
  rfl

/-- Inverse `n`-complement map sending a preference vector `p : Fin n → Fin n` to the sandpile
configuration `i ↦ n - 1 - (p i).1`. -/
def coriRossinConfig {n : ℕ} (p : Fin n → Fin n) : SandpileConfig n :=
  fun i ↦ n - 1 - (p i).1

/-- Definitional unfolding of `coriRossinConfig`. -/
theorem coriRossinConfig_def {n : ℕ} (p : Fin n → Fin n) :
    coriRossinConfig p = fun i ↦ n - 1 - (p i).1 := by
  rfl

@[simp]
theorem coriRossinConfig_apply {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    coriRossinConfig p i = n - 1 - (p i).1 := by
  rfl

theorem isStableConfig_coriRossinConfig {n : ℕ} (p : Fin n → Fin n) :
    IsStableConfig (coriRossinConfig p) := by
  rw [isStableConfig_iff]
  intro i
  have := (p i).isLt
  simp only [coriRossinConfig_apply]
  omega

/-- Cori–Rossin characterization for stable configurations: `c` is recurrent if and only if its
`n`-complement `coriRossinPF c hc` is a parking function. -/
theorem isRecurrentConfig_iff_isParkingFunction_of_isStable {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsStableConfig c) :
    IsRecurrentConfig hn c ↔ Combinatorics.IsParkingFunction (coriRossinPF c hc) := by
  have hc_lt : ∀ i : Fin n, c i < n := isStableConfig_iff.mp hc
  constructor
  · intro hrec
    have hU := isDharAllowed_top_iff.mp ((isRecurrentConfig_iff_isDharAllowed hn).mp hrec).2
    rw [Combinatorics.isParkingFunction_iff]
    intro j
    let A := Finset.univ.filter fun i : Fin n ↦ coriRossinPF c hc i ≤ j
    let U := Finset.univ.filter fun i : Fin n ↦ ¬ coriRossinPF c hc i ≤ j
    have hpart : A.card + U.card = n := by
      simpa [A, U] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ coriRossinPF c hc i ≤ j)
    by_contra hlt
    dsimp only [A] at hlt hpart
    have hUne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, add_zero] at hpart
      exact hlt (by have := j.isLt; omega)
    obtain ⟨u, hu, hcard⟩ := hU U hUne
    have hnotle : ¬ coriRossinPF c hc u ≤ j := (Finset.mem_filter.mp hu).2
    have hcu : c u < n := hc_lt u
    have hgt : j.1 < n - 1 - c u := by
      simpa only [Fin.le_def, coriRossinPF_val, not_le] using hnotle
    omega
  · intro hpf
    refine (isRecurrentConfig_iff_isDharAllowed hn).mpr
      ⟨hc, isDharAllowed_top_iff.mpr fun U hUne ↦ ?_⟩
    by_contra! hall
    obtain ⟨u₀, hu₀⟩ := hUne
    have hcard_ge2 : 2 ≤ U.card := by have := hall u₀ hu₀; omega
    have hcard_le : U.card ≤ n := by simpa using U.card_le_univ
    let j : Fin n := ⟨n - U.card, by omega⟩
    let A := Finset.univ.filter fun i : Fin n ↦ coriRossinPF c hc i ≤ j
    have hdisj : Disjoint A U := by
      rw [Finset.disjoint_left]
      intro u huA huU
      have hle : n - 1 - c u ≤ n - U.card := by
        simpa [A, j, Fin.le_iff_val_le_val] using (Finset.mem_filter.mp huA).2
      have hcu : c u < n := hc_lt u
      have hge := hall u huU
      omega
    have hsum_le : A.card + U.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using (A ∪ U).card_le_univ
    have hj_pf : j.1 + 1 ≤ A.card := (Combinatorics.isParkingFunction_iff.mp hpf) j
    have hj_val : j.1 = n - U.card := rfl
    omega

/-- Cori–Rossin characterization for arbitrary configurations: `c` is recurrent if and only if `c`
is stable and its `n`-complement is a parking function. -/
theorem isRecurrentConfig_iff_isParkingFunction {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsRecurrentConfig hn c ↔
      ∃ hc : IsStableConfig c, Combinatorics.IsParkingFunction (coriRossinPF c hc) := by
  by_cases hc : IsStableConfig c
  · rw [isRecurrentConfig_iff_isParkingFunction_of_isStable hn hc]
    exact ⟨fun hpf ↦ ⟨hc, hpf⟩, fun ⟨_, hpf⟩ ↦ hpf⟩
  · refine ⟨fun hrec ↦ absurd hrec.1 hc, fun ⟨hc', _⟩ ↦ absurd hc' hc⟩

instance instDecidableIsRecurrentConfig {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) :
    Decidable (IsRecurrentConfig hn c) :=
  decidable_of_iff
    (∃ hc : IsStableConfig c, Combinatorics.IsParkingFunction (coriRossinPF c hc))
    (isRecurrentConfig_iff_isParkingFunction hn).symm

/-- The finite set of all recurrent configurations on `n` vertices. -/
def recurrentConfigs {n : ℕ} (hn : 1 ≤ n) : Finset (SandpileConfig n) :=
  (stableConfigs n).filter (IsRecurrentConfig hn)

/-- Definitional unfolding of `recurrentConfigs`. -/
theorem recurrentConfigs_def {n : ℕ} (hn : 1 ≤ n) :
    recurrentConfigs hn = (stableConfigs n).filter (IsRecurrentConfig hn) := by
  rfl

@[simp]
theorem mem_recurrentConfigs {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    c ∈ recurrentConfigs hn ↔ IsRecurrentConfig hn c := by
  simp only [recurrentConfigs, Finset.mem_filter, mem_stableConfigs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- **Theorem 5.3**: bundled Cori–Rossin bijection between recurrent configurations and parking
functions. -/
def coriRossinEquiv {n : ℕ} (hn : 1 ≤ n) :
    recurrentConfigs hn ≃ Combinatorics.parkingFunctions n where
  toFun c := ⟨coriRossinPF c.1 ((mem_recurrentConfigs hn).mp c.2).1,
    Combinatorics.mem_parkingFunctions.mpr
      ((isRecurrentConfig_iff_isParkingFunction_of_isStable hn _).mp
        ((mem_recurrentConfigs hn).mp c.2))⟩
  invFun p := ⟨coriRossinConfig p.1, (mem_recurrentConfigs hn).mpr
    ((isRecurrentConfig_iff_isParkingFunction_of_isStable hn
      (isStableConfig_coriRossinConfig p.1)).mpr (by
      have heq :
          coriRossinPF (coriRossinConfig p.1) (isStableConfig_coriRossinConfig p.1) = p.1 := by
        ext i; simp; have := (p.1 i).isLt; omega
      rw [heq]
      exact Combinatorics.mem_parkingFunctions.mp p.2))⟩
  left_inv c := by
    ext i
    have hc : c.1 i < n := isStableConfig_iff.mp ((mem_recurrentConfigs hn).mp c.2).1 i
    simp
    omega
  right_inv p := by
    ext i
    have hp : (p.1 i).1 < n := (p.1 i).isLt
    simp
    omega

/-! ### Minimal recurrent configurations and canonical topplings (`Proposition 5.2`) -/

/-- A configuration is minimal recurrent if it is recurrent and minimal with respect to the
pointwise partial order among recurrent configurations. -/
def IsMinRecurrentConfig {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) : Prop :=
  IsRecurrentConfig hn c ∧
    ∀ c' : SandpileConfig n, IsRecurrentConfig hn c' → c' ≤ c → c' = c

/-- Definitional unfolding of `IsMinRecurrentConfig`. -/
theorem isMinRecurrentConfig_def {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) :
    IsMinRecurrentConfig hn c =
      (IsRecurrentConfig hn c ∧
        ∀ c' : SandpileConfig n, IsRecurrentConfig hn c' → c' ≤ c → c' = c) := by
  rfl

@[simp]
theorem isMinRecurrentConfig_iff_def {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsMinRecurrentConfig hn c ↔
      IsRecurrentConfig hn c ∧
        ∀ c' : SandpileConfig n, IsRecurrentConfig hn c' → c' ≤ c → c' = c := by
  rfl

instance instDecidableIsMinRecurrentConfig {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n) :
    Decidable (IsMinRecurrentConfig hn c) :=
  decidable_of_iff
    (IsRecurrentConfig hn c ∧ ∀ c' ∈ recurrentConfigs hn, c' ≤ c → c' = c)
    (Iff.intro
      (fun h ↦ (isMinRecurrentConfig_iff_def hn).mpr
        ⟨h.1, fun c' hc' hle ↦ h.2 c' ((mem_recurrentConfigs hn).mpr hc') hle⟩)
      (fun h ↦ ⟨((isMinRecurrentConfig_iff_def hn).mp h).1,
        fun c' hc' hle ↦ ((isMinRecurrentConfig_iff_def hn).mp h).2 c'
          ((mem_recurrentConfigs hn).mp hc') hle⟩))

/-- The finite set of minimal recurrent configurations on `n` vertices. -/
def minRecurrentConfigs {n : ℕ} (hn : 1 ≤ n) : Finset (SandpileConfig n) :=
  (recurrentConfigs hn).filter (IsMinRecurrentConfig hn)

/-- Definitional unfolding of `minRecurrentConfigs`. -/
theorem minRecurrentConfigs_def {n : ℕ} (hn : 1 ≤ n) :
    minRecurrentConfigs hn = (recurrentConfigs hn).filter (IsMinRecurrentConfig hn) := by
  rfl

@[simp]
theorem mem_minRecurrentConfigs {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    c ∈ minRecurrentConfigs hn ↔ IsMinRecurrentConfig hn c := by
  simp only [minRecurrentConfigs, Finset.mem_filter, mem_recurrentConfigs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- In any recurrent configuration, any duplicated vertex value is at least `1`. -/
theorem one_le_of_isRecurrentConfig_of_eq {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hij : i ≠ j) (heq : c i = c j) :
    1 ≤ c i := by
  have hU := isDharAllowed_top_iff.mp ((isRecurrentConfig_iff_isDharAllowed hn).mp hc).2
  obtain ⟨u, hu, hcard⟩ := hU {i, j} (by simp)
  have hpair : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
  rw [hpair] at hcard
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · omega
  · rw [Finset.mem_singleton.mp hu', ← heq] at hcard
    omega

/-- Removing a single grain from one vertex of a duplicate-valued pair in a recurrent configuration
preserves recurrence. -/
theorem isRecurrentConfig_sub_singleGrain_of_eq {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hij : i ≠ j) (heq : c i = c j) :
    IsRecurrentConfig hn (c - singleGrain i) := by
  have hc_lt : ∀ k : Fin n, c k < n := isStableConfig_iff.mp hc.1
  have hc'_stab : IsStableConfig (c - singleGrain i) := isStableConfig_iff.mpr fun k ↦
    lt_of_le_of_lt (Nat.sub_le _ _) (hc_lt k)
  refine (isRecurrentConfig_iff_isDharAllowed hn).mpr
    ⟨hc'_stab, isDharAllowed_top_iff.mpr fun U hUne ↦ ?_⟩
  have hU := isDharAllowed_top_iff.mp ((isRecurrentConfig_iff_isDharAllowed hn).mp hc).2
  by_cases hiU : i ∈ U
  · by_cases hjU : j ∈ U
    · obtain ⟨u, hu, hcard⟩ := hU U hUne
      by_cases hui : u = i
      · subst hui
        exact ⟨j, hjU, by simp [hij.symm, ← heq]; omega⟩
      · exact ⟨u, hu, by simp [hui]; omega⟩
    · obtain ⟨u, hu, hcard⟩ := hU (insert j U) (Finset.insert_nonempty j U)
      rw [Finset.card_insert_of_notMem hjU] at hcard
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact ⟨i, hiU, by simp [heq] at hcard ⊢; omega⟩
      · by_cases hui : u = i
        · exact ⟨i, hiU, by simp [← hui]; omega⟩
        · exact ⟨u, huU, by simp [hui]; omega⟩
  · obtain ⟨u, hu, hcard⟩ := hU U hUne
    have hui : u ≠ i := fun h ↦ hiU (h ▸ hu)
    exact ⟨u, hu, by simp [hui]; omega⟩

/-- **Proposition 5.2**: characterization of minimal recurrent configurations as permutations of
`{0, ..., n - 1}`. -/
theorem isMinRecurrentConfig_iff {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsMinRecurrentConfig hn c ↔ (∀ i : Fin n, c i < n) ∧ Function.Injective c := by
  constructor
  · intro ⟨hrec, hmin⟩
    refine ⟨isStableConfig_iff.mp hrec.1, fun i j heq ↦ ?_⟩
    by_contra hij
    have hci : 1 ≤ c i := one_le_of_isRecurrentConfig_of_eq hn hrec hij heq
    have hrec' := isRecurrentConfig_sub_singleGrain_of_eq hn hrec hij heq
    have hle : c - singleGrain i ≤ c := fun k ↦ Nat.sub_le _ _
    have heq' := hmin (c - singleGrain i) hrec' hle
    have hval := congr_fun heq' i
    simp only [Pi.sub_apply, singleGrain_apply, ↓reduceIte] at hval
    omega
  · rintro ⟨hc_lt, hc_inj⟩
    have hc_stab : IsStableConfig c := isStableConfig_iff.mpr hc_lt
    have hpf_inj : Function.Injective (coriRossinPF c hc_stab) := fun i j hij ↦ by
      have hv : n - 1 - c i = n - 1 - c j := congr_arg Fin.val hij
      have hci := hc_lt i
      have hcj := hc_lt j
      exact hc_inj (by omega)
    have hpf_bij : Function.Bijective (coriRossinPF c hc_stab) :=
      Finite.injective_iff_bijective.mp hpf_inj
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective (coriRossinPF c hc_stab) hpf_bij
    have hpf : Combinatorics.IsParkingFunction (coriRossinPF c hc_stab) := by
      rw [Combinatorics.isParkingFunction_iff_exists_perm_le]
      exact ⟨e.symm, fun r ↦ le_of_eq (e.apply_symm_apply r)⟩
    have hrec : IsRecurrentConfig hn c :=
      (isRecurrentConfig_iff_isParkingFunction_of_isStable hn hc_stab).mpr hpf
    have hsum_c : ∑ i : Fin n, c i = ∑ r : Fin n, (n - 1 - r.1) := by
      rw [← Equiv.sum_comp e.symm c]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : n - 1 - c (e.symm r) = r.1 :=
        congr_arg Fin.val (e.apply_symm_apply r)
      have hce := hc_lt (e.symm r)
      omega
    refine ⟨hrec, fun c' hc' hle ↦ ?_⟩
    have hc'_lt : ∀ i : Fin n, c' i < n := isStableConfig_iff.mp hc'.1
    have hpf' : Combinatorics.IsParkingFunction (coriRossinPF c' hc'.1) :=
      (isRecurrentConfig_iff_isParkingFunction_of_isStable hn hc'.1).mp hc'
    obtain ⟨σ, hσ⟩ := (Combinatorics.isParkingFunction_iff_exists_perm_le _).mp hpf'
    have hsum_lb : ∑ r : Fin n, (n - 1 - r.1) ≤ ∑ i : Fin n, c' i := by
      rw [← Equiv.sum_comp σ c']
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hr : n - 1 - c' (σ r) ≤ r.1 := hσ r
      have hc'r := hc'_lt (σ r)
      omega
    have hsum_le : ∑ i : Fin n, c' i ≤ ∑ i : Fin n, c i :=
      Finset.sum_le_sum fun i _ ↦ hle i
    have hsum_eq : ∑ i : Fin n, c' i = ∑ i : Fin n, c i :=
      le_antisymm hsum_le (hsum_c ▸ hsum_lb)
    ext i
    exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle k).mp hsum_eq i (Finset.mem_univ i)

/-- Minimal recurrent configurations are precisely those whose image on `Fin n` is
`{0, ..., n - 1}`. -/
theorem isMinRecurrentConfig_iff_image_eq_range {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} :
    IsMinRecurrentConfig hn c ↔ Finset.image c Finset.univ = Finset.range n := by
  rw [isMinRecurrentConfig_iff hn]
  constructor
  · rintro ⟨hlt, hinj⟩
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact Finset.mem_range.mpr (hlt i)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_univ,
        Fintype.card_fin]
  · intro himg
    have hlt : ∀ i : Fin n, c i < n := fun i ↦
      Finset.mem_range.mp (himg ▸ Finset.mem_image_of_mem c (Finset.mem_univ i))
    have hcard : (Finset.image c Finset.univ).card = (Finset.univ : Finset (Fin n)).card := by
      rw [himg, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    exact ⟨hlt, (Set.injOn_univ (f := c)).mp (by simpa using Finset.injOn_of_card_image_eq hcard)⟩

private noncomputable def canonToppEquiv {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n)
    (hc : IsMinRecurrentConfig hn c) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (coriRossinPF c hc.1.1) (Finite.injective_iff_bijective.mp fun i j hij ↦ by
    have hv : n - 1 - c i = n - 1 - c j := congr_arg Fin.val hij
    have hc_lt := (isMinRecurrentConfig_iff hn).mp hc
    have hci := hc_lt.1 i
    have hcj := hc_lt.1 j
    exact hc_lt.2 (by omega))

/-- Canonical toppling permutation of a minimal recurrent configuration `c`, sending `s : Fin n`
to the unique vertex carrying `n - 1 - s.1` grains. -/
noncomputable def canonTopp {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n)
    (hc : IsMinRecurrentConfig hn c) : Equiv.Perm (Fin n) :=
  (canonToppEquiv hn c hc).symm

/-- Defining grain-count property of `canonTopp`: vertex `canonTopp hn c hc s` has `n - 1 - s.1`
grains in `c`. -/
theorem apply_canonTopp {n : ℕ} (hn : 1 ≤ n) (c : SandpileConfig n)
    (hc : IsMinRecurrentConfig hn c) (s : Fin n) :
    c (canonTopp hn c hc s) = n - 1 - s.1 := by
  have heq : (coriRossinPF c hc.1.1 (canonTopp hn c hc s)).1 = s.1 :=
    congr_arg Fin.val ((canonToppEquiv hn c hc).apply_symm_apply s)
  have hlt := isStableConfig_iff.mp hc.1.1 (canonTopp hn c hc s)
  simp only [coriRossinPF_val] at heq
  omega

/-- Uniqueness characterization of `canonTopp`. -/
theorem canonTopp_eq_iff {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsMinRecurrentConfig hn c) {s j : Fin n} :
    canonTopp hn c hc s = j ↔ c j = n - 1 - s.1 := by
  constructor
  · rintro rfl
    exact apply_canonTopp hn c hc s
  · intro hcj
    exact ((isMinRecurrentConfig_iff hn).mp hc).2 ((apply_canonTopp hn c hc s).trans hcj.symm)

/-- **Example 5.2a**: `c = (2, 4, 3, 0, 1)` is minimal recurrent on `5` vertices and its
canonical toppling permutation in `0`-indexed coordinates is `(1, 2, 0, 4, 3)` (`1`-indexed
`23154`). -/
theorem isMinRecurrentConfig_example5 :
    IsMinRecurrentConfig (by decide : 1 ≤ 5) (![2, 4, 3, 0, 1] : SandpileConfig 5) :=
  (isMinRecurrentConfig_iff (by decide : 1 ≤ 5)).mpr
    ⟨by decide, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

theorem canonTopp_example5 :
    ⇑(canonTopp (by decide : 1 ≤ 5) (![2, 4, 3, 0, 1] : SandpileConfig 5)
      isMinRecurrentConfig_example5) = ![1, 2, 0, 4, 3] := by
  funext s
  fin_cases s <;> exact (canonTopp_eq_iff _ _).mpr (by decide)

/-- For any minimal recurrent configuration `c`, `List.ofFn (canonTopp hn c hc)` is the unique
toppling sequence for `c + allOnesConfig n`. -/
theorem isTopplingSeq_add_allOnesConfig_iff_eq_canonTopp {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsMinRecurrentConfig hn c) {S : List (Fin n)} :
    IsTopplingSeq (c + allOnesConfig n) S ↔ S = List.ofFn (canonTopp hn c hc) := by
  let π := canonTopp hn c hc
  have hcanon_top : IsTopplingSeq (c + allOnesConfig n) (List.ofFn π) := by
    have hnodup : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
    have hcount : ∀ v : Fin n, (List.ofFn π).count v = 1 := fun v ↦
      List.count_eq_one_of_mem hnodup (List.mem_ofFn.mpr ⟨π.symm v, π.apply_symm_apply v⟩)
    have htake_leg :
        ∀ k ≤ n, IsLegalTopplingSeq (c + allOnesConfig n) ((List.ofFn π).take k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < (List.ofFn π).length := by simp; omega
        have hleg_k := ih (Nat.le_of_succ_le hk)
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          isLegalTopplingSeq_append, isLegalTopplingSeq_cons]
        refine ⟨hleg_k, ?_, trivial⟩
        have hnot_mem : (List.ofFn π)[k] ∉ (List.ofFn π).take k := by
          intro hmem
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          have hi_len : i < k := by
            rw [List.length_take, List.length_ofFn, min_eq_left (Nat.le_of_succ_le hk)] at hi
            exact hi
          have hk_n : k < n := hk
          have hget : ((List.ofFn π).take k)[i] = (List.ofFn π)[i] := List.getElem_take
          rw [hget] at heq
          simp only [List.getElem_ofFn] at heq
          have hfin : (⟨i, by omega⟩ : Fin n) = ⟨k, hk_n⟩ := π.injective heq
          have hnat : i = k := by simpa using congr_arg Fin.val hfin
          omega
        have hcnt0 : ((List.ofFn π).take k).count (List.ofFn π)[k] = 0 :=
          List.count_eq_zero.mpr hnot_mem
        have hlen_k : ((List.ofFn π).take k).length = k := by simp [Nat.le_of_succ_le hk]
        have hint := applyTopplingSeq_coe_int hleg_k (List.ofFn π)[k]
        rw [hlen_k, hcnt0] at hint
        have hval : c (List.ofFn π)[k] = n - 1 - k := by simp [π, apply_canonTopp]
        simp only [Pi.add_apply, allOnesConfig_apply, Nat.cast_add, Nat.cast_one,
          Nat.cast_zero, mul_zero, sub_zero, hval] at hint
        omega
    have htake_n : (List.ofFn π).take n = List.ofFn π :=
      List.take_of_length_le (by simp)
    have hleg : IsLegalTopplingSeq (c + allOnesConfig n) (List.ofFn π) :=
      htake_n ▸ htake_leg n le_rfl
    refine ⟨hleg, ?_⟩
    rw [applyTopplingSeq_eq_of_forall_count_eq_one hleg hcount]
    exact hc.1.1
  constructor
  · intro hS
    have hperm : S.Perm (List.ofFn π) := isTopplingSeq_perm hS hcanon_top
    have hlen : S.length = n := by simpa using hperm.length_eq
    have hnodup : S.Nodup := hperm.nodup_iff.mpr (List.nodup_ofFn.mpr π.injective)
    let g : Fin n → Fin n := fun r ↦ S[r.1]'(by omega)
    have hg_inj : Function.Injective g := fun r₁ r₂ hr ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hr)
    have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g hg_bij
    have hle_pt : ∀ r : Fin n, c (π r) ≤ c (σ r) := by
      intro r
      have hleg_take : IsLegalTopplingSeq (c + allOnesConfig n) (S.take r.1) :=
        ((isLegalTopplingSeq_append (S₁ := S.take r.1) (S₂ := S.drop r.1)).mp
          (by simpa using hS.1)).1
      have hge : n ≤ applyTopplingSeq (c + allOnesConfig n) (S.take r.1) (σ r) :=
        (isLegalTopplingSeq_iff_forall_take.mp hS.1) r.1 (by omega)
      have hnot_mem : σ r ∉ S.take r.1 := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        have hi_lt : i < r.1 := by simpa [hlen, le_of_lt r.isLt] using hi
        have hget : (S.take r.1)[i] = S[i] := List.getElem_take
        rw [hget] at heq
        have : i = r.1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
        omega
      have hcnt0 : (S.take r.1).count (σ r) = 0 := List.count_eq_zero.mpr hnot_mem
      have hlen_r : (S.take r.1).length = r.1 := by simp [hlen, le_of_lt r.isLt]
      have hint := applyTopplingSeq_coe_int hleg_take (σ r)
      rw [hlen_r, hcnt0] at hint
      simp only [Pi.add_apply, allOnesConfig_apply, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero, mul_zero, sub_zero] at hint
      rw [apply_canonTopp hn c hc r]
      omega
    have hsum_eq : ∑ r : Fin n, c (π r) = ∑ r : Fin n, c (σ r) := by
      rw [Equiv.sum_comp π c, Equiv.sum_comp σ c]
    have hpt_eq : ∀ r : Fin n, c (π r) = c (σ r) := fun r ↦
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle_pt k).mp hsum_eq r (Finset.mem_univ r)
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    have hc_eq := hpt_eq ⟨j, by omega⟩
    have hinj := ((isMinRecurrentConfig_iff hn).mp hc).2
    simpa [σ, g, π] using (hinj hc_eq).symm
  · rintro rfl
    exact hcanon_top

end Papers.arxiv_2309_11788
