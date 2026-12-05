module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.BinaryTreeSpectrum
public import PaperLib.Probability.BranchingProcess.MarkedLeafGeneration
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2303_04069.LargeFamilyKernels

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Bi-Type Rescue Branching Space, Site Frequency Spectrum, and Couplings

This module constructs the canonical continuous-time bi-type Ulam–Harris rescue branching space
for `arXiv:2303.04069v1` (`2023-03-07`), its sensitive and resistant population counts,
ancestral-resistant cell sets and events `A_k^N`, the sensitive/resistant neutral-mutation SFS
decomposition `S_i^N(t) = S̄_i^N(t) + S̲_i^N(t)`, large-family SFS sums `S_{x₁,x₂}^N(t)`, and
exact measure-preserving couplings to `ProbabilityTheory.markedBinaryGWMeasure` and
`ProbabilityTheory.ctBinaryTreeMeasure` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04069.SensTreeConfig`, `Papers.arxiv_2303_04069.RescueConfig`,
  `Papers.arxiv_2303_04069.sensTreeMeasure`, `Papers.arxiv_2303_04069.rescueCellMeasure`,
  `Papers.arxiv_2303_04069.rescuePopMeasure`: canonical single-founder and `N`-founder
  continuous-time rescue branching measures.
* `Papers.arxiv_2303_04069.sensAlive`, `Papers.arxiv_2303_04069.ancestralResistant`,
  `Papers.arxiv_2303_04069.sensOrAncAlive`, `Papers.arxiv_2303_04069.sensBirthTime`,
  `Papers.arxiv_2303_04069.ancestralResistantSet`, `Papers.arxiv_2303_04069.ancestralEvent`,
  `Papers.arxiv_2303_04069.ancestralResistantCount`,
  `Papers.arxiv_2303_04069.popAncestralResistantCount`.
* `Papers.arxiv_2303_04069.popSFS`, `Papers.arxiv_2303_04069.popSFSResistant`,
  `Papers.arxiv_2303_04069.popSFSSensitive`, `Papers.arxiv_2303_04069.popSFSInterval`,
  `Papers.arxiv_2303_04069.popSFSResistantInterval`,
  `Papers.arxiv_2303_04069.popSFSSensitiveInterval`,
  `Papers.arxiv_2303_04069.inLargeFamilyRange`.

## Source correspondence

* Section 2 (`main.tex:111-158`): bi-type continuous-time rescue Markov
  branching process with neutral mutations at birth, ancestral resistant cells, and SFS
  decompositions.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

/-! ### Configuration spaces and canonical product measures -/

/-- Vertex sample for sensitive cells: `(holdingTime, divides, daughterMutates, neutralMutations)`.
-/
abbrev SensVertex : Type := ℝ × Bool × (ℕ → Bool) × ℕ

/-- Ulam–Harris configuration for the sensitive phase of a single founder cell. -/
abbrev SensTreeConfig : Type := List ℕ → SensVertex

/-- Ulam–Harris configuration for a single rescue cell lineage: `(sensitivePhase, resistantTrees)`.
-/
abbrev RescueConfig : Type := SensTreeConfig × (List ℕ → ℝ × Bool × ℕ)

private lemma clampProb_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.projIcc 0 1 zero_le_one x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

/-- Single-vertex probability measure for sensitive holding time, binary fission indicator,
independent per-daughter resistance indicators, and neutral birth mutations. -/
noncomputable def sensVertexMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) : Measure SensVertex :=
  (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
    ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))).prod
      ((Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)).prod ν))

theorem sensVertexMeasure_def (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    sensVertexMeasure b₀ d₀ γ_N ν =
      (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
        ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))).prod
          ((Measure.infinitePi fun _ : ℕ ↦
            bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)).prod ν)) := by
  rfl

instance instIsProbabilityMeasureSensVertexMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sensVertexMeasure b₀ d₀ γ_N ν) := by
  rw [sensVertexMeasure_def]
  have : IsProbabilityMeasure
      (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
    split_ifs
    · exact isProbabilityMeasure_expMeasure ‹_›
    · infer_instance
  infer_instance

/-- Product probability law for the sensitive phase starting from one initial sensitive cell. -/
noncomputable def sensTreeMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) : Measure SensTreeConfig :=
  Measure.infinitePi fun _ : List ℕ ↦ sensVertexMeasure b₀ d₀ γ_N ν

theorem sensTreeMeasure_def (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    sensTreeMeasure b₀ d₀ γ_N ν =
      Measure.infinitePi fun _ : List ℕ ↦ sensVertexMeasure b₀ d₀ γ_N ν := by
  rfl

instance instIsProbabilityMeasureSensTreeMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sensTreeMeasure b₀ d₀ γ_N ν) := by
  rw [sensTreeMeasure_def]
  infer_instance

/-- Canonical product probability measure for one initial sensitive founder cell and all its
sensitive and resistant progeny. -/
noncomputable def rescueCellMeasure (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) :
    Measure RescueConfig :=
  (sensTreeMeasure b₀ d₀ γ_N ν).prod (ctBinaryTreeMeasure b₁ d₁ ν)

theorem rescueCellMeasure_def (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) :
    rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν =
      (sensTreeMeasure b₀ d₀ γ_N ν).prod (ctBinaryTreeMeasure b₁ d₁ ν) := by
  rfl

instance instIsProbabilityMeasureRescueCellMeasure (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
  rw [rescueCellMeasure_def]
  infer_instance

/-- Canonical product probability measure for `N` i.i.d. initial sensitive founder cells
(`(Z₀^N(0), Z₁^N(0)) = (N, 0)`). -/
noncomputable def rescuePopMeasure (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) (N : ℕ) :
    Measure (Fin N → RescueConfig) :=
  Measure.pi fun _ : Fin N ↦ rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν

theorem rescuePopMeasure_def (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) (N : ℕ) :
    rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N =
      Measure.pi fun _ : Fin N ↦ rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν := by
  rfl

instance instIsProbabilityMeasureRescuePopMeasure (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) (N : ℕ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [rescuePopMeasure_def]
  infer_instance

/-! ### Sensitive genealogy, ancestral resistant cells, and birth times -/

/-- Subtree shift `u ↦ η (v ++ u)` on sensitive configurations. -/
def sensShift (v : List ℕ) (η : SensTreeConfig) : SensTreeConfig :=
  fun u ↦ η (v ++ u)

theorem sensShift_def (v : List ℕ) (η : SensTreeConfig) :
    sensShift v η = fun u ↦ η (v ++ u) := by rfl

@[simp, grind =]
theorem sensShift_apply (v : List ℕ) (η : SensTreeConfig) (u : List ℕ) :
    sensShift v η u = η (v ++ u) := by rfl

@[simp, grind =]
theorem sensShift_nil (η : SensTreeConfig) : sensShift [] η = η := by rfl

@[simp, grind =]
theorem sensShift_append (v w : List ℕ) (η : SensTreeConfig) :
    sensShift (v ++ w) η = sensShift w (sensShift v η) := by
  ext u <;> simp [List.append_assoc]

@[fun_prop]
theorem measurable_sensShift (v : List ℕ) : Measurable (sensShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

theorem measurePreserving_sensShift (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (v : List ℕ) :
    MeasurePreserving (sensShift v) (sensTreeMeasure b₀ d₀ γ_N ν)
      (sensTreeMeasure b₀ d₀ γ_N ν) where
  measurable := measurable_sensShift v
  map_eq := by
    rw [show sensShift v = fun η u ↦ η (v ++ u) from rfl, sensTreeMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : List ℕ ↦ sensVertexMeasure b₀ d₀ γ_N ν)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

/-- Recursive indicator of whether word `u` is a **sensitive** cell (born sensitive without
having mutated to resistance; the root `[]` is always sensitive). -/
def sensAlive (η : SensTreeConfig) : List ℕ → Bool
  | [] => true
  | i :: w => decide (i < 2) && (η []).2.1 && !(η []).2.2.1 i && sensAlive (sensShift [i] η) w

@[simp, grind =]
theorem sensAlive_nil (η : SensTreeConfig) : sensAlive η [] = true := by rfl

@[simp, grind =]
theorem sensAlive_cons (η : SensTreeConfig) (i : ℕ) (w : List ℕ) :
    sensAlive η (i :: w) =
      (decide (i < 2) && (η []).2.1 && !(η []).2.2.1 i && sensAlive (sensShift [i] η) w) := by
  rfl

@[simp, grind =]
theorem sensAlive_append (η : SensTreeConfig) (v w : List ℕ) :
    sensAlive η (v ++ w) = (sensAlive η v && sensAlive (sensShift v η) w) := by
  induction v generalizing η with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, sensAlive_cons, Bool.and_assoc]
    rw [ih (sensShift [i] η), ← sensShift_append, List.singleton_append]

@[fun_prop]
theorem measurable_sensAlive (u : List ℕ) :
    Measurable (fun η : SensTreeConfig ↦ sensAlive η u) := by
  have hand : ∀ {f g : SensTreeConfig → Bool},
      Measurable f → Measurable g → Measurable fun η ↦ f η && g η := fun hf hg ↦
    (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp (hf.prodMk hg)
  induction u with
  | nil => simp only [sensAlive_nil]; exact measurable_const
  | cons i w ih =>
    simp only [sensAlive_cons]
    have h1 : Measurable (fun η : SensTreeConfig ↦ decide (i < 2) && (η []).2.1) :=
      hand measurable_const (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply [])))
    have h2 : Measurable (fun η : SensTreeConfig ↦ !(η []).2.2.1 i) :=
      (measurable_of_countable fun b : Bool ↦ !b).comp
        ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp
            (measurable_snd.comp (measurable_pi_apply [])))))
    exact hand (hand h1 h2) (ih.comp (measurable_sensShift [i]))

theorem lt_two_of_sensAlive {η : SensTreeConfig} {u : List ℕ}
    (hu : sensAlive η u = true) : ∀ j ∈ u, j < 2 := by
  induction u generalizing η with
  | nil => intro _ h; cases h
  | cons i w ih =>
    rw [sensAlive_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hu
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hw
    · exact hu.1.1.1
    · exact ih hu.2 j hw

/-- Indicator that `u ≠ []` is an **ancestral resistant** cell: its mother `u.dropLast` is
an alive sensitive cell that divides and `u` mutates to resistance at birth. -/
def ancestralResistant (η : SensTreeConfig) : List ℕ → Bool
  | [] => false
  | [i] => decide (i < 2) && (η []).2.1 && (η []).2.2.1 i
  | i :: j :: w =>
    decide (i < 2) && (η []).2.1 && !(η []).2.2.1 i && ancestralResistant (sensShift [i] η) (j :: w)

@[simp, grind =]
theorem ancestralResistant_nil (η : SensTreeConfig) : ancestralResistant η [] = false := by rfl

@[simp, grind =]
theorem ancestralResistant_singleton (η : SensTreeConfig) (i : ℕ) :
    ancestralResistant η [i] = (decide (i < 2) && (η []).2.1 && (η []).2.2.1 i) := by rfl

@[simp, grind =]
theorem ancestralResistant_cons_cons (η : SensTreeConfig) (i j : ℕ) (w : List ℕ) :
    ancestralResistant η (i :: j :: w) =
      (decide (i < 2) && (η []).2.1 && !(η []).2.2.1 i &&
        ancestralResistant (sensShift [i] η) (j :: w)) := by rfl

theorem ancestralResistant_append_singleton (η : SensTreeConfig) (v : List ℕ) (i : ℕ) :
    ancestralResistant η (v ++ [i]) =
      (sensAlive η v && decide (i < 2) && (η v).2.1 && (η v).2.2.1 i) := by
  induction v generalizing η with
  | nil => simp
  | cons j u ih =>
    cases u with
    | nil => simp [sensShift_apply, Bool.and_assoc]
    | cons k u' =>
      rw [List.cons_append, List.cons_append, ancestralResistant_cons_cons,
        ← List.cons_append (a := k) (as := u') (bs := [i]), ih (sensShift [j] η), sensAlive_cons,
        ← sensShift_append, List.singleton_append]
      simp [Bool.and_assoc, ← sensShift_append]

@[fun_prop]
theorem measurable_ancestralResistant (u : List ℕ) :
    Measurable (fun η : SensTreeConfig ↦ ancestralResistant η u) := by
  cases u with
  | nil => simp only [ancestralResistant_nil]; exact measurable_const
  | cons i w =>
    have hm : ∀ (v : List ℕ) (j : ℕ),
        Measurable (fun η : SensTreeConfig ↦
          sensAlive η v && decide (j < 2) && (η v).2.1 && (η v).2.2.1 j) := by
      intro v j
      have hand : ∀ {f g : SensTreeConfig → Bool},
          Measurable f → Measurable g → Measurable fun η ↦ f η && g η := fun hf hg ↦
        (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp (hf.prodMk hg)
      refine hand (hand (hand (measurable_sensAlive v) measurable_const)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply v))))
        ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply v)))))
    have heq : (fun η : SensTreeConfig ↦ ancestralResistant η (i :: w)) = fun η ↦
        sensAlive η (i :: w).dropLast && decide ((i :: w).getLast (List.cons_ne_nil i w) < 2) &&
          (η (i :: w).dropLast).2.1 &&
          (η (i :: w).dropLast).2.2.1 ((i :: w).getLast (List.cons_ne_nil i w)) := by
      ext η
      rw [← ancestralResistant_append_singleton,
        List.dropLast_append_getLast (List.cons_ne_nil i w)]
    rw [heq]
    exact hm _ _

theorem lt_two_of_ancestralResistant {η : SensTreeConfig} {u : List ℕ}
    (hu : ancestralResistant η u = true) : ∀ j ∈ u, j < 2 := by
  cases u with
  | nil => simp at hu
  | cons i w =>
    have hne : i :: w ≠ [] := List.cons_ne_nil i w
    rw [← List.dropLast_append_getLast hne, ancestralResistant_append_singleton,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
    intro j hj
    rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj' | rfl
    · exact lt_two_of_sensAlive hu.1.1.1 j hj'
    · exact hu.1.1.2

theorem not_sensAlive_and_ancestralResistant {η : SensTreeConfig} {u : List ℕ} :
    ¬ (sensAlive η u = true ∧ ancestralResistant η u = true) := by
  cases u with
  | nil => simp
  | cons i w =>
    intro ⟨hs, ha⟩
    have hne : i :: w ≠ [] := List.cons_ne_nil i w
    rw [← List.dropLast_append_getLast hne] at hs ha
    rw [sensAlive_append, Bool.and_eq_true] at hs
    rw [ancestralResistant_append_singleton, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at ha
    have hs1 := hs.2
    simp only [sensAlive_cons, Bool.and_eq_true, sensShift_apply, List.append_nil,
      Bool.not_eq_true'] at hs1
    have hf : (η (i :: w).dropLast).2.2.1 ((i :: w).getLast hne) = false := hs1.1.2
    have ht : (η (i :: w).dropLast).2.2.1 ((i :: w).getLast hne) = true := ha.2
    exact Bool.false_ne_true (hf.symm.trans ht)

theorem ancestralResistant_antichain {η : SensTreeConfig} {u v : List ℕ}
    (hu : ancestralResistant η u = true) (hv : ancestralResistant η v = true)
    (huv : u <+: v) : u = v := by
  rcases huv with ⟨w, rfl⟩
  cases w with
  | nil => simp
  | cons k w' =>
    exfalso
    have hne : u ++ (k :: w') ≠ [] := by simp
    have hdrop : (u ++ (k :: w')).dropLast = u ++ (k :: w').dropLast := by
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil k w')]
    rw [← List.dropLast_append_getLast hne, ancestralResistant_append_singleton, hdrop,
      sensAlive_append, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at hv
    exact not_sensAlive_and_ancestralResistant ⟨hv.1.1.1.1, hu⟩

/-- Indicator that vertex `u` is either an alive sensitive cell or an ancestral resistant cell
(i.e. all strict ancestors of `u` are alive sensitive cells, so `u` was produced by a sensitive
division when `u ≠ []`). -/
def sensOrAncAlive (η : SensTreeConfig) (u : List ℕ) : Bool :=
  sensAlive η u || ancestralResistant η u

theorem sensOrAncAlive_def (η : SensTreeConfig) (u : List ℕ) :
    sensOrAncAlive η u = (sensAlive η u || ancestralResistant η u) := by rfl

@[simp, grind =]
theorem sensOrAncAlive_nil (η : SensTreeConfig) : sensOrAncAlive η [] = true := by
  simp [sensOrAncAlive]

theorem sensOrAncAlive_iff {η : SensTreeConfig} {u : List ℕ} :
    sensOrAncAlive η u = true ↔ sensAlive η u = true ∨ ancestralResistant η u = true := by
  simp [sensOrAncAlive]

theorem sensAlive_dropLast_of_sensOrAncAlive {η : SensTreeConfig} {u : List ℕ}
    (hu : sensOrAncAlive η u = true) (hne : u ≠ []) :
    sensAlive η u.dropLast = true := by
  rw [← List.dropLast_append_getLast hne] at hu
  rcases sensOrAncAlive_iff.mp hu with hs | ha
  · rw [sensAlive_append, Bool.and_eq_true] at hs
    exact hs.1
  · rw [ancestralResistant_append_singleton, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at ha
    exact ha.1.1.1

theorem ancestralResistant_prefix_disjoint_cones {η : SensTreeConfig} {u₁ u₂ : List ℕ}
    (h1 : ancestralResistant η u₁ = true) (h2 : ancestralResistant η u₂ = true) (hne : u₁ ≠ u₂) :
    Disjoint (Set.range (u₁ ++ ·)) (Set.range (u₂ ++ ·)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v₁, rfl⟩ ⟨v₂, hv⟩
  rcases List.append_eq_append_iff.mp hv with ⟨w, hw1, _⟩ | ⟨w, hw2, _⟩
  · exact hne.symm (ancestralResistant_antichain h2 h1 ⟨w, hw1.symm⟩)
  · exact hne (ancestralResistant_antichain h1 h2 ⟨w, hw2.symm⟩)

/-- Nonnegative sensitive holding time `max 0 (η u).1` at vertex `u`. -/
def sensHoldingTime (η : SensTreeConfig) (u : List ℕ) : ℝ :=
  max 0 (η u).1

theorem sensHoldingTime_def (η : SensTreeConfig) (u : List ℕ) :
    sensHoldingTime η u = max 0 (η u).1 := by rfl

@[simp, grind =]
theorem sensHoldingTime_shift (v : List ℕ) (η : SensTreeConfig) (u : List ℕ) :
    sensHoldingTime (sensShift v η) u = sensHoldingTime η (v ++ u) := by rfl

theorem sensHoldingTime_nonneg (η : SensTreeConfig) (u : List ℕ) :
    0 ≤ sensHoldingTime η u :=
  le_max_left 0 _

@[fun_prop]
theorem measurable_sensHoldingTime (u : List ℕ) :
    Measurable (fun η : SensTreeConfig ↦ sensHoldingTime η u) :=
  measurable_const.max (measurable_fst.comp (measurable_pi_apply u))

/-- Birth time of vertex `u` in the sensitive phase (sum of sensitive holding times of strict
ancestors of `u`). -/
def sensBirthTime (η : SensTreeConfig) : List ℕ → ℝ
  | [] => 0
  | i :: w => sensHoldingTime η [] + sensBirthTime (sensShift [i] η) w

@[simp, grind =]
theorem sensBirthTime_nil (η : SensTreeConfig) : sensBirthTime η [] = 0 := by rfl

@[simp, grind =]
theorem sensBirthTime_cons (η : SensTreeConfig) (i : ℕ) (w : List ℕ) :
    sensBirthTime η (i :: w) = sensHoldingTime η [] + sensBirthTime (sensShift [i] η) w := by rfl

@[simp, grind =]
theorem sensBirthTime_append (η : SensTreeConfig) (v w : List ℕ) :
    sensBirthTime η (v ++ w) = sensBirthTime η v + sensBirthTime (sensShift v η) w := by
  induction v generalizing η with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, sensBirthTime_cons]
    rw [ih (sensShift [i] η), ← sensShift_append, List.singleton_append, add_assoc]

theorem sensBirthTime_nonneg (η : SensTreeConfig) (u : List ℕ) : 0 ≤ sensBirthTime η u := by
  induction u generalizing η with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg (sensHoldingTime_nonneg η []) (ih (sensShift [i] η))

theorem sensBirthTime_le_of_prefix {η : SensTreeConfig} {w u : List ℕ} (hwu : w <+: u) :
    sensBirthTime η w ≤ sensBirthTime η u := by
  rcases hwu with ⟨v, rfl⟩
  rw [sensBirthTime_append]
  linarith [sensBirthTime_nonneg (sensShift w η) v]

@[fun_prop]
theorem measurable_sensBirthTime (u : List ℕ) :
    Measurable (fun η : SensTreeConfig ↦ sensBirthTime η u) := by
  induction u with
  | nil => simp only [sensBirthTime_nil]; exact measurable_const
  | cons i w ih =>
    simp only [sensBirthTime_cons]
    exact (measurable_sensHoldingTime []).add (ih.comp (measurable_sensShift [i]))

/-! ### Population observables, ancestral resistant events, and SFS decomposition -/

/-- Set of all sensitive-alive or ancestral-resistant vertices in `η`. -/
def sensBranchSet (η : SensTreeConfig) : Set (List ℕ) :=
  {u | sensOrAncAlive η u = true}

theorem sensBranchSet_def (η : SensTreeConfig) :
    sensBranchSet η = {u | sensOrAncAlive η u = true} := by rfl

@[simp, grind =]
theorem mem_sensBranchSet_iff {η : SensTreeConfig} {u : List ℕ} :
    u ∈ sensBranchSet η ↔ sensOrAncAlive η u = true := by rfl

/-- Set of ancestral resistant cells arising from a sensitive founder tree `η`. -/
def ancestralResistantSet (η : SensTreeConfig) : Set (List ℕ) :=
  {u | ancestralResistant η u = true}

theorem ancestralResistantSet_def (η : SensTreeConfig) :
    ancestralResistantSet η = {u | ancestralResistant η u = true} := by rfl

@[simp, grind =]
theorem mem_ancestralResistantSet_iff {η : SensTreeConfig} {u : List ℕ} :
    u ∈ ancestralResistantSet η ↔ ancestralResistant η u = true := by rfl

theorem ancestralResistantSet_subset_sensBranchSet (η : SensTreeConfig) :
    ancestralResistantSet η ⊆ sensBranchSet η :=
  fun _ hu ↦ sensOrAncAlive_iff.mpr (Or.inr hu)

/-- Number of ancestral resistant cells `N_R^{(1)}` produced by one sensitive founder cell. -/
def ancestralResistantCount (η : SensTreeConfig) : ℕ :=
  (ancestralResistantSet η).ncard

theorem ancestralResistantCount_def (η : SensTreeConfig) :
    ancestralResistantCount η = (ancestralResistantSet η).ncard := by rfl

@[simp, grind =]
theorem ancestralResistantCount_apply (η : SensTreeConfig) :
    ancestralResistantCount η = (ancestralResistantSet η).ncard := by rfl

/-- Event `A_k^N` that one initial sensitive cell has exactly `k` ancestral resistant cells
in its progeny. -/
def ancestralEvent (k : ℕ) : Set SensTreeConfig :=
  {η | ancestralResistantCount η = k}

theorem ancestralEvent_def (k : ℕ) :
    ancestralEvent k = {η | ancestralResistantCount η = k} := by rfl

@[simp, grind =]
theorem mem_ancestralEvent_iff {k : ℕ} {η : SensTreeConfig} :
    η ∈ ancestralEvent k ↔ ancestralResistantCount η = k := by rfl

/-- Total number of ancestral resistant cells `N_R^N` across `N` initial sensitive founders. -/
def popAncestralResistantCount {N : ℕ} (ωs : Fin N → RescueConfig) : ℕ :=
  ∑ j : Fin N, ancestralResistantCount (ωs j).1

theorem popAncestralResistantCount_def {N : ℕ} :
    popAncestralResistantCount = fun ωs : Fin N → RescueConfig ↦
      ∑ j : Fin N, ancestralResistantCount (ωs j).1 := by rfl

@[simp, grind =]
theorem popAncestralResistantCount_apply {N : ℕ} (ωs : Fin N → RescueConfig) :
    popAncestralResistantCount ωs = ∑ j : Fin N, ancestralResistantCount (ωs j).1 := by rfl

/-- Number of sensitive cells alive at time `t` in one sensitive founder tree `η`. -/
def sensCellCount (η : SensTreeConfig) (t : ℝ) : ℕ :=
  {u | sensAlive η u = true ∧ sensBirthTime η u ≤ t ∧
    t < sensBirthTime η u + sensHoldingTime η u}.ncard

theorem sensCellCount_def (η : SensTreeConfig) (t : ℝ) :
    sensCellCount η t =
      {u | sensAlive η u = true ∧ sensBirthTime η u ≤ t ∧
        t < sensBirthTime η u + sensHoldingTime η u}.ncard := by rfl

/-- Total number of sensitive cells `Z₀^N(t)` across `N` founders at time `t`. -/
def popSensitiveCount {N : ℕ} (ωs : Fin N → RescueConfig) (t : ℝ) : ℕ :=
  ∑ j : Fin N, sensCellCount (ωs j).1 t

theorem popSensitiveCount_def {N : ℕ} (ωs : Fin N → RescueConfig) (t : ℝ) :
    popSensitiveCount ωs t = ∑ j : Fin N, sensCellCount (ωs j).1 t := by rfl

/-- Number of resistant cells alive at time `t` in one founder rescue tree `ω`. -/
noncomputable def resCellCount (ω : RescueConfig) (t : ℝ) : ℕ := by
  classical
  exact if h : (ancestralResistantSet ω.1).Finite then
    ∑ u ∈ h.toFinset, ctPopSize (ctBinaryShift u ω.2) (t - sensBirthTime ω.1 u)
  else 0

theorem resCellCount_of_finite {ω : RescueConfig} (h : (ancestralResistantSet ω.1).Finite)
    (t : ℝ) :
    resCellCount ω t =
      ∑ u ∈ h.toFinset, ctPopSize (ctBinaryShift u ω.2) (t - sensBirthTime ω.1 u) := by
  classical
  simp [resCellCount, h]

/-- Total number of resistant cells `Z₁^N(t)` across `N` founders at time `t`. -/
noncomputable def popResistantCount {N : ℕ} (ωs : Fin N → RescueConfig) (t : ℝ) : ℕ :=
  ∑ j : Fin N, resCellCount (ωs j) t

theorem popResistantCount_def {N : ℕ} (ωs : Fin N → RescueConfig) (t : ℝ) :
    popResistantCount ωs t = ∑ j : Fin N, resCellCount (ωs j) t := by rfl

/-- Number of resistant cells at time `t` carrying the neutral mutations created at
sensitive-division-born vertex `w` (`w ≠ []`, `sensOrAncAlive η w = true`). -/
noncomputable def resDescCountOfSens (ω : RescueConfig) (w : List ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : (ancestralResistantSet ω.1).Finite then
    ∑ u ∈ h.toFinset with w <+: u, ctPopSize (ctBinaryShift u ω.2) (t - sensBirthTime ω.1 u)
  else 0

theorem resDescCountOfSens_of_finite {ω : RescueConfig}
    (h : (ancestralResistantSet ω.1).Finite) (w : List ℕ) (t : ℝ) :
    resDescCountOfSens ω w t =
      ∑ u ∈ h.toFinset with w <+: u,
        ctPopSize (ctBinaryShift u ω.2) (t - sensBirthTime ω.1 u) := by
  classical
  simp [resDescCountOfSens, h]

/-- Single-founder resistant-division neutral-mutation SFS `S̄_i^{(1)}(t)` counting neutral
mutations born in a resistant cell that are carried by exactly `i` resistant cells at time `t`. -/
noncomputable def sfsResistantCell (ω : RescueConfig) (i : ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : (ancestralResistantSet ω.1).Finite then
    ∑ u ∈ h.toFinset, ctNeutralSFS (ctBinaryShift u ω.2) i (t - sensBirthTime ω.1 u)
  else 0

theorem sfsResistantCell_of_finite {ω : RescueConfig} (h : (ancestralResistantSet ω.1).Finite)
    (i : ℕ) (t : ℝ) :
    sfsResistantCell ω i t =
      ∑ u ∈ h.toFinset, ctNeutralSFS (ctBinaryShift u ω.2) i (t - sensBirthTime ω.1 u) := by
  classical
  simp [sfsResistantCell, h]

theorem sfsResistantCell_of_infinite {ω : RescueConfig} (h : (ancestralResistantSet ω.1).Infinite)
    (i : ℕ) (t : ℝ) : sfsResistantCell ω i t = 0 := by
  classical
  have hn : ¬ (ancestralResistantSet ω.1).Finite := h
  simp [sfsResistantCell, hn]

/-- Single-founder sensitive-division neutral-mutation SFS `S̲_i^{(1)}(t)` counting neutral
mutations born at a sensitive division that are carried by exactly `i` resistant cells at time `t`.
-/
noncomputable def sfsSensitiveCell (ω : RescueConfig) (i : ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : (sensBranchSet ω.1).Finite then
    ∑ w ∈ h.toFinset with
        w ≠ [] ∧ sensBirthTime ω.1 w ≤ t ∧ resDescCountOfSens ω w t = i,
      (ω.1 w).2.2.2
  else 0

theorem sfsSensitiveCell_of_finite {ω : RescueConfig} (h : (sensBranchSet ω.1).Finite)
    (i : ℕ) (t : ℝ) :
    sfsSensitiveCell ω i t =
      ∑ w ∈ h.toFinset with
          w ≠ [] ∧ sensBirthTime ω.1 w ≤ t ∧ resDescCountOfSens ω w t = i,
        (ω.1 w).2.2.2 := by
  classical
  simp [sfsSensitiveCell, h]

theorem sfsSensitiveCell_of_infinite {ω : RescueConfig} (h : (sensBranchSet ω.1).Infinite)
    (i : ℕ) (t : ℝ) : sfsSensitiveCell ω i t = 0 := by
  classical
  have hn : ¬ (sensBranchSet ω.1).Finite := h
  simp [sfsSensitiveCell, hn]

/-- Single-founder total SFS `S_i^{(1)}(t) = S̄_i^{(1)}(t) + S̲_i^{(1)}(t)`. -/
noncomputable def sfsTotalCell (ω : RescueConfig) (i : ℕ) (t : ℝ) : ℕ :=
  sfsResistantCell ω i t + sfsSensitiveCell ω i t

@[simp, grind =]
theorem sfsTotalCell_apply (ω : RescueConfig) (i : ℕ) (t : ℝ) :
    sfsTotalCell ω i t = sfsResistantCell ω i t + sfsSensitiveCell ω i t := by rfl

/-- Total resistant-origin SFS `S̄_i^N(t)` across `N` initial sensitive founders. -/
noncomputable def popSFSResistant {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) : ℕ :=
  ∑ j : Fin N, sfsResistantCell (ωs j) i t

@[simp, grind =]
theorem popSFSResistant_apply {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) :
    popSFSResistant ωs i t = ∑ j : Fin N, sfsResistantCell (ωs j) i t := by rfl

/-- Total sensitive-origin SFS `S̲_i^N(t)` across `N` initial sensitive founders. -/
noncomputable def popSFSSensitive {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) : ℕ :=
  ∑ j : Fin N, sfsSensitiveCell (ωs j) i t

@[simp, grind =]
theorem popSFSSensitive_apply {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) :
    popSFSSensitive ωs i t = ∑ j : Fin N, sfsSensitiveCell (ωs j) i t := by rfl

/-- Total population SFS `S_i^N(t) = S̄_i^N(t) + S̲_i^N(t)` across `N` founders. -/
noncomputable def popSFS {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) : ℕ :=
  popSFSResistant ωs i t + popSFSSensitive ωs i t

@[simp, grind =]
theorem popSFS_apply {N : ℕ} (ωs : Fin N → RescueConfig) (i : ℕ) (t : ℝ) :
    popSFS ωs i t = popSFSResistant ωs i t + popSFSSensitive ωs i t := by rfl

/-- Large-family frequency predicate `i ∈ (x₁ e^{λ₁ t}, x₂ e^{λ₁ t})` with `x₁, x₂ ∈ (0, ∞]`. -/
def inLargeFamilyRange (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) (i : ℕ) : Prop :=
  x₁ * ENNReal.ofReal (Real.exp (lam1 * t)) < (i : ℝ≥0∞) ∧
    (i : ℝ≥0∞) < x₂ * ENNReal.ofReal (Real.exp (lam1 * t))

theorem inLargeFamilyRange_iff (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) (i : ℕ) :
    inLargeFamilyRange lam1 t x₁ x₂ i ↔
      x₁ * ENNReal.ofReal (Real.exp (lam1 * t)) < (i : ℝ≥0∞) ∧
        (i : ℝ≥0∞) < x₂ * ENNReal.ofReal (Real.exp (lam1 * t)) := by rfl

theorem inLargeFamilyRange_top_iff {lam1 t x₁ : ℝ} (hx₁ : 0 < x₁) (i : ℕ) :
    inLargeFamilyRange lam1 t (ENNReal.ofReal x₁) ⊤ i ↔
      x₁ * Real.exp (lam1 * t) < (i : ℝ) := by
  have hexp : 0 < Real.exp (lam1 * t) := Real.exp_pos _
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (x₁ * Real.exp (lam1 * t)) :=
    ENNReal.ofReal_pos.mpr (mul_pos hx₁ hexp)
  rw [inLargeFamilyRange_iff, ← ENNReal.ofReal_mul hx₁.le,
    ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hexp)]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [not_lt_of_gt hpos, not_lt_of_gt (mul_pos hx₁ hexp)]
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
    have hnat : (i : ℝ≥0∞) = ENNReal.ofReal (i : ℝ) := (ENNReal.ofReal_natCast i).symm
    rw [hnat, ENNReal.ofReal_lt_ofReal_iff hi_pos]
    simp

theorem inLargeFamilyRange_ofReal_iff {lam1 t x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 ≤ x₂) (i : ℕ) :
    inLargeFamilyRange lam1 t (ENNReal.ofReal x₁) (ENNReal.ofReal x₂) i ↔
      x₁ * Real.exp (lam1 * t) < (i : ℝ) ∧ (i : ℝ) < x₂ * Real.exp (lam1 * t) := by
  have hexp : 0 < Real.exp (lam1 * t) := Real.exp_pos _
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (x₁ * Real.exp (lam1 * t)) :=
    ENNReal.ofReal_pos.mpr (mul_pos hx₁ hexp)
  rw [inLargeFamilyRange_iff, ← ENNReal.ofReal_mul hx₁.le, ← ENNReal.ofReal_mul hx₂]
  simp only [← ENNReal.ofReal_natCast]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [not_lt_of_gt hpos, not_lt_of_gt (mul_pos hx₁ hexp)]
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
    rw [ENNReal.ofReal_lt_ofReal_iff hi_pos]
    by_cases h0 : x₂ = 0
    · simp [h0, ENNReal.ofReal_of_nonpos, hi_pos.not_gt]
    · rw [ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (lt_of_le_of_ne hx₂ (Ne.symm h0)) hexp)]

/-- Large-family resistant-origin SFS
`S̄_{x₁, x₂}^N(t) = ∑'_{i ∈ (x₁ e^{λ₁ t}, x₂ e^{λ₁ t})} S̄_i^N(t)`. -/
noncomputable def popSFSResistantInterval {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) : ℕ := by
  classical
  exact ∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSResistant ωs i t else 0

/-- Large-family sensitive-origin SFS
`S̲_{x₁, x₂}^N(t) = ∑'_{i ∈ (x₁ e^{λ₁ t}, x₂ e^{λ₁ t})} S̲_i^N(t)`. -/
noncomputable def popSFSSensitiveInterval {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) : ℕ := by
  classical
  exact ∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSSensitive ωs i t else 0

/-- Large-family total SFS
`S_{x₁, x₂}^N(t) = ∑'_{i ∈ (x₁ e^{λ₁ t}, x₂ e^{λ₁ t})} S_i^N(t)`. -/
noncomputable def popSFSInterval {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) : ℕ := by
  classical
  exact ∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then popSFS ωs i t else 0

theorem popSFSInterval_apply {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) :
    popSFSInterval ωs lam1 t x₁ x₂ = by
      classical
      exact ∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then popSFS ωs i t else 0 := by
  rfl

theorem popSFSResistantInterval_apply {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) :
    popSFSResistantInterval ωs lam1 t x₁ x₂ = by
      classical
      exact ∑' i : ℕ,
        if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSResistant ωs i t else 0 := by
  rfl

theorem popSFSSensitiveInterval_apply {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) :
    popSFSSensitiveInterval ωs lam1 t x₁ x₂ = by
      classical
      exact ∑' i : ℕ,
        if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSSensitive ωs i t else 0 := by
  rfl

end Papers.arxiv_2303_04069
