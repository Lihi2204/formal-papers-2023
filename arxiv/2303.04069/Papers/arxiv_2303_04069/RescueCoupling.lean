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

public import Papers.arxiv_2303_04069.Defs

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Rescue-Tree Couplings to Marked Binary Galton–Watson Trees

This module constructs the deterministic coupling from sensitive branching trees
`Papers.arxiv_2303_04069.sensTreeMeasure` (with auxiliary leaf-mark randomization
`Papers.arxiv_2303_04069.auxMarkMeasure`) to marked binary Galton–Watson trees
`ProbabilityTheory.markedBinaryGWMeasure`, matching Figure 3 of `arXiv:2303.04069v2` (`2023-03-07`).

## Main declarations

* `Papers.arxiv_2303_04069.auxMarkMeasure`: auxiliary Bernoulli mark product space on `List ℕ`.
* `Papers.arxiv_2303_04069.cellToMarkedTree`,
  `Papers.arxiv_2303_04069.subtreeToMarkedTree`: deterministic maps sending sensitive
  configurations and auxiliary marks to marked binary Galton–Watson trees (`Figure 3`).
* `Papers.arxiv_2303_04069.ulamHarrisAlive_cellToMarkedTree_iff`,
  `Papers.arxiv_2303_04069.mem_markedLeafSet_cellToMarkedTree_iff`,
  `Papers.arxiv_2303_04069.markedLeafCount_cellToMarkedTree`: exact preservation of alive sets,
  marked leaf sets, and ancestral resistant cell counts.
* `Papers.arxiv_2303_04069.sensTreeMeasure_prod_auxMark_map_cellToMarkedTree`,
  `Papers.arxiv_2303_04069.sensTreeMeasure_cond_divides_map_cellToMarkedTree`: measure-preserving
  identifications of unconditioned and root-dividing sensitive trees with marked binary
  Galton–Watson trees under standard Lean axioms.

## Source correspondence

* Section 3 (`main.tex:272-329`, `Tree_transform1_prob.PNG`, `Tree_transform2_prob.PNG`):
  coupling of sensitive-lineage ancestral resistant events to subcritical marked binary
  Galton–Watson trees conditioned on root division (`\mathcal{E}^{\mathcal{T}_N}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

/-! ### Auxiliary mark space and tree coupling map -/

/-- Auxiliary Bernoulli randomization space `List ℕ → Bool` used solely to extend leaf marks
from leaves to internal vertices in the measure-preserving coupling to
`ProbabilityTheory.markedBinaryGWMeasure`. -/
noncomputable def auxMarkMeasure (β : ℝ) : Measure (List ℕ → Bool) :=
  Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β)

theorem auxMarkMeasure_def (β : ℝ) :
    auxMarkMeasure β =
      Measure.infinitePi fun _ : List ℕ ↦
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β) := by rfl

instance instIsProbabilityMeasureAuxMarkMeasure (β : ℝ) :
    IsProbabilityMeasure (auxMarkMeasure β) := by
  rw [auxMarkMeasure_def]; infer_instance

/-- Deterministic coupling map sending a sensitive configuration `η` and auxiliary vertex marks `a`
to a marked binary Galton–Watson configuration `(ω_GW, mark)` matching Figure 3
(`Tree_transform1_prob.PNG` ↔ `Tree_transform2_prob.PNG`). -/
def cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool) :
    (List ℕ → ℕ) × (List ℕ → Bool) :=
  (fun w ↦ match h : w with
    | [] => if (η []).2.1 then 2 else 0
    | _ :: _ =>
      let b := (η w.dropLast).2.2.1 (w.getLast (h ▸ List.cons_ne_nil _ _))
      let d := (η w).2.1
      if !b && d then 2 else 0,
   fun w ↦ match h : w with
    | [] => if (η []).2.1 then a [] else false
    | _ :: _ =>
      let b := (η w.dropLast).2.2.1 (w.getLast (h ▸ List.cons_ne_nil _ _))
      let d := (η w).2.1
      if !b && d then a w else b)

/-- Subtree coupling map starting from a given child mutation indicator `rootMut : Bool` at the
root (used for the two child subtrees `[0]` and `[1]` of a dividing root). -/
def subtreeToMarkedTree (rootMut : Bool) (η : SensTreeConfig) (a : List ℕ → Bool) :
    (List ℕ → ℕ) × (List ℕ → Bool) :=
  (fun w ↦
    let b := match h : w with
      | [] => rootMut
      | _ :: _ => (η w.dropLast).2.2.1 (w.getLast (h ▸ List.cons_ne_nil _ _))
    let d := (η w).2.1
    if !b && d then 2 else 0,
   fun w ↦
    let b := match h : w with
      | [] => rootMut
      | _ :: _ => (η w.dropLast).2.2.1 (w.getLast (h ▸ List.cons_ne_nil _ _))
    let d := (η w).2.1
    if !b && d then a w else b)

@[fun_prop]
theorem measurable_cellToMarkedTree :
    Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) := by
  have hdiv : ∀ v, Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦ (p.1 v).2.1) := fun v ↦
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply v).comp measurable_fst))
  have hmut : ∀ v j, Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦ (p.1 v).2.2.1 j) :=
    fun v j ↦ (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp ((measurable_pi_apply v).comp measurable_fst))))
  refine Measurable.prodMk (measurable_pi_iff.mpr fun w ↦ ?_) (measurable_pi_iff.mpr fun w ↦ ?_)
  · cases w with
    | nil => exact (measurable_of_countable fun b : Bool ↦ if b then 2 else 0).comp (hdiv [])
    | cons i u =>
      exact (measurable_of_countable fun q : Bool × Bool ↦ if !q.1 && q.2 then 2 else 0).comp
        ((hmut _ _).prodMk (hdiv _))
  · cases w with
    | nil =>
      exact (measurable_of_countable fun q : Bool × Bool ↦ if q.1 then q.2 else false).comp
        ((hdiv []).prodMk ((measurable_pi_apply []).comp measurable_snd))
    | cons i u =>
      exact (measurable_of_countable fun q : Bool × Bool × Bool ↦
        if !q.1 && q.2.1 then q.2.2 else q.1).comp
        ((hmut _ _).prodMk ((hdiv _).prodMk ((measurable_pi_apply _).comp measurable_snd)))

@[fun_prop]
theorem measurable_subtreeToMarkedTree :
    Measurable (fun p : Bool × SensTreeConfig × (List ℕ → Bool) ↦
      subtreeToMarkedTree p.1 p.2.1 p.2.2) := by
  have hdiv : ∀ v, Measurable (fun p : Bool × SensTreeConfig × (List ℕ → Bool) ↦
      (p.2.1 v).2.1) := fun v ↦
    measurable_fst.comp (measurable_snd.comp
      ((measurable_pi_apply v).comp (measurable_fst.comp measurable_snd)))
  have hmut : ∀ v j, Measurable (fun p : Bool × SensTreeConfig × (List ℕ → Bool) ↦
      (p.2.1 v).2.2.1 j) := fun v j ↦
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp
        ((measurable_pi_apply v).comp (measurable_fst.comp measurable_snd)))))
  refine Measurable.prodMk (measurable_pi_iff.mpr fun w ↦ ?_) (measurable_pi_iff.mpr fun w ↦ ?_)
  · cases w with
    | nil =>
      exact (measurable_of_countable fun q : Bool × Bool ↦ if !q.1 && q.2 then 2 else 0).comp
        (measurable_fst.prodMk (hdiv []))
    | cons i u =>
      exact (measurable_of_countable fun q : Bool × Bool ↦ if !q.1 && q.2 then 2 else 0).comp
        ((hmut _ _).prodMk (hdiv _))
  · cases w with
    | nil =>
      exact (measurable_of_countable fun q : Bool × Bool × Bool ↦
        if !q.1 && q.2.1 then q.2.2 else q.1).comp
        (measurable_fst.prodMk ((hdiv []).prodMk
          ((measurable_pi_apply []).comp (measurable_snd.comp measurable_snd))))
    | cons i u =>
      exact (measurable_of_countable fun q : Bool × Bool × Bool ↦
        if !q.1 && q.2.1 then q.2.2 else q.1).comp
        ((hmut _ _).prodMk ((hdiv _).prodMk
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))))

/-! ### Coupling lemmas relating `sensAlive`/`ancestralResistant` to marked GW trees -/

private lemma sensAlive_last_mut_false {η : SensTreeConfig} {j : ℕ} {w : List ℕ}
    (h : sensAlive η (j :: w) = true) :
    (η (j :: w).dropLast).2.2.1 ((j :: w).getLast (by simp)) = false := by
  have hdrop : (j :: w).dropLast ++ [(j :: w).getLast (by simp)] = j :: w :=
    List.dropLast_append_getLast (by simp)
  rw [← hdrop, sensAlive_append, Bool.and_eq_true, sensAlive_cons, Bool.and_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', sensShift_apply, List.append_nil] at h
  exact h.2.1.2

private lemma ancestralResistant_last_mut_true {η : SensTreeConfig} {j : ℕ} {w : List ℕ}
    (h : ancestralResistant η (j :: w) = true) :
    (η (j :: w).dropLast).2.2.1 ((j :: w).getLast (by simp)) = true := by
  have hdrop : (j :: w).dropLast ++ [(j :: w).getLast (by simp)] = j :: w :=
    List.dropLast_append_getLast (by simp)
  rw [← hdrop, ancestralResistant_append_singleton, Bool.and_eq_true] at h
  exact h.2

private lemma cellToMarkedTree_fst_of_sensAlive {η : SensTreeConfig} (a : List ℕ → Bool)
    {v : List ℕ} (hv : sensAlive η v = true) :
    (cellToMarkedTree η a).1 v = if (η v).2.1 then 2 else 0 := by
  cases v with
  | nil => simp [cellToMarkedTree]
  | cons j w =>
    simp [cellToMarkedTree, sensAlive_last_mut_false hv]

@[grind =]
theorem ulamHarrisAlive_cellToMarkedTree_iff (η : SensTreeConfig) (a : List ℕ → Bool)
    (u : List ℕ) :
    u ∈ ulamHarrisAliveSet (cellToMarkedTree η a).1 ↔ sensOrAncAlive η u = true := by
  induction u using List.reverseRecOn with
  | nil => simp only [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_nil, sensOrAncAlive_nil]
  | append_singleton v i ih =>
    rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_append, Bool.and_eq_true,
      ← mem_ulamHarrisAliveSet_iff, ih]
    rw [show ulamHarrisAlive (ulamHarrisShift v (cellToMarkedTree η a).1) [i] =
      decide (i < (cellToMarkedTree η a).1 v) by
      rw [ulamHarrisAlive_cons, ulamHarrisAlive_nil, Bool.and_true, ulamHarrisShift_apply,
        List.append_nil]]
    rw [decide_eq_true_eq, sensOrAncAlive_iff, sensOrAncAlive_iff, sensAlive_append,
      ancestralResistant_append_singleton]
    simp only [sensAlive_cons, sensShift_apply, List.append_nil, sensAlive_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨hvs | hva, hi⟩
      · rw [cellToMarkedTree_fst_of_sensAlive a hvs] at hi
        rcases hdiv : (η v).2.1
        · simp [hdiv] at hi
        · simp only [hdiv, ↓reduceIte] at hi
          rcases hmut : (η v).2.2.1 i
          · exact Or.inl ⟨hvs, ⟨⟨hi, rfl⟩, rfl⟩⟩
          · exact Or.inr ⟨⟨⟨hvs, hi⟩, rfl⟩, rfl⟩
      · exfalso
        cases v with
        | nil => simp at hva
        | cons j w =>
          simp only [cellToMarkedTree, ancestralResistant_last_mut_true hva] at hi
          simp at hi
    · rintro (⟨hvs, ⟨hi2, hdiv⟩, _⟩ | ⟨⟨⟨hvs, hi2⟩, hdiv⟩, _⟩)
      · exact ⟨Or.inl hvs, by simp [cellToMarkedTree_fst_of_sensAlive a hvs, hdiv, hi2]⟩
      · exact ⟨Or.inl hvs, by simp [cellToMarkedTree_fst_of_sensAlive a hvs, hdiv, hi2]⟩

@[grind =]
theorem mem_markedLeafSet_cellToMarkedTree_iff (η : SensTreeConfig) (a : List ℕ → Bool)
    (u : List ℕ) :
    u ∈ markedLeafSet (cellToMarkedTree η a) ↔ ancestralResistant η u = true := by
  rw [mem_markedLeafSet_iff, mem_ulamHarrisLeafSet_iff, ulamHarrisAlive_cellToMarkedTree_iff]
  cases u with
  | nil =>
    simp only [sensOrAncAlive_nil, cellToMarkedTree, ancestralResistant_nil, true_and]
    cases (η []).2.1 <;> simp
  | cons j w =>
    simp only [sensOrAncAlive_iff, cellToMarkedTree]
    constructor
    · rintro ⟨⟨hvs | hva, h0⟩, hm⟩
      · exfalso
        have hb := sensAlive_last_mut_false hvs
        rcases hdiv : (η (j :: w)).2.1
        · simp [hb, hdiv] at hm
        · simp [hb, hdiv] at h0
      · exact hva
    · intro hva
      have hb := ancestralResistant_last_mut_true hva
      exact ⟨⟨Or.inr hva, by simp [hb]⟩, by simp [hb]⟩

theorem markedLeafSet_cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool) :
    markedLeafSet (cellToMarkedTree η a) = ancestralResistantSet η := by
  ext u
  rw [mem_markedLeafSet_cellToMarkedTree_iff, mem_ancestralResistantSet_iff]

@[simp, grind =]
theorem markedLeafCount_cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool) :
    markedLeafCount (cellToMarkedTree η a) = ancestralResistantCount η := by
  rw [markedLeafCount_apply, ancestralResistantCount_apply, markedLeafSet_cellToMarkedTree]

private lemma measurable_subtreeToMarkedTree_pair (rootMut : Bool) :
    Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦
      subtreeToMarkedTree rootMut p.1 p.2) :=
  measurable_subtreeToMarkedTree.comp (measurable_const.prodMk measurable_id)

@[simp, grind =]
theorem cellToMarkedTree_nil_eq_two_iff (η : SensTreeConfig) (a : List ℕ → Bool) :
    (cellToMarkedTree η a).1 [] = 2 ↔ (η []).2.1 = true := by
  cases h : (η []).2.1 <;> simp [cellToMarkedTree, h]

@[simp, grind =]
theorem markedUlamHarrisShift_cons_cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool)
    (i : ℕ) :
    markedUlamHarrisShift [i] (cellToMarkedTree η a) =
      subtreeToMarkedTree ((η []).2.2.1 i) (sensShift [i] η) (fun w ↦ a (i :: w)) := by
  ext w
  · cases w with
    | nil =>
      simp only [markedUlamHarrisShift_fst, ulamHarrisShift_apply, List.singleton_append,
        cellToMarkedTree, subtreeToMarkedTree, sensShift_apply, List.append_nil,
        List.dropLast_singleton, List.getLast_singleton]
    | cons j u =>
      simp only [markedUlamHarrisShift_fst, ulamHarrisShift_apply, List.singleton_append,
        cellToMarkedTree, subtreeToMarkedTree, sensShift_apply]
      have hdrop : (i :: j :: u).dropLast = i :: (j :: u).dropLast := rfl
      have hlast : (i :: j :: u).getLast (by simp) = (j :: u).getLast (by simp) :=
        List.getLast_cons (by simp)
      simp [hdrop, hlast]
  · cases w with
    | nil =>
      simp only [markedUlamHarrisShift_snd_apply, List.singleton_append, cellToMarkedTree,
        subtreeToMarkedTree, sensShift_apply, List.append_nil, List.dropLast_singleton,
        List.getLast_singleton]
    | cons j u =>
      simp only [markedUlamHarrisShift_snd_apply, List.singleton_append, cellToMarkedTree,
        subtreeToMarkedTree, sensShift_apply]
      have hdrop : (i :: j :: u).dropLast = i :: (j :: u).dropLast := rfl
      have hlast : (i :: j :: u).getLast (by simp) = (j :: u).getLast (by simp) :=
        List.getLast_cons (by simp)
      simp [hdrop, hlast]

private lemma subtreeVertexMeasure_map {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hbd : b₀ < d₀)
    (hγ₀ : 0 ≤ γ_N) (hγ₁ : γ_N ≤ 1) :
    let p₀ := b₀ / (b₀ + d₀)
    let p_N := (1 - γ_N) * p₀
    let β_N := γ_N / (1 - p_N)
    ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)).prod
      ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p₀)).prod
        (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β_N)))).map
      (fun q : Bool × Bool × Bool ↦
        (if !q.1 && q.2.1 then (2 : ℕ) else 0, if !q.1 && q.2.1 then q.2.2 else q.1)) =
      (binaryOffspringMeasure (1 - p_N) 0 p_N).prod
        (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β_N)) := by
  intro p₀ p_N β_N
  have hp₀0 : 0 ≤ p₀ := div_nonneg hb₀.le (by linarith)
  have hp₀_lt : p₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp₀1 : p₀ ≤ 1 := hp₀_lt.le
  have hpN0 : 0 ≤ p_N := mul_nonneg (sub_nonneg.mpr hγ₁) hp₀0
  have hpN_lt : p_N < 1 := by
    have h1 : 1 - γ_N ≤ 1 := sub_le_self _ hγ₀
    have h2 : (1 - γ_N) * p₀ ≤ 1 * p₀ := mul_le_mul_of_nonneg_right h1 hp₀0
    linarith
  have hpN1 : p_N ≤ 1 := hpN_lt.le
  have h1mpN_pos : 0 < 1 - p_N := sub_pos.mpr hpN_lt
  have hβ₀ : 0 ≤ β_N := div_nonneg hγ₀ h1mpN_pos.le
  have hβ₁ : β_N ≤ 1 := by
    rw [div_le_one h1mpN_pos]
    have hpN_id : p_N = (1 - γ_N) * p₀ := rfl
    nlinarith
  have hβ_eq : (1 - p_N) * β_N = γ_N := mul_div_cancel₀ γ_N h1mpN_pos.ne'
  have h1mβ_eq : (1 - p_N) * (1 - β_N) = (1 - γ_N) * (1 - p₀) := by nlinarith [hβ_eq]
  let f : Bool × Bool × Bool → ℕ × Bool := fun q ↦
    (if !q.1 && q.2.1 then 2 else 0, if !q.1 && q.2.1 then q.2.2 else q.1)
  have hf_meas : Measurable f := measurable_of_countable f
  have hber_t : ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one x) {true} = ENNReal.ofReal x := by
    intro x hx
    rw [Set.projIcc_of_mem zero_le_one hx,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      ENNReal.ofReal_eq_coe_nnreal hx.1]; rfl
  have hber_f : ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one x) {false} =
        ENNReal.ofReal (1 - x) := by
    intro x hx
    rw [Set.projIcc_of_mem zero_le_one hx,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hx.2)]; rfl
  have hbin_2 : binaryOffspringMeasure (1 - p_N) 0 p_N {2} = ENNReal.ofReal p_N := by
    simp [binaryOffspringMeasure_apply]
  have hbin_0 : binaryOffspringMeasure (1 - p_N) 0 p_N {0} = ENNReal.ofReal (1 - p_N) := by
    simp [binaryOffspringMeasure_apply]
  have hbin_ne : ∀ {k : ℕ}, k ≠ 0 → k ≠ 2 →
      binaryOffspringMeasure (1 - p_N) 0 p_N {k} = 0 := fun hk0 hk2 ↦ by
    rw [binaryOffspringMeasure_apply]; simp [hk0, hk2]
  refine Measure.ext_of_singleton fun ⟨k, m⟩ ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton (k, m)),
    show ({(k, m)} : Set (ℕ × Bool)) = {k} ×ˢ {m} from (Set.singleton_prod_singleton).symm,
    Measure.prod_prod, Set.singleton_prod_singleton]
  rcases eq_or_ne k 2 with rfl | hk2
  · rcases m with _ | _
    · have hpre : f ⁻¹' {(2, false)} = {false} ×ˢ ({true} ×ˢ {false}) := by
        ext ⟨q1, q2, q3⟩; cases q1 <;> cases q2 <;> cases q3 <;> simp [f]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, hber_f γ_N ⟨hγ₀, hγ₁⟩,
        hber_t p₀ ⟨hp₀0, hp₀1⟩, hber_f β_N ⟨hβ₀, hβ₁⟩, hbin_2, ← mul_assoc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ₁)]
    · have hpre : f ⁻¹' {(2, true)} = {false} ×ˢ ({true} ×ˢ {true}) := by
        ext ⟨q1, q2, q3⟩; cases q1 <;> cases q2 <;> cases q3 <;> simp [f]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, hber_f γ_N ⟨hγ₀, hγ₁⟩,
        hber_t p₀ ⟨hp₀0, hp₀1⟩, hber_t β_N ⟨hβ₀, hβ₁⟩, hbin_2, ← mul_assoc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ₁)]
  · rcases eq_or_ne k 0 with rfl | hk0
    · rcases m with _ | _
      · have hpre : f ⁻¹' {(0, false)} = {false} ×ˢ ({false} ×ˢ (Set.univ : Set Bool)) := by
          ext ⟨q1, q2, q3⟩; cases q1 <;> cases q2 <;> cases q3 <;> simp [f]
        rw [hpre, Measure.prod_prod, Measure.prod_prod, hber_f γ_N ⟨hγ₀, hγ₁⟩,
          hber_f p₀ ⟨hp₀0, hp₀1⟩, measure_univ, mul_one, hbin_0, hber_f β_N ⟨hβ₀, hβ₁⟩,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ₁),
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hpN1)]
        congr 1; exact h1mβ_eq.symm
      · have hpre : f ⁻¹' {(0, true)} = {true} ×ˢ (Set.univ ×ˢ (Set.univ : Set Bool)) := by
          ext ⟨q1, q2, q3⟩; cases q1 <;> cases q2 <;> cases q3 <;> simp [f]
        rw [hpre, Measure.prod_prod, Measure.prod_prod, hber_t γ_N ⟨hγ₀, hγ₁⟩, measure_univ,
          measure_univ, mul_one, mul_one, hbin_0, hber_t β_N ⟨hβ₀, hβ₁⟩,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hpN1)]
        congr 1; exact hβ_eq.symm
    · have hpre : f ⁻¹' {(k, m)} = ∅ := by
        ext ⟨q1, q2, q3⟩; cases q1 <;> cases q2 <;> cases q3 <;>
          simp [f, hk2.symm, hk0.symm]
      rw [hpre, measure_empty, hbin_ne hk0 hk2, zero_mul]

private def piRect {ι : Type*} (α : ι → Type*) [∀ i, MeasurableSpace (α i)]
    (S : Set (∀ i, α i)) : Prop :=
  ∃ (s : Finset ι) (u : ∀ i, Set (α i)), (∀ i ∈ s, MeasurableSet (u i)) ∧ S = Set.pi (s : Set ι) u

private lemma pi_rect_basis {ι : Type*} (α : ι → Type*) [∀ i, MeasurableSpace (α i)] :
    MeasurableSpace.generateFrom {S | piRect α S} =
        (MeasurableSpace.pi : MeasurableSpace (∀ i, α i)) ∧
      IsPiSystem {S | piRect α S} := by
  classical
  refine ⟨le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_, ?_⟩
  · rintro _ ⟨s, u, hu, rfl⟩
    exact .pi s.countable_toSet fun i hi ↦ hu i hi
  · rw [show (MeasurableSpace.pi : MeasurableSpace (∀ i, α i)) =
        ⨆ i : ι, MeasurableSpace.comap (fun g : ∀ j, α j ↦ g i) inferInstance from rfl]
    refine iSup_le fun i S hS ↦ ?_
    rcases hS with ⟨U, hU, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨{i}, fun j ↦ if h : j = i then h ▸ U else Set.univ, fun j hj ↦ ?_, by ext f; simp⟩
    simp only [Finset.mem_singleton] at hj; subst hj; simpa using hU
  · rintro _ ⟨s₁, u₁, hu₁, rfl⟩ _ ⟨s₂, u₂, hu₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun i ↦
        (if i ∈ s₁ then u₁ i else Set.univ) ∩ (if i ∈ s₂ then u₂ i else Set.univ),
      fun i _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_ <;> split_ifs with h
      · exact hu₁ i h
      · exact MeasurableSet.univ
      · exact hu₂ i h
      · exact MeasurableSet.univ
    · ext f
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i (hi | hi)
        · exact ⟨by simp [hi, h1 i hi], by split_ifs with h <;> [exact h2 i h; trivial]⟩
        · exact ⟨by split_ifs with h <;> [exact h1 i h; trivial], by simp [hi, h2 i hi]⟩
      · intro h
        exact ⟨fun i hi ↦ by have := (h i (Or.inl hi)).1; simpa [hi] using this,
               fun i hi ↦ by have := (h i (Or.inr hi)).2; simpa [hi] using this⟩

private lemma infinitePi_prod_map_fst_snd {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (fun i ↦ (μ i).prod (ν i))).map
        (fun f : ∀ i, α i × β i ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  classical
  let unswap : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) :=
    fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hunswap : Measurable unswap :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  obtain ⟨h_genA, hpiA⟩ := pi_rect_basis α
  obtain ⟨h_genB, hpiB⟩ := pi_rect_basis β
  have hfinA : (Measure.infinitePi μ).FiniteSpanningSetsIn {S | piRect α S} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨∅, fun _ ↦ Set.univ, by simp, by simp⟩,
      fun _ ↦ measure_lt_top _ _, iUnion_const _⟩
  have hfinB : (Measure.infinitePi ν).FiniteSpanningSetsIn {S | piRect β S} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨∅, fun _ ↦ Set.univ, by simp, by simp⟩,
      fun _ ↦ measure_lt_top _ _, iUnion_const _⟩
  symm
  refine Measure.prod_eq_generateFrom h_genA h_genB hpiA hpiB hfinA hfinB ?_
  rintro _ ⟨s₁, u, hu, rfl⟩ _ ⟨s₂, v, hv, rfl⟩
  let s := s₁ ∪ s₂
  let u' : ∀ i, Set (α i) := fun i ↦ if i ∈ s₁ then u i else Set.univ
  let v' : ∀ i, Set (β i) := fun i ↦ if i ∈ s₂ then v i else Set.univ
  have hu' : ∀ i, MeasurableSet (u' i) := fun i ↦ by
    dsimp [u']; split_ifs with h <;> [exact hu i h; exact MeasurableSet.univ]
  have hv' : ∀ i, MeasurableSet (v' i) := fun i ↦ by
    dsimp [v']; split_ifs with h <;> [exact hv i h; exact MeasurableSet.univ]
  have hs1_eq : Set.pi (s₁ : Set ι) u = Set.pi (s : Set ι) u' := by
    ext f; simp only [Set.mem_pi, Finset.mem_coe, s, Finset.mem_union, u']
    constructor
    · intro h i _; split_ifs with hi <;> [exact h i hi; trivial]
    · intro h i hi; simpa [hi] using h i (Or.inl hi)
  have hs2_eq : Set.pi (s₂ : Set ι) v = Set.pi (s : Set ι) v' := by
    ext g; simp only [Set.mem_pi, Finset.mem_coe, s, Finset.mem_union, v']
    constructor
    · intro h i _; split_ifs with hi <;> [exact h i hi; trivial]
    · intro h i hi; simpa [hi] using h i (Or.inr hi)
  rw [hs1_eq, hs2_eq, Measure.infinitePi_pi _ fun i _ ↦ hu' i,
    Measure.infinitePi_pi _ fun i _ ↦ hv' i,
    ← Finset.prod_mul_distrib, Measure.map_apply hunswap
      ((MeasurableSet.pi s.countable_toSet fun i _ ↦ hu' i).prod
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ hv' i))]
  have hpre : unswap ⁻¹' (Set.pi (s : Set ι) u' ×ˢ Set.pi (s : Set ι) v') =
      Set.pi (s : Set ι) (fun i ↦ u' i ×ˢ v' i) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, unswap]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
           fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩
  rw [hpre, Measure.infinitePi_pi _ fun i _ ↦ (hu' i).prod (hv' i)]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (u' i) (v' i)

private lemma prod_infinitePi_map_pair {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  let pack : (∀ i, α i) × (∀ i, β i) → (∀ i, α i × β i) := fun p i ↦ (p.1 i, p.2 i)
  let unswap : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) :=
    fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hpack : Measurable pack :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hunswap : Measurable unswap :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hcomp : pack ∘ unswap = id := by ext f i <;> rfl
  rw [← infinitePi_prod_map_fst_snd μ ν, Measure.map_map hpack hunswap, hcomp, Measure.map_id]

private lemma prod_infinitePi_option_uncurry {γ ι₁ ι₂ : Type*}
    [MeasurableSpace γ] (μ₀ : Measure γ) [IsProbabilityMeasure μ₀]
    (ν : ι₂ → Measure γ) [∀ j, IsProbabilityMeasure (ν j)] :
    (μ₀.prod (Measure.infinitePi fun _ : ι₁ ↦ Measure.infinitePi ν)).map
        (fun (z : γ × (ι₁ → ι₂ → γ)) (k : Option (ι₁ × ι₂)) ↦
          Option.elim k z.1 (fun p ↦ z.2 p.1 p.2)) =
      Measure.infinitePi (fun k : Option (ι₁ × ι₂) ↦
        Option.elim k μ₀ (fun p ↦ ν p.2)) := by
  let uncurryT : (ι₁ → ι₂ → γ) → (ι₁ × ι₂ → γ) := fun f p ↦ f p.1 p.2
  have huncurryT : Measurable uncurryT :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hind := iIndepFun_uncurry_infinitePi' (fun (_ : ι₁) (j : ι₂) ↦ ν j) (fun _ _ ↦ measurable_id)
  have hflat : (Measure.infinitePi fun _ : ι₁ ↦ Measure.infinitePi ν).map uncurryT =
      Measure.infinitePi fun p : ι₁ × ι₂ ↦ ν p.2 := by
    have hm_id : (fun (ω : ι₁ → ι₂ → γ) (p : ι₁ × ι₂) ↦ id (ω p.1 p.2)) = uncurryT := rfl
    rw [← hm_id, hind.map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop)]
    congr 1; funext p
    rw [show (fun f : ι₁ → ι₂ → γ ↦ id (f p.1 p.2)) =
        (fun g : ι₂ → γ ↦ g p.2) ∘ (fun f : ι₁ → ι₂ → γ ↦ f p.1) from rfl,
      ← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  let eflat : (γ × (ι₁ × ι₂ → γ)) → (Option (ι₁ × ι₂) → γ) :=
    fun z k ↦ Option.elim k z.1 z.2
  have heflat : Measurable eflat := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    rcases k with _ | p
    · exact measurable_fst
    · exact (measurable_pi_apply p).comp measurable_snd
  have hcomp : (fun (z : γ × (ι₁ → ι₂ → γ)) (k : Option (ι₁ × ι₂)) ↦
      Option.elim k z.1 (fun p ↦ z.2 p.1 p.2)) =
      eflat ∘ Prod.map id uncurryT := by
    ext z k; rcases k with _ | ⟨i, j⟩ <;> rfl
  have : ∀ k : Option (ι₁ × ι₂),
      IsProbabilityMeasure (Option.elim k μ₀ (fun p ↦ ν p.2)) := by
    rintro (_ | ⟨_, j⟩) <;> dsimp <;> infer_instance
  rw [hcomp, ← Measure.map_map heflat (measurable_id.prodMap huncurryT),
    ← Measure.map_prod_map μ₀ _ measurable_id huncurryT, Measure.map_id, hflat]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  rw [Measure.map_apply heflat (.pi s.countable_toSet fun k _ ↦ ht k)]
  let s₂ : Finset (ι₁ × ι₂) := s.preimage some (Option.some_injective _).injOn
  have hpre : eflat ⁻¹' (Set.pi (s : Set (Option (ι₁ × ι₂))) t) =
      (if none ∈ s then t none else Set.univ) ×ˢ
        Set.pi (s₂ : Set (ι₁ × ι₂)) (fun p ↦ t (some p)) := by
    ext ⟨b, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s₂]
    constructor
    · intro h
      refine ⟨?_, fun p hp ↦ h (some p) (Finset.mem_preimage.mp hp)⟩
      split_ifs with h0
      · exact h none h0
      · trivial
    · rintro ⟨hb, hf⟩ k hk
      rcases k with _ | p
      · simp only [hk, ↓reduceIte] at hb; exact hb
      · exact hf p (Finset.mem_preimage.mpr hk)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun p _ ↦ ht (some p)]
  by_cases h0 : none ∈ s
  · simp only [h0, ↓reduceIte]
    rw [← Finset.mul_prod_erase s _ h0]
    congr 1
    refine Finset.prod_bij (fun p _ ↦ some p)
      (fun p hp ↦ Finset.mem_erase.mpr ⟨by simp, Finset.mem_preimage.mp hp⟩)
      (fun _ _ _ _ h ↦ Option.some.inj h)
      (fun x hx ↦ by
        rcases x with _ | p
        · exact absurd rfl (Finset.mem_erase.mp hx).1
        · exact ⟨p, Finset.mem_preimage.mpr (Finset.mem_erase.mp hx).2, rfl⟩)
      (fun _ _ ↦ rfl)
  · simp only [h0, ↓reduceIte, measure_univ, one_mul]
    refine Finset.prod_bij (fun p _ ↦ some p)
      (fun p hp ↦ Finset.mem_preimage.mp hp)
      (fun _ _ _ _ h ↦ Option.some.inj h)
      (fun x hx ↦ by
        rcases x with _ | p
        · exact absurd hx h0
        · exact ⟨p, Finset.mem_preimage.mpr hx, rfl⟩)
      (fun _ _ ↦ rfl)

private lemma map_infinitePi_subtreeCoords {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hbd : b₀ < d₀)
    (hγ₀ : 0 ≤ γ_N) (hγ₁ : γ_N ≤ 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    let p_N := divProb b₀ d₀ γ_N
    let β_N := leafMarkProb b₀ d₀ γ_N
    let B := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)
    let P := ((B.prod (sensTreeMeasure b₀ d₀ γ_N ν)).prod (auxMarkMeasure β_N))
    MeasurePreserving
      (fun q : (Bool × SensTreeConfig) × (List ℕ → Bool) ↦
        subtreeToMarkedTree q.1.1 q.1.2 q.2) P (markedBinaryGWMeasure p_N β_N) := by
  intro p_N β_N B P
  have hm_top : Measurable
      (fun q : (Bool × SensTreeConfig) × (List ℕ → Bool) ↦
        subtreeToMarkedTree q.1.1 q.1.2 q.2) :=
    measurable_subtreeToMarkedTree.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hm_top, ?_⟩
  have hp₀ : 0 ≤ b₀ / (b₀ + d₀) := div_nonneg hb₀.le (by linarith)
  have hp₀1 : b₀ / (b₀ + d₀) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpN_eq : p_N = (1 - γ_N) * (b₀ / (b₀ + d₀)) := by
    simp only [p_N, divProb_apply]; ring
  have hden1 : 0 < b₀ + d₀ := by linarith
  have hden2 : 0 < d₀ + b₀ * γ_N := by nlinarith
  have h1mpN : 0 < 1 - p_N := by
    have h2 : (1 - γ_N) * (b₀ / (b₀ + d₀)) ≤ 1 * (b₀ / (b₀ + d₀)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ hγ₀) hp₀
    have hp₀_lt : b₀ / (b₀ + d₀) < 1 := (div_lt_one hden1).mpr (by linarith)
    linarith [hpN_eq]
  have hpN_mem : p_N ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hpN_eq]
    refine ⟨mul_nonneg (sub_nonneg.mpr hγ₁) hp₀, ?_⟩
    have h2 : (1 - γ_N) * (b₀ / (b₀ + d₀)) ≤ 1 * (b₀ / (b₀ + d₀)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ hγ₀) hp₀
    linarith
  have hβ_eq : β_N = γ_N / (1 - p_N) := by
    simp only [β_N, leafMarkProb_apply]
    have h1mpN_eq : 1 - p_N = (d₀ + b₀ * γ_N) / (b₀ + d₀) := by
      rw [hpN_eq]; field_simp [hden1.ne']; ring
    rw [h1mpN_eq]; field_simp [hden1.ne', hden2.ne']
  have hβ_mem : β_N ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hβ_eq]
    refine ⟨div_nonneg hγ₀ h1mpN.le, (div_le_one h1mpN).mpr ?_⟩
    rw [hpN_eq]; nlinarith
  rw [markedBinaryGWMeasure_of_mem_Icc hpN_mem hβ_mem, gwTreeMeasure_def]
  set μ₀ := binaryOffspringMeasure (1 - p_N) 0 p_N
  set ν₀ := bernoulliMeasure true false ⟨β_N, hβ_mem⟩
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_binaryOffspringMeasure
    (sub_nonneg.mpr hpN_mem.2) le_rfl hpN_mem.1 (by ring)
  let B₀ := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))
  let M₀ := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)
  let repack : (Bool × SensTreeConfig) → (List ℕ → Bool × Bool) := fun q w ↦
    (match h : w with
      | [] => q.1
      | _ :: _ => (q.2 w.dropLast).2.2.1 (w.getLast (h ▸ List.cons_ne_nil _ _)),
     (q.2 w).2.1)
  have hrepack_meas : Measurable repack := by
    refine measurable_pi_iff.mpr fun w ↦ Measurable.prodMk ?_ ?_
    · cases w with
      | nil => exact measurable_fst
      | cons j u =>
        exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))))
    · exact measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply w).comp measurable_snd))
  have hrepack_law : (B.prod (sensTreeMeasure b₀ d₀ γ_N ν)).map repack =
      Measure.infinitePi (fun _ : List ℕ ↦ B.prod B₀) := by
    let idx₁ : List ℕ → Option (List ℕ × (Unit ⊕ ℕ)) := fun w ↦ match h : w with
      | [] => none
      | _ :: _ => some (w.dropLast, Sum.inr (w.getLast (h ▸ List.cons_ne_nil _ _)))
    let idx₂ : List ℕ → Option (List ℕ × (Unit ⊕ ℕ)) := fun w ↦ some (w, Sum.inl ())
    let idx : List ℕ × Bool → Option (List ℕ × (Unit ⊕ ℕ)) := fun p ↦
      if p.2 then idx₂ p.1 else idx₁ p.1
    have hidx_inj : Function.Injective idx := by
      rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ heq
      cases b₁ <;> cases b₂
      · simp only [idx, Bool.false_eq_true, ↓reduceIte] at heq
        cases w₁ <;> cases w₂ <;> simp only [idx₁] at heq
        · rfl
        · simp at heq
        · simp at heq
        · rename_i j₁ u₁ j₂ u₂
          have hpair := Option.some.inj heq
          have hdrop : (j₁ :: u₁).dropLast = (j₂ :: u₂).dropLast := congrArg Prod.fst hpair
          have hlast : (j₁ :: u₁).getLast (List.cons_ne_nil j₁ u₁) =
              (j₂ :: u₂).getLast (List.cons_ne_nil j₂ u₂) :=
            Sum.inr.inj (congrArg Prod.snd hpair)
          have h12 : j₁ :: u₁ = j₂ :: u₂ := by
            rw [← List.dropLast_append_getLast (List.cons_ne_nil j₁ u₁),
              ← List.dropLast_append_getLast (List.cons_ne_nil j₂ u₂), hdrop, hlast]
          exact Prod.ext h12 rfl
      · simp only [idx, Bool.false_eq_true, ↓reduceIte] at heq
        cases w₁ <;> simp [idx₁, idx₂] at heq
      · simp only [idx, Bool.false_eq_true, ↓reduceIte] at heq
        cases w₂ <;> simp [idx₁, idx₂] at heq
      · simp only [idx, ↓reduceIte, idx₂] at heq
        exact Prod.ext (Prod.ext_iff.mp (Option.some.inj heq)).1 rfl
    let ν_sub : Unit ⊕ ℕ → Measure Bool := fun s ↦ match s with
      | Sum.inl () => B₀
      | Sum.inr _ => M₀
    have hν_sub_prob : ∀ s : Unit ⊕ ℕ, IsProbabilityMeasure (ν_sub s) := by
      rintro (⟨⟩ | j) <;> dsimp [ν_sub] <;> infer_instance
    let splitV : SensVertex → (Unit ⊕ ℕ → Bool) := fun v s ↦ match s with
      | Sum.inl () => v.2.1
      | Sum.inr j => v.2.2.1 j
    have hsplitV : Measurable splitV := by
      refine measurable_pi_iff.mpr fun s ↦ ?_
      rcases s with ⟨⟩ | j
      · exact measurable_fst.comp measurable_snd
      · exact (measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hvertex_map :
        (sensVertexMeasure b₀ d₀ γ_N ν).map splitV = Measure.infinitePi ν_sub := by
      rw [sensVertexMeasure_def]
      have hprob_hold : IsProbabilityMeasure
          (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
        simp only [hden1, ↓reduceIte]
        exact isProbabilityMeasure_expMeasure hden1
      let proj₂ : SensVertex → Bool × (ℕ → Bool) := fun v ↦ (v.2.1, v.2.2.1)
      have hproj₂_meas : Measurable proj₂ :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hproj₂_map :
          ((if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
            (B₀.prod ((Measure.infinitePi fun _ : ℕ ↦ M₀).prod ν))).map proj₂ =
              B₀.prod (Measure.infinitePi fun _ : ℕ ↦ M₀) := by
        have hcomp : proj₂ = (Prod.map id Prod.fst) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul,
          ← Measure.map_prod_map B₀ _ measurable_id measurable_fst, Measure.map_id,
          Measure.map_fst_prod, measure_univ, one_smul]
      let pack : Bool × (ℕ → Bool) → (Unit ⊕ ℕ → Bool) := fun q s ↦ match s with
        | Sum.inl () => q.1
        | Sum.inr j => q.2 j
      have hpack : Measurable pack := by
        refine measurable_pi_iff.mpr fun s ↦ ?_
        rcases s with ⟨⟩ | j
        · exact measurable_fst
        · exact (measurable_pi_apply j).comp measurable_snd
      have hsplit_eq : splitV = pack ∘ proj₂ := by ext v s; rcases s with ⟨⟩ | j <;> rfl
      rw [hsplit_eq, ← Measure.map_map hpack hproj₂_meas, hproj₂_map]
      refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
      classical
      rw [Measure.map_apply hpack (.pi s.countable_toSet fun i _ ↦ ht i)]
      let sℕ : Finset ℕ := s.preimage Sum.inr Sum.inr_injective.injOn
      have hpre : pack ⁻¹' (Set.pi (s : Set (Unit ⊕ ℕ)) t) =
          (if Sum.inl () ∈ s then t (Sum.inl ()) else Set.univ) ×ˢ
            Set.pi (sℕ : Set ℕ) (fun j ↦ t (Sum.inr j)) := by
        ext ⟨b, f⟩
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, sℕ]
        constructor
        · intro h
          refine ⟨?_, fun j hj ↦ h (Sum.inr j) (Finset.mem_preimage.mp hj)⟩
          split_ifs with h0
          · exact h (Sum.inl ()) h0
          · trivial
        · rintro ⟨hb, hf⟩ k hk
          rcases k with ⟨⟩ | j
          · simp only [hk, ↓reduceIte] at hb; exact hb
          · exact hf j (Finset.mem_preimage.mpr hk)
      rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ ↦ ht (Sum.inr j)]
      by_cases h0 : Sum.inl () ∈ s
      · simp only [h0, ↓reduceIte]
        rw [← Finset.mul_prod_erase s _ h0]
        congr 1
        refine Finset.prod_bij (fun (j : ℕ) _ ↦ Sum.inr j)
          (fun j hj ↦ Finset.mem_erase.mpr ⟨by simp, Finset.mem_preimage.mp hj⟩)
          (fun _ _ _ _ h ↦ Sum.inr.inj h)
          (fun x hx ↦ by
            rcases x with ⟨⟩ | j
            · exact absurd rfl (Finset.mem_erase.mp hx).1
            · exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mp hx).2, rfl⟩)
          (fun _ _ ↦ rfl)
      · simp only [h0, ↓reduceIte, measure_univ, one_mul]
        refine Finset.prod_bij (fun (j : ℕ) _ ↦ Sum.inr j)
          (fun j hj ↦ Finset.mem_preimage.mp hj)
          (fun _ _ _ _ h ↦ Sum.inr.inj h)
          (fun x hx ↦ by
            rcases x with ⟨⟩ | j
            · exact absurd hx h0
            · exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩)
          (fun _ _ ↦ rfl)
    let μflat : Option (List ℕ × (Unit ⊕ ℕ)) → Measure Bool :=
      fun k ↦ Option.elim k B (fun p ↦ ν_sub p.2)
    have hμflat_prob : ∀ k, IsProbabilityMeasure (μflat k) := by
      rintro (_ | ⟨_, s⟩) <;> dsimp [μflat] <;> infer_instance
    let treeBool : SensTreeConfig → List ℕ → Unit ⊕ ℕ → Bool := fun η v s ↦ splitV (η v) s
    have htreeBool_meas : Measurable treeBool :=
      measurable_pi_iff.mpr fun v ↦ hsplitV.comp (measurable_pi_apply v)
    let toFlat : (Bool × (List ℕ → Unit ⊕ ℕ → Bool)) →
        (Option (List ℕ × (Unit ⊕ ℕ)) → Bool) :=
      fun z k ↦ Option.elim k z.1 (fun p ↦ z.2 p.1 p.2)
    have htoFlat_meas : Measurable toFlat := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      rcases k with _ | ⟨v, s⟩
      · exact measurable_fst
      · exact (measurable_pi_apply s).comp ((measurable_pi_apply v).comp measurable_snd)
    have htoFlat_law :
        (B.prod (Measure.infinitePi (fun _ : List ℕ ↦ Measure.infinitePi ν_sub))).map toFlat =
          Measure.infinitePi μflat :=
      prod_infinitePi_option_uncurry (ι₁ := List ℕ) B ν_sub
    let Φ₁ : (Bool × SensTreeConfig) → (Bool × (List ℕ → Unit ⊕ ℕ → Bool)) :=
      fun q ↦ (q.1, treeBool q.2)
    have hΦ₁_meas : Measurable Φ₁ :=
      measurable_fst.prodMk (htreeBool_meas.comp measurable_snd)
    have hΦ₁_map : (B.prod (sensTreeMeasure b₀ d₀ γ_N ν)).map Φ₁ =
        B.prod (Measure.infinitePi (fun _ : List ℕ ↦ Measure.infinitePi ν_sub)) := by
      change (B.prod (sensTreeMeasure b₀ d₀ γ_N ν)).map (Prod.map id treeBool) = _
      rw [← Measure.map_prod_map B (sensTreeMeasure b₀ d₀ γ_N ν) measurable_id htreeBool_meas,
        Measure.map_id, sensTreeMeasure_def,
        Measure.infinitePi_map_pi (fun _ : List ℕ ↦ sensVertexMeasure b₀ d₀ γ_N ν)
          (fun _ ↦ hsplitV)]
      congr 2; funext _; exact hvertex_map
    let uncurryPair : (List ℕ × Bool → Bool) → (List ℕ → Bool × Bool) := fun g w ↦
      (g (w, false), g (w, true))
    have huncurryPair : Measurable uncurryPair :=
      measurable_pi_iff.mpr fun w ↦
        (measurable_pi_apply (w, false)).prodMk (measurable_pi_apply (w, true))
    have hrepack_eq : repack =
        uncurryPair ∘ (fun (f : Option (List ℕ × (Unit ⊕ ℕ)) → Bool) (p : List ℕ × Bool) ↦
          f (idx p)) ∘ toFlat ∘ Φ₁ := by
      ext q w
      · cases w <;> simp [repack, uncurryPair, idx, idx₁, toFlat, Φ₁, treeBool, splitV]
      · simp [repack, uncurryPair, idx, idx₂, toFlat, Φ₁, treeBool, splitV]
    have hμp : (fun p : List ℕ × Bool ↦ μflat (idx p)) = fun p ↦ if p.2 then B₀ else B := by
      funext ⟨w, b⟩; cases b
      · cases w <;> dsimp [idx, idx₁, μflat, ν_sub]
      · simp [idx, idx₂, μflat, ν_sub]
    have h_flat_prod :
        (Measure.infinitePi fun p : List ℕ × Bool ↦ if p.2 then B₀ else B).map uncurryPair =
          Measure.infinitePi (fun _ : List ℕ ↦ B.prod B₀) := by
      let curryG : (List ℕ → Bool → Bool) → (List ℕ × Bool → Bool) := fun f p ↦ f p.1 p.2
      have hcurryG : Measurable curryG :=
        measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      have hind_b := iIndepFun_uncurry_infinitePi' (ι := List ℕ) (κ := Bool)
        (fun (_ : List ℕ) (b : Bool) ↦ if b then B₀ else B) (fun _ _ ↦ measurable_id)
      have h_uncurry_law :
          (Measure.infinitePi fun w : List ℕ ↦
            Measure.infinitePi fun b : Bool ↦ if b then B₀ else B).map curryG =
            Measure.infinitePi fun p : List ℕ × Bool ↦ if p.2 then B₀ else B := by
        have hm_id : (fun ω (i : List ℕ × Bool) ↦ id (ω i.1 i.2)) = curryG := rfl
        rw [← hm_id, hind_b.map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop)]
        congr 1; funext p
        rw [show (fun f : List ℕ → Bool → Bool ↦ id (f p.1 p.2)) =
            (fun h : Bool → Bool ↦ h p.2) ∘ (fun f : List ℕ → Bool → Bool ↦ f p.1) from rfl,
          ← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
          Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
      let eB : (Bool → Bool) → Bool × Bool := fun h ↦ (h false, h true)
      have heB : Measurable eB := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
      have h_un_eq : uncurryPair ∘ curryG =
          fun (f : List ℕ → Bool → Bool) (w : List ℕ) ↦ eB (f w) := rfl
      rw [← h_uncurry_law, Measure.map_map huncurryPair hcurryG, h_un_eq,
        Measure.infinitePi_map_pi (fun _ : List ℕ ↦ Measure.infinitePi fun b : Bool ↦
          if b then B₀ else B) (fun _ ↦ heB)]
      congr 1; funext _
      have hind_f := (iIndepFun_infinitePi (X := fun (_ : Bool) b ↦ b) (fun _ ↦ measurable_id)
        (P := fun b : Bool ↦ if b then B₀ else B)).indepFun Bool.false_ne_true
      rw [show eB = fun h : Bool → Bool ↦ (h false, h true) from rfl,
        hind_f.map_prod_eq_prod_map_map (measurable_pi_apply false).aemeasurable
          (measurable_pi_apply true).aemeasurable,
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
      rfl
    rw [hrepack_eq, ← Measure.map_map huncurryPair (by fun_prop),
      ← Measure.map_map (by fun_prop) (htoFlat_meas.comp hΦ₁_meas),
      ← Measure.map_map htoFlat_meas hΦ₁_meas, hΦ₁_map, htoFlat_law,
      Measure.map_infinitePi_infinitePi_of_inj hidx_inj, hμp, h_flat_prod]
  let swap : ((List ℕ → ℕ) × (List ℕ → Bool)) → (List ℕ → ℕ × Bool) :=
    fun ωm w ↦ (ωm.1 w, ωm.2 w)
  have hswap : Measurable swap :=
    measurable_pi_iff.mpr fun w ↦
      ((measurable_pi_apply w).comp measurable_fst).prodMk
        ((measurable_pi_apply w).comp measurable_snd)
  have hunswap_map :
      (Measure.infinitePi (fun _ : List ℕ ↦ μ₀.prod ν₀)).map
          (fun f : List ℕ → ℕ × Bool ↦ (fun w ↦ (f w).1, fun w ↦ (f w).2)) =
        (Measure.infinitePi (fun _ : List ℕ ↦ μ₀)).prod
          (Measure.infinitePi (fun _ : List ℕ ↦ ν₀)) :=
    infinitePi_prod_map_fst_snd (fun _ ↦ μ₀) (fun _ ↦ ν₀)
  let packQ : (List ℕ → Bool × Bool) × (List ℕ → Bool) → (List ℕ → (Bool × Bool) × Bool) :=
    fun r w ↦ (r.1 w, r.2 w)
  have hpackQ_meas : Measurable packQ :=
    measurable_pi_iff.mpr fun w ↦
      ((measurable_pi_apply w).comp measurable_fst).prodMk
        ((measurable_pi_apply w).comp measurable_snd)
  have hν₀_eq : bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β_N) = ν₀ := by
    congr 1; exact Set.projIcc_of_mem zero_le_one hβ_mem
  have h_prod_to_pi :
      ((Measure.infinitePi (fun _ : List ℕ ↦ B.prod B₀)).prod (auxMarkMeasure β_N)).map packQ =
        Measure.infinitePi (fun _ : List ℕ ↦ (B.prod B₀).prod ν₀) := by
    rw [show auxMarkMeasure β_N = Measure.infinitePi (fun _ : List ℕ ↦ ν₀) by
      rw [auxMarkMeasure_def]; congr 1; funext _; exact hν₀_eq]
    exact prod_infinitePi_map_pair (fun _ ↦ B.prod B₀) (fun _ ↦ ν₀)
  let f_v : (Bool × Bool) × Bool → ℕ × Bool := fun q ↦
    (if !q.1.1 && q.1.2 then 2 else 0, if !q.1.1 && q.1.2 then q.2 else q.1.1)
  have hf_v : Measurable f_v := measurable_of_countable f_v
  have hcomp_swap : (fun q : (Bool × SensTreeConfig) × (List ℕ → Bool) ↦
      swap (subtreeToMarkedTree q.1.1 q.1.2 q.2)) =
      (fun (r : List ℕ → (Bool × Bool) × Bool) (w : List ℕ) ↦ f_v (r w)) ∘
        packQ ∘ Prod.map repack id := by
    ext q w
    · cases w <;> simp [swap, subtreeToMarkedTree, packQ, repack, f_v]
    · cases w <;> simp [swap, subtreeToMarkedTree, packQ, repack, f_v]
  have hmap_prod : P.map (Prod.map repack id) =
      (Measure.infinitePi (fun _ : List ℕ ↦ B.prod B₀)).prod (auxMarkMeasure β_N) := by
    change ((B.prod (sensTreeMeasure b₀ d₀ γ_N ν)).prod (auxMarkMeasure β_N)).map
      (Prod.map repack id) = _
    rw [← Measure.map_prod_map _ _ hrepack_meas measurable_id, Measure.map_id, hrepack_law]
  have h_swap_tree : P.map (fun q ↦ swap (subtreeToMarkedTree q.1.1 q.1.2 q.2)) =
      Measure.infinitePi (fun _ : List ℕ ↦ μ₀.prod ν₀) := by
    have hm_fv : Measurable (fun (r : List ℕ → (Bool × Bool) × Bool) (w : List ℕ) ↦ f_v (r w)) :=
      measurable_pi_iff.mpr fun w ↦ hf_v.comp (measurable_pi_apply w)
    rw [hcomp_swap, ← Measure.map_map hm_fv (hpackQ_meas.comp (hrepack_meas.prodMap measurable_id)),
      ← Measure.map_map hpackQ_meas (hrepack_meas.prodMap measurable_id),
      hmap_prod, h_prod_to_pi,
      Measure.infinitePi_map_pi (fun _ : List ℕ ↦ (B.prod B₀).prod ν₀) (fun _ ↦ hf_v)]
    congr 1; funext _
    let assocR : (Bool × Bool) × Bool → Bool × Bool × Bool := fun q ↦ (q.1.1, q.1.2, q.2)
    have hassoc : ((B.prod B₀).prod ν₀).map assocR = B.prod (B₀.prod ν₀) :=
      (measurePreserving_prodAssoc B B₀ ν₀).map_eq
    have hf_eq : f_v = (fun q : Bool × Bool × Bool ↦
        (if !q.1 && q.2.1 then (2 : ℕ) else 0, if !q.1 && q.2.1 then q.2.2 else q.1)) ∘ assocR :=
      rfl
    rw [hf_eq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable assocR),
      hassoc, ← hν₀_eq]
    have hsub := subtreeVertexMeasure_map hb₀ hbd hγ₀ hγ₁
    dsimp only at hsub
    have hμeq : binaryOffspringMeasure (1 - (1 - γ_N) * (b₀ / (b₀ + d₀))) 0
        ((1 - γ_N) * (b₀ / (b₀ + d₀))) = μ₀ := by
      simp only [μ₀, hpN_eq]
    have hβeq : γ_N / (1 - (1 - γ_N) * (b₀ / (b₀ + d₀))) = β_N := by
      rw [← hpN_eq, ← hβ_eq]
    rw [hμeq, hβeq] at hsub
    exact hsub
  have hm_un : Measurable (fun f : List ℕ → ℕ × Bool ↦ (fun w ↦ (f w).1, fun w ↦ (f w).2)) :=
    (measurable_pi_iff.mpr fun w ↦ measurable_fst.comp (measurable_pi_apply w)).prodMk
      (measurable_pi_iff.mpr fun w ↦ measurable_snd.comp (measurable_pi_apply w))
  calc
    P.map (fun q ↦ subtreeToMarkedTree q.1.1 q.1.2 q.2)
        = P.map ((fun f : List ℕ → ℕ × Bool ↦ (fun w ↦ (f w).1, fun w ↦ (f w).2)) ∘
            (fun q ↦ swap (subtreeToMarkedTree q.1.1 q.1.2 q.2))) := rfl
    _ = (P.map (fun q ↦ swap (subtreeToMarkedTree q.1.1 q.1.2 q.2))).map
          (fun f : List ℕ → ℕ × Bool ↦ (fun w ↦ (f w).1, fun w ↦ (f w).2)) :=
        (Measure.map_map hm_un (hswap.comp hm_top)).symm
    _ = (Measure.infinitePi (fun _ : List ℕ ↦ μ₀)).prod
          (Measure.infinitePi (fun _ : List ℕ ↦ ν₀)) := by
        rw [h_swap_tree, hunswap_map]

/-- Unconditioned coupling: feeding a `Bernoulli(γ_N)` root mutation indicator, an independent
`sensTreeMeasure b₀ d₀ γ_N ν`, and `auxMarkMeasure β_N` into `subtreeToMarkedTree` is
measure-preserving onto `markedBinaryGWMeasure p_N β_N`. -/
theorem sensTreeMeasure_prod_auxMark_map_subtreeToMarkedTree
    {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hbd : b₀ < d₀)
    (hγ₀ : 0 ≤ γ_N) (hγ₁ : γ_N ≤ 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun q : (Bool × SensTreeConfig) × (List ℕ → Bool) ↦
        subtreeToMarkedTree q.1.1 q.1.2 q.2)
      (((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)).prod
        (sensTreeMeasure b₀ d₀ γ_N ν)).prod (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      (markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)) :=
  map_infinitePi_subtreeCoords hb₀ hbd hγ₀ hγ₁ ν

private lemma infinitePi_map_nil_cons_shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : List ℕ ↦ μ).map
        (fun f : List ℕ → α ↦ (f [], fun (i : ℕ) (u : List ℕ) ↦ f (i :: u))) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ μ) := by
  let emb : Option (ℕ × List ℕ) → List ℕ
    | none => []
    | some (i, u) => i :: u
  have hemb : Function.Injective emb := by
    rintro (_ | ⟨i₁, u₁⟩) (_ | ⟨i₂, u₂⟩) h
    · rfl
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb, List.cons.injEq] at h
      exact congrArg (fun p ↦ some p) (Prod.ext h.1 h.2)
  let P_opt : Option (ℕ × List ℕ) → Measure α := fun _ ↦ μ
  let toOpt : (List ℕ → α) → (Option (ℕ × List ℕ) → α) := fun f k ↦ f (emb k)
  have htoOpt_meas : Measurable toOpt := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (emb k)
  have htoOpt_map : (Measure.infinitePi fun _ : List ℕ ↦ μ).map toOpt = Measure.infinitePi P_opt :=
    Measure.map_infinitePi_infinitePi_of_inj hemb
  let splitTop : (Option (ℕ × List ℕ) → α) → α × (ℕ → List ℕ → α) :=
    fun f ↦ (f none, fun i u ↦ f (some (i, u)))
  have hsplitTop_meas : Measurable splitTop :=
    (measurable_pi_apply none).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun u ↦
        measurable_pi_apply (some (i, u)))
  let T := Measure.infinitePi fun _ : List ℕ ↦ μ
  let Q₁ := Measure.infinitePi fun _ : ℕ ↦ T
  let uncurryN : α × (ℕ → List ℕ → α) → (Option (ℕ × List ℕ) → α) :=
    fun q k ↦ Option.elim k q.1 (fun p ↦ q.2 p.1 p.2)
  have huncurryN : Measurable uncurryN := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    rcases k with _ | ⟨i, u⟩
    · exact measurable_fst
    · exact (measurable_pi_apply u).comp ((measurable_pi_apply i).comp measurable_snd)
  have hsplit_uncurry : splitTop ∘ uncurryN = id := by ext q <;> rfl
  have h_prod_flat : (μ.prod Q₁).map uncurryN = Measure.infinitePi P_opt := by
    have h := prod_infinitePi_option_uncurry (ι₁ := ℕ) μ (fun _ : List ℕ ↦ μ)
    have h2 : (fun k : Option (ℕ × List ℕ) ↦ Option.elim k μ (fun _ ↦ μ)) = P_opt := by
      funext k; rcases k with _ | ⟨i, u⟩ <;> rfl
    exact h.trans (congrArg Measure.infinitePi h2)
  have hcomp_main : (fun f : List ℕ → α ↦ (f [], fun (i : ℕ) (u : List ℕ) ↦ f (i :: u))) =
      splitTop ∘ toOpt := by
    ext f <;> rfl
  rw [hcomp_main, ← Measure.map_map hsplitTop_meas htoOpt_meas, htoOpt_map, ← h_prod_flat,
    Measure.map_map hsplitTop_meas huncurryN, hsplit_uncurry, Measure.map_id]

private lemma cond_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set α} (hE : MeasurableSet E) :
    (μ[|E]).prod ν = (μ.prod ν)[|E ×ˢ Set.univ] := by
  by_cases hμE : μ E = 0
  · ext t ht
    rw [Measure.prod_apply ht, cond_apply (hE.prod MeasurableSet.univ)]
    have hcond0 : μ[|E] = 0 := by
      ext s hs
      have hs0 : μ (E ∩ s) = 0 :=
        le_antisymm ((measure_mono Set.inter_subset_left).trans hμE.le) bot_le
      simp [cond_apply hE, hs0]
    have hprod0 : μ.prod ν (E ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod, hμE, zero_mul]
    have hinter0 : μ.prod ν ((E ×ˢ Set.univ) ∩ t) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans hprod0.le) bot_le
    simp [hcond0, hinter0]
  · have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hμE
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [cond_apply (hE.prod MeasurableSet.univ), Measure.prod_prod, measure_univ, mul_one,
      Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod, cond_apply hE, mul_assoc]

private lemma map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    (μ[|f ⁻¹' S]).map f = (μ.map f)[|S] := by
  ext T hT
  rw [Measure.map_apply hf hT, cond_apply (hf hS), cond_apply hS,
    Measure.map_apply hf hS, Measure.map_apply hf (hS.inter hT), Set.preimage_inter]

private lemma prodProdAssocMid {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
  ((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm).comp <|
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)).comp <|
    ((MeasurePreserving.id μa).prod
      ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod
        (MeasurePreserving.id μd))).comp <|
    ((MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm)).comp <|
    measurePreserving_prodAssoc μa μb (μc.prod μd)

/-- Root-dividing coupling: conditioning `sensTreeMeasure b₀ d₀ γ_N ν` on root division
`(η []).2.1 = true`, paired with independent `auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)` and mapped
via `cellToMarkedTree`, pushes forward to `(markedBinaryGWMeasure p_N β_N)[|{ωm | ωm.1 [] = 2}]`.
-/
theorem sensTreeMeasure_cond_divides_map_cellToMarkedTree
    {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hbd : b₀ < d₀)
    (hγ₀ : 0 ≤ γ_N) (hγ₁ : γ_N < 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (((sensTreeMeasure b₀ d₀ γ_N ν)[|{η : SensTreeConfig | (η []).2.1 = true}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N))).map
        (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) =
      (markedBinaryGWMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2}] := by
  set p_N := divProb b₀ d₀ γ_N
  set β_N := leafMarkProb b₀ d₀ γ_N
  set S := sensTreeMeasure b₀ d₀ γ_N ν
  set A := auxMarkMeasure β_N
  let B₀ := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))
  let M₀ := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)
  let Bβ := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one β_N)
  have hp₀ : 0 ≤ b₀ / (b₀ + d₀) := div_nonneg hb₀.le (by linarith)
  have hp₀_lt : b₀ / (b₀ + d₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hden1 : 0 < b₀ + d₀ := by linarith
  have hden2 : 0 < d₀ + b₀ * γ_N := by nlinarith
  have hpN_eq : p_N = (1 - γ_N) * (b₀ / (b₀ + d₀)) := by simp only [p_N, divProb_apply]; ring
  have h1mpN : 0 < 1 - p_N := by
    have h2 : (1 - γ_N) * (b₀ / (b₀ + d₀)) ≤ 1 * (b₀ / (b₀ + d₀)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ hγ₀) hp₀
    linarith [hpN_eq]
  have hpN_mem : p_N ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hpN_eq]
    have h2 : (1 - γ_N) * (b₀ / (b₀ + d₀)) ≤ 1 * (b₀ / (b₀ + d₀)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ hγ₀) hp₀
    exact ⟨mul_nonneg (sub_nonneg.mpr hγ₁.le) hp₀, by linarith⟩
  have hβ_eq : β_N = γ_N / (1 - p_N) := by
    simp only [β_N, leafMarkProb_apply]
    have h1 : 1 - p_N = (d₀ + b₀ * γ_N) / (b₀ + d₀) := by
      rw [hpN_eq]; field_simp [hden1.ne']; ring
    rw [h1]; field_simp [hden1.ne', hden2.ne']
  have hβ_mem : β_N ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hβ_eq]; refine ⟨div_nonneg hγ₀ h1mpN.le, (div_le_one h1mpN).mpr ?_⟩; rw [hpN_eq]; nlinarith
  let μ₀ := binaryOffspringMeasure (1 - p_N) 0 p_N
  let ν₀ := bernoulliMeasure true false ⟨β_N, hβ_mem⟩
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_binaryOffspringMeasure
    (sub_nonneg.mpr hpN_mem.2) le_rfl hpN_mem.1 (by ring)
  have hν₀_eq : Bβ = ν₀ := by simp only [Bβ, ν₀, Set.projIcc_of_mem zero_le_one hβ_mem]
  let E : Set SensTreeConfig := {η | (η []).2.1 = true}
  have hE : MeasurableSet E :=
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply [])))
      (measurableSet_singleton true)
  let deconstruct : (List ℕ → ℕ) × (List ℕ → Bool) →
      ℕ × Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) :=
    fun ωm ↦ (ωm.1 [], (ωm.2 [], fun i ↦ markedUlamHarrisShift [i] ωm))
  let reconstruct : ℕ × Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) →
      (List ℕ → ℕ) × (List ℕ → Bool) := fun q ↦
    (fun w ↦ match w with | [] => q.1 | i :: u => (q.2.2 i).1 u,
     fun w ↦ match w with | [] => q.2.1 | i :: u => (q.2.2 i).2 u)
  have hdecon_meas : Measurable deconstruct :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk
      (((measurable_pi_apply []).comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_markedUlamHarrisShift [i]))
  have hrecon_meas : Measurable reconstruct := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun w ↦ ?_) (measurable_pi_iff.mpr fun w ↦ ?_)
    · cases w with
      | nil => exact measurable_fst
      | cons i u =>
        exact (measurable_pi_apply u).comp
          (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    · cases w with
      | nil => exact measurable_fst.comp measurable_snd
      | cons i u =>
        exact (measurable_pi_apply u).comp
          (measurable_snd.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hrecon_decon : reconstruct ∘ deconstruct = id := by
    ext ωm w <;> cases w <;> simp [reconstruct, deconstruct]
  have hrhs_decon :
      (markedBinaryGWMeasure p_N β_N).map deconstruct =
        μ₀.prod (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N)) := by
    conv_lhs => rw [markedBinaryGWMeasure_of_mem_Icc hpN_mem hβ_mem]
    have hgw := gwTreeMeasure_map_root_shift μ₀
    have hmark := infinitePi_map_nil_cons_shift ν₀
    have hm1 : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
    have hm2 : Measurable (fun m : List ℕ → Bool ↦ (m [], fun (i : ℕ) (u : List ℕ) ↦ m (i :: u))) :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (i :: u))
    have hprod12 :
        ((gwTreeMeasure μ₀).prod (Measure.infinitePi fun _ : List ℕ ↦ ν₀)).map
            (Prod.map (fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω))
              (fun m ↦ (m [], fun i u ↦ m (i :: u)))) =
          (μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ₀)).prod
            (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ ν₀)) := by
      rw [← Measure.map_prod_map _ _ hm1 hm2, hgw, hmark]
    have hmid_mp := prodProdAssocMid μ₀ (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ₀)
      ν₀ (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ ν₀)
    let zipT : (ℕ → List ℕ → ℕ) × (ℕ → List ℕ → Bool) → (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) :=
      fun p i ↦ (p.1 i, p.2 i)
    have hzipT_meas : Measurable zipT :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hzipT_law :
        ((Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ ν₀)).map zipT =
          Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N := by
      rw [prod_infinitePi_map_pair]
      congr 1; funext _; exact (markedBinaryGWMeasure_of_mem_Icc hpN_mem hβ_mem).symm
    let post : (ℕ × Bool) × ((ℕ → List ℕ → ℕ) × (ℕ → List ℕ → Bool)) →
        ℕ × Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) :=
      fun z ↦ (z.1.1, (z.1.2, zipT z.2))
    have hpost_meas : Measurable post :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (hzipT_meas.comp measurable_snd))
    have hpost_law :
        ((μ₀.prod ν₀).prod
            ((Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ₀).prod
              (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ ν₀))).map
            post =
          μ₀.prod (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N)) := by
      have hassoc : MeasurePreserving
          (fun x : (ℕ × Bool) × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) ↦ (x.1.1, (x.1.2, x.2)))
          ((μ₀.prod ν₀).prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N))
          (μ₀.prod (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N))) :=
        measurePreserving_prodAssoc μ₀ ν₀ _
      rw [show post = (fun x : (ℕ × Bool) × _ ↦ (x.1.1, (x.1.2, x.2))) ∘ Prod.map id zipT from rfl,
        ← Measure.map_map hassoc.measurable (measurable_id.prodMap hzipT_meas),
        ← Measure.map_prod_map _ _ measurable_id hzipT_meas, Measure.map_id, hzipT_law,
        hassoc.map_eq]
    have hcomp_d : deconstruct =
        post ∘ (fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) ∘
          Prod.map (fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω))
            (fun m ↦ (m [], fun i u ↦ m (i :: u))) := by
      funext ωm
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · funext i; exact Prod.ext (markedUlamHarrisShift_fst [i] ωm)
            (funext fun u ↦ markedUlamHarrisShift_snd_apply [i] ωm u)
    rw [hcomp_d,
      ← Measure.map_map hpost_meas (hmid_mp.measurable.comp (hm1.prodMap hm2)),
      ← Measure.map_map hmid_mp.measurable (hm1.prodMap hm2),
      hprod12, hmid_mp.map_eq, hpost_law]
  let g_coup : SensTreeConfig × (List ℕ → Bool) →
      ℕ × Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) := fun p ↦
    (if (p.1 []).2.1 then 2 else 0,
     (p.2 [], fun i ↦ subtreeToMarkedTree ((p.1 []).2.2.1 i) (sensShift [i] p.1)
       (fun u ↦ p.2 (i :: u))))
  have hg_coup_meas : Measurable g_coup := by
    refine Measurable.prodMk ?_ ((measurable_pi_apply [] |>.comp measurable_snd).prodMk ?_)
    · exact (measurable_of_countable fun b : Bool ↦ if b then 2 else 0).comp
        (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply []).comp measurable_fst)))
    · refine measurable_pi_iff.mpr fun i ↦ ?_
      have hm_b : Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦ (p.1 []).2.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp ((measurable_pi_apply []).comp measurable_fst))))
      have hm_sub := hm_b.prodMk (((measurable_sensShift [i]).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (i :: u)).comp measurable_snd))
      exact measurable_subtreeToMarkedTree.comp hm_sub
  have hlhs_gcoup :
      (S.prod A).map g_coup =
        (B₀.map (fun b : Bool ↦ if b then (2 : ℕ) else 0)).prod
          (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N)) := by
    have hprob_hold : IsProbabilityMeasure
        (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
      simp only [hden1, ↓reduceIte]
      exact isProbabilityMeasure_expMeasure hden1
    have hS_split : S.map (fun η : SensTreeConfig ↦ (η [], fun i ↦ sensShift [i] η)) =
        (sensVertexMeasure b₀ d₀ γ_N ν).prod (Measure.infinitePi fun _ : ℕ ↦ S) := by
      have h := infinitePi_map_nil_cons_shift (sensVertexMeasure b₀ d₀ γ_N ν)
      simpa [S, sensTreeMeasure_def, sensShift_def] using h
    have hv_map : (sensVertexMeasure b₀ d₀ γ_N ν).map
        (fun v : SensVertex ↦ (v.2.1, v.2.2.1)) =
        B₀.prod (Measure.infinitePi fun _ : ℕ ↦ M₀) := by
      rw [sensVertexMeasure_def]
      have hcomp : (fun v : SensVertex ↦ (v.2.1, v.2.2.1)) =
          (Prod.map id Prod.fst) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_prod_map B₀ _ measurable_id measurable_fst, Measure.map_id,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hS_root : S.map (fun η : SensTreeConfig ↦
        ((η []).2.1, ((η []).2.2.1, fun i ↦ sensShift [i] η))) =
        B₀.prod ((Measure.infinitePi fun _ : ℕ ↦ M₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ S)) := by
      let m_v : SensVertex × (ℕ → SensTreeConfig) → (Bool × (ℕ → Bool)) × (ℕ → SensTreeConfig) :=
        Prod.map (fun v ↦ (v.2.1, v.2.2.1)) id
      have hm_v : Measurable m_v :=
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMap measurable_id
      have hm_eta : Measurable (fun η : SensTreeConfig ↦ (η [], fun i ↦ sensShift [i] η)) :=
        (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_sensShift [i])
      have hcomp_sr : (fun η : SensTreeConfig ↦
            ((η []).2.1, ((η []).2.2.1, fun i ↦ sensShift [i] η))) =
          ⇑(MeasurableEquiv.prodAssoc :
            (Bool × (ℕ → Bool)) × (ℕ → SensTreeConfig) ≃ᵐ
              Bool × (ℕ → Bool) × (ℕ → SensTreeConfig)) ∘
            m_v ∘ (fun η ↦ (η [], fun i ↦ sensShift [i] η)) := rfl
      rw [hcomp_sr,
        ← Measure.map_map (measurePreserving_prodAssoc B₀
          (Measure.infinitePi fun _ : ℕ ↦ M₀)
          (Measure.infinitePi fun _ : ℕ ↦ S)).measurable (hm_v.comp hm_eta),
        ← Measure.map_map hm_v hm_eta, hS_split,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hv_map,
        (measurePreserving_prodAssoc B₀ (Measure.infinitePi fun _ : ℕ ↦ M₀)
          (Measure.infinitePi fun _ : ℕ ↦ S)).map_eq]
    have hprod_split : (S.prod A).map (fun p : SensTreeConfig × (List ℕ → Bool) ↦
          ((p.1 []).2.1, (p.2 [], fun i ↦ (((p.1 []).2.2.1 i, sensShift [i] p.1),
            fun u ↦ p.2 (i :: u))))) =
        B₀.prod (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ (M₀.prod S).prod A)) := by
      let mA : (List ℕ → Bool) → Bool × (ℕ → List ℕ → Bool) := fun a ↦ (a [], fun i u ↦ a (i :: u))
      have hmA : Measurable mA :=
        (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦
          measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (i :: u))
      have hA_law : A.map mA = ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ A) := by
        have hA_eq : A = Measure.infinitePi fun _ : List ℕ ↦ ν₀ := by
          rw [show A = auxMarkMeasure β_N from rfl, auxMarkMeasure_def]
          congr 1; funext _; exact hν₀_eq
        rw [hA_eq]; exact infinitePi_map_nil_cons_shift ν₀
      let mS : SensTreeConfig → Bool × (ℕ → Bool) × (ℕ → SensTreeConfig) := fun η ↦
        ((η []).2.1, ((η []).2.2.1, fun i ↦ sensShift [i] η))
      have hmS : Measurable mS :=
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply []))).prodMk
          (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_pi_apply []))))).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_sensShift [i]))
      have h12 : (S.prod A).map (Prod.map mS mA) =
          (B₀.prod ((Measure.infinitePi fun _ : ℕ ↦ M₀).prod
              (Measure.infinitePi fun _ : ℕ ↦ S))).prod
            (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ A)) := by
        rw [← Measure.map_prod_map _ _ hmS hmA, hS_root, hA_law]
      let pM := Measure.infinitePi fun _ : ℕ ↦ M₀
      let pS := Measure.infinitePi fun _ : ℕ ↦ S
      let pA := Measure.infinitePi fun _ : ℕ ↦ A
      let r1 : (Bool × ((ℕ → Bool) × (ℕ → SensTreeConfig))) × (Bool × (ℕ → List ℕ → Bool)) →
          Bool × Bool × (((ℕ → Bool) × (ℕ → SensTreeConfig)) × (ℕ → List ℕ → Bool)) :=
        fun z ↦ (z.1.1, (z.2.1, (z.1.2, z.2.2)))
      have hr1 : MeasurePreserving r1
          ((B₀.prod (pM.prod pS)).prod (ν₀.prod pA))
          (B₀.prod (ν₀.prod ((pM.prod pS).prod pA))) :=
        ((MeasurePreserving.id B₀).prod (measurePreserving_prodAssoc ν₀ (pM.prod pS) pA)).comp <|
          ((MeasurePreserving.id B₀).prod
            ((Measure.measurePreserving_swap (μ := pM.prod pS) (ν := ν₀)).prod
              (MeasurePreserving.id pA))).comp <|
          ((MeasurePreserving.id B₀).prod
            (measurePreserving_prodAssoc (pM.prod pS) ν₀ pA).symm).comp
            (measurePreserving_prodAssoc B₀ (pM.prod pS) (ν₀.prod pA))
      have hzip1 : (pM.prod pS).map
            (fun q : (ℕ → Bool) × (ℕ → SensTreeConfig) ↦ fun i ↦ (q.1 i, q.2 i)) =
          Measure.infinitePi fun _ : ℕ ↦ M₀.prod S :=
        prod_infinitePi_map_pair _ _
      have hzip2 : ((Measure.infinitePi fun _ : ℕ ↦ M₀.prod S).prod pA).map
            (fun q : (ℕ → Bool × SensTreeConfig) × (ℕ → List ℕ → Bool) ↦ fun i ↦ (q.1 i, q.2 i)) =
          Measure.infinitePi fun _ : ℕ ↦ (M₀.prod S).prod A :=
        prod_infinitePi_map_pair _ _
      let zf : ((ℕ → Bool) × (ℕ → SensTreeConfig)) × (ℕ → List ℕ → Bool) →
          (ℕ → (Bool × SensTreeConfig) × (List ℕ → Bool)) :=
        fun q i ↦ ((q.1.1 i, q.1.2 i), q.2 i)
      have hzf_meas : Measurable zf :=
        measurable_pi_iff.mpr fun i ↦
          (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
      have hzf_law : ((pM.prod pS).prod pA).map zf =
          Measure.infinitePi fun _ : ℕ ↦ (M₀.prod S).prod A := by
        let z1 : (ℕ → Bool) × (ℕ → SensTreeConfig) → (ℕ → Bool × SensTreeConfig) :=
          fun q i ↦ (q.1 i, q.2 i)
        let z2 : (ℕ → Bool × SensTreeConfig) × (ℕ → List ℕ → Bool) →
            (ℕ → (Bool × SensTreeConfig) × (List ℕ → Bool)) := fun q i ↦ (q.1 i, q.2 i)
        have hm_z1 : Measurable z1 := measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        have hm_z2 : Measurable z2 := measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        have hcomp_z : zf = z2 ∘ Prod.map z1 id := rfl
        rw [hcomp_z, ← Measure.map_map hm_z2 (hm_z1.prodMap measurable_id),
          ← Measure.map_prod_map _ _ hm_z1 measurable_id, Measure.map_id, hzip1, hzip2]
      have hcomp_all : (fun p : SensTreeConfig × (List ℕ → Bool) ↦
            ((p.1 []).2.1, (p.2 [], fun i ↦ (((p.1 []).2.2.1 i, sensShift [i] p.1),
              fun u ↦ p.2 (i :: u))))) =
          Prod.map id (Prod.map id zf) ∘ r1 ∘ Prod.map mS mA := rfl
      rw [hcomp_all,
        ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hzf_meas))
          (hr1.measurable.comp (hmS.prodMap hmA)),
        ← Measure.map_map hr1.measurable (hmS.prodMap hmA),
        h12, hr1.map_eq,
        ← Measure.map_prod_map B₀ _ measurable_id (measurable_id.prodMap hzf_meas), Measure.map_id,
        ← Measure.map_prod_map ν₀ _ measurable_id hzf_meas, Measure.map_id, hzf_law]
    let f_sub : (Bool × SensTreeConfig) × (List ℕ → Bool) → (List ℕ → ℕ) × (List ℕ → Bool) :=
      fun q ↦ subtreeToMarkedTree q.1.1 q.1.2 q.2
    have hf_sub : Measurable f_sub :=
      measurable_subtreeToMarkedTree.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hf_sub_law : ((M₀.prod S).prod A).map f_sub = markedBinaryGWMeasure p_N β_N :=
      (map_infinitePi_subtreeCoords hb₀ hbd hγ₀ hγ₁.le ν).map_eq
    let m_fin : Bool × Bool × (ℕ → (Bool × SensTreeConfig) × (List ℕ → Bool)) →
        ℕ × Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool)) := fun z ↦
      (if z.1 then 2 else 0, (z.2.1, fun i ↦ f_sub (z.2.2 i)))
    have hm_fin : Measurable m_fin :=
      (measurable_of_countable fun b : Bool ↦ if b then (2 : ℕ) else 0).comp measurable_fst
        |>.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_pi_iff.mpr fun i ↦ hf_sub.comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_snd))))
    have hm_pi : Measurable (fun (g : ℕ → (Bool × SensTreeConfig) × (List ℕ → Bool)) (i : ℕ) ↦
        f_sub (g i)) :=
      measurable_pi_iff.mpr fun i ↦ hf_sub.comp (measurable_pi_apply i)
    have hm_split : Measurable (fun p : SensTreeConfig × (List ℕ → Bool) ↦
        ((p.1 []).2.1, (p.2 [], fun i ↦ (((p.1 []).2.2.1 i, sensShift [i] p.1),
          fun u ↦ p.2 (i :: u))))) := by fun_prop
    have hcomp_g : g_coup = m_fin ∘ fun p : SensTreeConfig × (List ℕ → Bool) ↦
        ((p.1 []).2.1, (p.2 [], fun i ↦ (((p.1 []).2.2.1 i, sensShift [i] p.1),
          fun u ↦ p.2 (i :: u)))) := rfl
    rw [hcomp_g, ← Measure.map_map hm_fin hm_split, hprod_split]
    change (B₀.prod (ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ (M₀.prod S).prod A))).map
        (Prod.map (fun b : Bool ↦ if b then (2 : ℕ) else 0)
          (Prod.map id (fun g i ↦ f_sub (g i)))) = _
    rw [← Measure.map_prod_map B₀ _ (measurable_of_countable _)
        (measurable_id.prodMap hm_pi),
      ← Measure.map_prod_map ν₀ _ measurable_id hm_pi, Measure.map_id,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ (M₀.prod S).prod A) (fun _ ↦ hf_sub)]
    simp only [hf_sub_law]
  let R := ν₀.prod (Measure.infinitePi fun _ : ℕ ↦ markedBinaryGWMeasure p_N β_N)
  let B' := B₀.map (fun b : Bool ↦ if b then (2 : ℕ) else 0)
  have hB'_prob : IsProbabilityMeasure B' :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hB'_two : B' {2} ≠ 0 := by
    change (B₀.map (fun b : Bool ↦ if b then (2 : ℕ) else 0)) {2} ≠ 0
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 2),
      show (fun b : Bool ↦ if b then (2 : ℕ) else 0) ⁻¹' {2} = {true} by ext b; cases b <;> simp]
    simp only [B₀, Set.projIcc_of_mem zero_le_one ⟨hp₀, hp₀_lt.le⟩]
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide)]
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt (div_pos hb₀ hden1))
  have hμ₀_two : μ₀ {2} ≠ 0 := by
    have hμeq : μ₀ {2} = ENNReal.ofReal p_N := by
      rw [show μ₀ = binaryOffspringMeasure (1 - p_N) 0 p_N from rfl, binaryOffspringMeasure_apply]
      simp
    rw [hμeq]
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (by rw [hpN_eq]; exact mul_pos (sub_pos.mpr hγ₁) (div_pos hb₀ hden1))
  have hcond_dirac : ∀ (ν₁ : Measure ℕ), IsProbabilityMeasure ν₁ → ν₁ {2} ≠ 0 →
      ν₁[|{2}] = Measure.dirac 2 := by
    intro ν₁ hν₁ h2; ext s hs
    rw [cond_apply (measurableSet_singleton 2), Measure.dirac_apply' _ hs]
    by_cases hmem : (2 : ℕ) ∈ s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, Set.singleton_inter_of_mem hmem,
        ENNReal.inv_mul_cancel h2 (measure_ne_top ν₁ _)]
    · rw [Set.indicator_of_notMem hmem, Set.singleton_inter_of_notMem hmem, measure_empty, mul_zero]
  have hlhs_agree : ((S[|E]).prod A).map
        (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) =
      ((S[|E]).prod A).map (reconstruct ∘ g_coup) := by
    have heq_on : ∀ p ∈ E ×ˢ (Set.univ : Set (List ℕ → Bool)),
        cellToMarkedTree p.1 p.2 = reconstruct (g_coup p) := by
      rintro ⟨η, a⟩ ⟨hη, _⟩
      have hroot : (η []).2.1 = true := hη
      ext w <;> cases w with
        | nil => simp [cellToMarkedTree, reconstruct, g_coup, hroot]
        | cons i u => cases u with
          | nil =>
            simp [cellToMarkedTree, reconstruct, g_coup, subtreeToMarkedTree, sensShift_apply]
          | cons j v =>
            have hd : (i :: j :: v).dropLast = i :: (j :: v).dropLast := rfl
            have hl : (i :: j :: v).getLast (by simp) = (j :: v).getLast (by simp) :=
              List.getLast_cons (by simp)
            simp [cellToMarkedTree, reconstruct, g_coup, subtreeToMarkedTree, sensShift_apply,
              hd, hl]
    rw [cond_prod_eq S A hE]; ext T hT
    rw [Measure.map_apply measurable_cellToMarkedTree hT,
      Measure.map_apply (hrecon_meas.comp hg_coup_meas) hT,
      cond_apply (hE.prod MeasurableSet.univ), cond_apply (hE.prod MeasurableSet.univ)]
    congr 1
    have hinter_eq : (E ×ˢ Set.univ) ∩
        (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) ⁻¹' T =
        (E ×ˢ Set.univ) ∩ (reconstruct ∘ g_coup) ⁻¹' T := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨hp, hT'⟩ ↦ ⟨hp, by rwa [← heq_on p hp]⟩,
             fun ⟨hp, hT'⟩ ↦ ⟨hp, by rwa [heq_on p hp]⟩⟩
    rw [hinter_eq]
  have hg_pre : g_coup ⁻¹' ({(2 : ℕ)} ×ˢ Set.univ) = E ×ˢ Set.univ := by
    ext ⟨η, a⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      g_coup, E]
    by_cases h : (η []).2.1 = true <;> simp [h]
  have hd_pre : deconstruct ⁻¹' ({(2 : ℕ)} ×ˢ Set.univ) = {ωm | ωm.1 [] = 2} := by
    ext ωm; simp [deconstruct]
  have hS2 : MeasurableSet
      ({(2 : ℕ)} ×ˢ (Set.univ : Set (Bool × (ℕ → (List ℕ → ℕ) × (List ℕ → Bool))))) :=
    (measurableSet_singleton 2).prod MeasurableSet.univ
  have hlhs_fin : ((S[|E]).prod A).map
        (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) =
      ((Measure.dirac 2).prod R).map reconstruct := by
    calc
      ((S[|E]).prod A).map (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2)
          = ((S.prod A)[|g_coup ⁻¹' ({2} ×ˢ Set.univ)]).map (reconstruct ∘ g_coup) := by
            rw [hlhs_agree, cond_prod_eq S A hE, hg_pre]
      _ = (((S.prod A)[|g_coup ⁻¹' ({2} ×ˢ Set.univ)]).map g_coup).map reconstruct :=
            (Measure.map_map hrecon_meas hg_coup_meas).symm
      _ = ((B'.prod R)[|{2} ×ˢ Set.univ]).map reconstruct := by
            rw [map_cond_preimage (S.prod A) hg_coup_meas hS2, hlhs_gcoup]
      _ = ((Measure.dirac 2).prod R).map reconstruct := by
            rw [← cond_prod_eq B' R (measurableSet_singleton 2), hcond_dirac B' hB'_prob hB'_two]
  have hrhs_fin : (markedBinaryGWMeasure p_N β_N)[|{ωm | ωm.1 [] = 2}] =
      ((Measure.dirac 2).prod R).map reconstruct := by
    calc
      (markedBinaryGWMeasure p_N β_N)[|{ωm | ωm.1 [] = 2}]
          = ((markedBinaryGWMeasure p_N β_N)[|{ωm | ωm.1 [] = 2}]).map
              (reconstruct ∘ deconstruct) := by rw [hrecon_decon, Measure.map_id]
      _ = (((markedBinaryGWMeasure p_N β_N)[|deconstruct ⁻¹' ({2} ×ˢ Set.univ)]).map
            deconstruct).map reconstruct := by
          rw [hd_pre, Measure.map_map hrecon_meas hdecon_meas]
      _ = (((markedBinaryGWMeasure p_N β_N).map deconstruct)[|{2} ×ˢ Set.univ]).map
            reconstruct := by rw [map_cond_preimage _ hdecon_meas hS2]
      _ = ((Measure.dirac 2).prod R).map reconstruct := by
          rw [hrhs_decon, ← cond_prod_eq μ₀ R (measurableSet_singleton 2),
            hcond_dirac μ₀ hμ₀ hμ₀_two]
  exact hlhs_fin.trans hrhs_fin.symm

end Papers.arxiv_2303_04069
