module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning, "The
   minmin coalition number in graphs", arXiv:2307.01222, https://arxiv.org/abs/2307.01222.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01222.SmallValues
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Characterization of $c_{\min}(G) \ge 4$, Family $\mathcal{F}$, and $\mathrm{P}$ Recognition

Polynomial-time decision algorithm for $c_{\min}(G) = 2$ on graphs without universal vertices,
closed-neighborhood bipartition characterization of $c_{\min}(G) \ge 4$ (with isolated-vertex
counterexample on $\overline{K}_3$ and isolate-free repair), and characterization of minimum-degree
`2` graphs without universal vertices achieving $c_{\min}(G) = 4$ via the graph family
$\mathcal{F}$:
- Polynomial-time recognition (`minCoalitionEqTwoNoUnivLanguage`,
  `minCoalitionEqTwoNoUnivLanguage_def`, `mem_minCoalitionEqTwoNoUnivLanguage_iff`,
  `minCoalitionEqTwoNoUnivLanguage_inP`, `exists_polyTime_decider_minCoalitionNumber_eq_two`,
  `exists_mem_and_not_mem_minCoalitionEqTwoNoUnivLanguage`).
- Isolated-vertex counterexample on $\overline{K}_3$ (`emptyGraphThree_not_isUniversal`,
  `emptyGraphThree_vacuous_closedNeighbor_partition`, `emptyGraphThree_minCoalitionNumber_eq_two`,
  `emptyGraphThree_not_four_le_minCoalitionNumber`) and repaired closed-neighborhood partition
  characterizations of $c_{\min}(G) \ge 4$ (`four_le_minCoalitionNumber_iff_of_isolateFree`,
  `four_le_minCoalitionNumber_iff_of_one_le_minDegree`, `four_le_minCoalitionNumber_iff`).
- Graph family $\mathcal{F}$ (`InFamilyF`, `inFamilyF_def`, `inFamilyF_iff`,
  `inFamilyF_iff_of_iso`, `InFamilyF.degree_eq_two`), characterization of $\delta(G) = 2$ graphs
  without universal vertices having $c_{\min}(G) = 4$ (`minCoalitionNumber_eq_four_iff_inFamilyF`),
  and non-vacuity witnesses (`cycleGraph_four_inFamilyF`, `cycleGraph_four_minDegree`,
  `cycleGraph_four_not_isUniversal`, `familyFGraph5`, `familyFGraph5_adj_iff`,
  `familyFGraph5_minDegree`, `familyFGraph5_not_isUniversal`, `familyFGraph5_inFamilyF`,
  `familyFGraph5_minCoalitionNumber_eq_four`, `familyFGraph5_not_iso_cycleGraph_five`).
-/

@[expose] public section

namespace Papers.arxiv_2307_01222

open SimpleGraph

/-! ### Polynomial-Time Recognition of $c_{\min}(G) = 2$ Without Universal Vertices -/

section PolynomialTimeAlgorithm

open Computability

section PolyTimeCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end PolyTimeCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private noncomputable def noUnivBool (G : SimpleGraph.FinGraph) : Bool :=
  (List.range G.1).all fun v ↦
    (List.range G.1).any fun w ↦
      !(decide (v = w)) && !((SimpleGraph.encodeFinGraph G).getD (v * G.1 + w) false)

private noncomputable def hasNonDomClosedNbhdBool (G : SimpleGraph.FinGraph) : Bool :=
  (List.range G.1).any fun v ↦
    (List.range G.1).any fun u ↦
      !(decide (u = v) || (SimpleGraph.encodeFinGraph G).getD (v * G.1 + u) false) &&
        (List.range G.1).all fun w ↦
          !((SimpleGraph.encodeFinGraph G).getD (v * G.1 + w) false) ||
            !((SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false)

private lemma computableInPolyTime_encodeFinGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_numVerts :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_noUnivBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool noUnivBool := by
  let e0 := SimpleGraph.encodeFinGraph
  let e1 := encodeProdList e0 unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have hbits1 : ComputableInPolyTime e1 (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp computableInPolyTime_encodeFinGraph_bits
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_numVerts
  have hv1 : ComputableInPolyTime e1 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.2) := psnd
  have hbits2 : ComputableInPolyTime e2 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    pfst.comp hbits1
  have hn2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) :=
    pfst.comp hn1
  have hv2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp hv1
  have hw2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := psnd
  have hne : ComputableInPolyTime e2 encodeBool
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ !(decide (q.1.2 = q.2))) :=
    (peq hv2 hw2).not
  have hnadj : ComputableInPolyTime e2 encodeBool
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        !((SimpleGraph.encodeFinGraph q.1.1).getD (q.1.2 * q.1.1.1 + q.2) false)) :=
    (pgetD hbits2 (padd (pmul hv2 hn2) hw2)).not
  exact computableInPolyTime_finGraph_numVerts.forall_lt (hn1.exists_lt (hne.and hnadj))

private lemma computableInPolyTime_hasNonDomClosedNbhdBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool hasNonDomClosedNbhdBool := by
  let e0 := SimpleGraph.encodeFinGraph
  let e1 := encodeProdList e0 unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  have hbits1 : ComputableInPolyTime e1 (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp computableInPolyTime_encodeFinGraph_bits
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_numVerts
  have hv1 : ComputableInPolyTime e1 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.2) := psnd
  have hbits2 : ComputableInPolyTime e2 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    pfst.comp hbits1
  have hn2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) :=
    pfst.comp hn1
  have hv2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp hv1
  have hu2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := psnd
  have hnotIn : ComputableInPolyTime e2 encodeBool
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        !(decide (q.2 = q.1.2) ||
          (SimpleGraph.encodeFinGraph q.1.1).getD (q.1.2 * q.1.1.1 + q.2) false)) :=
    ((peq hu2 hv2).or (pgetD hbits2 (padd (pmul hv2 hn2) hu2))).not
  have hbits3 : ComputableInPolyTime e3 (id : List Bool → List Bool)
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph r.1.1.1) :=
    pfst.comp hbits2
  have hn3 : ComputableInPolyTime e3 unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    pfst.comp hn2
  have hv3 : ComputableInPolyTime e3 unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp hv2
  have hu3 : ComputableInPolyTime e3 unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp hu2
  have hw3 : ComputableInPolyTime e3 unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have hnadjVW : ComputableInPolyTime e3 encodeBool
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦
        !((SimpleGraph.encodeFinGraph r.1.1.1).getD (r.1.1.2 * r.1.1.1.1 + r.2) false)) :=
    (pgetD hbits3 (padd (pmul hv3 hn3) hw3)).not
  have hnadjUW : ComputableInPolyTime e3 encodeBool
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦
        !((SimpleGraph.encodeFinGraph r.1.1.1).getD (r.1.2 * r.1.1.1.1 + r.2) false)) :=
    (pgetD hbits3 (padd (pmul hu3 hn3) hw3)).not
  have hinnerW := hn2.forall_lt (hnadjVW.or hnadjUW)
  exact computableInPolyTime_finGraph_numVerts.exists_lt (hn1.exists_lt (hnotIn.and hinnerW))

private lemma noUnivBool_eq_true_iff (G : SimpleGraph.FinGraph) :
    noUnivBool G = true ↔ ∀ v : Fin G.1, ¬ G.2.IsUniversal v := by
  classical
  simp only [noUnivBool, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h v hv
    obtain ⟨w, hw, hvw, hadj⟩ := h v.1 v.2
    have hbit := encodeFinGraph_getD_entry G v ⟨w, hw⟩
    change (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + w) false = _ at hbit
    rw [hbit, decide_eq_false_iff_not] at hadj
    exact hadj (hv fun heq ↦ hvw (congrArg Fin.val heq))
  · intro h v hv
    obtain ⟨w, hw⟩ := not_forall.mp (h ⟨v, hv⟩)
    obtain ⟨hvw, hadj⟩ := not_imp.mp hw
    have hbit := encodeFinGraph_getD_entry G ⟨v, hv⟩ w
    change (SimpleGraph.encodeFinGraph G).getD (v * G.1 + w.1) false = _ at hbit
    exact ⟨w.1, w.2, fun heq ↦ hvw (Fin.ext heq),
      by rw [hbit, decide_eq_false_iff_not]; exact hadj⟩

private lemma hasNonDomClosedNbhdBool_eq_true_iff (G : SimpleGraph.FinGraph) :
    hasNonDomClosedNbhdBool G = true ↔
      ∃ v : Fin G.1, ¬ G.2.IsDominatingSet (G.2.closedNeighborSet v) := by
  classical
  simp only [hasNonDomClosedNbhdBool, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨v, hv, u, hu, ⟨huv, hnvu⟩, hw⟩
    have hbit_vu := encodeFinGraph_getD_entry G ⟨v, hv⟩ ⟨u, hu⟩
    change (SimpleGraph.encodeFinGraph G).getD (v * G.1 + u) false = _ at hbit_vu
    rw [hbit_vu, decide_eq_false_iff_not] at hnvu
    refine ⟨⟨v, hv⟩, fun hdom ↦ ?_⟩
    have hu_not : (⟨u, hu⟩ : Fin G.1) ∉ G.2.closedNeighborSet ⟨v, hv⟩ := by
      rw [SimpleGraph.mem_closedNeighborSet]
      rintro (heq | hadj)
      · exact huv (congrArg Fin.val heq)
      · exact hnvu hadj
    obtain ⟨w, hw_mem, huw⟩ := hdom ⟨u, hu⟩ hu_not
    rw [SimpleGraph.mem_closedNeighborSet] at hw_mem
    rcases hw_mem with rfl | hvw
    · exact hnvu huw.symm
    · have hbit1 := encodeFinGraph_getD_entry G ⟨v, hv⟩ w
      have hbit2 := encodeFinGraph_getD_entry G ⟨u, hu⟩ w
      change (SimpleGraph.encodeFinGraph G).getD (v * G.1 + w.1) false = _ at hbit1
      change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + w.1) false = _ at hbit2
      rcases hw w.1 w.2 with hn1 | hn2
      · rw [hbit1, decide_eq_false_iff_not] at hn1; exact hn1 hvw
      · rw [hbit2, decide_eq_false_iff_not] at hn2; exact hn2 huw
  · rintro ⟨v, hndom⟩
    rw [SimpleGraph.isDominatingSet_iff] at hndom
    push Not at hndom
    obtain ⟨u, hu_not, hu_nadj⟩ := hndom
    rw [SimpleGraph.mem_closedNeighborSet, not_or] at hu_not
    have hbit_vu := encodeFinGraph_getD_entry G v u
    change (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + u.1) false = _ at hbit_vu
    refine ⟨v.1, v.2, u.1, u.2, ⟨fun heq ↦ hu_not.1 (Fin.ext heq),
      by rw [hbit_vu, decide_eq_false_iff_not]; exact hu_not.2⟩, fun w hw ↦ ?_⟩
    by_cases hvw : G.2.Adj v ⟨w, hw⟩
    · right
      have hbit := encodeFinGraph_getD_entry G u ⟨w, hw⟩
      change (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + w) false = _ at hbit
      rw [hbit, decide_eq_false_iff_not]
      exact hu_nadj ⟨w, hw⟩ ((SimpleGraph.mem_closedNeighborSet G.2 v ⟨w, hw⟩).mpr (Or.inr hvw))
    · left
      have hbit := encodeFinGraph_getD_entry G v ⟨w, hw⟩
      change (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + w) false = _ at hbit
      rw [hbit, decide_eq_false_iff_not]
      exact hvw

private lemma hasNonDomClosedNbhdBool_spec (G : SimpleGraph.FinGraph)
    (hnuniv : ∀ v, ¬ G.2.IsUniversal v) :
    hasNonDomClosedNbhdBool G = true ↔ minCoalitionNumber G.2 = 2 := by
  rw [hasNonDomClosedNbhdBool_eq_true_iff]
  by_cases h0 : G.1 = 0
  · have hempty : IsEmpty (Fin G.1) := ⟨fun v ↦ absurd v.isLt (by omega)⟩
    rw [minCoalitionNumber_of_isEmpty G.2]
    simp
  · have hne : Nonempty (Fin G.1) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
    exact (minCoalitionNumber_eq_two_iff G.2 hnuniv).symm

/-- Decision language of finite simple graphs `G = ⟨n, H⟩` having no universal vertex and
satisfying `minCoalitionNumber H = 2`. -/
def minCoalitionEqTwoNoUnivLanguage : Set SimpleGraph.FinGraph :=
  {G | (∀ v, ¬ G.2.IsUniversal v) ∧ minCoalitionNumber G.2 = 2}

/-- Definitional unfolding of `minCoalitionEqTwoNoUnivLanguage`. -/
lemma minCoalitionEqTwoNoUnivLanguage_def :
    minCoalitionEqTwoNoUnivLanguage =
      {G : SimpleGraph.FinGraph |
        (∀ v, ¬ G.2.IsUniversal v) ∧ minCoalitionNumber G.2 = 2} := rfl

/-- Membership characterization for `minCoalitionEqTwoNoUnivLanguage`. -/
@[simp, grind =]
lemma mem_minCoalitionEqTwoNoUnivLanguage_iff {G : SimpleGraph.FinGraph} :
    G ∈ minCoalitionEqTwoNoUnivLanguage ↔
      (∀ v, ¬ G.2.IsUniversal v) ∧ minCoalitionNumber G.2 = 2 := Iff.rfl

/-- `minCoalitionEqTwoNoUnivLanguage` belongs to `Computability.InP SimpleGraph.encodeFinGraph`. -/
theorem minCoalitionEqTwoNoUnivLanguage_inP :
    Computability.InP SimpleGraph.encodeFinGraph minCoalitionEqTwoNoUnivLanguage := by
  refine Computability.inP_iff.mpr
    ⟨fun G ↦ noUnivBool G && hasNonDomClosedNbhdBool G, fun G ↦ ?_,
      computableInPolyTime_noUnivBool.and computableInPolyTime_hasNonDomClosedNbhdBool⟩
  rw [mem_minCoalitionEqTwoNoUnivLanguage_iff, Bool.and_eq_true, noUnivBool_eq_true_iff]
  exact ⟨fun ⟨hnuniv, hc2⟩ ↦ ⟨hnuniv, (hasNonDomClosedNbhdBool_spec G hnuniv).mpr hc2⟩,
    fun ⟨hnuniv, hnd⟩ ↦ ⟨hnuniv, (hasNonDomClosedNbhdBool_spec G hnuniv).mp hnd⟩⟩

/-- There exists a polynomial-time computable Boolean decider that correctly decides
`minCoalitionNumber G.2 = 2` on all finite graphs `G` without universal vertices. -/
theorem exists_polyTime_decider_minCoalitionNumber_eq_two :
    ∃ d : SimpleGraph.FinGraph → Bool,
      Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph Computability.encodeBool d ∧
        ∀ G : SimpleGraph.FinGraph, (∀ v, ¬ G.2.IsUniversal v) →
          (d G = true ↔ minCoalitionNumber G.2 = 2) :=
  ⟨hasNonDomClosedNbhdBool, computableInPolyTime_hasNonDomClosedNbhdBool,
    hasNonDomClosedNbhdBool_spec⟩

/-- Non-vacuity witness for `minCoalitionEqTwoNoUnivLanguage`: `cycleGraph 6` belongs to the
language whereas `cycleGraph 4` does not. -/
theorem exists_mem_and_not_mem_minCoalitionEqTwoNoUnivLanguage :
    ∃ G₁ G₂ : SimpleGraph.FinGraph,
      G₁ ∈ minCoalitionEqTwoNoUnivLanguage ∧ G₂ ∉ minCoalitionEqTwoNoUnivLanguage := by
  have h6 : ∀ v : Fin 6, ¬ (cycleGraph 6).IsUniversal v := by
    have h : ∀ v : Fin 6, ∃ w : Fin 6, v ≠ w ∧ ¬ (cycleGraph 6).Adj v w := by decide
    exact fun v hv ↦ let ⟨w, hvw, hnadj⟩ := h v; hnadj (hv hvw)
  refine ⟨⟨6, cycleGraph 6⟩, ⟨4, cycleGraph 4⟩,
    ⟨h6, minCoalitionNumber_cycleGraph_ge_six (le_refl 6)⟩, fun ⟨_, h2⟩ ↦ ?_⟩
  rw [minCoalitionNumber_cycleGraph_four] at h2
  exact absurd h2 (by decide)

end PolynomialTimeAlgorithm

/-! ### Characterization of $c_{\min}(G) \ge 4$ and Isolated-Vertex Counterexample -/

section FourLeCharacterization

private lemma not_isDominatingSet_singleton_of_not_isUniversal {V : Type*} {G : SimpleGraph V}
    {u : V} (hu : ¬ G.IsUniversal u) : ¬ G.IsDominatingSet ({u} : Set V) := by
  intro hdom
  apply hu
  intro w hwu
  obtain ⟨z, hz, hadj⟩ := hdom w (Set.mem_singleton_iff.not.mpr hwu.symm)
  rw [Set.mem_singleton_iff] at hz
  exact (hz ▸ hadj).symm

private lemma minCoalitionNumber_le_three_of_isCoalition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C) (huniv : (A ∪ B) ∪ C = Finset.univ)
    (hcAB : G.IsCoalition (A : Set V) (B : Set V))
    (hcAC : G.IsCoalition (A : Set V) (C : Set V)) :
    minCoalitionNumber G ≤ 3 := by
  let π := ((Finpartition.indiscrete hA.ne_empty).extend hB.ne_empty hAB rfl).extend
    hC.ne_empty hABC huniv
  have hπ : G.IsCoalitionPartition π := by
    rw [isCoalitionPartition_iff]
    refine ⟨fun X hX _ ↦ ?_, fun X hX hdom ↦ ?_⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨A, by simp [π], hcAC.symm⟩
      · exact ⟨A, by simp [π], hcAB.symm⟩
      · exact ⟨B, by simp [π], hcAB⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact absurd hdom hcAC.not_isDominatingSet_right
      · exact absurd hdom hcAB.not_isDominatingSet_right
      · exact absurd hdom hcAB.not_isDominatingSet_left
  refine (minCoalitionNumber_le_card_parts hπ).trans ?_
  simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts]
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

/-- The $3$-vertex edgeless graph $\overline{K}_3$ (`⊥ : SimpleGraph (Fin 3)`) has no universal
vertex. -/
theorem emptyGraphThree_not_isUniversal :
    ∀ v : Fin 3, ¬ (⊥ : SimpleGraph (Fin 3)).IsUniversal v := by
  intro v hv
  fin_cases v
  · exact hv (by decide : (0 : Fin 3) ≠ 1)
  · exact hv (by decide : (1 : Fin 3) ≠ 2)
  · exact hv (by decide : (2 : Fin 3) ≠ 0)

/-- In $\overline{K}_3$, every closed neighborhood is a singleton, so the closed-neighborhood
bipartition condition for $c_{\min} \ge 4$ holds vacuously. -/
theorem emptyGraphThree_vacuous_closedNeighbor_partition :
    ∀ v : Fin 3, ∀ P Q : Finset (Fin 3), Disjoint P Q → P.Nonempty → Q.Nonempty →
      P ∪ Q = (⊥ : SimpleGraph (Fin 3)).closedNeighborFinset v →
      (⊥ : SimpleGraph (Fin 3)).IsDominatingSet (P : Set (Fin 3)) ∨
        (⊥ : SimpleGraph (Fin 3)).IsDominatingSet (Q : Set (Fin 3)) := by
  intro v P Q hPQ hP hQ hcup
  exfalso
  have hcard1 : (P ∪ Q).card = 1 := by
    rw [hcup, closedNeighborFinset_bot, Finset.card_singleton]
  have hcard2 : 2 ≤ (P ∪ Q).card := by
    rw [Finset.card_union_of_disjoint hPQ]
    have h1 : 1 ≤ P.card := Finset.card_pos.mpr hP
    have h2 : 1 ≤ Q.card := Finset.card_pos.mpr hQ
    omega
  omega

/-- The $3$-vertex edgeless graph $\overline{K}_3$ has minmin coalition number `2`. -/
theorem emptyGraphThree_minCoalitionNumber_eq_two :
    minCoalitionNumber (⊥ : SimpleGraph (Fin 3)) = 2 := by
  rw [minCoalitionNumber_eq_two_iff (⊥ : SimpleGraph (Fin 3)) emptyGraphThree_not_isUniversal]
  refine ⟨0, ?_⟩
  rw [closedNeighborSet_bot]
  exact not_isDominatingSet_singleton_of_not_isUniversal (emptyGraphThree_not_isUniversal 0)

/-- The $3$-vertex edgeless graph $\overline{K}_3$ does not satisfy
`4 ≤ minCoalitionNumber (⊥ : SimpleGraph (Fin 3))`, showing that the isolate-free hypothesis is
necessary in the closed-neighborhood bipartition characterization of `4 ≤ minCoalitionNumber G`. -/
theorem emptyGraphThree_not_four_le_minCoalitionNumber :
    ¬ (4 ≤ minCoalitionNumber (⊥ : SimpleGraph (Fin 3))) := by
  rw [emptyGraphThree_minCoalitionNumber_eq_two]
  omega

private lemma minCoalitionNumber_le_three_of_nonDom_closedNeighbor_bipartition
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (hnuniv : ∀ v : V, ¬ G.IsUniversal v) (h3 : 3 ≤ minCoalitionNumber G)
    {v : V} {P Q : Finset V} (hvP : v ∈ P) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hcup : P ∪ Q = G.closedNeighborFinset v)
    (hnP : ¬ G.IsDominatingSet (P : Set V)) (hnQ : ¬ G.IsDominatingSet (Q : Set V)) :
    minCoalitionNumber G ≤ 3 := by
  let R : Finset V := Finset.univ \ (P ∪ Q)
  have hnv : ¬ G.IsUniversal v := hnuniv v
  rw [IsUniversal] at hnv
  push Not at hnv
  obtain ⟨w, hvw, hnadj⟩ := hnv
  have hw_notPQ : w ∉ P ∪ Q := by
    rw [hcup, G.mem_closedNeighborFinset]
    rintro (rfl | hadj)
    · exact hvw rfl
    · exact hnadj hadj
  have hR : R.Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notPQ⟩⟩
  have huniv : (P ∪ Q) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hnR : ¬ G.IsDominatingSet (R : Set V) := by
    intro hdomR
    have hv_notR : v ∉ (R : Set V) := by simp [R, hvP]
    obtain ⟨u, huR, hvu⟩ := hdomR v hv_notR
    have hu_PQ : u ∈ P ∪ Q := hcup ▸ (G.mem_closedNeighborFinset v u).mpr (Or.inr hvu)
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huR)).2 hu_PQ
  have hdomPQ : G.IsDominatingSet ((P : Set V) ∪ (Q : Set V)) := by
    rw [← Finset.coe_union, hcup, G.coe_closedNeighborFinset v]
    exact (three_le_minCoalitionNumber_iff G hnuniv).mp h3 v
  have hcoalPQ : G.IsCoalition (P : Set V) (Q : Set V) :=
    ⟨Finset.disjoint_coe.mpr hPQ, hnP, hnQ, hdomPQ⟩
  have hdomPR : G.IsDominatingSet ((P : Set V) ∪ (R : Set V)) := by
    intro z hz
    have hz_univ : z ∈ (P ∪ Q) ∪ R := huniv ▸ Finset.mem_univ z
    simp only [Finset.mem_union] at hz_univ
    rcases hz_univ with (hzP | hzQ) | hzR
    · exact absurd (Or.inl hzP) hz
    · have hz_closed : z ∈ G.closedNeighborFinset v := hcup ▸ Finset.mem_union_right P hzQ
      rw [G.mem_closedNeighborFinset] at hz_closed
      rcases hz_closed with rfl | hvz
      · exact absurd (Finset.disjoint_left.mp hPQ hvP hzQ) id
      · exact ⟨v, Or.inl hvP, hvz.symm⟩
    · exact absurd (Or.inr hzR) hz
  have hcoalPR : G.IsCoalition (P : Set V) (R : Set V) :=
    ⟨Finset.disjoint_coe.mpr (Finset.disjoint_of_subset_left Finset.subset_union_left
      disjoint_sdiff_self_right), hnP, hnR, hdomPR⟩
  exact minCoalitionNumber_le_three_of_isCoalition hP hQ hR hPQ disjoint_sdiff_self_right
    huniv hcoalPQ hcoalPR

/-- For a nonempty isolate-free finite graph `G` with no universal vertex,
`4 ≤ minCoalitionNumber G` holds if and only if for every vertex `v` and every bipartition
`{P, Q}` of `G.closedNeighborFinset v`, at least one of `P` or `Q` is a dominating set of `G`. -/
theorem four_le_minCoalitionNumber_iff_of_isolateFree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : ∀ v : V, 0 < G.degree v)
    (hnuniv : ∀ v : V, ¬ G.IsUniversal v) :
    4 ≤ minCoalitionNumber G ↔
      ∀ v : V, ∀ P Q : Finset V, Disjoint P Q → P.Nonempty → Q.Nonempty →
        P ∪ Q = G.closedNeighborFinset v →
        G.IsDominatingSet (P : Set V) ∨ G.IsDominatingSet (Q : Set V) := by
  refine ⟨fun h4 v P Q hPQ hP hQ hcup ↦ ?_, fun hpart ↦ ?_⟩
  · by_contra! hndom
    rcases hndom with ⟨hnP, hnQ⟩
    have hv_mem : v ∈ P ∪ Q := hcup ▸ G.self_mem_closedNeighborFinset v
    rcases Finset.mem_union.mp hv_mem with hvP | hvQ
    · have hle3 := minCoalitionNumber_le_three_of_nonDom_closedNeighbor_bipartition
        G hnuniv (by omega) hvP hPQ hP hQ hcup hnP hnQ
      omega
    · have hle3 := minCoalitionNumber_le_three_of_nonDom_closedNeighbor_bipartition
        G hnuniv (by omega) hvQ hPQ.symm hQ hP (Finset.union_comm P Q ▸ hcup) hnQ hnP
      omega
  · have htwo : 2 ≤ minCoalitionNumber G :=
      two_le_minCoalitionNumber G (two_le_card_of_not_isUniversal hnuniv)
    by_contra! hlt4
    rcases (by omega : minCoalitionNumber G = 2 ∨ minCoalitionNumber G = 3) with h2 | h3
    · obtain ⟨v, hndom⟩ := (minCoalitionNumber_eq_two_iff G hnuniv).mp h2
      let P : Finset V := {v}
      let Q : Finset V := G.neighborFinset v
      have hPQ : Disjoint P Q := Finset.disjoint_singleton_left.mpr (G.notMem_neighborFinset_self v)
      have hP : P.Nonempty := ⟨v, Finset.mem_singleton_self v⟩
      have hQ : Q.Nonempty := Finset.card_pos.mp (by simpa [Q] using hiso v)
      have hcup : P ∪ Q = G.closedNeighborFinset v := (G.closedNeighborFinset_def v).symm
      rcases hpart v P Q hPQ hP hQ hcup with hdomP | hdomQ
      · exact not_isDominatingSet_singleton_of_not_isUniversal
          (hnuniv v) (by simpa [P] using hdomP)
      · exact hndom (hdomQ.mono (by simp [Q, G.neighborSet_subset_closedNeighborSet]))
    · obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
      have hπ := hπ_min.isCoalitionPartition
      obtain ⟨A, B, C, hAB, hAC, hBC, hparts⟩ := Finset.card_eq_three.mp (hπ_card.trans h3)
      have hn_part : ∀ X ∈ π.parts, ¬ G.IsDominatingSet (X : Set V) := by
        intro X hX hdomX
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hπ.2 X hX hdomX)
        exact not_isDominatingSet_singleton_of_not_isUniversal (hnuniv x) (by simpa using hdomX)
      have hnA := hn_part A (by simp [hparts])
      have hnB := hn_part B (by simp [hparts])
      have hnC := hn_part C (by simp [hparts])
      rw [isDominatingSet_iff] at hnA
      push Not at hnA
      obtain ⟨u, huA, hu_nadj⟩ := hnA
      have huniv : (A ∪ B) ∪ C = Finset.univ := by
        have hsup := π.sup_parts
        rw [hparts, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, id_eq,
          ← Finset.union_assoc] at hsup
        exact hsup
      have hsub_BC : G.closedNeighborFinset u ⊆ B ∪ C := by
        intro z hz
        have hz_univ : z ∈ (A ∪ B) ∪ C := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_union] at hz_univ
        rcases hz_univ with (hzA | hzB) | hzC
        · rw [G.mem_closedNeighborFinset] at hz
          rcases hz with rfl | hadj
          · exact absurd hzA huA
          · exact absurd hadj (hu_nadj z hzA)
        · exact Finset.mem_union_left C hzB
        · exact Finset.mem_union_right B hzC
      let P : Finset V := B ∩ G.closedNeighborFinset u
      let Q : Finset V := C ∩ G.closedNeighborFinset u
      have hdisjBC : Disjoint B C := π.disjoint (by simp [hparts]) (by simp [hparts]) hBC
      have hPQ : Disjoint P Q :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjBC
      have hcup : P ∪ Q = G.closedNeighborFinset u := by
        rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hsub_BC]
      have hdom_u : G.IsDominatingSet (G.closedNeighborSet u) :=
        (three_le_minCoalitionNumber_iff G hnuniv).mp (by omega) u
      have hP : P.Nonempty := by
        by_contra hP_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
        have hsubC : G.closedNeighborSet u ⊆ (C : Set V) := by
          intro z hz
          have hz' : z ∈ P ∪ Q := hcup ▸ (G.mem_closedNeighborFinset u z).mpr hz
          rw [hP_empty, Finset.empty_union] at hz'
          exact (Finset.mem_inter.mp hz').1
        exact hnC (hdom_u.mono hsubC)
      have hQ : Q.Nonempty := by
        by_contra hQ_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hQ_empty
        have hsubB : G.closedNeighborSet u ⊆ (B : Set V) := by
          intro z hz
          have hz' : z ∈ P ∪ Q := hcup ▸ (G.mem_closedNeighborFinset u z).mpr hz
          rw [hQ_empty, Finset.union_empty] at hz'
          exact (Finset.mem_inter.mp hz').1
        exact hnB (hdom_u.mono hsubB)
      rcases hpart u P Q hPQ hP hQ hcup with hdomP | hdomQ
      · exact hnB (hdomP.mono Finset.inter_subset_left)
      · exact hnC (hdomQ.mono Finset.inter_subset_left)

/-- Corollary of `four_le_minCoalitionNumber_iff_of_isolateFree` stated with `1 ≤ G.minDegree`. -/
theorem four_le_minCoalitionNumber_iff_of_one_le_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 1 ≤ G.minDegree)
    (hnuniv : ∀ v : V, ¬ G.IsUniversal v) :
    4 ≤ minCoalitionNumber G ↔
      ∀ v : V, ∀ P Q : Finset V, Disjoint P Q → P.Nonempty → Q.Nonempty →
        P ∪ Q = G.closedNeighborFinset v →
        G.IsDominatingSet (P : Set V) ∨ G.IsDominatingSet (Q : Set V) :=
  four_le_minCoalitionNumber_iff_of_isolateFree G
    (fun v ↦ lt_of_lt_of_le Nat.zero_lt_one (hmin.trans (G.minDegree_le_degree v))) hnuniv

/-- Unconditional closed-neighborhood bipartition characterization of `4 ≤ minCoalitionNumber G`
for nonempty finite graphs `G` with no universal vertex: `4 ≤ minCoalitionNumber G` holds if and
only if `G` is isolate-free (`∀ v : V, 0 < G.degree v`) and every bipartition of every closed
neighborhood contains a dominating set. -/
theorem four_le_minCoalitionNumber_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnuniv : ∀ v : V, ¬ G.IsUniversal v) :
    4 ≤ minCoalitionNumber G ↔
      (∀ v : V, 0 < G.degree v) ∧
        ∀ v : V, ∀ P Q : Finset V, Disjoint P Q → P.Nonempty → Q.Nonempty →
          P ∪ Q = G.closedNeighborFinset v →
          G.IsDominatingSet (P : Set V) ∨ G.IsDominatingSet (Q : Set V) := by
  refine ⟨fun h4 ↦ ?_, fun ⟨hiso, hpart⟩ ↦
    (four_le_minCoalitionNumber_iff_of_isolateFree G hiso hnuniv).mpr hpart⟩
  have hiso : ∀ v : V, 0 < G.degree v := by
    intro v
    by_contra! hdeg0
    have hdeg_eq : G.degree v = 0 := Nat.eq_zero_of_le_zero hdeg0
    have hclosed : G.closedNeighborSet v = {v} := by
      ext w
      rw [G.mem_closedNeighborSet, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ Or.inl h⟩
      rintro (rfl | hadj)
      · rfl
      · have hpos : 0 < G.degree v :=
          Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩
        omega
    have hndom : ¬ G.IsDominatingSet (G.closedNeighborSet v) := by
      rw [hclosed]
      exact not_isDominatingSet_singleton_of_not_isUniversal (hnuniv v)
    have h2 : minCoalitionNumber G = 2 := (minCoalitionNumber_eq_two_iff G hnuniv).mpr ⟨v, hndom⟩
    omega
  exact ⟨hiso, (four_le_minCoalitionNumber_iff_of_isolateFree G hiso hnuniv).mp h4⟩

end FourLeCharacterization

/-! ### Family $\mathcal{F}$ and Graphs with $\delta(G) = 2$ and $c_{\min}(G) = 4$ -/

section FamilyFCharacterization

/-- Graph family $\mathcal{F}$: graphs `G` possessing a vertex `v` with `G.neighborSet v = {x, y}`
for two distinct non-adjacent vertices `x ≠ y` that are both adjacent to every vertex outside
`{v, x, y}`. -/
def InFamilyF {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v x y : V, x ≠ y ∧ G.neighborSet v = {x, y} ∧ ¬ G.Adj x y ∧
    ∀ u : V, u ∉ ({v, x, y} : Set V) → G.Adj x u ∧ G.Adj y u

/-- Definitional unfolding of `InFamilyF`. -/
lemma inFamilyF_def {V : Type*} (G : SimpleGraph V) :
    InFamilyF G =
      (∃ v x y : V, x ≠ y ∧ G.neighborSet v = {x, y} ∧ ¬ G.Adj x y ∧
        ∀ u : V, u ∉ ({v, x, y} : Set V) → G.Adj x u ∧ G.Adj y u) := rfl

/-- Equivalence characterization of `InFamilyF`. -/
@[simp, grind =]
lemma inFamilyF_iff {V : Type*} {G : SimpleGraph V} :
    InFamilyF G ↔
      ∃ v x y : V, x ≠ y ∧ G.neighborSet v = {x, y} ∧ ¬ G.Adj x y ∧
        ∀ u : V, u ∉ ({v, x, y} : Set V) → G.Adj x u ∧ G.Adj y u := Iff.rfl

private lemma inFamilyF_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : InFamilyF G) : InFamilyF H := by
  obtain ⟨v, x, y, hxy, hNv, hnadj, hU⟩ := hG
  refine ⟨e v, e x, e y, e.injective.ne hxy, ?_, fun hadj ↦ hnadj (e.map_adj_iff.mp hadj),
    fun u hu ↦ ?_⟩
  · ext w
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hadj
      have hadj' : G.Adj v (e.symm w) := e.map_adj_iff.mp (by simpa using hadj)
      have hmem : e.symm w ∈ G.neighborSet v := hadj'
      rw [hNv] at hmem
      rcases hmem with heq | heq
      · left; exact (e.apply_symm_apply w).symm.trans (congrArg e heq)
      · right; exact (e.apply_symm_apply w).symm.trans (congrArg e heq)
    · rintro (rfl | rfl)
      · exact e.map_adj_iff.mpr ((G.mem_neighborSet v x).mp (hNv ▸ Or.inl rfl))
      · exact e.map_adj_iff.mpr ((G.mem_neighborSet v y).mp (hNv ▸ Or.inr rfl))
  · have hu' : e.symm u ∉ ({v, x, y} : Set V) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu ⊢
      exact ⟨fun h ↦ hu.1 ((e.apply_symm_apply u).symm.trans (congrArg e h)),
        fun h ↦ hu.2.1 ((e.apply_symm_apply u).symm.trans (congrArg e h)),
        fun h ↦ hu.2.2 ((e.apply_symm_apply u).symm.trans (congrArg e h))⟩
    obtain ⟨hxu, hyu⟩ := hU (e.symm u) hu'
    exact ⟨by simpa using e.map_adj_iff.mpr hxu, by simpa using e.map_adj_iff.mpr hyu⟩

/-- Isomorphism invariance of `InFamilyF`. -/
theorem inFamilyF_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyF G ↔ InFamilyF H :=
  ⟨inFamilyF_of_iso e, inFamilyF_of_iso e.symm⟩

private lemma degree_eq_two_of_neighborSet_eq_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v x y : V} (hxy : x ≠ y) (hN : G.neighborSet v = {x, y}) :
    G.degree v = 2 := by
  classical
  have hfin : G.neighborFinset v = {x, y} := by
    ext w
    rw [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    have hmem : w ∈ G.neighborSet v ↔ w ∈ ({x, y} : Set V) := by rw [hN]
    simpa [SimpleGraph.mem_neighborSet] using hmem
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_pair hxy]

/-- Every finite graph `G ∈ InFamilyF` possesses a vertex of degree `2`. -/
theorem InFamilyF.degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : InFamilyF G) : ∃ v : V, G.degree v = 2 := by
  obtain ⟨v, x, y, hxy, hN, _⟩ := h
  exact ⟨v, degree_eq_two_of_neighborSet_eq_pair hxy hN⟩

private lemma familyF_isDominatingSet_insert_left {V : Type*} {G : SimpleGraph V}
    (v x y z : V) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hU : ∀ u : V, u ∉ ({v, x, y} : Set V) → G.Adj x u ∧ G.Adj y u) (hz : z ≠ x) :
    G.IsDominatingSet ({x, z} : Set V) := by
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rcases hw with ⟨hwx, hwz⟩
  by_cases hwv : w = v
  · rw [hwv]
    exact ⟨x, Set.mem_insert x {z}, hvx⟩
  · by_cases hwy : w = y
    · rw [hwy]
      by_cases hzv : z = v
      · rw [hzv]
        exact ⟨v, Set.mem_insert_of_mem x rfl, hvy.symm⟩
      · have hz_not : z ∉ ({v, x, y} : Set V) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hzv, hz, fun h ↦ hwz (hwy.trans h.symm)⟩
        exact ⟨z, Set.mem_insert_of_mem x rfl, (hU z hz_not).2⟩
    · have hw_not : w ∉ ({v, x, y} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hwv, hwx, hwy⟩
      exact ⟨x, Set.mem_insert x {z}, (hU w hw_not).1.symm⟩

private lemma singleton_mem_of_forall_pair_isDominatingSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) (a : V)
    (hpair : ∀ z : V, z ≠ a → G.IsDominatingSet ({a, z} : Set V)) :
    ({a} : Finset V) ∈ π.parts := by
  obtain ⟨A, hA, haA⟩ := π.exists_mem (Finset.mem_univ a)
  suffices A = {a} from this ▸ hA
  by_contra hAne
  have hgt1 : 1 < A.card := by
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
    refine lt_of_le_of_ne hpos fun h1 ↦ ?_
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1.symm
    rw [Finset.mem_singleton.mp haA] at hAne
    exact hAne rfl
  obtain ⟨b, hbA, c, hcA, hbc⟩ := Finset.one_lt_card.mp hgt1
  have hex : ∃ z ∈ A, z ≠ a := by
    by_cases hba : b = a
    · exact ⟨c, hcA, fun hca ↦ hbc (hba.trans hca.symm)⟩
    · exact ⟨b, hbA, hba⟩
  obtain ⟨z, hzA, hza⟩ := hex
  have hdomA : G.IsDominatingSet (A : Set V) := (hpair z hza).mono fun w hw ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  have hc1 := hπ.2 A hA hdomA
  omega

private lemma minCoalitionNumber_eq_four_of_inFamilyF {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : G.minDegree = 2)
    (hnuniv : ∀ v : V, ¬ G.IsUniversal v) (hF : InFamilyF G) :
    minCoalitionNumber G = 4 := by
  classical
  obtain ⟨v, x, y, hxy, hNv, hnadj_xy, hU⟩ := hF
  have hvx_adj : G.Adj v x := (G.mem_neighborSet v x).mp (hNv ▸ Or.inl rfl)
  have hvy_adj : G.Adj v y := (G.mem_neighborSet v y).mp (hNv ▸ Or.inr rfl)
  have hvx : v ≠ x := G.ne_of_adj hvx_adj
  have hvy : v ≠ y := G.ne_of_adj hvy_adj
  let V₁ : Finset V := {v}
  let V₂ : Finset V := {x}
  let V₃ : Finset V := {y}
  let U : Finset V := Finset.univ \ {v, x, y}
  have hU_ne : U.Nonempty := by
    by_contra hU_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hU_empty
    have hsub : G.neighborFinset x ⊆ {v} := by
      intro w hw
      have hw_notU : w ∉ U := by simp [hU_empty]
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_not] at hw_notU
      rcases hw_notU with hwv | hwx | hwy
      · exact Finset.mem_singleton.mpr hwv
      · exact absurd ((G.mem_neighborFinset x x).mp (hwx ▸ hw)) (G.loopless.irrefl x)
      · exact absurd ((G.mem_neighborFinset x y).mp (hwy ▸ hw)) hnadj_xy
    have hdeg_le : G.degree x ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
    have hdeg_ge : 2 ≤ G.degree x := hmin ▸ G.minDegree_le_degree x
    omega
  obtain ⟨u₀, hu₀U⟩ := hU_ne
  have hu₀_not : u₀ ∉ ({v, x, y} : Set V) := by
    simpa [U] using hu₀U
  have hdom_xy : G.IsDominatingSet ({x, y} : Set V) :=
    familyF_isDominatingSet_insert_left v x y y hvx_adj hvy_adj hU hxy.symm
  have hdom_vU : G.IsDominatingSet ((V₁ : Set V) ∪ (U : Set V)) := by
    intro w hw
    by_cases hwv : w = v
    · exact absurd (Or.inl (hwv ▸ Finset.mem_singleton_self v)) hw
    · by_cases hwx : w = x
      · rw [hwx]
        exact ⟨u₀, Or.inr hu₀U, (hU u₀ hu₀_not).1⟩
      · by_cases hwy : w = y
        · rw [hwy]
          exact ⟨u₀, Or.inr hu₀U, (hU u₀ hu₀_not).2⟩
        · have hwU : w ∈ U :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwx, hwy]⟩
          exact absurd (Or.inr hwU) hw
  have hn_sing : ∀ z : V, ¬ G.IsDominatingSet ({z} : Set V) := fun z ↦
    not_isDominatingSet_singleton_of_not_isUniversal (hnuniv z)
  have hnV₁ : ¬ G.IsDominatingSet (V₁ : Set V) := by simpa [V₁] using hn_sing v
  have hnV₂ : ¬ G.IsDominatingSet (V₂ : Set V) := by simpa [V₂] using hn_sing x
  have hnV₃ : ¬ G.IsDominatingSet (V₃ : Set V) := by simpa [V₃] using hn_sing y
  have hnU : ¬ G.IsDominatingSet (U : Set V) := by
    intro hdomU
    have hv_notU : v ∉ (U : Set V) := by simp [U]
    obtain ⟨w, hwU, hvw⟩ := hdomU v hv_notU
    have hw_vxy : w ∈ ({x, y} : Set V) := hNv ▸ hvw
    simp only [U, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
      true_and] at hwU
    rcases hw_vxy with rfl | rfl
    · exact hwU.2.1 rfl
    · exact hwU.2.2 rfl
  have hcoal_23 : G.IsCoalition (V₂ : Set V) (V₃ : Set V) := by
    have hunion23 : (V₂ : Set V) ∪ (V₃ : Set V) = {x, y} := by
      ext z
      simp [V₂, V₃, or_comm]
    exact ⟨by simp [V₂, V₃, hxy], hnV₂, hnV₃, hunion23 ▸ hdom_xy⟩
  have hcoal_1U : G.IsCoalition (V₁ : Set V) (U : Set V) := by
    refine ⟨?_, hnV₁, hnU, hdom_vU⟩
    rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
    simp [U]
  have hle4 : minCoalitionNumber G ≤ 4 := by
    let π : Finpartition (Finset.univ : Finset V) := {
      parts := {V₁, V₂, V₃, U}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        dsimp only [Function.onFun, id_eq]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA hB
        rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton.mpr hvx
        · exact Finset.disjoint_singleton.mpr hvy
        · exact Finset.disjoint_singleton_left.mpr (by simp [U])
        · exact Finset.disjoint_singleton.mpr hvx.symm
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton.mpr hxy
        · exact Finset.disjoint_singleton_left.mpr (by simp [U])
        · exact Finset.disjoint_singleton.mpr hvy.symm
        · exact Finset.disjoint_singleton.mpr hxy.symm
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton_left.mpr (by simp [U])
        · exact Finset.disjoint_singleton_right.mpr (by simp [U])
        · exact Finset.disjoint_singleton_right.mpr (by simp [U])
        · exact Finset.disjoint_singleton_right.mpr (by simp [U])
        · exact absurd rfl hAB
      sup_parts := by
        ext z
        simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_singleton, id_eq,
          Finset.mem_univ, iff_true]
        by_cases hzv : z = v
        · exact ⟨V₁, Or.inl rfl, by simp [V₁, hzv]⟩
        · by_cases hzx : z = x
          · exact ⟨V₂, Or.inr (Or.inl rfl), by simp [V₂, hzx]⟩
          · by_cases hzy : z = y
            · exact ⟨V₃, Or.inr (Or.inr (Or.inl rfl)), by simp [V₃, hzy]⟩
            · exact ⟨U, Or.inr (Or.inr (Or.inr rfl)),
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzv, hzx, hzy]⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.singleton_ne_empty v).symm, (Finset.singleton_ne_empty x).symm,
          (Finset.singleton_ne_empty y).symm, (Finset.ne_empty_of_mem hu₀U).symm⟩ }
    have hπ : G.IsCoalitionPartition π := by
      refine ⟨fun X hX _ ↦ ?_, fun X hX hdomX ↦ ?_⟩
      · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact ⟨U, by simp [π], hcoal_1U⟩
        · exact ⟨V₃, by simp [π], hcoal_23⟩
        · exact ⟨V₂, by simp [π], hcoal_23.symm⟩
        · exact ⟨V₁, by simp [π], hcoal_1U.symm⟩
      · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · simp [V₁]
        · simp [V₂]
        · simp [V₃]
        · exact absurd hdomX hnU
    refine (minCoalitionNumber_le_card_parts hπ).trans ?_
    change ({V₁, V₂, V₃, U} : Finset (Finset V)).card ≤ 4
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have hge4 : 4 ≤ minCoalitionNumber G := by
    obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
    have hπ := hπ_min.isCoalitionPartition
    rw [← hπ_card]
    have hx_mem : V₂ ∈ π.parts := singleton_mem_of_forall_pair_isDominatingSet hπ x fun z hzx ↦
      familyF_isDominatingSet_insert_left v x y z hvx_adj hvy_adj hU hzx
    have hy_mem : V₃ ∈ π.parts := singleton_mem_of_forall_pair_isDominatingSet hπ y fun z hzy ↦
      familyF_isDominatingSet_insert_left v y x z hvy_adj hvx_adj
        (fun u hu ↦ (hU u (fun hmem ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem hu
          rcases hmem with rfl | rfl | rfl
          · exact hu (Or.inl rfl)
          · exact hu (Or.inr (Or.inr rfl))
          · exact hu (Or.inr (Or.inl rfl)))).symm) hzy
    have hV23 : V₂ ≠ V₃ := fun heq ↦ hxy (Finset.singleton_injective heq)
    let R_parts := (π.parts.erase V₂).erase V₃
    have hcard_R : R_parts.card + 2 = π.parts.card := by
      have h1 : R_parts.card + 1 = (π.parts.erase V₂).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hV23.symm, hy_mem⟩)
      have h2 : (π.parts.erase V₂).card + 1 = π.parts.card :=
        Finset.card_erase_add_one hx_mem
      omega
    suffices 2 ≤ R_parts.card by omega
    obtain ⟨C, hCπ, hvC⟩ := π.exists_mem (Finset.mem_univ v)
    have hCV2 : C ≠ V₂ := by
      intro heq
      rw [heq] at hvC
      exact hvx (Finset.mem_singleton.mp hvC)
    have hCV3 : C ≠ V₃ := by
      intro heq
      rw [heq] at hvC
      exact hvy (Finset.mem_singleton.mp hvC)
    have hCR : C ∈ R_parts := Finset.mem_erase.mpr ⟨hCV3, Finset.mem_erase.mpr ⟨hCV2, hCπ⟩⟩
    by_contra! hR_lt
    have hR1 : R_parts.card = 1 := by
      have hpos : 0 < R_parts.card := Finset.card_pos.mpr ⟨C, hCR⟩
      omega
    obtain ⟨C₀, hC₀_eq⟩ := Finset.card_eq_one.mp hR1
    obtain rfl : C = C₀ := Finset.mem_singleton.mp (hC₀_eq ▸ hCR)
    have hC_eq : C = Finset.univ \ {x, y} := by
      ext z
      refine ⟨fun hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hxy_mem ↦ ?_⟩, fun hz ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_mem
        rcases hxy_mem with rfl | rfl
        · exact Finset.disjoint_left.mp (π.disjoint hCπ hx_mem hCV2) hz
            (Finset.mem_singleton_self z)
        · exact Finset.disjoint_left.mp (π.disjoint hCπ hy_mem hCV3) hz
            (Finset.mem_singleton_self z)
      · obtain ⟨D, hDπ, hzD⟩ := π.exists_mem (Finset.mem_univ z)
        have hDV2 : D ≠ V₂ := by
          intro heq
          rw [heq] at hzD
          have hzx : z = x := Finset.mem_singleton.mp hzD
          exact (Finset.mem_sdiff.mp hz).2 (hzx ▸ Finset.mem_insert_self x {y})
        have hDV3 : D ≠ V₃ := by
          intro heq
          rw [heq] at hzD
          have hzy : z = y := Finset.mem_singleton.mp hzD
          exact (Finset.mem_sdiff.mp hz).2
            (hzy ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y) :
              y ∈ ({x, y} : Finset V)))
        have hDR : D ∈ R_parts := Finset.mem_erase.mpr ⟨hDV3, Finset.mem_erase.mpr ⟨hDV2, hDπ⟩⟩
        rw [hC₀_eq, Finset.mem_singleton] at hDR
        exact hDR ▸ hzD
    have hdomC : G.IsDominatingSet (C : Set V) := by
      rw [hC_eq]
      refine hdom_vU.mono fun z hz ↦ ?_
      simp only [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
        true_and]
      rcases hz with hzv | hzU
      · exact ⟨fun hzx ↦ hvx ((Finset.mem_singleton.mp hzv).symm.trans hzx),
          fun hzy ↦ hvy ((Finset.mem_singleton.mp hzv).symm.trans hzy)⟩
      · have hz_not : z ∉ ({v, x, y} : Set V) := by simpa [U] using hzU
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
        exact ⟨hz_not.2.1, hz_not.2.2⟩
    have hc1 : C.card = 1 := hπ.2 C hCπ hdomC
    have hu₀C : u₀ ∈ C := by
      rw [hC_eq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hu₀_not (Or.inr (Or.inl h)), fun h ↦ hu₀_not (Or.inr (Or.inr h))⟩⟩
    have hvu₀ : v ≠ u₀ := fun h ↦ hu₀_not (Or.inl h.symm)
    have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨v, hvC, u₀, hu₀C, hvu₀⟩
    omega
  omega

/-- **Characterization of $\delta(G) = 2$ graphs without universal vertices having
$c_{\min}(G) = 4$**: for any nonempty finite graph `G` with `G.minDegree = 2` and no universal
vertex, `minCoalitionNumber G = 4` if and only if `G` belongs to the family $\mathcal{F}$. -/
theorem minCoalitionNumber_eq_four_iff_inFamilyF {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : G.minDegree = 2)
    (hnuniv : ∀ v : V, ¬ G.IsUniversal v) :
    minCoalitionNumber G = 4 ↔ InFamilyF G := by
  classical
  refine ⟨fun h4 ↦ ?_, minCoalitionNumber_eq_four_of_inFamilyF hmin hnuniv⟩
  obtain ⟨v, hv_deg⟩ := G.exists_minimal_degree_vertex
  have hdeg2 : (G.neighborFinset v).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, ← hv_deg, hmin]
  obtain ⟨x, y, hxy, hNfin⟩ := Finset.card_eq_two.mp hdeg2
  have hNv : G.neighborSet v = {x, y} := by
    rw [← G.coe_neighborFinset, hNfin]
    simp
  have hvx : v ≠ x := G.ne_of_adj ((G.mem_neighborSet v x).mp (hNv ▸ Or.inl rfl))
  have hvy : v ≠ y := G.ne_of_adj ((G.mem_neighborSet v y).mp (hNv ▸ Or.inr rfl))
  have hiso : ∀ w : V, 0 < G.degree w := fun w ↦
    lt_of_lt_of_le (by omega : 0 < 2) (hmin ▸ G.minDegree_le_degree w)
  have hpart := (four_le_minCoalitionNumber_iff_of_isolateFree G hiso hnuniv).mp (by omega)
  have hdom_vx : G.IsDominatingSet ({v, x} : Set V) := by
    let P : Finset V := {v, x}
    let Q : Finset V := {y}
    have hPQ : Disjoint P Q := by simp [P, Q, hvy.symm, hxy.symm]
    have hcup : P ∪ Q = G.closedNeighborFinset v := by
      rw [G.closedNeighborFinset_def v, hNfin]
      ext z
      simp only [P, Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rcases hpart v P Q hPQ ⟨v, by simp [P]⟩ ⟨y, by simp [Q]⟩ hcup with hP | hQ
    · simpa [P] using hP
    · exact absurd (by simpa [Q] using hQ)
        (not_isDominatingSet_singleton_of_not_isUniversal (hnuniv y))
  have hdom_vy : G.IsDominatingSet ({v, y} : Set V) := by
    let P : Finset V := {v, y}
    let Q : Finset V := {x}
    have hPQ : Disjoint P Q := by simp [P, Q, hvx.symm, hxy]
    have hcup : P ∪ Q = G.closedNeighborFinset v := by
      rw [G.closedNeighborFinset_def v, hNfin]
      ext z
      simp only [P, Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rcases hpart v P Q hPQ ⟨v, by simp [P]⟩ ⟨x, by simp [Q]⟩ hcup with hP | hQ
    · simpa [P] using hP
    · exact absurd (by simpa [Q] using hQ)
        (not_isDominatingSet_singleton_of_not_isUniversal (hnuniv x))
  have hU : ∀ u : V, u ∉ ({v, x, y} : Set V) → G.Adj x u ∧ G.Adj y u := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    rcases hu with ⟨huv, hux, huy⟩
    have hxu : G.Adj x u := by
      obtain ⟨w, hw, huw⟩ := hdom_vx u (by simp [huv, hux])
      rcases hw with hwv | hwx
      · rw [hwv] at huw
        have hmem : u ∈ G.neighborSet v := huw.symm
        rw [hNv] at hmem
        rcases hmem with hux' | huy'
        · exact absurd hux' hux
        · exact absurd huy' huy
      · rw [hwx] at huw
        exact huw.symm
    have hyu : G.Adj y u := by
      obtain ⟨w, hw, huw⟩ := hdom_vy u (by simp [huv, huy])
      rcases hw with hwv | hwy
      · rw [hwv] at huw
        have hmem : u ∈ G.neighborSet v := huw.symm
        rw [hNv] at hmem
        rcases hmem with hux' | huy'
        · exact absurd hux' hux
        · exact absurd huy' huy
      · rw [hwy] at huw
        exact huw.symm
    exact ⟨hxu, hyu⟩
  have hnadj_xy : ¬ G.Adj x y := by
    intro hadj_xy
    apply hnuniv x
    intro z hxz
    by_cases hzv : z = v
    · rw [hzv]
      exact ((G.mem_neighborSet v x).mp (hNv ▸ Or.inl rfl)).symm
    · by_cases hzy : z = y
      · rw [hzy]
        exact hadj_xy
      · exact (hU z (by simp [hzv, hxz.symm, hzy])).1
  exact ⟨v, x, y, hxy, hNv, hnadj_xy, hU⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) belongs to the graph family $\mathcal{F}$. -/
theorem cycleGraph_four_inFamilyF : InFamilyF (cycleGraph 4) := by
  refine ⟨0, 1, 3, by decide, ?_, by decide, fun u hu ↦ ?_⟩
  · ext w
    fin_cases w <;> decide
  · fin_cases u
    · exact absurd (Or.inl rfl) hu
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · decide
    · exact absurd (Or.inr (Or.inr rfl)) hu

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) has minimum degree `2`. -/
theorem cycleGraph_four_minDegree : (cycleGraph 4).minDegree = 2 := by decide

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) has no universal vertex. -/
theorem cycleGraph_four_not_isUniversal : ∀ v : Fin 4, ¬ (cycleGraph 4).IsUniversal v := by
  have h : ∀ v : Fin 4, ∃ w : Fin 4, v ≠ w ∧ ¬ (cycleGraph 4).Adj v w := by decide
  exact fun v hv ↦ let ⟨w, hvw, hnadj⟩ := h v; hnadj (hv hvw)

/-- A $5$-vertex non-cycle graph in $\mathcal{F}$: vertex `0` has neighbors `{1, 2}`, non-adjacent
vertices `1` and `2` are both adjacent to `{3, 4}`, and `{3, 4}` is an edge. -/
def familyFGraph5 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
    ((u.1 = 1 ∨ u.1 = 2) ∧ (v.1 = 3 ∨ v.1 = 4)) ∨
    ((v.1 = 1 ∨ v.1 = 2) ∧ (u.1 = 3 ∨ u.1 = 4)) ∨
    (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `familyFGraph5`. -/
@[simp, grind =]
lemma familyFGraph5_adj_iff (u v : Fin 5) :
    familyFGraph5.Adj u v ↔
      (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
      ((u.1 = 1 ∨ u.1 = 2) ∧ (v.1 = 3 ∨ v.1 = 4)) ∨
      ((v.1 = 1 ∨ v.1 = 2) ∧ (u.1 = 3 ∨ u.1 = 4)) ∨
      (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 3) := Iff.rfl

instance decidableRel_familyFGraph5 : DecidableRel familyFGraph5.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
     ((u.1 = 1 ∨ u.1 = 2) ∧ (v.1 = 3 ∨ v.1 = 4)) ∨
     ((v.1 = 1 ∨ v.1 = 2) ∧ (u.1 = 3 ∨ u.1 = 4)) ∨
     (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 3)))

/-- `familyFGraph5` has minimum degree `2`. -/
theorem familyFGraph5_minDegree : familyFGraph5.minDegree = 2 := by decide

/-- `familyFGraph5` has no universal vertex. -/
theorem familyFGraph5_not_isUniversal : ∀ v : Fin 5, ¬ familyFGraph5.IsUniversal v := by
  have h : ∀ v : Fin 5, ∃ w : Fin 5, v ≠ w ∧ ¬ familyFGraph5.Adj v w := by decide
  exact fun v hv ↦ let ⟨w, hvw, hnadj⟩ := h v; hnadj (hv hvw)

/-- `familyFGraph5` belongs to the graph family $\mathcal{F}$. -/
theorem familyFGraph5_inFamilyF : InFamilyF familyFGraph5 := by
  refine ⟨0, 1, 2, by decide, ?_, by decide, fun u hu ↦ ?_⟩
  · ext w
    fin_cases w <;> decide
  · fin_cases u
    · exact absurd (Or.inl rfl) hu
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · decide
    · decide

/-- `familyFGraph5` has minmin coalition number `4`. -/
theorem familyFGraph5_minCoalitionNumber_eq_four : minCoalitionNumber familyFGraph5 = 4 :=
  (minCoalitionNumber_eq_four_iff_inFamilyF familyFGraph5
    familyFGraph5_minDegree familyFGraph5_not_isUniversal).mpr familyFGraph5_inFamilyF

/-- `familyFGraph5` is not isomorphic to the $5$-cycle `cycleGraph 5` (since vertex `1` has
degree `3` in `familyFGraph5`, whereas `cycleGraph 5` is $2$-regular). -/
theorem familyFGraph5_not_iso_cycleGraph_five : IsEmpty (familyFGraph5 ≃g cycleGraph 5) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg := e.degree_eq 1
  have h1 : familyFGraph5.degree 1 = 3 := by decide
  have h2 : ∀ w : Fin 5, (cycleGraph 5).degree w = 2 := by decide
  have h2e := h2 (e 1)
  omega

end FamilyFCharacterization

end Papers.arxiv_2307_01222
