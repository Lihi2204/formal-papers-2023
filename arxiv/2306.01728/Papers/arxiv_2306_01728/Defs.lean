module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwistedHypercube.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Randomly Twisted Hypercubes: Definitions, Gluing, and Distributions

Foundational definitions, recursive gluing, and probability distributions for Aragão, Collares,
Dahia, and Marciano, *The diameter of randomly twisted hypercubes* (`arXiv:2306.01728v2`,
`main.tex`). Subcube embeddings, matching partners, and the
quasirandomness event are developed in `Papers.arxiv_2306_01728.Subcubes`.

## Main declarations

* **Event probabilities (`eventProb`)**:
  `Papers.arxiv_2306_01728.eventProb`, `Papers.arxiv_2306_01728.eventProb_def`,
  `Papers.arxiv_2306_01728.eventProb_nonneg`, `Papers.arxiv_2306_01728.eventProb_le_one`,
  `Papers.arxiv_2306_01728.eventProb_univ`, `Papers.arxiv_2306_01728.eventProb_empty`,
  `Papers.arxiv_2306_01728.eventProb_compl`, `Papers.arxiv_2306_01728.eventProb_mono`,
  `Papers.arxiv_2306_01728.eventProb_union_le`,
  `Papers.arxiv_2306_01728.eventProb_biUnion_finset_le`,
  `Papers.arxiv_2306_01728.eventProb_map`, `Papers.arxiv_2306_01728.eventProb_pure`,
  `Papers.arxiv_2306_01728.eventProb_le_of_toOuterMeasure_le`,
  `Papers.arxiv_2306_01728.toOuterMeasure_le_of_eventProb_le`,
  `Papers.arxiv_2306_01728.eventProb_bind`, `Papers.arxiv_2306_01728.eventProb_bind_le`.
* **Half-subgraphs and twisted hypercube helpers**:
  `Papers.arxiv_2306_01728.twistJoin_zero`,
  `Papers.arxiv_2306_01728.leftHalfGraph`, `Papers.arxiv_2306_01728.leftHalfGraph_def`,
  `Papers.arxiv_2306_01728.leftHalfGraph_adj`,
  `Papers.arxiv_2306_01728.leftHalfGraph_twistJoin`,
  `Papers.arxiv_2306_01728.rightHalfGraph`, `Papers.arxiv_2306_01728.rightHalfGraph_def`,
  `Papers.arxiv_2306_01728.rightHalfGraph_adj`,
  `Papers.arxiv_2306_01728.rightHalfGraph_twistJoin`,
  `Papers.arxiv_2306_01728.isTwistedHypercube_zero`,
  `Papers.arxiv_2306_01728.isTwistedHypercube_one_iff`,
  `Papers.arxiv_2306_01728.isTwistedHypercube_leftHalfGraph`,
  `Papers.arxiv_2306_01728.isTwistedHypercube_rightHalfGraph`.
* **Random twisted hypercube distributions and canonical examples**:
  `Papers.arxiv_2306_01728.twistedStepPMF`,
  `Papers.arxiv_2306_01728.twistedStepPMF_def`,
  `Papers.arxiv_2306_01728.twistedStepPMF_map`,
  `Papers.arxiv_2306_01728.mem_support_twistedStepPMF_iff`,
  `Papers.arxiv_2306_01728.toOuterMeasure_twistedStepPMF_map_apply`,
  `Papers.arxiv_2306_01728.leftHalfGraph_map_twistedStepPMF`,
  `Papers.arxiv_2306_01728.rightHalfGraph_map_twistedStepPMF`,
  `Papers.arxiv_2306_01728.pmf_fin_zero_eq_pure_bot`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.pmf_one`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.exists_step_of_pos`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.exists_step`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.isTwistedHypercube_of_mem_support`,
  `Papers.arxiv_2306_01728.duplicubeSeq`,
  `Papers.arxiv_2306_01728.isTwistedHypercubeSeq_duplicubeSeq`,
  `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq`,
  `Papers.arxiv_2306_01728.isTwistedHypercubeSeq_indepTwistedHypercubeSeq`.

## Source correspondence

* `arXiv:2306.01728v2` (`main.tex`, Section 1 & Section 2,
  lines 71–153):
  * Random twisted hypercube $\mathbf{G}_n$, random duplicube, and independent twisted hypercube
    (lines 75–82, 141–153): `SimpleGraph.twistJoin`, `SimpleGraph.IsTwistedHypercube`,
    `Papers.arxiv_2306_01728.twistedStepPMF`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq`,
    `Papers.arxiv_2306_01728.duplicubeSeq`,
    `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq`.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsTwistedHypercube twistJoin)
end SimpleGraph

namespace Papers.arxiv_2306_01728

open Finset Function SimpleGraph
open scoped ENNReal

/-! ### Real-valued event probabilities for `PMF` -/

section EventProb

/-- For any `PMF`, the outer measure of any set is at most `1`. -/
private theorem toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    ((p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))

/-- For any `PMF`, the outer measure of any set is finite (`≠ ⊤`). -/
private theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one p s)

/-- The outer measure of `Set.univ` under any `PMF` is `1`. -/
private theorem toOuterMeasure_univ {α : Type*} (p : PMF α) : p.toOuterMeasure Set.univ = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)

/-- Real-valued probability of a set `s : Set α` under a `PMF α`. -/
noncomputable def eventProb {α : Type*} (p : PMF α) (s : Set α) : ℝ := (p.toOuterMeasure s).toReal

/-- Definitional expansion of `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_def {α : Type*} (p : PMF α) (s : Set α) :
    eventProb p s = (p.toOuterMeasure s).toReal := (rfl)

/-- Every event probability is nonnegative. -/
theorem eventProb_nonneg {α : Type*} (p : PMF α) (s : Set α) : 0 ≤ eventProb p s :=
  ENNReal.toReal_nonneg

/-- Every event probability is at most `1`. -/
theorem eventProb_le_one {α : Type*} (p : PMF α) (s : Set α) : eventProb p s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one p s)

/-- The event probability of `Set.univ` is `1`. -/
@[simp] theorem eventProb_univ {α : Type*} (p : PMF α) : eventProb p Set.univ = 1 := by
  simp [eventProb_def, toOuterMeasure_univ]

/-- The event probability of `∅` is `0`. -/
@[simp] theorem eventProb_empty {α : Type*} (p : PMF α) : eventProb p ∅ = 0 := by
  simp [eventProb_def]

/-- Complement rule for `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_compl {α : Type*} (p : PMF α) (s : Set α) :
    eventProb p sᶜ = 1 - eventProb p s := by
  have hsum : p.toOuterMeasure sᶜ + p.toOuterMeasure s = 1 := by
    rw [p.toOuterMeasure_apply, p.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    have hfun : (fun x ↦ sᶜ.indicator (⇑p) x + s.indicator (⇑p) x) = ⇑p :=
      funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
    rw [hfun, p.tsum_coe]
  have hreal : eventProb p sᶜ + eventProb p s = 1 := by
    rw [eventProb_def, eventProb_def,
      ← ENNReal.toReal_add (toOuterMeasure_ne_top p sᶜ) (toOuterMeasure_ne_top p s), hsum,
      ENNReal.toReal_one]
  linarith

/-- Monotonicity of `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_mono {α : Type*} (p : PMF α) {s t : Set α} (hst : s ⊆ t) :
    eventProb p s ≤ eventProb p t :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top p t) (p.toOuterMeasure.mono hst)

/-- Binary union bound for `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_union_le {α : Type*} (p : PMF α) (s t : Set α) :
    eventProb p (s ∪ t) ≤ eventProb p s + eventProb p t := by
  have hle : p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t :=
    MeasureTheory.measure_union_le s t
  have hne : p.toOuterMeasure s + p.toOuterMeasure t ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top p s, toOuterMeasure_ne_top p t⟩
  exact (ENNReal.toReal_mono hne hle).trans_eq
    (ENNReal.toReal_add (toOuterMeasure_ne_top p s) (toOuterMeasure_ne_top p t))

/-- Finite union bound over a `Finset` for `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_biUnion_finset_le {α ι : Type*} (p : PMF α) (I : Finset ι) (s : ι → Set α) :
    eventProb p (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, eventProb p (s i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (eventProb_union_le p (s a) (⋃ i ∈ I, s i)).trans (by gcongr)

/-- Pushforward formula for `Papers.arxiv_2306_01728.eventProb` along `PMF.map`. -/
@[simp] theorem eventProb_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    eventProb (p.map f) s = eventProb p (f ⁻¹' s) := by
  rw [eventProb_def, PMF.toOuterMeasure_map_apply, eventProb_def]

/-- Event probability under `PMF.pure`. -/
@[simp] theorem eventProb_pure {α : Type*} (a : α) (s : Set α) :
    eventProb (PMF.pure a) s = by
      classical
      exact if a ∈ s then 1 else 0 := by
  classical
  rw [eventProb_def, PMF.toOuterMeasure_pure_apply]
  split_ifs <;> simp

/-- Converting an `ENNReal` outer-measure upper bound into an `eventProb` upper bound. -/
theorem eventProb_le_of_toOuterMeasure_le {α : Type*} (p : PMF α) (s : Set α) {r : ℝ}
    (hr : 0 ≤ r) (h : p.toOuterMeasure s ≤ ENNReal.ofReal r) : eventProb p s ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr h

/-- Converting an `eventProb` upper bound into an `ENNReal` outer-measure upper bound. -/
theorem toOuterMeasure_le_of_eventProb_le {α : Type*} (p : PMF α) (s : Set α) {r : ℝ}
    (h : eventProb p s ≤ r) : p.toOuterMeasure s ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top p s)]
  exact ENNReal.ofReal_le_ofReal h

/-- Law of total probability for `eventProb (p.bind f) s`. -/
theorem eventProb_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (s : Set β) :
    eventProb (p.bind f) s = ∑' a, (p a).toReal * eventProb (f a) s := by
  rw [eventProb_def, PMF.toOuterMeasure_bind_apply]
  have hne : ∀ a, p a * (f a).toOuterMeasure s ≠ ⊤ := fun a ↦
    ENNReal.mul_ne_top (p.apply_ne_top a) (toOuterMeasure_ne_top (f a) s)
  rw [ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun a ↦ by rw [ENNReal.toReal_mul, eventProb_def]

/-- Uniform conditional upper bound on `eventProb (p.bind f) s`. -/
theorem eventProb_bind_le {α β : Type*} (p : PMF α) (f : α → PMF β) (s : Set β) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ a ∈ p.support, eventProb (f a) s ≤ r) :
    eventProb (p.bind f) s ≤ r := by
  refine eventProb_le_of_toOuterMeasure_le (p.bind f) s hr ?_
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    ∑' a, p a * (f a).toOuterMeasure s ≤ ∑' a, p a * ENNReal.ofReal r := by
      refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
      by_cases ha : a ∈ p.support
      · have hle := toOuterMeasure_le_of_eventProb_le (f a) s (h a ha); gcongr
      · simp [(p.apply_eq_zero_iff a).mpr ha]
    _ = ENNReal.ofReal r := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

end EventProb

/-! ### Half-subgraphs and low-dimensional `twistJoin` / `IsTwistedHypercube` API -/

section Gluing

/-- At dimension `0`, every `SimpleGraph.twistJoin` equals the complete graph `K₂` (`⊤`). -/
@[simp] theorem twistJoin_zero (G₀ G₁ : SimpleGraph (Fin 0 → Bool))
    (μ : (Fin 0 → Bool) ≃ (Fin 0 → Bool)) : twistJoin G₀ G₁ μ = ⊤ := by
  ext u v
  rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v]
  have hinit : Fin.init u = Fin.init v := Subsingleton.elim _ _
  rw [hinit, top_adj]
  cases u (Fin.last 0) <;> cases v (Fin.last 0)
  · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_false]
    exact iff_of_false (G₀.loopless.irrefl _) (not_not.mpr rfl)
  · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_false_true]
    refine iff_of_true (Subsingleton.elim _ _) fun h ↦ Bool.false_ne_true ?_
    have hc := congrFun h (Fin.last 0)
    rwa [Fin.snoc_last, Fin.snoc_last] at hc
  · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_true_false]
    refine iff_of_true (Subsingleton.elim _ _) fun h ↦ Bool.false_ne_true ?_
    have hc := congrFun h (Fin.last 0)
    rw [Fin.snoc_last, Fin.snoc_last] at hc
    exact hc.symm
  · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_true]
    exact iff_of_false (G₁.loopless.irrefl _) (not_not.mpr rfl)

/-- The `false`-half subgraph of `G : SimpleGraph (Fin (n + 1) → Bool)` on `Fin n → Bool`. -/
def leftHalfGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    SimpleGraph (Fin n → Bool) := G.comap (fun x ↦ Fin.snoc x false)

/-- Definitional expansion of `Papers.arxiv_2306_01728.leftHalfGraph`. -/
theorem leftHalfGraph_def {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    leftHalfGraph G = G.comap (fun x ↦ Fin.snoc x false) := (rfl)

/-- Adjacency characterization of `Papers.arxiv_2306_01728.leftHalfGraph`. -/
@[simp, grind =] theorem leftHalfGraph_adj {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool))
    (x y : Fin n → Bool) :
    (leftHalfGraph G).Adj x y ↔ G.Adj (Fin.snoc x false) (Fin.snoc y false) := Iff.rfl

/-- Taking `leftHalfGraph` of a `SimpleGraph.twistJoin` recovers `G₀`. -/
@[simp] theorem leftHalfGraph_twistJoin {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) : leftHalfGraph (twistJoin G₀ G₁ μ) = G₀ := by
  ext x y; simp

/-- The `true`-half subgraph of `G : SimpleGraph (Fin (n + 1) → Bool)` on `Fin n → Bool`. -/
def rightHalfGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    SimpleGraph (Fin n → Bool) := G.comap (fun x ↦ Fin.snoc x true)

/-- Definitional expansion of `Papers.arxiv_2306_01728.rightHalfGraph`. -/
theorem rightHalfGraph_def {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    rightHalfGraph G = G.comap (fun x ↦ Fin.snoc x true) := (rfl)

/-- Adjacency characterization of `Papers.arxiv_2306_01728.rightHalfGraph`. -/
@[simp, grind =] theorem rightHalfGraph_adj {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool))
    (x y : Fin n → Bool) :
    (rightHalfGraph G).Adj x y ↔ G.Adj (Fin.snoc x true) (Fin.snoc y true) := Iff.rfl

/-- Taking `rightHalfGraph` of a `SimpleGraph.twistJoin` recovers `G₁`. -/
@[simp] theorem rightHalfGraph_twistJoin {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) : rightHalfGraph (twistJoin G₀ G₁ μ) = G₁ := by
  ext x y; simp

/-- Every simple graph on `Fin 0 → Bool` is a `0`-dimensional twisted hypercube. -/
theorem isTwistedHypercube_zero (G : SimpleGraph (Fin 0 → Bool)) :
    SimpleGraph.IsTwistedHypercube G := by
  rw [PaperLib.SimpleGraph.isTwistedHypercube_zero_iff]
  ext x y
  simp [Subsingleton.elim x y]

/-- A `1`-dimensional graph on `Fin 1 → Bool` is a twisted hypercube iff it is `K₂` (`⊤`). -/
@[simp, grind =] theorem isTwistedHypercube_one_iff (G : SimpleGraph (Fin 1 → Bool)) :
    SimpleGraph.IsTwistedHypercube G ↔ G = ⊤ :=
  ⟨fun h ↦ by
    obtain ⟨G₀, G₁, μ, _, _, rfl⟩ := (PaperLib.SimpleGraph.isTwistedHypercube_succ_iff G).mp h
    exact twistJoin_zero G₀ G₁ μ,
   fun h ↦ h ▸ (twistJoin_zero ⊥ ⊥ (Equiv.refl _)).symm ▸
     PaperLib.SimpleGraph.isTwistedHypercube_twistJoin (Equiv.refl _)
       (isTwistedHypercube_zero ⊥) (isTwistedHypercube_zero ⊥)⟩

/-- The `false`-half of a twisted hypercube is a twisted hypercube. -/
theorem isTwistedHypercube_leftHalfGraph {n : ℕ} {G : SimpleGraph (Fin (n + 1) → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) :
    SimpleGraph.IsTwistedHypercube (leftHalfGraph G) := by
  obtain ⟨G₀, G₁, μ, h₀, _, rfl⟩ := (PaperLib.SimpleGraph.isTwistedHypercube_succ_iff G).mp hG
  simpa using h₀

/-- The `true`-half of a twisted hypercube is a twisted hypercube. -/
theorem isTwistedHypercube_rightHalfGraph {n : ℕ} {G : SimpleGraph (Fin (n + 1) → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) :
    SimpleGraph.IsTwistedHypercube (rightHalfGraph G) := by
  obtain ⟨G₀, G₁, μ, _, h₁, rfl⟩ := (PaperLib.SimpleGraph.isTwistedHypercube_succ_iff G).mp hG
  simpa using h₁

end Gluing

/-! ### Random twisted hypercube distributions and canonical models -/

section Distributions

/-- One recursive random step: given a joint distribution `ν` on `(G₀, G₁)`, sample a uniform
independent permutation `π` and return `twistJoin p.1 p.2 π`. -/
noncomputable def twistedStepPMF {n : ℕ}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool))) :
    PMF (SimpleGraph (Fin (n + 1) → Bool)) :=
  ν.bind fun p ↦ (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map fun π ↦
    twistJoin p.1 p.2 π

/-- Definitional expansion of `Papers.arxiv_2306_01728.twistedStepPMF`. -/
theorem twistedStepPMF_def {n : ℕ}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool))) :
    twistedStepPMF ν =
      ν.bind fun p ↦ (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map fun π ↦
        twistJoin p.1 p.2 π := (rfl)

/-- Pushforward of `Papers.arxiv_2306_01728.twistedStepPMF` along any function `f`. -/
theorem twistedStepPMF_map {n : ℕ} {β : Type*}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)))
    (f : SimpleGraph (Fin (n + 1) → Bool) → β) :
    (twistedStepPMF ν).map f =
      ν.bind fun p ↦ (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map fun π ↦
        f (twistJoin p.1 p.2 π) := by
  rw [twistedStepPMF_def, PMF.map_bind]
  exact congrArg (ν.bind ·) (funext fun _ ↦ PMF.map_comp _ _ _)

/-- Support characterization for `Papers.arxiv_2306_01728.twistedStepPMF`. -/
theorem mem_support_twistedStepPMF_iff {n : ℕ}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)))
    (G : SimpleGraph (Fin (n + 1) → Bool)) :
    G ∈ (twistedStepPMF ν).support ↔ ∃ p ∈ ν.support, ∃ π, G = twistJoin p.1 p.2 π := by
  rw [twistedStepPMF_def, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨p, hp, hG⟩
    obtain ⟨π, _, hπ⟩ := (PMF.mem_support_map_iff _ _ _).mp hG
    exact ⟨p, hp, π, hπ.symm⟩
  · rintro ⟨p, hp, π, rfl⟩
    refine ⟨p, hp, (PMF.mem_support_map_iff _ _ _).mpr ⟨π, ?_, rfl⟩⟩
    rw [PMF.support_uniformFintype]
    exact Set.mem_univ π

/-- Outer measure evaluation of a pushforward of `Papers.arxiv_2306_01728.twistedStepPMF`. -/
theorem toOuterMeasure_twistedStepPMF_map_apply {n : ℕ} {β : Type*}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)))
    (f : SimpleGraph (Fin (n + 1) → Bool) → β) (s : Set β) :
    ((twistedStepPMF ν).map f).toOuterMeasure s =
      ∑' p, ν p *
        ((PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map fun π ↦
          f (twistJoin p.1 p.2 π)).toOuterMeasure s := by
  rw [twistedStepPMF_map, PMF.toOuterMeasure_bind_apply]

/-- The `leftHalfGraph` marginal of `twistedStepPMF ν` equals `ν.map Prod.fst`. -/
@[simp] theorem leftHalfGraph_map_twistedStepPMF {n : ℕ}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool))) :
    (twistedStepPMF ν).map leftHalfGraph = ν.map Prod.fst := by
  rw [twistedStepPMF_map]
  simp_rw [leftHalfGraph_twistJoin]
  have hconst : (fun p : SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool) ↦
      (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map (fun _ ↦ p.1)) =
      PMF.pure ∘ Prod.fst :=
    funext fun p ↦ PMF.map_const (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))) p.1
  rw [hconst]; rfl

/-- The `rightHalfGraph` marginal of `twistedStepPMF ν` equals `ν.map Prod.snd`. -/
@[simp] theorem rightHalfGraph_map_twistedStepPMF {n : ℕ}
    (ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool))) :
    (twistedStepPMF ν).map rightHalfGraph = ν.map Prod.snd := by
  rw [twistedStepPMF_map]
  simp_rw [rightHalfGraph_twistJoin]
  have hconst : (fun p : SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool) ↦
      (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map (fun _ ↦ p.2)) =
      PMF.pure ∘ Prod.snd :=
    funext fun p ↦ PMF.map_const (PMF.uniformFintype (Equiv.Perm (Fin n → Bool))) p.2
  rw [hconst]; rfl

/-- Every probability mass function on `SimpleGraph (Fin 0 → Bool)` is `PMF.pure ⊥`. -/
theorem pmf_fin_zero_eq_pure_bot (p : PMF (SimpleGraph (Fin 0 → Bool))) : p = PMF.pure ⊥ := by
  have hsub : ∀ G₁ G₂ : SimpleGraph (Fin 0 → Bool), G₁ = G₂ := fun G₁ G₂ ↦ by
    ext x y; rw [Subsingleton.elim x y]; simp
  have hpbot : p ⊥ = 1 := by
    have hsum := p.tsum_coe
    rwa [tsum_eq_single (⊥ : SimpleGraph (Fin 0 → Bool)) fun G hG ↦ (hG (hsub G ⊥)).elim] at hsum
  ext G; rw [hsub G ⊥, hpbot, PMF.pure_apply_self]

/-- Predicate characterizing a sequence of random twisted hypercube distributions $\mathbf{G}_n$:
$\mathbf{G}_1 = K_2$ deterministically, and $\mathbf{G}_{n+1}$ ($n \ge 1$) is obtained from a
joint distribution $\nu$ with both marginals equal to $\mathbf{G}_n$ by adding an independent
uniform random perfect matching. -/
def IsTwistedHypercubeSeq (μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))) : Prop :=
  μ 1 = PMF.pure ⊤ ∧
    ∀ n : ℕ, 1 ≤ n →
      ∃ ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)),
        ν.map Prod.fst = μ n ∧ ν.map Prod.snd = μ n ∧ μ (n + 1) = twistedStepPMF ν

/-- Definitional expansion of `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq`. -/
theorem isTwistedHypercubeSeq_def (μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))) :
    IsTwistedHypercubeSeq μ =
      (μ 1 = PMF.pure ⊤ ∧
        ∀ n : ℕ, 1 ≤ n →
          ∃ ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)),
            ν.map Prod.fst = μ n ∧ ν.map Prod.snd = μ n ∧ μ (n + 1) = twistedStepPMF ν) := (rfl)

/-- At `n = 1`, any twisted hypercube sequence equals `PMF.pure ⊤`. -/
theorem IsTwistedHypercubeSeq.pmf_one {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))}
    (hμ : IsTwistedHypercubeSeq μ) : μ 1 = PMF.pure ⊤ := hμ.1

/-- Recursive step property for `n ≥ 1` in a twisted hypercube sequence. -/
theorem IsTwistedHypercubeSeq.exists_step_of_pos {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))}
    (hμ : IsTwistedHypercubeSeq μ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)),
      ν.map Prod.fst = μ n ∧ ν.map Prod.snd = μ n ∧ μ (n + 1) = twistedStepPMF ν :=
  hμ.2 n hn

/-- Unconditional recursive step property for all `n : ℕ` (including `n = 0`). -/
theorem IsTwistedHypercubeSeq.exists_step {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))}
    (hμ : IsTwistedHypercubeSeq μ) (n : ℕ) :
    ∃ ν : PMF (SimpleGraph (Fin n → Bool) × SimpleGraph (Fin n → Bool)),
      ν.map Prod.fst = μ n ∧ ν.map Prod.snd = μ n ∧ μ (n + 1) = twistedStepPMF ν := by
  rcases n with _ | n
  · refine ⟨PMF.pure (⊥, ⊥), ?_, ?_, ?_⟩
    · rw [PMF.pure_map, pmf_fin_zero_eq_pure_bot (μ 0)]
    · rw [PMF.pure_map, pmf_fin_zero_eq_pure_bot (μ 0)]
    · rw [hμ.pmf_one, twistedStepPMF_def, PMF.pure_bind]
      simp_rw [twistJoin_zero]
      exact (PMF.map_const (PMF.uniformFintype (Equiv.Perm (Fin 0 → Bool))) ⊤).symm
  · exact hμ.exists_step_of_pos (Nat.succ_le_succ (Nat.zero_le n))

/-- Every graph in the support of `μ n` satisfies `SimpleGraph.IsTwistedHypercube`. -/
theorem IsTwistedHypercubeSeq.isTwistedHypercube_of_mem_support
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ) :
    ∀ n G, G ∈ (μ n).support → SimpleGraph.IsTwistedHypercube G := by
  intro n
  induction n with
  | zero => intro G _; exact isTwistedHypercube_zero G
  | succ n ih =>
    intro G hG
    obtain ⟨ν, hfst, hsnd, hstep⟩ := hμ.exists_step n
    rw [hstep, mem_support_twistedStepPMF_iff] at hG
    obtain ⟨p, hp, π, rfl⟩ := hG
    exact PaperLib.SimpleGraph.isTwistedHypercube_twistJoin π
      (ih p.1 (hfst ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩))
      (ih p.2 (hsnd ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩))

/-- The **random duplicube** model: uses two identical copies `(G, G)` at each step. -/
noncomputable def duplicubeSeq : ∀ n, PMF (SimpleGraph (Fin n → Bool))
  | 0 => PMF.pure ⊥
  | n + 1 => twistedStepPMF ((duplicubeSeq n).map fun G ↦ (G, G))

/-- Boundary value of `duplicubeSeq` at `n = 0`. -/
@[simp] theorem duplicubeSeq_zero : duplicubeSeq 0 = PMF.pure ⊥ := (rfl)

/-- Recursive step formula for `duplicubeSeq`. -/
theorem duplicubeSeq_succ (n : ℕ) :
    duplicubeSeq (n + 1) = twistedStepPMF ((duplicubeSeq n).map fun G ↦ (G, G)) := (rfl)

/-- Boundary value of `duplicubeSeq` at `n = 1`. -/
@[simp] theorem duplicubeSeq_one : duplicubeSeq 1 = PMF.pure ⊤ := by
  rw [duplicubeSeq_succ, duplicubeSeq_zero, PMF.pure_map, twistedStepPMF_def, PMF.pure_bind]
  simp_rw [twistJoin_zero]
  exact PMF.map_const (PMF.uniformFintype (Equiv.Perm (Fin 0 → Bool))) ⊤

/-- `Papers.arxiv_2306_01728.duplicubeSeq` satisfies `IsTwistedHypercubeSeq`. -/
theorem isTwistedHypercubeSeq_duplicubeSeq : IsTwistedHypercubeSeq duplicubeSeq := by
  refine ⟨duplicubeSeq_one, fun n _ ↦ ⟨(duplicubeSeq n).map fun G ↦ (G, G), ?_, ?_, rfl⟩⟩
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact PMF.map_id _

/-- The **independent twisted hypercube** model: samples the two copies independently. -/
noncomputable def indepTwistedHypercubeSeq : ∀ n, PMF (SimpleGraph (Fin n → Bool))
  | 0 => PMF.pure ⊥
  | n + 1 =>
    twistedStepPMF
      ((indepTwistedHypercubeSeq n).bind fun G₀ ↦
        (indepTwistedHypercubeSeq n).map fun G₁ ↦ (G₀, G₁))

/-- Boundary value of `indepTwistedHypercubeSeq` at `n = 0`. -/
@[simp] theorem indepTwistedHypercubeSeq_zero : indepTwistedHypercubeSeq 0 = PMF.pure ⊥ := (rfl)

/-- Recursive step formula for `indepTwistedHypercubeSeq`. -/
theorem indepTwistedHypercubeSeq_succ (n : ℕ) :
    indepTwistedHypercubeSeq (n + 1) =
      twistedStepPMF
        ((indepTwistedHypercubeSeq n).bind fun G₀ ↦
          (indepTwistedHypercubeSeq n).map fun G₁ ↦ (G₀, G₁)) := (rfl)

/-- Boundary value of `indepTwistedHypercubeSeq` at `n = 1`. -/
@[simp] theorem indepTwistedHypercubeSeq_one : indepTwistedHypercubeSeq 1 = PMF.pure ⊤ := by
  rw [indepTwistedHypercubeSeq_succ, indepTwistedHypercubeSeq_zero, PMF.pure_bind,
    PMF.pure_map, twistedStepPMF_def, PMF.pure_bind]
  simp_rw [twistJoin_zero]
  exact PMF.map_const (PMF.uniformFintype (Equiv.Perm (Fin 0 → Bool))) ⊤

/-- `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq` satisfies `IsTwistedHypercubeSeq`. -/
theorem isTwistedHypercubeSeq_indepTwistedHypercubeSeq :
    IsTwistedHypercubeSeq indepTwistedHypercubeSeq := by
  refine ⟨indepTwistedHypercubeSeq_one, fun n _ ↦
    ⟨(indepTwistedHypercubeSeq n).bind fun G₀ ↦
        (indepTwistedHypercubeSeq n).map fun G₁ ↦ (G₀, G₁), ?_, ?_, rfl⟩⟩
  · rw [PMF.map_bind]
    have hconst : (fun G₀ : SimpleGraph (Fin n → Bool) ↦
        ((indepTwistedHypercubeSeq n).map fun G₁ ↦ (G₀, G₁)).map Prod.fst) = PMF.pure := by
      funext G₀; rw [PMF.map_comp]; exact PMF.map_const _ G₀
    rw [hconst, PMF.bind_pure]
  · rw [PMF.map_bind]
    have hid : (fun G₀ : SimpleGraph (Fin n → Bool) ↦
        ((indepTwistedHypercubeSeq n).map fun G₁ ↦ (G₀, G₁)).map Prod.snd) =
        fun _ ↦ indepTwistedHypercubeSeq n := by
      funext G₀; rw [PMF.map_comp]; exact PMF.map_id _
    rw [hid, PMF.bind_const]

end Distributions

end Papers.arxiv_2306_01728
