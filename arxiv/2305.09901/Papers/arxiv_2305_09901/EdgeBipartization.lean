module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import Papers.arxiv_2305_09901.Optimization
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Minimum Edge-Deletion Graph Bipartization Complexity

Formalizes Minimum Edge-Deletion Graph Bipartization (`EdgeBipartizationInstance`,
`edgeBipartizationLanguage`), its equivalence with `minEdgeDeletionBipartite G ≤ k`, membership
in `Computability.InNP` via bounded `ArrayMachine` combinators, and the polynomial-time
Garey–Johnson–Stockmeyer (1976) Karp reduction `threeSATToEdgeBipartization` from 3-SAT, proving
unconditional $\mathrm{NP}$-completeness (`edgeBipartizationLanguage_isNPComplete`).

## Main declarations

- **Carrier & language**: `EdgeBipartizationInstance`, `encodeEdgeBipartization`,
  `encodeEdgeBipartization_injective`, `edgeBipartizationLanguage`,
  `mem_edgeBipartizationLanguage_iff_minEdgeDeletionBipartite_le`.
- **$\mathrm{NP}$ membership & completeness**: `edgeBipartizationLanguage_inNP`,
  `threeSATToEdgeBipartization`, `threeSATToEdgeBipartization_mem_iff`,
  `computableInPolyTime_threeSATToEdgeBipartization`,
  `polyTimeManyOneReducible_threeSAT_edgeBipartization`,
  `edgeBipartizationLanguage_isNPHard`, `edgeBipartizationLanguage_isNPComplete`.

## Source correspondence

- `problem_formulation.tex` (Section 3, `arXiv:2305.09901v1`):
  minimum edge-deletion graph bipartization reduced to polynomial zonotope intersection (Theorem 1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_09901

open Computability

/-! ### Section 1: Carrier, Encoding, Decision Language, and Characterization -/

/-- Canonical carrier for Minimum Edge-Deletion Graph Bipartization: a finite simple graph
`G : SimpleGraph.FinGraph` paired with an edge-deletion budget `k : ℕ`. -/
abbrev EdgeBipartizationInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : EdgeBipartizationInstance`, pairing the
row-major adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeEdgeBipartization : EdgeBipartizationInstance → List (Bool ⊕ Unit) :=
  Computability.encodeIndependentSet

lemma encodeEdgeBipartization_def (I : EdgeBipartizationInstance) :
    encodeEdgeBipartization I = Computability.encodeIndependentSet I := rfl

@[simp, grind =] lemma encodeEdgeBipartization_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeEdgeBipartization (G, k) = (SimpleGraph.encodeFinGraph G).map Sum.inl ++
      (unaryUnit k).map Sum.inr := Computability.encodeIndependentSet_apply G k

@[simp, grind =] lemma length_encodeEdgeBipartization (I : EdgeBipartizationInstance) :
    (encodeEdgeBipartization I).length = I.1.1 * I.1.1 + I.2 :=
  Computability.length_encodeIndependentSet I

/-- `encodeEdgeBipartization` is injective on `EdgeBipartizationInstance`. -/
theorem encodeEdgeBipartization_injective : Function.Injective encodeEdgeBipartization :=
  Computability.encodeIndependentSet_injective

/-- The canonical Minimum Edge-Deletion Graph Bipartization language: pairs `(⟨n, G⟩, k)` such
that `G` becomes bipartite after deleting at most `k` edges. -/
def edgeBipartizationLanguage : Set EdgeBipartizationInstance :=
  {I | let _ := Classical.decRel I.1.2.Adj
       ∃ F : Finset (Sym2 (Fin I.1.1)), F ⊆ I.1.2.edgeFinset ∧
         (I.1.2.deleteEdges (F : Set (Sym2 (Fin I.1.1)))).IsBipartite ∧ F.card ≤ I.2}

lemma edgeBipartizationLanguage_def : edgeBipartizationLanguage =
    {I : EdgeBipartizationInstance | let _ := Classical.decRel I.1.2.Adj
     ∃ F : Finset (Sym2 (Fin I.1.1)), F ⊆ I.1.2.edgeFinset ∧
       (I.1.2.deleteEdges (F : Set (Sym2 (Fin I.1.1)))).IsBipartite ∧ F.card ≤ I.2} := rfl

@[simp, grind =] lemma mem_edgeBipartizationLanguage_iff {I : EdgeBipartizationInstance} :
    I ∈ edgeBipartizationLanguage ↔ let _ := Classical.decRel I.1.2.Adj
      ∃ F : Finset (Sym2 (Fin I.1.1)), F ⊆ I.1.2.edgeFinset ∧
        (I.1.2.deleteEdges (F : Set (Sym2 (Fin I.1.1)))).IsBipartite ∧ F.card ≤ I.2 := Iff.rfl

private lemma bot_isBipartite_aux (n : ℕ) : (⊥ : SimpleGraph (Fin n)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ h.elim⟩

/-- Equivalence between `I ∈ edgeBipartizationLanguage` and `minEdgeDeletionBipartite I.1.2 ≤ I.2`.
-/
theorem mem_edgeBipartizationLanguage_iff_minEdgeDeletionBipartite_le
    (I : EdgeBipartizationInstance) :
    let _ := Classical.decRel I.1.2.Adj
    I ∈ edgeBipartizationLanguage ↔ minEdgeDeletionBipartite I.1.2 ≤ I.2 := by
  let _ := Classical.decRel I.1.2.Adj; rw [mem_edgeBipartizationLanguage_iff]; constructor
  · rintro ⟨F, hF_sub, hbip, hcard⟩; exact (Nat.sInf_le (s := {k : ℕ | ∃ F : Finset
      (Sym2 (Fin I.1.1)), F ⊆ I.1.2.edgeFinset ∧ (I.1.2.deleteEdges
      (F : Set (Sym2 (Fin I.1.1)))).IsBipartite ∧ F.card = k}) ⟨F, hF_sub, hbip, rfl⟩).trans hcard
  · intro hle; have hne : {k : ℕ | ∃ F : Finset (Sym2 (Fin I.1.1)), F ⊆ I.1.2.edgeFinset ∧
        (I.1.2.deleteEdges (F : Set (Sym2 (Fin I.1.1)))).IsBipartite ∧ F.card = k}.Nonempty :=
      ⟨_, I.1.2.edgeFinset, Finset.Subset.rfl, by simpa using bot_isBipartite_aux I.1.1, rfl⟩
    obtain ⟨F, hF_sub, hbip, hcard⟩ := Nat.sInf_mem hne; exact ⟨F, hF_sub, hbip, hcard.le.trans hle⟩

/-! ### Section 2: Local `ArrayMachine` Combinators and $\mathrm{NP}$ Membership -/

section LocalCombinators
private abbrev Poly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :=
  ComputableInPolyTime ea eb f
private abbrev PolyN {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) := Poly ea unaryUnit f
private abbrev PolyB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) := Poly ea encodeBool f
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : Poly ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : Poly ea id f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def, getElem?_flatMap_const (m := G.1)
    (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private lemma count_monoEdges_eq (G : SimpleGraph.FinGraph) (c : Fin G.1 → Bool)
    (w : List Bool) (hw : ∀ u : Fin G.1, w.getD u.1 false = c u) :
    let _ := Classical.decRel G.2.Adj
    ((List.range (G.1 * G.1)).filter fun idx ↦
      decide (idx / G.1 < idx % G.1) && (SimpleGraph.encodeFinGraph G).getD idx false &&
        (w.getD (idx / G.1) false == w.getD (idx % G.1) false)).length =
      ((orderedEdges G.2).filter fun p ↦ c p.1 == c p.2).card := by
  let _ := Classical.decRel G.2.Adj
  let P : ℕ → Bool := fun idx ↦ decide (idx / G.1 < idx % G.1) &&
    (SimpleGraph.encodeFinGraph G).getD idx false &&
    (w.getD (idx / G.1) false == w.getD (idx % G.1) false)
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter P List.nodup_range),
    show ((List.range (G.1 * G.1)).filter P).toFinset =
      (Finset.range (G.1 * G.1)).filter (fun idx ↦ P idx = true) by ext idx; simp]
  refine Finset.card_bij (fun idx hidx ↦
    have hlt : idx < G.1 * G.1 := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
    have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hlt
    (⟨idx / G.1, Nat.div_lt_of_lt_mul hlt⟩, ⟨idx % G.1, Nat.mod_lt idx hpos⟩)) ?_ ?_ ?_
  · intro idx hidx
    have hlt : idx < G.1 * G.1 := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
    have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hlt
    have hu := Nat.div_lt_of_lt_mul hlt; have hv := Nat.mod_lt idx hpos
    have hp : P idx = true := (Finset.mem_filter.mp hidx).2
    simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hbit := encodeFinGraph_getD_entry G ⟨idx / G.1, hu⟩ ⟨idx % G.1, hv⟩
    change (SimpleGraph.encodeFinGraph G).getD ((idx / G.1) * G.1 + idx % G.1) false = _ at hbit
    rw [show (idx / G.1) * G.1 + idx % G.1 = idx by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx G.1, hp.1.2] at hbit
    rw [Finset.mem_filter, mem_orderedEdges_iff]; exact ⟨⟨hp.1.1, of_decide_eq_true hbit.symm⟩,
      by rw [← hw ⟨idx / G.1, hu⟩, ← hw ⟨idx % G.1, hv⟩]; exact hp.2⟩
  · intro idx₁ _ idx₂ _ heq; have h1 : idx₁ / G.1 = idx₂ / G.1 := congrArg (fun p ↦ p.1.1) heq
    have h2 : idx₁ % G.1 = idx₂ % G.1 := congrArg (fun p ↦ p.2.1) heq
    rw [← Nat.div_add_mod idx₁ G.1, ← Nat.div_add_mod idx₂ G.1, h1, h2]
  · rintro ⟨u, v⟩ huv; rw [Finset.mem_filter, mem_orderedEdges_iff] at huv; rcases huv with
      ⟨⟨huv_lt, hadjG⟩, hcol⟩
    have hpos : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le u.1) u.2; let idx := u.1 * G.1 + v.1
    have hidx_lt : idx < G.1 * G.1 := by
      have : (u.1 + 1) * G.1 ≤ G.1 * G.1 := Nat.mul_le_mul_right G.1 u.2
      rw [Nat.add_one_mul] at this; omega
    have hidx_eq : idx = v.1 + G.1 * u.1 := by simp [idx, Nat.mul_comm, Nat.add_comm]
    have hdiv : idx / G.1 = u.1 := by
      rw [hidx_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt v.2, zero_add]
    have hmod : idx % G.1 = v.1 := by rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
    have hbit := encodeFinGraph_getD_entry G u v
    change (SimpleGraph.encodeFinGraph G).getD idx false = _ at hbit
    refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, ?_⟩,
      Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
    simp only [P, hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨huv_lt, by rw [hbit]; exact decide_eq_true hadjG⟩, by rw [hw u, hw v]; exact hcol⟩

/-- `edgeBipartizationLanguage` belongs to `Computability.InNP encodeEdgeBipartization`. -/
theorem edgeBipartizationLanguage_inNP :
    InNP encodeEdgeBipartization edgeBipartizationLanguage := by
  let enc := encodeProdList encodeEdgeBipartization (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  have hG := computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit
  have hn0 : PolyN encodeEdgeBipartization (fun I ↦ I.1.1) :=
    (hG.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hbits : Poly enc (id : List Bool → List Bool)
      (fun p : EdgeBipartizationInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp hG).comp ((computableInPolyTime_id _).reencode fun _ ↦ rfl)
  have hn : PolyN enc (fun p : EdgeBipartizationInstance × List Bool ↦ p.1.1.1) := pfst.comp hn0
  have hqN : PolyN encI (fun q : (EdgeBipartizationInstance × List Bool) × ℕ ↦ q.1.1.1.1) :=
    pfst.comp hn
  have hqW : Poly encI (id : List Bool → List Bool) (fun q : (EdgeBipartizationInstance × List
    Bool) × ℕ
      ↦ q.1.2) := pfst.comp psnd
  have hqU := pdiv (psnd : PolyN encI Prod.snd) hqN
  have hqV := pmod (psnd : PolyN encI Prod.snd) hqN
  have hpred := ((plt hqU hqV).and (pgetD (pfst.comp hbits) psnd)).and
    ((pgetD hqW hqU).beq_bool (pgetD hqW hqV))
  refine inNP_iff.mpr ⟨Polynomial.X, _, ple ((pmul hn hn).count_lt hpred)
    (pfst.comp (computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit)), fun I ↦ ?_⟩
  let _ := Classical.decRel I.1.2.Adj
  have hchar := mem_edgeBipartizationLanguage_iff_minEdgeDeletionBipartite_le I
  dsimp only at hchar; rw [hchar, minEdgeDeletionBipartite_le_iff_exists_coloring]
  simp only [Polynomial.eval_X, decide_eq_true_eq]; constructor
  · rintro ⟨c, hc⟩; let w : List Bool := (List.finRange I.1.1).map c
    refine ⟨w, by simp only [w, List.length_map, List.length_finRange,
      length_encodeEdgeBipartization]; have := Nat.le_mul_self I.1.1; omega, ?_⟩
    dsimp only [Function.comp_apply]; rw [count_monoEdges_eq I.1 c w fun u ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp]; exact hc
  · rintro ⟨w, _, hw⟩; dsimp only [Function.comp_apply] at hw; exact ⟨fun u ↦ w.getD u.1 false,
      (count_monoEdges_eq I.1 (fun u ↦ w.getD u.1 false) w fun _ ↦ rfl).symm.trans_le hw⟩

/-! ### Section 3: Garey–Johnson–Stockmeyer (1976) Karp Reduction from 3-SAT -/

/-- Variable index of the `r`-th literal slot (`0 ≤ r < 3`) in clause `j` of `Φ`. -/
def ebSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

/-- Boolean polarity (`true` = positive) of the `r`-th literal slot in clause `j` of `Φ`. -/
def ebSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private lemma ebSlotVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length) (r : ℕ) :
    ebSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0
  · simp [ebSlotVar, hr0, hj]
  · by_cases hr1 : r = 1 <;> simp [ebSlotVar, hr0, hr1, hj]

private lemma ebClause_satisfies_of_slot {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨ebSlotVar Φ j r, ebSlotVar_lt hj r⟩ = ebSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]; by_cases hr0 : r = 0
  · exact Or.inl (by simpa [ebSlotVar, ebSlotPol, hr0, hj] using h)
  · by_cases hr1 : r = 1 <;>
    [exact Or.inr (Or.inl (by simpa [ebSlotVar, ebSlotPol, hr0, hr1, hj] using h));
     exact Or.inr (Or.inr (by simpa [ebSlotVar, ebSlotPol, hr0, hr1, hj] using h))]

private lemma ebExists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool} (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨ebSlotVar Φ j r.1, ebSlotVar_lt hj r.1⟩ = ebSlotPol Φ j r.1 := by
  rw [ThreeSATClause.satisfies_iff] at hsat; rcases hsat with h | h | h <;>
    [exact ⟨0, by simpa [ebSlotVar, ebSlotPol, hj] using h⟩;
     exact ⟨1, by simpa [ebSlotVar, ebSlotPol, hj] using h⟩;
     exact ⟨2, by simpa [ebSlotVar, ebSlotPol, hj] using h⟩]

/-- Weight parameter `4 * m + 1` in the Garey–Johnson–Stockmeyer reduction. -/
def ebWeight (Φ : ThreeSATInstance) : ℕ := 4 * Φ.clauses.length + 1
/-- Non-clause vertex count `1 + 2 * n * (4 * m + 1)` in the Garey–Johnson–Stockmeyer graph. -/
def ebBase (Φ : ThreeSATInstance) : ℕ := 1 + 2 * Φ.numVars * ebWeight Φ
/-- Total vertex count `1 + 2 * n * (4 * m + 1) + 6 * m` of `threeSATToEdgeBipartization Φ`. -/
def ebVerts (Φ : ThreeSATInstance) : ℕ := ebBase Φ + 6 * Φ.clauses.length

private lemma two_mul_add_lt {i n u W : ℕ} (hi : i < n) (hu : u < W) :
    2 * i * W + u < 2 * n * W := by
  have : (2 * i + 1) * W ≤ 2 * n * W := Nat.mul_le_mul_right W (by omega)
  rw [Nat.add_one_mul] at this; omega
private lemma two_mul_add_add_lt {i n u W : ℕ} (hi : i < n) (hu : u < W) :
    2 * i * W + W + u < 2 * n * W := by
  have : (2 * i + 2) * W ≤ 2 * n * W := Nat.mul_le_mul_right W (by omega)
  rw [show (2 * i + 2) * W = 2 * i * W + W + W by ring] at this; omega

private def ebAnchor (Φ : ThreeSATInstance) : Fin (ebVerts Φ) := ⟨0, by simp [ebVerts, ebBase]⟩
private def ebPos (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (u : Fin (ebWeight Φ)) :
    Fin (ebVerts Φ) := ⟨1 + 2 * i.1 * ebWeight Φ + u.1, by
  have := two_mul_add_lt i.2 u.2; simp only [ebVerts, ebBase]; omega⟩
private def ebNeg (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (u : Fin (ebWeight Φ)) :
    Fin (ebVerts Φ) := ⟨1 + 2 * i.1 * ebWeight Φ + ebWeight Φ + u.1, by
  have := two_mul_add_add_lt i.2 u.2; simp only [ebVerts, ebBase]; omega⟩
private def ebA (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) : Fin (ebVerts Φ) :=
  ⟨ebBase Φ + 6 * j.1 + r.1, by have := j.2; have := r.2; simp only [ebVerts]; omega⟩
private def ebB (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) : Fin (ebVerts Φ) :=
  ⟨ebBase Φ + 6 * j.1 + 3 + r.1, by have := j.2; have := r.2; simp only [ebVerts]; omega⟩

/-- Natural-number vertex index of the literal endpoint for slot `(j, r)` of `Φ`. -/
def ebLitNat (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  1 + 2 * ebSlotVar Φ j r * ebWeight Φ + if ebSlotPol Φ j r then 0 else ebWeight Φ
private def ebLit (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    Fin (ebVerts Φ) :=
  let v : Fin Φ.numVars := ⟨ebSlotVar Φ j.1 r.1, ebSlotVar_lt j.2 r.1⟩
  if ebSlotPol Φ j.1 r.1 then ebPos Φ v ⟨0, by simp [ebWeight]⟩
  else ebNeg Φ v ⟨0, by simp [ebWeight]⟩

private lemma ebLit_val (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    (ebLit Φ j r).1 = ebLitNat Φ j.1 r.1 := by
  dsimp only [ebLit, ebLitNat]; cases ebSlotPol Φ j.1 r.1 <;> simp [ebPos, ebNeg]

private lemma ebLitNat_lt_baseV (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) : ebLitNat Φ j r < ebBase Φ := by
  have hv := ebSlotVar_lt hj r; dsimp only [ebLitNat]; simp only [ebBase]
  cases hpol : ebSlotPol Φ j r
  · have := two_mul_add_add_lt hv (by simp [ebWeight] : 0 < ebWeight Φ)
    rw [ite_eq_right (by simp)]; omega
  · have := two_mul_add_lt hv (by simp [ebWeight] : 0 < ebWeight Φ)
    rw [ite_eq_left (by simp)]; omega

/-- Directed adjacency predicate for the Garey–Johnson–Stockmeyer reduction graph. -/
def ebDirAdj (Φ : ThreeSATInstance) (x y : ℕ) : Bool :=
  let W := ebWeight Φ; let baseV := ebBase Φ; let V := ebVerts Φ
  (decide (1 ≤ x) && decide (x < baseV) && decide (1 ≤ y) && decide (y < baseV) &&
    decide ((x - 1) / W % 2 = 0) && decide ((y - 1) / W = (x - 1) / W + 1)) ||
  (decide (baseV ≤ x) && decide (x < V) && decide (baseV ≤ y) && decide (y < V) &&
    decide ((x - baseV) / 6 = (y - baseV) / 6) && decide ((x - baseV) % 6 < 3) &&
    decide ((y - baseV) % 6 < 3) && decide ((x - baseV) % 6 < (y - baseV) % 6)) ||
  (decide (baseV ≤ x) && decide (baseV ≤ y) && decide (y < V) &&
    decide (y = x + 3) && decide ((x - baseV) % 6 < 3)) ||
  (decide (x = 0) && decide (baseV ≤ y) && decide (y < V) && decide (3 ≤ (y - baseV) % 6)) ||
  (decide (baseV ≤ y) && decide (y < V) &&
    decide (x = ebLitNat Φ ((y - baseV) / 6) ((y - baseV) % 3)))

private lemma ebDirAdj_lt {Φ : ThreeSATInstance} {x y : ℕ} (h : ebDirAdj Φ x y = true) : x < y := by
  simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · have : (x - 1) / ebWeight Φ < (y - 1) / ebWeight Φ := by omega
    have hlt := by_contra (p := x - 1 < y - 1) fun hge ↦
      Nat.not_lt_of_ge (Nat.div_le_div_right (by omega)) this; omega
  · rw [← Nat.sub_lt_sub_iff_right h.1.1.1.1.1.1.1, ← Nat.div_add_mod (x - ebBase Φ) 6,
      ← Nat.div_add_mod (y - ebBase Φ) 6, h.1.1.1.2]; omega
  · omega
  · omega
  · have hj : (y - ebBase Φ) / 6 < Φ.clauses.length := by simp only [ebVerts] at h; omega
    have := ebLitNat_lt_baseV Φ hj ((y - ebBase Φ) % 3); omega

/-- Simple graph on `Fin (ebVerts Φ)` produced by `threeSATToEdgeBipartization Φ`. -/
def ebGraph (Φ : ThreeSATInstance) : SimpleGraph (Fin (ebVerts Φ)) where
  Adj x y := x ≠ y ∧ (ebDirAdj Φ x.1 y.1 = true ∨ ebDirAdj Φ y.1 x.1 = true)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Garey–Johnson–Stockmeyer (1976) polynomial-time Karp reduction from `threeSATLanguage` to
`edgeBipartizationLanguage`, mapping a 3-SAT formula `Φ` with `n` variables and `m` clauses to a
`(1 + 2 * n * (4 * m + 1) + 6 * m)`-vertex graph with edge-deletion budget `4 * m`. -/
def threeSATToEdgeBipartization (Φ : ThreeSATInstance) : EdgeBipartizationInstance :=
  (⟨ebVerts Φ, ebGraph Φ⟩, 4 * Φ.clauses.length)

lemma threeSATToEdgeBipartization_def (Φ : ThreeSATInstance) :
    threeSATToEdgeBipartization Φ = (⟨ebVerts Φ, ebGraph Φ⟩, 4 * Φ.clauses.length) := rfl

@[simp, grind =] lemma threeSATToEdgeBipartization_numVertices (Φ : ThreeSATInstance) :
    (threeSATToEdgeBipartization Φ).1.1 =
      1 + 2 * Φ.numVars * (4 * Φ.clauses.length + 1) + 6 * Φ.clauses.length := rfl

@[simp, grind =] lemma threeSATToEdgeBipartization_target (Φ : ThreeSATInstance) :
    (threeSATToEdgeBipartization Φ).2 = 4 * Φ.clauses.length := rfl

private lemma ebNeg_sub_one (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (v : Fin (ebWeight Φ)) :
    (ebNeg Φ i v).1 - 1 = v.1 + ebWeight Φ * (2 * i.1 + 1) := by
  dsimp only [ebNeg]; rw [Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left]; ring
private lemma ebPos_div_W (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (u : Fin (ebWeight Φ)) :
    ((ebPos Φ i u).1 - 1) / ebWeight Φ = 2 * i.1 := by
  rw [show (ebPos Φ i u).1 - 1 = u.1 + ebWeight Φ * (2 * i.1) by
    dsimp only [ebPos]; rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring,
    Nat.add_mul_div_left _ _ (by simp [ebWeight]), Nat.div_eq_of_lt u.2, zero_add]
private lemma ebPos_mod_W (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (u : Fin (ebWeight Φ)) :
    ((ebPos Φ i u).1 - 1) % ebWeight Φ = u.1 := by
  rw [show (ebPos Φ i u).1 - 1 = u.1 + ebWeight Φ * (2 * i.1) by
    dsimp only [ebPos]; rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2]
private lemma ebNeg_mod_W (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (v : Fin (ebWeight Φ)) :
    ((ebNeg Φ i v).1 - 1) % ebWeight Φ = v.1 := by
  rw [ebNeg_sub_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
private lemma ebA_div_6 (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    ((ebA Φ j r).1 - ebBase Φ) / 6 = j.1 := by
  rw [show (ebA Φ j r).1 - ebBase Φ = r.1 + 6 * j.1 by simp only [ebA]; omega,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
private lemma ebA_mod_6 (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    ((ebA Φ j r).1 - ebBase Φ) % 6 = r.1 := by
  rw [show (ebA Φ j r).1 - ebBase Φ = r.1 + 6 * j.1 by simp only [ebA]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
private lemma ebB_div_6 (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    ((ebB Φ j r).1 - ebBase Φ) / 6 = j.1 := by
  rw [show (ebB Φ j r).1 - ebBase Φ = (3 + r.1) + 6 * j.1 by simp only [ebB]; omega,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
private lemma ebPos_lt_baseV (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (u : Fin (ebWeight Φ)) :
    (ebPos Φ i u).1 < ebBase Φ := by
  have := two_mul_add_lt i.2 u.2; simp only [ebPos, ebBase]; omega
private lemma ebNeg_lt_baseV (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (v : Fin (ebWeight Φ)) :
    (ebNeg Φ i v).1 < ebBase Φ := by
  have := two_mul_add_add_lt i.2 v.2; simp only [ebNeg, ebBase]; omega

private lemma ebPos_adj_ebNeg (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (u v : Fin (ebWeight Φ)) : (ebGraph Φ).Adj (ebPos Φ i u) (ebNeg Φ i v) :=
  ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [ebPos, ebNeg]; omega)), Or.inl (by
    simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨⟨by simp [ebPos]; omega, ebPos_lt_baseV Φ i u⟩,
      by simp [ebNeg]; omega⟩, ebNeg_lt_baseV Φ i v⟩, by rw [ebPos_div_W]; omega⟩,
      by rw [ebPos_div_W, ebNeg_sub_one, Nat.add_mul_div_left _ _ (by simp [ebWeight]),
        Nat.div_eq_of_lt v.2, zero_add]⟩))))⟩
private lemma ebA_adj_ebA (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length)
    {r₁ r₂ : Fin 3} (hr : r₁.1 < r₂.1) : (ebGraph Φ).Adj (ebA Φ j r₁) (ebA Φ j r₂) :=
  ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [ebA]; omega)), Or.inl (by
    simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨⟨⟨⟨by simp [ebA]; omega, (ebA Φ j r₁).2⟩,
      by simp [ebA]; omega⟩, (ebA Φ j r₂).2⟩, by rw [ebA_div_6, ebA_div_6]⟩,
      by rw [ebA_mod_6]; exact r₁.2⟩, by rw [ebA_mod_6]; exact r₂.2⟩,
      by rw [ebA_mod_6, ebA_mod_6]; exact hr⟩))))⟩
private lemma ebA_adj_ebB (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    (ebGraph Φ).Adj (ebA Φ j r) (ebB Φ j r) :=
  ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [ebA, ebB]; omega)), Or.inl (by
    simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨by simp [ebA]; omega, by simp [ebB]; omega⟩, (ebB Φ j r).2⟩,
      by simp only [ebA, ebB]; omega⟩, by rw [ebA_mod_6]; exact r.2⟩)))⟩
private lemma ebAnchor_adj_ebB (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    (ebGraph Φ).Adj (ebAnchor Φ) (ebB Φ j r) :=
  ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [ebAnchor, ebB]; omega)), Or.inl (by
    simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨⟨⟨rfl, by simp [ebB]; omega⟩, (ebB Φ j r).2⟩, by
      rw [show (ebB Φ j r).1 - ebBase Φ = (3 + r.1) + 6 * j.1 by simp only [ebB]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega⟩))⟩
private lemma ebLit_adj_ebA (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    (ebGraph Φ).Adj (ebLit Φ j r) (ebA Φ j r) := ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by
  have := ebLitNat_lt_baseV Φ j.2 r.1; rw [ebLit_val]; simp [ebA]; omega)), Or.inl (by
  simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨by simp [ebA]; omega, (ebA Φ j r).2⟩, by
    rw [ebA_div_6, show ((ebA Φ j r).1 - ebBase Φ) % 3 = r.1 by
      rw [show (ebA Φ j r).1 - ebBase Φ = r.1 + 3 * (2 * j.1) by simp only [ebA]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2], ebLit_val]⟩)⟩
private lemma ebLit_adj_ebB (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    (ebGraph Φ).Adj (ebLit Φ j r) (ebB Φ j r) := ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by
  have := ebLitNat_lt_baseV Φ j.2 r.1; rw [ebLit_val]; simp [ebB]; omega)), Or.inl (by
  simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨by simp [ebB]; omega, (ebB Φ j r).2⟩, by
    rw [ebB_div_6, show ((ebB Φ j r).1 - ebBase Φ) % 3 = r.1 by
      rw [show (ebB Φ j r).1 - ebBase Φ = r.1 + 3 * (2 * j.1 + 1) by simp only [ebB]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2], ebLit_val]⟩)⟩

private def varEdgePair (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (p : Fin (ebWeight Φ) × Fin (ebWeight Φ)) : Fin (ebVerts Φ) × Fin (ebVerts Φ) :=
  (ebPos Φ i p.1, ebNeg Φ i p.2)

private lemma varEdgePair_injective (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Function.Injective (varEdgePair Φ i) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have h1 := congrArg (fun p ↦ ((p.1 : Fin (ebVerts Φ)).1 - 1) % ebWeight Φ) h
  have h2 := congrArg (fun p ↦ ((p.2 : Fin (ebVerts Φ)).1 - 1) % ebWeight Φ) h
  dsimp only [varEdgePair] at h1 h2; rw [ebPos_mod_W, ebPos_mod_W] at h1
  rw [ebNeg_mod_W, ebNeg_mod_W] at h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private def varEdges (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Finset (Fin (ebVerts Φ) × Fin (ebVerts Φ)) := Finset.univ.image (varEdgePair Φ i)

private def clauseEdgeList (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    List (Fin (ebVerts Φ) × Fin (ebVerts Φ)) :=
  [(ebA Φ j 0, ebA Φ j 1), (ebA Φ j 0, ebA Φ j 2), (ebA Φ j 1, ebA Φ j 2),
   (ebA Φ j 0, ebB Φ j 0), (ebA Φ j 1, ebB Φ j 1), (ebA Φ j 2, ebB Φ j 2),
   (ebAnchor Φ, ebB Φ j 0), (ebAnchor Φ, ebB Φ j 1), (ebAnchor Φ, ebB Φ j 2),
   (ebLit Φ j 0, ebA Φ j 0), (ebLit Φ j 1, ebA Φ j 1), (ebLit Φ j 2, ebA Φ j 2),
   (ebLit Φ j 0, ebB Φ j 0), (ebLit Φ j 1, ebB Φ j 1), (ebLit Φ j 2, ebB Φ j 2)]

private def clauseEdgeTag (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length)
    (p : Fin (ebVerts Φ) × Fin (ebVerts Φ)) : ℕ := let base := ebBase Φ + 6 * j.1
  if p.1.1 = 0 then 6 + (p.2.1 - (base + 3)) else if p.1.1 < ebBase Φ then
    if p.2.1 < base + 3 then 9 + (p.2.1 - base) else 12 + (p.2.1 - (base + 3))
  else if p.2.1 < base + 3 then (p.1.1 - base) + (p.2.1 - base) - 1 else 3 + (p.1.1 - base)

private lemma one_le_ebBase (Φ : ThreeSATInstance) : 1 ≤ ebBase Φ := by simp only [ebBase]; omega
private lemma tag_A_A (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) {r₁ r₂ : Fin 3}
    (hr : r₁.1 < r₂.1) : clauseEdgeTag Φ j (ebA Φ j r₁, ebA Φ j r₂) = r₁.1 + r₂.1 - 1 := by
  have := r₁.2; have := r₂.2; have := one_le_ebBase Φ; dsimp only [clauseEdgeTag, ebA];
    split_ifs <;> omega
private lemma tag_A_B (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    clauseEdgeTag Φ j (ebA Φ j r, ebB Φ j r) = 3 + r.1 := by
  have := r.2; have := one_le_ebBase Φ; dsimp only [clauseEdgeTag, ebA, ebB]; split_ifs <;> omega
private lemma tag_anc_B (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    clauseEdgeTag Φ j (ebAnchor Φ, ebB Φ j r) = 6 + r.1 := by
  have := r.2; have := one_le_ebBase Φ; dsimp only [clauseEdgeTag, ebAnchor, ebB]; split_ifs
    <;> omega
private lemma tag_lit_A (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    clauseEdgeTag Φ j (ebLit Φ j r, ebA Φ j r) = 9 + r.1 := by
  have := r.2; have := ebLitNat_lt_baseV Φ j.2 r.1
  have : 1 ≤ ebLitNat Φ j.1 r.1 := by dsimp only [ebLitNat]; omega
  dsimp only [clauseEdgeTag, ebA]; rw [ebLit_val]; split_ifs <;> omega
private lemma tag_lit_B (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    clauseEdgeTag Φ j (ebLit Φ j r, ebB Φ j r) = 12 + r.1 := by
  have := r.2; have := ebLitNat_lt_baseV Φ j.2 r.1
  have : 1 ≤ ebLitNat Φ j.1 r.1 := by dsimp only [ebLitNat]; omega
  dsimp only [clauseEdgeTag, ebB]; rw [ebLit_val]; split_ifs <;> omega

private lemma clauseEdgeList_nodup (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    (clauseEdgeList Φ j).Nodup := List.Nodup.of_map (clauseEdgeTag Φ j) (by
  simp only [clauseEdgeList, List.map_cons, List.map_nil, tag_A_B, tag_anc_B, tag_lit_A,
    tag_lit_B, tag_A_A Φ j (by decide : (0 : Fin 3).1 < (1 : Fin 3).1),
    tag_A_A Φ j (by decide : (0 : Fin 3).1 < (2 : Fin 3).1),
    tag_A_A Φ j (by decide : (1 : Fin 3).1 < (2 : Fin 3).1)]; decide)

private def clauseEdges (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Finset (Fin (ebVerts Φ) × Fin (ebVerts Φ)) := (clauseEdgeList Φ j).toFinset

private lemma mem_clauseEdges_iff (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length)
    (p : Fin (ebVerts Φ) × Fin (ebVerts Φ)) : p ∈ clauseEdges Φ j ↔
      (∃ r₁ r₂ : Fin 3, r₁.1 < r₂.1 ∧ p = (ebA Φ j r₁, ebA Φ j r₂)) ∨ (∃ r : Fin 3,
        p = (ebA Φ j r, ebB Φ j r) ∨ p = (ebAnchor Φ, ebB Φ j r) ∨
        p = (ebLit Φ j r, ebA Φ j r) ∨ p = (ebLit Φ j r, ebB Φ j r)) := by
  rw [clauseEdges, List.mem_toFinset]; constructor
  · intro hp; simp only [clauseEdgeList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, 1, by decide, rfl⟩
    · exact Or.inl ⟨0, 2, by decide, rfl⟩
    · exact Or.inl ⟨1, 2, by decide, rfl⟩
    all_goals first | exact Or.inr ⟨0, Or.inl rfl⟩ | exact Or.inr ⟨1, Or.inl rfl⟩ |
      exact Or.inr ⟨2, Or.inl rfl⟩ | exact Or.inr ⟨0, Or.inr (Or.inl rfl)⟩ |
      exact Or.inr ⟨1, Or.inr (Or.inl rfl)⟩ | exact Or.inr ⟨2, Or.inr (Or.inl rfl)⟩ |
      exact Or.inr ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩ |
      exact Or.inr ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩ |
      exact Or.inr ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩ |
      exact Or.inr ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩ |
      exact Or.inr ⟨1, Or.inr (Or.inr (Or.inr rfl))⟩ |
      exact Or.inr ⟨2, Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro (⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, hr, rfl⟩ | ⟨⟨r, hr⟩, h⟩)
    · dsimp only at hr
      match r₁, r₂ with
      | 0, 1 | 0, 2 | 1, 2 => simp [clauseEdgeList]
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
    · match r with
      | 0 | 1 | 2 => rcases h with rfl | rfl | rfl | rfl <;> simp [clauseEdgeList]
      | _ + 3 => omega

private lemma orderedEdges_ebGraph_eq (Φ : ThreeSATInstance)
    (inst : DecidableRel (ebGraph Φ).Adj) : (@orderedEdges (ebVerts Φ) (ebGraph Φ) inst) =
      (Finset.univ.biUnion (varEdges Φ)) ∪ (Finset.univ.biUnion (clauseEdges Φ)) := by
  ext ⟨x, y⟩; rw [mem_orderedEdges_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨hxy, hadj⟩
    have hdir : ebDirAdj Φ x.1 y.1 = true := hadj.2.elim id
      fun h ↦ absurd (lt_trans (ebDirAdj_lt h) hxy) (Nat.lt_irrefl y.1)
    simp only [ebDirAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
    rcases hdir with (((h | h) | h) | h) | h
    · left; rcases h with ⟨⟨⟨⟨⟨h1x, hxb⟩, h1y⟩, hyb⟩, heven⟩, hdiv⟩
      have hW : 0 < ebWeight Φ := by simp [ebWeight]
      have hdx : x.1 - 1 < 2 * Φ.numVars * ebWeight Φ := by simp only [ebBase] at hxb; omega
      let i : Fin Φ.numVars := ⟨(x.1 - 1) / ebWeight Φ / 2, by
        have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdx); omega⟩
      refine ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(⟨(x.1 - 1) % ebWeight Φ,
        Nat.mod_lt _ hW⟩, ⟨(y.1 - 1) % ebWeight Φ, Nat.mod_lt _ hW⟩), Finset.mem_univ _, ?_⟩⟩; ext
      · simp only [varEdgePair, ebPos, i]; have hm := Nat.div_add_mod (x.1 - 1) (ebWeight Φ)
        rw [Nat.mul_comm, show (x.1 - 1) / ebWeight Φ =
          2 * ((x.1 - 1) / ebWeight Φ / 2) by omega] at hm; omega
      · simp only [varEdgePair, ebNeg, i]; have hm := Nat.div_add_mod (y.1 - 1) (ebWeight Φ)
        rw [Nat.mul_comm, show (y.1 - 1) / ebWeight Φ =
          2 * ((x.1 - 1) / ebWeight Φ / 2) + 1 by omega, Nat.add_one_mul] at hm; omega
    · right; rcases h with ⟨⟨⟨⟨⟨⟨⟨hbx, hxV⟩, hby⟩, hyV⟩, hdiv⟩, hx6⟩, hy6⟩, hmod⟩
      let j : Fin Φ.clauses.length := ⟨(x.1 - ebBase Φ) / 6, by simp only [ebVerts] at hxV; omega⟩
      exact ⟨j, Finset.mem_univ j, (mem_clauseEdges_iff Φ j (x, y)).mpr (Or.inl ⟨⟨_, hx6⟩, ⟨_, hy6⟩,
        hmod, Prod.ext (Fin.ext (by simp [ebA, j]; omega)) (Fin.ext (by simp [ebA, j]; omega))⟩)⟩
    · right; rcases h with ⟨⟨⟨⟨hbx, hby⟩, hyV⟩, hyx⟩, hx6⟩
      let j : Fin Φ.clauses.length := ⟨(x.1 - ebBase Φ) / 6, by simp only [ebVerts] at hyV; omega⟩
      exact ⟨j, Finset.mem_univ j, (mem_clauseEdges_iff Φ j (x, y)).mpr (Or.inr ⟨⟨_, hx6⟩,
        Or.inl (Prod.ext (Fin.ext (by simp [ebA, j]; omega)) (Fin.ext (by simp [ebB, j]; omega)))⟩)⟩
    · right; rcases h with ⟨⟨⟨hx0, hby⟩, hyV⟩, hy6⟩
      let j : Fin Φ.clauses.length := ⟨(y.1 - ebBase Φ) / 6, by simp only [ebVerts] at hyV; omega⟩
      exact ⟨j, Finset.mem_univ j, (mem_clauseEdges_iff Φ j (x, y)).mpr (Or.inr
        ⟨⟨(y.1 - ebBase Φ) % 6 - 3, by omega⟩, Or.inr (Or.inl
          (Prod.ext (Fin.ext hx0) (Fin.ext (by simp only [ebB, j]; omega))))⟩)⟩
    · right; rcases h with ⟨⟨hby, hyV⟩, hlit⟩
      let j : Fin Φ.clauses.length := ⟨(y.1 - ebBase Φ) / 6, by simp only [ebVerts] at hyV; omega⟩
      let r : Fin 3 := ⟨(y.1 - ebBase Φ) % 3, Nat.mod_lt _ (by omega)⟩
      have hx_eq : x = ebLit Φ j r := Fin.ext (by rw [ebLit_val]; exact hlit)
      refine ⟨j, Finset.mem_univ j, (mem_clauseEdges_iff Φ j (x, y)).mpr (Or.inr ⟨r, ?_⟩)⟩
      by_cases hs : (y.1 - ebBase Φ) % 6 < 3
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hx_eq (Fin.ext (by simp only [ebA, j, r]; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hx_eq (Fin.ext (by simp only [ebB, j, r]; omega)))))
  · rintro (⟨i, _, hp⟩ | ⟨j, _, hp⟩)
    · obtain ⟨⟨u, v⟩, _, hxy⟩ := Finset.mem_image.mp hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨Fin.lt_def.mpr (by simp only [ebPos, ebNeg]; omega), ebPos_adj_ebNeg Φ i u v⟩
    · rw [mem_clauseEdges_iff] at hp
      rcases hp with ⟨r₁, r₂, hr, hxy⟩ | ⟨r, hxy | hxy | hxy | hxy⟩ <;> obtain ⟨rfl, rfl⟩ := hxy
      · exact ⟨Fin.lt_def.mpr (by simp only [ebA]; omega), ebA_adj_ebA Φ j hr⟩
      · exact ⟨Fin.lt_def.mpr (by simp only [ebA, ebB]; omega), ebA_adj_ebB Φ j r⟩
      · exact ⟨Fin.lt_def.mpr (by simp only [ebAnchor, ebB]; omega), ebAnchor_adj_ebB Φ j r⟩
      · have := ebLitNat_lt_baseV Φ j.2 r.1
        exact ⟨Fin.lt_def.mpr (by rw [ebLit_val]; simp [ebA]; omega), ebLit_adj_ebA Φ j r⟩
      · have := ebLitNat_lt_baseV Φ j.2 r.1
        exact ⟨Fin.lt_def.mpr (by rw [ebLit_val]; simp [ebB]; omega), ebLit_adj_ebB Φ j r⟩

private lemma clauseEdge_snd_ge_baseV {Φ : ThreeSATInstance} {j : Fin Φ.clauses.length}
    {p : Fin (ebVerts Φ) × Fin (ebVerts Φ)} (hp : p ∈ clauseEdges Φ j) :
    ebBase Φ ≤ p.2.1 ∧ (p.2.1 - ebBase Φ) / 6 = j.1 := by
  rw [mem_clauseEdges_iff] at hp; rcases hp with ⟨_, r₂, _, rfl⟩ | ⟨r, rfl | rfl | rfl | rfl⟩
  · exact ⟨by simp only [ebA]; omega, ebA_div_6 Φ j r₂⟩
  all_goals first | exact ⟨by simp only [ebB]; omega, ebB_div_6 Φ j r⟩ |
    exact ⟨by simp only [ebA]; omega, ebA_div_6 Φ j r⟩

private lemma card_filter_orderedEdges_eq (Φ : ThreeSATInstance)
    (inst : DecidableRel (ebGraph Φ).Adj) (P : Fin (ebVerts Φ) × Fin (ebVerts Φ) → Prop)
    [DecidablePred P] : ((@orderedEdges (ebVerts Φ) (ebGraph Φ) inst).filter P).card =
      (∑ i : Fin Φ.numVars, ((varEdges Φ i).filter P).card) +
      (∑ j : Fin Φ.clauses.length, ((clauseEdges Φ j).filter P).card) := by
  rw [orderedEdges_ebGraph_eq Φ inst, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.filter_biUnion, Finset.card_biUnion]; intro i₁ _ i₂ _ hne
      refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
      obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨⟨u₂, v₂⟩, _, h12⟩ := Finset.mem_image.mp hp₂
      have hdiv := congrArg (fun q : Fin (ebVerts Φ) × Fin (ebVerts Φ) ↦
        (q.1.1 - 1) / ebWeight Φ) h12
      dsimp only [varEdgePair] at hdiv; rw [ebPos_div_W, ebPos_div_W] at hdiv
      exact hne (Fin.ext (by omega))
    · rw [Finset.filter_biUnion, Finset.card_biUnion]; intro j₁ _ j₂ _ hne
      exact Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne (Fin.ext ((clauseEdge_snd_ge_baseV hp₁).2.symm.trans
          (clauseEdge_snd_ge_baseV hp₂).2)))
  · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp₂; have := ebNeg_lt_baseV Φ i v
    have hge := (clauseEdge_snd_ge_baseV hpj).1; dsimp only [varEdgePair] at hge; omega

private lemma varEdges_mono_eq_zero (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (c : Fin (ebVerts Φ) → Bool) (b : Bool) (hpos : ∀ u : Fin (ebWeight Φ), c (ebPos Φ i u) = b)
    (hneg : ∀ v : Fin (ebWeight Φ), c (ebNeg Φ i v) = !b) :
    ((varEdges Φ i).filter (fun p ↦ c p.1 == c p.2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro p hp hbeq
  obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hp
  simp only [varEdgePair, hpos u, hneg v] at hbeq; cases b <;> simp at hbeq

private lemma mul_add_mul_ge_of_sum {a a' b b' W : ℕ} (ha : a + a' = W) (hb : b + b' = W)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) : W ≤ a * b + a' * b' := by
  by_cases ha' : a' = 0
  · exact (by rw [← ha, ha', add_zero]; exact Nat.le_mul_of_pos_right a hb1 :
      W ≤ a * b).trans (Nat.le_add_right _ _)
  · by_cases hb' : b' = 0
    · exact (by rw [← hb, hb', add_zero]; exact Nat.le_mul_of_pos_left b ha1 :
        W ≤ a * b).trans (Nat.le_add_right _ _)
    · have := Nat.le_mul_of_pos_right a hb1
      have := Nat.le_mul_of_pos_right a' (by omega : 0 < b'); omega

private lemma varEdges_mono_ge_W (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (c : Fin (ebVerts Φ) → Bool) (hW : 0 < ebWeight Φ)
    (heq : c (ebPos Φ i ⟨0, hW⟩) = c (ebNeg Φ i ⟨0, hW⟩)) :
    ebWeight Φ ≤ ((varEdges Φ i).filter (fun p ↦ c p.1 == c p.2)).card := by
  rw [varEdges, Finset.filter_image, Finset.card_image_of_injective _ (varEdgePair_injective Φ i)]
  let U : Finset (Fin (ebWeight Φ)) := Finset.univ
  let P₁ := U.filter fun u ↦ c (ebPos Φ i u) = true
  let P₀ := U.filter fun u ↦ c (ebPos Φ i u) = false
  let N₁ := U.filter fun v ↦ c (ebNeg Φ i v) = true
  let N₀ := U.filter fun v ↦ c (ebNeg Φ i v) = false
  have hpart : (Finset.univ : Finset (Fin (ebWeight Φ) × Fin (ebWeight Φ))).filter
      (fun uv ↦ (c (varEdgePair Φ i uv).1 == c (varEdgePair Φ i uv).2) = true) =
      (P₁ ×ˢ N₁) ∪ (P₀ ×ˢ N₀) := by
    ext ⟨u, v⟩; simp only [varEdgePair, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product, P₁, P₀, N₁, N₀, U]
    cases h1 : c (ebPos Φ i u) <;> cases h2 : c (ebNeg Φ i v) <;> simp [h1, h2]
  have hdisj : Disjoint (P₁ ×ˢ N₁) (P₀ ×ˢ N₀) := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, P₁, P₀] at h1 h2
    exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hsumP : P₁.card + P₀.card = ebWeight Φ := by
    simpa [P₁, P₀, U] using
      Finset.card_filter_add_card_filter_not (fun u ↦ c (ebPos Φ i u) = true) (s := U)
  have hsumN : N₁.card + N₀.card = ebWeight Φ := by
    simpa [N₁, N₀, U] using
      Finset.card_filter_add_card_filter_not (fun v ↦ c (ebNeg Φ i v) = true) (s := U)
  have hp : ∀ b, c (ebPos Φ i ⟨0, hW⟩) = b → 1 ≤ (U.filter fun u ↦ c (ebPos Φ i u) = b).card :=
    fun b hb ↦ Finset.card_pos.mpr ⟨⟨0, hW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hn : ∀ b, c (ebPos Φ i ⟨0, hW⟩) = b → 1 ≤ (U.filter fun v ↦ c (ebNeg Φ i v) = b).card :=
    fun b hb ↦ Finset.card_pos.mpr
      ⟨⟨0, hW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hb⟩⟩
  cases hc0 : c (ebPos Φ i ⟨0, hW⟩)
  · rw [Nat.add_comm]; exact mul_add_mul_ge_of_sum (by omega) (by omega)
      (hp false hc0) (hn false hc0)
  · exact mul_add_mul_ge_of_sum hsumP hsumN (hp true hc0) (hn true hc0)

private def clauseMonoSum (t l₀ l₁ l₂ a₀ a₁ a₂ b₀ b₁ b₂ : Bool) : ℕ :=
  (if a₀ == a₁ then 1 else 0) + (if a₀ == a₂ then 1 else 0) + (if a₁ == a₂ then 1 else 0) +
  (if a₀ == b₀ then 1 else 0) + (if a₁ == b₁ then 1 else 0) + (if a₂ == b₂ then 1 else 0) +
  (if t == b₀ then 1 else 0) + (if t == b₁ then 1 else 0) + (if t == b₂ then 1 else 0) +
  (if l₀ == a₀ then 1 else 0) + (if l₁ == a₁ then 1 else 0) + (if l₂ == a₂ then 1 else 0) +
  (if l₀ == b₀ then 1 else 0) + (if l₁ == b₁ then 1 else 0) + (if l₂ == b₂ then 1 else 0)

private lemma filter_toFinset_card_eq_sum {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (P : α → Bool) : ((L.toFinset).filter (fun x ↦ P x = true)).card =
      (L.map fun x ↦ if P x then 1 else 0).sum := by
  induction L with | nil => simp | cons x xs ih =>
    rw [List.nodup_cons] at hL; have hx : x ∉ xs.toFinset := List.mem_toFinset.not.mpr hL.1
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]; by_cases hpx : P x = true
    · rw [Finset.filter_insert, ite_eq_left hpx, ite_eq_left hpx,
        Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_filter.mp h).1),
        ih hL.2, Nat.add_comm]
    · rw [Finset.filter_insert, ite_eq_right hpx, ite_eq_right hpx, ih hL.2, Nat.zero_add]

private lemma clauseEdges_mono_card (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length)
    (c : Fin (ebVerts Φ) → Bool) : ((clauseEdges Φ j).filter (fun p ↦ c p.1 == c p.2)).card =
      clauseMonoSum (c (ebAnchor Φ)) (c (ebLit Φ j 0)) (c (ebLit Φ j 1)) (c (ebLit Φ j 2))
        (c (ebA Φ j 0)) (c (ebA Φ j 1)) (c (ebA Φ j 2)) (c (ebB Φ j 0)) (c (ebB Φ j 1))
        (c (ebB Φ j 2)) := by
  rw [clauseEdges, filter_toFinset_card_eq_sum (clauseEdgeList Φ j) (clauseEdgeList_nodup Φ j)]
  simp only [clauseEdgeList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    clauseMonoSum]; omega

private lemma clauseMonoSum_ge_four : ∀ l₀ l₁ l₂ a₀ a₁ a₂ b₀ b₁ b₂ : Bool,
    4 ≤ clauseMonoSum true l₀ l₁ l₂ a₀ a₁ a₂ b₀ b₁ b₂ := by decide
private lemma clauseMonoSum_all_false : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : Bool,
    5 ≤ clauseMonoSum true false false false a₀ a₁ a₂ b₀ b₁ b₂ := by decide
private lemma clauseMonoSum_sat0 : ∀ l₁ l₂ : Bool,
    clauseMonoSum true true l₁ l₂ false true true false false false = 4 := by decide
private lemma clauseMonoSum_sat1 : ∀ l₀ l₂ : Bool,
    clauseMonoSum true l₀ true l₂ true false true false false false = 4 := by decide
private lemma clauseMonoSum_sat2 : ∀ l₀ l₁ : Bool,
    clauseMonoSum true l₀ l₁ true true true false false false false = 4 := by decide

/-- Soundness and completeness of the Garey–Johnson–Stockmeyer (1976) reduction:
`threeSATToEdgeBipartization Φ ∈ edgeBipartizationLanguage` iff `Φ ∈ threeSATLanguage`. -/
theorem threeSATToEdgeBipartization_mem_iff (Φ : ThreeSATInstance) :
    threeSATToEdgeBipartization Φ ∈ edgeBipartizationLanguage ↔ Φ ∈ threeSATLanguage := by
  have hchar := mem_edgeBipartizationLanguage_iff_minEdgeDeletionBipartite_le
    (threeSATToEdgeBipartization Φ)
  dsimp only [threeSATToEdgeBipartization] at hchar ⊢; rw [hchar]
  rw [minEdgeDeletionBipartite_le_iff_exists_coloring]
  let inst : DecidableRel (ebGraph Φ).Adj := Classical.decRel _; constructor
  · rintro ⟨c, hc⟩
    let c' : Fin (ebVerts Φ) → Bool := if c (ebAnchor Φ) then c else fun x ↦ !(c x)
    have hc'_anc : c' (ebAnchor Φ) = true := by cases h0 : c (ebAnchor Φ) <;> simp [c', h0]
    have hc'_eq : ∀ x y, (c' x == c' y) = (c x == c y) := fun x y ↦ by
      cases h0 : c (ebAnchor Φ) <;> simp [c', h0]
    have hc' : ((@orderedEdges (ebVerts Φ) (ebGraph Φ) inst).filter fun p ↦ c' p.1 == c' p.2).card
        ≤ 4 * Φ.clauses.length := by simpa only [hc'_eq] using hc
    rw [card_filter_orderedEdges_eq Φ inst] at hc'; have hW : 0 < ebWeight Φ := by simp [ebWeight]
    have hvar_opp : ∀ i : Fin Φ.numVars, c' (ebNeg Φ i ⟨0, hW⟩) = !(c' (ebPos Φ i ⟨0, hW⟩)) := by
      intro i; by_contra hne; have heq : c' (ebPos Φ i ⟨0, hW⟩) = c' (ebNeg Φ i ⟨0, hW⟩) := by
        cases h1 : c' (ebPos Φ i ⟨0, hW⟩) <;> cases h2 : c' (ebNeg Φ i ⟨0, hW⟩) <;> simp_all
      have hge := varEdges_mono_ge_W Φ i c' hW heq
      have hle := Finset.single_le_sum (f := fun i' : Fin Φ.numVars ↦ ((varEdges Φ i').filter
        fun p ↦ c' p.1 == c' p.2).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [ebWeight] at hge; omega
    let τ : Fin Φ.numVars → Bool := fun i ↦ c' (ebPos Φ i ⟨0, hW⟩)
    refine ⟨τ, fun cl hcl ↦ ?_⟩; obtain ⟨j_nat, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hcl
    let j : Fin Φ.clauses.length := ⟨j_nat, hj_lt⟩; have hlit_val : ∀ r : Fin 3, c' (ebLit Φ j r) =
        (τ ⟨ebSlotVar Φ j.1 r.1, ebSlotVar_lt j.2 r.1⟩ == ebSlotPol Φ j.1 r.1) := fun r ↦ by
      dsimp only [ebLit]; cases ebSlotPol Φ j.1 r.1 <;> [simp [τ, hvar_opp]; simp [τ]]
    have hcl_ge4 : ∀ j' : Fin Φ.clauses.length, 4 ≤ ((clauseEdges Φ j').filter
        fun p ↦ c' p.1 == c' p.2).card := fun j' ↦ by
      rw [clauseEdges_mono_card, hc'_anc]; exact clauseMonoSum_ge_four _ _ _ _ _ _ _ _ _
    have hcl_lt5 : ((clauseEdges Φ j).filter (fun p ↦ c' p.1 == c' p.2)).card < 5 := by
      by_contra hge5
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin Φ.clauses.length)) (fun j' ↦
        ((clauseEdges Φ j').filter (fun p ↦ c' p.1 == c' p.2)).card) (Finset.mem_univ j)
      have hrest : (Finset.univ.erase j).card * 4 ≤ ∑ j' ∈ Finset.univ.erase j,
          ((clauseEdges Φ j').filter (fun p ↦ c' p.1 == c' p.2)).card :=
        (smul_eq_mul _ _).symm.trans_le
          ((Finset.sum_const 4).symm.trans_le (Finset.sum_le_sum fun j' _ ↦ hcl_ge4 j'))
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.mul_comm] at hrest
      have : 4 * (Φ.clauses.length - 1) = 4 * Φ.clauses.length - 4 := by have := j.2; omega
      omega
    rw [clauseEdges_mono_card, hc'_anc] at hcl_lt5; by_cases hl0 : c' (ebLit Φ j 0) = true
    · exact ebClause_satisfies_of_slot j.2 0 τ (by simpa [hl0] using (hlit_val 0).symm)
    · by_cases hl1 : c' (ebLit Φ j 1) = true
      · exact ebClause_satisfies_of_slot j.2 1 τ (by simpa [hl1] using (hlit_val 1).symm)
      · by_cases hl2 : c' (ebLit Φ j 2) = true
        · exact ebClause_satisfies_of_slot j.2 2 τ (by simpa [hl2] using (hlit_val 2).symm)
        · rw [Bool.eq_false_iff.mpr hl0, Bool.eq_false_iff.mpr hl1,
            Bool.eq_false_iff.mpr hl2] at hcl_lt5
          exact absurd (clauseMonoSum_all_false _ _ _ _ _ _) (Nat.not_le_of_gt hcl_lt5)
  · rintro ⟨τ, hτ⟩; classical
    let pick : Fin Φ.clauses.length → Fin 3 := fun j ↦
      (ebExists_slot_of_clause_satisfies j.2 (hτ _ (List.getElem_mem j.2))).choose
    have hpick : ∀ j : Fin Φ.clauses.length, τ ⟨ebSlotVar Φ j.1 (pick j).1,
        ebSlotVar_lt j.2 (pick j).1⟩ = ebSlotPol Φ j.1 (pick j).1 :=
      fun j ↦ (ebExists_slot_of_clause_satisfies j.2 (hτ _ (List.getElem_mem j.2))).choose_spec
    have hq_lt : ∀ x : ℕ, 1 ≤ x → x < ebBase Φ → (x - 1) / ebWeight Φ / 2 < Φ.numVars := by
      intro x _ hx
      have hdx : x - 1 < 2 * Φ.numVars * ebWeight Φ := by simp only [ebBase] at hx; omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdx); omega
    let c : Fin (ebVerts Φ) → Bool := fun x ↦ if hx0 : x.1 = 0 then true
      else if hx : x.1 < ebBase Φ then
        let q : Fin Φ.numVars := ⟨(x.1 - 1) / ebWeight Φ / 2, hq_lt x.1 (by omega) hx⟩
        if (x.1 - 1) / ebWeight Φ % 2 = 0 then τ q else !(τ q)
      else if he : x.1 - ebBase Φ < 6 * Φ.clauses.length then if (x.1 - ebBase Φ) % 6 < 3 then
          decide ((x.1 - ebBase Φ) % 6 ≠ (pick ⟨(x.1 - ebBase Φ) / 6, by omega⟩).1) else false
      else false
    have hc_anc : c (ebAnchor Φ) = true := by simp [c, ebAnchor]
    have hc_pos : ∀ i u, c (ebPos Φ i u) = τ i := fun i u ↦ by
      dsimp only [c]; rw [dite_eq_right (by simp [ebPos]), dite_eq_left (ebPos_lt_baseV Φ i u),
        ite_eq_left (by rw [ebPos_div_W]; omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [ebPos_div_W]; omega)
    have hc_neg : ∀ i v, c (ebNeg Φ i v) = !(τ i) := fun i v ↦ by
      have hneg : ((ebNeg Φ i v).1 - 1) / ebWeight Φ = 2 * i.1 + 1 := by
        rw [ebNeg_sub_one, Nat.add_mul_div_left _ _ (by simp [ebWeight]),
          Nat.div_eq_of_lt v.2, zero_add]
      dsimp only [c]; rw [dite_eq_right (by simp [ebNeg]), dite_eq_left (ebNeg_lt_baseV Φ i v),
        ite_eq_right (by rw [hneg]; omega)]
      congr 2; exact Fin.ext (by dsimp only; rw [hneg]; omega)
    have hc_lit : ∀ j r, c (ebLit Φ j r) = (τ ⟨ebSlotVar Φ j.1 r.1, ebSlotVar_lt j.2 r.1⟩ ==
        ebSlotPol Φ j.1 r.1) := fun j r ↦ by
      dsimp only [ebLit]; cases ebSlotPol Φ j.1 r.1 <;> simp [hc_pos, hc_neg]
    have hc_A : ∀ j r, c (ebA Φ j r) = decide (r.1 ≠ (pick j).1) := fun j r ↦ by
      have hj := j.2; have hr := r.2; dsimp only [c]
      rw [dite_eq_right (by simp only [ebA, ebBase]; omega),
        dite_eq_right (by simp only [ebA]; omega), dite_eq_left (by simp only [ebA]; omega),
        ite_eq_left (by rw [ebA_mod_6]; exact hr)]; simp only [ebA_div_6, ebA_mod_6, Fin.eta]
    have hc_B : ∀ j r, c (ebB Φ j r) = false := fun j r ↦ by
      have hj := j.2; have hr := r.2; dsimp only [c]
      rw [dite_eq_right (by simp only [ebB, ebBase]; omega),
        dite_eq_right (by simp only [ebB]; omega), dite_eq_left (by simp only [ebB]; omega),
        ite_eq_right (by rw [show (ebB Φ j r).1 - ebBase Φ = (3 + r.1) + 6 * j.1 by
          simp only [ebB]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)]
    refine ⟨c, ?_⟩; rw [card_filter_orderedEdges_eq Φ inst]; have hvar_zero : ∑ i : Fin Φ.numVars,
        ((varEdges Φ i).filter (fun p ↦ c p.1 == c p.2)).card = 0 :=
      Finset.sum_eq_zero fun i _ ↦ varEdges_mono_eq_zero Φ i c (τ i) (hc_pos i) (hc_neg i)
    have hcl_four : ∀ j : Fin Φ.clauses.length,
        ((clauseEdges Φ j).filter (fun p ↦ c p.1 == c p.2)).card = 4 := fun j ↦ by
      rw [clauseEdges_mono_card, hc_anc, hc_B j 0, hc_B j 1, hc_B j 2, hc_A j 0, hc_A j 1, hc_A j 2]
      have hpj : c (ebLit Φ j (pick j)) = true := by rw [hc_lit]; simp [hpick j]
      rcases hpk : pick j with ⟨p, hp⟩; match p with
      | 0 => rw [show c (ebLit Φ j 0) = true by simpa [hpk] using hpj]; exact clauseMonoSum_sat0 _ _
      | 1 => rw [show c (ebLit Φ j 1) = true by simpa [hpk] using hpj]; exact clauseMonoSum_sat1 _ _
      | 2 => rw [show c (ebLit Φ j 2) = true by simpa [hpk] using hpj]; exact clauseMonoSum_sat2 _ _
      | _ + 3 => omega
    rw [hvar_zero, zero_add, Finset.sum_congr rfl fun j _ ↦ hcl_four j, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, Nat.mul_comm]

/-! ### Section 4: Polynomial-Time Computability and $\mathrm{NP}$-Completeness -/

private lemma ebMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from List.ext_getElem (by simp)
    fun i _ _ ↦ by simp, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma ebFlatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from List.ext_getElem (by simp)
    fun i _ _ ↦ by simp, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma poly_ebSlotVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ} (hΦ : Poly ea encodeThreeSAT fΦ)
    (hj : PolyN ea fj) (hr : PolyN ea fr) : PolyN ea (fun x ↦ ebSlotVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0)) ((hΦ.prodMk hj).comp
      computableInPolyTime_clauseLit1Var) (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun x ↦ by simp [ebSlotVar]

private lemma poly_ebSlotPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ} (hΦ : Poly ea encodeThreeSAT fΦ)
    (hj : PolyN ea fj) (hr : PolyN ea fr) : PolyB ea (fun x ↦ ebSlotPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0)) ((hΦ.prodMk hj).comp
      computableInPolyTime_clauseLit1Pol) (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ by simp [ebSlotPol]

private lemma poly_ebDirAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fx fy : α → ℕ} (hΦ : Poly ea encodeThreeSAT fΦ)
    (hx : PolyN ea fx) (hy : PolyN ea fy) : PolyB ea (fun a ↦ ebDirAdj (fΦ a) (fx a) (fy a)) := by
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT; have hW := padd (pmul (pconst 4) hm)
    (pconst 1); have hbaseV := padd (pconst 1) (pmul (pmul (pconst 2) hn) hW)
  have hV := padd hbaseV (pmul (pconst 6) hm); have hx1W := pdiv (psub hx (pconst 1)) hW
  have hy1W := pdiv (psub hy (pconst 1)) hW; have hxb := psub hx hbaseV; have hyb := psub hy
    hbaseV; have hxb6 := pmod hxb (pconst 6); have hyb6 := pmod hyb (pconst 6)
  have hj := pdiv hyb (pconst 6); have hr := pmod hyb (pconst 3)
  have hlit := padd (padd (pconst 1) (pmul (pmul (pconst 2) (poly_ebSlotVar hΦ hj hr)) hW))
    (ComputableInPolyTime.ite (poly_ebSlotPol hΦ hj hr) (pconst 0) hW)
  have hd1 := (((((ple (pconst 1) hx).and (plt hx hbaseV)).and (ple (pconst 1) hy)).and (plt hy
    hbaseV)).and (peq (pmod hx1W (pconst 2)) (pconst 0))).and (peq hy1W (padd hx1W (pconst 1)))
  have hd2 := (((((((ple hbaseV hx).and (plt hx hV)).and (ple hbaseV hy)).and (plt hy hV)).and
    (peq (pdiv hxb (pconst 6)) (pdiv hyb (pconst 6)))).and (plt hxb6 (pconst 3))).and
    (plt hyb6 (pconst 3))).and (plt hxb6 hyb6)
  have hd3 := ((((ple hbaseV hx).and (ple hbaseV hy)).and (plt hy hV)).and (peq hy
    (padd hx (pconst 3)))).and (plt hxb6 (pconst 3))
  have hd4 := (((peq hx (pconst 0)).and (ple hbaseV hy)).and (plt hy hV)).and (ple (pconst 3) hyb6)
  have hd5 := ((ple hbaseV hy).and (plt hy hV)).and (peq hx hlit)
  exact ((((hd1.or hd2).or hd3).or hd4).or hd5).of_eq fun a ↦ by
    dsimp only [Function.comp_apply, ebDirAdj, ebLitNat, ebVerts, ebBase, ebWeight]; rfl

/-- `threeSATToEdgeBipartization` is computable in polynomial time from `encodeThreeSAT` to
`encodeEdgeBipartization`. -/
theorem computableInPolyTime_threeSATToEdgeBipartization :
    ComputableInPolyTime encodeThreeSAT encodeEdgeBipartization threeSATToEdgeBipartization := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hΦ : Poly enc2 encodeThreeSAT (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hx : PolyN enc2 (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hy : PolyN enc2 (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hedge := (peq hx hy).not.and ((poly_ebDirAdj hΦ hx hy).or (poly_ebDirAdj hΦ hy hx))
  have hm := computableInPolyTime_numClauses_threeSAT; have hW := padd (pmul (pconst 4) hm)
    (pconst 1); have hV : PolyN encodeThreeSAT ebVerts := (padd (padd (pconst 1) (pmul (pmul
    (pconst 2) computableInPolyTime_numVars_threeSAT) hW)) (pmul (pconst 6) hm)).of_eq fun Φ ↦ by
    simp [ebVerts, ebBase, ebWeight]
  have hbits := hV.build_flatMap_bool
    (((pfst : Poly enc1 encodeThreeSAT Prod.fst).comp hV).build_bool_list hedge)
  have hg : Poly encodeThreeSAT (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit)) (fun Φ ↦
      ((List.range (ebVerts Φ)).flatMap fun x ↦ (List.range (ebVerts Φ)).map fun y ↦
        decide (x ≠ y) && (ebDirAdj Φ x y || ebDirAdj Φ y x)).map Sum.inl ++
      (unaryUnit (4 * Φ.clauses.length)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk (pmul (pconst 4) hm)) with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{
      tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun Φ ↦ by simpa [encodeProdList_apply] using M.outputsFun Φ }⟩
  refine hg.of_encode_eq fun Φ ↦ ?_; dsimp only [threeSATToEdgeBipartization]
  rw [encodeEdgeBipartization_apply]; congr 2; rw [SimpleGraph.encodeFinGraph_def]
  refine ebFlatMap_finRange_eq_range _ _ _ fun x ↦ ebMap_finRange_eq_range _ _ _ fun y ↦ ?_
  classical
  apply Bool.eq_iff_iff.mpr; dsimp only [ebGraph]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, ne_eq, Fin.ext_iff]

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `edgeBipartizationLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_edgeBipartization :
    PolyTimeManyOneReducible encodeThreeSAT encodeEdgeBipartization threeSATLanguage
      edgeBipartizationLanguage := polyTimeManyOneReducible_iff.mpr ⟨threeSATToEdgeBipartization,
  computableInPolyTime_threeSATToEdgeBipartization,
  fun Φ ↦ (threeSATToEdgeBipartization_mem_iff Φ).symm⟩

/-- **Garey–Johnson–Stockmeyer Theorem (1976)**: `edgeBipartizationLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeEdgeBipartization`. -/
theorem edgeBipartizationLanguage_isNPHard :
    IsNPHard encodeEdgeBipartization edgeBipartizationLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_edgeBipartization

/-- **Garey–Johnson–Stockmeyer Theorem (1976)**: `edgeBipartizationLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeEdgeBipartization`. -/
theorem edgeBipartizationLanguage_isNPComplete : IsNPComplete encodeEdgeBipartization
    edgeBipartizationLanguage := IsNPComplete.of_threeSAT_reducible
  edgeBipartizationLanguage_inNP polyTimeManyOneReducible_threeSAT_edgeBipartization

end Papers.arxiv_2305_09901
