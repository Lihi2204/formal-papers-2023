module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2301_05461.BitvectorAlgebra
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Carrier Field Extractors and Output Assembly

Canonical carrier field and bitvector slice extractors, Boolean structural predicates, and
polynomial-time encoding assembly helpers for *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, Section 5), inside
`Papers.arxiv_2301_05461`: Horn CNF payload/clause extractors, hypergraph payload/edge
extractors, `FinHypergraph.isSpernerBool`, query/pair extractors, and output assembly helpers.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability

/-! ### 0. Internal Polynomial-Time Combinators and Slice Helpers -/

private abbrev idBV : List Bool → List Bool := id

private lemma p_of_encode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma p_to_encode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma p_l {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf
private lemma p_app {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idBV f) (hg : ComputableInPolyTime ea idBV g) :
    ComputableInPolyTime ea idBV (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma p_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idBV f) :
    ComputableInPolyTime ea idBV (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma p_take {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {n : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea idBV (fun x ↦ (f x).take (n x)) :=
  ((hf.prodMk hn).comp computableInPolyTime_listTake).of_eq fun x ↦ listTake_eq_take (f x, n x)
private lemma p_drop {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {n : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea idBV (fun x ↦ (f x).drop (n x)) :=
  ((hf.prodMk hn).comp computableInPolyTime_listDrop).of_eq fun x ↦ listDrop_eq_drop (f x, n x)
private lemma length_flatMap_const {α β : Type*} (w : ℕ) (f : α → List β)
    (hf : ∀ x, (f x).length = w) (xs : List α) : (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih,
    List.length_cons]; ring
private lemma take_drop_flatMap_const {α β : Type*} (w : ℕ) (f : α → List β)
    (hf : ∀ x, (f x).length = w) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    ((xs.flatMap f).drop (i * w)).take w = f xs[i] := by
  induction i generalizing xs with
  | zero =>
    rcases xs with _ | ⟨x, xs⟩
    · simp at hi
    · simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (hf x).ge, List.take_of_length_le (hf x).le]
  | succ i ih =>
    rcases xs with _ | ⟨x, xs⟩
    · simp at hi
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [Nat.add_one_mul, Nat.add_comm (i * w) w, ← List.drop_drop,
        List.drop_append_of_le_length (hf x).ge, List.drop_of_length_le (hf x).le, List.nil_append]
      exact ih xs hi

/-! ### 1. Horn CNF Field and Clause Slice Extractors -/

/-- Flattened clause-bitvector payload of `Φ : FinHornCNF`. -/
def cnfPayload (Φ : FinHornCNF) : List Bool :=
  Φ.clauses.flatMap fun c ↦ bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2}
lemma cnfPayload_def (Φ : FinHornCNF) :
    cnfPayload Φ = Φ.clauses.flatMap fun c ↦ bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2} := rfl
/-- Exact length of `cnfPayload Φ`. -/
@[simp, grind =] theorem length_cnfPayload (Φ : FinHornCNF) :
    (cnfPayload Φ).length = Φ.clauses.length * (2 * Φ.numVars) :=
  length_flatMap_const (2 * Φ.numVars) _ (fun c ↦ by simp; omega) Φ.clauses

/-- Bitvector slice for the body of the `i`-th clause of `Φ`. -/
def clauseBodyVec (Φ : FinHornCNF) (i : ℕ) : List Bool :=
  ((cnfPayload Φ).drop (i * (2 * Φ.numVars))).take Φ.numVars
lemma clauseBodyVec_def (Φ : FinHornCNF) (i : ℕ) :
    clauseBodyVec Φ i = ((cnfPayload Φ).drop (i * (2 * Φ.numVars))).take Φ.numVars := rfl
@[simp] lemma length_clauseBodyVec_le (Φ : FinHornCNF) (i : ℕ) :
    (clauseBodyVec Φ i).length ≤ Φ.numVars := by simp [clauseBodyVec_def]
/-- For `i < Φ.clauses.length`, `clauseBodyVec Φ i` equals `bitVec Φ.numVars Φ.clauses[i].1`. -/
@[simp, grind =]
theorem clauseBodyVec_eq_bitVec {Φ : FinHornCNF} {i : ℕ} (hi : i < Φ.clauses.length) :
    clauseBodyVec Φ i = bitVec Φ.numVars Φ.clauses[i].1 := by
  rw [clauseBodyVec_def, cnfPayload_def]
  have hchunk := take_drop_flatMap_const (2 * Φ.numVars)
    (fun c : Finset (Fin Φ.numVars) × Fin Φ.numVars ↦
      bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2}) (fun c ↦ by simp; omega) Φ.clauses hi
  rw [show ((Φ.clauses.flatMap _).drop (i * (2 * Φ.numVars))).take Φ.numVars =
      (((Φ.clauses.flatMap _).drop (i * (2 * Φ.numVars))).take (2 * Φ.numVars)).take Φ.numVars by
    rw [List.take_take, Nat.min_eq_left (by omega)], hchunk,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- Bitvector slice for the head singleton of the `i`-th clause of `Φ`. -/
def clauseHeadVec (Φ : FinHornCNF) (i : ℕ) : List Bool :=
  ((cnfPayload Φ).drop (i * (2 * Φ.numVars) + Φ.numVars)).take Φ.numVars
lemma clauseHeadVec_def (Φ : FinHornCNF) (i : ℕ) :
    clauseHeadVec Φ i =
      ((cnfPayload Φ).drop (i * (2 * Φ.numVars) + Φ.numVars)).take Φ.numVars := rfl
@[simp] lemma length_clauseHeadVec_le (Φ : FinHornCNF) (i : ℕ) :
    (clauseHeadVec Φ i).length ≤ Φ.numVars := by simp [clauseHeadVec_def]
/-- For `i < Φ.clauses.length`, `clauseHeadVec Φ i` equals `bitVec Φ.numVars {Φ.clauses[i].2}`. -/
@[simp, grind =]
theorem clauseHeadVec_eq_bitVec {Φ : FinHornCNF} {i : ℕ} (hi : i < Φ.clauses.length) :
    clauseHeadVec Φ i = bitVec Φ.numVars {Φ.clauses[i].2} := by
  rw [clauseHeadVec_def, cnfPayload_def]
  have hchunk := take_drop_flatMap_const (2 * Φ.numVars)
    (fun c : Finset (Fin Φ.numVars) × Fin Φ.numVars ↦
      bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2}) (fun c ↦ by simp; omega) Φ.clauses hi
  rw [← List.drop_drop, List.take_drop]
  have h2 : Φ.numVars + Φ.numVars = 2 * Φ.numVars := by omega
  rw [h2, hchunk, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
    List.nil_append]

private lemma p_secondUnary :
    ComputableInPolyTime idBV unaryUnit (fun bs ↦ firstFalseIdx (bs.drop (firstFalseIdx bs + 1))) :=
  (p_drop (computableInPolyTime_id idBV) (computableInPolyTime_firstFalseIdx.comp
    computableInPolyTime_succ_unary)).comp computableInPolyTime_firstFalseIdx
private lemma p_afterTwoUnary : ComputableInPolyTime idBV idBV
    (fun bs ↦ bs.drop (firstFalseIdx bs + firstFalseIdx (bs.drop (firstFalseIdx bs + 1)) + 2)) :=
  p_drop (computableInPolyTime_id idBV) (p_add
    (p_add computableInPolyTime_firstFalseIdx p_secondUnary) (computableInPolyTime_const _ _ 2))
private lemma encodeFinHornCNF_split (Φ : FinHornCNF) (rest : List Bool) :
    encodeFinHornCNF Φ ++ rest =
      encodeUnary Φ.numVars ++ (encodeUnary Φ.clauses.length ++ (cnfPayload Φ ++ rest)) := by
  rw [encodeFinHornCNF_def, List.append_assoc, List.append_assoc]; rfl
private lemma firstFalseIdx_encodeFinHornCNF_append (Φ : FinHornCNF) (rest : List Bool) :
    firstFalseIdx (encodeFinHornCNF Φ ++ rest) = Φ.numVars := by
  rw [encodeFinHornCNF_split, firstFalseIdx_encodeUnary_append]
private lemma take_succ_encodeFinHornCNF_append (Φ : FinHornCNF) (rest : List Bool) :
    (encodeFinHornCNF Φ ++ rest).take (Φ.numVars + 1) = encodeUnary Φ.numVars := by
  rw [encodeFinHornCNF_split, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]
private lemma firstFalseIdx_drop_encodeFinHornCNF_append (Φ : FinHornCNF) (rest : List Bool) :
    firstFalseIdx ((encodeFinHornCNF Φ ++ rest).drop (Φ.numVars + 1)) = Φ.clauses.length := by
  rw [encodeFinHornCNF_split, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append, firstFalseIdx_encodeUnary_append]
private def cnfPrefixLen (bs : List Bool) : ℕ :=
  let n := firstFalseIdx bs; let m := firstFalseIdx (bs.drop (n + 1)); n + m + 2 + m * (2 * n)
private lemma cnfPrefixLen_encode_append (Φ : FinHornCNF) (rest : List Bool) :
    cnfPrefixLen (encodeFinHornCNF Φ ++ rest) = (encodeFinHornCNF Φ).length := by
  simp only [cnfPrefixLen, firstFalseIdx_encodeFinHornCNF_append,
    firstFalseIdx_drop_encodeFinHornCNF_append, length_encodeFinHornCNF]
private lemma p_cnfPrefixLen : ComputableInPolyTime idBV unaryUnit cnfPrefixLen :=
  p_add (p_add (p_add computableInPolyTime_firstFalseIdx p_secondUnary)
    (computableInPolyTime_const _ _ 2))
    (p_mul p_secondUnary (p_mul (computableInPolyTime_const _ _ 2)
      computableInPolyTime_firstFalseIdx))

/-- Extracting `FinHornCNF.numVars` is in polynomial time. -/
theorem computableInPolyTime_cnfNumVars :
    ComputableInPolyTime encodeFinHornCNF unaryUnit FinHornCNF.numVars :=
  (p_to_encode computableInPolyTime_firstFalseIdx).reencode fun Φ ↦ congrArg unaryUnit <| by
    simpa using (firstFalseIdx_encodeFinHornCNF_append Φ []).symm
/-- Extracting `FinHornCNF.clauses.length` is in polynomial time. -/
theorem computableInPolyTime_cnfNumClauses :
    ComputableInPolyTime encodeFinHornCNF unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  refine (p_to_encode p_secondUnary).reencode fun Φ ↦ congrArg unaryUnit ?_
  rw [show firstFalseIdx (encodeFinHornCNF Φ) = Φ.numVars by
    simpa using firstFalseIdx_encodeFinHornCNF_append Φ []]
  simpa using (firstFalseIdx_drop_encodeFinHornCNF_append Φ []).symm
/-- Extracting `cnfPayload` from `encodeFinHornCNF` is in polynomial time. -/
theorem computableInPolyTime_cnfPayload :
    ComputableInPolyTime encodeFinHornCNF (id : List Bool → List Bool) cnfPayload := by
  refine p_afterTwoUnary.reencode fun Φ ↦ ?_; dsimp only [id_eq]
  rw [show firstFalseIdx (encodeFinHornCNF Φ) = Φ.numVars by
    simpa using firstFalseIdx_encodeFinHornCNF_append Φ [],
    show firstFalseIdx ((encodeFinHornCNF Φ).drop (Φ.numVars + 1)) = Φ.clauses.length by
    simpa using firstFalseIdx_drop_encodeFinHornCNF_append Φ [],
    encodeFinHornCNF_def, List.drop_append_of_le_length (by simp; omega),
    List.drop_of_length_le (by simp; omega), List.nil_append]; rfl
/-- Extracting `clauseBodyVec Φ i` is in polynomial time. -/
theorem computableInPolyTime_clauseBodyVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ clauseBodyVec p.1 p.2) := by
  have hn := p_l (eb := unaryUnit) computableInPolyTime_cnfNumVars
  exact (p_take (p_drop (p_l computableInPolyTime_cnfPayload)
    (p_mul (computableInPolyTime_snd _ _) (p_mul (computableInPolyTime_const _ _ 2) hn)))
    hn).of_eq fun _ ↦ rfl
/-- Extracting `clauseHeadVec Φ i` is in polynomial time. -/
theorem computableInPolyTime_clauseHeadVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ clauseHeadVec p.1 p.2) := by
  have hn := p_l (eb := unaryUnit) computableInPolyTime_cnfNumVars
  exact (p_take (p_drop (p_l computableInPolyTime_cnfPayload)
    (p_add (p_mul (computableInPolyTime_snd _ _)
      (p_mul (computableInPolyTime_const _ _ 2) hn)) hn)) hn).of_eq fun _ ↦ rfl
/-- Deciding `FinHornCNF.isDefiniteBool` is in polynomial time. -/
theorem computableInPolyTime_cnfIsDefiniteBool :
    ComputableInPolyTime encodeFinHornCNF encodeBool FinHornCNF.isDefiniteBool := by
  have hP := (computableInPolyTime_clauseBodyVec.prodMk computableInPolyTime_clauseHeadVec).comp
    computableInPolyTime_bvDisjoint
  refine (computableInPolyTime_cnfNumClauses.forall_lt hP).of_eq fun Φ ↦ ?_
  rw [FinHornCNF.isDefiniteBool_def, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro h c hc; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hdisj := h i hi; dsimp only [Function.comp_apply] at hdisj
    rwa [clauseBodyVec_eq_bitVec hi, clauseHeadVec_eq_bitVec hi, bvDisjoint_bitVec,
      decide_eq_true_eq, Finset.disjoint_singleton_right] at hdisj
  · intro h i hi; dsimp only [Function.comp_apply]
    rw [clauseBodyVec_eq_bitVec hi, clauseHeadVec_eq_bitVec hi, bvDisjoint_bitVec,
      decide_eq_true_eq, Finset.disjoint_singleton_right]
    exact h Φ.clauses[i] (List.getElem_mem hi)

/-! ### 2. Hypergraph Extractors and Sperner Check -/

/-- Flattened hyperedge-bitvector payload of `H : FinHypergraph`. -/
def hgPayload (H : FinHypergraph) : List Bool := H.edges.flatMap (bitVec H.numVars)
lemma hgPayload_def (H : FinHypergraph) : hgPayload H = H.edges.flatMap (bitVec H.numVars) := rfl
/-- Exact length of `hgPayload H`. -/
@[simp, grind =] theorem length_hgPayload (H : FinHypergraph) :
    (hgPayload H).length = H.edges.length * H.numVars :=
  length_flatMap_const H.numVars (bitVec H.numVars) (fun _ ↦ length_bitVec _ _) H.edges

/-- Bitvector slice for the `i`-th hyperedge of `H`. -/
def hgEdgeVec (H : FinHypergraph) (i : ℕ) : List Bool :=
  ((hgPayload H).drop (i * H.numVars)).take H.numVars
lemma hgEdgeVec_def (H : FinHypergraph) (i : ℕ) :
    hgEdgeVec H i = ((hgPayload H).drop (i * H.numVars)).take H.numVars := rfl
@[simp] lemma length_hgEdgeVec_le (H : FinHypergraph) (i : ℕ) :
    (hgEdgeVec H i).length ≤ H.numVars := by simp [hgEdgeVec_def]
/-- For `i < H.edges.length`, `hgEdgeVec H i` equals `bitVec H.numVars H.edges[i]`. -/
@[simp, grind =]
theorem hgEdgeVec_eq_bitVec {H : FinHypergraph} {i : ℕ} (hi : i < H.edges.length) :
    hgEdgeVec H i = bitVec H.numVars H.edges[i] := by
  rw [hgEdgeVec_def, hgPayload_def]
  exact take_drop_flatMap_const H.numVars (bitVec H.numVars) (fun _ ↦ length_bitVec _ _) H.edges hi

private lemma encodeFinHypergraph_split (H : FinHypergraph) (rest : List Bool) :
    encodeFinHypergraph H ++ rest =
      encodeUnary H.numVars ++ (encodeUnary H.edges.length ++ (hgPayload H ++ rest)) := by
  rw [encodeFinHypergraph_def, List.append_assoc, List.append_assoc]; rfl
private lemma firstFalseIdx_encodeFinHypergraph_append (H : FinHypergraph) (rest : List Bool) :
    firstFalseIdx (encodeFinHypergraph H ++ rest) = H.numVars := by
  rw [encodeFinHypergraph_split, firstFalseIdx_encodeUnary_append]
private lemma firstFalseIdx_drop_encodeFinHypergraph_append (H : FinHypergraph) (rest : List Bool) :
    firstFalseIdx ((encodeFinHypergraph H ++ rest).drop (H.numVars + 1)) = H.edges.length := by
  rw [encodeFinHypergraph_split, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append, firstFalseIdx_encodeUnary_append]
private def hgPrefixLen (bs : List Bool) : ℕ :=
  let n := firstFalseIdx bs; let m := firstFalseIdx (bs.drop (n + 1)); n + m + 2 + m * n
private lemma hgPrefixLen_encode_append (H : FinHypergraph) (rest : List Bool) :
    hgPrefixLen (encodeFinHypergraph H ++ rest) = (encodeFinHypergraph H).length := by
  simp only [hgPrefixLen, firstFalseIdx_encodeFinHypergraph_append,
    firstFalseIdx_drop_encodeFinHypergraph_append, length_encodeFinHypergraph]
private lemma p_hgPrefixLen : ComputableInPolyTime idBV unaryUnit hgPrefixLen :=
  p_add (p_add (p_add computableInPolyTime_firstFalseIdx p_secondUnary)
    (computableInPolyTime_const _ _ 2)) (p_mul p_secondUnary computableInPolyTime_firstFalseIdx)

/-- Extracting `FinHypergraph.numVars` is in polynomial time. -/
theorem computableInPolyTime_hgNumVars :
    ComputableInPolyTime encodeFinHypergraph unaryUnit FinHypergraph.numVars :=
  (p_to_encode computableInPolyTime_firstFalseIdx).reencode fun H ↦ congrArg unaryUnit <| by
    simpa using (firstFalseIdx_encodeFinHypergraph_append H []).symm
/-- Extracting `FinHypergraph.edges.length` is in polynomial time. -/
theorem computableInPolyTime_hgNumEdges :
    ComputableInPolyTime encodeFinHypergraph unaryUnit (fun H ↦ H.edges.length) := by
  refine (p_to_encode p_secondUnary).reencode fun H ↦ congrArg unaryUnit ?_
  rw [show firstFalseIdx (encodeFinHypergraph H) = H.numVars by
    simpa using firstFalseIdx_encodeFinHypergraph_append H []]
  simpa using (firstFalseIdx_drop_encodeFinHypergraph_append H []).symm
/-- Extracting `hgPayload` from `encodeFinHypergraph` is in polynomial time. -/
theorem computableInPolyTime_hgPayload :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool) hgPayload := by
  refine p_afterTwoUnary.reencode fun H ↦ ?_; dsimp only [id_eq]
  rw [show firstFalseIdx (encodeFinHypergraph H) = H.numVars by
    simpa using firstFalseIdx_encodeFinHypergraph_append H [],
    show firstFalseIdx ((encodeFinHypergraph H).drop (H.numVars + 1)) = H.edges.length by
    simpa using firstFalseIdx_drop_encodeFinHypergraph_append H [],
    encodeFinHypergraph_def, List.drop_append_of_le_length (by simp; omega),
    List.drop_of_length_le (by simp; omega), List.nil_append]; rfl
/-- Extracting `hgEdgeVec H i` is in polynomial time. -/
theorem computableInPolyTime_hgEdgeVec :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ hgEdgeVec p.1 p.2) := by
  have hn := p_l (eb := unaryUnit) computableInPolyTime_hgNumVars
  exact (p_take (p_drop (p_l computableInPolyTime_hgPayload)
    (p_mul (computableInPolyTime_snd _ _) hn)) hn).of_eq fun _ ↦ rfl

/-- Executable test checking whether `H : FinHypergraph` is a Sperner antichain. -/
def FinHypergraph.isSpernerBool (H : FinHypergraph) : Bool :=
  H.edges.all fun E₁ ↦ H.edges.all fun E₂ ↦ decide (E₁ ⊆ E₂ → E₁ = E₂)
lemma FinHypergraph.isSpernerBool_def (H : FinHypergraph) :
    H.isSpernerBool = H.edges.all fun E₁ ↦ H.edges.all fun E₂ ↦ decide (E₁ ⊆ E₂ → E₁ = E₂) := rfl
/-- `H.isSpernerBool = true` iff `H.toFinset` is an inclusion antichain. -/
@[simp, grind =]
theorem FinHypergraph.isSpernerBool_eq_true_iff {H : FinHypergraph} :
    H.isSpernerBool = true ↔
      IsAntichain (· ⊆ ·) (H.toFinset : Set (Finset (Fin H.numVars))) := by
  rw [FinHypergraph.isSpernerBool_def, List.all_eq_true]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h E₁ hE₁ E₂ hE₂ hne hsub
    rw [Finset.mem_coe, FinHypergraph.mem_toFinset_iff] at hE₁ hE₂
    exact hne (h E₁ hE₁ E₂ hE₂ hsub)
  · intro h E₁ hE₁ E₂ hE₂ hsub; by_contra hne
    exact h (FinHypergraph.mem_toFinset_iff.mpr hE₁)
      (FinHypergraph.mem_toFinset_iff.mpr hE₂) hne hsub
/-- Deciding `FinHypergraph.isSpernerBool` is in polynomial time. -/
theorem computableInPolyTime_isSpernerBool :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.isSpernerBool := by
  have he1 := p_l (eb := unaryUnit) computableInPolyTime_hgEdgeVec
  have hH2 := p_l (eb := unaryUnit) (p_l (eb := unaryUnit)
    (computableInPolyTime_id encodeFinHypergraph))
  have he2 := (hH2.prodMk (computableInPolyTime_snd _ _)).comp computableInPolyTime_hgEdgeVec
  have hinner := (p_l computableInPolyTime_hgNumEdges).forall_lt
    (((he1.prodMk he2).comp computableInPolyTime_bvSubset).not.or
      ((he1.prodMk he2).comp computableInPolyTime_bvEq))
  refine (computableInPolyTime_hgNumEdges.forall_lt hinner).of_eq fun H ↦ ?_
  rw [FinHypergraph.isSpernerBool_def, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_range, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, decide_eq_true_eq]
  constructor
  · intro h E₁ hE₁ E₂ hE₂ hsub
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hE₂
    have hij := h i hi j hj; dsimp only [Function.comp_apply, id_eq] at hij
    rw [hgEdgeVec_eq_bitVec hi, hgEdgeVec_eq_bitVec hj, bvSubset_bitVec, bvEq_bitVec] at hij
    exact hij.elim (fun hn ↦ (hn (decide_eq_true hsub)).elim) (fun h ↦ decide_eq_true_eq.mp h)
  · intro h i hi j hj; dsimp only [Function.comp_apply, id_eq] at hj ⊢
    rw [hgEdgeVec_eq_bitVec hi, hgEdgeVec_eq_bitVec hj, bvSubset_bitVec, bvEq_bitVec]
    by_cases hsub : H.edges[i] ⊆ H.edges[j]
    · exact Or.inr (decide_eq_true (h _ (List.getElem_mem hi) _ (List.getElem_mem hj) hsub))
    · exact Or.inl (by simp [hsub])

/-! ### 3. Query and Pair Field Extractors -/

/-- Extracting `CoreQuery.cnf` is in polynomial time. -/
theorem computableInPolyTime_coreQuery_cnf :
    ComputableInPolyTime encodeCoreQuery encodeFinHornCNF CoreQuery.cnf := by
  refine (p_take (computableInPolyTime_id idBV) p_cnfPrefixLen).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodeCoreQuery_def, cnfPrefixLen_encode_append,
    List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
/-- Extracting the subset bitvector of `CoreQuery` is in polynomial time. -/
theorem computableInPolyTime_coreQuery_subsetVec :
    ComputableInPolyTime encodeCoreQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.cnf.numVars q.subset) := by
  refine (p_drop (computableInPolyTime_id idBV) p_cnfPrefixLen).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodeCoreQuery_def, cnfPrefixLen_encode_append,
    List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append]
/-- Extracting `ImplicateExtQuery.cnf` is in polynomial time. -/
theorem computableInPolyTime_implicateExtQuery_cnf :
    ComputableInPolyTime encodeImplicateExtQuery encodeFinHornCNF ImplicateExtQuery.cnf := by
  refine (p_take (computableInPolyTime_id idBV) p_cnfPrefixLen).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodeImplicateExtQuery_def, List.append_assoc,
    cnfPrefixLen_encode_append, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
/-- Extracting the required-subset bitvector of `ImplicateExtQuery` is in polynomial time. -/
theorem computableInPolyTime_implicateExtQuery_reqVec :
    ComputableInPolyTime encodeImplicateExtQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.cnf.numVars q.req) := by
  refine (p_take (p_drop (computableInPolyTime_id idBV) p_cnfPrefixLen)
    computableInPolyTime_firstFalseIdx).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodeImplicateExtQuery_def, List.append_assoc,
    cnfPrefixLen_encode_append, firstFalseIdx_encodeFinHornCNF_append,
    List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
/-- Extracting the forbidden-subset bitvector of `ImplicateExtQuery` is in polynomial time. -/
theorem computableInPolyTime_implicateExtQuery_forbVec :
    ComputableInPolyTime encodeImplicateExtQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.cnf.numVars q.forb) := by
  refine (p_drop (computableInPolyTime_id idBV)
    (p_add p_cnfPrefixLen computableInPolyTime_firstFalseIdx)).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodeImplicateExtQuery_def, List.append_assoc,
    cnfPrefixLen_encode_append, firstFalseIdx_encodeFinHornCNF_append, ← List.drop_drop,
    List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append,
    List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
/-- Extracting `PISQuery.hg` is in polynomial time. -/
theorem computableInPolyTime_pisQuery_hg :
    ComputableInPolyTime encodePISQuery encodeFinHypergraph PISQuery.hg := by
  refine (p_take (computableInPolyTime_id idBV) p_hgPrefixLen).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodePISQuery_def, hgPrefixLen_encode_append,
    List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
/-- Extracting the subset bitvector of `PISQuery` is in polynomial time. -/
theorem computableInPolyTime_pisQuery_subsetVec :
    ComputableInPolyTime encodePISQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.hg.numVars q.subset) := by
  refine (p_drop (computableInPolyTime_id idBV) p_hgPrefixLen).reencode fun q ↦ ?_
  dsimp only [id_eq]; rw [encodePISQuery_def, hgPrefixLen_encode_append,
    List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append]
/-- Extracting `HornCNFPair.fst` is in polynomial time. -/
theorem computableInPolyTime_hornCNFPair_fst :
    ComputableInPolyTime encodeHornCNFPair encodeFinHornCNF HornCNFPair.fst := by
  refine (p_take (computableInPolyTime_id idBV) p_cnfPrefixLen).reencode fun p ↦ ?_
  dsimp only [id_eq]; rw [encodeHornCNFPair_def, List.append_assoc, cnfPrefixLen_encode_append,
    List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
/-- Extracting `HornCNFPair.snd` is in polynomial time. -/
theorem computableInPolyTime_hornCNFPair_snd :
    ComputableInPolyTime encodeHornCNFPair encodeFinHornCNF HornCNFPair.snd := by
  have hid := computableInPolyTime_id idBV
  refine (p_app (p_take hid (computableInPolyTime_firstFalseIdx.comp
    computableInPolyTime_succ_unary)) (p_drop hid p_cnfPrefixLen)).reencode fun p ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have henc : encodeHornCNFPair p = encodeFinHornCNF p.fst ++ (encodeUnary p.sndClauses.length ++
      p.sndClauses.flatMap fun c ↦ bitVec p.numVars c.1 ++ bitVec p.numVars {c.2}) := by
    rw [encodeHornCNFPair_def, List.append_assoc]
  have hn : firstFalseIdx (encodeHornCNFPair p) = p.numVars := by
    rw [henc, firstFalseIdx_encodeFinHornCNF_append, HornCNFPair.fst_numVars]
  have htake : (encodeHornCNFPair p).take (p.numVars + 1) = encodeUnary p.numVars := by
    rw [henc]; exact take_succ_encodeFinHornCNF_append p.fst _
  have hdrop : (encodeHornCNFPair p).drop (cnfPrefixLen (encodeHornCNFPair p)) =
      encodeUnary p.sndClauses.length ++
        p.sndClauses.flatMap fun c ↦ bitVec p.numVars c.1 ++ bitVec p.numVars {c.2} := by
    rw [henc, cnfPrefixLen_encode_append, List.drop_append_of_le_length le_rfl,
      List.drop_of_length_le le_rfl, List.nil_append]
  rw [hn, htake, hdrop, encodeFinHornCNF_def, List.append_assoc]; cases p; rfl

/-! ### 4. Hypergraph Output Assembly Helpers -/

/-- Assembling a polynomial-time `FinHypergraph`-valued map from polynomial-time `numVars`,
`edges.length`, and `hgPayload` components. -/
theorem computableInPolyTime_encodeFinHypergraph_of_parts {α αΓ : Type}
    {ea : α → List αΓ} {f : α → FinHypergraph}
    (hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).numVars))
    (hm : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).edges.length))
    (hp : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ hgPayload (f x))) :
    ComputableInPolyTime ea encodeFinHypergraph f :=
  p_of_encode ((p_app (p_app (hn.comp computableInPolyTime_encodeUnary)
    (hm.comp computableInPolyTime_encodeUnary)) hp).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]; rw [encodeFinHypergraph_def, hgPayload_def])

/-- Assembling a polynomial-time `Option FinHypergraph`-valued map from a Boolean validity flag
and `numVars`, `edges.length`, and `hgPayload` components on `some` outputs. -/
theorem computableInPolyTime_encodeOptionFinHypergraph_of_bool_parts {α αΓ : Type}
    {ea : α → List αΓ} {f : α → Option FinHypergraph}
    {ok : α → Bool} {numVars numEdges : α → ℕ} {payload : α → List Bool}
    (hok : ComputableInPolyTime ea encodeBool ok) (hn : ComputableInPolyTime ea unaryUnit numVars)
    (hm : ComputableInPolyTime ea unaryUnit numEdges)
    (hp : ComputableInPolyTime ea (id : List Bool → List Bool) payload)
    (hspec : ∀ x, match f x with
      | none => ok x = false
      | some H => ok x = true ∧ H.numVars = numVars x ∧
          H.edges.length = numEdges x ∧ hgPayload H = payload x) :
    ComputableInPolyTime ea encodeOptionFinHypergraph f := by
  rcases computableInPolyTime_iff.mp hok with ⟨Mok⟩
  let _ := Mok.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mok.inputAlphabet
  have hsome := p_cons (computableInPolyTime_const ea encodeBool true) (p_app
    (p_app (hn.comp computableInPolyTime_encodeUnary)
      (hm.comp computableInPolyTime_encodeUnary)) hp)
  refine p_of_encode ((hok.ite hsome (computableInPolyTime_const _ _ [false])).of_eq fun x ↦ ?_)
  have hs := hspec x; cases hfx : f x with
  | none => rw [hfx] at hs; simp [hs, encodeOptionFinHypergraph_none]
  | some H =>
    rw [hfx] at hs; rcases hs with ⟨hokt, hnEq, hmEq, hpEq⟩
    simp [hokt, encodeOptionFinHypergraph_some, encodeFinHypergraph_def, ← hgPayload_def,
      hnEq, hmEq, hpEq]

end Papers.arxiv_2301_05461
