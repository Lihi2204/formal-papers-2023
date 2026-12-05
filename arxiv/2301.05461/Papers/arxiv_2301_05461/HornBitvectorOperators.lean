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

public import Papers.arxiv_2301_05461.CarrierExtractors
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Polynomial-Time Bitvector Horn and Hypergraph Operators

Polynomial-time bitvector implementations of forward chaining, circular CNF forward chaining,
implicate core iteration (`algCoreVec`), and potential implicate set iteration (`algPISVec`)
for *Hypergraph Horn Functions* (`hypergraph_horn.tex`, Section 5),
placed strictly inside `Papers.arxiv_2301_05461`.

## Main declarations

- `forwardChainStepVec`, `forwardChainVec` (Horn CNF bitvector forward chaining).
- `circForwardChainStepVec`, `circForwardChainVec` (circular CNF bitvector forward chaining).
- `coreStepVec`, `algCoreVec` (bitvector implicate core operator $\mathrm{IS}_\Phi$).
- `pisStepVec`, `algPISVec` (bitvector potential implicate set operator $\mathcal{P}_\mathcal{K}$).
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability

/-! ### 0. Internal Polynomial-Time Combinators and Bitvector Helpers -/

private abbrev idBV : List Bool → List Bool := id

private lemma p_l {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf
private lemma p_r {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → γ}
    (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ g p.2) :=
  (computableInPolyTime_snd ea eb).comp hg
private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD
private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma p_take {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {n : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea idBV (fun x ↦ (f x).take (n x)) :=
  ((hf.prodMk hn).comp computableInPolyTime_listTake).of_eq fun x ↦ listTake_eq_take (f x, n x)
private lemma p_drop {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {n : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea idBV (fun x ↦ (f x).drop (n x)) :=
  ((hf.prodMk hn).comp computableInPolyTime_listDrop).of_eq fun x ↦ listDrop_eq_drop (f x, n x)
private lemma getD_bitVec_nat {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (hk : k < n) :
    (bitVec n S).getD k false = decide ((⟨k, hk⟩ : Fin n) ∈ S) :=
  getD_bitVec_fin S ⟨k, hk⟩
private lemma range_map_eq_bitVec {n : ℕ} (f : ℕ → Bool) (S : Finset (Fin n))
    (h : ∀ k (_hk : k < n), f k = decide ((⟨k, _hk⟩ : Fin n) ∈ S)) :
    (List.range n).map f = bitVec n S := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hkn : k < n := by simpa using hk
  simp only [List.getElem_map, List.getElem_range, bitVec_def, List.getElem_finRange, Fin.cast_mk]
  exact h k hkn
private lemma take_drop_flatMap_const {α β : Type*} (w : ℕ) (f : α → List β)
    (hf : ∀ x, (f x).length = w) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    ((xs.flatMap f).drop (i * w)).take w = f xs[i] := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (hf x).ge, List.take_of_length_le (hf x).le]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [Nat.add_one_mul, Nat.add_comm (i * w) w, ← List.drop_drop,
        List.drop_append_of_le_length (hf x).ge, List.drop_of_length_le (hf x).le, List.nil_append]
      exact ih xs hi
private lemma iterUnary_const_bitVec {α : Type} {n : ℕ} (a : α) (fV : α → List Bool → List Bool)
    (fS : Finset (Fin n) → Finset (Fin n))
    (hf : ∀ T, fV a (bitVec n T) = bitVec n (fS T)) (S : Finset (Fin n)) (k : ℕ) :
    iterUnary (fun p : ((α × List Bool) × ℕ) × List Bool ↦ fV p.1.1.1 p.2)
      Prod.snd (a, bitVec n S) k = bitVec n ((fS^[k]) S) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterUnary_succ]; dsimp only; rw [ih, hf, Function.iterate_succ_apply']
private lemma p_iter_step {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (step : α → List Bool → List Bool) {bound : α × List Bool → ℕ}
    (hstep : ComputableInPolyTime (encodeProdList ea idBV) idBV (fun p ↦ step p.1 p.2))
    (hbound : ComputableInPolyTime (encodeProdList ea idBV) unaryUnit bound)
    (hlen : ∀ a xs, (step a xs).length ≤ (ea a).length) :
    ComputableInPolyTime (encodeProdList ea idBV) idBV
      (fun p ↦ iterUnary (fun q : ((α × List Bool) × ℕ) × List Bool ↦ step q.1.1.1 q.2)
        Prod.snd p (bound p)) := by
  let _ := Fintype.ofFinite αΓ
  let enc0 := encodeProdList ea idBV
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) idBV
  have ha : ComputableInPolyTime encS ea (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.1.1.1) :=
    p_l (p_l (p_l (computableInPolyTime_id ea)))
  have hs : ComputableInPolyTime encS idBV
      (fun q : ((α × List Bool) × ℕ) × List Bool ↦ step q.1.1.1 q.2) :=
    (ha.prodMk (computableInPolyTime_snd _ _)).comp hstep
  refine hbound.iterate_unary (computableInPolyTime_snd _ _) hs Polynomial.X fun ⟨a, xs⟩ j _ ↦ ?_
  simp only [Polynomial.eval_X, length_encodeProdList, id_eq]
  cases j with
  | zero => simp
  | succ j => rw [iterUnary_succ]; dsimp only; exact (hlen _ _).trans (Nat.le_add_right _ _)

/-! ### 1. Polynomial-Time Forward Chaining on Horn CNFs -/

/-- One-step bitvector forward chaining operator for `Φ : FinHornCNF`. -/
def forwardChainStepVec (Φ : FinHornCNF) (xs : List Bool) : List Bool :=
  (List.range Φ.numVars).map fun j ↦ xs.getD j false ||
    (List.range Φ.clauses.length).any fun i ↦
      bvSubset (clauseBodyVec Φ i) xs && (clauseHeadVec Φ i).getD j false
lemma forwardChainStepVec_def (Φ : FinHornCNF) (xs : List Bool) :
    forwardChainStepVec Φ xs = (List.range Φ.numVars).map fun j ↦ xs.getD j false ||
      (List.range Φ.clauses.length).any fun i ↦
        bvSubset (clauseBodyVec Φ i) xs && (clauseHeadVec Φ i).getD j false := rfl
@[simp, grind =] lemma length_forwardChainStepVec (Φ : FinHornCNF) (xs : List Bool) :
    (forwardChainStepVec Φ xs).length = Φ.numVars := by simp [forwardChainStepVec_def]
/-- `forwardChainStepVec Φ (bitVec Φ.numVars S)` equals
`bitVec Φ.numVars (forwardChainStep Φ.toFinset S)`. -/
@[simp, grind =]
theorem forwardChainStepVec_bitVec (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)) :
    forwardChainStepVec Φ (bitVec Φ.numVars S) =
      bitVec Φ.numVars (forwardChainStep Φ.toFinset S) := by
  rw [forwardChainStepVec_def]; refine range_map_eq_bitVec _ _ fun k hk ↦ ?_
  rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    mem_forwardChainStep_iff]
  simp only [List.mem_range, Bool.and_eq_true, getD_bitVec_nat S hk, decide_eq_true_eq,
    FinHornCNF.mem_toFinset_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, hsub, hhd⟩
    rw [clauseBodyVec_eq_bitVec hi, bvSubset_bitVec, decide_eq_true_eq] at hsub
    rw [clauseHeadVec_eq_bitVec hi, getD_bitVec_nat _ hk, decide_eq_true_eq,
      Finset.mem_singleton] at hhd
    refine ⟨Φ.clauses[i].1, ?_, hsub⟩; convert List.getElem_mem hi
  · rintro ⟨B, hB, hBS⟩; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hB; refine ⟨i, hi, ?_, ?_⟩
    · rw [clauseBodyVec_eq_bitVec hi, bvSubset_bitVec, decide_eq_true_eq]
      exact (congrArg Prod.fst heq).symm ▸ hBS
    · rw [clauseHeadVec_eq_bitVec hi, getD_bitVec_nat _ hk, decide_eq_true_eq,
        Finset.mem_singleton]
      exact (congrArg Prod.snd heq).symm
/-- Computing `forwardChainStepVec` is in polynomial time. -/
theorem computableInPolyTime_forwardChainStepVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ forwardChainStepVec p.1 p.2) := by
  let enc0 := encodeProdList encodeFinHornCNF idBV; let enc1 := encodeProdList enc0 unaryUnit
  have hΦ1 : ComputableInPolyTime enc1 encodeFinHornCNF
      (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.1.1) := p_l (p_l (computableInPolyTime_id _))
  have hxs1 : ComputableInPolyTime enc1 idBV
      (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.1.2) := p_l (p_r (computableInPolyTime_id _))
  have hj1 : ComputableInPolyTime enc1 unaryUnit (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hΦ2 := p_l (eb := unaryUnit) hΦ1; have hi2 := computableInPolyTime_snd enc1 unaryUnit
  have hP := (((hΦ2.prodMk hi2).comp computableInPolyTime_clauseBodyVec).prodMk
    (p_l (eb := unaryUnit) hxs1) |>.comp computableInPolyTime_bvSubset).and
    (p_getD ((hΦ2.prodMk hi2).comp computableInPolyTime_clauseHeadVec)
      (p_l (eb := unaryUnit) hj1))
  exact ((p_l computableInPolyTime_cnfNumVars).build_bool_list
    ((p_getD hxs1 hj1).or ((hΦ1.comp computableInPolyTime_cnfNumClauses).exists_lt hP))).of_eq
    fun _ ↦ rfl

/-- Iterated bitvector forward chaining operator for `Φ : FinHornCNF` (`Φ.numVars` steps). -/
def forwardChainVec (Φ : FinHornCNF) (xs : List Bool) : List Bool :=
  iterUnary (fun p : ((FinHornCNF × List Bool) × ℕ) × List Bool ↦ forwardChainStepVec p.1.1.1 p.2)
    Prod.snd (Φ, xs) Φ.numVars
lemma forwardChainVec_def (Φ : FinHornCNF) (xs : List Bool) : forwardChainVec Φ xs = iterUnary
    (fun p : ((FinHornCNF × List Bool) × ℕ) × List Bool ↦ forwardChainStepVec p.1.1.1 p.2)
    Prod.snd (Φ, xs) Φ.numVars := rfl
@[simp] lemma length_forwardChainVec_le (Φ : FinHornCNF) (xs : List Bool) :
    (forwardChainVec Φ xs).length ≤ max Φ.numVars xs.length := by
  rw [forwardChainVec_def]
  cases h : Φ.numVars with | zero => simp | succ k => rw [iterUnary_succ]; simp [h]
/-- `forwardChainVec Φ (bitVec Φ.numVars S)` equals
`bitVec Φ.numVars (forwardChain Φ.toFinset S)`. -/
@[simp, grind =] theorem forwardChainVec_bitVec (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)) :
    forwardChainVec Φ (bitVec Φ.numVars S) = bitVec Φ.numVars (forwardChain Φ.toFinset S) := by
  rw [forwardChainVec_def, forwardChain_def, Fintype.card_fin]
  exact iterUnary_const_bitVec Φ forwardChainStepVec (forwardChainStep Φ.toFinset)
    (forwardChainStepVec_bitVec Φ) S Φ.numVars
/-- Computing `forwardChainVec` is in polynomial time. -/
theorem computableInPolyTime_forwardChainVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ forwardChainVec p.1 p.2) :=
  (p_iter_step forwardChainStepVec computableInPolyTime_forwardChainStepVec
    (p_l computableInPolyTime_cnfNumVars)
    fun Φ xs ↦ by
      simp only [length_forwardChainStepVec, encodeFinHornCNF_def]; simp; omega).of_eq
    fun _ ↦ rfl

/-! ### 2. Polynomial-Time Forward Chaining on Circular CNFs -/

/-- One-step bitvector forward chaining for circular CNF of `m` hyperedges in `esVec` over
`n` variables. -/
def circForwardChainStepVec (n m : ℕ) (esVec xs : List Bool) : List Bool :=
  (List.range n).map fun j ↦ xs.getD j false || (List.range m).any fun i ↦
    let diff := bvSdiff ((esVec.drop (i * n)).take n) xs
    decide (bvCard diff = 1) && diff.getD j false

lemma circForwardChainStepVec_def (n m : ℕ) (esVec xs : List Bool) :
    circForwardChainStepVec n m esVec xs = (List.range n).map fun j ↦ xs.getD j false ||
      (List.range m).any fun i ↦
        let diff := bvSdiff ((esVec.drop (i * n)).take n) xs
        decide (bvCard diff = 1) && diff.getD j false := rfl
@[simp, grind =] lemma length_circForwardChainStepVec (n m : ℕ) (esVec xs : List Bool) :
    (circForwardChainStepVec n m esVec xs).length = n := by simp [circForwardChainStepVec_def]
private lemma card_eq_one_and_mem_iff_eq_singleton {α : Type*} {A : Finset α} {v : α} :
    A.card = 1 ∧ v ∈ A ↔ A = {v} := by
  constructor
  · rintro ⟨hc, hv⟩; obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    rw [hw] at hv ⊢; simp only [Finset.mem_singleton] at hv; rw [hv]
  · rintro rfl; simp
/-- `circForwardChainStepVec n es.length (es.flatMap (bitVec n)) (bitVec n S)` equals
`bitVec n (forwardChainStep (circularCNF es.toFinset) S)`. -/
@[simp, grind =]
theorem circForwardChainStepVec_bitVec (n : ℕ) (es : List (Finset (Fin n)))
    (S : Finset (Fin n)) :
    circForwardChainStepVec n es.length (es.flatMap (bitVec n)) (bitVec n S) =
      bitVec n (forwardChainStep (circularCNF es.toFinset) S) := by
  rw [circForwardChainStepVec_def]; refine range_map_eq_bitVec _ _ fun k hk ↦ ?_
  rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    mem_forwardChainStep_circularCNF_iff]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, getD_bitVec_nat S hk,
    List.mem_toFinset]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, hc, hv⟩
    have hslice := take_drop_flatMap_const n (bitVec n) (fun _ ↦ length_bitVec _ _) es hi
    rw [hslice, bvSdiff_bitVec] at hc hv
    rw [bvCard_bitVec] at hc; rw [getD_bitVec_nat _ hk, decide_eq_true_eq] at hv
    exact ⟨es[i], List.getElem_mem hi, card_eq_one_and_mem_iff_eq_singleton.mp ⟨hc, hv⟩⟩
  · rintro ⟨E, hE, hEq⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
    have hslice := take_drop_flatMap_const n (bitVec n) (fun _ ↦ length_bitVec _ _) es hi
    refine ⟨i, hi, ?_, ?_⟩
    · rw [hslice, bvSdiff_bitVec, bvCard_bitVec, hEq, Finset.card_singleton]
    · rw [hslice, bvSdiff_bitVec, getD_bitVec_nat _ hk, decide_eq_true_eq, hEq,
        Finset.mem_singleton]
/-- Computing `circForwardChainStepVec` is in polynomial time. -/
theorem computableInPolyTime_circForwardChainStepVec :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ circForwardChainStepVec p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) idBV) idBV
  let enc1 := encodeProdList enc0 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool ↦ p.1.1.1) :=
    p_l (p_l (p_l (computableInPolyTime_id unaryUnit)))
  have hm0 : ComputableInPolyTime enc0 unaryUnit
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool ↦ p.1.1.2) :=
    p_l (p_l (p_r (computableInPolyTime_id unaryUnit)))
  have hes0 : ComputableInPolyTime enc0 idBV
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool ↦ p.1.2) :=
    p_l (p_r (computableInPolyTime_id id))
  have hxs0 : ComputableInPolyTime enc0 idBV
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool ↦ p.2) := computableInPolyTime_snd _ _
  have hxs1 := p_l (eb := unaryUnit) hxs0
  have hj1 := computableInPolyTime_snd enc0 unaryUnit
  have hn2 := p_l (eb := unaryUnit) (p_l (eb := unaryUnit) hn0)
  have hdiff := ((p_take (p_drop (p_l (eb := unaryUnit) (p_l (eb := unaryUnit) hes0))
    (p_mul (computableInPolyTime_snd enc1 unaryUnit) hn2)) hn2).prodMk
    (p_l (eb := unaryUnit) hxs1)).comp computableInPolyTime_bvSdiff
  have hP := (p_eq (hdiff.comp computableInPolyTime_bvCard) (computableInPolyTime_const _ _ 1)).and
    (p_getD hdiff (p_l (eb := unaryUnit) hj1))
  exact (hn0.build_bool_list
    ((p_getD hxs1 hj1).or ((p_l (eb := unaryUnit) hm0).exists_lt hP))).of_eq fun _ ↦ rfl

/-- Iterated bitvector forward chaining for circular CNF (`n` steps). -/
def circForwardChainVec (n m : ℕ) (esVec xs : List Bool) : List Bool :=
  iterUnary (fun q : ((((ℕ × ℕ) × List Bool) × List Bool) × ℕ) × List Bool ↦
      circForwardChainStepVec q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
    Prod.snd (((n, m), esVec), xs) n
lemma circForwardChainVec_def (n m : ℕ) (esVec xs : List Bool) :
    circForwardChainVec n m esVec xs = iterUnary
      (fun q : ((((ℕ × ℕ) × List Bool) × List Bool) × ℕ) × List Bool ↦
        circForwardChainStepVec q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
      Prod.snd (((n, m), esVec), xs) n := rfl
@[simp] lemma length_circForwardChainVec_le (n m : ℕ) (esVec xs : List Bool) :
    (circForwardChainVec n m esVec xs).length ≤ max n xs.length := by
  rw [circForwardChainVec_def]; cases n with | zero => simp | succ k => rw [iterUnary_succ]; simp
/-- `circForwardChainVec n es.length (es.flatMap (bitVec n)) (bitVec n S)` equals
`bitVec n (forwardChain (circularCNF es.toFinset) S)`. -/
@[simp, grind =]
theorem circForwardChainVec_bitVec (n : ℕ) (es : List (Finset (Fin n))) (S : Finset (Fin n)) :
    circForwardChainVec n es.length (es.flatMap (bitVec n)) (bitVec n S) =
      bitVec n (forwardChain (circularCNF es.toFinset) S) := by
  rw [circForwardChainVec_def, forwardChain_def, Fintype.card_fin]
  exact iterUnary_const_bitVec ((n, es.length), es.flatMap (bitVec n))
    (fun a acc ↦ circForwardChainStepVec a.1.1 a.1.2 a.2 acc)
    (forwardChainStep (circularCNF es.toFinset)) (circForwardChainStepVec_bitVec n es) S n
/-- Computing `circForwardChainVec` is in polynomial time. -/
theorem computableInPolyTime_circForwardChainVec :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ circForwardChainVec p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (p_iter_step (fun a xs ↦ circForwardChainStepVec a.1.1 a.1.2 a.2 xs)
    computableInPolyTime_circForwardChainStepVec
    (p_l (p_l (p_l (computableInPolyTime_id unaryUnit))))
    fun ⟨⟨n, m⟩, esVec⟩ xs ↦ by
      rw [length_circForwardChainStepVec]
      simp only [length_encodeProdList, length_unaryUnit, id_eq]; omega).of_eq fun _ ↦ rfl

/-! ### 3. Polynomial-Time Implicate Core Operator (`algCoreVec`) -/

/-- One-step bitvector implicate core operator for `Φ : FinHornCNF`. -/
def coreStepVec (Φ : FinHornCNF) (xs : List Bool) : List Bool :=
  (List.range Φ.numVars).map fun v ↦
    xs.getD v false && (forwardChainVec Φ (bvErase xs v)).getD v false
lemma coreStepVec_def (Φ : FinHornCNF) (xs : List Bool) : coreStepVec Φ xs =
    (List.range Φ.numVars).map fun v ↦
      xs.getD v false && (forwardChainVec Φ (bvErase xs v)).getD v false := rfl
@[simp, grind =] lemma length_coreStepVec (Φ : FinHornCNF) (xs : List Bool) :
    (coreStepVec Φ xs).length = Φ.numVars := by simp [coreStepVec_def]
/-- `coreStepVec Φ (bitVec Φ.numVars S)` equals
`bitVec Φ.numVars (coreStep Φ.toFinset S)`. -/
@[simp, grind =] theorem coreStepVec_bitVec (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)) :
    coreStepVec Φ (bitVec Φ.numVars S) = bitVec Φ.numVars (coreStep Φ.toFinset S) := by
  rw [coreStepVec_def]; refine range_map_eq_bitVec _ _ fun k hk ↦ ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, mem_coreStep_iff]
  have h1 : (bitVec Φ.numVars S).getD k false = true ↔ (⟨k, hk⟩ : Fin Φ.numVars) ∈ S := by
    rw [getD_bitVec_nat S hk, decide_eq_true_eq]
  have h2 : (forwardChainVec Φ (bvErase (bitVec Φ.numVars S) k)).getD k false = true ↔
      (⟨k, hk⟩ : Fin Φ.numVars) ∈ forwardChain Φ.toFinset (S.erase ⟨k, hk⟩) := by
    change (forwardChainVec Φ (bvErase (bitVec Φ.numVars S)
        (⟨k, hk⟩ : Fin Φ.numVars).1)).getD k false = true ↔ _
    rw [bvErase_bitVec, forwardChainVec_bitVec, getD_bitVec_nat _ hk, decide_eq_true_eq]
  exact and_congr h1 h2
/-- Computing `coreStepVec` is in polynomial time. -/
theorem computableInPolyTime_coreStepVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ coreStepVec p.1 p.2) := by
  let enc0 := encodeProdList encodeFinHornCNF idBV; let enc1 := encodeProdList enc0 unaryUnit
  have hΦ1 : ComputableInPolyTime enc1 encodeFinHornCNF
      (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.1.1) := p_l (p_l (computableInPolyTime_id _))
  have hxs1 : ComputableInPolyTime enc1 idBV
      (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.1.2) := p_l (p_r (computableInPolyTime_id _))
  have hv1 : ComputableInPolyTime enc1 unaryUnit (fun q : (FinHornCNF × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hf := (hΦ1.prodMk ((hxs1.prodMk hv1).comp computableInPolyTime_bvErase)).comp
    computableInPolyTime_forwardChainVec
  exact ((p_l computableInPolyTime_cnfNumVars).build_bool_list
    ((p_getD hxs1 hv1).and (p_getD hf hv1))).of_eq fun _ ↦ rfl

/-- Iterated bitvector implicate core algorithm `\IS_Φ(S)` (`bvCard xs` steps). -/
def algCoreVec (Φ : FinHornCNF) (xs : List Bool) : List Bool :=
  iterUnary (fun p : ((FinHornCNF × List Bool) × ℕ) × List Bool ↦ coreStepVec p.1.1.1 p.2)
    Prod.snd (Φ, xs) (bvCard xs)
lemma algCoreVec_def (Φ : FinHornCNF) (xs : List Bool) : algCoreVec Φ xs = iterUnary
    (fun p : ((FinHornCNF × List Bool) × ℕ) × List Bool ↦ coreStepVec p.1.1.1 p.2)
    Prod.snd (Φ, xs) (bvCard xs) := rfl
@[simp] lemma length_algCoreVec_le (Φ : FinHornCNF) (xs : List Bool) :
    (algCoreVec Φ xs).length ≤ max Φ.numVars xs.length := by
  rw [algCoreVec_def]; cases bvCard xs with | zero => simp | succ k => rw [iterUnary_succ]; simp
/-- `algCoreVec Φ (bitVec Φ.numVars S)` equals
`bitVec Φ.numVars (algCore Φ.toFinset S)`. -/
@[simp, grind =] theorem algCoreVec_bitVec (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)) :
    algCoreVec Φ (bitVec Φ.numVars S) = bitVec Φ.numVars (algCore Φ.toFinset S) := by
  rw [algCoreVec_def, algCore_def, bvCard_bitVec]
  exact iterUnary_const_bitVec Φ coreStepVec (coreStep Φ.toFinset) (coreStepVec_bitVec Φ) S S.card
/-- Computing `algCoreVec` is in polynomial time. -/
theorem computableInPolyTime_algCoreVec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ algCoreVec p.1 p.2) :=
  (p_iter_step coreStepVec computableInPolyTime_coreStepVec (p_r computableInPolyTime_bvCard)
    fun Φ xs ↦ by
      simp only [length_coreStepVec, encodeFinHornCNF_def]; simp; omega).of_eq fun _ ↦ rfl

/-! ### 4. Polynomial-Time Potential Implicate Set Operator (`algPISVec`) -/

/-- One-step bitvector potential implicate set operator for `K : FinHypergraph`. -/
def pisStepVec (K : FinHypergraph) (xs : List Bool) : List Bool :=
  (List.range K.numVars).map fun u ↦ xs.getD u false &&
    (List.range K.edges.length).all fun i ↦ let e := hgEdgeVec K i
      !(e.getD u false) || (List.range K.edges.length).any fun j ↦
        bvSubset (hgEdgeVec K j) (bvErase (bvUnion xs e) u)
lemma pisStepVec_def (K : FinHypergraph) (xs : List Bool) :
    pisStepVec K xs = (List.range K.numVars).map fun u ↦ xs.getD u false &&
      (List.range K.edges.length).all fun i ↦ let e := hgEdgeVec K i
        !(e.getD u false) || (List.range K.edges.length).any fun j ↦
          bvSubset (hgEdgeVec K j) (bvErase (bvUnion xs e) u) := rfl
@[simp, grind =] lemma length_pisStepVec (K : FinHypergraph) (xs : List Bool) :
    (pisStepVec K xs).length = K.numVars := by simp [pisStepVec_def]
/-- `pisStepVec K (bitVec K.numVars S)` equals
`bitVec K.numVars (pisStep K.toFinset S)`. -/
@[simp, grind =]
theorem pisStepVec_bitVec (K : FinHypergraph) (S : Finset (Fin K.numVars)) :
    pisStepVec K (bitVec K.numVars S) = bitVec K.numVars (pisStep K.toFinset S) := by
  rw [pisStepVec_def]; refine range_map_eq_bitVec _ _ fun k hk ↦ ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, mem_pisStep_iff]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, getD_bitVec_nat S hk, decide_eq_true_eq, FinHypergraph.mem_toFinset_iff]
  refine and_congr Iff.rfl ⟨fun h J hJ huJ ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hJ
    rcases h i hi with hnot | ⟨j, hj, hsub⟩
    · rw [hgEdgeVec_eq_bitVec hi, getD_bitVec_nat _ hk, decide_eq_true_eq] at hnot
      exact (hnot huJ).elim
    · rw [hgEdgeVec_eq_bitVec hi, hgEdgeVec_eq_bitVec hj, bvUnion_bitVec] at hsub
      change bvSubset (bitVec K.numVars K.edges[j])
          (bvErase (bitVec K.numVars (S ∪ K.edges[i])) (⟨k, hk⟩ : Fin K.numVars).1) = true
        at hsub
      rw [bvErase_bitVec, bvSubset_bitVec, decide_eq_true_eq] at hsub
      exact ⟨K.edges[j], List.getElem_mem hj, hsub⟩
  · by_cases hu : (⟨k, hk⟩ : Fin K.numVars) ∈ K.edges[i]
    · obtain ⟨J', hJ', hsub⟩ := h K.edges[i] (List.getElem_mem hi) hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ'; refine Or.inr ⟨j, hj, ?_⟩
      rw [hgEdgeVec_eq_bitVec hi, hgEdgeVec_eq_bitVec hj, bvUnion_bitVec]
      change bvSubset (bitVec K.numVars K.edges[j])
          (bvErase (bitVec K.numVars (S ∪ K.edges[i])) (⟨k, hk⟩ : Fin K.numVars).1) = true
      rw [bvErase_bitVec, bvSubset_bitVec, decide_eq_true_eq]; exact hsub
    · exact Or.inl (by
        rw [hgEdgeVec_eq_bitVec hi, getD_bitVec_nat _ hk, decide_eq_true_eq]; exact hu)
/-- Computing `pisStepVec` is in polynomial time. -/
theorem computableInPolyTime_pisStepVec :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ pisStepVec p.1 p.2) := by
  let enc0 := encodeProdList encodeFinHypergraph idBV
  let enc1 := encodeProdList enc0 unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hK1 : ComputableInPolyTime enc1 encodeFinHypergraph
      (fun q : (FinHypergraph × List Bool) × ℕ ↦ q.1.1) := p_l (p_l (computableInPolyTime_id _))
  have hxs1 : ComputableInPolyTime enc1 idBV
      (fun q : (FinHypergraph × List Bool) × ℕ ↦ q.1.2) := p_l (p_r (computableInPolyTime_id _))
  have hu1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinHypergraph × List Bool) × ℕ ↦ q.2) := computableInPolyTime_snd _ _
  have hK2 := p_l (eb := unaryUnit) hK1
  have hei2 := (hK2.prodMk (computableInPolyTime_snd enc1 unaryUnit)).comp
    computableInPolyTime_hgEdgeVec
  have hu2 := p_l (eb := unaryUnit) hu1; have hK3 := p_l (eb := unaryUnit) hK2
  have hej3 := (hK3.prodMk (computableInPolyTime_snd enc2 unaryUnit)).comp
    computableInPolyTime_hgEdgeVec
  have her3 := ((((p_l (eb := unaryUnit) (p_l (eb := unaryUnit) hxs1)).prodMk
    (p_l (eb := unaryUnit) hei2)).comp computableInPolyTime_bvUnion).prodMk
    (p_l (eb := unaryUnit) hu2)).comp computableInPolyTime_bvErase
  have hany := (hK2.comp computableInPolyTime_hgNumEdges).exists_lt
    ((hej3.prodMk her3).comp computableInPolyTime_bvSubset)
  have hall := (hK1.comp computableInPolyTime_hgNumEdges).forall_lt ((p_getD hei2 hu2).not.or hany)
  exact ((p_l computableInPolyTime_hgNumVars).build_bool_list
    ((p_getD hxs1 hu1).and hall)).of_eq fun _ ↦ rfl

/-- Iterated bitvector potential implicate set algorithm `\PP_K(S)` (`bvCard xs` steps). -/
def algPISVec (K : FinHypergraph) (xs : List Bool) : List Bool :=
  iterUnary (fun p : ((FinHypergraph × List Bool) × ℕ) × List Bool ↦ pisStepVec p.1.1.1 p.2)
    Prod.snd (K, xs) (bvCard xs)
lemma algPISVec_def (K : FinHypergraph) (xs : List Bool) : algPISVec K xs = iterUnary
    (fun p : ((FinHypergraph × List Bool) × ℕ) × List Bool ↦ pisStepVec p.1.1.1 p.2)
    Prod.snd (K, xs) (bvCard xs) := rfl
@[simp] lemma length_algPISVec_le (K : FinHypergraph) (xs : List Bool) :
    (algPISVec K xs).length ≤ max K.numVars xs.length := by
  rw [algPISVec_def]; cases bvCard xs with | zero => simp | succ k => rw [iterUnary_succ]; simp
/-- `algPISVec K (bitVec K.numVars S)` equals
`bitVec K.numVars (algPIS K.toFinset S)`. -/
@[simp, grind =] theorem algPISVec_bitVec (K : FinHypergraph) (S : Finset (Fin K.numVars)) :
    algPISVec K (bitVec K.numVars S) = bitVec K.numVars (algPIS K.toFinset S) := by
  rw [algPISVec_def, algPIS_def, bvCard_bitVec]
  exact iterUnary_const_bitVec K pisStepVec (pisStep K.toFinset) (pisStepVec_bitVec K) S S.card
/-- Computing `algPISVec` is in polynomial time. -/
theorem computableInPolyTime_algPISVec :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ algPISVec p.1 p.2) :=
  (p_iter_step pisStepVec computableInPolyTime_pisStepVec (p_r computableInPolyTime_bvCard)
    fun K xs ↦ by
      simp only [length_pisStepVec, encodeFinHypergraph_def]; simp; omega).of_eq fun _ ↦ rfl

end Papers.arxiv_2301_05461
