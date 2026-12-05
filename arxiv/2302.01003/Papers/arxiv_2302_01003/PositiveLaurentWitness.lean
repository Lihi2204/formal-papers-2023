module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v1),
https://arxiv.org/abs/2302.01003v1. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2302_01003/README.md. -/

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.PolySemiring
public import Papers.arxiv_2302_01003.PositiveMembership

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.RE

/-! # Computable Rational Positive Laurent Witness Extraction
Formalizes the computable rational witness-finding half of Section 6, Lemma 8 (,
`main.tex`, lines 600–609) of Ruiwen Dong, *Termination of linear
loops under commutative updates* (`arXiv:2302.01003v1`), using
`computablePred_existsPosPolyTupleInLists` (Einsiedler–Mouat–Tuncel pillar) while proving
`isPosTupleList` and `isPosTupleList_eq_true_iff` under standard Lean axioms. -/

public section

namespace Papers.arxiv_2302_01003

open BigOperators

private abbrev PolyList := List (List ℕ × ℚ)
private abbrev PolyTupleList := List PolyList
private abbrev SearchInput := (ℕ × ℕ) × List PolyTupleList

private noncomputable def ofExp (k : ℕ) (e : List ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e.getD j.val 0
private def padExp (k : ℕ) (e : List ℕ) : List ℕ := (List.range k).map fun i ↦ e.getD i 0
private lemma padExp_eq_iff (k : ℕ) (u v : List ℕ) :
    padExp k u = padExp k v ↔ ofExp k u = ofExp k v := by
  have hop : ∀ e, ofExp k (padExp k e) = ofExp k e :=
    fun e ↦ by ext j; simp [ofExp, padExp, List.getD_eq_getElem?_getD]
  refine ⟨fun h ↦ by rw [← hop u, h, hop v], fun h ↦
    List.ext_getElem (by simp [padExp]) fun i hi _ ↦ ?_⟩
  have hlt : i < k := by simpa [padExp] using hi
  simpa [ofExp, padExp, hlt] using congrArg (· ⟨i, hlt⟩) h
private def expAdd (k : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range k).map fun i ↦ u.getD i 0 + v.getD i 0
private lemma ofExp_expAdd (k : ℕ) (u v : List ℕ) :
    ofExp k (expAdd k u v) = ofExp k u + ofExp k v := by
  ext j; simp [ofExp, expAdd, List.getD_eq_getElem?_getD]
private def polyCoeffList (k : ℕ) (p : PolyList) (e : List ℕ) : ℚ :=
  (p.map fun t ↦ if padExp k t.1 = padExp k e then t.2 else 0).sum
private lemma polyCoeffList_eq_coeff (k : ℕ) (p : PolyList) (e : List ℕ) :
    polyCoeffList k p e = (MvPolynomial.ofMonomialList k p).coeff (ofExp k e) := by
  induction p with | nil => simp [polyCoeffList] | cons t p ih =>
    simp only [polyCoeffList, List.map_cons, List.sum_cons, MvPolynomial.ofMonomialList_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ih ⊢
    rw [ih, MvPolynomial.coeff_monomial]; congr 1; exact if_congr (padExp_eq_iff k t.1 e) rfl rfl
private lemma coeff_ofMonomialList_eq_zero_of_forall_ne (k : ℕ) (p : PolyList) (d : Fin k →₀ ℕ)
    (h : ∀ t ∈ p, ofExp k t.1 ≠ d) : (MvPolynomial.ofMonomialList k p).coeff d = 0 := by
  induction p with | nil => simp | cons t p ih =>
    rw [MvPolynomial.ofMonomialList_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial]
    change (if ofExp k t.1 = d then t.2 else 0) + (MvPolynomial.ofMonomialList k p).coeff d = 0
    rw [ite_eq_right_iff.mpr fun heq ↦ (h t List.mem_cons_self heq).elim, zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)
private def polyMulList (k : ℕ) (p q : PolyList) : PolyList :=
  (p.map fun t₁ ↦ q.map fun t₂ ↦ (expAdd k t₁.1 t₂.1, t₁.2 * t₂.2)).flatten
private lemma ofMonomialList_flatten (k : ℕ) (L : List PolyList) :
    MvPolynomial.ofMonomialList k L.flatten = (L.map (MvPolynomial.ofMonomialList k)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]
private lemma ofMonomialList_polyMulList (k : ℕ) (p q : PolyList) :
    MvPolynomial.ofMonomialList k (polyMulList k p q) =
      MvPolynomial.ofMonomialList k p * MvPolynomial.ofMonomialList k q := by
  induction p with | nil => simp [polyMulList] | cons t₁ p ih =>
    rw [polyMulList, List.map_cons, List.flatten_cons, MvPolynomial.ofMonomialList_append,
      ← polyMulList, ih, MvPolynomial.ofMonomialList_cons, add_mul]; congr 1; clear ih
    induction q with | nil => simp | cons t₂ q ihq =>
      simp only [List.map_cons, MvPolynomial.ofMonomialList_cons, ihq, mul_add]; congr 1
      rw [MvPolynomial.monomial_mul_monomial]
      exact congrArg (fun d ↦ MvPolynomial.monomial d (t₁.2 * t₂.2)) (ofExp_expAdd k t₁.1 t₂.1)
private def tupleLinComb (k n : ℕ) (G : List PolyTupleList) (H : PolyTupleList) :
    PolyTupleList :=
  (List.range n).map fun i ↦ ((List.range G.length).map fun j ↦
    polyMulList k (H.getD j []) ((G.getD j []).getD i [])).flatten
private lemma tupleOfMonomialLists_tupleLinComb (k n : ℕ) (G : List PolyTupleList)
    (H : PolyTupleList) :
    MvPolynomial.tupleOfMonomialLists k n (tupleLinComb k n G H) =
      ∑ j : Fin G.length, MvPolynomial.ofMonomialList k (H.getD j.val []) •
        MvPolynomial.tupleOfMonomialLists k n (G.get j) := by
  funext i; rw [MvPolynomial.tupleOfMonomialLists_apply, tupleLinComb]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some, ofMonomialList_flatten, List.map_map, Function.comp_def,
    ofMonomialList_polyMulList, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    MvPolynomial.tupleOfMonomialLists_apply]
  have hrange : ∀ m (f : ℕ → MvPolynomial (Fin k) ℚ),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := fun m f ↦ by
    induction m with | zero => simp | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [hrange G.length, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
private lemma tupleOfMonomialLists_tupleLinComb_mem_span (k n : ℕ) (G : List PolyTupleList)
    (H : PolyTupleList) :
    MvPolynomial.tupleOfMonomialLists k n (tupleLinComb k n G H) ∈
      MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) := by
  rw [MvPolynomial.mem_polySpanOfList_iff_exists_sum, tupleOfMonomialLists_tupleLinComb]
  exact ⟨fun j ↦ MvPolynomial.ofMonomialList k (H.getD j.val []), Fintype.sum_equiv
    (finCongr (List.length_map _)) _ _ fun j ↦ by simp⟩
private def isNonnegPolyList (k : ℕ) (p : PolyList) : Bool :=
  p.all fun t ↦ decide (0 ≤ polyCoeffList k p t.1)
private lemma isNonnegPolyList_eq_true_iff (k : ℕ) (p : PolyList) :
    isNonnegPolyList k p = true ↔ MvPolynomial.IsNonnegCoeff (MvPolynomial.ofMonomialList k p) := by
  rw [isNonnegPolyList, List.all_eq_true, MvPolynomial.isNonnegCoeff_def]
  refine ⟨fun h d ↦ ?_, fun h t _ ↦ decide_eq_true (by rw [polyCoeffList_eq_coeff]; exact h _)⟩
  by_cases hex : ∃ t ∈ p, ofExp k t.1 = d
  · rcases hex with ⟨t, ht, rfl⟩; exact polyCoeffList_eq_coeff k p t.1 ▸ of_decide_eq_true (h t ht)
  · push Not at hex; rw [coeff_ofMonomialList_eq_zero_of_forall_ne k p d hex]
private def hasPosCoeffPolyList (k : ℕ) (p : PolyList) : Bool :=
  p.any fun t ↦ decide (0 < polyCoeffList k p t.1)
private lemma hasPosCoeffPolyList_eq_true_iff (k : ℕ) (p : PolyList) :
    hasPosCoeffPolyList k p = true ↔
      ∃ d : Fin k →₀ ℕ, 0 < (MvPolynomial.ofMonomialList k p).coeff d := by
  rw [hasPosCoeffPolyList, List.any_eq_true]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨ofExp k t.1, polyCoeffList_eq_coeff k p t.1 ▸ of_decide_eq_true ht⟩,
    fun ⟨d, hd⟩ ↦ ?_⟩
  by_cases hex : ∃ t ∈ p, ofExp k t.1 = d
  · rcases hex with ⟨t, ht, rfl⟩; exact ⟨t, ht, decide_eq_true (by rwa [polyCoeffList_eq_coeff])⟩
  · push Not at hex
    rw [coeff_ofMonomialList_eq_zero_of_forall_ne k p d hex] at hd; exact (lt_irrefl 0 hd).elim

/-- Computable boolean test checking if monomial-list encoded rational polynomial tuple `P` has all
coordinates `i < n` in $(\mathbb{A}^{++})^n$ via `isNonnegPolyList` and `hasPosCoeffPolyList`. -/
def isPosTupleList (k n : ℕ) (P : List (List (List ℕ × ℚ))) : Bool :=
  (List.range n).all fun i ↦ isNonnegPolyList k (P.getD i []) && hasPosCoeffPolyList k (P.getD i [])

/-- `isPosTupleList k n P = true` if and only if the real cast of
`MvPolynomial.tupleOfMonomialLists k n P` lies in $(\mathbb{A}^{++})^n$. -/
theorem isPosTupleList_eq_true_iff (k n : ℕ) (P : List (List (List ℕ × ℚ))) :
    isPosTupleList k n P = true ↔
      IsPosPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)) := by
  rw [isPosTupleList, List.all_eq_true, isPosPolyTuple_def]
  simp_rw [ratToRealPolyTuple_apply, MvPolynomial.tupleOfMonomialLists_apply, isPosPolyRat_iff,
    MvPolynomial.isPosCoeff_def]; constructor
  · intro h i; have h' := h i.val (List.mem_range.mpr i.isLt); rw [Bool.and_eq_true] at h'
    obtain ⟨d, hd⟩ := (hasPosCoeffPolyList_eq_true_iff k _).mp h'.2
    refine ⟨(isNonnegPolyList_eq_true_iff k _).mp h'.1, fun hz ↦ ?_⟩
    simp only [hz, AddMonoidAlgebra.coeff_zero] at hd; exact lt_irrefl 0 hd
  · intro h i hi; have hi' := h ⟨i, List.mem_range.mp hi⟩
    obtain ⟨d, hd⟩ := hi'.1.exists_coeff_pos_of_ne_zero hi'.2; rw [Bool.and_eq_true]
    exact ⟨(isNonnegPolyList_eq_true_iff k _).mpr hi'.1,
      (hasPosCoeffPolyList_eq_true_iff k _).mpr ⟨d, hd⟩⟩

private lemma comp₂ {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} (hf : Computable₂ f) {g₁ : α → β} {g₂ : α → γ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) : Computable fun a ↦ f (g₁ a) (g₂ a) :=
  Computable.of_eq (Computable₂.comp hf h₁ h₂) fun _ ↦ rfl
private lemma comp₃ {α β₁ β₂ β₃ δ : Type*} [Primcodable α] [Primcodable β₁] [Primcodable β₂]
    [Primcodable β₃] [Primcodable δ] {f : β₁ → β₂ → β₃ → δ}
    (hf : Computable fun p : (β₁ × β₂) × β₃ ↦ f p.1.1 p.1.2 p.2) {g₁ : α → β₁}
    {g₂ : α → β₂} {g₃ : α → β₃} (h₁ : Computable g₁) (h₂ : Computable g₂) (h₃ : Computable g₃) :
    Computable fun a ↦ f (g₁ a) (g₂ a) (g₃ a) :=
  Computable.of_eq (hf.comp ((h₁.pair h₂).pair h₃)) fun _ ↦ rfl
private lemma cfst {α β : Type*} [Primcodable α] [Primcodable β] : Computable (@Prod.fst α β) :=
  Computable.fst
private lemma csnd {α β : Type*} [Primcodable α] [Primcodable β] : Computable (@Prod.snd α β) :=
  Computable.snd
private lemma comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d :=
  comp₂ (f := fun (x : List β) (n : ℕ) ↦ x.getD n d) (Primrec.list_getD d).to_comp hl hi
private lemma comp_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Computable l)
    (hf : Computable fun p : α × β ↦ f p.1 p.2) : Computable fun a ↦ (l a).map (f a) :=
  Computable.list_map hl (Computable₂.mk hf)
private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) :=
  let ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp hp
  ComputablePred.computable_iff.mpr ⟨fun a ↦ g (f a), hg.comp hf, funext fun a ↦ congrFun hgp (f a)⟩
private lemma computable_padExp : Computable₂ padExp := Computable₂.mk <|
  (comp_list_map (f := fun (p : ℕ × List ℕ) (i : ℕ) ↦ p.2.getD i 0)
    (Primrec.list_range.to_comp.comp cfst) (comp_getD (0 : ℕ) (csnd.comp cfst) csnd)).of_eq
    fun _ ↦ rfl
private lemma computable_expAdd :
    Computable fun p : (ℕ × List ℕ) × List ℕ ↦ expAdd p.1.1 p.1.2 p.2 :=
  (comp_list_map (f := fun (p : (ℕ × List ℕ) × List ℕ) (i : ℕ) ↦ p.1.2.getD i 0 + p.2.getD i 0)
    (Primrec.list_range.to_comp.comp (cfst.comp cfst))
    (comp₂ Primrec.nat_add.to_comp (comp_getD (0 : ℕ) (csnd.comp (cfst.comp cfst)) csnd)
      (comp_getD (0 : ℕ) (csnd.comp cfst) csnd))).of_eq fun _ ↦ rfl
private lemma computable_polyCoeffList :
    Computable fun p : (ℕ × PolyList) × List ℕ ↦ polyCoeffList p.1.1 p.1.2 p.2 := by
  classical
  have hterm : Computable fun q : ((ℕ × PolyList) × List ℕ) × (List ℕ × ℚ) ↦
      if padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 then q.2.2 else (0 : ℚ) := by
    have heq : ComputablePred fun q : ((ℕ × PolyList) × List ℕ) × (List ℕ × ℚ) ↦
        padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 :=
      Computable.computablePred_eq
        (comp₂ computable_padExp (cfst.comp (cfst.comp cfst)) (cfst.comp csnd))
        (comp₂ computable_padExp (cfst.comp (cfst.comp cfst)) (csnd.comp cfst))
    exact (Computable.cond (computablePred_iff_computable_decide.1 heq)
      (csnd.comp csnd) (Computable.const (0 : ℚ))).of_eq fun q ↦ by
        by_cases h : padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 <;> simp [h]
  exact (Computable.list_sum (comp_list_map (f :=
    fun (p : (ℕ × PolyList) × List ℕ) (t : List ℕ × ℚ) ↦
    if padExp p.1.1 t.1 = padExp p.1.1 p.2 then t.2 else (0 : ℚ)) (csnd.comp cfst) hterm)).of_eq
    fun _ ↦ rfl
private lemma computable_polyMulList :
    Computable fun p : (ℕ × PolyList) × PolyList ↦ polyMulList p.1.1 p.1.2 p.2 := by
  have hinner : Computable₂ fun (a : (ℕ × PolyList) × PolyList) (t₁ : List ℕ × ℚ) ↦
      a.2.map fun t₂ ↦ (expAdd a.1.1 t₁.1 t₂.1, t₁.2 * t₂.2) :=
    Computable.list_map (csnd.comp cfst) (Computable.pair
      (comp₃ computable_expAdd (cfst.comp (cfst.comp (cfst.comp cfst)))
        (cfst.comp (csnd.comp cfst)) (cfst.comp csnd))
      (comp₂ Computability.computable_rat_mul (csnd.comp (csnd.comp cfst)) (csnd.comp csnd)))
  exact (Primrec.list_flatten.to_comp.comp
    (Computable.list_map (csnd.comp cfst) hinner)).of_eq fun _ ↦ rfl
private lemma computable_tupleLinComb :
    Computable fun p : SearchInput × PolyTupleList ↦ tupleLinComb p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hterm : Computable fun r : ((SearchInput × PolyTupleList) × ℕ) × ℕ ↦
      polyMulList r.1.1.1.1.1 (r.1.1.2.getD r.2 []) ((r.1.1.1.2.getD r.2 []).getD r.1.2 []) :=
    comp₃ computable_polyMulList (cfst.comp (cfst.comp (cfst.comp (cfst.comp cfst))))
      (comp_getD ([] : PolyList) (csnd.comp (cfst.comp cfst)) csnd)
      (comp_getD ([] : PolyList) (comp_getD ([] : PolyTupleList)
        (csnd.comp (cfst.comp (cfst.comp cfst))) csnd) (csnd.comp cfst))
  have hcoord : Computable fun q : (SearchInput × PolyTupleList) × ℕ ↦
      ((List.range q.1.1.2.length).map fun j ↦
        polyMulList q.1.1.1.1 (q.1.2.getD j []) ((q.1.1.2.getD j []).getD q.2 [])).flatten :=
    Primrec.list_flatten.to_comp.comp (comp_list_map
      (f := fun (q : (SearchInput × PolyTupleList) × ℕ) (j : ℕ) ↦
        polyMulList q.1.1.1.1 (q.1.2.getD j []) ((q.1.1.2.getD j []).getD q.2 []))
      (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp (csnd.comp (cfst.comp cfst)))) hterm)
  exact (comp_list_map
    (f := fun (p : SearchInput × PolyTupleList) (i : ℕ) ↦ ((List.range p.1.2.length).map fun j ↦
      polyMulList p.1.1.1 (p.2.getD j []) ((p.1.2.getD j []).getD i [])).flatten)
    (Primrec.list_range.to_comp.comp (csnd.comp (cfst.comp cfst))) hcoord).of_eq fun _ ↦ rfl
private lemma computable_isPosTupleList :
    Computable fun p : (ℕ × ℕ) × PolyTupleList ↦ isPosTupleList p.1.1 p.1.2 p.2 := by
  classical
  have hcoeff : Computable fun q : (ℕ × PolyList) × (List ℕ × ℚ) ↦
      ((0 : ℚ), polyCoeffList q.1.1 q.1.2 q.2.1) :=
    (Computable.const (0 : ℚ)).pair
      (comp₃ computable_polyCoeffList (cfst.comp cfst) (csnd.comp cfst) (cfst.comp csnd))
  have hnn : ComputablePred fun p : ℕ × PolyList ↦ isNonnegPolyList p.1 p.2 = true :=
    (ComputablePred.forall_mem_list csnd
      (computablePred_comp Computability.computablePred_rat_le hcoeff)).of_eq fun p ↦ by
      simp [isNonnegPolyList, List.all_eq_true]
  have hpos : ComputablePred fun p : ℕ × PolyList ↦ hasPosCoeffPolyList p.1 p.2 = true :=
    (ComputablePred.exists_mem_list csnd
      (computablePred_comp Computability.computablePred_rat_lt hcoeff)).of_eq fun p ↦ by
      simp [hasPosCoeffPolyList, List.any_eq_true]
  have hboth : ComputablePred fun p : (ℕ × ℕ) × PolyTupleList ↦
      isPosTupleList p.1.1 p.1.2 p.2 = true :=
    (ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp (csnd.comp cfst))
      (computablePred_comp (hnn.and hpos) ((cfst.comp (cfst.comp cfst)).pair
        (comp_getD ([] : PolyList) (csnd.comp cfst) csnd)))).of_eq fun p ↦ by
      simp [isPosTupleList, List.all_eq_true, Bool.and_eq_true]
  exact (computablePred_iff_computable_decide.1 hboth).of_eq fun p ↦ by
    cases isPosTupleList p.1.1 p.1.2 p.2 <;> simp
private lemma comp_decode_bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β → Option γ} (hg : Computable fun q : α × β ↦ g q.1 q.2) :
    Computable₂ fun (a : α) (s : ℕ) ↦
      (@Encodable.decode β Primcodable.toEncodable s).bind (g a) :=
  Computable₂.mk <| (Computable.option_bind (Computable.decode.comp csnd)
    (Computable₂.mk (hg.comp ((cfst.comp cfst).pair csnd)))).of_eq fun _ ↦ rfl
private lemma computable_option_map_some {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Computable f) : Computable fun a ↦ (f a).map (some : β → Option β) :=
  (Computable.option_bind hf (Computable₂.mk
    (Computable.option_some.comp (Computable.option_some.comp csnd)))).of_eq
    fun a ↦ by cases f a <;> rfl
private def posWitnessCheck (x : SearchInput) (H : PolyTupleList) : Option PolyTupleList :=
  let P := tupleLinComb x.1.1 x.1.2 x.2 H
  if isPosTupleList x.1.1 x.1.2 P then some P else Option.none
private lemma computable_posWitnessCheck :
    Computable fun q : SearchInput × PolyTupleList ↦ posWitnessCheck q.1 q.2 := by
  have htest : Computable fun q : SearchInput × PolyTupleList ↦
      isPosTupleList q.1.1.1 q.1.1.2 (tupleLinComb q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (computable_isPosTupleList.comp ((cfst.comp cfst).pair computable_tupleLinComb)).of_eq
      fun _ ↦ rfl
  exact (Computable.cond htest (Computable.option_some.comp computable_tupleLinComb)
    (Computable.const (Option.none : Option PolyTupleList))).of_eq fun q ↦ by
      dsimp only [posWitnessCheck]; cases isPosTupleList q.1.1.1 q.1.1.2 _ <;> rfl
private def posSearchStep (x : SearchInput) (s : ℕ) : Option PolyTupleList :=
  (@Encodable.decode PolyTupleList Primcodable.toEncodable s).bind (posWitnessCheck x)
private lemma computable₂_posSearchStep : Computable₂ posSearchStep :=
  comp_decode_bind computable_posWitnessCheck
private lemma posSearchStep_eq_some_spec {k n : ℕ} {G : List PolyTupleList} {s : ℕ}
    {P : PolyTupleList} (hs : posSearchStep ((k, n), G) s = some P) :
    MvPolynomial.tupleOfMonomialLists k n P ∈
        MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      IsPosPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)) := by
  rw [posSearchStep, Option.bind_eq_some_iff] at hs; obtain ⟨H, _, hH⟩ := hs
  dsimp only [posWitnessCheck] at hH; split_ifs at hH with htest
  rw [Option.some.injEq] at hH; subst hH
  exact ⟨tupleOfMonomialLists_tupleLinComb_mem_span k n G H,
    (isPosTupleList_eq_true_iff k n _).mp htest⟩
private lemma polySpan_gen_eq (k n : ℕ) (G : List PolyTupleList) :
    let g := fun j : Fin G.length ↦ MvPolynomial.tupleOfMonomialLists k n (G.get j)
    polySpan g = MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      polySpan (fun j ↦ ratToRealPolyTuple (g j)) = MvPolynomial.polySpanRealOfLists k n G ∧
      laurentSpan g =
        AddMonoidAlgebra.laurentSpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) := by
  intro g
  have hof : List.ofFn g = G.map (MvPolynomial.tupleOfMonomialLists k n) := by simp [g]
  refine ⟨by rw [polySpan_eq_polySpanOfList, hof], ?_,
    by rw [laurentSpan_eq_laurentSpanOfList, hof]⟩
  rw [polySpan_eq_polySpanOfList, MvPolynomial.polySpanRealOfLists_def]
  conv_rhs => rw [← List.ofFn_get G, List.map_ofFn]
  congr 2; funext j i; rw [Function.comp_apply, ratToRealPolyTuple_apply, ratToRealPoly_def]
private lemma exists_posSearchStep_of_exists {k n : ℕ} {G : List PolyTupleList}
    (hex : ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsPosPolyTuple f) :
    ∃ s P, posSearchStep ((k, n), G) s = some P := by
  let g := fun j : Fin G.length ↦ MvPolynomial.tupleOfMonomialLists k n (G.get j)
  rw [← (polySpan_gen_eq k n G).2.1, exists_rat_isPosPolyTuple_mem_polySpan_iff] at hex
  obtain ⟨f_rat, hf_mem, hf_pos⟩ := hex; rw [mem_polySpan_iff_exists_sum] at hf_mem
  obtain ⟨h, rfl⟩ := hf_mem
  let H : PolyTupleList := List.ofFn fun j : Fin G.length ↦ MvPolynomial.toMonomialList k (h j)
  let P : PolyTupleList := tupleLinComb k n G H
  have hP_eq : MvPolynomial.tupleOfMonomialLists k n P = ∑ j : Fin G.length, h j • g j := by
    rw [tupleOfMonomialLists_tupleLinComb]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show H.getD j.val [] = MvPolynomial.toMonomialList k (h j) from by
      simp [H, List.getD_eq_getElem?_getD, j.isLt], MvPolynomial.ofMonomialList_toMonomialList]
  refine ⟨@Encodable.encode PolyTupleList Primcodable.toEncodable H, P, ?_⟩
  rw [posSearchStep, @Encodable.encodek PolyTupleList Primcodable.toEncodable H, Option.bind_some]
  simp [posWitnessCheck, P, (isPosTupleList_eq_true_iff k n P).mpr (hP_eq ▸ hf_pos)]

/-- **Section 6, Lemma 8 (, polynomial rational witness search)**: total computable
rational witness finder for $\mathcal{M} \cap (\mathbb{A}^{++})^n$ on `polySpanRealOfLists`. -/
theorem exists_computable_findPosPolyTupleLists :
    ∃ find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))),
      Computable find ∧
      (∀ k n G, (find ((k, n), G)).isSome ↔
        ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsPosPolyTuple f) ∧
      (∀ k n G P, find ((k, n), G) = some P →
        MvPolynomial.tupleOfMonomialLists k n P ∈
          MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
        IsPosPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P))) := by
  obtain ⟨dec, hdec_comp, hdec_iff⟩ :=
    ComputablePred.computable_iff.mp computablePred_existsPosPolyTupleInLists
  have hdec_true : ∀ x : SearchInput,
      dec x = true ↔ ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsPosPolyTuple f :=
    fun x ↦ ((congrFun hdec_iff x).symm.to_iff).trans (existsPosPolyTupleInLists_def x)
  let step : SearchInput → ℕ → Option (Option PolyTupleList) :=
    fun x s ↦ cond (dec x) ((posSearchStep x s).map some) (some Option.none)
  have hstep_comp : Computable₂ step := Computable₂.mk <| (Computable.cond
    (hdec_comp.comp cfst) (computable_option_map_some computable₂_posSearchStep)
    (Computable.const (some (Option.none : Option PolyTupleList)))).of_eq fun _ ↦ rfl
  have hdom : ∀ x : SearchInput, (Nat.rfindOpt (step x)).Dom := fun ⟨⟨k, n⟩, G⟩ ↦ by
    rw [Nat.rfindOpt_dom]; cases hd : dec ((k, n), G) with
    | false => exact ⟨0, Option.none, by simp [step, hd]⟩
    | true =>
      obtain ⟨s, P, hs⟩ := exists_posSearchStep_of_exists ((hdec_true ((k, n), G)).mp hd)
      exact ⟨s, some P, by simp [step, hd, hs]⟩
  let find : SearchInput → Option PolyTupleList := fun x ↦ (Nat.rfindOpt (step x)).get (hdom x)
  have hfind_step : ∀ x P, find x = some P → dec x = true ∧ ∃ s, posSearchStep x s = some P := by
    intro x P hP
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (show (some P : Option PolyTupleList) ∈
      Nat.rfindOpt (step x) by simpa [find, hP] using Part.get_mem (hdom x))
    cases hd : dec x with
    | false => simp [step, hd] at hs
    | true =>
      simp only [step, hd, Bool.cond_true, Option.mem_def, Option.map_eq_some_iff] at hs
      obtain ⟨Q, hQ, hQP⟩ := hs; exact ⟨rfl, s, Option.some.inj hQP ▸ hQ⟩
  refine ⟨find, (Partrec.rfindOpt hstep_comp).of_eq_tot fun x ↦ Part.get_mem (hdom x),
    fun k n G ↦ ?_,
    fun k n G P hP ↦ posSearchStep_eq_some_spec (hfind_step _ P hP).2.choose_spec⟩
  let x : SearchInput := ((k, n), G)
  refine (?_ : (find x).isSome ↔ dec x = true).trans (hdec_true x)
  refine ⟨fun his ↦ let ⟨_, hP⟩ := Option.isSome_iff_exists.mp his; (hfind_step x _ hP).1,
    fun hd ↦ ?_⟩
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom x))
  have hs' : (posSearchStep x s).map some = some (find x) :=
    (show step x s = (posSearchStep x s).map some by simp [step, hd]) ▸ Option.mem_def.mp hs
  obtain ⟨P, _, hP⟩ := Option.map_eq_some_iff.mp hs'; rw [← hP]; rfl

/-- **Section 6, Lemma 8 (, Laurent rational witness search)**: total computable
rational witness finder for $\mathcal{M}_{\mathbb{B}} \cap (\mathbb{B}^{++})^n$. -/
theorem exists_computable_findPosLaurentPolyTupleLists :
    ∃ find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))),
      Computable find ∧
      (∀ k n G, (find ((k, n), G)).isSome ↔
        ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists k n G, IsPosLaurentPolyTuple f) ∧
      (∀ k n G P, find ((k, n), G) = some P →
        polyTupleToLaurent (MvPolynomial.tupleOfMonomialLists k n P) ∈
          AddMonoidAlgebra.laurentSpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
        IsPosLaurentPolyTuple (ratToRealLaurentTuple
          (polyTupleToLaurent (MvPolynomial.tupleOfMonomialLists k n P)))) := by
  obtain ⟨find, hcomp, hisSome, hspec⟩ := exists_computable_findPosPolyTupleLists
  refine ⟨find, hcomp, fun k n G ↦ (hisSome k n G).trans
    (AddMonoidAlgebra.exists_isPosCoeffTuple_mem_polySpanRealOfLists_iff_laurentSpanRealOfLists
      k n G), fun k n G P hP ↦ ?_⟩
  obtain ⟨hmem, hpos⟩ := hspec k n G P hP; obtain ⟨hpoly, _, hlaurent⟩ := polySpan_gen_eq k n G
  refine ⟨hlaurent ▸ polyTupleToLaurent_mem_laurentSpan (hpoly ▸ hmem), ?_⟩
  rwa [ratToRealLaurentTuple_polyTupleToLaurent, isPosLaurentPolyTuple_polyTupleToLaurent_iff]

end Papers.arxiv_2302_01003
