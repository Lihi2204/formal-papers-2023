module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.ExtendedNullstellensatz
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregeModP
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.Nullstellensatz

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1a): Bounded-Degree Nullstellensatz Ideal Calculus and Formula Translation

This module provides the bounded-degree Nullstellensatz ideal calculus `InNSIdeal`, the
telescoping disjunction identities, the schema partition-of-unity apparatus, and flattened formula
utilities used to simulate bounded-depth Frege proofs $F_\ell(\mathrm{MOD}_p)$ in Stratified
Extended Nullstellensatz (`ENS`, Theorem 5.2 of Jan Krajíček, *"Extended Nullstellensatz
proof systems"*, `arXiv:2301.10617v3`).

## Main declarations

- `Papers.arxiv_2301_10617.InNSIdeal`: bounded-degree Nullstellensatz ideal membership over
  $\mathcal{F} \cup \mathcal{E} \cup \mathcal{R}(\mathcal{E})$.
- `Papers.arxiv_2301_10617.disjPoly_eq_sum`,
  `Papers.arxiv_2301_10617.disjPoly_sq_sub_eq_sum`,
  `Papers.arxiv_2301_10617.inNSIdeal_disjPoly_bool`,
  `Papers.arxiv_2301_10617.inNSIdeal_disjPoly_of_all_zero`,
  `Papers.arxiv_2301_10617.inNSIdeal_one_sub_disjPoly_of_one`: bounded-degree algebraic
  identities for the companion disjunction polynomial $\mathsf{disj}_{\overline{g}}$.
- `Papers.arxiv_2301_10617.mod_step_poly_id`: modular-counting polynomial step identity modulo
  $u^2 - u$.
- `Papers.arxiv_2301_10617.boolIndPoly`,
  `Papers.arxiv_2301_10617.schema_eval_mul_boolIndPoly`: Boolean partition of unity over schema
  metavariables.
- `Papers.arxiv_2301_10617.orArgs`, `Papers.arxiv_2301_10617.andArgs`,
  `Papers.arxiv_2301_10617.subformulas`, `Papers.arxiv_2301_10617.subformulasList`:
  flattened connective arguments and preorder subformula traversals (Frobenius-power and modular
  axiom steps `inNSIdeal_frob_of_bool_sum` and `inNSIdeal_mod_axiom_step` live in
  `FregeFrobeniusSteps.lean`).

## Source correspondence

- `main.tex` (Section 5, Theorem 5.2, lines 852–885):
  bounded-degree polynomial ideal manipulation, companion disjunction algebra, and schema partition
  of unity underlying the translation of $F_\ell(\mathrm{MOD}_p)$ into `ENS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section DegreeHelpers

private lemma totalDegree_X_le_one'' {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma totalDegree_pow_le'' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (k : ℕ) :
    (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih le_rfl)

private lemma totalDegree_finset_sum_le'' {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le'' {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

private lemma companionFactor_totalDegree_le' {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (u : Fin h) :
    (companionFactor g r u).totalDegree ≤ 1 + Finset.univ.sup fun j ↦ (g j).totalDegree := by
  rw [companionFactor_def]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finset_sum_le'' _ _ _ fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  exact Nat.add_le_add (totalDegree_X_le_one'' _)
    (Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j))

end DegreeHelpers

section NullstellensatzIdeal

/-- Bounded-degree Nullstellensatz ideal membership over $\mathcal{F} \cup \mathcal{E} \cup
\mathcal{R}(\mathcal{E})$: $f$ can be written as a polynomial combination of elements from
`F`, `levelsPolys levels`, and `extFieldAxioms p (levelsExtVars levels)` with every product
summand of total degree at most `d`. -/
@[expose, nolint defsWithUnderscore] def InNSIdeal {p h : ℕ} {σ τ : Type*}
    (F : Finset (MvPolynomial σ (ZMod p)))
    (levels : List (List (ExtensionBlock p σ τ h)))
    (d : ℕ) (f : MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
  ∃ (S_F : Finset (MvPolynomial σ (ZMod p)))
    (S_E : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)))
    (S_R : Finset τ)
    (cF : MvPolynomial σ (ZMod p) → MvPolynomial (σ ⊕ τ) (ZMod p))
    (cE : MvPolynomial (σ ⊕ τ) (ZMod p) → MvPolynomial (σ ⊕ τ) (ZMod p))
    (cR : τ → MvPolynomial (σ ⊕ τ) (ZMod p)),
    S_F ⊆ F ∧
    S_E ⊆ levelsPolys levels ∧
    S_R ⊆ levelsExtVars levels ∧
    f = (∑ g ∈ S_F, cF g * MvPolynomial.rename Sum.inl g) +
        (∑ E ∈ S_E, cE E * E) +
        (∑ r ∈ S_R, cR r * fieldAxiom p (Sum.inr r)) ∧
    (∀ g ∈ S_F, (cF g * MvPolynomial.rename Sum.inl g).totalDegree ≤ d) ∧
    (∀ E ∈ S_E, (cE E * E).totalDegree ≤ d) ∧
    (∀ r ∈ S_R, (cR r * fieldAxiom p (Sum.inr r)).totalDegree ≤ d)

namespace InNSIdeal

variable {p h : ℕ} {σ τ : Type*}
  {F : Finset (MvPolynomial σ (ZMod p))}
  {levels : List (List (ExtensionBlock p σ τ h))}

/-- The zero polynomial belongs to `InNSIdeal` at any degree bound `d`. -/
lemma zero (d : ℕ) : InNSIdeal F levels d 0 :=
  ⟨∅, ∅, ∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
    by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Monotonicity of `InNSIdeal` with respect to the degree bound `d₁ ≤ d₂`. -/
lemma mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf : InNSIdeal F levels d₁ f) : InNSIdeal F levels d₂ f := by
  obtain ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq, hdF, hdE, hdR⟩ := hf
  exact ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq,
    fun g hg ↦ (hdF g hg).trans hd,
    fun E hE ↦ (hdE E hE).trans hd,
    fun r hr ↦ (hdR r hr).trans hd⟩

/-- Closure of `InNSIdeal` under polynomial addition with degree bound `max d₁ d₂`. -/
lemma add {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf₁ : InNSIdeal F levels d₁ f₁) (hf₂ : InNSIdeal F levels d₂ f₂) :
    InNSIdeal F levels (max d₁ d₂) (f₁ + f₂) := by
  classical
  obtain ⟨SF₁, SE₁, SR₁, cF₁, cE₁, cR₁, hSF₁, hSE₁, hSR₁, heq₁, hdF₁, hdE₁, hdR₁⟩ := hf₁
  obtain ⟨SF₂, SE₂, SR₂, cF₂, cE₂, cR₂, hSF₂, hSE₂, hSR₂, heq₂, hdF₂, hdE₂, hdR₂⟩ := hf₂
  refine ⟨SF₁ ∪ SF₂, SE₁ ∪ SE₂, SR₁ ∪ SR₂,
    fun g ↦ (if g ∈ SF₁ then cF₁ g else 0) + (if g ∈ SF₂ then cF₂ g else 0),
    fun E ↦ (if E ∈ SE₁ then cE₁ E else 0) + (if E ∈ SE₂ then cE₂ E else 0),
    fun r ↦ (if r ∈ SR₁ then cR₁ r else 0) + (if r ∈ SR₂ then cR₂ r else 0),
    Finset.union_subset hSF₁ hSF₂, Finset.union_subset hSE₁ hSE₂,
    Finset.union_subset hSR₁ hSR₂, ?_, ?_, ?_, ?_⟩
  · have hsumF : ∑ g ∈ SF₁ ∪ SF₂,
        ((if g ∈ SF₁ then cF₁ g else 0) + (if g ∈ SF₂ then cF₂ g else 0)) *
          MvPolynomial.rename Sum.inl g =
        (∑ g ∈ SF₁, cF₁ g * MvPolynomial.rename Sum.inl g) +
        (∑ g ∈ SF₂, cF₂ g * MvPolynomial.rename Sum.inl g) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1 <;> congr 1 <;> ext x <;> simp
    have hsumE : ∑ E ∈ SE₁ ∪ SE₂,
        ((if E ∈ SE₁ then cE₁ E else 0) + (if E ∈ SE₂ then cE₂ E else 0)) * E =
        (∑ E ∈ SE₁, cE₁ E * E) + (∑ E ∈ SE₂, cE₂ E * E) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1 <;> congr 1 <;> ext x <;> simp
    have hsumR : ∑ r ∈ SR₁ ∪ SR₂,
        ((if r ∈ SR₁ then cR₁ r else 0) + (if r ∈ SR₂ then cR₂ r else 0)) *
          fieldAxiom p (Sum.inr r) =
        (∑ r ∈ SR₁, cR₁ r * fieldAxiom p (Sum.inr r)) +
        (∑ r ∈ SR₂, cR₂ r * fieldAxiom p (Sum.inr r)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1 <;> congr 1 <;> ext x <;> simp
    rw [heq₁, heq₂, hsumF, hsumE, hsumR]; ring
  · intro g _
    rw [add_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs with h1
      · exact le_trans (hdF₁ g h1) (le_max_left _ _)
      · simp
    · split_ifs with h2
      · exact le_trans (hdF₂ g h2) (le_max_right _ _)
      · simp
  · intro E _
    rw [add_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs with h1
      · exact le_trans (hdE₁ E h1) (le_max_left _ _)
      · simp
    · split_ifs with h2
      · exact le_trans (hdE₂ E h2) (le_max_right _ _)
      · simp
  · intro r _
    rw [add_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs with h1
      · exact le_trans (hdR₁ r h1) (le_max_left _ _)
      · simp
    · split_ifs with h2
      · exact le_trans (hdR₂ r h2) (le_max_right _ _)
      · simp

/-- Closure of `InNSIdeal` under negation at the same degree bound `d`. -/
lemma neg {d : ℕ} {f : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf : InNSIdeal F levels d f) : InNSIdeal F levels d (-f) := by
  obtain ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq, hdF, hdE, hdR⟩ := hf
  refine ⟨SF, SE, SR, fun g ↦ -cF g, fun E ↦ -cE E, fun r ↦ -cR r, hSF, hSE, hSR, ?_, ?_, ?_, ?_⟩
  · rw [heq]; simp [Finset.sum_neg_distrib]; ring
  · intro g hg; rw [neg_mul, MvPolynomial.totalDegree_neg]; exact hdF g hg
  · intro E hE; rw [neg_mul, MvPolynomial.totalDegree_neg]; exact hdE E hE
  · intro r hr; rw [neg_mul, MvPolynomial.totalDegree_neg]; exact hdR r hr

/-- Closure of `InNSIdeal` under subtraction with degree bound `max d₁ d₂`. -/
lemma sub {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf₁ : InNSIdeal F levels d₁ f₁) (hf₂ : InNSIdeal F levels d₂ f₂) :
    InNSIdeal F levels (max d₁ d₂) (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact add hf₁ (neg hf₂)

/-- Closure of `InNSIdeal` under left multiplication by `q`, increasing the bound by
`q.totalDegree`. -/
lemma mul_left (q : MvPolynomial (σ ⊕ τ) (ZMod p)) {d : ℕ} {f : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf : InNSIdeal F levels d f) : InNSIdeal F levels (q.totalDegree + d) (q * f) := by
  obtain ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq, hdF, hdE, hdR⟩ := hf
  refine ⟨SF, SE, SR, fun g ↦ q * cF g, fun E ↦ q * cE E, fun r ↦ q * cR r,
    hSF, hSE, hSR, ?_, ?_, ?_, ?_⟩
  · rw [heq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro g hg
    rw [mul_assoc]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (hdF g hg))
  · intro E hE
    rw [mul_assoc]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (hdE E hE))
  · intro r hr
    rw [mul_assoc]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (hdR r hr))

/-- Closure of `InNSIdeal` under right multiplication by `q`, increasing the bound by
`q.totalDegree`. -/
lemma mul_right (q : MvPolynomial (σ ⊕ τ) (ZMod p)) {d : ℕ} {f : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf : InNSIdeal F levels d f) : InNSIdeal F levels (d + q.totalDegree) (f * q) := by
  rw [mul_comm, Nat.add_comm]; exact mul_left q hf

/-- Closure of `InNSIdeal` under finite sums with uniform degree bound `d`. -/
lemma finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (σ ⊕ τ) (ZMod p))
    (d : ℕ) (h : ∀ i ∈ s, InNSIdeal F levels d (f i)) :
    InNSIdeal F levels d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero d]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa [max_self] using add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every base axiom `g ∈ F` (renamed via `Sum.inl`) lies in `InNSIdeal` at degree
`g.totalDegree`. -/
lemma of_mem_F {g : MvPolynomial σ (ZMod p)} (hg : g ∈ F) :
    InNSIdeal F levels g.totalDegree (MvPolynomial.rename Sum.inl g) :=
  ⟨{g}, ∅, ∅, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
    Finset.singleton_subset_iff.mpr hg, Finset.empty_subset _, Finset.empty_subset _,
    by simp,
    fun _ h ↦ by
      rw [Finset.mem_singleton] at h; subst h; simp [MvPolynomial.totalDegree_rename_le],
    fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Every extension polynomial `E ∈ levelsPolys levels` lies in `InNSIdeal` at degree
`E.totalDegree`. -/
lemma of_mem_levelsPolys {E : MvPolynomial (σ ⊕ τ) (ZMod p)} (hE : E ∈ levelsPolys levels) :
    InNSIdeal F levels E.totalDegree E :=
  ⟨∅, {E}, ∅, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    Finset.empty_subset _, Finset.singleton_subset_iff.mpr hE, Finset.empty_subset _,
    by simp, fun _ h ↦ by simp at h,
    fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; simp,
    fun _ h ↦ by simp at h⟩

/-- Every extension field axiom `r^p - r` (`r ∈ levelsExtVars levels`) lies in `InNSIdeal` at
degree `p`. -/
lemma of_mem_levelsExtVars [Fact p.Prime] {r : τ} (hr : r ∈ levelsExtVars levels) :
    InNSIdeal F levels p (fieldAxiom p (Sum.inr r)) :=
  ⟨∅, ∅, {r}, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    Finset.empty_subset _, Finset.empty_subset _, Finset.singleton_subset_iff.mpr hr,
    by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun _ h ↦ by
      rw [Finset.mem_singleton] at h; subst h; rw [one_mul, fieldAxiom_def]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_pow_le'' _ p).trans
          ((Nat.mul_le_mul_left p (totalDegree_X_le_one'' _)).trans_eq (Nat.mul_one p))
      · exact (totalDegree_X_le_one'' _).trans (Fact.out : p.Prime).one_lt.le⟩

/-- Convert an `InNSIdeal F levels d 1` witness into an `NSRefutation` of degree `≤ d`. -/
lemma toNSRefutation {d : ℕ} (h1 : InNSIdeal F levels d 1) :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    ∃ (ref : NSRefutation (F.image (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)) ∪
      levelsPolys levels ∪ extFieldAxioms p (levelsExtVars levels))),
      ref.degree ≤ d := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  dsimp only
  obtain ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq, hdF, hdE, hdR⟩ := h1
  let G := F.image (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)) ∪
    levelsPolys levels ∪ extFieldAxioms p (levelsExtVars levels)
  let cF' (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    ∑ g ∈ SF, if MvPolynomial.rename Sum.inl g = q then cF g else 0
  let cE' (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    if q ∈ SE then cE q else 0
  let cR' (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    ∑ r ∈ SR, if fieldAxiom p (Sum.inr r) = q then cR r else 0
  let coeff (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    cF' q + cE' q + cR' q
  have hsumF : ∑ q ∈ G, cF' q * q = ∑ g ∈ SF, cF g * MvPolynomial.rename Sum.inl g := by
    dsimp only [cF']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hmem : MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) g ∈ G :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨g, hSF hg, rfl⟩))
    rw [Finset.sum_eq_single (MvPolynomial.rename Sum.inl g)]
    · simp
    · intro q _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot hmem)
  have hsumE : ∑ q ∈ G, cE' q * q = ∑ E ∈ SE, cE E * E := by
    dsimp only [cE']
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    congr 1; ext E
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hE
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hSE hE))
  have hsumR : ∑ q ∈ G, cR' q * q = ∑ r ∈ SR, cR r * fieldAxiom p (Sum.inr r) := by
    dsimp only [cR']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmem : fieldAxiom p (Sum.inr r : σ ⊕ τ) ∈ G :=
      Finset.mem_union_right _ (mem_extFieldAxioms_iff.mpr ⟨r, hSR hr, rfl⟩)
    rw [Finset.sum_eq_single (fieldAxiom p (Sum.inr r))]
    · simp
    · intro q _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot hmem)
  refine ⟨⟨coeff, ?_⟩, ?_⟩
  · dsimp only [coeff]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsumF, hsumE, hsumR, ← heq]
  · refine Finset.sup_le fun q _ ↦ ?_
    dsimp only [coeff]
    simp_rw [add_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · dsimp only [cF']; rw [Finset.sum_mul]
      refine totalDegree_finset_sum_le'' _ _ d fun g hg ↦ ?_
      split_ifs with hq
      · subst hq; exact hdF g hg
      · simp
    · dsimp only [cE']
      split_ifs with hq
      · exact hdE q hq
      · simp
    · dsimp only [cR']; rw [Finset.sum_mul]
      refine totalDegree_finset_sum_le'' _ _ d fun r hr ↦ ?_
      split_ifs with hq
      · subst hq; exact hdR r hr
      · simp

end InNSIdeal
end NullstellensatzIdeal

section TelescopingAndAlgebraicIdentities

private lemma prod_range_sub_one {R : Type*} [CommRing R] (F : ℕ → R) (n : ℕ) :
    (∏ u ∈ Finset.range n, F u) - 1 =
      ∑ u ∈ Finset.range n, (∏ v ∈ Finset.range u, F v) * (F u - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    ring

private lemma fin_prod_sub_one {R : Type*} [CommRing R] {h : ℕ} (F : Fin h → R) :
    (∏ u : Fin h, F u) - 1 =
      ∑ u : Fin h, (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), F v) * (F u - 1) := by
  let F' (k : ℕ) : R := if hk : k < h then F ⟨k, hk⟩ else 1
  have hprod : (∏ u : Fin h, F u) = ∏ k ∈ Finset.range h, F' k := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [F', u.isLt]
  have hsum : (∑ u : Fin h,
      (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), F v) * (F u - 1)) =
      ∑ k ∈ Finset.range h, (∏ j ∈ Finset.range k, F' j) * (F' k - 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hFu : F' u.1 = F u := by simp [F', u.isLt]
    rw [hFu]; congr 1
    refine Finset.prod_bij (fun (v : Fin h) _ ↦ v.1)
      (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ hEq ↦ Fin.ext hEq)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) u.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun v hv ↦ by simp [F', v.isLt])
  rw [hprod, hsum, prod_range_sub_one]

/-- Exact polynomial identity expressing `disjPoly g r` as a linear combination of `g j`. -/
lemma disjPoly_eq_sum {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    disjPoly g r =
      ∑ u : Fin h, ∑ j : Fin m,
        ((∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
          MvPolynomial.X (Sum.inr (r u j))) * g j := by
  rw [disjPoly_def, ← neg_sub, fin_prod_sub_one, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfac : companionFactor g r u - 1 =
      - ∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j := by
    rw [companionFactor_def]; ring
  rw [hfac, mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact polynomial identity expressing `(disjPoly g r) ^ 2 - disjPoly g r` as a linear
combination of the companion extension polynomials `companionExtPoly g r j`. -/
lemma disjPoly_sq_sub_eq_sum {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    (disjPoly g r) ^ 2 - disjPoly g r =
      ∑ u : Fin h, ∑ j : Fin m,
        (- (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
          MvPolynomial.X (Sum.inr (r u j))) * companionExtPoly g r j := by
  have h1 : (disjPoly g r) ^ 2 - disjPoly g r =
      ((∏ u : Fin h, companionFactor g r u) - 1) * (1 - disjPoly g r) := by
    rw [disjPoly_def]; ring
  rw [h1, fin_prod_sub_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfac : companionFactor g r u - 1 =
      - ∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j := by
    rw [companionFactor_def]; ring
  rw [hfac, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_one_sub_disjPoly g r j]
  ring

private lemma prefix_prod_totalDegree_le {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    (u : Fin h) (j : Fin m) :
    let Δ := Finset.univ.sup fun k ↦ (g k).totalDegree
    ((∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
      MvPolynomial.X (Sum.inr (r u j))).totalDegree ≤ (h - 1) * (1 + Δ) + 1 := by
  intro Δ
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_X_le_one'' _))
  refine (totalDegree_finset_prod_le'' _ _).trans ?_
  calc (∑ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1),
          (companionFactor g r v).totalDegree)
      ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), (1 + Δ) :=
        Finset.sum_le_sum fun v _ ↦ companionFactor_totalDegree_le' g r v
    _ = (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).card * (1 + Δ) := by simp
    _ ≤ (h - 1) * (1 + Δ) := by
        refine Nat.mul_le_mul_right _ ?_
        have hsub : (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).image Fin.val ⊆
            Finset.range (h - 1) := fun x hx ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          have := (Finset.mem_filter.mp hv).2
          have := u.isLt
          exact Finset.mem_range.mpr (by omega)
        calc (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).card
            = ((Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (h - 1)).card := Finset.card_le_card hsub
          _ = h - 1 := Finset.card_range _

/-- Booleanity `(disjPoly g r) ^ 2 - disjPoly g r ∈ I` at degree `≤ 2 * h * (1 + Δ)`. -/
lemma inNSIdeal_disjPoly_bool {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    (hE : ∀ j : Fin m, companionExtPoly g r j ∈ levelsPolys levels) :
    let Δ := Finset.univ.sup fun j ↦ (g j).totalDegree
    InNSIdeal F levels (2 * h * (1 + Δ)) ((disjPoly g r) ^ 2 - disjPoly g r) := by
  intro Δ
  rw [disjPoly_sq_sub_eq_sum]
  refine InNSIdeal.finset_sum Finset.univ _ _ fun u _ ↦
    InNSIdeal.finset_sum Finset.univ _ _ fun j _ ↦ ?_
  have hE_mem := InNSIdeal.of_mem_levelsPolys (F := F) (hE j)
  refine (InNSIdeal.mul_left _ hE_mem).mono ?_
  have hE_deg : (companionExtPoly g r j).totalDegree ≤ Δ + h * (1 + Δ) := by
    rw [companionExtPoly_def]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      (Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j)) ?_)
    refine (totalDegree_finset_prod_le'' _ _).trans ?_
    calc ∑ v : Fin h, (companionFactor g r v).totalDegree
        ≤ ∑ _v : Fin h, (1 + Δ) := Finset.sum_le_sum fun v _ ↦ companionFactor_totalDegree_le' g r v
      _ = h * (1 + Δ) := by simp
  have hpref_deg :
      (- (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
        MvPolynomial.X (Sum.inr (r u j))).totalDegree ≤ (h - 1) * (1 + Δ) + 1 := by
    rw [neg_mul, MvPolynomial.totalDegree_neg]
    exact prefix_prod_totalDegree_le g r u j
  have h1 : 1 ≤ h := Nat.pos_of_ne_zero (Fin.pos u).ne'
  calc (- (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
          MvPolynomial.X (Sum.inr (r u j))).totalDegree +
        (companionExtPoly g r j).totalDegree
      ≤ ((h - 1) * (1 + Δ) + 1) + (Δ + h * (1 + Δ)) := Nat.add_le_add hpref_deg hE_deg
    _ = ((h - 1) + 1) * (1 + Δ) + h * (1 + Δ) := by ring
    _ = h * (1 + Δ) + h * (1 + Δ) := by rw [Nat.sub_add_cancel h1]
    _ = 2 * h * (1 + Δ) := by ring

/-- If all `g j` lie in `InNSIdeal` at degree `≤ d₀`, then `disjPoly g r` lies in `InNSIdeal`
at degree `≤ h * (1 + Δ) + d₀`. -/
lemma inNSIdeal_disjPoly_of_all_zero {p m h d₀ : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    (hg : ∀ j : Fin m, InNSIdeal F levels d₀ (g j)) :
    let Δ := Finset.univ.sup fun j ↦ (g j).totalDegree
    InNSIdeal F levels (h * (1 + Δ) + d₀) (disjPoly g r) := by
  intro Δ
  rw [disjPoly_eq_sum]
  refine InNSIdeal.finset_sum Finset.univ _ _ fun u _ ↦
    InNSIdeal.finset_sum Finset.univ _ _ fun j _ ↦ ?_
  refine (InNSIdeal.mul_left _ (hg j)).mono ?_
  have h1 : 1 ≤ h := Nat.pos_of_ne_zero (Fin.pos u).ne'
  have hpref_deg :
      ((∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
        MvPolynomial.X (Sum.inr (r u j))).totalDegree ≤ h * (1 + Δ) := by
    calc _ ≤ (h - 1) * (1 + Δ) + 1 := prefix_prod_totalDegree_le g r u j
      _ ≤ (h - 1) * (1 + Δ) + (1 + Δ) := Nat.add_le_add_left (by omega) _
      _ = ((h - 1) + 1) * (1 + Δ) := by ring
      _ = h * (1 + Δ) := by rw [Nat.sub_add_cancel h1]
  exact Nat.add_le_add_right hpref_deg d₀

/-- If `1 - g i` lies in `InNSIdeal` at degree `≤ d₁` and `companionExtPoly g r i ∈ levelsPolys`,
then `1 - disjPoly g r` lies in `InNSIdeal` at degree `≤ d₁ + h * (1 + Δ) + Δ`. -/
lemma inNSIdeal_one_sub_disjPoly_of_one {p m h d₁ : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m)
    (hE : companionExtPoly g r i ∈ levelsPolys levels)
    (hgi : InNSIdeal F levels d₁ (1 - g i)) :
    let Δ := Finset.univ.sup fun j ↦ (g j).totalDegree
    InNSIdeal F levels (d₁ + h * (1 + Δ) + Δ) (1 - disjPoly g r) := by
  intro Δ
  have hid : 1 - disjPoly g r = companionExtPoly g r i + (1 - g i) * (1 - disjPoly g r) := by
    rw [← mul_one_sub_disjPoly g r i]; ring
  rw [hid]
  have h1 := InNSIdeal.of_mem_levelsPolys (F := F) hE
  have h2 := InNSIdeal.mul_right (1 - disjPoly g r) hgi
  have hE_deg : (companionExtPoly g r i).totalDegree ≤ d₁ + h * (1 + Δ) + Δ := by
    rw [companionExtPoly_def]
    simp only [← companionFactor_def]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi_le : (g i).totalDegree ≤ Δ :=
      Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ i)
    have hp_le : (∏ u : Fin h, companionFactor g r u).totalDegree ≤ h * (1 + Δ) :=
      (totalDegree_finset_prod_le'' _ _).trans (by
        calc ∑ u : Fin h, (companionFactor g r u).totalDegree
            ≤ ∑ _u : Fin h, (1 + Δ) :=
              Finset.sum_le_sum fun u _ ↦ companionFactor_totalDegree_le' g r u
          _ = h * (1 + Δ) := by simp)
    omega
  have h2_deg : d₁ + (1 - disjPoly g r).totalDegree ≤ d₁ + h * (1 + Δ) + Δ := by
    have hd : (1 - disjPoly g r).totalDegree ≤ h * (1 + Δ) := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact totalDegree_disjPoly_le g r
    omega
  simpa [max_self] using InNSIdeal.add (h1.mono hE_deg) (h2.mono h2_deg)

/-- Polynomial step identity for modular counting modulo $u^2 - u$: for every $k \in \mathbb{N}$,
$(S + u - c)^k - \bigl(u (S + 1 - c)^k + (1 - u)(S - c)^k\bigr)$ is divisible by $u^2 - u$ with
quotient of degree at most $k (\max(\deg S, \deg u) + 1)$. -/
lemma mod_step_poly_id {p : ℕ} {σ τ : Type*}
    (S u : MvPolynomial (σ ⊕ τ) (ZMod p)) (c : ZMod p) (k : ℕ) :
    ∃ Q : MvPolynomial (σ ⊕ τ) (ZMod p),
      Q.totalDegree ≤ k * (max S.totalDegree u.totalDegree + 1) ∧
      (S + u - MvPolynomial.C c) ^ k -
        (u * (S + 1 - MvPolynomial.C c) ^ k + (1 - u) * (S - MvPolynomial.C c) ^ k) =
        Q * (u ^ 2 - u) := by
  let M := max S.totalDegree u.totalDegree
  have hSM : S.totalDegree ≤ M := le_max_left _ _
  have huM : u.totalDegree ≤ M := le_max_right _ _
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨Q₀, hQ₀_deg, hQ₀_eq⟩ := ih
    change Q₀.totalDegree ≤ k * (M + 1) at hQ₀_deg
    let A := (S + 1 - MvPolynomial.C c) ^ k
    let B := (S - MvPolynomial.C c) ^ k
    refine ⟨Q₀ * (S + u - MvPolynomial.C c) + (A - B), ?_, ?_⟩
    · change (Q₀ * (S + u - MvPolynomial.C c) + (A - B)).totalDegree ≤ (k + 1) * (M + 1)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hstep : (S + u - MvPolynomial.C c).totalDegree ≤ M + 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans
            (max_le ((MvPolynomial.totalDegree_add _ _).trans (by omega)) (by simp))
        have hmul : k * (M + 1) + (M + 1) = (k + 1) * (M + 1) := by ring
        omega
      · have h1_deg : (1 : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree = 0 := by simp
        have hA : A.totalDegree ≤ k * (M + 1) :=
          (totalDegree_pow_le'' _ k).trans (Nat.mul_le_mul_left k
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le
              ((MvPolynomial.totalDegree_add _ _).trans (by omega)) (by simp))))
        have hB : B.totalDegree ≤ k * (M + 1) :=
          (totalDegree_pow_le'' _ k).trans (Nat.mul_le_mul_left k
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) (by simp))))
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> nlinarith
    · have hpow : (S + u - MvPolynomial.C c) ^ (k + 1) =
          (S + u - MvPolynomial.C c) ^ k * (S + u - MvPolynomial.C c) := pow_succ _ k
      have hmul_eq : (S + u - MvPolynomial.C c) ^ k * (S + u - MvPolynomial.C c) =
          (u * A + (1 - u) * B + Q₀ * (u ^ 2 - u)) * (S + u - MvPolynomial.C c) := by
        rw [← sub_eq_iff_eq_add'.mp hQ₀_eq]
      rw [hpow, hmul_eq]
      dsimp only [A, B]
      rw [pow_succ (S + 1 - MvPolynomial.C c) k, pow_succ (S - MvPolynomial.C c) k]
      ring

end TelescopingAndAlgebraicIdentities

section SchemaPartitionOfUnity

/-- Strict upper bound on metavariable indices occurring in a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore] def schemaMaxVar : DeMorganSchema → ℕ
  | .const _ => 0
  | .var n => n + 1
  | .neg s => schemaMaxVar s
  | .or s₁ s₂ => max (schemaMaxVar s₁) (schemaMaxVar s₂)
  | .and s₁ s₂ => max (schemaMaxVar s₁) (schemaMaxVar s₂)

/-- Strict upper bound on metavariable indices occurring in a `FregeRule`. -/
@[expose, nolint defsWithUnderscore] def ruleMaxVar (r : FregeRule) : ℕ :=
  (r.conclusion :: r.premises).foldr (fun s m ↦ max (schemaMaxVar s) m) 0

/-- Strict upper bound on metavariable indices occurring in a `FregeCalculus`. -/
@[expose, nolint defsWithUnderscore] def calcMaxVar (F_calc : FregeCalculus) : ℕ :=
  F_calc.rules.foldr (fun r m ↦ max (ruleMaxVar r) m) 0

/-- Every rule in `F_calc.rules` has metavariable bound at most `calcMaxVar F_calc`. -/
lemma ruleMaxVar_le_calcMaxVar {F_calc : FregeCalculus} {r : FregeRule}
    (hr : r ∈ F_calc.rules) : ruleMaxVar r ≤ calcMaxVar F_calc := by
  dsimp only [calcMaxVar]
  generalize F_calc.rules = rs at hr ⊢
  induction rs with
  | nil => simp at hr
  | cons r' rs ih =>
    rcases List.mem_cons.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

/-- Every schema occurring in `r` has metavariable bound at most `ruleMaxVar r`. -/
lemma schemaMaxVar_le_ruleMaxVar {r : FregeRule} {s : DeMorganSchema}
    (hs : s ∈ r.conclusion :: r.premises) : schemaMaxVar s ≤ ruleMaxVar r := by
  dsimp only [ruleMaxVar]
  generalize r.conclusion :: r.premises = ss at hs ⊢
  induction ss with
  | nil => simp at hs
  | cons s' ss ih =>
    rcases List.mem_cons.mp hs with rfl | hss
    · exact le_max_left _ _
    · exact (ih hss).trans (le_max_right _ _)

/-- Syntactic node count of a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore] def schemaSize : DeMorganSchema → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg s => schemaSize s + 1
  | .or s₁ s₂ => schemaSize s₁ + schemaSize s₂ + 1
  | .and s₁ s₂ => schemaSize s₁ + schemaSize s₂ + 1

/-- Maximum syntactic node count among schemas in a `FregeRule`. -/
@[expose, nolint defsWithUnderscore] def ruleSize (r : FregeRule) : ℕ :=
  (r.conclusion :: r.premises).foldr (fun s m ↦ max (schemaSize s) m) 0

/-- Maximum syntactic node count among schemas in a `FregeCalculus`. -/
@[expose, nolint defsWithUnderscore] def calcSize (F_calc : FregeCalculus) : ℕ :=
  F_calc.rules.foldr (fun r m ↦ max (ruleSize r) m) 0

/-- Every rule in `F_calc.rules` has syntactic size at most `calcSize F_calc`. -/
lemma ruleSize_le_calcSize {F_calc : FregeCalculus} {r : FregeRule}
    (hr : r ∈ F_calc.rules) : ruleSize r ≤ calcSize F_calc := by
  dsimp only [calcSize]
  generalize F_calc.rules = rs at hr ⊢
  induction rs with
  | nil => simp at hr
  | cons r' rs ih =>
    rcases List.mem_cons.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

/-- Every schema occurring in `r` has syntactic size at most `ruleSize r`. -/
lemma schemaSize_le_ruleSize {r : FregeRule} {s : DeMorganSchema}
    (hs : s ∈ r.conclusion :: r.premises) : schemaSize s ≤ ruleSize r := by
  dsimp only [ruleSize]
  generalize r.conclusion :: r.premises = ss at hs ⊢
  induction ss with
  | nil => simp at hs
  | cons s' ss ih =>
    rcases List.mem_cons.mp hs with rfl | hss
    · exact le_max_left _ _
    · exact (ih hss).trans (le_max_right _ _)

/-- Boolean indicator polynomial $\prod_{k < M} u_k^{v_k} (1 - u_k)^{1 - v_k}$ for
$v \in \{0, 1\}^M$. -/
@[expose, nolint defsWithUnderscore] noncomputable def boolIndPoly {p M : ℕ} {σ τ : Type*}
    (u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p)) (v : Fin M → Bool) :
    MvPolynomial (σ ⊕ τ) (ZMod p) :=
  ∏ k : Fin M, if v k then u k else 1 - u k

/-- The Boolean indicator polynomials `boolIndPoly u v` sum to `1` over all $v \in \{0,1\}^M$. -/
lemma sum_boolIndPoly {p M : ℕ} {σ τ : Type*}
    (u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p)) :
    ∑ v : Fin M → Bool, boolIndPoly u v = 1 := by
  induction M with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [boolIndPoly]
  | succ M ih =>
    let equiv : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun ⟨b, v'⟩ ↦ Fin.cons b v'
        invFun := fun v ↦ (v 0, fun k ↦ v k.succ)
        left_inv := fun ⟨b, v'⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by
          ext k; refine Fin.cases ?_ ?_ k <;> simp }
    rw [← Equiv.sum_comp equiv]
    have hterm : ∀ pair : Bool × (Fin M → Bool),
        boolIndPoly u (equiv pair) =
          (if pair.1 then u 0 else 1 - u 0) * boolIndPoly (fun k ↦ u k.succ) pair.2 := by
      rintro ⟨b, v'⟩
      dsimp only [boolIndPoly, equiv]
      rw [Fin.prod_univ_succ]
      simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih (fun k ↦ u k.succ)]
    ring

/-- Degree upper bound `M * D` for `boolIndPoly u v` when each `u k` has total degree `≤ D`. -/
lemma totalDegree_boolIndPoly_le {p M D : ℕ} {σ τ : Type*}
    {u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p)} (hu : ∀ k : Fin M, (u k).totalDegree ≤ D)
    (v : Fin M → Bool) :
    (boolIndPoly u v).totalDegree ≤ M * D := by
  dsimp only [boolIndPoly]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.prod_univ_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h0 : (if v 0 then u 0 else 1 - u 0).totalDegree ≤ D := by
      split_ifs
      · exact hu 0
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hu 0))
    have hrest := ih (fun k ↦ hu k.succ) (fun k ↦ v k.succ)
    have hmul : D + M * D = (M + 1) * D := by ring
    omega

/-- Factor `boolIndPoly u v` across coordinate `k₀` into the `k₀`-literal and a low-degree
remainder over the remaining coordinates. -/
lemma boolIndPoly_split_coord {p M : ℕ} {σ τ : Type*}
    (u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p)) (v : Fin M → Bool) (k₀ : Fin M) :
    ∃ rest : MvPolynomial (σ ⊕ τ) (ZMod p),
      rest.totalDegree ≤ (M - 1) * (Finset.univ.sup fun k ↦ (u k).totalDegree) ∧
      boolIndPoly u v = (if v k₀ then u k₀ else 1 - u k₀) * rest := by
  classical
  refine ⟨∏ k ∈ Finset.univ.erase k₀, if v k then u k else 1 - u k, ?_, ?_⟩
  · let Δ := Finset.univ.sup fun k ↦ (u k).totalDegree
    have hprod_le : (∏ k ∈ Finset.univ.erase k₀, if v k then u k else 1 - u k).totalDegree ≤
        ∑ k ∈ Finset.univ.erase k₀, (if v k then u k else 1 - u k).totalDegree := by
      clear Δ
      induction (Finset.univ.erase k₀) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)
    refine hprod_le.trans ?_
    calc ∑ k ∈ Finset.univ.erase k₀, (if v k then u k else 1 - u k).totalDegree
        ≤ ∑ _k ∈ Finset.univ.erase k₀, Δ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : (u k).totalDegree ≤ Δ :=
            Finset.le_sup (f := fun j ↦ (u j).totalDegree) (Finset.mem_univ k)
          split_ifs
          · exact hk
          · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hk)
      _ = (Finset.univ.erase k₀).card * Δ := by simp
      _ = (M - 1) * Δ := by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin]
  · dsimp only [boolIndPoly]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]

/-- Modulo `InNSIdeal` and the Boolean indicator `boolIndPoly u v`, evaluating a `DeMorganSchema`
algebraically agrees with its Boolean truth evaluation `s.eval v'` at low degree. -/
lemma schema_eval_mul_boolIndPoly {p h M D d_b : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    {u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hu_deg : ∀ k : Fin M, (u k).totalDegree ≤ D)
    (hu_bool : ∀ k : Fin M, InNSIdeal F levels d_b (u k ^ 2 - u k))
    (v : Fin M → Bool)
    (evalS : DeMorganSchema → MvPolynomial (σ ⊕ τ) (ZMod p))
    (heval_const : ∀ b : Bool, evalS (.const b) = if b then 1 else 0)
    (heval_var : ∀ (n : ℕ) (hn : n < M), evalS (.var n) = u ⟨n, hn⟩)
    (heval_neg : ∀ s, evalS s.neg = 1 - evalS s)
    (heval_or : ∀ s₁ s₂, evalS (s₁.or s₂) = evalS s₁ + evalS s₂ - evalS s₁ * evalS s₂)
    (heval_and : ∀ s₁ s₂, evalS (s₁.and s₂) = evalS s₁ * evalS s₂)
    (heval_deg : ∀ s, schemaMaxVar s ≤ M → (evalS s).totalDegree ≤ schemaSize s * D)
    (s : DeMorganSchema) (hs : schemaMaxVar s ≤ M) :
    let v' : ℕ → Bool := fun n ↦ if hn : n < M then v ⟨n, hn⟩ else false
    InNSIdeal F levels (max d_b D + (M + schemaSize s) * D)
      ((evalS s - (if s.eval v' then 1 else 0)) * boolIndPoly u v) := by
  intro v'
  have hind_deg : (boolIndPoly u v).totalDegree ≤ M * D := totalDegree_boolIndPoly_le hu_deg v
  induction s with
  | const b =>
    have hv' : (DeMorganSchema.const b).eval v' = b := rfl
    rw [heval_const, hv', sub_self, zero_mul]
    exact InNSIdeal.zero _
  | var n =>
    have hn : n < M := by dsimp [schemaMaxVar] at hs; omega
    let k₀ : Fin M := ⟨n, hn⟩
    have hv' : (DeMorganSchema.var n).eval v' = v k₀ := by
      rw [DeMorganSchema.eval_var]; dsimp only [v', k₀]; exact dite_eq_left hn
    rw [heval_var n hn, hv']
    obtain ⟨rest, hrest_deg, hsplit⟩ := boolIndPoly_split_coord u v k₀
    have hsup_le : (Finset.univ.sup fun k ↦ (u k).totalDegree) ≤ D :=
      Finset.sup_le fun k _ ↦ hu_deg k
    have hrest_le : rest.totalDegree ≤ M * D :=
      hrest_deg.trans (Nat.mul_le_mul (Nat.sub_le M 1) hsup_le)
    rw [hsplit]
    by_cases hvk : v k₀ = true
    · simp only [hvk, ↓reduceIte]
      have hid : (u k₀ - 1) * (u k₀ * rest) = rest * (u k₀ ^ 2 - u k₀) := by ring
      rw [hid]
      refine (InNSIdeal.mul_left rest (hu_bool k₀)).mono ?_
      have : max d_b D + (M + schemaSize (.var n)) * D = M * D + (max d_b D + D) := by
        dsimp [schemaSize]; ring
      omega
    · have hvkf : v k₀ = false := Bool.eq_false_iff.mpr hvk
      simp only [hvkf, Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hid : u k₀ * ((1 - u k₀) * rest) = (-rest) * (u k₀ ^ 2 - u k₀) := by ring
      rw [hid]
      refine (InNSIdeal.mul_left (-rest) (hu_bool k₀)).mono ?_
      rw [MvPolynomial.totalDegree_neg]
      have : max d_b D + (M + schemaSize (.var n)) * D = M * D + (max d_b D + D) := by
        dsimp [schemaSize]; ring
      omega
  | neg s ih =>
    have h1 := ih hs
    have hid : (evalS s.neg - (if s.neg.eval v' then 1 else 0)) * boolIndPoly u v =
        - ((evalS s - (if s.eval v' then 1 else 0)) * boolIndPoly u v) := by
      rw [heval_neg, DeMorganSchema.eval_neg]
      cases s.eval v' <;> simp; ring
    rw [hid]
    refine h1.neg.mono ?_
    have hsz : (M + schemaSize s) * D ≤ (M + schemaSize s.neg) * D :=
      Nat.mul_le_mul_right D (by dsimp [schemaSize]; omega)
    omega
  | or s₁ s₂ ih₁ ih₂ =>
    have hs₁ : schemaMaxVar s₁ ≤ M := le_trans (le_max_left _ _) hs
    have hs₂ : schemaMaxVar s₂ ≤ M := le_trans (le_max_right _ _) hs
    have h1 := ih₁ hs₁
    have h2 := ih₂ hs₂
    let c₁ : MvPolynomial (σ ⊕ τ) (ZMod p) := if s₁.eval v' then 1 else 0
    let c₂ : MvPolynomial (σ ⊕ τ) (ZMod p) := if s₂.eval v' then 1 else 0
    have hid : (evalS (s₁.or s₂) - (if (s₁.or s₂).eval v' then 1 else 0)) * boolIndPoly u v =
        (1 - evalS s₂) * ((evalS s₁ - c₁) * boolIndPoly u v) +
        (1 - c₁) * ((evalS s₂ - c₂) * boolIndPoly u v) := by
      rw [heval_or, DeMorganSchema.eval_or]
      dsimp only [c₁, c₂]
      cases s₁.eval v' <;> cases s₂.eval v' <;> simp <;> ring
    rw [hid]
    have hdeg1 : (1 - evalS s₂).totalDegree ≤ schemaSize s₂ * D :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (heval_deg s₂ hs₂))
    have hdeg2 : (1 - c₁).totalDegree ≤ D := by
      dsimp only [c₁]; split_ifs <;> simp
    have hstep1 : schemaSize s₂ * D + (max d_b D + (M + schemaSize s₁) * D) ≤
        max d_b D + (M + schemaSize (s₁.or s₂)) * D := by
      have : schemaSize s₂ * D + (M + schemaSize s₁) * D ≤ (M + schemaSize (s₁.or s₂)) * D := by
        have hle : schemaSize s₁ + schemaSize s₂ ≤ schemaSize (s₁.or s₂) := by
          dsimp [schemaSize]; omega
        calc schemaSize s₂ * D + (M + schemaSize s₁) * D =
              (M + (schemaSize s₁ + schemaSize s₂)) * D := by ring
          _ ≤ (M + schemaSize (s₁.or s₂)) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have hstep2 : D + (max d_b D + (M + schemaSize s₂) * D) ≤
        max d_b D + (M + schemaSize (s₁.or s₂)) * D := by
      have : D + (M + schemaSize s₂) * D ≤ (M + schemaSize (s₁.or s₂)) * D := by
        have hle : schemaSize s₂ + 1 ≤ schemaSize (s₁.or s₂) := by dsimp [schemaSize]; omega
        calc D + (M + schemaSize s₂) * D = (M + (schemaSize s₂ + 1)) * D := by ring
          _ ≤ (M + schemaSize (s₁.or s₂)) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have ht1 := (InNSIdeal.mul_left (1 - evalS s₂) h1).mono
      ((Nat.add_le_add_right hdeg1 _).trans hstep1)
    have ht2 := (InNSIdeal.mul_left (1 - c₁) h2).mono
      ((Nat.add_le_add_right hdeg2 _).trans hstep2)
    simpa [max_self] using InNSIdeal.add ht1 ht2
  | and s₁ s₂ ih₁ ih₂ =>
    have hs₁ : schemaMaxVar s₁ ≤ M := le_trans (le_max_left _ _) hs
    have hs₂ : schemaMaxVar s₂ ≤ M := le_trans (le_max_right _ _) hs
    have h1 := ih₁ hs₁
    have h2 := ih₂ hs₂
    let c₁ : MvPolynomial (σ ⊕ τ) (ZMod p) := if s₁.eval v' then 1 else 0
    have hid : (evalS (s₁.and s₂) - (if (s₁.and s₂).eval v' then 1 else 0)) * boolIndPoly u v =
        evalS s₂ * ((evalS s₁ - c₁) * boolIndPoly u v) +
        c₁ * ((evalS s₂ - (if s₂.eval v' then 1 else 0)) * boolIndPoly u v) := by
      rw [heval_and, DeMorganSchema.eval_and]
      dsimp only [c₁]
      cases s₁.eval v' <;> cases s₂.eval v' <;> simp <;> ring
    rw [hid]
    have hdeg1 : (evalS s₂).totalDegree ≤ schemaSize s₂ * D := heval_deg s₂ hs₂
    have hdeg2 : c₁.totalDegree ≤ D := by
      dsimp only [c₁]; split_ifs <;> simp
    have hstep1 : schemaSize s₂ * D + (max d_b D + (M + schemaSize s₁) * D) ≤
        max d_b D + (M + schemaSize (s₁.and s₂)) * D := by
      have : schemaSize s₂ * D + (M + schemaSize s₁) * D ≤ (M + schemaSize (s₁.and s₂)) * D := by
        have hle : schemaSize s₁ + schemaSize s₂ ≤ schemaSize (s₁.and s₂) := by
          dsimp [schemaSize]; omega
        calc schemaSize s₂ * D + (M + schemaSize s₁) * D =
              (M + (schemaSize s₁ + schemaSize s₂)) * D := by ring
          _ ≤ (M + schemaSize (s₁.and s₂)) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have hstep2 : D + (max d_b D + (M + schemaSize s₂) * D) ≤
        max d_b D + (M + schemaSize (s₁.and s₂)) * D := by
      have : D + (M + schemaSize s₂) * D ≤ (M + schemaSize (s₁.and s₂)) * D := by
        have hle : schemaSize s₂ + 1 ≤ schemaSize (s₁.and s₂) := by dsimp [schemaSize]; omega
        calc D + (M + schemaSize s₂) * D = (M + (schemaSize s₂ + 1)) * D := by ring
          _ ≤ (M + schemaSize (s₁.and s₂)) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have ht1 := (InNSIdeal.mul_left (evalS s₂) h1).mono
      ((Nat.add_le_add_right hdeg1 _).trans hstep1)
    have ht2 := (InNSIdeal.mul_left c₁ h2).mono
      ((Nat.add_le_add_right hdeg2 _).trans hstep2)
    simpa [max_self] using InNSIdeal.add ht1 ht2

end SchemaPartitionOfUnity

section FlattenedFormulas

/-- Flatten nested top-level disjunctions into a list of non-disjunction summands. -/
@[expose, simp, nolint defsWithUnderscore]
def orArgs {p : ℕ} {σ : Type*} : ModPFormula p σ → List (ModPFormula p σ)
  | .or a b => orArgs a ++ orArgs b
  | φ => [φ]

/-- Flatten nested top-level conjunctions into a list of non-conjunction conjuncts. -/
@[expose, simp, nolint defsWithUnderscore]
def andArgs {p : ℕ} {σ : Type*} : ModPFormula p σ → List (ModPFormula p σ)
  | .and a b => andArgs a ++ andArgs b
  | φ => [φ]

/-- Number of flattened disjunction arguments of `φ` is at most `φ.size`. -/
lemma length_orArgs_le_size {p : ℕ} {σ : Type*} (φ : ModPFormula p σ) :
    (orArgs φ).length ≤ φ.size := by
  cases φ with
  | or a b =>
    simp only [orArgs, List.length_append, ModPFormula.size_or]
    have iha := length_orArgs_le_size a
    have ihb := length_orArgs_le_size b
    omega
  | const _ | var _ | neg _ | and _ _ | mod _ _ => simp [orArgs]
termination_by φ.size

/-- Number of flattened conjunction arguments of `φ` is at most `φ.size`. -/
lemma length_andArgs_le_size {p : ℕ} {σ : Type*} (φ : ModPFormula p σ) :
    (andArgs φ).length ≤ φ.size := by
  cases φ with
  | and a b =>
    simp only [andArgs, List.length_append, ModPFormula.size_and]
    have iha := length_andArgs_le_size a
    have ihb := length_andArgs_le_size b
    omega
  | const _ | var _ | neg _ | or _ _ | mod _ _ => simp [andArgs]
termination_by φ.size

/-- Every flattened disjunction argument `χ ∈ orArgs φ` has alternating depth `≤ φ.orSubdepth`.
-/
lemma mem_orArgs_depth_le {p : ℕ} {σ : Type*} {φ χ : ModPFormula p σ}
    (h : χ ∈ orArgs φ) : χ.depth ≤ φ.orSubdepth := by
  cases φ with
  | or a b =>
    simp only [orArgs, List.mem_append] at h
    rcases h with ha | hb
    · exact (mem_orArgs_depth_le ha).trans (le_max_left _ _)
    · exact (mem_orArgs_depth_le hb).trans (le_max_right _ _)
  | const _ | var _ | neg _ | and _ _ | mod _ _ =>
    simp only [orArgs, List.mem_singleton] at h
    subst h; simp
termination_by φ.size

/-- Every flattened conjunction argument `χ ∈ andArgs φ` has alternating depth `≤ φ.andSubdepth`.
-/
lemma mem_andArgs_depth_le {p : ℕ} {σ : Type*} {φ χ : ModPFormula p σ}
    (h : χ ∈ andArgs φ) : χ.depth ≤ φ.andSubdepth := by
  cases φ with
  | and a b =>
    simp only [andArgs, List.mem_append] at h
    rcases h with ha | hb
    · exact (mem_andArgs_depth_le ha).trans (le_max_left _ _)
    · exact (mem_andArgs_depth_le hb).trans (le_max_right _ _)
  | const _ | var _ | neg _ | or _ _ | mod _ _ =>
    simp only [andArgs, List.mem_singleton] at h
    subst h; simp
termination_by φ.size

mutual

/-- Preorder traversal collecting all subformulas of a `ModPFormula`. -/
@[expose, simp, nolint defsWithUnderscore]
def subformulas {p : ℕ} {σ : Type*} : ModPFormula p σ → List (ModPFormula p σ)
  | .const b => [.const b]
  | .var x => [.var x]
  | .neg φ => (.neg φ) :: subformulas φ
  | .or a b => (.or a b) :: (subformulas a ++ subformulas b)
  | .and a b => (.and a b) :: (subformulas a ++ subformulas b)
  | .mod i l => (.mod i l) :: subformulasList l

/-- Preorder traversal collecting all subformulas across a list of formulas. -/
@[expose, simp, nolint defsWithUnderscore] def subformulasList {p : ℕ} {σ : Type*} :
    List (ModPFormula p σ) → List (ModPFormula p σ)
  | [] => []
  | φ :: l => subformulas φ ++ subformulasList l

end

/-- Reflexivity of subformula membership: every formula appears in `subformulas φ`. -/
lemma mem_subformulas_self {p : ℕ} {σ : Type*} (φ : ModPFormula p σ) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

mutual

/-- Total length of `subformulas φ` is bounded by `φ.size`. -/
lemma length_subformulas_le {p : ℕ} {σ : Type*} (φ : ModPFormula p σ) :
    (subformulas φ).length ≤ φ.size := by
  cases φ with
  | const _ | var _ => simp [subformulas]
  | neg ψ =>
    simp only [subformulas, List.length_cons, ModPFormula.size_neg]
    exact Nat.succ_le_succ (length_subformulas_le ψ)
  | or a b | and a b =>
    simp only [subformulas, List.length_cons, List.length_append, ModPFormula.size_or,
      ModPFormula.size_and]
    have ha := length_subformulas_le a
    have hb := length_subformulas_le b
    omega
  | mod _ l =>
    simp only [subformulas, List.length_cons, ModPFormula.size_mod]
    exact Nat.succ_le_succ (length_subformulasList_le l)

/-- Total length of `subformulasList l` is bounded by `ModPFormula.sizeList l`. -/
lemma length_subformulasList_le {p : ℕ} {σ : Type*} (l : List (ModPFormula p σ)) :
    (subformulasList l).length ≤ ModPFormula.sizeList l := by
  cases l with
  | nil => simp [subformulasList]
  | cons φ l =>
    simp only [subformulasList, List.length_append, ModPFormula.sizeList_cons]
    exact Nat.add_le_add (length_subformulas_le φ) (length_subformulasList_le l)

end

/-- Every subformula of an element `φ ∈ l` appears in `subformulasList l`. -/
lemma mem_subformulasList_of_mem {p : ℕ} {σ : Type*} {φ : ModPFormula p σ}
    {l : List (ModPFormula p σ)} (h : φ ∈ l) :
    ∀ ψ ∈ subformulas φ, ψ ∈ subformulasList l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    intro ψ hψ
    simp only [subformulasList, List.mem_append]
    rcases List.mem_cons.mp h with rfl | hl
    · exact Or.inl hψ
    · exact Or.inr (ih hl ψ hψ)

/-- Every subformula of the right branch `b` belongs to `subformulas (a.or b)`. -/
lemma mem_subformulas_or_right {p : ℕ} {σ : Type*} {a b χ : ModPFormula p σ}
    (h : χ ∈ subformulas b) : χ ∈ subformulas (a.or b) := by
  simp only [subformulas, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr h)

/-- Every subformula `ψ` of a list member `φ ∈ l` belongs to `subformulas (.mod i l)`. -/
lemma mem_subformulas_mod_of_mem {p : ℕ} {σ : Type*} {i : ZMod p}
    {l : List (ModPFormula p σ)} {φ ψ : ModPFormula p σ}
    (hφ : φ ∈ l) (hψ : ψ ∈ subformulas φ) : ψ ∈ subformulas (.mod i l) := by
  simp only [subformulas, List.mem_cons]
  exact Or.inr (mem_subformulasList_of_mem hφ ψ hψ)

end FlattenedFormulas

end Papers.arxiv_2301_10617
