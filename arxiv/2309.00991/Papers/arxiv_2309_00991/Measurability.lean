module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.DefinableCounting
public import Papers.arxiv_2309_00991.AsymptoticClasses

import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_00991.AcyclicGraphs

/-!
# Measurability of the Everywhere Infinite Forest (`arXiv:2309.00991v1`, Section 5)

Formalization of multidimensional exactness and polynomial measurability in Section 5 of
Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite
forest"*, *Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
verified under standard Lean axioms (the asymptotic-classes dichotomy appears in
`AsymptoticClasses.lean`):

* **Defs 5.1–5.4, crossing counterexample, Fact 5.5 (`L1164–1187`)**:
  `isExactClassForAt_nat_iff_exists_partition`, `IsAltExactClassForAt`,
  `IsAltMultidimensionalExactClass`, `isExactClassForAt_of_isAltExactClassForAt`,
  `isMultidimensionalExactClass_of_isAltMultidimensionalExactClass`,
  `counterexample_def_5_4_and_thm_5_6_crossing`, `projection_lemma_wolf`,
  `projection_lemma_wolf_poly`.
* **Thms 5.6–5.7, Cor. 5.8, Rem. 5.10 (`L1189–1238`)**: `TinftyMAC_all_k`,
  `isExactClassForAt_of_TinftyMAC_all_k`, `TinftyMAC_all_k_dist`, `TinftyMAC_eventually_iff`,
  `polynomialMEC`, `Tinfty_measurable_n_variables`, `nonstdCardGraph_eq_evalNonstdPoly`,
  `highGirth_regular_family_models_and_pec`, `exists_highGirth_polynomialExactClass_witness`.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §5 (`L1162–1238`).

## Formalization notes

* **Definition 5.4 and Theorem 5.6 (`L1174–1193`)**: the literal all-$k$ `iff` formulation fails
  when distinct polynomials in $E_\varphi$ cross at small $k$ (`crossingCounterexampleFormula` in
  `counterexample_def_5_4_and_thm_5_6_crossing`); the implicational partition holds for all $k$
  (`TinftyMAC_all_k`) and the biconditional holds cofinitely (`TinftyMAC_eventually_iff`) and in
  every non-principal ultraproduct (`Tinfty_measurable_n_variables`).
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter


/-! ## Section 2: Multidimensional Exact Classes, Crossing Refutation, and Fact 5.5 -/

section ExactClassesAndCrossing

/-- Direct `K = ℕ` specialization bridging Wolf's Definition 5.3 (`IsDefinableClassPartition`)
to `FirstOrder.Language.IsExactClassForAt`. -/
theorem isExactClassForAt_nat_iff_exists_partition {I : Type*} (L : Language) (M : I → Type*)
    [∀ i, L.Structure (M i)] (R : Set (I → ℕ)) (n m : ℕ) :
    IsExactClassForAt L M R n m ↔ ∀ φ : L.Formula (Fin n ⊕ Fin m),
      ∃ Φ : Finset (Set (ClassParamSet M m)), IsDefinableClassPartition L M Φ ∧
        ∃ f : Set (ClassParamSet M m) → I → ℕ, (∀ π ∈ Φ, f π ∈ R) ∧
          ∀ π ∈ Φ, ∀ (i : I) (a : Fin m → M i),
            (⟨i, a⟩ : ClassParamSet M m) ∈ π → fiberCard (M := M i) φ a = f π i := by
  simpa using isExactClassForAt_iff_exists_partition L M R n m

/-- Literal alternative exact-class condition from Definition 5.4 (`main.tex` `L1174–1178`) at
arity `(n, m)`: a single finite family `{ψ_j}` partitions each `M_i^m` and satisfies the
two-way equivalence `|φ(M_i, a)| = h_j(M_i) ↔ M_i ⊨ ψ_j(a)` simultaneously across all `i : I`. -/
def IsAltExactClassForAt {I : Type*} (L : Language) (M : I → Type*) [∀ i, L.Structure (M i)]
    {K : Type*} [Semiring K] (R : Set (I → K)) (n m : ℕ) : Prop :=
  ∀ φ : L.Formula (Fin n ⊕ Fin m),
    ∃ (k : ℕ) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m)),
      (∀ j, h j ∈ R) ∧ (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
      (∀ (i : I) (a : Fin m → M i) (j : Fin k),
        (fiberCard (M := M i) φ a : K) = h j i ↔ (ψ j).Realize a)

/-- Definitional unfolding of `IsAltExactClassForAt`. -/
theorem isAltExactClassForAt_def {I : Type*} (L : Language) (M : I → Type*)
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] (R : Set (I → K)) (n m : ℕ) :
    IsAltExactClassForAt L M R n m = (∀ φ : L.Formula (Fin n ⊕ Fin m),
      ∃ (k : ℕ) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m)),
        (∀ j, h j ∈ R) ∧ (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
        (∀ (i : I) (a : Fin m → M i) (j : Fin k),
          (fiberCard (M := M i) φ a : K) = h j i ↔ (ψ j).Realize a)) := by rfl

/-- Propositional unfolding of `IsAltExactClassForAt`. -/
theorem isAltExactClassForAt_iff {I : Type*} {L : Language} {M : I → Type*}
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] {R : Set (I → K)} {n m : ℕ} :
    IsAltExactClassForAt L M R n m ↔ ∀ φ : L.Formula (Fin n ⊕ Fin m),
      ∃ (k : ℕ) (h : Fin k → I → K) (ψ : Fin k → L.Formula (Fin m)),
        (∀ j, h j ∈ R) ∧ (∀ (i : I) (a : Fin m → M i), ∃! j, (ψ j).Realize a) ∧
        (∀ (i : I) (a : Fin m → M i) (j : Fin k),
          (fiberCard (M := M i) φ a : K) = h j i ↔ (ψ j).Realize a) := by exact Iff.rfl

/-- Literal alternative multidimensional exactness from Definition 5.4 (`main.tex` `L1174–1178`)
across all arities `(n, m)`. -/
def IsAltMultidimensionalExactClass {I : Type*} (L : Language) (M : I → Type*)
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] (R : Set (I → K)) : Prop :=
  ∀ n m : ℕ, IsAltExactClassForAt L M R n m

/-- Definitional unfolding of `IsAltMultidimensionalExactClass`. -/
theorem isAltMultidimensionalExactClass_def {I : Type*} (L : Language) (M : I → Type*)
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] (R : Set (I → K)) :
    IsAltMultidimensionalExactClass L M R =
      (∀ n m : ℕ, IsAltExactClassForAt L M R n m) := by rfl

/-- Propositional unfolding of `IsAltMultidimensionalExactClass`. -/
theorem isAltMultidimensionalExactClass_iff {I : Type*} {L : Language} {M : I → Type*}
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] {R : Set (I → K)} :
    IsAltMultidimensionalExactClass L M R ↔ ∀ n m : ℕ, IsAltExactClassForAt L M R n m := by
  exact Iff.rfl

/-- Definition 5.4 implies Definition 5.3 at each arity `(n, m)`. -/
theorem isExactClassForAt_of_isAltExactClassForAt {I : Type*} {L : Language} {M : I → Type*}
    [∀ i, L.Structure (M i)] {K : Type*} [Semiring K] {R : Set (I → K)}
    {n m : ℕ} (h : IsAltExactClassForAt L M R n m) : IsExactClassForAt L M R n m := fun φ ↦
  let ⟨k, hfun, ψ, hmem, hpart, hiff⟩ := h φ
  ⟨k, hfun, ψ, hmem, hpart, fun i a j hj ↦ (hiff i a j).mpr hj⟩

/-- Definition 5.4 implies Definition 5.3 across all arities `(n, m)`. -/
theorem isMultidimensionalExactClass_of_isAltMultidimensionalExactClass {I : Type*}
    {L : Language} {M : I → Type*} [∀ i, L.Structure (M i)] {K : Type*} [Semiring K]
    {R : Set (I → K)} (h : IsAltMultidimensionalExactClass L M R) :
    IsMultidimensionalExactClass L M R :=
  fun n m ↦ isExactClassForAt_of_isAltExactClassForAt (h n m)

/-- The `1`-object-variable formula `(y₁ = y₂ ∧ x R y₁) ∨ (y₁ ≠ y₂ ∧ (x = y₁ ∨ x = y₂))`
in `Language.graph` witnessing the crossing counterexample in Definition 5.4 and Theorem 5.6. -/
noncomputable def crossingCounterexampleFormula : Language.graph.Formula (Fin 1 ⊕ Fin 2) :=
  (Term.equal (.var (.inr 0)) (.var (.inr 1)) ⊓
    Relations.formula₂ adj (.var (.inl 0)) (.var (.inr 0))) ⊔
  (∼(Term.equal (.var (.inr 0)) (.var (.inr 1))) ⊓
    (Term.equal (.var (.inl 0)) (.var (.inr 0)) ⊔
      Term.equal (.var (.inl 0)) (.var (.inr 1))))

/-- Definitional unfolding of `crossingCounterexampleFormula`. -/
theorem crossingCounterexampleFormula_def :
    crossingCounterexampleFormula =
      (Term.equal (.var (.inr 0)) (.var (.inr 1)) ⊓
        Relations.formula₂ adj (.var (.inl 0)) (.var (.inr 0))) ⊔
      (∼(Term.equal (.var (.inr 0)) (.var (.inr 1))) ⊓
        (Term.equal (.var (.inl 0)) (.var (.inr 0)) ⊔
          Term.equal (.var (.inl 0)) (.var (.inr 1)))) := by rfl

/-- Realization of `crossingCounterexampleFormula` in `G.structure`. -/
@[simp]
theorem realize_crossingCounterexampleFormula {W : Type*} (G : SimpleGraph W)
    (x : Fin 1 → W) (a : Fin 2 → W) :
    @Formula.Realize Language.graph W G.structure (Fin 1 ⊕ Fin 2)
      crossingCounterexampleFormula (Sum.elim x a) ↔
      (a 0 = a 1 ∧ G.Adj (x 0) (a 0)) ∨ (a 0 ≠ a 1 ∧ (x 0 = a 0 ∨ x 0 = a 1)) := by
  let _ : Language.graph.Structure W := G.structure
  simp only [crossingCounterexampleFormula, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_not, Formula.realize_equal, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rfl

private lemma fiberCard_crossingCounterexample {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u v : W) :
    @fiberCard Language.graph W G.structure 1 2 crossingCounterexampleFormula ![u, v] =
      if u = v then d else 2 := by
  let _ : Language.graph.Structure W := G.structure
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, fiberCard_def, ← hreg u,
      ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x 0, ((realize_crossingCounterexampleFormula G x ![u, u]).mp
          hx).elim (fun ⟨_, ha⟩ ↦ (G.mem_neighborSet u _).mpr ha.symm)
          (fun ⟨hn, _⟩ ↦ False.elim (hn rfl))⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨![z], (realize_crossingCounterexampleFormula G ![z] ![u, u]).mpr
          (Or.inl ⟨rfl, ((G.mem_neighborSet u z).mp hz).symm⟩)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun _ ↦ rfl }
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, fiberCard_def]
    refine (Nat.card_congr
      { toFun := fun ⟨x, _⟩ ↦ (if x 0 = u then 0 else 1 : Fin 2)
        invFun := fun i : Fin 2 ↦ if i = 0 then ⟨![u], (realize_crossingCounterexampleFormula G
          ![u] ![u, v]).mpr (Or.inr ⟨huv, Or.inl rfl⟩)⟩ else ⟨![v],
          (realize_crossingCounterexampleFormula G ![v] ![u, v]).mpr (Or.inr ⟨huv, Or.inr rfl⟩)⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          rcases (realize_crossingCounterexampleFormula G x ![u, v]).mp hx with
            ⟨he, _⟩ | ⟨_, rfl | rfl⟩
          · exact False.elim (huv he)
          · simp
          · simp [Ne.symm huv])
        right_inv := fun i : Fin 2 ↦ by fin_cases i <;> simp [Ne.symm huv] }).trans (Nat.card_fin 2)

private lemma all_k_partition_of_eventually_partition {L : Language.{0, 0}} {V : ℕ → Type*}
    [∀ k, Fintype (V k)] [∀ k, L.Structure (V k)]
    {H : ∀ k, SimpleGraph (V k)} {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m))
    (hpart : ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → L.Formula (Fin m))
      (D₀ G₀ : ℕ), ∀ (k : ℕ), D₀ ≤ d k → (G₀ : ℕ∞) ≤ (H k).egirth →
        (∀ a : Fin m → V k, ∃! i : Fin r, (ψ i).Realize a) ∧
        (∀ (a : Fin m → V k) (i : Fin r), (ψ i).Realize a →
          (fiberCard (M := V k) φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i))) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → L.Formula (Fin m)),
      (∀ (k : ℕ) (a : Fin m → V k), ∃! i : Fin r, (ψ i).Realize a) ∧
      (∀ (k : ℕ) (a : Fin m → V k) (i : Fin r), (ψ i).Realize a →
        (fiberCard (M := V k) φ a : ℤ) =
          MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i)) := by
  classical
  obtain ⟨r, p, ψ, D₀, G₀, hpart⟩ := hpart
  obtain ⟨k₁, hk₁⟩ := hd_unb D₀; obtain ⟨k₂, hk₂⟩ := hg_unb G₀
  let N := max k₁ k₂; let C := (Finset.range N).sup fun k ↦ Fintype.card (V k)
  let e : Fin (C + 1 + r) ≃ Fin (C + 1) ⊕ Fin r := finSumFinEquiv.symm
  let p' : Fin (C + 1 + r) → MvPolynomial (Fin 2) ℤ := fun s ↦ match e s with
    | .inl j => MvPolynomial.C (j.1 : ℤ) | .inr i => p i
  let ψ' : Fin (C + 1 + r) → L.Formula (Fin m) := fun s ↦ match e s with
    | .inl j => ((atLeastCardSentence L (C + 1)).relabel Empty.elim).not ⊓ cardExactFormula φ j.1
    | .inr i => (atLeastCardSentence L (C + 1)).relabel Empty.elim ⊓ ψ i
  have hreal_atLeast : ∀ (k : ℕ) (a : Fin m → V k),
      ((atLeastCardSentence L (C + 1)).relabel Empty.elim).Realize a ↔
        C + 1 ≤ Fintype.card (V k) := fun k a ↦ by
    rw [Formula.realize_relabel,
      show a ∘ Empty.elim = (default : Empty → V k) from funext fun x ↦ x.elim]
    change V k ⊨ atLeastCardSentence L (C + 1) ↔ _
    rw [realize_atLeastCardSentence_iff_of_finite, Nat.card_eq_fintype_card]
  have hN_good : ∀ k, C + 1 ≤ Fintype.card (V k) → D₀ ≤ d k ∧ (G₀ : ℕ∞) ≤ (H k).egirth :=
    fun k hkC ↦ by
      have hkN : N ≤ k := by
        by_contra hlt
        have hleC : Fintype.card (V k) ≤ C := Finset.le_sup (f := fun i ↦ Fintype.card (V i))
          (Finset.mem_range.mpr (Nat.not_le.mp hlt))
        omega
      exact ⟨hk₁.trans (hd_mono (le_trans (le_max_left k₁ k₂) hkN)),
        (Nat.cast_le.mpr (hk₂.trans (hg_mono (le_trans (le_max_right k₁ k₂) hkN)))).trans
          (hgirth k)⟩
  refine ⟨C + 1 + r, p', ψ', fun k a ↦ ?_, fun k a s hs ↦ ?_⟩
  · by_cases hkC : C + 1 ≤ Fintype.card (V k)
    · obtain ⟨hd_k, hg_k⟩ := hN_good k hkC
      obtain ⟨i₀, hi₀, hi₀_u⟩ := (hpart k hd_k hg_k).1 a
      refine ⟨e.symm (.inr i₀), by simp [ψ', e.apply_symm_apply, hreal_atLeast, hkC, hi₀],
        fun s hs ↦ e.injective (by
          rw [e.apply_symm_apply]; cases hes : e s with
          | inl j => simp [ψ', hes, hreal_atLeast, hkC] at hs
          | inr i => simp only [ψ', hes, Formula.realize_inf] at hs
                     exact congrArg Sum.inr (hi₀_u i hs.2))⟩
    · have hfc_le : fiberCard (M := V k) φ a ≤ C := by
        have h1 := fiberCard_le_card_fun (M := V k) φ a
        rw [Nat.card_eq_fintype_card, pow_one] at h1; omega
      refine ⟨e.symm (.inl ⟨fiberCard (M := V k) φ a, by omega⟩), by
        simp [ψ', e.apply_symm_apply, hreal_atLeast, hkC, realize_cardExactFormula_iff_of_finite],
        fun s hs ↦ e.injective (by
          rw [e.apply_symm_apply]; cases hes : e s with
          | inl j =>
            simp only [ψ', hes, Formula.realize_inf, realize_cardExactFormula_iff_of_finite] at hs
            exact congrArg Sum.inl (Fin.ext hs.2.symm)
          | inr i => simp [ψ', hes, hreal_atLeast, hkC] at hs)⟩
  · cases hes : e s with
    | inl j =>
      simp only [ψ', hes, Formula.realize_inf, realize_cardExactFormula_iff_of_finite] at hs
      simp [p', hes, hs.2]
    | inr i =>
      simp only [ψ', hes, Formula.realize_inf, hreal_atLeast] at hs
      obtain ⟨hd_k, hg_k⟩ := hN_good k hs.1
      simp only [p', hes]; exact (hpart k hd_k hg_k).2 a i hs.2

/-- **Crossing counterexample to Definition 5.4 and the literal `iff` form of Theorem 5.6**:
For `d k = k + 2` and `g k = k + 1`, the high-girth regular family `(V, H)` from
`exists_family_regular_high_girth` satisfies `IsExactClassForAt ... 1 2` (Definition 5.3), yet
fails `IsAltExactClassForAt ... 1 2` (Definition 5.4) and admits no finite polynomial-formula
family satisfying the two-way `iff` of Theorem 5.6 across all `k : ℕ` for
`crossingCounterexampleFormula` because `X 1` (`d(k) = k + 2`) and `C 2` (`2`) cross at `k = 0`. -/
theorem counterexample_def_5_4_and_thm_5_6_crossing :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj),
      let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
      (∀ k, (H k).IsRegularOfDegree (k + 2)) ∧
      (∀ k : ℕ, ((3 * (k + 1) : ℕ) : ℕ∞) ≤ (H k).egirth) ∧
      IsExactClassForAt Language.graph V
        (twoVarPolySet (fun k ↦ (Fintype.card (V k) : ℤ)) (fun k ↦ ((k + 2 : ℕ) : ℤ))) 1 2 ∧
      ¬ IsAltExactClassForAt Language.graph V
        (twoVarPolySet (fun k ↦ (Fintype.card (V k) : ℤ)) (fun k ↦ ((k + 2 : ℕ) : ℤ))) 1 2 ∧
      ¬ ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
          (ψ : Fin r → Language.graph.Formula (Fin 2)),
          (∀ (k : ℕ) (a : Fin 2 → V k), ∃! i : Fin r, (ψ i).Realize a) ∧
          (∀ (k : ℕ) (a : Fin 2 → V k) (i : Fin r),
            (ψ i).Realize a ↔
              (fiberCard (M := V k) crossingCounterexampleFormula a : ℤ) =
                MvPolynomial.eval ![(Fintype.card (V k) : ℤ), ((k + 2 : ℕ) : ℤ)] (p i)) := by
  classical
  obtain ⟨V, instFin, instNe, H, instDec, _, _, hreg, hg, _, _⟩ :=
    exists_family_regular_high_girth (fun k ↦ k + 2) (fun k ↦ k + 1)
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hno_iff : ¬ ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin 2)),
      (∀ (k : ℕ) (a : Fin 2 → V k), ∃! i : Fin r, (ψ i).Realize a) ∧
      (∀ (k : ℕ) (a : Fin 2 → V k) (i : Fin r),
        (ψ i).Realize a ↔
          (fiberCard (M := V k) crossingCounterexampleFormula a : ℤ) =
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), ((k + 2 : ℕ) : ℤ)] (p i)) := by
    rintro ⟨r, p, ψ, hpart, hiff⟩
    let U : Ultrafilter ℕ := hyperfilter ℕ
    have hU : (U : Filter ℕ) ≤ Filter.cofinite := hyperfilter_le_cofinite
    have hF : IsForestUltraproduct H (fun k ↦ k + 2) U :=
      isForestUltraproduct_of_monotone_unbounded H (fun _ _ h ↦ Nat.add_le_add_right h 2)
        (fun _ _ h ↦ Nat.add_le_add_right h 1) (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩)
        hU hreg fun k ↦ le_trans (by exact_mod_cast (by omega : k + 1 ≤ 3 * (k + 1))) (hg k)
    have hinf : Infinite ((U : Filter ℕ).Product V) := hF.infinite
    let a_rep : ∀ k, V k := fun k ↦ Classical.arbitrary (V k)
    let aU : (U : Filter ℕ).Product V := (a_rep : (U : Filter ℕ).Product V)
    have hpart_U : ∀ b : Fin 2 → (U : Filter ℕ).Product V, ∃! i : Fin r, (ψ i).Realize b :=
      (ultraproduct_realize_partitionSentence_iff U ψ).mpr (Filter.Eventually.of_forall (hpart ·))
    obtain ⟨i₁, hi₁, -⟩ := hpart_U ![aU, aU]
    have htu1 : (![aU, aU] : Fin 2 → (U : Filter ℕ).Product V) =
        fun s ↦ ((![a_rep, a_rep] s : ∀ k, V k) : (U : Filter ℕ).Product V) := by
      ext s; fin_cases s <;> rfl
    have hp₁ : p i₁ = MvPolynomial.X 1 := by
      refine evalNonstdPoly_injective hF ?_
      rw [evalNonstdPoly_eq_germ, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
      refine ((Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ i₁) ![a_rep, a_rep]).mp
        (htu1 ▸ hi₁)).mono fun k hk ↦ ?_
      rw [show (fun s : Fin 2 ↦ ![a_rep, a_rep] s k) = ![a_rep k, a_rep k] by
        ext s; fin_cases s <;> rfl] at hk
      have hval := (hiff k ![a_rep k, a_rep k] i₁).mp hk
      rw [fiberCard_crossingCounterexample (H k) (hreg k),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hval
      simpa using hval.symm
    let uU : (U : Filter ℕ).Product V := Classical.arbitrary _
    obtain ⟨vU, hvU⟩ := exists_ne uU; obtain ⟨i₂, hi₂, -⟩ := hpart_U ![uU, vU]
    let u_rep : ∀ k, V k := Quotient.out uU; let v_rep : ∀ k, V k := Quotient.out vU
    have huv_ne : ∀ᶠ k in (U : Filter ℕ), u_rep k ≠ v_rep k :=
      Ultrafilter.eventually_not.mpr fun heq ↦
        hvU.symm ((Quotient.out_eq uU).symm.trans ((Quotient.sound heq).trans (Quotient.out_eq vU)))
    have htu2 : (![uU, vU] : Fin 2 → (U : Filter ℕ).Product V) =
        fun s ↦ ((![u_rep, v_rep] s : ∀ k, V k) : (U : Filter ℕ).Product V) := by
      ext s; fin_cases s; exacts [(Quotient.out_eq uU).symm, (Quotient.out_eq vU).symm]
    have hp₂ : p i₂ = MvPolynomial.C 2 := by
      refine evalNonstdPoly_injective hF ?_
      rw [evalNonstdPoly_eq_germ, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
      refine (((Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ i₂) ![u_rep, v_rep]).mp
        (htu2 ▸ hi₂)).and huv_ne).mono fun k ⟨hk, hne⟩ ↦ ?_
      rw [show (fun s : Fin 2 ↦ ![u_rep, v_rep] s k) = ![u_rep k, v_rep k] by
        ext s; fin_cases s <;> rfl] at hk
      have hval := (hiff k ![u_rep k, v_rep k] i₂).mp hk
      rw [fiberCard_crossingCounterexample (H k) (hreg k),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hval
      simpa using hval.symm
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ by
      have hev := congrArg (MvPolynomial.eval ![0, (0 : ℤ)])
        (hp₁.symm.trans ((congrArg p heq).trans hp₂))
      simp at hev
    let x₀ : V 0 := Classical.arbitrary (V 0)
    have h1_0 : (ψ i₁).Realize ![x₀, x₀] := (hiff 0 ![x₀, x₀] i₁).mpr (by
      rw [fiberCard_crossingCounterexample (H 0) (hreg 0),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hp₁]; simp)
    have h2_0 : (ψ i₂).Realize ![x₀, x₀] := (hiff 0 ![x₀, x₀] i₂).mpr (by
      rw [fiberCard_crossingCounterexample (H 0) (hreg 0),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hp₂]; simp)
    exact hi_ne ((hpart 0 ![x₀, x₀]).unique h1_0 h2_0)
  have hexact : IsExactClassForAt Language.graph V
      (twoVarPolySet (fun k ↦ (Fintype.card (V k) : ℤ)) (fun k ↦ ((k + 2 : ℕ) : ℤ))) 1 2 := by
    intro φ
    obtain ⟨r₀, p₀, ψ₀, D₀, G₀, _, hp₀⟩ := exists_uniform_counting_partition_graph φ
    obtain ⟨r, p, ψ, hpart, hval⟩ := all_k_partition_of_eventually_partition
      (fun _ _ h ↦ Nat.add_le_add_right h 2) (fun _ _ h ↦ Nat.add_le_add_right h 1)
      (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩)
      (fun k ↦ le_trans (by exact_mod_cast (by omega : k + 1 ≤ 3 * (k + 1))) (hg k)) φ
      ⟨r₀, p₀, ψ₀, D₀, G₀, fun k hd hg' ↦ hp₀ (V k) (H k) (hreg k) hd hg'⟩
    exact ⟨r, fun j k ↦ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), ((k + 2 : ℕ) : ℤ)] (p j),
      ψ, fun j ↦ ⟨p j, rfl⟩, hpart, hval⟩
  refine ⟨V, instFin, instNe, H, instDec, hreg, hg, hexact, fun halt ↦ hno_iff ?_, hno_iff⟩
  obtain ⟨r, hfun, ψ, hmem, hpart, hiff⟩ := halt crossingCounterexampleFormula
  choose p hp using hmem
  exact ⟨r, p, ψ, hpart, fun k a i ↦ (hiff k a i).symm.trans (by rw [hp i])⟩

/-- **Fact 5.5 (Wolf's Projection Lemma, Lemma 2.3.1 in [Wolf-MEC])**: over finite structures,
`1`-object-variable exactness for `R` implies multidimensional exactness across all `(n, m)` with
counting functions in `Subsemiring.closure R`. -/
theorem projection_lemma_wolf {I : Type*} {L : Language} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Finite (M i)] {K : Type*} [Semiring K] {R : Set (I → K)}
    (h1 : ∀ m : ℕ, IsExactClassForAt L M R 1 m) :
    IsMultidimensionalExactClass L M (Subsemiring.closure R : Set (I → K)) :=
  isMultidimensionalExactClass_of_oneVar h1

/-- Polynomial specialization of Wolf's Projection Lemma (`Fact 5.5`): `1`-variable polynomial
exactness yields `IsPolynomialExactClass` in all object/parameter arities. -/
theorem projection_lemma_wolf_poly {I : Type*} {L : Language} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Finite (M i)] {K : Type*} [CommRing K] {d : ℕ}
    {F : I → Fin d → K} (h1 : ∀ m : ℕ, IsExactClassForAt L M (polyEvalSet F) 1 m) :
    IsPolynomialExactClass L M K F :=
  isPolynomialExactClass_of_oneVar h1

end ExactClassesAndCrossing

/-! ## Section 3: Theorems 5.6, 5.7, Corollary 5.8, and High-Girth Regular Remark -/

section PolynomialMeasurability

/-- **Theorem 5.6 (`\label{TinftyMAC}`, all-$k$ implicational form)**: for any monotone unbounded
`d, g : ℕ → ℕ` and collection `{H_k}` of finite `d(k)`-regular graphs with `(g k : ℕ∞) ≤ egirth`,
every `1`-variable `Language.graph`-formula `φ` admits a finite definable parameter partition
holding on every `H_k` (`k : ℕ`) determining `|φ(H_k, a)| = p_i(|H_k|, d(k))`. -/
theorem TinftyMAC_all_k {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)),
      (∀ (k : ℕ) (a : Fin m → V k), ∃! i : Fin r,
        @Formula.Realize Language.graph (V k) (H k).structure (Fin m) (ψ i) a) ∧
      (∀ (k : ℕ) (a : Fin m → V k) (i : Fin r),
        @Formula.Realize Language.graph (V k) (H k).structure (Fin m) (ψ i) a →
          (@fiberCard Language.graph (V k) (H k).structure 1 m φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i)) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨r, p, ψ, D₀, G₀, _, hp⟩ := exists_uniform_counting_partition_graph φ
  exact all_k_partition_of_eventually_partition hd_mono hg_mono hd_unb hg_unb hgirth φ
    ⟨r, p, ψ, D₀, G₀, fun k hd hg' ↦ hp (V k) (H k) (hreg k) hd hg'⟩

/-- `IsExactClassForAt` form of Theorem 5.6 at `1` object variable for all `m : ℕ`. -/
theorem isExactClassForAt_of_TinftyMAC_all_k {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d g : ℕ → ℕ} (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) (m : ℕ) :
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    IsExactClassForAt Language.graph V
      (twoVarPolySet (fun k ↦ (Fintype.card (V k) : ℤ)) (fun k ↦ (d k : ℤ))) 1 m := by
  intro _ φ
  obtain ⟨r, p, ψ, hpart, hval⟩ := TinftyMAC_all_k hd_mono hg_mono hd_unb hg_unb hreg hgirth φ
  exact ⟨r, fun j k ↦ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p j), ψ,
    fun j ↦ ⟨p j, rfl⟩, hpart, hval⟩

/-- **`distLang` counterpart of Theorem 5.6**: every `1`-variable `distLang`-formula `φ` admits
an all-`k` definable parameter partition in `distStructure (H k)` with
`|φ(H_k, a)| = p_i(|H_k|, d(k))`. -/
theorem TinftyMAC_all_k_dist {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → distLang.Formula (Fin m)),
      (∀ (k : ℕ) (a : Fin m → V k), ∃! i : Fin r,
        @Formula.Realize distLang (V k) (distStructure (H k)) (Fin m) (ψ i) a) ∧
      (∀ (k : ℕ) (a : Fin m → V k) (i : Fin r),
        @Formula.Realize distLang (V k) (distStructure (H k)) (Fin m) (ψ i) a →
          (@fiberCard distLang (V k) (distStructure (H k)) 1 m φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i)) := by
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨r, p, ψ, D₀, G₀, _, hp⟩ := exists_uniform_counting_partition_distLang φ
  exact all_k_partition_of_eventually_partition hd_mono hg_mono hd_unb hg_unb hgirth φ
    ⟨r, p, ψ, D₀, G₀, fun k hd hg' ↦ hp (V k) (H k) (hreg k) hd hg'⟩

/-- **Theorem 5.6 (cofinite biconditional repair)**: for every `1`-variable
`Language.graph`-formula `φ`, there exist `r`, injective `p : Fin r → MvPolynomial (Fin 2) ℤ`,
`ψ : Fin r → Language.graph.Formula (Fin m)`, and a threshold `N : ℕ` such that for all `k ≥ N`,
`{ψ_i}` partitions `(V k)^m` and
`H_k ⊨ ψ_i(a) ↔ |φ(H_k, a)| = p_i(|H_k|, d(k))`. -/
theorem TinftyMAC_eventually_iff {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)) (N : ℕ),
      Function.Injective p ∧
      ∀ k ≥ N,
        (∀ a : Fin m → V k, ∃! i : Fin r,
          @Formula.Realize Language.graph (V k) (H k).structure (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → V k) (i : Fin r),
          @Formula.Realize Language.graph (V k) (H k).structure (Fin m) (ψ i) a ↔
            (@fiberCard Language.graph (V k) (H k).structure 1 m φ a : ℤ) =
              MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i)) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ := exists_uniform_counting_partition_graph φ
  obtain ⟨k₁, hk₁⟩ := hd_unb D₀; obtain ⟨k₂, hk₂⟩ := hg_unb G₀
  have hpoly_ne : ∀ q : MvPolynomial (Fin 2) ℤ, q ≠ 0 → ∀ᶠ k in Filter.cofinite,
      MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q ≠ 0 := fun q hq ↦ by
    by_contra hc
    have hinf : ({k : ℕ |
        MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q = 0}).Infinite := by
      simpa [Filter.mem_cofinite] using hc
    let F₀ := Filter.cofinite ⊓ Filter.principal
      {k : ℕ | MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q = 0}
    have hnb : F₀.NeBot := ⟨fun hbot ↦ by
      rw [← _root_.disjoint_iff, Filter.disjoint_cofinite_left] at hbot
      rcases hbot with ⟨_, ht, hfin⟩; exact hinf (hfin.subset ht)⟩
    let U := Ultrafilter.of F₀
    have hF : IsForestUltraproduct H d U := isForestUltraproduct_of_monotone_unbounded H
      hd_mono hg_mono hd_unb hg_unb ((Ultrafilter.of_le _).trans inf_le_left) hreg hgirth
    have hev0 : evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q = 0 := by
      rw [evalNonstdPoly_eq_germ, show (0 : Filter.Germ (U : Filter ℕ) ℤ) =
        toFilterGerm (U : Filter ℕ) (fun _ ↦ 0) from rfl, toFilterGerm_eq_iff]
      exact (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    exact hq ((evalNonstdPoly_eq_zero_iff hF q).mp hev0)
  have hev_pair : ∀ᶠ k in Filter.cofinite, ∀ i j : Fin r, i ≠ j →
      MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p i) ≠
        MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (p j) := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
    · exact (hpoly_ne (p i - p j) (sub_ne_zero.mpr (hinj.ne hij))).mono
        fun k hk _ heq ↦ hk (by simpa [sub_eq_zero] using heq)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Nat.cofinite_eq_atTop ▸ hev_pair)
  refine ⟨r, p, ψ, max (max k₁ k₂) N₀, hinj, fun k hk ↦ ?_⟩
  have hdk : D₀ ≤ d k := hk₁.trans (hd_mono (by omega))
  have hgk : (G₀ : ℕ∞) ≤ (H k).egirth :=
    (Nat.cast_le.mpr (hk₂.trans (hg_mono (by omega)))).trans (hgirth k)
  obtain ⟨hp1, hp2⟩ := hpart (V k) (H k) (hreg k) hdk hgk
  refine ⟨hp1, fun a i ↦ ⟨hp2 a i, fun heq ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀, -⟩ := hp1 a
  by_cases hij : i = i₀
  · exact hij ▸ hi₀
  · exact False.elim (hN₀ k (by omega) i₀ i (Ne.symm hij) ((hp2 a i₀ hi₀).symm.trans heq))

/-- **Theorem 5.7**: any family `{H_k}` of finite `d(k)`-regular graphs
of girth at least `g(k)` with monotone unbounded `d, g : ℕ → ℕ` is a polynomial exact class over `ℤ`
with invariants `( |H_k|, d(k) )` across all object and parameter arities `(n, m)`. -/
theorem polynomialMEC {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) :
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    IsPolynomialExactClass Language.graph V ℤ (fun k ↦ ![(Fintype.card (V k) : ℤ), (d k : ℤ)]) := by
  intro _
  exact projection_lemma_wolf_poly fun m ↦
    isExactClassForAt_of_TinftyMAC_all_k hd_mono hg_mono hd_unb hg_unb hreg hgirth m

/-- **Corollary 5.8**: in any non-principal ultraproduct
`M = ∏_U H_k` of `{H_k}` as in Theorem 5.7, for every `n, m : ℕ` and every `Language.graph`-formula
`φ(x̄, ȳ)` in `n` object variables and `m` parameter variables, there exist finitely many pairwise
distinct polynomials `p_1, ..., p_r ∈ ℤ[t_1, t_2]` and parameter formulas `ψ_1(ȳ), ..., ψ_r(ȳ)`
partitioning `M^m` such that `M ⊨ ψ_i(a) ↔ |φ(M^n, a)| = p_i(α, β)`. -/
theorem Tinfty_measurable_n_variables {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d g : ℕ → ℕ}
    (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)),
      Function.Injective p ∧
      (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
        @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure (Fin m) (ψ i) a) ∧
      (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
        @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure (Fin m) (ψ i) a ↔
          nonstdCardGraph H U φ a =
            evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  classical
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨r₀, p₀, ψ₀, hpart₀, hval₀⟩ :=
    (isPolynomialExactClass_iff Language.graph V ℤ _).mp
      (polynomialMEC hd_mono hg_mono hd_unb hg_unb hreg hgirth) n m φ
  let P : Finset (MvPolynomial (Fin 2) ℤ) := Finset.univ.image p₀
  let p : Fin P.card → MvPolynomial (Fin 2) ℤ := fun i ↦ (P.equivFin.symm i).1
  let ψ : Fin P.card → Language.graph.Formula (Fin m) := fun i ↦
    Formula.iSup fun j : {j : Fin r₀ // p₀ j = p i} ↦ ψ₀ j.1
  have hinj : Function.Injective p := Subtype.coe_injective.comp P.equivFin.symm.injective
  have hpart_k : ∀ (k : ℕ) (a : Fin m → V k), ∃! i : Fin P.card, (ψ i).Realize a := fun k a ↦ by
    obtain ⟨j₀, hj₀, hj₀_u⟩ := hpart₀ k a
    let i₀ := P.equivFin ⟨p₀ j₀, Finset.mem_image_of_mem p₀ (Finset.mem_univ j₀)⟩
    have hpi₀ : p i₀ = p₀ j₀ := congrArg Subtype.val (P.equivFin.symm_apply_apply _)
    refine ⟨i₀, Formula.realize_iSup.mpr ⟨⟨j₀, hpi₀.symm⟩, hj₀⟩, fun i hi ↦ ?_⟩
    obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hi
    exact hinj (by rw [← hqj, hj₀_u j hj, hpi₀])
  have hF : IsForestUltraproduct H d U :=
    isForestUltraproduct_of_monotone_unbounded H hd_mono hg_mono hd_unb hg_unb hU hreg hgirth
  rw [structure_ultraproductGraph H U]
  have hpart_U : ∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin P.card, (ψ i).Realize a :=
    (ultraproduct_realize_partitionSentence_iff U ψ).mpr (Filter.Eventually.of_forall hpart_k)
  have hfwd : ∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin P.card), (ψ i).Realize a →
      nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i) := by
    intro a i hi
    let a_rep : Fin m → ∀ k, V k := fun s ↦ Quotient.out (a s)
    have ha_eq : a = fun s ↦ (a_rep s : (U : Filter ℕ).Product V) :=
      funext fun s ↦ (Quotient.out_eq (a s)).symm
    have hi' := (Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ i) a_rep).mp (ha_eq ▸ hi)
    rw [ha_eq, nonstdCardGraph_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
    exact hi'.mono fun k hk ↦ by
      obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hk; exact hqj ▸ hval₀ k _ j hj
  refine ⟨P.card, p, ψ, hinj, hpart_U, fun a i ↦ ⟨hfwd a i, fun hcard ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀, -⟩ := hpart_U a
  exact (hinj (evalNonstdPoly_injective hF (hcard.symm.trans (hfwd a i₀ hi₀)))) ▸ hi₀

/-- $n$-variable polynomial counting consequence of Corollary 5.8: for every `n, m : ℕ`,
`φ : Language.graph.Formula (Fin n ⊕ Fin m)`, and tuple `a : Fin m → M`, there exists a unique
polynomial `p ∈ ℤ[t_1, t_2]` with `nonstdCardGraph H U φ a = p(α, β)`. -/
theorem nonstdCardGraph_eq_evalNonstdPoly {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d g : ℕ → ℕ} (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m))
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨_, p, _, _, hpart, hiff⟩ :=
    Tinfty_measurable_n_variables hd_mono hg_mono hd_unb hg_unb hreg hgirth U hU φ
  obtain ⟨i, hi, -⟩ := hpart a; exact ⟨p i, (hiff a i).mp hi⟩

/-- **Remark 5.10**: every family `{H_k}` of `d(k)`-regular finite graphs with girth at least
`g(k)` (monotone unbounded `d, g : ℕ → ℕ`) simultaneously yields ultraproduct models of
`T_infty` along all non-principal ultrafilters and forms a polynomial exact class over `ℤ`. -/
theorem highGirth_regular_family_models_and_pec {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj]
    {d g : ℕ → ℕ} (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) :
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
      @Theory.Model Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure T_infty) ∧
    (let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure;
      IsPolynomialExactClass Language.graph V ℤ
        (fun k ↦ ![(Fintype.card (V k) : ℤ), (d k : ℤ)])) :=
  ⟨fun _ hU ↦ (isForestUltraproduct_of_monotone_unbounded H hd_mono hg_mono hd_unb hg_unb
      hU hreg hgirth).model_T_infty,
    polynomialMEC hd_mono hg_mono hd_unb hg_unb hreg hgirth⟩

/-- Unconditional concrete witness for Remark 5.10 constructed via
`exists_family_regular_high_girth (fun k ↦ k + 2) (fun k ↦ k + 2)`. -/
theorem exists_highGirth_polynomialExactClass_witness :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj),
      (∀ k, (H k).IsRegularOfDegree (k + 2)) ∧
      (∀ k : ℕ, ((3 * (k + 2) : ℕ) : ℕ∞) ≤ (H k).egirth) ∧
      (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
        @Theory.Model Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure T_infty) ∧
      (let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure;
        IsPolynomialExactClass Language.graph V ℤ
          (fun k ↦ ![(Fintype.card (V k) : ℤ), ((k + 2 : ℕ) : ℤ)])) := by
  obtain ⟨V, instFin, instNe, H, instDec, _, _, hreg, hg, _, _⟩ :=
    exists_family_regular_high_girth (fun k ↦ k + 2) (fun k ↦ k + 2)
  have hg' : ∀ k, ((k + 2 : ℕ) : ℕ∞) ≤ (H k).egirth := fun k ↦
    le_trans (by exact_mod_cast (by omega : k + 2 ≤ 3 * (k + 2))) (hg k)
  obtain ⟨hmod, hpec⟩ := highGirth_regular_family_models_and_pec H
    (fun _ _ h ↦ Nat.add_le_add_right h 2) (fun _ _ h ↦ Nat.add_le_add_right h 2)
    (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩) hreg hg'
  exact ⟨V, instFin, instNe, H, instDec, hreg, hg, hmod, hpec⟩

end PolynomialMeasurability

end Papers.arxiv_2309_00991
