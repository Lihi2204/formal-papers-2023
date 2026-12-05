module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.SquareOneDegenerations
public import Papers.arxiv_2303_00862.SquareOneModels
public import Papers.arxiv_2303_00862.SquareOneVariety

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial Identities of `E_n` and `E^n`

Formalization of Section 6 of Calderón Martín, Fernández Ouaridi, and Kaygorodov,
*Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under standard Lean axioms.

## Main declarations

- **Bounded-weight identities**: `IsWeightLe`, `IsWeightLe_def`, `IsWeightLe_iff`,
  `IsWeightLe.zero`, `IsWeightLe.add`, `IsWeightLe.smul`, `IsWeightLe.of_magma`, `IsWeightLe.mono`,
  `IsWeightEq`, `IsWeightEq_def`, `IsWeightEq_iff`, `IsWeightEq.isWeightLe`
- **Degree reduction for `E_n`**: `mvPolynomial_eval_one_eq_zero_of_zero_on_support`,
  `satisfiesIdentity_eAlgStruct_of_le`, `satisfiesIdentity_eAlgStruct_of_weightLe`,
  `literal_L1901_no_index_map`
- **Degree-3/4 (`E^n`)**: `degreeFourId`, `degreeFourId_def`, `assocId`, `assocId_def`,
  `satisfiesIdentity_degreeFourId_iff`, `satisfiesIdentity_degreeFourId_of_mem_varietyEn`,
  `degreeFourCounterexampleStruct`, `degreeFourCounterexampleStruct_def`,
  `degreeFourCounterexampleStruct_apply`, `degreeFourCounterexampleStruct_comm`,
  `not_satisfiesIdentity_degreeFourId_counterexample`, `degreeFourId_nontrivial`,
  `no_nontrivial_deg_le_three_identity_varietyEn`, `satisfiesIdentity_assocId_iff`,
  `varietyEn_one_satisfies_assoc`, `not_satisfiesIdentity_assocId_counterexample`

## Source correspondence & errata

- `main.tex` (`arXiv:2303.00862v1`, lines 1894–1910):
  - Theorem (1894–1903): `satisfiesIdentity_eAlgStruct_of_le`,
    `satisfiesIdentity_eAlgStruct_of_weightLe`. The `k > n` sketch (1901–1902) cannot map `n`
    indices `≥ 2` into `{1, ..., n}` (`literal_L1901_no_index_map`); proved via boolean-support
    degree reduction (`totalDegree ≤ d / 2 ≤ n - 1`).
  - Proposition (1907–1910): `degreeFourId`, `satisfiesIdentity_degreeFourId_of_mem_varietyEn`,
    `degreeFourId_nontrivial`, `no_nontrivial_deg_le_three_identity_varietyEn` (`2 ≤ n`; `n = 1`
    is associative by `varietyEn_one_satisfies_assoc`). -/

public section

namespace Papers.arxiv_2303_00862

open AlgebraVariety

/-! ### 1. Bounded-weight non-associative polynomial identities -/

section WeightLe

variable {R X : Type*}

/-- Non-associative polynomials of leaf-weight at most `d`. -/
def IsWeightLe (R : Type*) [CommRing R] {X : Type*} (d : ℕ)
    (p : FreeNonUnitalNonAssocAlgebra R X) : Prop :=
  p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w ≤ d ∧
    q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w}

theorem IsWeightLe_def [CommRing R] (d : ℕ) (p : FreeNonUnitalNonAssocAlgebra R X) :
    IsWeightLe R d p ↔ p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w ≤ d ∧
      q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w} := Iff.rfl

@[simp, grind =] theorem IsWeightLe_iff [CommRing R] (d : ℕ)
    (p : FreeNonUnitalNonAssocAlgebra R X) :
    IsWeightLe R d p ↔ p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w ≤ d ∧
      q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w} := Iff.rfl

theorem IsWeightLe.zero [CommRing R] (d : ℕ) :
    IsWeightLe R d (0 : FreeNonUnitalNonAssocAlgebra R X) := Submodule.zero_mem _
theorem IsWeightLe.add [CommRing R] {d : ℕ} {p q : FreeNonUnitalNonAssocAlgebra R X}
    (hp : IsWeightLe R d p) (hq : IsWeightLe R d q) :
    IsWeightLe R d (p + q) := Submodule.add_mem _ hp hq
theorem IsWeightLe.smul [CommRing R] {d : ℕ} (r : R) {p : FreeNonUnitalNonAssocAlgebra R X}
    (hp : IsWeightLe R d p) : IsWeightLe R d (r • p) := Submodule.smul_mem _ r hp
theorem IsWeightLe.of_magma [CommRing R] {d : ℕ} {w : FreeMagma X} (hw : magmaWeight w ≤ d) :
    IsWeightLe R d (FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) :=
  Submodule.subset_span ⟨w, hw, rfl⟩
theorem IsWeightLe.mono [CommRing R] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {p : FreeNonUnitalNonAssocAlgebra R X} (hp : IsWeightLe R d₁ p) : IsWeightLe R d₂ p :=
  Submodule.span_mono (fun _ hq ↦ by rcases hq with ⟨w, hw, hq⟩; exact ⟨w, hw.trans hle, hq⟩) hp

/-- Homogeneous non-associative polynomials of exact leaf-weight `d`. -/
def IsWeightEq (R : Type*) [CommRing R] {X : Type*} (d : ℕ)
    (p : FreeNonUnitalNonAssocAlgebra R X) : Prop :=
  p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w = d ∧
    q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w}

theorem IsWeightEq_def [CommRing R] (d : ℕ) (p : FreeNonUnitalNonAssocAlgebra R X) :
    IsWeightEq R d p ↔ p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w = d ∧
      q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w} := Iff.rfl

@[simp, grind =] theorem IsWeightEq_iff [CommRing R] (d : ℕ)
    (p : FreeNonUnitalNonAssocAlgebra R X) :
    IsWeightEq R d p ↔ p ∈ Submodule.span R {q | ∃ w : FreeMagma X, magmaWeight w = d ∧
      q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w} := Iff.rfl

theorem IsWeightEq.isWeightLe [CommRing R] {d : ℕ} {p : FreeNonUnitalNonAssocAlgebra R X}
    (hp : IsWeightEq R d p) : IsWeightLe R d p :=
  Submodule.span_mono (fun _ hq ↦ by rcases hq with ⟨w, hw, hq⟩; exact ⟨w, hw.le, hq⟩) hp

private theorem magmaWeight_pos {α : Type*} (w : FreeMagma α) : 1 ≤ magmaWeight w := by
  induction w using FreeMagma.recOnMul with | ih1 _ => simp | ih2 _ _ _ _ => simp; omega

private theorem eq_of_magmaWeight_one {α : Type*} {w : FreeMagma α} (hw : magmaWeight w = 1) :
    ∃ a, w = FreeMagma.of a := by cases w with | of a => exact ⟨a, rfl⟩ | mul u v =>
  have := magmaWeight_pos u; have := magmaWeight_pos v; simp at hw; omega

private theorem eq_of_magmaWeight_two {α : Type*} {w : FreeMagma α} (hw : magmaWeight w = 2) :
    ∃ a b, w = FreeMagma.of a * FreeMagma.of b := by cases w with | of _ => simp at hw | mul u v =>
  have := magmaWeight_pos u; have := magmaWeight_pos v; simp at hw
  obtain ⟨a, rfl⟩ := eq_of_magmaWeight_one (w := u) (by omega)
  obtain ⟨b, rfl⟩ := eq_of_magmaWeight_one (w := v) (by omega); exact ⟨a, b, rfl⟩

private theorem eq_of_magmaWeight_three {α : Type*} {w : FreeMagma α} (hw : magmaWeight w = 3) :
    ∃ a b c, w = (FreeMagma.of a * FreeMagma.of b) * FreeMagma.of c ∨
      w = FreeMagma.of c * (FreeMagma.of a * FreeMagma.of b) := by
  cases w with | of _ => simp at hw | mul u v =>
    have := magmaWeight_pos u; have := magmaWeight_pos v; simp at hw
    by_cases hw1 : magmaWeight u = 1
    · obtain ⟨c, rfl⟩ := eq_of_magmaWeight_one hw1
      obtain ⟨a, b, rfl⟩ := eq_of_magmaWeight_two (w := v) (by omega); exact ⟨a, b, c, Or.inr rfl⟩
    · obtain ⟨a, b, rfl⟩ := eq_of_magmaWeight_two (w := u) (by omega)
      obtain ⟨c, rfl⟩ := eq_of_magmaWeight_one (w := v) (by omega); exact ⟨a, b, c, Or.inl rfl⟩

private theorem lift_freeMagma_of [CommRing R] {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (v : X → A) (w : FreeMagma X) :
    FreeNonUnitalNonAssocAlgebra.lift R v
      (FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) = FreeMagma.lift v w := by
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp | ih2 _ _ h₁ h₂ => simp [map_mul, h₁, h₂]

private theorem finsupp_sum_lift_add [CommRing R] (f g : FreeMagma X →₀ R) :
    ((f + g).sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) =
      (f.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) +
      (g.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem exists_finsupp_of_isWeightLe [CommRing R] {d : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra R X} (hp : IsWeightLe R d p) :
    ∃ f : FreeMagma X →₀ R, (∀ w ∈ f.support, magmaWeight w ≤ d) ∧
      p = f.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w := by
  classical
  induction hp using Submodule.span_induction with
  | mem _ hq =>
    obtain ⟨w, hw, rfl⟩ := hq
    exact ⟨Finsupp.single w 1, fun _ hu ↦
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hu)) ▸ hw, by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨f₁, hf₁, hx⟩ := hx; obtain ⟨f₂, hf₂, hy⟩ := hy
    exact ⟨f₁ + f₂, fun w hw ↦ (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hf₁ w) (hf₂ w),
      by rw [hx, hy, finsupp_sum_lift_add]⟩
  | smul r _ _ hx =>
    obtain ⟨f, hf, hx⟩ := hx
    refine ⟨r • f, fun w hw ↦ hf w (Finsupp.support_smul hw), ?_⟩
    rw [hx, Finsupp.smul_sum, Finsupp.sum_smul_index' (g := f) (b := r)
      (h := fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w)
      (fun _ ↦ zero_smul _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_assoc r _ _).symm

private theorem mem_support_filter_prop {α M : Type*} [Zero M] {f : α →₀ M}
    {P : α → Prop} [DecidablePred P] {w : α} (hw : w ∈ (f.filter P).support) :
    w ∈ f.support ∧ P w := by
  rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hw
  split_ifs at hw with hP; exacts [⟨Finsupp.mem_support_iff.mpr hw, hP⟩, (hw rfl).elim]

private theorem finset_sum_val_eq [CommRing R] {ι : Type*} {n : ℕ} {c : AlgStruct R n}
    (s : Finset ι) (g : ι → c.Alg) (m : Fin n) : (∑ i ∈ s, g i).val m = ∑ i ∈ s, (g i).val m := by
  rw [show (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val from
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) g s, Finset.sum_apply]

private theorem fin_sum_zero_add {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hn).symm) f
    (fun i : Fin ((n - 1) + 1) ↦ f ⟨i.val, by omega⟩) fun _ ↦ rfl, Fin.sum_univ_succ]; rfl

private theorem sum_weight1_eq {R : Type*} [CommRing R] {m : ℕ}
    (f : FreeMagma (Fin m) →₀ R) (h1 : ∀ w ∈ f.support, magmaWeight w = 1) :
    (f.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) =
      ∑ a : Fin m, f (FreeMagma.of a) • FreeNonUnitalNonAssocAlgebra.of R a := by
  rw [Finsupp.sum, Finset.sum_subset (s₂ := Finset.univ.image FreeMagma.of)
    (fun w hw ↦ by obtain ⟨a, rfl⟩ := eq_of_magmaWeight_one (h1 w hw); simp)
    (fun w _ hw ↦ by simp [Finsupp.notMem_support_iff.mp hw]),
    Finset.sum_image fun _ _ _ _ h ↦ by cases h; rfl]; simp

end WeightLe

/-! ### 2. Boolean-support vanishing lemma for multivariate polynomials -/

section BoolSupport

/-- On `{0, 1}^r`, a polynomial of total degree `≤ M` that vanishes on all indicator vectors of
support size `≤ M` vanishes at `(1, ..., 1)`. -/
theorem mvPolynomial_eval_one_eq_zero_of_zero_on_support {R : Type*} [CommRing R]
    {r M : ℕ} (P : MvPolynomial (Fin r) R) (hdeg : P.totalDegree ≤ M)
    (hzero : ∀ z : Fin r → R, (∀ j, z j = 0 ∨ z j = 1) →
      (let := Classical.decEq R; (Finset.univ.filter fun j ↦ z j = 1).card ≤ M) →
      MvPolynomial.eval z P = 0) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) P = 0 := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _; · exact Subsingleton.elim _ _
  let coeffS (S : Finset (Fin r)) : R := ∑ m ∈ P.support.filter (·.support = S), P.coeff m
  let fam : Finset (Finset (Fin r)) := Finset.univ.filter fun S : Finset (Fin r) ↦ S.card ≤ M
  have heval (z : Fin r → R) (hz : ∀ j, z j = 0 ∨ z j = 1) :
      MvPolynomial.eval z P = ∑ S ∈ fam, coeffS S * ∏ j ∈ S, z j := by
    have hmon (m : Fin r →₀ ℕ) : (∏ j : Fin r, z j ^ m j) = ∏ j ∈ m.support, z j := by
      rw [← Finset.prod_subset (Finset.subset_univ m.support) fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rcases hz j with h' | h' <;> simp [h', zero_pow (Finsupp.mem_support_iff.mp hj)]
    have hcard (m : Fin r →₀ ℕ) (hm : m ∈ P.support) : m.support.card ≤ M := by
      refine le_trans ?_
        ((Finset.le_sup (f := fun s : Fin r →₀ ℕ ↦ s.sum fun _ e ↦ e) hm).trans hdeg)
      simpa only [smul_eq_mul, mul_one, Finsupp.sum] using Finset.card_nsmul_le_sum m.support m 1
        fun j hj ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    rw [MvPolynomial.eval_eq', Finset.sum_congr rfl fun m _ ↦ by rw [hmon m],
      (Finset.sum_fiberwise_of_maps_to (t := fam) (g := Finsupp.support)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard m hm⟩) _).symm]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  have hcoeff_zero : ∀ k : ℕ, ∀ S ∈ fam, S.card = k → coeffS S = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro S hS hSc; let zS : Fin r → R := fun j ↦ if j ∈ S then 1 else 0
      have hzS : ∀ j, zS j = 0 ∨ zS j = 1 := fun j ↦ by by_cases hj : j ∈ S <;> simp [zS, hj]
      have hzeroS := hzero zS hzS ((Finset.card_le_card fun j hj ↦ by
        by_contra hnot; simp [zS, hnot] at hj).trans (Finset.mem_filter.mp hS).2)
      rw [heval zS hzS, ← Finset.add_sum_erase _ _ hS] at hzeroS
      have hrest : ∑ T ∈ fam.erase S, coeffS T * ∏ j ∈ T, zS j = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        by_cases hsub : T ⊆ S
        · rw [ih T.card (hSc ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr
            ⟨hsub, (Finset.mem_erase.mp hT).1⟩)) T (Finset.mem_erase.mp hT).2 rfl, zero_mul]
        · obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hsub
          rw [Finset.prod_eq_zero hjT (by simp [zS, hjS]), mul_zero]
      rwa [Finset.prod_eq_one fun j hj ↦ by simp [zS, hj], mul_one, hrest, add_zero] at hzeroS
  rw [heval (fun _ ↦ 1) (fun _ ↦ Or.inr rfl)]
  exact Finset.sum_eq_zero fun S hS ↦ by rw [hcoeff_zero S.card S hS rfl, zero_mul]

end BoolSupport

/-! ### 3. Degree-reduction theorem for `E_n` -/

section DegreeReduction

private theorem eAlgStruct_mul_val {n : ℕ} (x y : (eAlgStruct n).Alg) (m : Fin n) :
    (x * y).val m = if m.val = 0 then ∑ i : Fin n, x.val i * y.val i else 0 := by
  change ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * eAlgStruct n (i, j, m) = _
  by_cases hm : m.val = 0
  · simp only [hm, ↓reduceIte, eAlgStruct_apply, and_true]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_eq_single i] <;> simp_all [ne_comm]
  · simp [eAlgStruct_apply, hm]

private theorem eAlg_lift_mul_tail_zero {m n : ℕ} (v : Fin m → (eAlgStruct n).Alg)
    (x y : FreeMagma (Fin m)) {i : Fin n} (hi : i.val ≠ 0) :
    (FreeMagma.lift v (FreeMagma.mul x y)).val i = 0 := by
  change (FreeMagma.lift v x * FreeMagma.lift v y).val i = 0; rw [eAlgStruct_mul_val]; simp [hi]

private theorem eAlg_lift_mul_succ {m n : ℕ} (hn : 1 ≤ n) (v : Fin m → (eAlgStruct n).Alg)
    (x y : FreeMagma (Fin m)) (j : Fin (n - 1)) :
    (FreeMagma.lift v (FreeMagma.mul x y)).val ⟨j.val + 1, by omega⟩ = 0 :=
  eAlg_lift_mul_tail_zero v x y (by dsimp; omega)

/-- Any polynomial identity (of arbitrary degree) satisfied by `E_n` is also satisfied by `E_k`
for every `k ≤ n`. -/
theorem satisfiesIdentity_eAlgStruct_of_le {k n : ℕ} (hkn : k ≤ n)
    (id : AlgIdentity ℂ) (h : SatisfiesIdentity id (eAlgStruct n).Alg) :
    SatisfiesIdentity id (eAlgStruct k).Alg := by
  let φ : (eAlgStruct k).Alg →ₙₐ[ℂ] (eAlgStruct n).Alg :=
    { toFun := fun x ↦ LinearMap.toBilinAlg (eAlgStruct n).toBilinMap fun m ↦
        if hm : m.val < k then x.val ⟨m.val, hm⟩ else 0
      map_zero' := by ext m; simp
      map_add' := fun _ _ ↦ by ext m; by_cases hm : m.val < k <;> simp [hm]
      map_smul' := fun _ _ ↦ by ext m; by_cases hm : m.val < k <;> simp [hm]
      map_mul' := fun x y ↦ by
        ext m; rw [eAlgStruct_mul_val]
        change (if hm : m.val < k then (x * y).val ⟨m.val, hm⟩ else 0) = _
        by_cases hm0 : m.val = 0
        · by_cases hk0 : 0 < k
          · simp only [hm0, ↓reduceIte, eAlgStruct_mul_val, dite_true, hk0]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hkn)))
              fun i _ hi ↦ by simp [show ¬ i.val < k from fun hlt ↦ hi (Finset.mem_map.mpr
                ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)], Finset.sum_map]
            exact (Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]).symm
          · obtain rfl : k = 0 := by omega
            simp [hm0]
        · by_cases hmk : m.val < k <;> simp [hmk, eAlgStruct_mul_val, hm0] }
  intro v; apply (show Function.Injective φ from fun x y hxy ↦ by
    ext i; simpa [φ] using congrArg (fun z : (eAlgStruct n).Alg ↦ z.val (Fin.castLE hkn i)) hxy)
  have hcomp : φ.comp (FreeNonUnitalNonAssocAlgebra.lift ℂ v) =
      FreeNonUnitalNonAssocAlgebra.lift ℂ (φ ∘ v) := by
    apply FreeNonUnitalNonAssocAlgebra.hom_ext; intro _; simp
  rw [map_zero]; change (φ.comp (FreeNonUnitalNonAssocAlgebra.lift ℂ v)) id.poly = 0
  rw [hcomp]; exact h (φ ∘ v)

private noncomputable def eWordPoly {m k : ℕ} (hk : 1 ≤ k) (u : Fin m → Fin k → ℂ) :
    FreeMagma (Fin m) → MvPolynomial (Fin (k - 1)) ℂ
  | .of a => MvPolynomial.C (u a ⟨0, hk⟩)
  | .mul (.of a) (.of b) => MvPolynomial.C (u a ⟨0, hk⟩) * MvPolynomial.C (u b ⟨0, hk⟩) +
      ∑ j : Fin (k - 1),
        MvPolynomial.C (u a ⟨j.val + 1, by omega⟩ * u b ⟨j.val + 1, by omega⟩) * MvPolynomial.X j
  | .mul w₁ w₂ => eWordPoly hk u w₁ * eWordPoly hk u w₂

private theorem eWordPoly_totalDegree_le {m k : ℕ} (hk : 1 ≤ k) (u : Fin m → Fin k → ℂ)
    (w : FreeMagma (Fin m)) : (eWordPoly hk u w).totalDegree ≤ magmaWeight w / 2 := by
  induction w using FreeMagma.recOnMul with
  | ih1 a => simp [eWordPoly, magmaWeight_of]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    have := magmaWeight_pos w₁; have := magmaWeight_pos w₂
    have hmul : (eWordPoly hk u w₁ * eWordPoly hk u w₂).totalDegree ≤ magmaWeight (w₁ * w₂) / 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add ih₁ ih₂).trans (by
        rw [magmaWeight_mul]; omega))
    cases w₁ with | mul _ _ => exact hmul | of a => cases w₂ with | mul _ _ => exact hmul | of b =>
      simp only [eWordPoly, magmaWeight_mul, magmaWeight_of]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_C]; norm_num))
        (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))

private noncomputable def eVecOfBool {m k : ℕ} (hk : 1 ≤ k) (u : Fin m → Fin k → ℂ)
    (z : Fin (k - 1) → ℂ) (a : Fin m) : (eAlgStruct k).Alg :=
  LinearMap.toBilinAlg (eAlgStruct k).toBilinMap fun i : Fin k ↦
    if hi : i.val = 0 then u a ⟨0, hk⟩ else z ⟨i.val - 1, by omega⟩ * u a i

private theorem eWordPoly_eval_coord {m k : ℕ} (hk : 1 ≤ k) (u : Fin m → Fin k → ℂ)
    (z : Fin (k - 1) → ℂ) (hz : ∀ j, z j = 0 ∨ z j = 1) (w : FreeMagma (Fin m)) :
    (FreeMagma.lift (eVecOfBool hk u z) w).val ⟨0, hk⟩ = MvPolynomial.eval z (eWordPoly hk u w) ∧
    (∀ j : Fin (k - 1), (FreeMagma.lift (eVecOfBool hk u z) w).val ⟨j.val + 1, by omega⟩ =
      match w with | .of a => z j * u a ⟨j.val + 1, by omega⟩ | .mul _ _ => 0) := by
  induction w using FreeMagma.recOnMul with
  | ih1 a => exact ⟨by simp [eVecOfBool, eWordPoly], fun j ↦ by simp [eVecOfBool]⟩
  | ih2 w₁ w₂ ih₁ ih₂ =>
    refine ⟨?_, eAlg_lift_mul_succ hk (eVecOfBool hk u z) w₁ w₂⟩
    change (FreeMagma.lift (eVecOfBool hk u z) w₁ *
      FreeMagma.lift (eVecOfBool hk u z) w₂).val ⟨0, hk⟩ = _
    rw [eAlgStruct_mul_val]; simp only [↓reduceIte, fin_sum_zero_add hk, ih₁.1, ih₂.1]
    cases w₁ with
    | mul _ _ =>
      rw [Finset.sum_eq_zero (fun j _ ↦ by rw [ih₁.2 j, zero_mul]), add_zero]; simp [eWordPoly]
    | of a => cases w₂ with
      | mul _ _ =>
        rw [Finset.sum_eq_zero (fun j _ ↦ by rw [ih₂.2 j, mul_zero]), add_zero]; simp [eWordPoly]
      | of b =>
        simp only [eWordPoly, map_add, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
          ih₁.2, ih₂.2]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq : z j * z j = z j := by rcases hz j with h' | h' <;> simp [h']
        linear_combination u a ⟨j.val + 1, by omega⟩ * u b ⟨j.val + 1, by omega⟩ * hsq

private theorem eVecOfBool_inner_eq {m n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k)
    (u : Fin m → Fin k → ℂ) (z : Fin (k - 1) → ℂ) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hcard : let := Classical.decEq ℂ; (Finset.univ.filter fun j ↦ z j = 1).card ≤ n - 1) :
    ∃ vn : Fin m → (eAlgStruct n).Alg, ∀ w : FreeMagma (Fin m),
      (FreeMagma.lift vn w).val ⟨0, hn1⟩ =
        (FreeMagma.lift (eVecOfBool hk1 u z) w).val ⟨0, hk1⟩ := by
  classical
  let S : Finset (Fin (k - 1)) := Finset.univ.filter fun j ↦ z j = 1
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vn : Fin m → (eAlgStruct n).Alg := fun a ↦
    LinearMap.toBilinAlg (eAlgStruct n).toBilinMap fun i : Fin n ↦
      if hi : i.val = 0 then u a ⟨0, hk1⟩
      else if hs : i.val - 1 < S.card then u a ⟨(eS ⟨i.val - 1, hs⟩).val.val + 1, by omega⟩
      else 0
  have h0 : ∀ a, (vn a).val ⟨0, hn1⟩ = (eVecOfBool hk1 u z a).val ⟨0, hk1⟩ :=
    fun a ↦ by simp [vn, eVecOfBool]
  have hinner (a b : Fin m) : ∑ i : Fin n, (vn a).val i * (vn b).val i =
      ∑ i : Fin k, (eVecOfBool hk1 u z a).val i * (eVecOfBool hk1 u z b).val i := by
    rw [fin_sum_zero_add hn1, fin_sum_zero_add hk1, h0 a, h0 b]; congr 1
    have hcard' : S.card ≤ n - 1 := hcard
    have htail_n : (∑ j : Fin (n - 1), (vn a).val ⟨j.val + 1, by omega⟩ *
        (vn b).val ⟨j.val + 1, by omega⟩) = ∑ r : Fin S.card,
          u a ⟨(eS r).val.val + 1, by omega⟩ * u b ⟨(eS r).val.val + 1, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hcard')))
        fun i _ hi ↦ by simp [vn, show ¬ i.val < S.card from fun hlt ↦
          hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)], Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [vn, r.isLt]
    have htail_k : (∑ j : Fin (k - 1), (eVecOfBool hk1 u z a).val ⟨j.val + 1, by omega⟩ *
        (eVecOfBool hk1 u z b).val ⟨j.val + 1, by omega⟩) =
        ∑ j ∈ S, u a ⟨j.val + 1, by omega⟩ * u b ⟨j.val + 1, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [eVecOfBool,
        (hz j).resolve_right fun h1 ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [eVecOfBool, (Finset.mem_filter.mp hj).2]
    rw [htail_n, htail_k, ← Finset.sum_coe_sort S]; exact Fintype.sum_equiv eS _ _ fun _ ↦ rfl
  refine ⟨vn, fun w ↦ ?_⟩; induction w using FreeMagma.recOnMul with
  | ih1 a => exact h0 a
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change (FreeMagma.lift vn w₁ * FreeMagma.lift vn w₂).val ⟨0, hn1⟩ =
      (FreeMagma.lift (eVecOfBool hk1 u z) w₁ * FreeMagma.lift (eVecOfBool hk1 u z) w₂).val ⟨0, hk1⟩
    rw [eAlgStruct_mul_val, eAlgStruct_mul_val]; simp only [↓reduceIte]
    cases w₁ with
    | of a => cases w₂ with
      | of b => simpa using hinner a b
      | mul _ _ => rw [fin_sum_zero_add hn1, fin_sum_zero_add hk1, ih₁, ih₂, Finset.sum_eq_zero
          fun _ _ ↦ by rw [eAlg_lift_mul_succ hn1, mul_zero], Finset.sum_eq_zero fun _ _ ↦ by
          rw [eAlg_lift_mul_succ hk1, mul_zero]]
    | mul _ _ => rw [fin_sum_zero_add hn1, fin_sum_zero_add hk1, ih₁, ih₂, Finset.sum_eq_zero
        fun _ _ ↦ by rw [eAlg_lift_mul_succ hn1, zero_mul], Finset.sum_eq_zero fun _ _ ↦ by
        rw [eAlg_lift_mul_succ hk1, zero_mul]]

/-- Any polynomial identity of leaf-weight `≤ n` satisfied by `E_n` is also satisfied by `E_k`
for every `k : ℕ`. -/
theorem satisfiesIdentity_eAlgStruct_of_weightLe {d n k : ℕ} (hdn : d ≤ n)
    (id : AlgIdentity ℂ) (hid : IsWeightLe ℂ d id.poly)
    (h : SatisfiesIdentity id (eAlgStruct n).Alg) :
    SatisfiesIdentity id (eAlgStruct k).Alg := by
  by_cases hkn : k ≤ n; · exact satisfiesIdentity_eAlgStruct_of_le hkn id h
  by_cases hd0 : d = 0
  · subst hd0; intro v
    have hemp : {q : FreeNonUnitalNonAssocAlgebra ℂ (Fin id.arity) | ∃ w, magmaWeight w ≤ 0 ∧
        q = FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨w, hw, _⟩ ↦ by have := magmaWeight_pos w; omega
    rw [IsWeightLe_iff, hemp, Submodule.span_empty, Submodule.mem_bot] at hid; rw [hid, map_zero]
  by_cases hd1 : d = 1
  · subst hd1; obtain ⟨f, hf, hsum⟩ := exists_finsupp_of_isWeightLe hid
    have h1w : ∀ w ∈ f.support, magmaWeight w = 1 :=
      fun w hw ↦ by have := hf w hw; have := magmaWeight_pos w; omega
    have hf0 (a₀ : Fin id.arity) : f (FreeMagma.of a₀) = 0 := by
      simpa [hsum, sum_weight1_eq f h1w, map_sum, finset_sum_val_eq] using congrArg
        (fun z : (eAlgStruct n).Alg ↦ z.val ⟨0, by omega⟩)
        (h fun a ↦ if a = a₀ then (eAlgStruct n).basisElem ⟨0, by omega⟩ else 0)
    intro v; simp [hsum, sum_weight1_eq f h1w, hf0]
  obtain ⟨hn2, hn1, hk1⟩ : 2 ≤ n ∧ 1 ≤ n ∧ 1 ≤ k := by omega
  obtain ⟨f, hf, hsum⟩ := exists_finsupp_of_isWeightLe hid
  let f1 := f.filter fun w ↦ magmaWeight w = 1; let f2 := f.filter fun w ↦ 2 ≤ magmaWeight w
  have hf_split : f = f1 + f2 := by
    ext w; simp only [Finsupp.add_apply, Finsupp.filter_apply, f1, f2]; have := magmaWeight_pos w
    by_cases hw : magmaWeight w = 1 <;>
      simp [hw, show 2 ≤ magmaWeight w ↔ magmaWeight w ≠ 1 by omega]
  have hf1_zero (a₀ : Fin id.arity) : f1 (FreeMagma.of a₀) = 0 := by
    let va₀ : Fin id.arity → (eAlgStruct n).Alg :=
      fun a ↦ if a = a₀ then (eAlgStruct n).basisElem ⟨1, hn2⟩ else 0
    have hz := congrArg (fun z : (eAlgStruct n).Alg ↦ z.val ⟨1, hn2⟩) (h va₀)
    have hf2z : (FreeNonUnitalNonAssocAlgebra.lift ℂ va₀ (f2.sum fun w c ↦
        c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w)).val ⟨1, hn2⟩ = 0 := by
      rw [map_finsuppSum, Finsupp.sum, finset_sum_val_eq]; refine Finset.sum_eq_zero fun w hw ↦ ?_
      cases w with
      | of _ => exact absurd (mem_support_filter_prop hw).2 (by simp)
      | mul _ _ => rw [map_smul, lift_freeMagma_of, LinearMap.BilinAlg.smul_val, Pi.smul_apply,
          smul_eq_mul, eAlg_lift_mul_tail_zero _ _ _ (by dsimp; omega), mul_zero]
    rw [hsum, hf_split, finsupp_sum_lift_add, map_add, LinearMap.BilinAlg.add_val, Pi.add_apply,
      hf2z, add_zero, sum_weight1_eq f1 fun w hw ↦ (mem_support_filter_prop hw).2, map_sum,
      finset_sum_val_eq, Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ a₀)] at hz
    · simpa [va₀] using hz
    · intro b _ hba; simp [va₀, hba]
  have hp_eq : id.poly =
      f2.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w := by
    rw [hsum, hf_split, finsupp_sum_lift_add,
      sum_weight1_eq f1 fun w hw ↦ (mem_support_filter_prop hw).2]; simp [hf1_zero]
  intro v; let u : Fin id.arity → Fin k → ℂ := fun a i ↦ (v a).val i
  let P : MvPolynomial (Fin (k - 1)) ℂ :=
    ∑ w ∈ f2.support, MvPolynomial.C (f2 w) * eWordPoly hk1 u w
  have hP_deg : P.totalDegree ≤ n - 1 := MvPolynomial.totalDegree_finsetSum_le fun w hw ↦ by
    have hwd := hf w (mem_support_filter_prop hw).1
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (eWordPoly_totalDegree_le hk1 u w).trans (by omega)
  have hP_zero : ∀ z : Fin (k - 1) → ℂ, (∀ j, z j = 0 ∨ z j = 1) →
      (let := Classical.decEq ℂ; (Finset.univ.filter fun j ↦ z j = 1).card ≤ n - 1) →
      MvPolynomial.eval z P = 0 := fun z hz hcard ↦ by
    obtain ⟨vn, hvn_eq⟩ := eVecOfBool_inner_eq hn1 hk1 u z hz hcard
    have hvn := congrArg (fun x : (eAlgStruct n).Alg ↦ x.val ⟨0, hn1⟩) (h vn)
    rw [hp_eq, map_finsuppSum, Finsupp.sum, finset_sum_val_eq] at hvn
    change _ = (0 : ℂ) at hvn; simp only [P, map_sum, map_mul, MvPolynomial.eval_C]; rw [← hvn]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, lift_freeMagma_of,
      LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, hvn_eq w,
      (eWordPoly_eval_coord hk1 u z hz w).1]
  have hv_eq : v = eVecOfBool hk1 u (fun _ ↦ 1) := by
    ext a i
    by_cases hi : i.val = 0
    · have h0i : (⟨0, hk1⟩ : Fin k) = i := Fin.ext hi.symm; simp [eVecOfBool, hi, u, h0i]
    · simp [eVecOfBool, hi, u]
  rw [hp_eq, map_finsuppSum, Finsupp.sum, hv_eq]
  have hsum_terms : (∑ w ∈ f2.support, FreeNonUnitalNonAssocAlgebra.lift ℂ (eVecOfBool hk1 u
      (fun _ ↦ 1)) (f2 w • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w)) =
      (MvPolynomial.eval (fun _ ↦ (1 : ℂ)) P) • (eAlgStruct k).basisElem ⟨0, hk1⟩ := by
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [map_smul, lift_freeMagma_of]; ext i
    by_cases hi : i.val = 0
    · rw [show i = ⟨0, hk1⟩ from Fin.ext hi, LinearMap.BilinAlg.smul_val, Pi.smul_apply,
        (eWordPoly_eval_coord hk1 u (fun _ ↦ 1) (fun _ ↦ Or.inr rfl) w).1]; simp
    · cases w with
      | of _ => exact absurd (mem_support_filter_prop hw).2 (by simp)
      | mul _ _ => rw [LinearMap.BilinAlg.smul_val, Pi.smul_apply,
          eAlg_lift_mul_tail_zero _ _ _ hi]; simp [Fin.ext_iff, hi]
  rw [hsum_terms, mvPolynomial_eval_one_eq_zero_of_zero_on_support P hP_deg hP_zero, zero_smul]

/-- For `n = 2`, `k = 3`, and `(j₀, j₁) = (1, 2)` (0-indexed), no map `i : Fin 2 → Fin 2`
preserves zero-entries and equality simultaneously. -/
theorem literal_L1901_no_index_map :
    let j : Fin 2 → Fin 3 := ![1, 2]
    ¬ ∃ i : Fin 2 → Fin 2, (∀ l : Fin 2, (j l).val = 0 ↔ (i l).val = 0) ∧
      (∀ l m : Fin 2, j l = j m ↔ i l = i m) := by
  intro j ⟨i, h0, heq⟩
  have h00 : (i 0).val ≠ 0 := fun h ↦ by have := (h0 0).mpr h; simp [j] at this
  have h01 : (i 1).val ≠ 0 := fun h ↦ by have := (h0 1).mpr h; simp [j] at this
  exact (by decide : j 0 ≠ j 1) ((heq 0 1).mpr (Fin.ext (by omega)))

end DegreeReduction

/-! ### 4. Degree-3 and degree-4 identities in `E^n` -/

section DegreeThreeAndFour

/-- The nontrivial degree-4 polynomial identity `((x₀ * x₁) * x₂) * x₃ - ((x₀ * x₁) * x₃) * x₂`. -/
noncomputable def degreeFourId (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 4)
  ⟨4, ((x 0 * x 1) * x 2) * x 3 - ((x 0 * x 1) * x 3) * x 2⟩

theorem degreeFourId_def (R : Type*) [CommRing R] :
    degreeFourId R = let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 4)
      ⟨4, ((x 0 * x 1) * x 2) * x 3 - ((x 0 * x 1) * x 3) * x 2⟩ := (rfl)

/-- Characterization of `degreeFourId R`: `((a * b) * c) * d = ((a * b) * d) * c`. -/
@[simp, grind =] theorem satisfiesIdentity_degreeFourId_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SatisfiesIdentity (degreeFourId R) A ↔
      ∀ a b c d : A, ((a * b) * c) * d = ((a * b) * d) * c := by
  change (∀ v : Fin 4 → A, FreeNonUnitalNonAssocAlgebra.lift R v (degreeFourId R).poly = 0) ↔ _
  simp only [degreeFourId, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply,
    sub_eq_zero]
  exact ⟨fun h a b c d ↦ by simpa using h ![a, b, c, d], fun h v ↦ h (v 0) (v 1) (v 2) (v 3)⟩

/-- Every algebra `c ∈ varietyEn n` satisfies `degreeFourId ℂ`. -/
theorem satisfiesIdentity_degreeFourId_of_mem_varietyEn {n : ℕ} {c : AlgStruct ℂ n}
    (hc : c ∈ varietyEn n) : SatisfiesIdentity (degreeFourId ℂ) c.Alg := by
  rw [satisfiesIdentity_degreeFourId_iff, mem_varietyEn_iff] at *
  have : FiniteDimensional ℂ c.Alg := Module.Finite.of_basis c.basis; rcases hc with ⟨hcomm, hsq⟩
  by_cases h0 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 0
  · have hbot := Submodule.finrank_eq_zero.mp h0; intro a b _ _
    simp [(Submodule.mem_bot ℂ).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule a b)]
  · have h1 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 1 := by omega
    obtain ⟨v, _, B, _, hmul, _⟩ := exists_symm_bilinForm_of_finrank_squareSubmodule_eq_one hcomm h1
    intro a b c' d
    rw [hmul a b, smul_mul_assoc, hmul v c', smul_smul, smul_mul_assoc, hmul v d, smul_smul,
      smul_mul_assoc, hmul v d, smul_smul, smul_mul_assoc, hmul v c', smul_smul]; congr 1; ring

/-- Concrete 3-dimensional commutative algebra witnessing that `degreeFourId` is nontrivial. -/
def degreeFourCounterexampleStruct : AlgStruct ℂ 3 :=
  fun p ↦ if (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0) ∨
      (((p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 0)) ∧ p.2.2 = 1) ∨
      (((p.1 = 1 ∧ p.2.1 = 2) ∨ (p.1 = 2 ∧ p.2.1 = 1)) ∧ p.2.2 = 2) then 1 else 0

theorem degreeFourCounterexampleStruct_def :
    degreeFourCounterexampleStruct = fun p ↦ if (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0) ∨
        (((p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 0)) ∧ p.2.2 = 1) ∨
        (((p.1 = 1 ∧ p.2.1 = 2) ∨ (p.1 = 2 ∧ p.2.1 = 1)) ∧ p.2.2 = 2) then 1 else 0 := (rfl)

@[simp, grind =] theorem degreeFourCounterexampleStruct_apply (i j k : Fin 3) :
    degreeFourCounterexampleStruct (i, j, k) =
      if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ k = 1) ∨
        (((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∧ k = 2) then 1 else 0 := (rfl)

/-- `degreeFourCounterexampleStruct.Alg` is a commutative non-associative `ℂ`-algebra. -/
theorem degreeFourCounterexampleStruct_comm (x y : degreeFourCounterexampleStruct.Alg) :
    x * y = y * x := by
  ext k; change ∑ i, ∑ j, x.val i * y.val j * degreeFourCounterexampleStruct (i, j, k) =
    ∑ i, ∑ j, y.val i * x.val j * degreeFourCounterexampleStruct (i, j, k)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show degreeFourCounterexampleStruct (i, j, k) = degreeFourCounterexampleStruct (j, i, k) by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl, mul_comm (x.val i) (y.val j)]

private theorem degreeFourCounterexample_basis_mul :
    let e := degreeFourCounterexampleStruct.basisElem
    e 0 * e 0 = e 0 ∧ e 0 * e 1 = e 1 ∧ e 1 * e 2 = e 2 ∧ e 0 * e 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext k; rw [basisElem_mul_val]; fin_cases k <;> simp)

/-- `degreeFourCounterexampleStruct.Alg` does not satisfy `degreeFourId ℂ`. -/
theorem not_satisfiesIdentity_degreeFourId_counterexample :
    ¬ SatisfiesIdentity (degreeFourId ℂ) degreeFourCounterexampleStruct.Alg := by
  rw [satisfiesIdentity_degreeFourId_iff]; push Not
  let e := degreeFourCounterexampleStruct.basisElem
  obtain ⟨h00, h01, h12, h02⟩ := degreeFourCounterexample_basis_mul
  refine ⟨e 0, e 0, e 1, e 2, fun h ↦ ?_⟩
  rw [h00, h01, h12, h02, zero_mul] at h
  simpa [e] using congrArg (fun z ↦ z.val 2) h

/-- `degreeFourId ℂ` is nontrivial even among commutative non-associative `ℂ`-algebras. -/
theorem degreeFourId_nontrivial :
    ∃ (A : Type) (_ : NonUnitalNonAssocCommRing A) (_ : Module ℂ A)
      (_ : IsScalarTower ℂ A A) (_ : SMulCommClass ℂ A A),
      ¬ SatisfiesIdentity (degreeFourId ℂ) A :=
  let : NonUnitalNonAssocCommRing degreeFourCounterexampleStruct.Alg :=
    { (inferInstance : NonUnitalNonAssocRing degreeFourCounterexampleStruct.Alg) with
      mul_comm := degreeFourCounterexampleStruct_comm }
  ⟨degreeFourCounterexampleStruct.Alg, inferInstance, inferInstance, inferInstance,
    inferInstance, not_satisfiesIdentity_degreeFourId_counterexample⟩

private def wordVal23 {m : ℕ} (t u : Fin m → ℂ) : FreeMagma (Fin m) → ℂ
  | .mul (.of a) (.of b) => t a * t b + u a * u b
  | .mul (.mul (.of a) (.of b)) (.of c) => (t a * t b + u a * u b) * t c
  | .mul (.of c) (.mul (.of a) (.of b)) => (t a * t b + u a * u b) * t c | _ => 0

private theorem e2_eval_deg23 {m : ℕ} (t u : Fin m → ℂ) (w : FreeMagma (Fin m))
    (hw : magmaWeight w = 2 ∨ magmaWeight w = 3) :
    (FreeMagma.lift (fun a : Fin m ↦
      t a • (eAlgStruct 2).basisElem 0 + u a • (eAlgStruct 2).basisElem 1) w).val 0 =
      wordVal23 t u w := by
  let g : Fin m → (eAlgStruct 2).Alg :=
    fun a ↦ t a • (eAlgStruct 2).basisElem 0 + u a • (eAlgStruct 2).basisElem 1
  rcases hw with hw2 | hw3
  · obtain ⟨a, b, rfl⟩ := eq_of_magmaWeight_two hw2
    change (g a * g b).val 0 = _; rw [eAlgStruct_mul_val]; simp [Fin.sum_univ_two, g, wordVal23]
  · rcases eq_of_magmaWeight_three hw3 with ⟨a, b, c, rfl | rfl⟩
    · change ((g a * g b) * g c).val 0 = _
      rw [eAlgStruct_mul_val]; simp [Fin.sum_univ_two, g, wordVal23]
    · change (g c * (g a * g b)).val 0 = _
      rw [eAlgStruct_mul_val]; simp [Fin.sum_univ_two, g, wordVal23]; ring

private def pairVal {m : ℕ} (u : Fin m → ℂ) : Sym2 (Fin m) → ℂ :=
  Sym2.lift ⟨fun x y ↦ u x * u y, fun _ _ ↦ mul_comm _ _⟩

private theorem pairVal_single {m : ℕ} (a : Fin m) (p : Sym2 (Fin m)) :
    pairVal (Pi.single a (1 : ℂ)) p = if p = s(a, a) then 1 else 0 := by
  induction p using Sym2.ind with | _ x y =>
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [pairVal, Pi.single_apply, Sym2.eq, hx, hy]

private theorem pairVal_double {m : ℕ} {a b : Fin m} (hab : a ≠ b) (p : Sym2 (Fin m)) :
    pairVal (Pi.single a (1 : ℂ) + Pi.single b 1) p -
      pairVal (Pi.single a 1) p - pairVal (Pi.single b 1) p = if p = s(a, b) then 1 else 0 := by
  induction p using Sym2.ind with | _ x y =>
    simp only [pairVal, Sym2.lift_mk, Pi.add_apply, Pi.single_apply, Sym2.eq, Sym2.rel_iff]
    by_cases hxa : x = a <;> by_cases hyb : y = b <;>
      by_cases hxb : x = b <;> by_cases hya : y = a <;> simp_all [hab.symm]

private theorem deg23_vanish {m k : ℕ} (hk : k = 2 ∨ k = 3) {fk : FreeMagma (Fin m) →₀ ℂ}
    (hwt : ∀ w ∈ fk.support, magmaWeight w = k)
    (hQk : ∀ t u : Fin m → ℂ, ∑ w ∈ fk.support, fk w * wordVal23 t u w = 0)
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (v : Fin m → A) :
    FreeNonUnitalNonAssocAlgebra.lift ℂ v
      (fk.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w) = 0 := by
  classical
  rw [map_finsuppSum, Finsupp.sum]
  by_cases hm : m = 0
  · subst hm
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rcases hk with rfl | rfl
    · exact Fin.elim0 (eq_of_magmaWeight_two (hwt w hw)).choose
    · exact Fin.elim0 (eq_of_magmaWeight_three (hwt w hw)).choose
  let z0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let g : FreeMagma (Fin m) → Sym2 (Fin m) × Option (Fin m) := fun w ↦ match w with
    | .mul (.of a) (.of b) => (s(a, b), none)
    | .mul (.mul (.of a) (.of b)) (.of c) => (s(a, b), some c)
    | .mul (.of c) (.mul (.of a) (.of b)) => (s(a, b), some c) | _ => (s(z0, z0), none)
  let evalQ : Sym2 (Fin m) × Option (Fin m) → A := fun q ↦ match q.2 with
    | none => q.1.lift ⟨fun a b ↦ v a * v b, fun a b ↦ mul_comm (v a) (v b)⟩
    | some c => q.1.lift ⟨fun a b ↦ (v a * v b) * v c, fun a b ↦ by simp [mul_comm (v a) (v b)]⟩
  have hmap : ∀ w ∈ fk.support, FreeNonUnitalNonAssocAlgebra.lift ℂ v
      (fk w • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w) = fk w • evalQ (g w) := by
    intro w hw; rw [map_smul, lift_freeMagma_of]; rcases hk with rfl | rfl
    · obtain ⟨a, b, rfl⟩ := eq_of_magmaWeight_two (hwt w hw); rfl
    · rcases eq_of_magmaWeight_three (hwt w hw) with ⟨a, b, c, rfl | rfl⟩ <;>
        simp [g, evalQ, mul_comm (v c) (v a * v b)]
  rw [Finset.sum_congr rfl hmap, ← Finset.sum_fiberwise_of_maps_to
    (fun w hw ↦ Finset.mem_image_of_mem g hw)]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2], ← Finset.sum_smul]
  obtain ⟨w₀, hw₀, hgw₀⟩ := Finset.mem_image.mp hq
  let t : Fin m → ℂ := match q.2 with | none => 0 | some c₀ => Pi.single c₀ 1
  have hpair (u : Fin m → ℂ) :
      ∑ w ∈ fk.support, (if (g w).2 = q.2 then fk w * pairVal u (g w).1 else 0) = 0 := by
    have h0 : ∑ w ∈ fk.support, (fk w * wordVal23 t (2 • u) w - fk w * wordVal23 t u w) = 0 := by
      simp only [Finset.sum_sub_distrib, hQk, sub_self]
    have hterm : ∀ w ∈ fk.support, fk w * wordVal23 t (2 • u) w - fk w * wordVal23 t u w =
        3 * (if (g w).2 = q.2 then fk w * pairVal u (g w).1 else 0) := by
      rcases hk with rfl | rfl
      · obtain ⟨a₀, b₀, hw₀_eq⟩ := eq_of_magmaWeight_two (hwt w₀ hw₀)
        have hq2 : q.2 = none := by rw [← hgw₀, hw₀_eq]
        intro w hw; obtain ⟨a, b, rfl⟩ := eq_of_magmaWeight_two (hwt w hw)
        simp only [t, hq2, wordVal23, g, pairVal, Sym2.lift_mk, Pi.zero_apply, Pi.smul_apply,
          ↓reduceIte]; ring
      · obtain ⟨c₀, hq2⟩ : ∃ c₀, q.2 = some c₀ := by
          obtain ⟨a₀, b₀, c₀, hw₀_eq | hw₀_eq⟩ := eq_of_magmaWeight_three (hwt w₀ hw₀) <;>
            exact ⟨c₀, by rw [← hgw₀, hw₀_eq]⟩
        intro w hw; rcases eq_of_magmaWeight_three (hwt w hw) with ⟨a, b, c, rfl | rfl⟩ <;>
          · simp only [t, hq2, wordVal23, Pi.smul_apply, Pi.single_apply, g, pairVal, Sym2.lift_mk]
            by_cases hc : c = c₀ <;> simp [hc]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_eq_zero] at h0
    exact h0.resolve_left three_ne_zero
  suffices ∑ w ∈ fk.support, (if g w = q then fk w else 0) = 0 by simp [Finset.sum_filter, this]
  rcases q with ⟨p, opt⟩
  induction p using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      simpa [pairVal_single, Prod.ext_iff, and_comm, ite_and] using hpair (Pi.single a 1)
    · have h0 : ∑ w ∈ fk.support, ((if (g w).2 = opt then fk w *
          pairVal (Pi.single a 1 + Pi.single b 1) (g w).1 else 0) -
          (if (g w).2 = opt then fk w * pairVal (Pi.single a 1) (g w).1 else 0) -
          (if (g w).2 = opt then fk w * pairVal (Pi.single b 1) (g w).1 else 0)) = 0 := by
        simp only [Finset.sum_sub_distrib, hpair, sub_self]
      refine (h0.symm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)).symm
      by_cases h2 : (g w).2 = opt
      · simp only [h2, ↓reduceIte]; rw [← mul_sub, ← mul_sub, pairVal_double hab]
        by_cases h1 : (g w).1 = s(a, b) <;> simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h2]

/-- Any identity of degree (leaf-weight) `≤ 3` satisfied by `varietyEn n` (indeed, even just by
`eAlgStruct n` for `2 ≤ n`) holds in every commutative non-associative `ℂ`-algebra `A`. -/
theorem no_nontrivial_deg_le_three_identity_varietyEn {n : ℕ} (hn : 2 ≤ n)
    (id : AlgIdentity ℂ) (hid : IsWeightLe ℂ 3 id.poly)
    (h : ∀ c ∈ varietyEn n, SatisfiesIdentity id c.Alg) :
    ∀ (A : Type*) [NonUnitalNonAssocCommRing A] [Module ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A], SatisfiesIdentity id A := by
  classical
  have hE2 :=
    satisfiesIdentity_eAlgStruct_of_le hn id (h (eAlgStruct n) (eAlgStruct_mem_varietyEn n))
  obtain ⟨f, hf, hsum⟩ := exists_finsupp_of_isWeightLe hid
  let f1 := f.filter fun w ↦ magmaWeight w = 1
  let f2 := f.filter fun w ↦ magmaWeight w = 2; let f3 := f.filter fun w ↦ magmaWeight w = 3
  have hf_split : f = f1 + f2 + f3 := by
    ext w; simp only [Finsupp.add_apply, Finsupp.filter_apply, f1, f2, f3]
    by_cases hw : w ∈ f.support
    · have := hf w hw; have := magmaWeight_pos w
      rcases (by omega : magmaWeight w = 1 ∨ magmaWeight w = 2 ∨ magmaWeight w = 3) with
        h' | h' | h' <;> simp [h']
    · simp [Finsupp.notMem_support_iff.mp hw]
  let Q2 (t u : Fin id.arity → ℂ) : ℂ := ∑ w ∈ f2.support, f2 w * wordVal23 t u w
  let Q3 (t u : Fin id.arity → ℂ) : ℂ := ∑ w ∈ f3.support, f3 w * wordVal23 t u w
  have heval_s (s : ℂ) (t u : Fin id.arity → ℂ) :
      s * (∑ a, f1 (FreeMagma.of a) * t a) + s ^ 2 * Q2 t u + s ^ 3 * Q3 t u = 0 := by
    have hlift_smul (w : FreeMagma (Fin id.arity)) (v₀ : Fin id.arity → (eAlgStruct 2).Alg) :
        FreeMagma.lift (fun a ↦ s • v₀ a) w = s ^ magmaWeight w • FreeMagma.lift v₀ w := by
      induction w using FreeMagma.recOnMul with
      | ih1 _ => simp [magmaWeight_of]
      | ih2 w₁ w₂ ih₁ ih₂ =>
        change FreeMagma.lift (fun a ↦ s • v₀ a) w₁ * FreeMagma.lift (fun a ↦ s • v₀ a) w₂ = _
        rw [ih₁, ih₂, smul_mul_assoc, mul_smul_comm, smul_smul, magmaWeight_mul, pow_add]; rfl
    let v₀ : Fin id.arity → (eAlgStruct 2).Alg :=
      fun a ↦ t a • (eAlgStruct 2).basisElem 0 + u a • (eAlgStruct 2).basisElem 1
    have hsum1 : (FreeNonUnitalNonAssocAlgebra.lift ℂ (fun a ↦ s • v₀ a)
        (f1.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w)).val 0 =
        s * (∑ a : Fin id.arity, f1 (FreeMagma.of a) * t a) := by
      rw [sum_weight1_eq f1 fun w hw ↦ (mem_support_filter_prop hw).2, map_sum, finset_sum_val_eq,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [v₀]; ring
    have hsum_deg {fk : FreeMagma (Fin id.arity) →₀ ℂ} {k : ℕ}
        (hwt : ∀ w ∈ fk.support, magmaWeight w = k) (hk23 : k = 2 ∨ k = 3) :
        (FreeNonUnitalNonAssocAlgebra.lift ℂ (fun a ↦ s • v₀ a)
          (fk.sum fun w c ↦ c • FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of ℂ) w)).val 0 =
          s ^ k * ∑ w ∈ fk.support, fk w * wordVal23 t u w := by
      rw [map_finsuppSum, Finsupp.sum, finset_sum_val_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [map_smul, lift_freeMagma_of, hlift_smul,
        LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.smul_val, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hwt w hw, e2_eval_deg23 t u w (hwt w hw ▸ hk23)]; ring
    have hzero := congrArg (fun z : (eAlgStruct 2).Alg ↦ z.val 0) (hE2 (fun a ↦ s • v₀ a))
    rw [hsum, hf_split, finsupp_sum_lift_add, finsupp_sum_lift_add, map_add, map_add,
      LinearMap.BilinAlg.add_val, Pi.add_apply, LinearMap.BilinAlg.add_val, Pi.add_apply, hsum1,
      hsum_deg (fun w hw ↦ (mem_support_filter_prop hw).2) (Or.inl rfl),
      hsum_deg (fun w hw ↦ (mem_support_filter_prop hw).2) (Or.inr rfl)] at hzero; exact hzero
  have hQ23 (t u : Fin id.arity → ℂ) : Q2 t u = 0 ∧ Q3 t u = 0 := by
    have h1 := heval_s 1 t u; have h2 := heval_s 2 t u; have h3 := heval_s 3 t u
    exact ⟨by linear_combination (-5 / 2) * h1 + 2 * h2 - (1 / 2) * h3,
      by linear_combination (1 / 2) * h1 - (1 / 2) * h2 + (1 / 6) * h3⟩
  have hf1_zero (a₀ : Fin id.arity) : f1 (FreeMagma.of a₀) = 0 := by
    simpa [(hQ23 _ _).1, (hQ23 _ _).2] using heval_s 1 (fun a ↦ if a = a₀ then 1 else 0) 0
  intro A _ _ _ _ v; rw [hsum, hf_split, finsupp_sum_lift_add, finsupp_sum_lift_add, map_add,
    map_add, sum_weight1_eq f1 fun _ hw ↦ (mem_support_filter_prop hw).2, map_sum,
    Finset.sum_eq_zero (fun a _ ↦ by rw [hf1_zero a, zero_smul, map_zero]),
    deg23_vanish (Or.inl rfl) (fun _ hw ↦ (mem_support_filter_prop hw).2)
      (fun t u ↦ (hQ23 t u).1) v,
    deg23_vanish (Or.inr rfl) (fun _ hw ↦ (mem_support_filter_prop hw).2)
      (fun t u ↦ (hQ23 t u).2) v, zero_add, add_zero]

/-- The associativity identity `(x₀ * x₁) * x₂ - x₀ * (x₁ * x₂)`. -/
noncomputable def assocId (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, (x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)⟩

theorem assocId_def (R : Type*) [CommRing R] :
    assocId R = let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
      ⟨3, (x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)⟩ := (rfl)

@[simp, grind =] theorem satisfiesIdentity_assocId_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SatisfiesIdentity (assocId R) A ↔ ∀ a b c : A, (a * b) * c = a * (b * c) := by
  change (∀ v : Fin 3 → A, FreeNonUnitalNonAssocAlgebra.lift R v (assocId R).poly = 0) ↔ _
  simp only [assocId, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_eq_zero]
  exact ⟨fun h a b c ↦ by simpa using h ![a, b, c], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Contrast at `n = 1`: every 1-dimensional algebra `c : AlgStruct ℂ 1` satisfies associativity. -/
theorem varietyEn_one_satisfies_assoc {c : AlgStruct ℂ 1} :
    SatisfiesIdentity (assocId ℂ) c.Alg := by
  rw [satisfiesIdentity_assocId_iff]; intro a b c'; ext k; fin_cases k
  change ∑ i, ∑ j, (a * b).val i * c'.val j * c (i, j, 0) =
    ∑ i, ∑ j, a.val i * (b * c').val j * c (i, j, 0)
  simp only [Fin.sum_univ_one, Fin.isValue, LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
  ring

/-- `degreeFourCounterexampleStruct.Alg` does not satisfy associativity `assocId ℂ`. -/
theorem not_satisfiesIdentity_assocId_counterexample :
    ¬ SatisfiesIdentity (assocId ℂ) degreeFourCounterexampleStruct.Alg := by
  rw [satisfiesIdentity_assocId_iff]; push Not
  let e := degreeFourCounterexampleStruct.basisElem
  obtain ⟨_, h01, h12, h02⟩ := degreeFourCounterexample_basis_mul
  refine ⟨e 0, e 1, e 2, fun h ↦ ?_⟩
  rw [h01, h12, h02] at h
  simpa [e] using congrArg (fun z ↦ z.val 2) h

end DegreeThreeAndFour

end Papers.arxiv_2303_00862
