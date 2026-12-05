module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Kim, SungSoon Kim, "Modified
   Ariki-Koike algebra and Yokounuma-Hecke like relations", arXiv:2308.10387,
   https://arxiv.org/abs/2308.10387, DOI: https://doi.org/10.1007/s10468-024-10286-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2308_10387.YokonumaRelations

/-!
# Yokonuma-Hecke-Like and Parameter-Free Presentations of Modified Ariki-Koike Algebras

This module formalizes the second part of Section 3 (`main.tex:1260-1414`) of Kim-Kim
(`arXiv:2308.10387`):

- **Theorem 3.11** (`\label{thm:main}`, `main.tex:1262-1289`): the Yokonuma-Hecke-like
  presentation `YokonumaLikeAlgebra` with generators $t_1, \ldots, t_n, g_1, \ldots, g_{n-1}$ and
  its $R$-algebra isomorphism `yokonumaLikeEquiv` onto `ModifiedArikiKoikeAlgebra`.
- **Generator-fixing anti-involution** (`main.tex:1291-1292`): `antiInvolution`, fixing each
  $t_i$ and $g_j$ and sending $g_w \mapsto g_{w^{-1}}$.
- **Remark 3.12** (`\label{rem:YH presentation}`, `main.tex:1301-1311`): cyclotomic formula
  `e_eq_cyclotomic_sum` for $e_i$ when $u_k = \zeta^k$ with $\zeta$ a primitive $r$-th root of
  unity, together with `cyclotomic_e_typo_counterexample` refuting the printed typo
  $e_i = \frac{1}{r} \sum_{s=0}^{r-1} t_i^s t_i^{r-s}$.
- **Theorem 3.14** (`\label{thm:presentation2}`, `main.tex:1329-1357`): the
  parameter-free presentation `ParamFreeAlgebra` with generators $b_k$ and $g_i$ and its
  $R$-algebra isomorphism `paramFreeEquiv` onto `ModifiedArikiKoikeAlgebra`.
- **Corollary 3.15** (`main.tex:1360-1413`): parameter-independence isomorphism `paramIndepEquiv`
  between $\mathcal{H}_{n,r}(R, q, \tilde{u})$ and $\mathcal{H}_{n,r}(R, q, u)$ with explicit
  interpolation coefficients `interpCoeffs`.

## Source correspondence

- `arXiv:2308.10387`, Section 3 (`main.tex:1260-1414`): Theorem 3.11, generator-fixing
  anti-involution (`main.tex:1291-1292`),
  Remark 3.12, Theorem 3.14, Corollary 3.15 (`main.tex:1360-1413`).

## Formalization Notes

- In Remark 3.12 (`\label{rem:YH presentation}`, `main.tex:1306`), the displayed formula prints
  $e_i = \frac{1}{r} \sum_{s=0}^{r-1} t_i^s t_i^{r-s}$ instead of
  $e_i = \frac{1}{r} \sum_{s=0}^{r-1} t_i^s t_{i+1}^{r-s}$. The corrected identity is proved in
  `e_eq_cyclotomic_sum`, and the literal formula is refuted over $\mathbb{C}[q, q^{-1}]$ for
  $n = 2, r = 2$ in `cyclotomic_e_typo_counterexample`.
- In the proof of Corollary 3.15 (`main.tex:1408`), the summation index in
  $\sum_{k=0}^{r-1} a_j t_i^j$ is printed as $k = 0$ instead of $j = 0$ (the statement and
  conclusion are unaffected).
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial Matrix TauCeti TauCeti.BraidGroup

section GeneralHelpers

private theorem algHom_aeval_pres {R A B₀ : Type*} [CommRing R] [Ring A] [Ring B₀]
    [Algebra R A] [Algebra R B₀] (F : A →ₐ[R] B₀) (x : A) (P : R[X]) :
    F (Polynomial.aeval x P) = Polynomial.aeval (F x) P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial m c => simp

private theorem prod_fin_eq_list_finRange_prod_pres {M : Type*} [CommMonoid M] {r : ℕ}
    (f : Fin r → M) :
    ∏ m : Fin r, f m = ((List.finRange r).map f).prod := by
  rw [← List.prod_toFinset _ (List.nodup_finRange r)]
  congr 1; ext m; simp

private theorem adjoin_range_sum_eq_top {R α β A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (π : FreeAlgebra R (α ⊕ β) →ₐ[R] A) (hsurj : Function.Surjective π) :
    Algebra.adjoin R
      (Set.range (fun a ↦ π (FreeAlgebra.ι R (Sum.inl a))) ∪
        Set.range (fun b ↦ π (FreeAlgebra.ι R (Sum.inr b)))) = ⊤ := by
  rw [eq_top_iff]; rintro x -; obtain ⟨y, rfl⟩ := hsurj x
  induction y using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | inl a => exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
    | inr b => exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb

private theorem mul_mem_span_range {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {v : ι → A} {a : A} (h : ∀ i, a * v i ∈ Submodule.span R (Set.range v)) :
    ∀ y ∈ Submodule.span R (Set.range v), a * y ∈ Submodule.span R (Set.range v) := fun _ hy ↦
  Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact h i)
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun s _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ s h₁) hy

private theorem span_eq_top_of_leftMul_generators {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {S : Submodule R A} {gen : Set A} (hgen : Algebra.adjoin R gen = ⊤)
    (h1 : (1 : A) ∈ S) (hmul : ∀ g ∈ gen, ∀ y ∈ S, g * y ∈ S) : S = ⊤ := by
  let M : Subalgebra R A :=
    { carrier := {x | ∀ y ∈ S, x * y ∈ S}
      mul_mem' := fun hx₁ hx₂ y hy ↦ by rw [mul_assoc]; exact hx₁ _ (hx₂ y hy)
      one_mem' := fun _ hy ↦ by simpa using hy
      add_mem' := fun hx₁ hx₂ y hy ↦ by rw [add_mul]; exact S.add_mem (hx₁ y hy) (hx₂ y hy)
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun c y hy ↦ by rw [← Algebra.smul_def]; exact S.smul_mem c hy }
  have htop : M = ⊤ := by rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]; exact hmul
  rw [eq_top_iff]; intro x _; simpa using (htop ▸ Algebra.mem_top : x ∈ M) 1 h1

private theorem algHom_bijective_of_maps_span_to_basis
    {R A B ι : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (v : ι → A) (bB : Module.Basis ι R B)
    (hspan : Submodule.span R (Set.range v) = ⊤) (hmap : ∀ x, φ (v x) = bB x) :
    Function.Bijective φ := by
  have hli : LinearIndependent R v :=
    LinearIndependent.of_comp φ.toLinearMap
      (by convert bB.linearIndependent using 1; exact funext fun x ↦ hmap x)
  let bA : Module.Basis ι R A := Module.Basis.mk hli hspan.ge
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨Finsupp.linearCombination R v (bB.repr y), ?_⟩⟩
  · have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hlc := congrArg φ (bA.linearCombination_repr (x - y)).symm
    rw [hsub, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hlc
    have hcomb : (Finsupp.linearCombination R bB) (bA.repr (x - y)) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hlc.symm
      rw [map_smul, Module.Basis.mk_apply, hmap]
    have hrepr : bA.repr (x - y) = 0 := linearIndependent_iff.mp bB.linearIndependent _ hcomb
    exact sub_eq_zero.mp (bA.repr.injective (by simp [hrepr]))
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hmap]).trans ?_
    exact bB.linearCombination_repr y

private theorem braidWord_eq_of_comm_braid {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n - 1) → M)
    (hcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → f i * f j * f i = f j * f i * f j)
    (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map f).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map f).prod := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · have hM : CoxeterMatrix.A (n - 1) i j = 3 := by
        rw [CoxeterMatrix.A]; rcases hadj with h | h <;> simp [hij, h]
      have hM' : CoxeterMatrix.A (n - 1) j i = 3 := by
        rw [CoxeterMatrix.A]; rcases hadj with h | h <;> simp [Ne.symm hij, h]
      simp only [CoxeterSystem.braidWord, hM, hM', TauCeti.prod_map_alternatingWord_three]
      rcases hadj with h | h
      · exact (hbraid h).symm
      · exact hbraid h
    · have hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
        have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h); omega
      have h1 : (i : ℕ) + 1 ≠ j := fun h ↦ hadj (Or.inl h)
      have h2 : (j : ℕ) + 1 ≠ i := fun h ↦ hadj (Or.inr h)
      have hM : CoxeterMatrix.A (n - 1) i j = 2 := by rw [CoxeterMatrix.A]; simp [hij, h1, h2]
      have hM' : CoxeterMatrix.A (n - 1) j i = 2 := by
        rw [CoxeterMatrix.A]; simp [Ne.symm hij, h1, h2]
      simp only [CoxeterSystem.braidWord, hM, hM', TauCeti.prod_map_alternatingWord_two]
      exact hcomm hdist

private theorem reducedWordLift_one {M : Type*} [Monoid M] {n : ℕ}
    {fg : Fin (n - 1) → M} {fw : Equiv.Perm (Fin n) → M}
    (hwp : ∀ {ω : List (Fin (n - 1))}, (permCoxeterSystem n).IsReduced ω →
      fw ((permCoxeterSystem n).wordProd ω) = (ω.map fg).prod) : fw 1 = 1 := by
  simpa using hwp (ω := []) (by simp [CoxeterSystem.IsReduced])

private theorem reducedWordLift_transposition {M : Type*} [Monoid M] {n : ℕ}
    {fg : Fin (n - 1) → M} {fw : Equiv.Perm (Fin n) → M}
    (hwp : ∀ {ω : List (Fin (n - 1))}, (permCoxeterSystem n).IsReduced ω →
      fw ((permCoxeterSystem n).wordProd ω) = (ω.map fg).prod) (j : Fin (n - 1)) :
    fw (transposition j) = fg j := by
  have hred : (permCoxeterSystem n).IsReduced ([j] : List (Fin (n - 1))) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton,
      (permCoxeterSystem n).length_simple, List.length_singleton]
  simpa [permCoxeterSystem_simple] using hwp hred

private theorem reducedWordLift_mul_of_length_add {M : Type*} [Monoid M] {n : ℕ}
    {fg : Fin (n - 1) → M} {fw : Equiv.Perm (Fin n) → M}
    (hwp : ∀ {ω : List (Fin (n - 1))}, (permCoxeterSystem n).IsReduced ω →
      fw ((permCoxeterSystem n).wordProd ω) = (ω.map fg).prod)
    {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    fw (v * w) = fw v * fw w := by
  obtain ⟨ω₁, hω₁, hv⟩ := (permCoxeterSystem n).exists_isReduced v
  obtain ⟨ω₂, hω₂, hw⟩ := (permCoxeterSystem n).exists_isReduced w
  have hred : (permCoxeterSystem n).IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, ← hv, ← hw,
      List.length_append, h, hv, hw, hω₁.eq, hω₂.eq]
  have hprod : (permCoxeterSystem n).wordProd (ω₁ ++ ω₂) = v * w := by
    rw [CoxeterSystem.wordProd_append, ← hv, ← hw]
  rw [← hprod, hwp hred, List.map_append, List.prod_append, ← hwp hω₁, ← hwp hω₂, ← hv, ← hw]

private theorem mul_reducedWordLift_of_not_isLeftDescent {M : Type*} [Monoid M] {n : ℕ}
    {fg : Fin (n - 1) → M} {fw : Equiv.Perm (Fin n) → M}
    (hwp : ∀ {ω : List (Fin (n - 1))}, (permCoxeterSystem n).IsReduced ω →
      fw ((permCoxeterSystem n).wordProd ω) = (ω.map fg).prod)
    {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w j) :
    fg j * fw w = fw (transposition j * w) := by
  have hlen : (permCoxeterSystem n).length (transposition j * w) =
      (permCoxeterSystem n).length (transposition j) + (permCoxeterSystem n).length w := by
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).length_simple, add_comm]
    exact (permCoxeterSystem n).not_isLeftDescent_iff.mp h
  rw [reducedWordLift_mul_of_length_add hwp hlen, reducedWordLift_transposition hwp]

private theorem mul_reducedWordLift_of_isLeftDescent {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {n : ℕ} {c : R} {fg fe : Fin (n - 1) → A} {fw : Equiv.Perm (Fin n) → A}
    (hwp : ∀ {ω : List (Fin (n - 1))}, (permCoxeterSystem n).IsReduced ω →
      fw ((permCoxeterSystem n).wordProd ω) = (ω.map fg).prod)
    (hquad : ∀ j : Fin (n - 1), fg j * fg j = 1 + c • (fe j * fg j))
    {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)} (h : (permCoxeterSystem n).IsLeftDescent w j) :
    fg j * fw w = fw (transposition j * w) + c • (fe j * fw w) := by
  have hnot : ¬(permCoxeterSystem n).IsLeftDescent (transposition j * w) j := by
    rw [← permCoxeterSystem_simple]
    exact (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp h
  have hgw : fw w = fg j * fw (transposition j * w) := by
    have h1 := mul_reducedWordLift_of_not_isLeftDescent hwp hnot
    have hsimp : transposition j * (transposition j * w) = w := by
      rw [← mul_assoc, ← permCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self, one_mul]
    rw [hsimp] at h1; exact h1.symm
  calc
    fg j * fw w = (fg j * fg j) * fw (transposition j * w) := by rw [hgw, mul_assoc]
    _ = (1 + c • (fe j * fg j)) * fw (transposition j * w) := by rw [hquad j]
    _ = fw (transposition j * w) + c • (fe j * (fg j * fw (transposition j * w))) := by
        rw [add_mul, one_mul, smul_mul_assoc, mul_assoc]
    _ = _ := by rw [← hgw]

end GeneralHelpers

section YokonumaLikePresentation

section FreeLift

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Free-algebra Lagrange product lift of the orthogonal idempotent $b_k$ in terms of the formal
generators $t_1, \ldots, t_n$. -/
noncomputable def freeB (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ)
    (k : Fin n → Fin r) : FreeAlgebra R (Gen n) :=
  ((List.finRange n).map fun i ↦
    Polynomial.aeval (FreeAlgebra.ι R (Sum.inl i)) (lagrangeBasisPoly u hΔ (k i))).prod

theorem freeB_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) (k : Fin n → Fin r) :
    freeB u hΔ n k =
      ((List.finRange n).map fun i ↦
        Polynomial.aeval (FreeAlgebra.ι R (Sum.inl i)) (lagrangeBasisPoly u hΔ (k i))).prod := by
  rfl

/-- Free-algebra lift of the idempotent $e_i = \sum_{k_i = k_{i+1}} b_k$ in terms of the formal
generators $t_1, \ldots, t_n$. -/
noncomputable def freeE (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ)
    (i : Fin (n - 1)) : FreeAlgebra R (Gen n) :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
    freeB u hΔ n k

theorem freeE_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) (i : Fin (n - 1)) :
    freeE u hΔ n i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        freeB u hΔ n k := by
  rfl

end FreeLift

/-- Defining relations of the Yokonuma-Hecke-like presentation of $\mathcal{H}_{n,r}$ on the
generators $t_1, \ldots, t_n$ and $g_1, \ldots, g_{n-1}$. -/
inductive YokonumaLikeRel (R : Type*) [CommRing R] {r : ℕ} (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    FreeAlgebra R (Gen n) → FreeAlgebra R (Gen n) → Prop
  | cyclotomic (i : Fin n) :
      YokonumaLikeRel R q u hΔ n
        (((List.finRange r).map fun m ↦
          FreeAlgebra.ι R (Sum.inl i) - algebraMap R _ (u m)).prod) 0
  | t_comm (i j : Fin n) :
      YokonumaLikeRel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inl j))
        (FreeAlgebra.ι R (Sum.inl j) * FreeAlgebra.ι R (Sum.inl i))
  | g_t (j : Fin (n - 1)) (i : Fin n) :
      YokonumaLikeRel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl i))
        (FreeAlgebra.ι R (Sum.inl (transposition j i)) * FreeAlgebra.ι R (Sum.inr j))
  | g_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      YokonumaLikeRel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | g_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      YokonumaLikeRel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
  | g_quad (i : Fin (n - 1)) :
      YokonumaLikeRel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr i))
        (1 + ((q : R) - ↑q⁻¹) • (freeE u hΔ n i * FreeAlgebra.ι R (Sum.inr i)))

/-- The $R$-algebra defined by the Yokonuma-Hecke-like presentation on generators
$t_1, \ldots, t_n$ and $g_1, \ldots, g_{n-1}$. -/
@[expose] def YokonumaLikeAlgebra (R : Type*) [CommRing R] {r : ℕ} (q : Rˣ)
    (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) : Type _ :=
  RingQuot (YokonumaLikeRel R q u hΔ n)

section YokonumaLikeAPI

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- Ring structure on `YokonumaLikeAlgebra`. -/
instance instRingYokonumaLikeAlgebra : Ring (YokonumaLikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Ring (RingQuot (YokonumaLikeRel R q u hΔ n)))

/-- Inhabited structure on `YokonumaLikeAlgebra`. -/
instance instInhabitedYokonumaLikeAlgebra : Inhabited (YokonumaLikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Inhabited (RingQuot (YokonumaLikeRel R q u hΔ n)))

/-- Canonical $R$-algebra structure on `YokonumaLikeAlgebra`. -/
instance instAlgebraYokonumaLikeAlgebra : Algebra R (YokonumaLikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Algebra R (RingQuot (YokonumaLikeRel R q u hΔ n)))

/-- Quotient $R$-algebra homomorphism from the free algebra onto `YokonumaLikeAlgebra`. -/
def ylMkAlgHom (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    FreeAlgebra R (Gen n) →ₐ[R] YokonumaLikeAlgebra R q u hΔ n :=
  RingQuot.mkAlgHom R (YokonumaLikeRel R q u hΔ n)

theorem ylMkAlgHom_surjective : Function.Surjective (ylMkAlgHom q u hΔ n) :=
  RingQuot.mkAlgHom_surjective R (YokonumaLikeRel R q u hΔ n)

theorem ylMkAlgHom_rel {x y : FreeAlgebra R (Gen n)} (h : YokonumaLikeRel R q u hΔ n x y) :
    ylMkAlgHom q u hΔ n x = ylMkAlgHom q u hΔ n y :=
  RingQuot.mkAlgHom_rel R h

/-- Polynomial generator $t_i$ in `YokonumaLikeAlgebra`. -/
def ylT (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (i : Fin n) :
    YokonumaLikeAlgebra R q u hΔ n :=
  ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i))

theorem ylT_def (i : Fin n) :
    ylT q u hΔ i = ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i)) := by rfl

@[simp]
theorem ylMkAlgHom_ι_inl (i : Fin n) :
    ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i)) = ylT q u hΔ i := by rfl

/-- Braid-type generator $g_j$ in `YokonumaLikeAlgebra`. -/
def ylG (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (j : Fin (n - 1)) :
    YokonumaLikeAlgebra R q u hΔ n :=
  ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j))

theorem ylG_def (j : Fin (n - 1)) :
    ylG q u hΔ j = ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j)) := by rfl

@[simp]
theorem ylMkAlgHom_ι_inr (j : Fin (n - 1)) :
    ylMkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j)) = ylG q u hΔ j := by rfl

/-- Lagrange idempotent element $b_k$ in `YokonumaLikeAlgebra`. -/
noncomputable def ylB (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (k : Fin n → Fin r) : YokonumaLikeAlgebra R q u hΔ n :=
  ylMkAlgHom q u hΔ n (freeB u hΔ n k)

theorem ylB_def (k : Fin n → Fin r) :
    ylB q u hΔ k = ylMkAlgHom q u hΔ n (freeB u hΔ n k) := by rfl

theorem ylB_eq_list_prod (k : Fin n → Fin r) :
    ylB q u hΔ k =
      ((List.finRange n).map fun i ↦
        Polynomial.aeval (ylT q u hΔ i) (lagrangeBasisPoly u hΔ (k i))).prod := by
  rw [ylB_def, freeB_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦
    algHom_aeval_pres (ylMkAlgHom q u hΔ n) (FreeAlgebra.ι R (Sum.inl i)) _)

/-- Idempotent element $e_i = \sum_{k_i = k_{i+1}} b_k$ in `YokonumaLikeAlgebra`. -/
noncomputable def ylE (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i : Fin (n - 1)) : YokonumaLikeAlgebra R q u hΔ n :=
  ylMkAlgHom q u hΔ n (freeE u hΔ n i)

theorem ylE_def (i : Fin (n - 1)) :
    ylE q u hΔ i = ylMkAlgHom q u hΔ n (freeE u hΔ n i) := by rfl

theorem ylE_eq_sum_ylB (i : Fin (n - 1)) :
    ylE q u hΔ i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        ylB q u hΔ k := by
  rw [ylE_def, freeE_def, map_sum]; rfl

/-- Cyclotomic relation $\prod_{m=1}^r (t_i - u_m) = 0$ in `YokonumaLikeAlgebra`. -/
theorem ylT_cyclotomic (i : Fin n) :
    ((List.finRange r).map fun m ↦ ylT q u hΔ i - algebraMap R _ (u m)).prod = 0 := by
  have h := ylMkAlgHom_rel (YokonumaLikeRel.cyclotomic (q := q) (u := u) (hΔ := hΔ) i)
  rw [map_list_prod, map_zero, List.map_map] at h
  convert h using 2; ext m; simp

/-- Commutativity $t_i t_j = t_j t_i$ in `YokonumaLikeAlgebra`. -/
theorem ylT_comm (i j : Fin n) :
    ylT q u hΔ i * ylT q u hΔ j = ylT q u hΔ j * ylT q u hΔ i := by
  simpa [map_mul] using ylMkAlgHom_rel (YokonumaLikeRel.t_comm (q := q) (u := u) (hΔ := hΔ) i j)

/-- Permutation relation $g_j t_i = t_{s_j(i)} g_j$ in `YokonumaLikeAlgebra`. -/
theorem ylG_mul_ylT (j : Fin (n - 1)) (i : Fin n) :
    ylG q u hΔ j * ylT q u hΔ i = ylT q u hΔ (transposition j i) * ylG q u hΔ j := by
  simpa [map_mul] using ylMkAlgHom_rel (YokonumaLikeRel.g_t (q := q) (u := u) (hΔ := hΔ) j i)

/-- Distant commutation $g_i g_j = g_j g_i$ ($|i - j| > 1$) in `YokonumaLikeAlgebra`. -/
theorem ylG_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    ylG q u hΔ i * ylG q u hΔ j = ylG q u hΔ j * ylG q u hΔ i := by
  simpa [map_mul] using ylMkAlgHom_rel (YokonumaLikeRel.g_comm (q := q) (u := u) (hΔ := hΔ) h)

/-- Braid relation $g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1}$ in `YokonumaLikeAlgebra`. -/
theorem ylG_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    ylG q u hΔ i * ylG q u hΔ j * ylG q u hΔ i = ylG q u hΔ j * ylG q u hΔ i * ylG q u hΔ j := by
  simpa [map_mul] using ylMkAlgHom_rel (YokonumaLikeRel.g_braid (q := q) (u := u) (hΔ := hΔ) h)

/-- Quadratic relation $g_i^2 = 1 + (q - q^{-1}) e_i g_i$ in `YokonumaLikeAlgebra`. -/
theorem ylG_mul_self (i : Fin (n - 1)) :
    ylG q u hΔ i * ylG q u hΔ i = 1 + ((q : R) - ↑q⁻¹) • (ylE q u hΔ i * ylG q u hΔ i) := by
  simpa [map_mul, map_add, map_smul, ylE_def] using
    ylMkAlgHom_rel (YokonumaLikeRel.g_quad (q := q) (u := u) (hΔ := hΔ) i)

/-- Universal $R$-algebra homomorphism out of `YokonumaLikeAlgebra`. -/
noncomputable def ylLift {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fg : Fin (n - 1) → A)
    (hcyc : ∀ i : Fin n, ((List.finRange r).map fun m ↦ ft i - algebraMap R A (u m)).prod = 0)
    (htcomm : ∀ i j : Fin n, ft i * ft j = ft j * ft i)
    (hgt : ∀ (j : Fin (n - 1)) (i : Fin n), fg j * ft i = ft (transposition j i) * fg j)
    (hgcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fg i * fg j = fg j * fg i)
    (hgbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fg i * fg j * fg i = fg j * fg i * fg j)
    (hgquad : ∀ i : Fin (n - 1),
      fg i * fg i = 1 + ((q : R) - ↑q⁻¹) •
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
          ((List.finRange n).map fun m ↦
            Polynomial.aeval (ft m) (lagrangeBasisPoly u hΔ (k m))).prod) * fg i)) :
    YokonumaLikeAlgebra R q u hΔ n →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim ft fg), by
      intro x y hrel
      cases hrel with
      | cyclotomic i =>
        rw [map_list_prod, map_zero, List.map_map]; convert hcyc i using 2; ext m; simp
      | t_comm i j => simpa [map_mul] using htcomm i j
      | g_t j i => simpa [map_mul] using hgt j i
      | g_comm h => simpa [map_mul] using hgcomm h
      | g_braid h => simpa [map_mul] using hgbraid h
      | g_quad i =>
        simp only [map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        rw [hgquad i]; congr 3; rw [freeE_def, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [freeB_def, map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun m _ ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [algHom_aeval_pres, FreeAlgebra.lift_ι_apply, Sum.elim_inl]⟩

@[simp]
theorem ylLift_ylT {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fg : Fin (n - 1) → A)
    (hcyc htcomm hgt hgcomm hgbraid hgquad) (i : Fin n) :
    ylLift ft fg hcyc htcomm hgt hgcomm hgbraid hgquad (ylT q u hΔ i) = ft i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

@[simp]
theorem ylLift_ylG {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fg : Fin (n - 1) → A)
    (hcyc htcomm hgt hgcomm hgbraid hgquad) (j : Fin (n - 1)) :
    ylLift ft fg hcyc htcomm hgt hgcomm hgbraid hgquad (ylG q u hΔ j) = fg j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

/-- Two $R$-algebra homomorphisms out of `YokonumaLikeAlgebra` agreeing on all $t_i$ and $g_j$
are equal. -/
@[ext]
theorem ylHom_ext {A : Type*} [Ring A] [Algebra R A]
    {F G : YokonumaLikeAlgebra R q u hΔ n →ₐ[R] A}
    (ht : ∀ i : Fin n, F (ylT q u hΔ i) = G (ylT q u hΔ i))
    (hg : ∀ j : Fin (n - 1), F (ylG q u hΔ j) = G (ylG q u hΔ j)) : F = G := by
  apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; ext x
  cases x with
  | inl i => exact ht i
  | inr j => exact hg j

/-- Reduced-word Matsumoto element $g_w$ in `YokonumaLikeAlgebra`. -/
noncomputable def ylGw (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} :
    Equiv.Perm (Fin n) → YokonumaLikeAlgebra R q u hΔ n :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (ylG q u hΔ)
    (braidWord_eq_of_comm_braid (ylG q u hΔ) ylG_comm ylG_braid)).choose

theorem ylGw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    ylGw q u hΔ ((permCoxeterSystem n).wordProd ω) = (ω.map (ylG q u hΔ)).prod :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (ylG q u hΔ)
    (braidWord_eq_of_comm_braid (ylG q u hΔ) ylG_comm ylG_braid)).choose_spec.1 ω hω

@[simp]
theorem ylGw_one : ylGw q u hΔ (1 : Equiv.Perm (Fin n)) = 1 :=
  reducedWordLift_one (ylGw_wordProd (q := q) (u := u) (hΔ := hΔ))

@[simp]
theorem ylGw_transposition (j : Fin (n - 1)) : ylGw q u hΔ (transposition j) = ylG q u hΔ j :=
  reducedWordLift_transposition (ylGw_wordProd (q := q) (u := u) (hΔ := hΔ)) j

theorem ylGw_mul_of_length_add {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    ylGw q u hΔ (v * w) = ylGw q u hΔ v * ylGw q u hΔ w :=
  reducedWordLift_mul_of_length_add (ylGw_wordProd (q := q) (u := u) (hΔ := hΔ)) h

private def ylTMonomial (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (c : Fin n → Fin r) : YokonumaLikeAlgebra R q u hΔ n :=
  ((List.finRange n).map fun i ↦ ylT q u hΔ i ^ (c i : ℕ)).prod

private theorem ylT_pow_r_eq_sum_esymm (i : Fin n) :
    ylT q u hΔ i ^ r =
      ∑ k ∈ Finset.range r,
        ((-1 : R) ^ (r - k + 1) * esymmVal u (r - k)) • ylT q u hΔ i ^ k := by
  have h0 : Polynomial.aeval (ylT q u hΔ i)
      (∏ m : Fin r, (Polynomial.X - Polynomial.C (u m))) = 0 := by
    rw [prod_fin_eq_list_finRange_prod_pres, map_list_prod, List.map_map]
    convert ylT_cyclotomic (q := q) (u := u) (hΔ := hΔ) i using 2; ext m; simp
  rw [prod_X_sub_C_eq_sum_esymmVal u, map_sum, ← Finset.sum_flip] at h0
  have hsum :
      ∑ k ∈ Finset.range (r + 1), (Polynomial.aeval (ylT q u hΔ i))
        (Polynomial.C ((-1 : R) ^ (r - k) * esymmVal u (r - k)) *
          Polynomial.X ^ (r - (r - k))) =
      ∑ k ∈ Finset.range (r + 1),
        ((-1 : R) ^ (r - k) * esymmVal u (r - k)) • ylT q u hΔ i ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have : r - (r - k) = k := by have := Finset.mem_range.mp hk; omega
    rw [this]; simp [Algebra.smul_def]
  rw [hsum, Finset.sum_range_succ, Nat.sub_self, pow_zero, esymmVal_zero, one_mul, one_smul,
    add_comm] at h0
  rw [eq_neg_of_add_eq_zero_left h0, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul]; congr 1; ring

private theorem span_range_ylMonomialVec :
    Submodule.span R (Set.range fun x : RepIndex r n ↦
      ylTMonomial q u hΔ x.1 * ylGw q u hΔ x.2) = ⊤ := by
  classical
  let v : RepIndex r n → YokonumaLikeAlgebra R q u hΔ n :=
    fun x ↦ ylTMonomial q u hΔ x.1 * ylGw q u hΔ x.2
  have hgen : Algebra.adjoin R
      (Set.range (ylT q u hΔ (n := n)) ∪ Set.range (ylG q u hΔ (n := n))) = ⊤ :=
    adjoin_range_sum_eq_top (ylMkAlgHom q u hΔ n) ylMkAlgHom_surjective
  rcases eq_or_ne r 0 with rfl | hr
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [eq_top_iff]; intro x _
      have hemp : Set.range (ylT (R := R) q u hΔ (n := 0)) ∪
          Set.range (ylG (R := R) q u hΔ (n := 0)) = ∅ := by ext z; simp
      rw [hemp, Algebra.adjoin_empty] at hgen
      obtain ⟨c₀, hc₀⟩ := Algebra.mem_bot.mp (hgen ▸ Algebra.mem_top (x := x))
      rw [show x = c₀ • v (Fin.elim0, 1) by simp [← hc₀, Algebra.smul_def, v, ylTMonomial]]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (s := Set.range v) ⟨(Fin.elim0, 1), rfl⟩)
    · have h10 : (1 : YokonumaLikeAlgebra R q u hΔ n) = 0 := by
        simpa using ylT_cyclotomic (q := q) (u := u) (hΔ := hΔ) ⟨0, Nat.pos_of_ne_zero hn⟩
      rw [eq_top_iff]; intro x _
      rw [show x = 0 by rw [← mul_one x, h10, mul_zero]]; exact Submodule.zero_mem _
  · have : NeZero r := ⟨hr⟩
    let polySub : Subalgebra R (YokonumaLikeAlgebra R q u hΔ n) :=
      Algebra.adjoin R (Set.range (ylT q u hΔ (n := n)))
    have hpoly_comm : ∀ {x y : YokonumaLikeAlgebra R q u hΔ n},
        x ∈ polySub → y ∈ polySub → x * y = y * x := by
      intro x y hx hy
      have ht : ∀ i : Fin n, Commute (ylT q u hΔ i) y := fun i ↦ by
        induction hy using Algebra.adjoin_induction with
        | mem _ hz => rcases hz with ⟨j, rfl⟩; exact ylT_comm i j
        | algebraMap c => exact (Algebra.commutes c (ylT q u hΔ i)).symm
        | add _ _ _ _ iha ihb => exact iha.add_right ihb
        | mul _ _ _ _ iha ihb => exact iha.mul_right ihb
      refine Commute.eq ?_
      induction hx using Algebra.adjoin_induction with
      | mem _ hz => rcases hz with ⟨i, rfl⟩; exact ht i
      | algebraMap c => exact Algebra.commutes c y
      | add _ _ _ _ iha ihb => exact iha.add_left ihb
      | mul _ _ _ _ iha ihb => exact iha.mul_left ihb
    let _ : CommRing ↥polySub :=
      { polySub.toRing with mul_comm := fun a b ↦ Subtype.ext (hpoly_comm a.2 b.2) }
    have hylT_mem : ∀ i : Fin n, ylT q u hΔ i ∈ polySub := fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
    have haeval_mem : ∀ (i : Fin n) (P : R[X]), Polynomial.aeval (ylT q u hΔ i) P ∈ polySub := by
      intro i P
      induction P using Polynomial.induction_on' with
      | add _ _ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | monomial m c =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem (hylT_mem i) m)
    have hylE_mem : ∀ i : Fin (n - 1), ylE q u hΔ i ∈ polySub := fun i ↦ by
      rw [ylE_eq_sum_ylB]
      refine sum_mem fun k _ ↦ ?_
      rw [ylB_eq_list_prod]
      exact list_prod_mem fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact haeval_mem m _
    let ylTMonSub : (Fin n → Fin r) → ↥polySub := fun c ↦
      ∏ i : Fin n, (⟨ylT q u hΔ i, hylT_mem i⟩ : ↥polySub) ^ (c i : ℕ)
    have hylTMonSub_coe : ∀ c : Fin n → Fin r,
        (ylTMonSub c : YokonumaLikeAlgebra R q u hΔ n) = ylTMonomial q u hΔ c := fun c ↦ by
      change (polySub.val) (∏ i : Fin n, (⟨ylT q u hΔ i, hylT_mem i⟩ : ↥polySub) ^ (c i : ℕ)) = _
      rw [prod_fin_eq_list_finRange_prod_pres, map_list_prod, List.map_map]; rfl
    let P : Submodule R (YokonumaLikeAlgebra R q u hΔ n) :=
      Submodule.span R (Set.range (ylTMonomial (R := R) q u hΔ (n := n)))
    have h1P : (1 : YokonumaLikeAlgebra R q u hΔ n) ∈ P := by
      have h0 : ylTMonomial (R := R) q u hΔ (fun _ : Fin n ↦ (0 : Fin r)) = 1 := by
        rw [ylTMonomial]
        exact List.prod_eq_one fun x hx ↦ by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp
      rw [← h0]; exact Submodule.subset_span ⟨fun _ ↦ 0, rfl⟩
    have hylT_mul_P : ∀ (i : Fin n), ∀ z ∈ P, ylT q u hΔ i * z ∈ P := fun i ↦
      mul_mem_span_range fun c ↦ by
        let rest : ↥polySub := ∏ m ∈ Finset.univ.erase i,
          (⟨ylT q u hΔ m, hylT_mem m⟩ : ↥polySub) ^ (c m : ℕ)
        have hstep : ylT q u hΔ i * ylTMonomial q u hΔ c =
            (rest : YokonumaLikeAlgebra R q u hΔ n) * ylT q u hΔ i ^ ((c i : ℕ) + 1) := by
          rw [← hylTMonSub_coe]
          have hsub : (⟨ylT q u hΔ i, hylT_mem i⟩ : ↥polySub) * ylTMonSub c =
              rest * (⟨ylT q u hΔ i, hylT_mem i⟩ : ↥polySub) ^ ((c i : ℕ) + 1) := by
            dsimp only [ylTMonSub, rest]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun m ↦ (⟨ylT q u hΔ m, hylT_mem m⟩ : ↥polySub) ^ (c m : ℕ)) (Finset.mem_univ i),
              pow_succ']
            ring
          simpa using congrArg polySub.val hsub
        have hrecombine : ∀ d : Fin r,
            (rest : YokonumaLikeAlgebra R q u hΔ n) * ylT q u hΔ i ^ (d : ℕ) =
              ylTMonomial q u hΔ (Function.update c i d) := fun d ↦ by
          rw [← hylTMonSub_coe]
          have hsub : rest * (⟨ylT q u hΔ i, hylT_mem i⟩ : ↥polySub) ^ (d : ℕ) =
              ylTMonSub (Function.update c i d) := by
            dsimp only [ylTMonSub, rest]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun m ↦ (⟨ylT q u hΔ m, hylT_mem m⟩ : ↥polySub) ^ (Function.update c i d m : ℕ))
              (Finset.mem_univ i), mul_comm]
            congr 1
            · simp
            · exact Finset.prod_congr rfl fun m hm ↦ by
                simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
          simpa using congrArg polySub.val hsub
        rw [hstep]
        by_cases hlt : (c i : ℕ) + 1 < r
        · rw [hrecombine ⟨(c i : ℕ) + 1, hlt⟩]
          exact Submodule.subset_span ⟨Function.update c i ⟨(c i : ℕ) + 1, hlt⟩, rfl⟩
        · rw [show (c i : ℕ) + 1 = r by have := (c i).isLt; omega,
            ylT_pow_r_eq_sum_esymm i, Finset.mul_sum]
          refine Submodule.sum_mem P fun k hk ↦ ?_
          rw [mul_smul_comm]
          refine Submodule.smul_mem P _ ?_
          rw [hrecombine ⟨k, Finset.mem_range.mp hk⟩]
          exact Submodule.subset_span ⟨Function.update c i ⟨k, Finset.mem_range.mp hk⟩, rfl⟩
    have hpoly_sub_P : ∀ {a : YokonumaLikeAlgebra R q u hΔ n}, a ∈ polySub → a ∈ P := by
      intro a ha
      have hmul : ∀ z ∈ P, a * z ∈ P := by
        induction ha using Algebra.adjoin_induction with
        | mem _ hz => rcases hz with ⟨i, rfl⟩; exact hylT_mul_P i
        | algebraMap c => exact fun _ hy ↦ by rw [← Algebra.smul_def]; exact P.smul_mem c hy
        | add _ _ _ _ ihx ihy =>
          exact fun z hz ↦ by rw [add_mul]; exact P.add_mem (ihx z hz) (ihy z hz)
        | mul _ _ _ _ ihx ihy => exact fun z hz ↦ by rw [mul_assoc]; exact ihx _ (ihy z hz)
      simpa using hmul 1 h1P
    let S : Submodule R (YokonumaLikeAlgebra R q u hΔ n) := Submodule.span R (Set.range v)
    have hpoly_mul_gw : ∀ {a : YokonumaLikeAlgebra R q u hΔ n},
        a ∈ polySub → ∀ w : Equiv.Perm (Fin n), a * ylGw q u hΔ w ∈ S := fun ha w ↦
      Submodule.span_induction
        (by rintro _ ⟨c, rfl⟩; exact Submodule.subset_span ⟨(c, w), rfl⟩)
        (by rw [zero_mul]; exact S.zero_mem)
        (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact S.add_mem hx hy)
        (fun s _ _ hx ↦ by rw [smul_mul_assoc]; exact S.smul_mem s hx) (hpoly_sub_P ha)
    have hylG_push : ∀ (j : Fin (n - 1)) {a : YokonumaLikeAlgebra R q u hΔ n},
        a ∈ polySub → ∃ a' ∈ polySub, ylG q u hΔ j * a = a' * ylG q u hΔ j := by
      intro j a ha
      induction ha using Algebra.adjoin_induction with
      | mem _ hz =>
        rcases hz with ⟨i, rfl⟩
        exact ⟨ylT q u hΔ (transposition j i), hylT_mem _, ylG_mul_ylT j i⟩
      | algebraMap c =>
        exact ⟨algebraMap R _ c, polySub.algebraMap_mem c,
          (Algebra.commutes c (ylG q u hΔ j)).symm⟩
      | add _ _ _ _ ihx ihy =>
        rcases ihx with ⟨x', hx', hxeq⟩; rcases ihy with ⟨y', hy', hyeq⟩
        exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, hxeq, hyeq, add_mul]⟩
      | mul _ _ _ _ ihx ihy =>
        rcases ihx with ⟨x', hx', hxeq⟩; rcases ihy with ⟨y', hy', hyeq⟩
        exact ⟨x' * y', mul_mem hx' hy', by rw [← mul_assoc, hxeq, mul_assoc, hyeq, ← mul_assoc]⟩
    have hylTMon_mem : ∀ c : Fin n → Fin r, ylTMonomial q u hΔ c ∈ polySub := fun c ↦ by
      rw [← hylTMonSub_coe]; exact (ylTMonSub c).2
    refine span_eq_top_of_leftMul_generators hgen
      (by simpa using hpoly_mul_gw (one_mem polySub) 1) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact mul_mem_span_range fun ⟨c, w⟩ ↦ by
        change ylT q u hΔ i * (ylTMonomial q u hΔ c * ylGw q u hΔ w) ∈ S
        rw [← mul_assoc]; exact hpoly_mul_gw (mul_mem (hylT_mem i) (hylTMon_mem c)) w
    · exact mul_mem_span_range fun ⟨c, w⟩ ↦ by
        change ylG q u hΔ j * (ylTMonomial q u hΔ c * ylGw q u hΔ w) ∈ S
        obtain ⟨a', ha', hpush⟩ := hylG_push j (hylTMon_mem c)
        rw [← mul_assoc, hpush, mul_assoc]
        by_cases hd : (permCoxeterSystem n).IsLeftDescent w j
        · rw [mul_reducedWordLift_of_isLeftDescent
            (ylGw_wordProd (q := q) (u := u) (hΔ := hΔ))
            (ylG_mul_self (q := q) (u := u) (hΔ := hΔ)) hd, mul_add, mul_smul_comm, ← mul_assoc]
          exact S.add_mem (hpoly_mul_gw ha' (transposition j * w))
            (S.smul_mem _ (hpoly_mul_gw (mul_mem ha' (hylE_mem j)) w))
        · rw [mul_reducedWordLift_of_not_isLeftDescent
            (ylGw_wordProd (q := q) (u := u) (hΔ := hΔ)) hd]
          exact hpoly_mul_gw ha' (transposition j * w)

private noncomputable def yokonumaLikeHom (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    YokonumaLikeAlgebra R q u hΔ n →ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  ylLift (t q u hΔ) (g q u hΔ) prod_t_sub_u t_comm g_mul_t g_comm g_braid
    (fun i ↦ by
      have he : e q u hΔ i =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
            ((List.finRange n).map fun m ↦
              Polynomial.aeval (t q u hΔ m) (lagrangeBasisPoly u hΔ (k m))).prod := by
        rw [e_def]; exact Finset.sum_congr rfl fun k _ ↦ b_eq_list_prod k
      rw [← he]; exact g_mul_self i)

/-- The $R$-algebra isomorphism between the Yokonuma-Hecke-like presentation and the modified
Ariki-Koike algebra $\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$. -/
noncomputable def yokonumaLikeEquiv (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    YokonumaLikeAlgebra R q u hΔ n ≃ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n := by
  let ψ := yokonumaLikeHom q u hΔ n
  have hψ_t : ∀ i : Fin n, ψ (ylT q u hΔ i) = t q u hΔ i := fun i ↦ ylLift_ylT ..
  have hψ_g : ∀ j : Fin (n - 1), ψ (ylG q u hΔ j) = g q u hΔ j := fun j ↦ ylLift_ylG ..
  have hψ_mon : ∀ c : Fin n → Fin r, ψ (ylTMonomial q u hΔ c) = tMonomial q u hΔ c := fun c ↦ by
    rw [ylTMonomial, map_list_prod, List.map_map, tMonomial_eq_list_prod]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ by simp [hψ_t])
  have hψ_gw : ∀ w : Equiv.Perm (Fin n), ψ (ylGw q u hΔ w) = gw q u hΔ w := fun w ↦ by
    obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced w
    rw [hw, ylGw_wordProd hω, gw_wordProd hω, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ ↦ hψ_g j)
  refine AlgEquiv.ofBijective ψ
    (algHom_bijective_of_maps_span_to_basis ψ
      (fun x : RepIndex r n ↦ ylTMonomial q u hΔ x.1 * ylGw q u hΔ x.2)
      (gMonomialBasis q u hΔ n) span_range_ylMonomialVec fun x ↦ ?_)
  rw [map_mul, hψ_mon, hψ_gw, gMonomialBasis_apply]

@[simp]
theorem yokonumaLikeEquiv_ylT (i : Fin n) :
    yokonumaLikeEquiv q u hΔ n (ylT q u hΔ i) = t q u hΔ i :=
  ylLift_ylT ..

@[simp]
theorem yokonumaLikeEquiv_ylG (j : Fin (n - 1)) :
    yokonumaLikeEquiv q u hΔ n (ylG q u hΔ j) = g q u hΔ j :=
  ylLift_ylG ..

@[simp]
theorem yokonumaLikeEquiv_symm_t (i : Fin n) :
    (yokonumaLikeEquiv q u hΔ n).symm (t q u hΔ i) = ylT q u hΔ i := by
  rw [← yokonumaLikeEquiv_ylT (q := q) (u := u) (hΔ := hΔ) i, AlgEquiv.symm_apply_apply]

@[simp]
theorem yokonumaLikeEquiv_symm_g (j : Fin (n - 1)) :
    (yokonumaLikeEquiv q u hΔ n).symm (g q u hΔ j) = ylG q u hΔ j := by
  rw [← yokonumaLikeEquiv_ylG (q := q) (u := u) (hΔ := hΔ) j, AlgEquiv.symm_apply_apply]

/-- Two $R$-algebra homomorphisms out of $\mathcal{H}_{n,r}$ agreeing on all $t_i$ and $g_j$ are
equal. -/
theorem algHom_ext_t_g {A : Type*} [Ring A] [Algebra R A]
    {F G : ModifiedArikiKoikeAlgebra R q u hΔ n →ₐ[R] A}
    (ht : ∀ i : Fin n, F (t q u hΔ i) = G (t q u hΔ i))
    (hg : ∀ j : Fin (n - 1), F (g q u hΔ j) = G (g q u hΔ j)) : F = G := by
  have hcomp : F.comp (yokonumaLikeEquiv q u hΔ n).toAlgHom =
      G.comp (yokonumaLikeEquiv q u hΔ n).toAlgHom := by
    apply ylHom_ext
    · intro i; simp [ht i]
    · intro j; simp [hg j]
  refine AlgHom.ext fun x ↦ ?_
  have hx := congrArg (fun H ↦ H ((yokonumaLikeEquiv q u hΔ n).symm x)) hcomp
  simpa using hx

end YokonumaLikeAPI

end YokonumaLikePresentation

section AntiInvolution

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

private theorem aeval_op_eq_op_aeval {A : Type*} [Ring A] [Algebra R A] (x : A) (P : R[X]) :
    Polynomial.aeval (MulOpposite.op x) P = MulOpposite.op (Polynomial.aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial m c =>
    simp [Polynomial.aeval_monomial, MulOpposite.op_mul, MulOpposite.op_pow, Algebra.commutes]

private theorem list_prod_op_of_mem_polySubalgebra
    (l : List (ModifiedArikiKoikeAlgebra R q u hΔ n))
    (hl : ∀ x ∈ l, x ∈ polySubalgebra q u hΔ n) :
    (l.map MulOpposite.op).prod = MulOpposite.op l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ polySubalgebra q u hΔ n := hl a (by simp)
    have ht : t.prod ∈ polySubalgebra q u hΔ n :=
      list_prod_mem fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.prod_cons, List.prod_cons,
      ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx), ← MulOpposite.op_mul,
      mul_comm_of_mem_polySubalgebra ht ha]

private noncomputable def antiHom (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) :
    ModifiedArikiKoikeAlgebra R q u hΔ n →ₐ[R] (ModifiedArikiKoikeAlgebra R q u hΔ n)ᵐᵒᵖ :=
  (ylLift (fun i ↦ MulOpposite.op (t q u hΔ i)) (fun j ↦ MulOpposite.op (g q u hΔ j))
    (fun i ↦ by
      rw [show ((List.finRange r).map fun m ↦
          MulOpposite.op (t q u hΔ i) - algebraMap R _ (u m)) =
          ((List.finRange r).map fun m ↦ t q u hΔ i - algebraMap R _ (u m)).map MulOpposite.op by
        rw [List.map_map]; exact List.map_congr_left fun _ _ ↦ rfl,
        list_prod_op_of_mem_polySubalgebra]
      · rw [prod_t_sub_u, MulOpposite.op_zero]
      · intro _ hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        exact sub_mem (t_mem_polySubalgebra i) (Subalgebra.algebraMap_mem _ (u m)))
    (fun i j ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, t_comm])
    (fun j i ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, g_mul_t]
      have hinv : transposition j (transposition j i) = i := by
        have := Equiv.Perm.mul_apply (transposition j) (transposition j) i
        rw [transposition_mul_self] at this; exact this.symm
      rw [hinv])
    (fun h ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, g_comm h])
    (fun h ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc, ← mul_assoc, g_braid h])
    (fun i ↦ by
      have hsum_op :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
            ((List.finRange n).map fun m ↦
              Polynomial.aeval (MulOpposite.op (t q u hΔ m))
                (lagrangeBasisPoly u hΔ (k m))).prod = MulOpposite.op (e q u hΔ i) := by
        rw [e_def, show MulOpposite.op (∑ k ∈ Finset.univ.filter
            (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)), b q u hΔ k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
              MulOpposite.op (b q u hΔ k) from map_sum MulOpposite.opAddEquiv _ _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((List.finRange n).map fun m ↦
            Polynomial.aeval (MulOpposite.op (t q u hΔ m)) (lagrangeBasisPoly u hΔ (k m))) =
            ((List.finRange n).map fun m ↦
              Polynomial.aeval (t q u hΔ m) (lagrangeBasisPoly u hΔ (k m))).map MulOpposite.op by
          rw [List.map_map]; exact List.map_congr_left fun m _ ↦ aeval_op_eq_op_aeval _ _,
          list_prod_op_of_mem_polySubalgebra, ← b_eq_list_prod]
        intro _ hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        exact aeval_t_mem_polySubalgebra m _
      rw [hsum_op, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul,
        ← MulOpposite.op_one, ← MulOpposite.op_add, g_mul_e, g_mul_self])).comp
    (yokonumaLikeEquiv q u hΔ n).symm.toAlgHom

private theorem antiHom_t (i : Fin n) :
    antiHom q u hΔ n (t q u hΔ i) = MulOpposite.op (t q u hΔ i) := by simp [antiHom]

private theorem antiHom_g (j : Fin (n - 1)) :
    antiHom q u hΔ n (g q u hΔ j) = MulOpposite.op (g q u hΔ j) := by simp [antiHom]

/-- The $R$-algebra anti-involution of $\mathcal{H}_{n,r}$ fixing every generator $t_i$ and
$g_j$, represented as an $R$-algebra isomorphism
$\mathcal{H}_{n,r} \xrightarrow{\sim} \mathcal{H}_{n,r}^{\mathrm{op}}$. -/
noncomputable def antiInvolution (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) :
    ModifiedArikiKoikeAlgebra R q u hΔ n ≃ₐ[R] (ModifiedArikiKoikeAlgebra R q u hΔ n)ᵐᵒᵖ := by
  let F := antiHom q u hΔ n
  let Finv : (ModifiedArikiKoikeAlgebra R q u hΔ n)ᵐᵒᵖ →ₐ[R]
      ModifiedArikiKoikeAlgebra R q u hΔ n :=
    { toFun := fun x ↦ (F x.unop).unop
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun c ↦ by simp [AlgHom.commutes] }
  have hleft : Finv.comp F = AlgHom.id R (ModifiedArikiKoikeAlgebra R q u hΔ n) := by
    apply algHom_ext_t_g
    · intro i; simp [Finv, F, antiHom_t]
    · intro j; simp [Finv, F, antiHom_g]
  refine AlgEquiv.ofAlgHom F Finv ?_ hleft
  refine AlgHom.ext fun x ↦ ?_
  have hx := congrArg (fun H ↦ H x.unop) hleft
  simpa [Finv, F] using congrArg MulOpposite.op hx

@[simp]
theorem antiInvolution_t (i : Fin n) :
    antiInvolution q u hΔ n (t q u hΔ i) = MulOpposite.op (t q u hΔ i) := antiHom_t i

@[simp]
theorem antiInvolution_g (j : Fin (n - 1)) :
    antiInvolution q u hΔ n (g q u hΔ j) = MulOpposite.op (g q u hΔ j) := antiHom_g j

/-- Involutivity of `antiInvolution`: applying the anti-involution twice is the identity. -/
theorem antiInvolution_involutive (x : ModifiedArikiKoikeAlgebra R q u hΔ n) :
    (antiInvolution q u hΔ n (antiInvolution q u hΔ n x).unop).unop = x :=
  (antiInvolution q u hΔ n).symm_apply_apply x

private theorem list_prod_map_op {A : Type*} [Monoid A] (l : List A) :
    (l.map MulOpposite.op).prod = MulOpposite.op l.reverse.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, ← MulOpposite.op_mul, List.reverse_cons,
      List.prod_append, List.prod_singleton]

/-- Action of `antiInvolution` on Matsumoto elements: $g_w \mapsto g_{w^{-1}}^{\mathrm{op}}$. -/
theorem antiInvolution_gw (w : Equiv.Perm (Fin n)) :
    antiInvolution q u hΔ n (gw q u hΔ w) = MulOpposite.op (gw q u hΔ w⁻¹) := by
  obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced w
  have hrev_prod : (permCoxeterSystem n).wordProd ω.reverse = w⁻¹ := by
    rw [CoxeterSystem.wordProd_reverse, ← hw]
  have hrev_red : (permCoxeterSystem n).IsReduced ω.reverse := by
    rw [CoxeterSystem.IsReduced, hrev_prod, (permCoxeterSystem n).length_inv, List.length_reverse,
      ← hω.eq, ← hw]
  conv_lhs => rw [hw, gw_wordProd hω]
  conv_rhs => rw [← hrev_prod, gw_wordProd hrev_red]
  rw [map_list_prod, List.map_map]
  have hmap : ω.map (antiInvolution q u hΔ n ∘ g q u hΔ) =
      (ω.map (g q u hΔ)).map MulOpposite.op := by
    rw [List.map_map]; exact List.map_congr_left fun j _ ↦ antiInvolution_g j
  rw [hmap, list_prod_map_op, List.map_reverse]

end AntiInvolution

section CyclotomicSpecialization

/-- General cyclotomic formula for the idempotent $e_i$ whenever $u_k^r = 1$ for all $k$ and $r$
is invertible in $R$. -/
theorem e_eq_cyclotomic_sum_of_pow_eq_one {R : Type*} [CommRing R] {r : ℕ}
    (hr : IsUnit (r : R)) {q : Rˣ} {u : Fin r → R} (hu : ∀ k : Fin r, u k ^ r = 1)
    (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (i : Fin (n - 1)) :
    e q u hΔ i =
      (↑hr.unit⁻¹ : R) •
        ∑ s : Fin r, t q u hΔ (strand i) ^ (s : ℕ) * t q u hΔ (strandSucc i) ^ (r - (s : ℕ)) := by
  let P : MvPolynomial (Fin n) R :=
    (↑hr.unit⁻¹ : R) •
      ∑ s : Fin r, MvPolynomial.X (strand i) ^ (s : ℕ) *
        MvPolynomial.X (strandSucc i) ^ (r - (s : ℕ))
  have hP_eval : polyEvalHom q u hΔ n P =
      (↑hr.unit⁻¹ : R) •
        ∑ s : Fin r,
          t q u hΔ (strand i) ^ (s : ℕ) * t q u hΔ (strandSucc i) ^ (r - (s : ℕ)) := by simp [P]
  rw [← hP_eval, polyEvalHom_eq_sum_b, e_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have haeval : MvPolynomial.aeval (u ∘ k) P =
      if k (strand i) = k (strandSucc i) then 1 else 0 := by
    dsimp only [P]; rw [map_smul, map_sum, smul_eq_mul]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, Function.comp_apply]
    by_cases heq : k (strand i) = k (strandSucc i)
    · simp only [heq, ↓reduceIte]
      have hterm : ∀ s : Fin r,
          u (k (strandSucc i)) ^ (s : ℕ) * u (k (strandSucc i)) ^ (r - (s : ℕ)) = 1 := fun s ↦ by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt), hu]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp
    · simp only [heq, ↓reduceIte]
      let a : R := u (k (strand i))
      let b₀ : R := u (k (strandSucc i))
      have hsum_zero : ∑ s : Fin r, a ^ (s : ℕ) * b₀ ^ (r - (s : ℕ)) = 0 := by
        have hunit : IsUnit (a - b₀) := isUnit_sub_of_isUnit_vandermondeDet hΔ heq
        have htele : (a - b₀) * ∑ s : Fin r, a ^ (s : ℕ) * b₀ ^ (r - (s : ℕ)) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun s ↦ a ^ s * b₀ ^ (r - s)), Finset.mul_sum]
          let f : ℕ → R := fun s ↦ a ^ s * b₀ ^ (r + 1 - s)
          have hsub : ∀ s ∈ Finset.range r,
              (a - b₀) * (a ^ s * b₀ ^ (r - s)) = f (s + 1) - f s := fun s hs ↦ by
            have hsr : s < r := Finset.mem_range.mp hs
            dsimp only [f]
            rw [show r + 1 - (s + 1) = r - s by omega, show r + 1 - s = (r - s) + 1 by omega,
              pow_succ', pow_succ]; ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_range_sub f r]
          dsimp only [f]
          rw [Nat.add_sub_cancel_left, pow_one, pow_zero, one_mul, Nat.sub_zero, pow_succ',
            hu (k (strand i)), hu (k (strandSucc i)), one_mul, mul_one, sub_self]
        exact hunit.mul_right_eq_zero.mp htele
      rw [hsum_zero, mul_zero]
  rw [haeval]; split_ifs <;> simp

/-- Cyclotomic specialization identity for the idempotent $e_i$: when $\zeta \in R$ is a primitive
$r$-th root of unity, $r \in R^\times$, and $u_k = \zeta^{k+1}$ for $k \in \mathrm{Fin}\ r$, we
have $e_i = r^{-1} \sum_{s=0}^{r-1} t_i^s t_{i+1}^{r-s}$. -/
theorem e_eq_cyclotomic_sum {R : Type*} [CommRing R] {r : ℕ}
    (hr : IsUnit (r : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ r)
    {q : Rˣ} {u : Fin r → R} (hu : ∀ k : Fin r, u k = ζ ^ ((k : ℕ) + 1))
    (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (i : Fin (n - 1)) :
    e q u hΔ i =
      (↑hr.unit⁻¹ : R) •
        ∑ s : Fin r, t q u hΔ (strand i) ^ (s : ℕ) * t q u hΔ (strandSucc i) ^ (r - (s : ℕ)) := by
  refine e_eq_cyclotomic_sum_of_pow_eq_one hr (fun k ↦ ?_) hΔ i
  rw [hu k, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- Counterexample refuting the misprinted cyclotomic formula
$e_i = \frac{1}{r} \sum_{s=0}^{r-1} t_i^s t_i^{r-s}$ (with $t_i$ repeated instead of $t_{i+1}$)
over $\mathbb{C}[q, q^{-1}]$ for $n = 2, r = 2$ and $u_k = e^{2\pi i (k+1)/2}$. -/
theorem cyclotomic_e_typo_counterexample :
    let q : (LaurentPolynomial ℂ)ˣ :=
      ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
        by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
    let u : Fin 2 → LaurentPolynomial ℂ :=
      fun k ↦ LaurentPolynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) + 1) / 2))
    have hΔ : IsUnit (vandermondeDet u) := by
      have hu0 : u 0 = LaurentPolynomial.C (-1 : ℂ) := by
        dsimp only [u]; congr 1
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((0 : Fin 2) : ℕ) + 1) / 2 =
            Real.pi * Complex.I by norm_num; ring, Complex.exp_pi_mul_I]
      have hu1 : u 1 = LaurentPolynomial.C (1 : ℂ) := by
        dsimp only [u]; congr 1
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((1 : Fin 2) : ℕ) + 1) / 2 =
            2 * Real.pi * Complex.I by norm_num, Complex.exp_two_pi_mul_I]
      have hdet : vandermondeDet u = LaurentPolynomial.C (2 : ℂ) := by
        rw [vandermondeDet_eq_prod, Fin.prod_univ_two,
          show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide,
          Finset.prod_singleton, Finset.prod_empty, mul_one, hu0, hu1, ← map_sub]
        norm_num
      rw [hdet]
      exact (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map LaurentPolynomial.C
    e q u hΔ (n := 2) 0 ≠
      (LaurentPolynomial.C (2 : ℂ)⁻¹) •
        ∑ s : Fin 2, t q u hΔ (n := 2) 0 ^ (s : ℕ) * t q u hΔ (n := 2) 0 ^ (2 - (s : ℕ)) := by
  intro q u hΔ heq
  have hu0 : u 0 = LaurentPolynomial.C (-1 : ℂ) := by
    dsimp only [u]; congr 1
    rw [show (2 : ℂ) * Real.pi * Complex.I * (((0 : Fin 2) : ℕ) + 1) / 2 =
        Real.pi * Complex.I by norm_num; ring, Complex.exp_pi_mul_I]
  let k₀ : Fin 2 → Fin 2 := ![0, 1]
  have hrep := congrFun (LinearMap.congr_fun
    (congrArg (regularRep q u hΔ 2) heq) (fun _ ↦ (1 : LaurentPolynomial ℂ))) (k₀, 1)
  have hlhs : regularRep q u hΔ 2 (e q u hΔ (n := 2) 0) (fun _ ↦ 1) (k₀, 1) = 0 := by
    rw [e_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [regularRep_b_apply, mul_one]
    have hne : k ≠ k₀ := fun h ↦ by
      subst h; have hsame := (Finset.mem_filter.mp hk).2
      rw [show strand (n := 2) 0 = 0 from Fin.ext (val_strand (n := 2) 0),
        show strandSucc (n := 2) 0 = 1 from Fin.ext (val_strandSucc (n := 2) 0)] at hsame
      exact (by decide : (0 : Fin 2) ≠ 1) hsame
    simp [hne]
  have hrhs : regularRep q u hΔ 2
      ((LaurentPolynomial.C (2 : ℂ)⁻¹) •
        ∑ s : Fin 2, t q u hΔ (n := 2) 0 ^ (s : ℕ) * t q u hΔ (n := 2) 0 ^ (2 - (s : ℕ)))
      (fun _ ↦ 1) (k₀, 1) = 1 := by
    have hpow : ∀ m : ℕ, regularRep q u hΔ 2 (t q u hΔ (n := 2) 0 ^ m)
        (fun _ ↦ 1) (k₀, 1) = u (k₀ 0) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, regularRep_t_apply, ih, pow_succ']
    have hterm : ∀ s : Fin 2, regularRep q u hΔ 2
        (t q u hΔ (n := 2) 0 ^ (s : ℕ) * t q u hΔ (n := 2) 0 ^ (2 - (s : ℕ)))
        (fun _ ↦ 1) (k₀, 1) = 1 := fun s ↦ by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt), hpow]
      change u 0 ^ 2 = 1; rw [hu0, ← map_pow]; norm_num
    rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
      Finset.sum_apply, Finset.sum_congr rfl fun s _ ↦ hterm s]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul, Nat.cast_ofNat]
    rw [(map_ofNat LaurentPolynomial.C 2).symm, ← map_mul]; norm_num
  rw [hlhs, hrhs] at hrep; exact zero_ne_one hrep

end CyclotomicSpecialization

section ParamFreePresentation

/-- Generator index type for the parameter-free presentation: `Sum.inl k` represents $b_k$
($k \in [1, r]^n$) and `Sum.inr i` represents $g_i$ ($i \in [1, n - 1]$). -/
abbrev ParamFreeGen (r n : ℕ) : Type := (Fin n → Fin r) ⊕ Fin (n - 1)

/-- Free-algebra lift of $e_i = \sum_{k_i = k_{i+1}} b_k$ in the parameter-free presentation. -/
def pfFreeE (R : Type*) [CommRing R] (r n : ℕ) (i : Fin (n - 1)) :
    FreeAlgebra R (ParamFreeGen r n) :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
    FreeAlgebra.ι R (Sum.inl k)

theorem pfFreeE_def (R : Type*) [CommRing R] (r n : ℕ) (i : Fin (n - 1)) :
    pfFreeE R r n i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        FreeAlgebra.ι R (Sum.inl k) := by
  rfl

/-- Defining relations of the parameter-free presentation on generators $b_k$ and $g_i$. -/
inductive ParamFreeRel (R : Type*) [CommRing R] (q : Rˣ) (r n : ℕ) :
    FreeAlgebra R (ParamFreeGen r n) → FreeAlgebra R (ParamFreeGen r n) → Prop
  | g_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ParamFreeRel R q r n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | g_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      ParamFreeRel R q r n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
  | g_quad (i : Fin (n - 1)) :
      ParamFreeRel R q r n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr i))
        (1 + ((q : R) - ↑q⁻¹) • (pfFreeE R r n i * FreeAlgebra.ι R (Sum.inr i)))
  | b_mul (k k' : Fin n → Fin r) :
      ParamFreeRel R q r n
        (FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inl k'))
        (if k = k' then FreeAlgebra.ι R (Sum.inl k) else 0)
  | g_b (i : Fin (n - 1)) (k : Fin n → Fin r) :
      ParamFreeRel R q r n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl k))
        (FreeAlgebra.ι R (Sum.inl (placePerm (transposition i) k)) * FreeAlgebra.ι R (Sum.inr i))
  | sum_b :
      ParamFreeRel R q r n (∑ k : Fin n → Fin r, FreeAlgebra.ι R (Sum.inl k)) 1

/-- The $R$-algebra defined by the parameter-free presentation on generators
$b_{k_1, \ldots, k_n}$ and $g_1, \ldots, g_{n-1}$. -/
@[expose] def ParamFreeAlgebra (R : Type*) [CommRing R] (q : Rˣ) (r n : ℕ) : Type _ :=
  RingQuot (ParamFreeRel R q r n)

section ParamFreeAPI

variable {R : Type*} [CommRing R] {q : Rˣ} {r n : ℕ}

/-- Ring structure on `ParamFreeAlgebra`. -/
instance instRingParamFreeAlgebra : Ring (ParamFreeAlgebra R q r n) :=
  inferInstanceAs (Ring (RingQuot (ParamFreeRel R q r n)))

/-- Inhabited structure on `ParamFreeAlgebra`. -/
instance instInhabitedParamFreeAlgebra : Inhabited (ParamFreeAlgebra R q r n) :=
  inferInstanceAs (Inhabited (RingQuot (ParamFreeRel R q r n)))

/-- Canonical $R$-algebra structure on `ParamFreeAlgebra`. -/
instance instAlgebraParamFreeAlgebra : Algebra R (ParamFreeAlgebra R q r n) :=
  inferInstanceAs (Algebra R (RingQuot (ParamFreeRel R q r n)))

/-- Quotient $R$-algebra homomorphism from the free algebra onto `ParamFreeAlgebra`. -/
def pfMkAlgHom (q : Rˣ) (r n : ℕ) :
    FreeAlgebra R (ParamFreeGen r n) →ₐ[R] ParamFreeAlgebra R q r n :=
  RingQuot.mkAlgHom R (ParamFreeRel R q r n)

theorem pfMkAlgHom_surjective : Function.Surjective (pfMkAlgHom q r n) :=
  RingQuot.mkAlgHom_surjective R (ParamFreeRel R q r n)

theorem pfMkAlgHom_rel {x y : FreeAlgebra R (ParamFreeGen r n)} (h : ParamFreeRel R q r n x y) :
    pfMkAlgHom q r n x = pfMkAlgHom q r n y :=
  RingQuot.mkAlgHom_rel R h

/-- Idempotent generator $b_k$ in `ParamFreeAlgebra`. -/
def pfB (q : Rˣ) {r n : ℕ} (k : Fin n → Fin r) : ParamFreeAlgebra R q r n :=
  pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inl k))

theorem pfB_def (k : Fin n → Fin r) :
    pfB q k = pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inl k)) := by rfl

@[simp]
theorem pfMkAlgHom_ι_inl (k : Fin n → Fin r) :
    pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inl k)) = pfB q k := by rfl

/-- Braid-type generator $g_i$ in `ParamFreeAlgebra`. -/
def pfG (q : Rˣ) (r : ℕ) {n : ℕ} (i : Fin (n - 1)) : ParamFreeAlgebra R q r n :=
  pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inr i))

theorem pfG_def (i : Fin (n - 1)) :
    pfG q r i = pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inr i)) := by rfl

@[simp]
theorem pfMkAlgHom_ι_inr (i : Fin (n - 1)) :
    pfMkAlgHom q r n (FreeAlgebra.ι R (Sum.inr i)) = pfG q r i := by rfl

/-- Idempotent element $e_i = \sum_{k_i = k_{i+1}} b_k$ in `ParamFreeAlgebra`. -/
def pfE (q : Rˣ) (r : ℕ) {n : ℕ} (i : Fin (n - 1)) : ParamFreeAlgebra R q r n :=
  pfMkAlgHom q r n (pfFreeE R r n i)

theorem pfE_def (i : Fin (n - 1)) :
    pfE q r i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        pfB q k := by
  rw [pfE, pfFreeE_def, map_sum]; rfl

/-- Distant commutation $g_i g_j = g_j g_i$ ($|i - j| > 1$) in `ParamFreeAlgebra`. -/
theorem pfG_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    pfG q r i * pfG q r j = pfG q r j * pfG q r i := by
  simpa [map_mul] using pfMkAlgHom_rel (ParamFreeRel.g_comm (q := q) (r := r) h)

/-- Braid relation $g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1}$ in `ParamFreeAlgebra`. -/
theorem pfG_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    pfG q r i * pfG q r j * pfG q r i = pfG q r j * pfG q r i * pfG q r j := by
  simpa [map_mul] using pfMkAlgHom_rel (ParamFreeRel.g_braid (q := q) (r := r) h)

/-- Quadratic relation $g_i^2 = 1 + (q - q^{-1}) e_i g_i$ in `ParamFreeAlgebra`. -/
theorem pfG_mul_self (i : Fin (n - 1)) :
    pfG q r i * pfG q r i = 1 + ((q : R) - ↑q⁻¹) • (pfE q r i * pfG q r i) := by
  simpa [map_mul, map_add, map_smul, pfE] using
    pfMkAlgHom_rel (ParamFreeRel.g_quad (q := q) (r := r) i)

/-- Orthogonal idempotent relation $b_k b_{k'} = \delta_{k, k'} b_k$ in `ParamFreeAlgebra`. -/
theorem pfB_mul_pfB (k k' : Fin n → Fin r) :
    pfB q k * pfB q k' = if k = k' then pfB q k else 0 := by
  have h := pfMkAlgHom_rel (ParamFreeRel.b_mul (q := q) (r := r) k k')
  rw [map_mul] at h
  split_ifs at h ⊢ <;> simpa using h

/-- Permutation relation $g_i b_k = b_{s_i \cdot k} g_i$ in `ParamFreeAlgebra`. -/
theorem pfG_mul_pfB (i : Fin (n - 1)) (k : Fin n → Fin r) :
    pfG q r i * pfB q k = pfB q (placePerm (transposition i) k) * pfG q r i := by
  simpa [map_mul] using pfMkAlgHom_rel (ParamFreeRel.g_b (q := q) (r := r) i k)

/-- Partition of unity $\sum_k b_k = 1$ in `ParamFreeAlgebra`. -/
theorem sum_pfB : ∑ k : Fin n → Fin r, pfB q k = 1 := by
  simpa [map_sum] using pfMkAlgHom_rel (ParamFreeRel.sum_b (q := q) (r := r) (n := n))

/-- Universal $R$-algebra homomorphism out of `ParamFreeAlgebra`. -/
noncomputable def pfLift {A : Type*} [Ring A] [Algebra R A]
    (fb : (Fin n → Fin r) → A) (fg : Fin (n - 1) → A)
    (hgcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fg i * fg j = fg j * fg i)
    (hgbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fg i * fg j * fg i = fg j * fg i * fg j)
    (hgquad : ∀ i : Fin (n - 1),
      fg i * fg i = 1 + ((q : R) - ↑q⁻¹) •
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
          fb k) * fg i))
    (hbmul : ∀ k k' : Fin n → Fin r, fb k * fb k' = if k = k' then fb k else 0)
    (hgb : ∀ (i : Fin (n - 1)) (k : Fin n → Fin r),
      fg i * fb k = fb (placePerm (transposition i) k) * fg i)
    (hsumb : ∑ k : Fin n → Fin r, fb k = 1) :
    ParamFreeAlgebra R q r n →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim fb fg), by
      intro x y hrel
      cases hrel with
      | g_comm h => simpa [map_mul] using hgcomm h
      | g_braid h => simpa [map_mul] using hgbraid h
      | g_quad i =>
        simp only [map_mul, map_add, map_one, map_smul, pfFreeE_def, map_sum,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hgquad i
      | b_mul k k' =>
        rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
          Sum.elim_inl]
        split_ifs with hkk' <;> simpa [hkk'] using hbmul k k'
      | g_b i k => simpa [map_mul] using hgb i k
      | sum_b => simpa [map_sum] using hsumb⟩

@[simp]
theorem pfLift_pfB {A : Type*} [Ring A] [Algebra R A]
    (fb : (Fin n → Fin r) → A) (fg : Fin (n - 1) → A)
    (hgcomm hgbraid hgquad hbmul hgb hsumb) (k : Fin n → Fin r) :
    pfLift fb fg hgcomm hgbraid hgquad hbmul hgb hsumb (pfB q k) = fb k :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

@[simp]
theorem pfLift_pfG {A : Type*} [Ring A] [Algebra R A]
    (fb : (Fin n → Fin r) → A) (fg : Fin (n - 1) → A)
    (hgcomm hgbraid hgquad hbmul hgb hsumb) (i : Fin (n - 1)) :
    pfLift fb fg hgcomm hgbraid hgquad hbmul hgb hsumb (pfG q r i) = fg i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

/-- Two $R$-algebra homomorphisms out of `ParamFreeAlgebra` agreeing on all $b_k$ and $g_i$ are
equal. -/
@[ext]
theorem pfHom_ext {A : Type*} [Ring A] [Algebra R A]
    {F G : ParamFreeAlgebra R q r n →ₐ[R] A}
    (hb : ∀ k : Fin n → Fin r, F (pfB q k) = G (pfB q k))
    (hg : ∀ i : Fin (n - 1), F (pfG q r i) = G (pfG q r i)) : F = G := by
  apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; ext x
  cases x with
  | inl k => exact hb k
  | inr i => exact hg i

/-- Reduced-word Matsumoto element $g_w$ in `ParamFreeAlgebra`. -/
noncomputable def pfGw (q : Rˣ) (r : ℕ) {n : ℕ} :
    Equiv.Perm (Fin n) → ParamFreeAlgebra R q r n :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (pfG q r)
    (braidWord_eq_of_comm_braid (pfG q r) pfG_comm pfG_braid)).choose

theorem pfGw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    pfGw q r ((permCoxeterSystem n).wordProd ω) = (ω.map (pfG q r)).prod :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (pfG q r)
    (braidWord_eq_of_comm_braid (pfG q r) pfG_comm pfG_braid)).choose_spec.1 ω hω

@[simp]
theorem pfGw_one : pfGw q r (1 : Equiv.Perm (Fin n)) = 1 :=
  reducedWordLift_one (pfGw_wordProd (q := q) (r := r))

@[simp]
theorem pfGw_transposition (i : Fin (n - 1)) : pfGw q r (transposition i) = pfG q r i :=
  reducedWordLift_transposition (pfGw_wordProd (q := q) (r := r)) i

theorem pfGw_mul_of_length_add {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    pfGw q r (v * w) = pfGw q r v * pfGw q r w :=
  reducedWordLift_mul_of_length_add (pfGw_wordProd (q := q) (r := r)) h

private theorem span_range_pfIdempotentVec :
    Submodule.span R (Set.range fun x : RepIndex r n ↦ pfB q x.1 * pfGw q r x.2) = ⊤ := by
  let v : RepIndex r n → ParamFreeAlgebra R q r n := fun x ↦ pfB q x.1 * pfGw q r x.2
  let S : Submodule R (ParamFreeAlgebra R q r n) := Submodule.span R (Set.range v)
  have h1S : (1 : ParamFreeAlgebra R q r n) ∈ S := by
    rw [← sum_pfB (q := q) (r := r) (n := n)]
    refine Submodule.sum_mem S fun k _ ↦ ?_
    have hk : pfB q k = v (k, 1) := by simp [v]
    rw [hk]; exact Submodule.subset_span ⟨(k, 1), rfl⟩
  have hgen : Algebra.adjoin R
      (Set.range (pfB q (r := r) (n := n)) ∪ Set.range (pfG q r (n := n))) = ⊤ :=
    adjoin_range_sum_eq_top (pfMkAlgHom q r n) pfMkAlgHom_surjective
  refine span_eq_top_of_leftMul_generators hgen h1S ?_
  rintro _ (⟨k₀, rfl⟩ | ⟨i, rfl⟩)
  · exact mul_mem_span_range fun ⟨k, w⟩ ↦ by
      change pfB q k₀ * (pfB q k * pfGw q r w) ∈ S
      rw [← mul_assoc, pfB_mul_pfB]
      split_ifs
      · exact Submodule.subset_span ⟨(k₀, w), rfl⟩
      · rw [zero_mul]; exact S.zero_mem
  · exact mul_mem_span_range fun ⟨k, w⟩ ↦ by
      change pfG q r i * (pfB q k * pfGw q r w) ∈ S
      let k' := placePerm (transposition i) k
      rw [← mul_assoc, pfG_mul_pfB, mul_assoc]
      change pfB q k' * (pfG q r i * pfGw q r w) ∈ S
      by_cases hd : (permCoxeterSystem n).IsLeftDescent w i
      · rw [mul_reducedWordLift_of_isLeftDescent
          (pfGw_wordProd (q := q) (r := r)) (pfG_mul_self (q := q) (r := r)) hd,
          mul_add, mul_smul_comm, ← mul_assoc]
        refine S.add_mem (Submodule.subset_span ⟨(k', transposition i * w), rfl⟩)
          (S.smul_mem _ ?_)
        rw [pfE_def, Finset.mul_sum, Finset.sum_mul]
        refine Submodule.sum_mem S fun m _ ↦ ?_
        rw [pfB_mul_pfB]
        split_ifs
        · exact Submodule.subset_span ⟨(k', w), rfl⟩
        · rw [zero_mul]; exact S.zero_mem
      · rw [mul_reducedWordLift_of_not_isLeftDescent (pfGw_wordProd (q := q) (r := r)) hd]
        exact Submodule.subset_span ⟨(k', transposition i * w), rfl⟩

/-- Expansion of the generator $t_i$ in the orthogonal idempotent basis:
$t_i = \sum_{k \in [1, r]^n} u_{k_i} b_k$. -/
theorem t_eq_sum_u_mul_b {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)} (i : Fin n) :
    t q u hΔ i = ∑ k : Fin n → Fin r, u (k i) • b q u hΔ k := by
  simpa using polyEvalHom_eq_sum_b (q := q) (u := u) (hΔ := hΔ) (MvPolynomial.X i)

private noncomputable def paramFreeHom (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    ParamFreeAlgebra R q r n →ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  pfLift (b q u hΔ) (g q u hΔ) g_comm g_braid
    (fun i ↦ by rw [← e_def]; exact g_mul_self i) b_mul_b g_mul_b sum_b

/-- The $R$-algebra isomorphism between the parameter-free presentation `ParamFreeAlgebra` and
the modified Ariki-Koike algebra $\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$. -/
noncomputable def paramFreeEquiv (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    ParamFreeAlgebra R q r n ≃ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n := by
  let φ := paramFreeHom q u hΔ n
  have hφ_b : ∀ k : Fin n → Fin r, φ (pfB q k) = b q u hΔ k := fun k ↦ pfLift_pfB ..
  have hφ_g : ∀ i : Fin (n - 1), φ (pfG q r i) = g q u hΔ i := fun i ↦ pfLift_pfG ..
  have hφ_gw : ∀ w : Equiv.Perm (Fin n), φ (pfGw q r w) = gw q u hΔ w := fun w ↦ by
    obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced w
    rw [hw, pfGw_wordProd hω, gw_wordProd hω, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ ↦ hφ_g j)
  refine AlgEquiv.ofBijective φ
    (algHom_bijective_of_maps_span_to_basis φ
      (fun x : RepIndex r n ↦ pfB q x.1 * pfGw q r x.2)
      (gIdempotentBasis q u hΔ n) span_range_pfIdempotentVec fun x ↦ ?_)
  rw [map_mul, hφ_b, hφ_gw, gIdempotentBasis_apply]

@[simp]
theorem paramFreeEquiv_pfB {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)} (k : Fin n → Fin r) :
    paramFreeEquiv q u hΔ n (pfB q k) = b q u hΔ k := pfLift_pfB ..

@[simp]
theorem paramFreeEquiv_pfG {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)} (i : Fin (n - 1)) :
    paramFreeEquiv q u hΔ n (pfG q r i) = g q u hΔ i := pfLift_pfG ..

@[simp]
theorem paramFreeEquiv_symm_b {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)}
    (k : Fin n → Fin r) :
    (paramFreeEquiv q u hΔ n).symm (b q u hΔ k) = pfB q k := by
  rw [← paramFreeEquiv_pfB (q := q) (u := u) (hΔ := hΔ) k, AlgEquiv.symm_apply_apply]

@[simp]
theorem paramFreeEquiv_symm_g {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)} (i : Fin (n - 1)) :
    (paramFreeEquiv q u hΔ n).symm (g q u hΔ i) = pfG q r i := by
  rw [← paramFreeEquiv_pfG (q := q) (u := u) (hΔ := hΔ) i, AlgEquiv.symm_apply_apply]

end ParamFreeAPI

end ParamFreePresentation

section ParameterIndependence

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Parameter-independence $R$-algebra isomorphism
$\mathcal{H}_{n,r}(R, q, \tilde{u}) \xrightarrow{\sim} \mathcal{H}_{n,r}(R, q, u)$ obtained by
composing the parameter-free presentation isomorphisms for $\tilde{u}$ and $u$. -/
noncomputable def paramIndepEquiv (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) (n : ℕ) :
    ModifiedArikiKoikeAlgebra R q u' hΔ' n ≃ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  (paramFreeEquiv q u' hΔ' n).symm.trans (paramFreeEquiv q u hΔ n)

/-- Unique coefficient vector $a = (a_0, \ldots, a_{r-1}) \in R^r$ solving the Vandermonde linear
system $V(u)^T a = u'$, computed via the adjugate matrix as
$\Delta^{-1} \mathrm{adj}(V(u)^T) u'$. -/
noncomputable def interpCoeffs (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (u' : Fin r → R) : Fin r → R :=
  (↑hΔ.unit⁻¹ : R) • ((Matrix.vandermonde u).adjugate *ᵥ u')

theorem interpCoeffs_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (u' : Fin r → R) :
    interpCoeffs u hΔ u' = (↑hΔ.unit⁻¹ : R) • ((Matrix.vandermonde u).adjugate *ᵥ u') := by rfl

/-- The interpolation coefficient vector satisfies the Vandermonde linear system
$V(u)^T a = u'$. -/
theorem vandermonde_mulVec_interpCoeffs (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (u' : Fin r → R) :
    Matrix.vandermonde u *ᵥ interpCoeffs u hΔ u' = u' := by
  rw [interpCoeffs_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    ← vandermondeDet_def, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hinv : (↑hΔ.unit⁻¹ : R) * vandermondeDet u = 1 := by simp
  rw [hinv, one_smul]

/-- Uniqueness of the solution to $V(u)^T a = u'$ when $\Delta(u) \in R^\times$. -/
theorem eq_interpCoeffs_of_vandermonde_mulVec {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) {a : Fin r → R} (ha : Matrix.vandermonde u *ᵥ a = u') :
    a = interpCoeffs u hΔ u' := by
  have hzero : Matrix.vandermonde u *ᵥ (a - interpCoeffs u hΔ u') = 0 := by
    rw [Matrix.mulVec_sub, ha, vandermonde_mulVec_interpCoeffs, sub_self]
  exact sub_eq_zero.mp (vandermonde_mulVec_eq_zero hΔ hzero)

@[simp]
theorem paramIndepEquiv_b (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) {n : ℕ}
    (k : Fin n → Fin r) :
    paramIndepEquiv q hΔ hΔ' n (b q u' hΔ' k) = b q u hΔ k := by simp [paramIndepEquiv]

@[simp]
theorem paramIndepEquiv_g (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) {n : ℕ}
    (j : Fin (n - 1)) :
    paramIndepEquiv q hΔ hΔ' n (g q u' hΔ' j) = g q u hΔ j := by simp [paramIndepEquiv]

@[simp]
theorem paramIndepEquiv_T (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) {n : ℕ}
    (j : Fin (n - 1)) :
    paramIndepEquiv q hΔ hΔ' n (T q u' hΔ' j) = T q u hΔ j := by
  have hT' : T q u' hΔ' j = g q u' hΔ' j - B' q u' hΔ' (strand j) (strandSucc j) :=
    eq_sub_of_add_eq (g_def j).symm
  have hT : T q u hΔ j = g q u hΔ j - B' q u hΔ (strand j) (strandSucc j) :=
    eq_sub_of_add_eq (g_def j).symm
  have hB' : paramIndepEquiv q hΔ hΔ' n (B' q u' hΔ' (strand j) (strandSucc j)) =
      B' q u hΔ (strand j) (strandSucc j) := by
    rw [B'_def, B'_def, map_neg, map_smul, map_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ paramIndepEquiv_b q hΔ hΔ' k
  rw [hT', hT, map_sub, paramIndepEquiv_g, hB']

/-- Image of the generator $\tilde{t}_i$ under `paramIndepEquiv` in the orthogonal idempotent
basis: $\tilde{t}_i \mapsto \sum_k \tilde{u}_{k_i} b_k$. -/
theorem paramIndepEquiv_t_eq_sum_b (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) {n : ℕ} (i : Fin n) :
    paramIndepEquiv q hΔ hΔ' n (t q u' hΔ' i) =
      ∑ k : Fin n → Fin r, u' (k i) • b q u hΔ k := by
  rw [t_eq_sum_u_mul_b, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, paramIndepEquiv_b]

private theorem t_pow_mul_b {q : Rˣ} {u : Fin r → R} {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}
    (i : Fin n) (k : Fin n → Fin r) (m : ℕ) :
    t q u hΔ i ^ m * b q u hΔ k = u (k i) ^ m • b q u hΔ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, t_mul_b, smul_smul, mul_comm, pow_succ']

/-- Polynomial formula for the image of $\tilde{t}_i$ under `paramIndepEquiv`:
$\tilde{t}_i \mapsto \sum_{j=0}^{r-1} a_j t_i^j$ where $V(u)^T a = \tilde{u}$. -/
theorem paramIndepEquiv_t_eq_sum_pow (q : Rˣ) {u u' : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) (hΔ' : IsUnit (vandermondeDet u')) {n : ℕ}
    (i : Fin n) {a : Fin r → R} (ha : Matrix.vandermonde u *ᵥ a = u') :
    paramIndepEquiv q hΔ hΔ' n (t q u' hΔ' i) =
      ∑ j : Fin r, a j • t q u hΔ i ^ (j : ℕ) := by
  rw [paramIndepEquiv_t_eq_sum_b]
  have hmul : ∀ k : Fin n → Fin r,
      (∑ j : Fin r, a j • t q u hΔ i ^ (j : ℕ)) * b q u hΔ k = u' (k i) • b q u hΔ k := fun k ↦ by
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin r,
        (a j • t q u hΔ i ^ (j : ℕ)) * b q u hΔ k =
          (u (k i) ^ (j : ℕ) * a j) • b q u hΔ k := fun j ↦ by
      rw [smul_mul_assoc, t_pow_mul_b, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_smul]
    congr 1
    have hk := congrFun ha (k i)
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hk
  calc
    ∑ k : Fin n → Fin r, u' (k i) • b q u hΔ k
      = ∑ k : Fin n → Fin r, (∑ j : Fin r, a j • t q u hΔ i ^ (j : ℕ)) * b q u hΔ k :=
        Finset.sum_congr rfl fun k _ ↦ (hmul k).symm
    _ = (∑ j : Fin r, a j • t q u hΔ i ^ (j : ℕ)) * ∑ k : Fin n → Fin r, b q u hΔ k :=
        (Finset.mul_sum ..).symm
    _ = ∑ j : Fin r, a j • t q u hΔ i ^ (j : ℕ) := by rw [sum_b, mul_one]

end ParameterIndependence

end Papers.arxiv_2308_10387
