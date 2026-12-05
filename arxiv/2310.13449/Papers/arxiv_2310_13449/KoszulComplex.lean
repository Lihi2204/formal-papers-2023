module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2310_13449.PathCalculus
public import TauCeti.RingTheory.KoszulComplex.Regular

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Weight Koszul Complexes on Vertex Sets

Formalization of the second part of Section 2 (`\label{s2}`, lines 278–489) of Shiquan Ren,
*Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent
Homology* (`arXiv:2310.13449v1`, `main.tex`), covering the
$1$-indexed weight Koszul boundary and graded Leibniz rule, the $\mathbb{N}$-
and $\mathbb{Z}$-graded weight Koszul chain complexes with the sharp exactness characterization
$\mathrm{Ideal.span}(w(V)) = \top$, unit/field/weakly-regular exactness criteria, the
$\mathbb{Z}[1/2]$ counterexample to Proposition 2.2, and vertex-bijection
functoriality with the $\mathbb{Q}[X]$ counterexample to Proposition 2.3 and
semilinear/$R$-linear repairs. All results are proved under standard Lean axioms.

## Main declarations

- **Weight Koszul differentials and graded Leibniz rule**: `extWeightBoundary`, `koszulWeightDiff`,
  `koszulWeightDiff_ιMulti`, `extWeightBoundary_mul_of_mem_exteriorPower`,
  `extWeightBoundary_mul_exteriorPower`.
- **Koszul complexes, sharp exactness characterization, and counterexample**:
  `vertexKoszulComplex`, `koszulIntDiff`, `vertexKoszulComplexInt`,
  `forall_vertexKoszulComplexInt_exactAt_iff`,
  `vertexKoszulComplex_exact_and_surjective_iff_span_eq_top`,
  `forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top`,
  `vertexKoszulComplex_exact_of_exists_isUnit`, `vertexKoszulComplex_exact_of_forall_isUnit`,
  `vertexKoszulComplexInt_exactAt_of_forall_isUnit`, `vertexKoszulComplex_exact_of_ne_zero`,
  `vertexKoszulComplexInt_exactAt_of_ne_zero`,
  `vertexKoszulComplex_exactAt_succ_of_isWeaklyRegular`, `Prop22CounterexampleRing`,
  `isDomain_prop22CounterexampleRing`, `prop22CounterexampleWeight`,
  `not_surjective_koszulWeightDiff_zero_prop22Counterexample`,
  `not_exactAt_one_vertexKoszulComplex_prop22Counterexample`, `prop22_counterexample`.
- **Vertex-bijection functoriality, counterexample, and repairs**: `extAlgEquivOfEquiv`,
  `extPowerEquivOfEquiv`, `prop24CounterexamplePerm`, `prop24CounterexampleWeight`,
  `prop24CounterexampleEnd`, `prop24_counterexample_deg_one_zero`,
  `prop24_counterexample_deg_two_one`, `finsuppSemilinearMap`, `extSemilinearMap`,
  `zeroEquiv_extSemilinearMap_zero`, `koszulWeightDiff_extSemilinearMap`,
  `koszulWeightDiff_extPowerEquivOfEquiv`, `vertexKoszulAddComplex`,
  `vertexKoszulSemilinearChainMap`, `vertexKoszulChainIso`.

## Source correspondence

- Lines 278–326: `extWeightBoundary`, `koszulWeightDiff`,
  `koszulWeightDiff_ιMulti`, `extWeightBoundary_mul_of_mem_exteriorPower`,
  `extWeightBoundary_mul_exteriorPower`.
- Lines 328–441: `vertexKoszulComplex`, `vertexKoszulComplexInt`,
  `vertexKoszulComplex_exact_and_surjective_iff_span_eq_top`,
  `forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top`,
  `vertexKoszulComplex_exact_of_forall_isUnit`, `vertexKoszulComplex_exact_of_ne_zero`,
  `vertexKoszulComplex_exactAt_succ_of_isWeaklyRegular`, `prop22_counterexample`.
- Lines 443–488: `extAlgEquivOfEquiv`, `extPowerEquivOfEquiv`,
  `prop24_counterexample_deg_one_zero`, `prop24_counterexample_deg_two_one`,
  `finsuppSemilinearMap`, `extSemilinearMap`, `vertexKoszulSemilinearChainMap`,
  `vertexKoszulChainIso`.

## Formalization Notes

1. **Proposition 2.2 (`\label{pr-88.8}`, `arXiv:2310.13449v1`, lines 328–441)**: Over a commutative
   integral domain with $2$ invertible, assuming $w(v) \neq 0$ on a finite vertex set $V$ does not
   imply exactness when $\mathrm{Ideal.span}(w(V)) \neq \top$; on $R = \mathbb{Z}[1/2]$,
   $V = \mathrm{Fin}\,2$, and $w = (3, 6)$, both degree-$0$ surjectivity and degree-$1$ exactness
   fail (`prop22_counterexample`), and degree-$0$ surjectivity also fails when $V = \emptyset$ and
   $R$ is nontrivial. Exactness in all degrees holds if and only if
   $\mathrm{Ideal.span}(w(V)) = \top$ (`vertexKoszulComplex_exact_and_surjective_iff_span_eq_top`,
   `forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top`).
2. **Proposition 2.3 (`\label{pr-068a}`, `arXiv:2310.13449v1`, lines 448–488)**: When
   $f_{\varphi,w} \neq \mathrm{id}_R$, the $R$-linear map $\mathrm{Ext}_*(\varphi)$ does not
   intertwine $\delta_1(w)$ with $f_{\varphi,w}$ at degree $1 \to 0$
   (`prop24_counterexample_deg_one_zero`) and does not commute with $\delta_2(w)$ at degree
   $2 \to 1$ (`prop24_counterexample_deg_two_one`), as witnessed on $R = \mathbb{Q}[X]$,
   $w = (X, 1 - X)$, $\varphi = (0\;1)$, and $f(P(X)) = P(1 - X)$. Repaired via the $f$-semilinear
   chain map `extSemilinearMap` / `vertexKoszulSemilinearChainMap` and, when $w' \circ \varphi = w$,
   the $R$-linear chain isomorphism `vertexKoszulChainIso`.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory CliffordAlgebra
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ### 1. Weight Koszul Differentials and Graded Leibniz Rule -/

section WeightKoszul

universe u v

variable {V : Type u} {R : Type v} [CommRing R]

/-- The $1$-indexed weight Koszul boundary on `ExteriorAlgebra R (V →₀ R)`, defined as minus the
left contraction by `Finsupp.linearCombination R w`. -/
def extWeightBoundary (w : V → R) : ExteriorAlgebra R (V →₀ R) →ₗ[R] ExteriorAlgebra R (V →₀ R) :=
  -contractLeft (Q := (0 : QuadraticForm R (V →₀ R))) (Finsupp.linearCombination R w)

/-- Definitional formula for `extWeightBoundary`. -/
theorem extWeightBoundary_def (w : V → R) : extWeightBoundary w =
    -contractLeft (Q := (0 : QuadraticForm R (V →₀ R))) (Finsupp.linearCombination R w) := by rfl

@[simp, grind =]
theorem extWeightBoundary_algebraMap (w : V → R) (r : R) :
    extWeightBoundary w (algebraMap R (ExteriorAlgebra R (V →₀ R)) r) = 0 := by
  simp [extWeightBoundary_def]

@[simp, grind =]
theorem extWeightBoundary_ι (w : V → R) (x : V →₀ R) :
    extWeightBoundary w (ExteriorAlgebra.ι R x) =
      -algebraMap R (ExteriorAlgebra R (V →₀ R)) (Finsupp.linearCombination R w x) := by
  simp [extWeightBoundary_def]

@[simp, grind =]
theorem extWeightBoundary_vertexExtGen (w : V → R) (v : V) :
    extWeightBoundary w (vertexExtGen R v) =
      -algebraMap R (ExteriorAlgebra R (V →₀ R)) (w v) := by simp [vertexExtGen_def]

/-- `extWeightBoundary w` squares to zero on the full exterior algebra. -/
@[simp]
theorem extWeightBoundary_comp_self (w : V → R) :
    extWeightBoundary w ∘ₗ extWeightBoundary w = 0 :=
  LinearMap.ext fun x ↦ by simp [extWeightBoundary_def, contractLeft_contractLeft]

/-- The homogeneous weight Koszul differential $\delta_{n+1}(w)$ with the $1$-indexed sign
convention. -/
def koszulWeightDiff (w : V → R) (n : ℕ) : ⋀[R]^(n + 1) (V →₀ R) →ₗ[R] ⋀[R]^n (V →₀ R) :=
  -TauCeti.koszulDifferential (Finsupp.linearCombination R w) n

/-- Definitional formula for `koszulWeightDiff`. -/
theorem koszulWeightDiff_def (w : V → R) (n : ℕ) :
    koszulWeightDiff w n = -TauCeti.koszulDifferential (Finsupp.linearCombination R w) n := by rfl

@[simp, grind =]
theorem coe_koszulWeightDiff_apply (w : V → R) (n : ℕ) (x : ⋀[R]^(n + 1) (V →₀ R)) :
    (koszulWeightDiff w n x : ExteriorAlgebra R (V →₀ R)) = extWeightBoundary w x.1 := by
  rw [koszulWeightDiff_def, LinearMap.neg_apply, Submodule.coe_neg,
    TauCeti.coe_koszulDifferential_apply, extWeightBoundary_def, LinearMap.neg_apply]

/-- Explicit $1$-indexed alternating deletion formula for `koszulWeightDiff` on vertex wedges. -/
theorem koszulWeightDiff_ιMulti (w : V → R) (n : ℕ) (v : Fin (n + 1) → V) :
    koszulWeightDiff w n
        (exteriorPower.ιMulti R (n + 1) (fun i ↦ Finsupp.single (v i) (1 : R))) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ ((i : ℕ) + 1) * w (v i)) •
        exteriorPower.ιMulti R n (fun j ↦ Finsupp.single (i.removeNth v j) (1 : R)) := by
  rw [koszulWeightDiff_def, LinearMap.neg_apply, TauCeti.koszulDifferential_ιMulti,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem : i.removeNth (fun k ↦ Finsupp.single (v k) (1 : R)) =
      fun j ↦ Finsupp.single (i.removeNth v j) (1 : R) := by ext j k; simp [Fin.removeNth]
  rw [hrem, Finsupp.linearCombination_single, one_smul, ← neg_smul, pow_succ]
  congr 1; ring

@[simp]
theorem koszulWeightDiff_comp_koszulWeightDiff (w : V → R) (n : ℕ) :
    koszulWeightDiff w n ∘ₗ koszulWeightDiff w (n + 1) = 0 := by
  rw [koszulWeightDiff_def, koszulWeightDiff_def, LinearMap.neg_comp, LinearMap.comp_neg,
    neg_neg, TauCeti.koszulDifferential_comp_koszulDifferential]

@[simp]
theorem koszulWeightDiff_koszulWeightDiff (w : V → R) (n : ℕ) (x : ⋀[R]^(n + 2) (V →₀ R)) :
    koszulWeightDiff w n (koszulWeightDiff w (n + 1) x) = 0 :=
  LinearMap.congr_fun (koszulWeightDiff_comp_koszulWeightDiff w n) x

@[simp]
theorem zeroEquiv_koszulWeightDiff_zero (w : V → R) (x : ⋀[R]^1 (V →₀ R)) :
    exteriorPower.zeroEquiv R (V →₀ R) (koszulWeightDiff w 0 x) =
      -Finsupp.linearCombination R w (exteriorPower.oneEquiv R (V →₀ R) x) := by
  rw [koszulWeightDiff_def, LinearMap.neg_apply, map_neg,
    TauCeti.zeroEquiv_koszulDifferential_zero]

/-- Graded Leibniz rule for `extWeightBoundary` when the left factor has homogeneous degree `n`. -/
theorem extWeightBoundary_mul_of_mem_exteriorPower (w : V → R) {n : ℕ}
    {x : ExteriorAlgebra R (V →₀ R)} (hx : x ∈ ⋀[R]^n (V →₀ R))
    (y : ExteriorAlgebra R (V →₀ R)) :
    extWeightBoundary w (x * y) =
      extWeightBoundary w x * y + (-1 : R) ^ n • (x * extWeightBoundary w y) := by
  rw [extWeightBoundary_def, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    CliffordAlgebra.contractLeft_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx,
    Algebra.smul_mul_assoc, neg_add, ← neg_mul, mul_neg, smul_neg]

/-- Graded Leibniz rule for `extWeightBoundary` on homogeneous multivectors $\xi_1 \in \bigwedge^n$
and $\xi_2 \in \bigwedge^m$ over any commutative ring `R`. -/
theorem extWeightBoundary_mul_exteriorPower (w : V → R) {n m : ℕ}
    (ξ₁ : ⋀[R]^n (V →₀ R)) (ξ₂ : ⋀[R]^m (V →₀ R)) :
    extWeightBoundary w (ξ₁.1 * ξ₂.1) =
      extWeightBoundary w ξ₁.1 * ξ₂.1 + (-1 : R) ^ n • (ξ₁.1 * extWeightBoundary w ξ₂.1) :=
  extWeightBoundary_mul_of_mem_exteriorPower w ξ₁.2 ξ₂.1

/-! ### 2. Weight Koszul Complexes, Sharp Exactness Characterization, and Counterexample -/

/-- The $\mathbb{N}$-indexed weight Koszul chain complex $K_*(V, w; R)$ in `ModuleCat R`, with
$n$-th term $\bigwedge^n_R (V \to_0 R)$ and differential `koszulWeightDiff w n`. -/
@[expose] def vertexKoszulComplex (w : V → R) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (⋀[R]^n (V →₀ R)))
    (fun n ↦ ModuleCat.ofHom (koszulWeightDiff w n))
    fun n ↦ ModuleCat.hom_ext (koszulWeightDiff_comp_koszulWeightDiff w n)

@[simp]
theorem vertexKoszulComplex_X (w : V → R) (n : ℕ) :
    (vertexKoszulComplex w).X n = ModuleCat.of R (⋀[R]^n (V →₀ R)) := rfl

/-- Differential of `vertexKoszulComplex w` in degree `n + 1 → n`. -/
theorem vertexKoszulComplex_d (w : V → R) (n : ℕ) :
    (vertexKoszulComplex w).d (n + 1) n = ModuleCat.ofHom (koszulWeightDiff w n) := by
  simp [vertexKoszulComplex]

/-- Elementwise evaluation of the differential of `vertexKoszulComplex w` in degree `n + 1 → n`. -/
theorem vertexKoszulComplex_d_apply (w : V → R) (n : ℕ) (x : ⋀[R]^(n + 1) (V →₀ R)) :
    ((vertexKoszulComplex w).d (n + 1) n).hom x = koszulWeightDiff w n x :=
  congr($(vertexKoszulComplex_d w n).hom x)

/-- Exactness of `vertexKoszulComplex w` at degree `k + 1` in terms of `Function.Exact`. -/
theorem vertexKoszulComplex_exactAt_succ_iff (w : V → R) (k : ℕ) :
    (vertexKoszulComplex w).ExactAt (k + 1) ↔
      Function.Exact (koszulWeightDiff w (k + 1)) (koszulWeightDiff w k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, vertexKoszulComplex_d]; rfl

private lemma function_exact_koszulWeightDiff_iff (w : V → R) (k : ℕ) :
    Function.Exact (koszulWeightDiff w (k + 1)) (koszulWeightDiff w k) ↔
      Function.Exact (TauCeti.koszulDifferential (Finsupp.linearCombination R w) (k + 1))
        (TauCeti.koszulDifferential (Finsupp.linearCombination R w) k) := by
  rw [koszulWeightDiff_def, koszulWeightDiff_def, LinearMap.exact_iff, LinearMap.exact_iff,
    LinearMap.ker_neg, LinearMap.range_neg]

private lemma surjective_koszulWeightDiff_zero_iff (w : V → R) :
    Function.Surjective (koszulWeightDiff w 0) ↔
      Function.Surjective (TauCeti.koszulDifferential (Finsupp.linearCombination R w) 0) := by
  rw [koszulWeightDiff_def, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top, LinearMap.range_neg]

/-- Auxiliary cast of `koszulWeightDiff` along `b + 1 = a`. -/
@[expose] def koszulIntDiff (w : V → R) (a b : ℕ) (h : b + 1 = a) :
    ModuleCat.of R (⋀[R]^a (V →₀ R)) ⟶ ModuleCat.of R (⋀[R]^b (V →₀ R)) :=
  Eq.ndrec (motive := fun x ↦ ModuleCat.of R (⋀[R]^x (V →₀ R)) ⟶ ModuleCat.of R (⋀[R]^b (V →₀ R)))
    (ModuleCat.ofHom (koszulWeightDiff w b)) h

/-- The $\mathbb{Z}$-indexed weight Koszul chain complex supported in degrees $n \ge 0$ with
`PUnit` in negative degrees, capturing exactness including degree $0$. -/
@[expose] def vertexKoszulComplexInt (w : V → R) : ChainComplex (ModuleCat.{max u v} R) ℤ where
  X := fun
    | Int.ofNat n => ModuleCat.of R (⋀[R]^n (V →₀ R))
    | Int.negSucc _ => ModuleCat.of R PUnit.{max u v + 1}
  d := fun
    | Int.ofNat a, Int.ofNat b => if h : b + 1 = a then koszulIntDiff w a b h else 0
    | _, _ => 0
  shape := fun i j hij ↦ by
    rcases i with a | i <;> rcases j with b | j <;> try rfl
    simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast] at hij
    exact dite_eq_right_of_eq_false (eq_false (by omega))
  d_comp_d' := fun
    | Int.ofNat a, Int.ofNat b, Int.ofNat c, hij, hjk => by
        simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast] at hij hjk
        obtain rfl : b = c + 1 := by omega
        obtain rfl : a = c + 1 + 1 := by omega
        simp only [↓reduceDIte, koszulIntDiff]
        rw [← ModuleCat.ofHom_comp, koszulWeightDiff_comp_koszulWeightDiff, ModuleCat.ofHom_zero]
    | Int.negSucc _, _, _, _, _ => by simp
    | _, Int.negSucc _, _, _, _ => by simp
    | _, _, Int.negSucc _, _, _ => by simp

@[simp]
theorem vertexKoszulComplexInt_X_ofNat (w : V → R) (n : ℕ) :
    (vertexKoszulComplexInt w).X (n : ℤ) = ModuleCat.of R (⋀[R]^n (V →₀ R)) := rfl

@[simp]
theorem vertexKoszulComplexInt_X_negSucc (w : V → R) (k : ℕ) :
    (vertexKoszulComplexInt w).X (Int.negSucc k) = ModuleCat.of R PUnit.{max u v + 1} := rfl

/-- Differential of `vertexKoszulComplexInt w` on nonnegative adjacent degrees. -/
theorem vertexKoszulComplexInt_d_ofNat (w : V → R) (n : ℕ) :
    (vertexKoszulComplexInt w).d (Int.ofNat (n + 1)) (Int.ofNat n) =
      ModuleCat.ofHom (koszulWeightDiff w n) :=
  dite_eq_left_of_eq_true (eq_true rfl)

/-- Exactness of `vertexKoszulComplexInt w` at every integer degree is equivalent to positive-degree
exactness of `vertexKoszulComplex w` together with surjectivity of `koszulWeightDiff w 0`. -/
theorem forall_vertexKoszulComplexInt_exactAt_iff (w : V → R) :
    (∀ n : ℤ, (vertexKoszulComplexInt w).ExactAt n) ↔
      (∀ k : ℕ, (vertexKoszulComplex w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff w 0) := by
  have hneg : ∀ k : ℕ, (vertexKoszulComplexInt w).ExactAt (Int.negSucc k) := fun k ↦ by
    rw [HomologicalComplex.exactAt_iff' _ (Int.negSucc k + 1) (Int.negSucc k)
      (Int.negSucc (k + 1)) (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit.{max u v + 1}) _ _⟩,
      fun _ ↦ Subsingleton.elim (α := PUnit.{max u v + 1}) _ _⟩
  have hzero : (vertexKoszulComplexInt w).ExactAt (Int.ofNat 0) ↔
      Function.Surjective (koszulWeightDiff w 0) := by
    rw [HomologicalComplex.exactAt_iff' _ (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0)
      (by simp) (by simp), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
      HomologicalComplex.shortComplexFunctor'_obj_g]
    rw [vertexKoszulComplexInt_d_ofNat]
    change Function.Exact (koszulWeightDiff w 0)
      (0 : ⋀[R]^0 (V →₀ R) →ₗ[R] PUnit.{max u v + 1}) ↔ _
    exact ⟨fun h y ↦ (h y).1 rfl, fun h y ↦ ⟨fun _ ↦ h y, fun _ ↦ rfl⟩⟩
  have hsucc : ∀ k : ℕ, (vertexKoszulComplexInt w).ExactAt (Int.ofNat (k + 1)) ↔
      (vertexKoszulComplex w).ExactAt (k + 1) := fun k ↦ by
    rw [HomologicalComplex.exactAt_iff' _ (Int.ofNat (k + 2)) (Int.ofNat (k + 1))
      (Int.ofNat k) (by simp; omega) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
      vertexKoszulComplex_exactAt_succ_iff]
    simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
      HomologicalComplex.shortComplexFunctor'_obj_g]
    rw [vertexKoszulComplexInt_d_ofNat, vertexKoszulComplexInt_d_ofNat]; rfl
  refine ⟨fun h ↦ ⟨fun k ↦ (hsucc k).mp (h (Int.ofNat (k + 1))), hzero.mp (h (Int.ofNat 0))⟩,
    fun ⟨hk, h0⟩ n ↦ ?_⟩
  rcases n with (_ | k) | k
  · exact hzero.mpr h0
  · exact (hsucc k).mpr (hk k)
  · exact hneg k

/-- Sharp exactness characterization: over any commutative ring `R` and any vertex type `V`,
`vertexKoszulComplex w` is exact in all positive degrees and `koszulWeightDiff w 0` is surjective
if and only if `Ideal.span (Set.range w) = ⊤`. -/
theorem vertexKoszulComplex_exact_and_surjective_iff_span_eq_top (w : V → R) :
    ((∀ k : ℕ, (vertexKoszulComplex w).ExactAt (k + 1)) ∧
        Function.Surjective (koszulWeightDiff w 0)) ↔ Ideal.span (Set.range w) = ⊤ := by
  have hspan : LinearMap.range (Finsupp.linearCombination R w) = Ideal.span (Set.range w) :=
    Finsupp.range_linearCombination R
  refine ⟨fun ⟨_, hsurj⟩ ↦ ?_, fun htop ↦ ?_⟩
  · have hsurj' := (surjective_koszulWeightDiff_zero_iff w).mp hsurj
    rw [← hspan, ← TauCeti.map_zeroEquiv_range_koszulDifferential_zero
      (Finsupp.linearCombination R w), LinearMap.range_eq_top.mpr hsurj', Submodule.map_top]
    exact LinearEquiv.range (exteriorPower.zeroEquiv R (V →₀ R))
  · obtain ⟨m, hm⟩ : (1 : R) ∈ LinearMap.range (Finsupp.linearCombination R w) := by
      rw [hspan, htop]; trivial
    refine ⟨fun k ↦ ?_, (surjective_koszulWeightDiff_zero_iff w).mpr fun y ↦
      ⟨TauCeti.ExteriorAlgebra.wedgeLeft m 0 y, ?_⟩⟩
    · rw [vertexKoszulComplex_exactAt_succ_iff, function_exact_koszulWeightDiff_iff]
      refine LinearMap.exact_of_comp_of_mem_range
        (TauCeti.koszulDifferential_comp_koszulDifferential (Finsupp.linearCombination R w) k)
        fun z hz ↦ ⟨TauCeti.ExteriorAlgebra.wedgeLeft m (k + 1) z, ?_⟩
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, zero_add, hm,
        LinearMap.smul_apply, LinearMap.id_apply, one_smul] using LinearMap.congr_fun
        (TauCeti.wedgeLeft_comp_koszulDifferential_add (Finsupp.linearCombination R w) m k) z
    · simpa only [LinearMap.comp_apply, hm, LinearMap.smul_apply, LinearMap.id_apply,
        one_smul] using LinearMap.congr_fun
        (TauCeti.koszulDifferential_comp_wedgeLeft_zero (Finsupp.linearCombination R w) m) y

/-- Exactness of `vertexKoszulComplexInt w` in all integer degrees is equivalent to
`Ideal.span (Set.range w) = ⊤`. -/
theorem forall_vertexKoszulComplexInt_exactAt_iff_span_eq_top (w : V → R) :
    (∀ n : ℤ, (vertexKoszulComplexInt w).ExactAt n) ↔ Ideal.span (Set.range w) = ⊤ :=
  (forall_vertexKoszulComplexInt_exactAt_iff w).trans
    (vertexKoszulComplex_exact_and_surjective_iff_span_eq_top w)

/-- If some vertex has a unit weight `IsUnit (w v)`, the Koszul complex is exact in all degrees. -/
theorem vertexKoszulComplex_exact_of_exists_isUnit {w : V → R} (hu : ∃ v : V, IsUnit (w v)) :
    (∀ k : ℕ, (vertexKoszulComplex w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  let ⟨v, hv⟩ := hu
  (vertexKoszulComplex_exact_and_surjective_iff_span_eq_top w).mpr
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self v)) hv)

/-- Over any commutative ring `R` and non-empty `V`, unit-valued weights give exactness in all
degrees. -/
theorem vertexKoszulComplex_exact_of_forall_isUnit [Nonempty V] {w : V → R}
    (hw : ∀ v : V, IsUnit (w v)) :
    (∀ k : ℕ, (vertexKoszulComplex w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  vertexKoszulComplex_exact_of_exists_isUnit ⟨Classical.arbitrary V, hw _⟩

/-- Over any commutative ring `R`, if `V` is non-empty and `w` is unit-valued, then
`vertexKoszulComplexInt w` is exact at every integer degree. -/
theorem vertexKoszulComplexInt_exactAt_of_forall_isUnit [Nonempty V] {w : V → R}
    (hw : ∀ v : V, IsUnit (w v)) (n : ℤ) : (vertexKoszulComplexInt w).ExactAt n :=
  (forall_vertexKoszulComplexInt_exactAt_iff w).mpr
    (vertexKoszulComplex_exact_of_forall_isUnit hw) n

/-- Over any field `K`, non-vanishing weights on a non-empty `V` give exactness in all degrees. -/
theorem vertexKoszulComplex_exact_of_ne_zero {K : Type v} [Field K] [Nonempty V]
    {w : V → K} (hw : ∀ v : V, w v ≠ 0) :
    (∀ k : ℕ, (vertexKoszulComplex w).ExactAt (k + 1)) ∧
      Function.Surjective (koszulWeightDiff w 0) :=
  vertexKoszulComplex_exact_of_forall_isUnit fun v ↦ (hw v).isUnit

/-- Over any field `K`, non-vanishing weights on a non-empty `V` give exactness of
`vertexKoszulComplexInt w` at every integer degree. -/
theorem vertexKoszulComplexInt_exactAt_of_ne_zero {K : Type v} [Field K] [Nonempty V]
    {w : V → K} (hw : ∀ v : V, w v ≠ 0) (n : ℤ) : (vertexKoszulComplexInt w).ExactAt n :=
  (forall_vertexKoszulComplexInt_exactAt_iff w).mpr (vertexKoszulComplex_exact_of_ne_zero hw) n

/-- If `w : Fin m → R` is a weakly regular sequence, then `vertexKoszulComplex w` is exact at every
positive degree `k + 1`. -/
theorem vertexKoszulComplex_exactAt_succ_of_isWeaklyRegular {m : ℕ} (w : Fin m → R)
    (hw : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn w)) (k : ℕ) :
    (vertexKoszulComplex w).ExactAt (k + 1) := by
  rw [vertexKoszulComplex_exactAt_succ_iff, function_exact_koszulWeightDiff_iff]
  have hex := (TauCeti.koszulComplex.exactAt_succ_iff _ k).mp
    (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular w hw k)
  let e : (Fin m →₀ R) ≃ₗ[R] (Fin m → R) := Finsupp.linearEquivFunOnFinite R R (Fin m)
  refine TauCeti.exact_koszulDifferential_of_retract e.toLinearMap e.symm.toLinearMap
    e.symm_comp ?_ k hex
  ext i; simp [e, Fintype.linearCombination_apply, Pi.single_apply]

end WeightKoszul

section Prop22Counterexample

/-- The localization $\mathbb{Z}[1/2]$ of $\mathbb{Z}$ away from $2$: a commutative integral domain
in which $2$ is invertible. -/
abbrev Prop22CounterexampleRing : Type := Localization.Away (2 : ℤ)

/-- `Localization.Away (2 : ℤ)` is an integral domain. -/
theorem isDomain_prop22CounterexampleRing : IsDomain Prop22CounterexampleRing := by
  refine IsLocalization.isDomain_localization (R := ℤ) (M := Submonoid.powers (2 : ℤ)) ?_
  rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_ne_zero]; decide

local instance instIsDomainProp22CounterexampleRing : IsDomain Prop22CounterexampleRing :=
  isDomain_prop22CounterexampleRing

/-- The element $2$ is a unit in `Localization.Away (2 : ℤ)`. -/
theorem isUnit_two_prop22CounterexampleRing : IsUnit (2 : Prop22CounterexampleRing) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (R := ℤ) (x := (2 : ℤ))
    (S := Prop22CounterexampleRing)

/-- Non-vanishing weight `![3, 6]` on `Fin 2` over $\mathbb{Z}[1/2]$. -/
def prop22CounterexampleWeight : Fin 2 → Prop22CounterexampleRing := ![3, 6]

/-- Definitional formula for `prop22CounterexampleWeight`. -/
theorem prop22CounterexampleWeight_def : prop22CounterexampleWeight = ![3, 6] := by rfl

private def prop22ModThreeHom : Prop22CounterexampleRing →+* ZMod 3 :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom (ZMod 3))
    (IsUnit.of_mul_eq_one 2 (by decide))

private lemma prop22ModThreeHom_weight (v : Fin 2) :
    prop22ModThreeHom (prop22CounterexampleWeight v) = 0 := by
  fin_cases v
  · rw [Fin.zero_eta, show prop22CounterexampleWeight 0 =
      algebraMap ℤ Prop22CounterexampleRing 3 by simp [prop22CounterexampleWeight_def],
      prop22ModThreeHom, IsLocalization.Away.lift_eq]; decide
  · rw [Fin.mk_one, show prop22CounterexampleWeight 1 =
      algebraMap ℤ Prop22CounterexampleRing 6 by simp [prop22CounterexampleWeight_def],
      prop22ModThreeHom, IsLocalization.Away.lift_eq]; decide

/-- Both values of `prop22CounterexampleWeight = ![3, 6]` in $\mathbb{Z}[1/2]$ are non-zero. -/
theorem prop22CounterexampleWeight_ne_zero (v : Fin 2) : prop22CounterexampleWeight v ≠ 0 := by
  have hinj : Function.Injective (algebraMap ℤ Prop22CounterexampleRing) :=
    IsLocalization.injective Prop22CounterexampleRing (M := Submonoid.powers (2 : ℤ)) (by
      rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_ne_zero]; decide)
  fin_cases v
  · rw [Fin.zero_eta, show prop22CounterexampleWeight 0 =
      algebraMap ℤ Prop22CounterexampleRing 3 by simp [prop22CounterexampleWeight_def],
      ← map_zero (algebraMap ℤ Prop22CounterexampleRing)]
    exact fun h ↦ absurd (hinj h) (by decide)
  · rw [Fin.mk_one, show prop22CounterexampleWeight 1 =
      algebraMap ℤ Prop22CounterexampleRing 6 by simp [prop22CounterexampleWeight_def],
      ← map_zero (algebraMap ℤ Prop22CounterexampleRing)]
    exact fun h ↦ absurd (hinj h) (by decide)

/-- On $R = \mathbb{Z}[1/2]$ and $w = (3, 6)$, `koszulWeightDiff w 0` is not surjective. -/
theorem not_surjective_koszulWeightDiff_zero_prop22Counterexample :
    ¬ Function.Surjective (koszulWeightDiff prop22CounterexampleWeight 0) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((exteriorPower.zeroEquiv Prop22CounterexampleRing
    (Fin 2 →₀ Prop22CounterexampleRing)).symm 1)
  have hx0 := congrArg (exteriorPower.zeroEquiv Prop22CounterexampleRing
    (Fin 2 →₀ Prop22CounterexampleRing)) hx
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_koszulWeightDiff_zero] at hx0
  set m := exteriorPower.oneEquiv Prop22CounterexampleRing (Fin 2 →₀ Prop22CounterexampleRing) x
  have hm : Finsupp.linearCombination Prop22CounterexampleRing prop22CounterexampleWeight m =
      m 0 * prop22CounterexampleWeight 0 + m 1 * prop22CounterexampleWeight 1 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two, smul_eq_mul]
    · exact fun _ ↦ zero_smul _ _
  rw [hm] at hx0
  have hmod := congrArg prop22ModThreeHom hx0
  simp only [map_neg, map_add, map_mul, map_one, prop22ModThreeHom_weight, mul_zero, add_zero,
    neg_zero] at hmod
  exact zero_ne_one hmod

/-- On $R = \mathbb{Z}[1/2]$ and $w = (3, 6)$, `vertexKoszulComplex w` fails exactness at degree
$1$, witnessed by $2 e_0 - e_1 \in \ker \delta_1(w) \setminus \mathrm{im}\, \delta_2(w)$. -/
theorem not_exactAt_one_vertexKoszulComplex_prop22Counterexample :
    ¬ (vertexKoszulComplex prop22CounterexampleWeight).ExactAt 1 := by
  rw [vertexKoszulComplex_exactAt_succ_iff]; intro hex
  let e₀ : Fin 2 →₀ Prop22CounterexampleRing := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ Prop22CounterexampleRing := Finsupp.single 1 1
  let z : ⋀[Prop22CounterexampleRing]^1 (Fin 2 →₀ Prop22CounterexampleRing) :=
    (exteriorPower.oneEquiv Prop22CounterexampleRing _).symm (2 • e₀ - e₁)
  have hz : koszulWeightDiff prop22CounterexampleWeight 0 z = 0 := by
    apply (exteriorPower.zeroEquiv Prop22CounterexampleRing _).injective
    rw [map_zero, zeroEquiv_koszulWeightDiff_zero, LinearEquiv.apply_symm_apply]
    simp only [e₀, e₁, map_sub, map_nsmul, Finsupp.linearCombination_single, one_smul,
      prop22CounterexampleWeight_def, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  obtain ⟨y, hy⟩ := (hex z).1 hz
  have hy' : exteriorPower.oneEquiv Prop22CounterexampleRing _
      (koszulWeightDiff prop22CounterexampleWeight 1 y) = 2 • e₀ - e₁ := by
    rw [hy, LinearEquiv.apply_symm_apply]
  let b : Module.Basis (Fin 2) Prop22CounterexampleRing (Fin 2 →₀ Prop22CounterexampleRing) :=
    Finsupp.basisSingleOne
  have hsum := b.koszulDifferential_eq_sum
    (Finsupp.linearCombination Prop22CounterexampleRing prop22CounterexampleWeight) 1 y
  have hy1 := congrArg (fun f : Fin 2 →₀ Prop22CounterexampleRing ↦ prop22ModThreeHom (f 1)) hy'
  rw [koszulWeightDiff_def, LinearMap.neg_apply, hsum, map_neg, map_sum, Fin.sum_univ_two] at hy1
  set c₀ := prop22ModThreeHom ((exteriorPower.oneEquiv Prop22CounterexampleRing
    (Fin 2 →₀ Prop22CounterexampleRing) (TauCeti.koszulDifferential (b.coord 0) 1 y)) 1)
  set c₁ := prop22ModThreeHom ((exteriorPower.oneEquiv Prop22CounterexampleRing
    (Fin 2 →₀ Prop22CounterexampleRing) (TauCeti.koszulDifferential (b.coord 1) 1 y)) 1)
  simp only [b, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, map_smul,
    Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_neg, map_add, map_mul, prop22ModThreeHom_weight] at hy1
  rw [show -(prop22ModThreeHom 1 * 0 * c₀ + prop22ModThreeHom 1 * 0 * c₁) = (0 : ZMod 3) by ring,
    show prop22ModThreeHom ((2 • e₀ - e₁) 1) = (-1 : ZMod 3) by simp [e₀, e₁]] at hy1
  exact absurd hy1 (by decide)

/-- Combined counterexample over $\mathbb{Z}[1/2]$ (integral domain with $2$ invertible) showing
failure of both degree-$0$ surjectivity and degree-$1$ exactness for non-vanishing `w = ![3, 6]`. -/
theorem prop22_counterexample :
    IsUnit (2 : Prop22CounterexampleRing) ∧
      (∀ v : Fin 2, prop22CounterexampleWeight v ≠ 0) ∧
      ¬ Function.Surjective (koszulWeightDiff prop22CounterexampleWeight 0) ∧
      ¬ (vertexKoszulComplex prop22CounterexampleWeight).ExactAt 1 :=
  ⟨isUnit_two_prop22CounterexampleRing, prop22CounterexampleWeight_ne_zero,
    not_surjective_koszulWeightDiff_zero_prop22Counterexample,
    not_exactAt_one_vertexKoszulComplex_prop22Counterexample⟩

end Prop22Counterexample

/-! ### 3. Vertex-Bijection Functoriality, Counterexample, and Semilinear / Linear Repairs -/

section EquivFunctoriality

universe u₁ u₂ v₁

variable (R : Type v₁) [CommRing R] {V : Type u₁} {V' : Type u₂} (φ : V ≃ V')

/-- $R$-algebra isomorphism `ExteriorAlgebra R (V →₀ R) ≃ₐ[R] ExteriorAlgebra R (V' →₀ R)` induced
by a vertex bijection `φ : V ≃ V'`. -/
def extAlgEquivOfEquiv : ExteriorAlgebra R (V →₀ R) ≃ₐ[R] ExteriorAlgebra R (V' →₀ R) :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.map (Finsupp.domLCongr (R := R) (M := R) φ).toLinearMap)
    (ExteriorAlgebra.map (Finsupp.domLCongr (R := R) (M := R) φ.symm).toLinearMap)
    (by ext x; simp) (by ext x; simp)

/-- Definitional formula for `extAlgEquivOfEquiv`. -/
theorem extAlgEquivOfEquiv_def : (extAlgEquivOfEquiv R φ).toAlgHom =
    ExteriorAlgebra.map (Finsupp.domLCongr (R := R) (M := R) φ).toLinearMap := by rfl

@[simp, grind =]
theorem extAlgEquivOfEquiv_ι (x : V →₀ R) : extAlgEquivOfEquiv R φ (ExteriorAlgebra.ι R x) =
    ExteriorAlgebra.ι R (Finsupp.domLCongr (R := R) (M := R) φ x) := by simp [extAlgEquivOfEquiv]

@[simp, grind =]
theorem extAlgEquivOfEquiv_vertexExtGen (v : V) :
    extAlgEquivOfEquiv R φ (vertexExtGen R v) = vertexExtGen R (φ v) := by simp [vertexExtGen_def]

@[simp]
theorem extAlgEquivOfEquiv_symm : (extAlgEquivOfEquiv R φ).symm = extAlgEquivOfEquiv R φ.symm := by
  rfl

/-- Degree-$n$ $R$-linear equivalence `⋀[R]^n (V →₀ R) ≃ₗ[R] ⋀[R]^n (V' →₀ R)` induced by `φ`. -/
@[expose] def extPowerEquivOfEquiv (n : ℕ) : ⋀[R]^n (V →₀ R) ≃ₗ[R] ⋀[R]^n (V' →₀ R) :=
  (Finsupp.domLCongr (R := R) (M := R) φ).exteriorPower n

/-- Definitional formula for `extPowerEquivOfEquiv`. -/
theorem extPowerEquivOfEquiv_def (n : ℕ) :
    extPowerEquivOfEquiv R φ n = (Finsupp.domLCongr (R := R) (M := R) φ).exteriorPower n := rfl

@[simp]
theorem extPowerEquivOfEquiv_toLinearMap (n : ℕ) : (extPowerEquivOfEquiv R φ n).toLinearMap =
    exteriorPower.map n (Finsupp.domLCongr (R := R) (M := R) φ).toLinearMap := rfl

@[simp, grind =]
theorem extPowerEquivOfEquiv_ιMulti (n : ℕ) (m : Fin n → (V →₀ R)) :
    extPowerEquivOfEquiv R φ n (exteriorPower.ιMulti R n m) =
      exteriorPower.ιMulti R n (Finsupp.domLCongr (R := R) (M := R) φ ∘ m) := by
  simp [extPowerEquivOfEquiv_def]

@[simp]
theorem extPowerEquivOfEquiv_symm (n : ℕ) :
    (extPowerEquivOfEquiv R φ n).symm = extPowerEquivOfEquiv R φ.symm n := rfl

end EquivFunctoriality

section Prop24Counterexample

/-- The transposition swapping `0` and `1` on `Fin 2`. -/
def prop24CounterexamplePerm : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- Non-vanishing polynomial weight `![X, 1 - X]` on `Fin 2` over `Polynomial ℚ`. -/
def prop24CounterexampleWeight : Fin 2 → Polynomial ℚ := ![Polynomial.X, 1 - Polynomial.X]

/-- Ring endomorphism $f(P(X)) = P(1 - X)$ on `Polynomial ℚ` swapping `X` and `1 - X`. -/
def prop24CounterexampleEnd : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (1 - Polynomial.X : Polynomial ℚ)).toRingHom

private lemma isUnit_two_polynomial_rat : IsUnit (2 : Polynomial ℚ) :=
  IsUnit.of_mul_eq_one (Polynomial.C (2⁻¹ : ℚ))
    (by rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num)

/-- Both values of `prop24CounterexampleWeight = ![X, 1 - X]` in `Polynomial ℚ` are non-zero. -/
theorem prop24CounterexampleWeight_ne_zero (v : Fin 2) : prop24CounterexampleWeight v ≠ 0 := by
  fin_cases v
  · exact Polynomial.X_ne_zero
  · intro h; have hev := congrArg (Polynomial.eval 0) h; simp [prop24CounterexampleWeight] at hev

/-- `prop24CounterexampleEnd` sends `w(v)` to `w(φ(v))` for every `v : Fin 2`. -/
theorem prop24CounterexampleEnd_apply_weight (v : Fin 2) :
    prop24CounterexampleEnd (prop24CounterexampleWeight v) =
      prop24CounterexampleWeight (prop24CounterexamplePerm v) := by
  fin_cases v <;> simp [prop24CounterexampleEnd, prop24CounterexampleWeight,
    prop24CounterexamplePerm]

/-- Over the integral domain `Polynomial ℚ` (with `2` invertible), at degree $1 \to 0$,
`extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 1` fails to intertwine
`koszulWeightDiff w 0` with `prop24CounterexampleEnd` on `X • e₀`. -/
theorem prop24_counterexample_deg_one_zero :
    IsUnit (2 : Polynomial ℚ) ∧
    ∃ x : ⋀[Polynomial ℚ]^1 (Fin 2 →₀ Polynomial ℚ),
      exteriorPower.zeroEquiv (Polynomial ℚ) _
          (koszulWeightDiff prop24CounterexampleWeight 0
            (extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 1 x)) ≠
        prop24CounterexampleEnd
          (exteriorPower.zeroEquiv (Polynomial ℚ) _
            (koszulWeightDiff prop24CounterexampleWeight 0 x)) := by
  refine ⟨isUnit_two_polynomial_rat, ?_⟩
  let e₀ : Fin 2 →₀ Polynomial ℚ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ Polynomial ℚ := Finsupp.single 1 1
  let x : ⋀[Polynomial ℚ]^1 (Fin 2 →₀ Polynomial ℚ) :=
    (Polynomial.X : Polynomial ℚ) • exteriorPower.ιMulti (Polynomial ℚ) 1 (fun _ ↦ e₀)
  refine ⟨x, fun h ↦ ?_⟩
  have h1 : extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 1 x =
      (Polynomial.X : Polynomial ℚ) • exteriorPower.ιMulti (Polynomial ℚ) 1 (fun _ ↦ e₁) := by
    simp only [x, map_smul, extPowerEquivOfEquiv_ιMulti]
    congr 2; ext i j; fin_cases j <;> simp [e₀, e₁, prop24CounterexamplePerm]
  rw [h1] at h
  simp only [x, e₀, e₁, map_smul, zeroEquiv_koszulWeightDiff_zero, exteriorPower.oneEquiv_ιMulti,
    Finsupp.linearCombination_single, smul_eq_mul, mul_neg, prop24CounterexampleWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, prop24CounterexampleEnd, map_neg, map_mul] at h
  have hev := congrArg (Polynomial.eval 0) h; simp at hev

/-- At degree $2 \to 1$, the $\mathbb{Q}[X]$-linear maps `extPowerEquivOfEquiv` fail to commute
with `koszulWeightDiff w 1` on $e_0 \wedge e_1$. -/
theorem prop24_counterexample_deg_two_one :
    koszulWeightDiff prop24CounterexampleWeight 1 ∘ₗ
        (extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 2).toLinearMap ≠
      (extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 1).toLinearMap ∘ₗ
        koszulWeightDiff prop24CounterexampleWeight 1 := by
  intro hcomm
  let v : Fin 2 → Fin 2 := id
  let z : ⋀[Polynomial ℚ]^2 (Fin 2 →₀ Polynomial ℚ) :=
    exteriorPower.ιMulti (Polynomial ℚ) 2 (fun i ↦ Finsupp.single (v i) 1)
  have hz := LinearMap.congr_fun hcomm z
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hz
  have hmapz : extPowerEquivOfEquiv (Polynomial ℚ) prop24CounterexamplePerm 2 z =
      exteriorPower.ιMulti (Polynomial ℚ) 2
        (fun i ↦ Finsupp.single (prop24CounterexamplePerm (v i)) 1) := by
    simp only [z, extPowerEquivOfEquiv_ιMulti]; congr 1; ext i; simp
  rw [hmapz, koszulWeightDiff_ιMulti, koszulWeightDiff_ιMulti, Fin.sum_univ_two, Fin.sum_univ_two,
    map_add, map_smul, map_smul, extPowerEquivOfEquiv_ιMulti, extPowerEquivOfEquiv_ιMulti] at hz
  have hz0 := congrArg (fun u ↦
    Polynomial.eval 0 ((exteriorPower.oneEquiv (Polynomial ℚ) _ u) 0)) hz
  simp [v, prop24CounterexamplePerm, prop24CounterexampleWeight, Fin.removeNth] at hz0

end Prop24Counterexample

section ModuleSemilinear

universe u₁ u₂ v₁ v₂

variable {M : Type u₁} {N : Type u₂} {R : Type v₁} {S : Type v₂}
  [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {f : R →+* S}

private def exteriorAlgebraSemilinearSpec (g : M →ₛₗ[f] N) :
    { F : ExteriorAlgebra R M →+* ExteriorAlgebra S N //
      (∀ r : R, F (algebraMap R _ r) = algebraMap S _ (f r)) ∧
      (∀ m : M, F (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι S (g m)) } := by
  let _ : Algebra R (ExteriorAlgebra S N) :=
    ((algebraMap S (ExteriorAlgebra S N)).comp f).toAlgebra' fun r x ↦ Algebra.commutes (f r) x
  have hsmul : ∀ (r : R) (y : ExteriorAlgebra S N), r • y = f r • y := fun r y ↦ by
    rw [Algebra.smul_def]; change (algebraMap S _) (f r) * y = f r • y; rw [← Algebra.smul_def]
  let g' : M →ₗ[R] ExteriorAlgebra S N :=
    { toFun := fun m ↦ ExteriorAlgebra.ι S (g m), map_add' := fun x y ↦ by simp,
      map_smul' := fun r m ↦ by simp [hsmul] }
  let L := ExteriorAlgebra.lift R ⟨g', fun m ↦ ExteriorAlgebra.ι_sq_zero (g m)⟩
  exact ⟨L.toRingHom, L.commutes, fun m ↦ ExteriorAlgebra.lift_ι_apply R _ _ m⟩

private def exteriorAlgebraSemilinearRingHom (g : M →ₛₗ[f] N) :
    ExteriorAlgebra R M →+* ExteriorAlgebra S N := (exteriorAlgebraSemilinearSpec g).1

private lemma exteriorAlgebraSemilinearRingHom_algebraMap (g : M →ₛₗ[f] N) (r : R) :
    exteriorAlgebraSemilinearRingHom g (algebraMap R (ExteriorAlgebra R M) r) =
      algebraMap S (ExteriorAlgebra S N) (f r) := (exteriorAlgebraSemilinearSpec g).2.1 r

private lemma exteriorAlgebraSemilinearRingHom_ι (g : M →ₛₗ[f] N) (m : M) :
    exteriorAlgebraSemilinearRingHom g (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι S (g m) :=
  (exteriorAlgebraSemilinearSpec g).2.2 m

private lemma exteriorAlgebraSemilinearRingHom_smul (g : M →ₛₗ[f] N) (r : R)
    (x : ExteriorAlgebra R M) :
    exteriorAlgebraSemilinearRingHom g (r • x) = f r • exteriorAlgebraSemilinearRingHom g x := by
  rw [Algebra.smul_def, map_mul, exteriorAlgebraSemilinearRingHom_algebraMap, ← Algebra.smul_def]

private lemma exteriorAlgebraSemilinearRingHom_mem_exteriorPower (g : M →ₛₗ[f] N) {n : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    exteriorAlgebraSemilinearRingHom g x ∈ ⋀[S]^n N := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [exteriorAlgebraSemilinearRingHom_algebraMap, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.mem_one.mpr ⟨f r, rfl⟩
  | add x y i _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x _ ih =>
    obtain ⟨v, rfl⟩ := hm; rw [map_mul, exteriorAlgebraSemilinearRingHom_ι]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (g v) ih

private lemma contractLeft_exteriorAlgebraSemilinearRingHom (g : M →ₛₗ[f] N)
    (d : Module.Dual R M) (d' : Module.Dual S N) (hd : ∀ m : M, d' (g m) = f (d m))
    (x : ExteriorAlgebra R M) :
    contractLeft (Q := (0 : QuadraticForm S N)) d' (exteriorAlgebraSemilinearRingHom g x) =
      exteriorAlgebraSemilinearRingHom g (contractLeft (Q := (0 : QuadraticForm R M)) d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [exteriorAlgebraSemilinearRingHom_algebraMap, contractLeft_algebraMap,
      contractLeft_algebraMap, map_zero]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, ← map_add, ← map_add]
  | ι_mul x m ih =>
    change contractLeft (Q := (0 : QuadraticForm S N)) d'
        (exteriorAlgebraSemilinearRingHom g (ExteriorAlgebra.ι R m * x)) =
      exteriorAlgebraSemilinearRingHom g
        (contractLeft (Q := (0 : QuadraticForm R M)) d (ExteriorAlgebra.ι R m * x))
    rw [map_mul, exteriorAlgebraSemilinearRingHom_ι, contractLeft_ι_mul, contractLeft_ι_mul,
      hd m, ih, map_sub, exteriorAlgebraSemilinearRingHom_smul, map_mul,
      exteriorAlgebraSemilinearRingHom_ι]

end ModuleSemilinear

section VertexSemilinear

universe u₁ u₂ v₁ v₂
variable {V : Type u₁} {V' : Type u₂} {R : Type v₁} {S : Type v₂} [CommRing R] [CommRing S]

/-- The `f`-semilinear map `(V →₀ R) →ₛₗ[f] (V' →₀ S)` sending `single v r` to
`single (φ v) (f r)`. -/
def finsuppSemilinearMap (φ : V → V') (f : R →+* S) : (V →₀ R) →ₛₗ[f] (V' →₀ S) := by
  let _ : Module R (V' →₀ S) := Module.compHom (V' →₀ S) f
  let L : (V →₀ R) →ₗ[R] (V' →₀ S) :=
    Finsupp.linearCombination R fun v : V ↦ Finsupp.single (φ v) (1 : S)
  exact { toFun := L, map_add' := L.map_add, map_smul' := fun r x ↦ L.map_smul r x }

@[simp, grind =]
theorem finsuppSemilinearMap_single (φ : V → V') (f : R →+* S) (v : V) (r : R) :
    finsuppSemilinearMap φ f (Finsupp.single v r) = Finsupp.single (φ v) (f r) := by
  have h1 : finsuppSemilinearMap φ f (Finsupp.single v 1) = Finsupp.single (φ v) 1 := by
    simp [finsuppSemilinearMap]
  rw [show Finsupp.single v r = r • Finsupp.single v (1 : R) by simp, map_smulₛₗ, h1,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Induced `f`-semilinear exterior-power map `⋀[R]^n (V →₀ R) →ₛₗ[f] ⋀[S]^n (V' →₀ S)`. -/
def extSemilinearMap (φ : V ≃ V') (f : R →+* S) (n : ℕ) :
    ⋀[R]^n (V →₀ R) →ₛₗ[f] ⋀[S]^n (V' →₀ S) where
  toFun x := ⟨exteriorAlgebraSemilinearRingHom (finsuppSemilinearMap φ f) x.1,
    exteriorAlgebraSemilinearRingHom_mem_exteriorPower (finsuppSemilinearMap φ f) x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext
    (exteriorAlgebraSemilinearRingHom_smul (finsuppSemilinearMap φ f) r x.1)

private lemma coe_extSemilinearMap_apply (φ : V ≃ V') (f : R →+* S) (n : ℕ) (x : ⋀[R]^n (V →₀ R)) :
    (extSemilinearMap φ f n x : ExteriorAlgebra S (V' →₀ S)) =
      exteriorAlgebraSemilinearRingHom (finsuppSemilinearMap φ f) x.1 := rfl

@[simp, grind =]
theorem extSemilinearMap_ιMulti (φ : V ≃ V') (f : R →+* S) (n : ℕ) (m : Fin n → (V →₀ R)) :
    extSemilinearMap φ f n (exteriorPower.ιMulti R n m) =
      exteriorPower.ιMulti S n (finsuppSemilinearMap φ f ∘ m) := by
  apply Subtype.ext
  rw [coe_extSemilinearMap_apply, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
      exteriorAlgebraSemilinearRingHom_ι, Function.comp_apply]
    exact congrArg _ (ih (Matrix.vecTail m))

/-- Evaluation of `extSemilinearMap` on a pure wedge of vertex basis vectors. -/
theorem extSemilinearMap_ιMulti_single (φ : V ≃ V') (f : R →+* S) (n : ℕ) (v : Fin n → V) :
    extSemilinearMap φ f n (exteriorPower.ιMulti R n (fun i ↦ Finsupp.single (v i) (1 : R))) =
      exteriorPower.ιMulti S n (fun i ↦ Finsupp.single (φ (v i)) (1 : S)) := by
  rw [extSemilinearMap_ιMulti]; congr 1; ext i; simp

/-- In degree $0$, `extSemilinearMap φ f 0` acts as `f` under `exteriorPower.zeroEquiv`. -/
@[simp, grind =]
theorem zeroEquiv_extSemilinearMap_zero (φ : V ≃ V') (f : R →+* S) (x : ⋀[R]^0 (V →₀ R)) :
    exteriorPower.zeroEquiv S (V' →₀ S) (extSemilinearMap φ f 0 x) =
      f (exteriorPower.zeroEquiv R (V →₀ R) x) := by
  have hx : x = (exteriorPower.zeroEquiv R (V →₀ R) x) • exteriorPower.ιMulti R 0 Fin.elim0 := by
    apply (exteriorPower.zeroEquiv R (V →₀ R)).injective; simp
  rw [hx, map_smulₛₗ, extSemilinearMap_ιMulti]; simp

/-- Semilinear commutation: whenever `∀ v, f (w v) = w' (φ v)`, `extSemilinearMap φ f` intertwines
`koszulWeightDiff w n` and `koszulWeightDiff w' n` in all degrees. -/
theorem koszulWeightDiff_extSemilinearMap (φ : V ≃ V') (f : R →+* S) {w : V → R} {w' : V' → S}
    (hw : ∀ v : V, f (w v) = w' (φ v)) (n : ℕ) (x : ⋀[R]^(n + 1) (V →₀ R)) :
    koszulWeightDiff w' n (extSemilinearMap φ f (n + 1) x) =
      extSemilinearMap φ f n (koszulWeightDiff w n x) := by
  apply Subtype.ext
  rw [coe_koszulWeightDiff_apply, coe_extSemilinearMap_apply, coe_extSemilinearMap_apply,
    coe_koszulWeightDiff_apply, extWeightBoundary_def, extWeightBoundary_def,
    LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
  congr 1
  refine contractLeft_exteriorAlgebraSemilinearRingHom (finsuppSemilinearMap φ f)
    (Finsupp.linearCombination R w) (Finsupp.linearCombination S w') (fun m ↦ ?_) x.1
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r =>
    rw [finsuppSemilinearMap_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, map_mul, hw v]

/-- When `∀ v, w' (φ v) = w v`, `extPowerEquivOfEquiv R φ` commutes with `koszulWeightDiff`. -/
theorem koszulWeightDiff_extPowerEquivOfEquiv (φ : V ≃ V') {w : V → R} {w' : V' → R}
    (hw : ∀ v : V, w' (φ v) = w v) (n : ℕ) :
    koszulWeightDiff w' n ∘ₗ (extPowerEquivOfEquiv R φ (n + 1)).toLinearMap =
      (extPowerEquivOfEquiv R φ n).toLinearMap ∘ₗ koszulWeightDiff w n := by
  have hpull : Finsupp.linearCombination R w' ∘ₗ
      (Finsupp.domLCongr (R := R) (M := R) φ).toLinearMap = Finsupp.linearCombination R w := by
    ext v; simp [hw v]
  rw [koszulWeightDiff_def, koszulWeightDiff_def, extPowerEquivOfEquiv_toLinearMap,
    extPowerEquivOfEquiv_toLinearMap, LinearMap.neg_comp, LinearMap.comp_neg,
    TauCeti.koszulDifferential_comp_map _ hpull n]

end VertexSemilinear

section ChainMaps

universe u v

variable {V V' : Type u} {R S : Type v} [CommRing R] [CommRing S]

/-- Additive-group chain complex underlying `vertexKoszulComplex w`. -/
@[expose] def vertexKoszulAddComplex (w : V → R) : ChainComplex AddCommGrpCat.{max u v} ℕ :=
  ChainComplex.of (fun n ↦ AddCommGrpCat.of (⋀[R]^n (V →₀ R)))
    (fun n ↦ AddCommGrpCat.ofHom (koszulWeightDiff w n).toAddMonoidHom)
    fun n ↦ AddCommGrpCat.ext fun x ↦ koszulWeightDiff_koszulWeightDiff w n x

@[simp]
theorem vertexKoszulAddComplex_X (w : V → R) (n : ℕ) :
    (vertexKoszulAddComplex w).X n = AddCommGrpCat.of (⋀[R]^n (V →₀ R)) := rfl

/-- Differential of `vertexKoszulAddComplex w` in degree `n + 1 → n`. -/
theorem vertexKoszulAddComplex_d (w : V → R) (n : ℕ) :
    (vertexKoszulAddComplex w).d (n + 1) n =
      AddCommGrpCat.ofHom (koszulWeightDiff w n).toAddMonoidHom := by simp [vertexKoszulAddComplex]

/-- Semilinear Koszul chain map in `ChainComplex AddCommGrpCat ℕ` induced by `φ : V ≃ V'` and
`f : R →+* S` satisfying `∀ v, f (w v) = w' (φ v)`. -/
def vertexKoszulSemilinearChainMap (φ : V ≃ V') (f : R →+* S) {w : V → R} {w' : V' → S}
    (hw : ∀ v : V, f (w v) = w' (φ v)) :
    vertexKoszulAddComplex w ⟶ vertexKoszulAddComplex w' :=
  ChainComplex.ofHom (fun n ↦ AddCommGrpCat.ofHom (extSemilinearMap φ f n).toAddMonoidHom)
    fun n ↦ by
      rw [vertexKoszulAddComplex_d, vertexKoszulAddComplex_d]
      exact AddCommGrpCat.ext fun x ↦ koszulWeightDiff_extSemilinearMap φ f hw n x

@[simp]
theorem vertexKoszulSemilinearChainMap_f (φ : V ≃ V') (f : R →+* S) {w : V → R} {w' : V' → S}
    (hw : ∀ v : V, f (w v) = w' (φ v)) (n : ℕ) :
    (vertexKoszulSemilinearChainMap φ f hw).f n =
      AddCommGrpCat.ofHom (extSemilinearMap φ f n).toAddMonoidHom := by rfl

/-- $R$-linear chain isomorphism `vertexKoszulComplex w ≅ vertexKoszulComplex w'` in
`ChainComplex (ModuleCat R) ℕ` induced by `φ : V ≃ V'` when `∀ v, w' (φ v) = w v`. -/
def vertexKoszulChainIso (φ : V ≃ V') {w : V → R} {w' : V' → R}
    (hw : ∀ v : V, w' (φ v) = w v) : vertexKoszulComplex w ≅ vertexKoszulComplex w' where
  hom := ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (extPowerEquivOfEquiv R φ n).toLinearMap)
    fun n ↦ by
      rw [vertexKoszulComplex_d, vertexKoszulComplex_d]
      exact ModuleCat.hom_ext (koszulWeightDiff_extPowerEquivOfEquiv φ hw n)
  inv := ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (extPowerEquivOfEquiv R φ.symm n).toLinearMap)
    fun n ↦ by
      rw [vertexKoszulComplex_d, vertexKoszulComplex_d]
      exact ModuleCat.hom_ext (koszulWeightDiff_extPowerEquivOfEquiv φ.symm
        (fun v' ↦ by simpa using (hw (φ.symm v')).symm) n)
  hom_inv_id := by
    ext n : 1; rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    exact ModuleCat.hom_ext ((extPowerEquivOfEquiv R φ n).symm_comp)
  inv_hom_id := by
    ext n : 1; rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    exact ModuleCat.hom_ext ((extPowerEquivOfEquiv R φ n).comp_symm)

@[simp]
theorem vertexKoszulChainIso_hom_f (φ : V ≃ V') {w : V → R} {w' : V' → R}
    (hw : ∀ v : V, w' (φ v) = w v) (n : ℕ) :
    (vertexKoszulChainIso φ hw).hom.f n =
      ModuleCat.ofHom (extPowerEquivOfEquiv R φ n).toLinearMap := by rfl

@[simp]
theorem vertexKoszulChainIso_inv_f (φ : V ≃ V') {w : V → R} {w' : V' → R}
    (hw : ∀ v : V, w' (φ v) = w v) (n : ℕ) :
    (vertexKoszulChainIso φ hw).inv.f n =
      ModuleCat.ofHom (extPowerEquivOfEquiv R φ.symm n).toLinearMap := by rfl

end ChainMaps

end

end Papers.arxiv_2310_13449

end
