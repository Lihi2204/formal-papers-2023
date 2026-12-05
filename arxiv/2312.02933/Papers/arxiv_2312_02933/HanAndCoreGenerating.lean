module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.PetreolleDecomposition
public import Papers.arxiv_2312_02933.SelfConjugateSeries
public import Papers.arxiv_2312_02933.QPochhammerSeries
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Combinatorics.Young.CoreSeries

/-!
# Han's Hook-Length Generating Function and Self-Conjugate Core Series

This module establishes the generating-series identities needed to convert the combinatorial
Littlewood and Pétréolle decompositions into bivariate $q$-series:

1. **Graded bijection factoring**: general coefficient-level power-series product, dilation, and
   tuple-power identities for weighted bijections on graded types (used here for Han's theorem and
   Garvan–Kim–Stanton's lemma, and downstream for the main self-conjugate hook generating series).
2. **Han's Theorem 1.4**: over any commutative ring `R` and any integer
   $t \ge 1$,
   $$
     \sum_{\lambda \in \mathcal{P}} x^{n_t(\lambda)} q^{|\lambda|}
     = \frac{((1 - x) q^t; q^t)_\infty^t}{(q; q)_\infty},
   $$
   proved completely algebraically from $t = 1$ (via finite multiplicity-tuple cutoffs and
   `Nat.Partition.hookCount_one_eq_card_filter`) together with the Littlewood $t$-core/$t$-quotient
   bijection (`littlewoodEquiv`) and $t$-core generating series, plus the $(x \mapsto x^2,
   q \mapsto q^{2t})$ specialization.
3. **Lemma 3.3 (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1a) and (7.1b))**: for
   self-conjugate $t$-core counts $asc_t(n)$,
   - for even $t \ge 1$:
     $\sum_{n \ge 0} asc_t(n) q^n = (-q; q^2)_\infty \cdot (q^{2t}; q^{2t})_\infty^{t/2}$;
   - for odd $t$:
     $\sum_{n \ge 0} asc_t(n) q^n = (-q; q^2)_\infty \cdot
     (q^{2t}; q^{2t})_\infty^{(t - 1)/2} / (-q^t; q^{2t})_\infty$.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2312_02933.qPochInf_neg_X_sq_eq_scSeries`,
  `Papers.arxiv_2312_02933.qPochInf_X_X_mul_partitionSeries`,
  `Papers.arxiv_2312_02933.invOfUnit_qPochInf_X_X`: bridges between `qPochInf`, `scSeries`, and
  `Nat.Partition.partitionSeries`.
- `Papers.arxiv_2312_02933.partitionHookSeries`, `Papers.arxiv_2312_02933.ascSeries`,
  `Papers.arxiv_2312_02933.coreSeries` and their `_def`, `coeff_*`, `constantCoeff_*`, `map_*`,
  and evaluation APIs.
- `Papers.arxiv_2312_02933.powerSeries_eq_mul_of_equiv`,
  `Papers.arxiv_2312_02933.coeff_expand_eq_finsum_mul_weight`,
  `Papers.arxiv_2312_02933.coeff_pow_eq_finsum_fin_tuple`,
  `Papers.arxiv_2312_02933.finite_prod_add_weight`,
  `Papers.arxiv_2312_02933.finite_mul_weight_fiber`,
  `Papers.arxiv_2312_02933.finite_fin_tuple_weight`: reusable graded bijection factoring lemmas.
- `Papers.arxiv_2312_02933.partitionHookSeries_one_mul_qPochInf`,
  `Papers.arxiv_2312_02933.partitionHookSeries_one`,
  `Papers.arxiv_2312_02933.partitionHookSeries_eq_coreSeries_mul_expand_pow`,
  `Papers.arxiv_2312_02933.qPochInf_X_X_mul_partitionHookSeries`,
  `Papers.arxiv_2312_02933.partitionHookSeries_eq`,
  `Papers.arxiv_2312_02933.expand_map_sq_partitionHookSeries_one_mul_qPochInf`,
  `Papers.arxiv_2312_02933.expand_map_sq_partitionHookSeries_one`: Han's Theorem 1.4 and its
  $(x \mapsto x^2, q \mapsto q^{2t})$ specialization.
- `Papers.arxiv_2312_02933.scSeries_eq_ascSeries_mul_even`,
  `Papers.arxiv_2312_02933.ascSeries_even`,
  `Papers.arxiv_2312_02933.ascSeries_even_qPochInf`,
  `Papers.arxiv_2312_02933.scSeries_eq_ascSeries_mul_odd`,
  `Papers.arxiv_2312_02933.ascSeries_odd_mul_scSeries`,
  `Papers.arxiv_2312_02933.ascSeries_odd_mul`,
  `Papers.arxiv_2312_02933.ascSeries_odd`: Lemma 3.3 (Garvan–Kim–Stanton (7.1a) and (7.1b)).

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex`
(`arXiv:2312.02933`):

- Equation `\label{Han-Thm1.4}` (Section 1): `partitionHookSeries`,
  `qPochInf_X_X_mul_partitionHookSeries`, `partitionHookSeries_eq`, and
  `expand_map_sq_partitionHookSeries_one_mul_qPochInf`.
- Equation `\label{scn}` (Section 3.2): `qPochInf_neg_X_sq_eq_scSeries`.
- Lemma 3.3 (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1a) and (7.1b)):
  `ascSeries`, `ascSeries_even`, `ascSeries_even_qPochInf`, `ascSeries_odd_mul`, `ascSeries_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02933

open PowerSeries
open scoped BigOperators Finset PowerSeries

/-! ### Generating series definitions and basic bridge lemmas -/

section SeriesDefs

/-- Over any commutative ring `R`, the formal $q$-Pochhammer symbol `(-X; X^2)_\infty` equals the
self-conjugate partition generating series `scSeries R`. -/
theorem qPochInf_neg_X_sq_eq_scSeries (R : Type*) [CommRing R] :
    qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) = scSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInf_neg_X_sq_eq_tprod, scSeries_eq_tprod]

/-- Euler's product identity `(X; X)_\infty \cdot P_R(X) = 1` in `R⟦X⟧`. -/
theorem qPochInf_X_X_mul_partitionSeries (R : Type*) [CommRing R] :
    qPochInf (PowerSeries.X : R⟦X⟧) PowerSeries.X * Nat.Partition.partitionSeries R = 1 := by
  rw [qPochInf_X_X_eq_pentagonalSeries]
  exact Nat.Partition.pentagonalSeries_mul_partitionSeries R

/-- Inverse form `(X; X)_\infty^{-1} = P_R(X)` in `R⟦X⟧`. -/
theorem invOfUnit_qPochInf_X_X (R : Type*) [CommRing R] :
    PowerSeries.invOfUnit (qPochInf (PowerSeries.X : R⟦X⟧) PowerSeries.X) 1 =
      Nat.Partition.partitionSeries R := by
  rw [qPochInf_X_X_eq_pentagonalSeries]
  exact PowerSeries.invOfUnit_pentagonalSeries_eq_partitionSeries R

/-- Bivariate generating series $\sum_{\lambda \in \mathcal{P}} x^{n_t(\lambda)} q^{|\lambda|}$
in `(Polynomial R)⟦X⟧`, tracking the number of $t$-hooks of each partition. -/
noncomputable def partitionHookSeries (R : Type*) [Semiring R] (t : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, (Polynomial.X : Polynomial R) ^ (p.hookCount t)

/-- Definitional formula for `partitionHookSeries`. -/
theorem partitionHookSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    partitionHookSeries R t =
      PowerSeries.mk fun n ↦
        ∑ p : n.Partition, (Polynomial.X : Polynomial R) ^ (p.hookCount t) := (rfl)

@[simp, grind =]
theorem coeff_partitionHookSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (partitionHookSeries R t).coeff n =
      ∑ p : n.Partition, (Polynomial.X : Polynomial R) ^ (p.hookCount t) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_partitionHookSeries (R : Type*) [Semiring R] (t : ℕ) :
    (partitionHookSeries R t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partitionHookSeries]
  simp [Nat.Partition.hookCount_of_zero]

@[simp]
theorem map_partitionHookSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (t : ℕ) :
    PowerSeries.map (Polynomial.mapRingHom φ) (partitionHookSeries R t) =
      partitionHookSeries S t := by
  ext n
  simp [coeff_map, map_sum, map_pow]

/-- Evaluating `x = 1` in `partitionHookSeries R t` recovers the ordinary partition generating
series `Nat.Partition.partitionSeries R`. -/
theorem partitionHookSeries_eval_one (R : Type*) [CommSemiring R] (t : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (partitionHookSeries R t) =
      Nat.Partition.partitionSeries R := by
  ext n
  simp [coeff_map, map_sum, map_pow]

/-- Ordinary generating series $\sum_{n \ge 0} asc_t(n) q^n$ of self-conjugate $t$-core
partitions in `R⟦X⟧`. -/
noncomputable def ascSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (asc t n : R)

/-- Definitional formula for `ascSeries`. -/
theorem ascSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    ascSeries R t = PowerSeries.mk fun n ↦ (asc t n : R) := (rfl)

@[simp, grind =]
theorem coeff_ascSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (ascSeries R t).coeff n = (asc t n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_ascSeries (R : Type*) [Semiring R] (t : ℕ) :
    (ascSeries R t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ascSeries, asc_zero, Nat.cast_one]

@[simp]
theorem map_ascSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (t : ℕ) :
    PowerSeries.map φ (ascSeries R t) = ascSeries S t := by
  ext n
  simp [coeff_map]

/-- Ordinary generating series $\sum_{n \ge 0} c_t(n) q^n$ of all $t$-core partitions in
`R⟦X⟧`. -/
noncomputable def coreSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.Partition.numPCorePartitions t n : R)

/-- Definitional formula for `coreSeries`. -/
theorem coreSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    coreSeries R t = PowerSeries.mk fun n ↦ (Nat.Partition.numPCorePartitions t n : R) := (rfl)

@[simp, grind =]
theorem coeff_coreSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (coreSeries R t).coeff n = (Nat.Partition.numPCorePartitions t n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_coreSeries (R : Type*) [Semiring R] (t : ℕ) :
    (coreSeries R t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coreSeries,
    Nat.Partition.numPCorePartitions_zero, Nat.cast_one]

@[simp]
theorem map_coreSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (t : ℕ) :
    PowerSeries.map φ (coreSeries R t) = coreSeries S t := by
  ext n
  simp [coeff_map]

/-- $t$-core / $t$-quotient Cauchy product identity:
`coreSeries R t * expand t _ (partitionSeries R) ^ t = partitionSeries R`. -/
theorem coreSeries_mul_expand_partitionSeries_pow (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    coreSeries R t *
        PowerSeries.expand t (Nat.ne_of_gt ht) (Nat.Partition.partitionSeries R) ^ t =
      Nat.Partition.partitionSeries R := by
  rw [coreSeries_def]
  exact PowerSeries.powerSeriesMk_numPCorePartitions_mul_expand_pow R ht

/-- Explicit product form of the $t$-core generating series:
`coreSeries R t = partitionSeries R * expand t _ (qPochInf X X) ^ t`. -/
theorem coreSeries_eq_partitionSeries_mul_expand_qPochInf_pow (R : Type*) [CommRing R] {t : ℕ}
    (ht : 1 ≤ t) :
    coreSeries R t =
      Nat.Partition.partitionSeries R *
        PowerSeries.expand t (Nat.ne_of_gt ht)
          (qPochInf (PowerSeries.X : R⟦X⟧) PowerSeries.X) ^ t := by
  rw [coreSeries_def, PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries R ht,
    PowerSeries.pCorePowerSeries_def,
    PowerSeries.pentagonalSeriesExpand_of_ne_zero R (Nat.ne_of_gt ht),
    PowerSeries.invOfUnit_pentagonalSeries_eq_partitionSeries, qPochInf_X_X_eq_pentagonalSeries,
    mul_comm]

/-- Denominator-free $q$-Pochhammer identity for $t$-core partitions:
`(X; X)_\infty \cdot coreSeries R t = (X^t; X^t)_\infty^t`. -/
theorem qPochInf_X_X_mul_coreSeries (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    qPochInf (PowerSeries.X : R⟦X⟧) PowerSeries.X * coreSeries R t =
      qPochInf ((PowerSeries.X : R⟦X⟧) ^ t) ((PowerSeries.X : R⟦X⟧) ^ t) ^ t := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  rw [coreSeries_eq_partitionSeries_mul_expand_qPochInf_pow R ht, ← mul_assoc,
    qPochInf_X_X_mul_partitionSeries, one_mul, expand_qPochInf ht0 _ constantCoeff_X, expand_X]

end SeriesDefs

/-! ### Graded bijection factoring lemmas -/

section GradedFactoring

/-- Finite fibers for an additive product weight on `B × C`. -/
theorem finite_prod_add_weight {B C : Type*} {wB : B → ℕ} {wC : C → ℕ}
    (hfinB : ∀ n, Finite {b : B // wB b = n}) (hfinC : ∀ n, Finite {c : C // wC c = n})
    (n : ℕ) : Finite {p : B × C // wB p.1 + wC p.2 = n} := by
  let e : {p : B × C // wB p.1 + wC p.2 = n} ≃
      Σ ab : Finset.antidiagonal n, {b : B // wB b = ab.1.1} × {c : C // wC c = ab.1.2} :=
    { toFun := fun ⟨⟨b, c⟩, hbc⟩ ↦
        ⟨⟨(wB b, wC c), Finset.mem_antidiagonal.mpr hbc⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
      invFun := fun ⟨ab, ⟨b, hb⟩, ⟨c, hc⟩⟩ ↦
        ⟨(b, c), by rw [hb, hc]; exact Finset.mem_antidiagonal.mp ab.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        dsimp only at hx hy ⊢; subst hx; subst hy; rfl }
  have : ∀ ab : Finset.antidiagonal n,
      Finite ({b : B // wB b = ab.1.1} × {c : C // wC c = ab.1.2}) := fun ab ↦ by
    have := hfinB ab.1.1; have := hfinC ab.1.2; infer_instance
  exact Finite.of_equiv _ e.symm

/-- Finite fibers for a positive scalar multiple of a weight function. -/
theorem finite_mul_weight_fiber {A : Type*} {w : A → ℕ} {m : ℕ} (hm : 0 < m)
    (hfin : ∀ n, Finite {a : A // w a = n}) (n : ℕ) :
    Finite {a : A // m * w a = n} := by
  by_cases hdvd : m ∣ n
  · let e : {a : A // m * w a = n} ≃ {a : A // w a = n / m} :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, Nat.mul_div_cancel_left _ hm]⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, Nat.mul_div_cancel' hdvd]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have := hfin (n / m)
    exact Finite.of_equiv _ e.symm
  · have : IsEmpty {a : A // m * w a = n} := ⟨fun ⟨a, ha⟩ ↦ hdvd ⟨w a, ha.symm⟩⟩
    infer_instance

/-- Finite fibers for a `Fin k`-tuple of graded objects whenever single-coordinate fibers are
finite. -/
theorem finite_fin_tuple_weight {A : Type*} {w : A → ℕ} (hfin : ∀ n, Finite {a : A // w a = n}) :
    ∀ k n : ℕ, Finite {ν : Fin k → A // ∑ i : Fin k, w (ν i) = n}
  | 0, n => by
    have : Subsingleton {ν : Fin 0 → A // ∑ i : Fin 0, w (ν i) = n} :=
      ⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    infer_instance
  | k + 1, n => by
    let e : {ν : Fin (k + 1) → A // ∑ i : Fin (k + 1), w (ν i) = n} ≃
        {p : A × (Fin k → A) // w p.1 + ∑ i : Fin k, w (p.2 i) = n} :=
      { toFun := fun ⟨ν, hν⟩ ↦ ⟨(ν 0, fun i ↦ ν i.succ), by
          dsimp only; rw [← Fin.sum_univ_succ (fun i ↦ w (ν i))]; exact hν⟩
        invFun := fun ⟨⟨x₀, xs⟩, h⟩ ↦ ⟨Fin.cons x₀ xs, by
          rwa [Fin.sum_univ_succ, Fin.cons_zero]⟩
        left_inv := fun ⟨ν, _⟩ ↦ Subtype.ext (Fin.cons_self_tail ν)
        right_inv := fun ⟨⟨x₀, xs⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ rfl)) }
    have := finite_prod_add_weight hfin (finite_fin_tuple_weight hfin k) n
    exact Finite.of_equiv _ e.symm

/-- **Graded product bijection lemma**: a weight-additive, value-multiplicative bijection
`e : A ≃ B × C` yields a formal power-series product `fA = fB * fC`. -/
theorem powerSeries_eq_mul_of_equiv {S A B C : Type*} [CommSemiring S]
    (e : A ≃ B × C) (wA : A → ℕ) (wB : B → ℕ) (wC : C → ℕ)
    (vA : A → S) (vB : B → S) (vC : C → S)
    (hfinB : ∀ n, Finite {b : B // wB b = n}) (hfinC : ∀ n, Finite {c : C // wC c = n})
    (hw : ∀ a, wA a = wB (e a).1 + wC (e a).2)
    (hv : ∀ a, vA a = vB (e a).1 * vC (e a).2)
    (fA fB fC : S⟦X⟧)
    (hfA : ∀ n, fA.coeff n = ∑ᶠ a : {a : A // wA a = n}, vA a.1)
    (hfB : ∀ n, fB.coeff n = ∑ᶠ b : {b : B // wB b = n}, vB b.1)
    (hfC : ∀ n, fC.coeff n = ∑ᶠ c : {c : C // wC c = n}, vC c.1) :
    fA = fB * fC := by
  classical
  ext n
  rw [hfA n, coeff_mul]
  let eFiber : {a : A // wA a = n} ≃
      Σ ab : Finset.antidiagonal n, {b : B // wB b = ab.1.1} × {c : C // wC c = ab.1.2} :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨⟨(wB (e a).1, wC (e a).2), Finset.mem_antidiagonal.mpr (by rw [← hw a]; exact ha)⟩,
          ⟨(e a).1, rfl⟩, ⟨(e a).2, rfl⟩⟩
      invFun := fun ⟨ab, ⟨b, hb⟩, ⟨c, hc⟩⟩ ↦
        ⟨e.symm (b, c), by
          rw [hw, e.apply_symm_apply, hb, hc]; exact Finset.mem_antidiagonal.mp ab.2⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ↦ by
        dsimp only at hb hc ⊢
        have h1 : wB (e (e.symm (b, c))).1 = p := by simpa using hb
        have h2 : wC (e (e.symm (b, c))).2 = q := by simpa using hc
        subst h1; subst h2
        exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext
          (Subtype.ext (by simp)) (Subtype.ext (by simp)))) }
  let : ∀ m, Fintype {b : B // wB b = m} := fun m ↦ @Fintype.ofFinite _ (hfinB m)
  let : ∀ m, Fintype {c : C // wC c = m} := fun m ↦ @Fintype.ofFinite _ (hfinC m)
  rw [← finsum_comp_equiv eFiber.symm]
  have hterm : (fun x : Σ ab : Finset.antidiagonal n,
        {b : B // wB b = ab.1.1} × {c : C // wC c = ab.1.2} ↦ vA (eFiber.symm x).1) =
      fun x ↦ vB x.2.1.1 * vC x.2.2.1 := by
    funext ⟨ab, b, c⟩
    change vA (e.symm (b.1, c.1)) = vB b.1 * vC c.1
    rw [hv, e.apply_symm_apply]
  rw [hterm, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    Finset.sum_coe_sort (Finset.antidiagonal n) fun ab ↦
      ∑ p : {b : B // wB b = ab.1} × {c : C // wC c = ab.2}, vB p.1.1 * vC p.2.1]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [hfB ab.1, hfC ab.2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **Graded dilation lemma**: multiplying every weight by `m ≠ 0` corresponds to
`PowerSeries.expand m hm`. -/
theorem coeff_expand_eq_finsum_mul_weight {S A : Type*} [CommRing S]
    {m : ℕ} (hm : m ≠ 0) (w : A → ℕ) (v : A → S) (f : S⟦X⟧)
    (hf : ∀ n, f.coeff n = ∑ᶠ a : {a : A // w a = n}, v a.1) (n : ℕ) :
    (PowerSeries.expand m hm f).coeff n = ∑ᶠ a : {a : A // m * w a = n}, v a.1 := by
  rw [coeff_expand m hm]
  split_ifs with hdvd
  · rw [hf (n / m)]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let e : {a : A // w a = n / m} ≃ {a : A // m * w a = n} :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, Nat.mul_div_cancel' hdvd]⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, Nat.mul_div_cancel_left _ hm_pos]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact finsum_comp_equiv e (f := fun a : {a : A // m * w a = n} ↦ v a.1)
  · have : IsEmpty {a : A // m * w a = n} := ⟨fun ⟨a, ha⟩ ↦ hdvd ⟨w a, ha.symm⟩⟩
    exact (finsum_of_isEmpty _).symm

/-- **Graded tuple-power lemma**: the `k`-th power of a graded power series sums multiplicative
weights over `Fin k`-tuples of given total weight. -/
theorem coeff_pow_eq_finsum_fin_tuple {S A : Type*} [CommSemiring S]
    (w : A → ℕ) (v : A → S) (hfin : ∀ n, Finite {a : A // w a = n}) (f : S⟦X⟧)
    (hf : ∀ n, f.coeff n = ∑ᶠ a : {a : A // w a = n}, v a.1) :
    ∀ k n : ℕ, (f ^ k).coeff n =
      ∑ᶠ ν : {ν : Fin k → A // ∑ i : Fin k, w (ν i) = n}, ∏ i : Fin k, v (ν.1 i)
  | 0, n => by
    rw [pow_zero, coeff_one]
    split_ifs with hn
    · subst hn
      let : Unique {ν : Fin 0 → A // ∑ i : Fin 0, w (ν i) = 0} :=
        ⟨⟨Fin.elim0, by simp⟩, fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
      rw [finsum_unique]; simp
    · have : IsEmpty {ν : Fin 0 → A // ∑ i : Fin 0, w (ν i) = n} :=
        ⟨fun ⟨_, h⟩ ↦ hn (by simpa using h.symm)⟩
      exact (finsum_of_isEmpty _).symm
  | k + 1, n => by
    have hmul : PowerSeries.mk (fun m ↦
          ∑ᶠ ν : {ν : Fin (k + 1) → A // ∑ i : Fin (k + 1), w (ν i) = m},
            ∏ i : Fin (k + 1), v (ν.1 i)) = f * f ^ k := by
      refine powerSeries_eq_mul_of_equiv
        (e := { toFun := fun ν : Fin (k + 1) → A ↦ (ν 0, fun i : Fin k ↦ ν i.succ)
                invFun := fun p ↦ Fin.cons p.1 p.2
                left_inv := fun ν ↦ Fin.cons_self_tail ν
                right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) })
        (wA := fun ν ↦ ∑ i : Fin (k + 1), w (ν i))
        (wB := w) (wC := fun ν ↦ ∑ i : Fin k, w (ν i))
        (vA := fun ν ↦ ∏ i : Fin (k + 1), v (ν i))
        (vB := v) (vC := fun ν ↦ ∏ i : Fin k, v (ν i))
        hfin (finite_fin_tuple_weight hfin k)
        (fun ν ↦ Fin.sum_univ_succ fun i ↦ w (ν i))
        (fun ν ↦ Fin.prod_univ_succ fun i ↦ v (ν i))
        _ f (f ^ k)
        (fun m ↦ PowerSeries.coeff_mk m _) hf (coeff_pow_eq_finsum_fin_tuple w v hfin f hf k)
    rw [pow_succ', ← hmul, PowerSeries.coeff_mk]

/-- Helper connecting `YoungDiagram` fiber finsums to `n.Partition` sums. -/
theorem finsum_youngDiagram_eq_sum_partition {S : Type*} [AddCommMonoid S]
    (v : YoungDiagram → S) (n : ℕ) :
    (∑ᶠ μ : {μ : YoungDiagram // μ.card = n}, v μ.1) =
      ∑ p : n.Partition, v (YoungDiagram.ofPartition p) := by
  have hcomp := finsum_comp_equiv YoungDiagram.equivPartition.symm
    (f := fun μ : {μ : YoungDiagram // μ.card = n} ↦ v μ.1)
  rw [← hcomp, finsum_eq_sum_of_fintype]
  rfl

/-- Helper connecting `IsSelfConjugateDiagram` fiber finsums to `selfConjugates n` sums. -/
theorem finsum_selfConjDiagram_eq_sum {S : Type*} [AddCommMonoid S]
    (v : YoungDiagram → S) (n : ℕ) :
    (∑ᶠ μ : {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n}, v μ.1.1) =
      ∑ p ∈ selfConjugates n, v (YoungDiagram.ofPartition p) := by
  let e1 : {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n} ≃
      {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n} :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.1.2, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1⟩, μ.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := e1.trans (selfConjCardEquivPartition n)
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (selfConjugates n) fun p ↦ v (YoungDiagram.ofPartition p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change v ((selfConjCardEquivPartition n).symm p : YoungDiagram) = _
  rw [selfConjCardEquivPartition_symm_apply]

/-- Helper connecting `IsSelfConjugateDiagram ∧ IsCore t` fiber finsums to `asc t n`. -/
theorem finsum_selfConjCore_one {S : Type*} [Semiring S] (t n : ℕ) :
    (∑ᶠ _ : {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n},
        (1 : S)) = (asc t n : S) := by
  let e1 : {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n} ≃
      {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t ∧ ω.card = n} :=
    { toFun := fun ω ↦ ⟨ω.1.1, ω.1.2.1, ω.1.2.2, ω.2⟩
      invFun := fun ω ↦ ⟨⟨ω.1, ω.2.1, ω.2.2.1⟩, ω.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := e1.trans (selfConjCoreCardEquivPartition t n)
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  simp [asc_def]

end GradedFactoring

/-! ### Han's Theorem 1.4 -/

section HanTheorem

private noncomputable def hookOneFactor (R : Type*) [Semiring R] (k : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun d ↦
    if k + 1 ∣ d then (if d = 0 then (1 : Polynomial R) else Polynomial.X) else 0

private theorem one_sub_X_pow_mul_hookOneFactor (R : Type*) [CommRing R] (k : ℕ) :
    (1 - (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (k + 1)) * hookOneFactor R k =
      1 - PowerSeries.C (1 - Polynomial.X) * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (k + 1) := by
  ext d
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_one, coeff_X_pow_mul', coeff_C_mul_X_pow]
  by_cases hd0 : d = 0
  · subst hd0
    have hlt : ¬ k + 1 ≤ 0 := by omega
    simp [hookOneFactor, hlt]
  · by_cases hdlt : d < k + 1
    · have hndvd : ¬ k + 1 ∣ d := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) hdlt
      have hle : ¬ k + 1 ≤ d := by omega
      have hne : d ≠ k + 1 := by omega
      simp [hookOneFactor, hd0, hndvd, hle, hne]
    · by_cases hdeq : d = k + 1
      · subst hdeq; simp [hookOneFactor]
      · have hle : k + 1 ≤ d := by omega
        have hsub0 : d - (k + 1) ≠ 0 := by omega
        have hdvd_iff : k + 1 ∣ d - (k + 1) ↔ k + 1 ∣ d :=
          ⟨fun ⟨q, hq⟩ ↦ ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hle]⟩,
            fun ⟨q, hq⟩ ↦ ⟨q - 1, by
              cases q with
              | zero => omega
              | succ q => simp only [Nat.add_sub_cancel]; rw [mul_add, mul_one] at hq; omega⟩⟩
        simp [hookOneFactor, hd0, hle, hdeq, hsub0, hdvd_iff]

private theorem coeff_hookOneFactor_eq_finsum (R : Type*) [CommRing R] (k d : ℕ) :
    (hookOneFactor R k).coeff d =
      ∑ᶠ j : {j : ℕ // (k + 1) * j = d},
        (if j.1 = 0 then (1 : Polynomial R) else Polynomial.X) := by
  rw [hookOneFactor, PowerSeries.coeff_mk]
  split_ifs with hdvd hd0
  · subst hd0
    rw [finsum_eq_single (f := fun j : {j : ℕ // (k + 1) * j = 0} ↦
      if j.1 = 0 then (1 : Polynomial R) else Polynomial.X) ⟨0, by simp⟩ fun ⟨j, hj⟩ hne ↦
        absurd (Subtype.ext (by
          rcases mul_eq_zero.mp hj with h1 | h2
          · omega
          · exact h2)) hne]
    simp
  · obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by intro h; subst h; rw [mul_zero] at hq; exact hd0 hq
    rw [finsum_eq_single (f := fun j : {j : ℕ // (k + 1) * j = d} ↦
      if j.1 = 0 then (1 : Polynomial R) else Polynomial.X) ⟨q, hq.symm⟩ fun ⟨j, hj⟩ hne ↦
        absurd (Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (hj.trans hq))) hne]
    simp [hq0]
  · have : IsEmpty {j : ℕ // (k + 1) * j = d} := ⟨fun ⟨j, hj⟩ ↦ hdvd ⟨j, hj.symm⟩⟩
    exact (finsum_of_isEmpty _).symm

private theorem finite_mul_nat_fiber (k d : ℕ) : Finite {j : ℕ // (k + 1) * j = d} := by
  have : Subsingleton {j : ℕ // (k + 1) * j = d} :=
    ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext
      (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (h₁.trans h₂.symm))⟩
  infer_instance

private theorem finite_multTuple_fiber :
    ∀ N d : ℕ, Finite {m : Fin N → ℕ // ∑ i : Fin N, (i.1 + 1) * m i = d}
  | 0, d => by
    have : Subsingleton {m : Fin 0 → ℕ // ∑ i : Fin 0, (i.1 + 1) * m i = d} :=
      ⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    infer_instance
  | N + 1, d => by
    let e : {m : Fin (N + 1) → ℕ // ∑ i : Fin (N + 1), (i.1 + 1) * m i = d} ≃
        {p : (Fin N → ℕ) × ℕ //
          (∑ i : Fin N, (i.1 + 1) * p.1 i) + (N + 1) * p.2 = d} :=
      { toFun := fun ⟨m, hm⟩ ↦ ⟨(fun i ↦ m i.castSucc, m (Fin.last N)), by
          simpa [Fin.val_castSucc, Fin.val_last] using
            (Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ (i.1 + 1) * m i)).symm.trans hm⟩
        invFun := fun ⟨⟨ms, j⟩, h⟩ ↦ ⟨Fin.snoc ms j, by
          rw [Fin.sum_univ_castSucc]
          simpa [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last] using h⟩
        left_inv := fun ⟨m, _⟩ ↦ Subtype.ext (Fin.snoc_init_self m)
        right_inv := fun ⟨⟨ms, j⟩, _⟩ ↦ Subtype.ext (Prod.ext
          (funext fun i ↦ by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])) }
    have := finite_prod_add_weight (finite_multTuple_fiber N) (finite_mul_nat_fiber N) d
    exact Finite.of_equiv _ e.symm

private theorem coeff_prod_hookOneFactor (R : Type*) [CommRing R] :
    ∀ N d : ℕ, (∏ k ∈ Finset.range N, hookOneFactor R k).coeff d =
      ∑ᶠ m : {m : Fin N → ℕ // ∑ i : Fin N, (i.1 + 1) * m i = d},
        ∏ i : Fin N, (if m.1 i = 0 then (1 : Polynomial R) else Polynomial.X)
  | 0, d => by
    rw [Finset.prod_range_zero, coeff_one]
    split_ifs with hd
    · subst hd
      rw [finsum_eq_single
        (f := fun m : {m : Fin 0 → ℕ // ∑ i : Fin 0, (i.1 + 1) * m i = 0} ↦
          ∏ i : Fin 0, if m.1 i = 0 then (1 : Polynomial R) else Polynomial.X)
        ⟨Fin.elim0, by simp⟩ fun _ hne ↦
          absurd (Subtype.ext (funext fun i ↦ Fin.elim0 i)) hne]
      simp
    · have : IsEmpty {m : Fin 0 → ℕ // ∑ i : Fin 0, (i.1 + 1) * m i = d} :=
        ⟨fun ⟨_, h⟩ ↦ hd (by simpa using h.symm)⟩
      exact (finsum_of_isEmpty _).symm
  | N + 1, d => by
    have hmul : PowerSeries.mk (fun n ↦
          ∑ᶠ m : {m : Fin (N + 1) → ℕ // ∑ i : Fin (N + 1), (i.1 + 1) * m i = n},
            ∏ i : Fin (N + 1), (if m.1 i = 0 then (1 : Polynomial R) else Polynomial.X)) =
        (∏ k ∈ Finset.range N, hookOneFactor R k) * hookOneFactor R N := by
      let eSnoc : (Fin (N + 1) → ℕ) ≃ (Fin N → ℕ) × ℕ :=
        { toFun := fun m ↦ (fun i ↦ m i.castSucc, m (Fin.last N))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun m ↦ Fin.snoc_init_self m
          right_inv := fun ⟨ms, j⟩ ↦ Prod.ext
            (funext fun i ↦ by simp [Fin.snoc_castSucc])
            (by simp [Fin.snoc_last]) }
      refine powerSeries_eq_mul_of_equiv
        (e := eSnoc)
        (wA := fun m ↦ ∑ i : Fin (N + 1), (i.1 + 1) * m i)
        (wB := fun m ↦ ∑ i : Fin N, (i.1 + 1) * m i)
        (wC := fun j ↦ (N + 1) * j)
        (vA := fun m ↦ ∏ i : Fin (N + 1), if m i = 0 then (1 : Polynomial R) else Polynomial.X)
        (vB := fun m ↦ ∏ i : Fin N, if m i = 0 then (1 : Polynomial R) else Polynomial.X)
        (vC := fun j ↦ if j = 0 then (1 : Polynomial R) else Polynomial.X)
        (finite_multTuple_fiber N) (finite_mul_nat_fiber N)
        (fun m ↦ by
          change ∑ i : Fin (N + 1), (i.1 + 1) * m i =
            (∑ i : Fin N, (i.1 + 1) * m i.castSucc) + (N + 1) * m (Fin.last N)
          simpa [Fin.val_castSucc, Fin.val_last] using
            Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ (i.1 + 1) * m i))
        (fun m ↦ by
          change (∏ i : Fin (N + 1), if m i = 0 then (1 : Polynomial R) else Polynomial.X) =
            (∏ i : Fin N, if m i.castSucc = 0 then (1 : Polynomial R) else Polynomial.X) *
              if m (Fin.last N) = 0 then (1 : Polynomial R) else Polynomial.X
          exact Fin.prod_univ_castSucc
            (fun i : Fin (N + 1) ↦ if m i = 0 then (1 : Polynomial R) else Polynomial.X))
        _ _ _
        (fun n ↦ PowerSeries.coeff_mk n _)
        (coeff_prod_hookOneFactor R N)
        (coeff_hookOneFactor_eq_finsum R N)
    rw [Finset.prod_range_succ, ← hmul, PowerSeries.coeff_mk]

private theorem partition_parts_eq_sum_replicate {d N : ℕ} (hdN : d ≤ N) (p : d.Partition) :
    ∑ i : Fin N, Multiset.replicate (p.parts.count (i.1 + 1)) (i.1 + 1) = p.parts := by
  ext a
  rw [Multiset.count_sum']
  by_cases ha : 1 ≤ a ∧ a ≤ N
  · let i0 : Fin N := ⟨a - 1, by omega⟩
    rw [Finset.sum_eq_single i0]
    · have hi0 : i0.1 + 1 = a := by dsimp [i0]; omega
      rw [hi0, Multiset.count_replicate_self]
    · intro i _ hi
      have hne : i.1 + 1 ≠ a := by intro h; apply hi; apply Fin.ext; dsimp [i0]; omega
      simp [Multiset.count_replicate, hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [Finset.sum_eq_zero]
    · symm; rw [Multiset.count_eq_zero]
      intro hmem
      exact ha ⟨p.parts_pos hmem, (Multiset.le_sum_of_mem hmem).trans (p.parts_sum.le.trans hdN)⟩
    · intro i _
      have hne : i.1 + 1 ≠ a := by intro h; exact ha ⟨by omega, by have := i.2; omega⟩
      simp [Multiset.count_replicate, hne]

private def partitionEquivMultTuple {d N : ℕ} (hdN : d ≤ N) :
    d.Partition ≃ {m : Fin N → ℕ // ∑ i : Fin N, (i.1 + 1) * m i = d} where
  toFun p :=
    ⟨fun i ↦ p.parts.count (i.1 + 1), by
      calc ∑ i : Fin N, (i.1 + 1) * p.parts.count (i.1 + 1)
          = ∑ i : Fin N, (Multiset.replicate (p.parts.count (i.1 + 1)) (i.1 + 1)).sum := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
        _ = (∑ i : Fin N, Multiset.replicate (p.parts.count (i.1 + 1)) (i.1 + 1)).sum := by
            rw [Multiset.sum_sum]
        _ = p.parts.sum := congrArg Multiset.sum (partition_parts_eq_sum_replicate hdN p)
        _ = d := p.parts_sum⟩
  invFun m :=
    { parts := ∑ i : Fin N, Multiset.replicate (m.1 i) (i.1 + 1)
      parts_pos := fun {a} ha ↦ by
        obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp ha
        have hEq := Multiset.eq_of_mem_replicate hi
        omega
      parts_sum := by
        rw [Multiset.sum_sum]
        calc ∑ i : Fin N, (Multiset.replicate (m.1 i) (i.1 + 1)).sum
            = ∑ i : Fin N, (i.1 + 1) * m.1 i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
          _ = d := m.2 }
  left_inv p := Nat.Partition.ext (partition_parts_eq_sum_replicate hdN p)
  right_inv m := by
    apply Subtype.ext; funext i
    change (∑ j : Fin N, Multiset.replicate (m.1 j) (j.1 + 1)).count (i.1 + 1) = m.1 i
    rw [Multiset.count_sum', Finset.sum_eq_single i]
    · rw [Multiset.count_replicate_self]
    · intro j _ hj
      have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
      simp [Multiset.count_replicate, hne]
    · intro h; exact absurd (Finset.mem_univ i) h

private theorem coeff_partitionHookSeries_one_eq_prod (R : Type*) [CommRing R]
    {d N : ℕ} (hdN : d ≤ N) :
    (partitionHookSeries R 1).coeff d = (∏ k ∈ Finset.range N, hookOneFactor R k).coeff d := by
  rw [coeff_prod_hookOneFactor, ← finsum_comp_equiv (partitionEquivMultTuple hdN),
    finsum_eq_sum_of_fintype, coeff_partitionHookSeries]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (Polynomial.X : Polynomial R) ^ p.hookCount 1 =
    ∏ i : Fin N, if p.parts.count (i.1 + 1) = 0 then (1 : Polynomial R) else Polynomial.X
  rw [Nat.Partition.hookCount_one_eq_card_filter p hdN,
    Fin.prod_univ_eq_prod_range (fun k ↦ if p.parts.count (k + 1) = 0 then (1 : Polynomial R)
      else Polynomial.X),
    Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **Han's Theorem 1.4 for $t = 1$ (denominator-free form)**:
`(X; X)_\infty \cdot \sum_{\lambda} x^{n_1(\lambda)} q^{|\lambda|} = ((1 - x) q; q)_\infty`. -/
theorem partitionHookSeries_one_mul_qPochInf (R : Type*) [CommRing R] :
    qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X * partitionHookSeries R 1 =
      qPochInf (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X) PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  set N := n + 1
  set A : (Polynomial R)⟦X⟧ :=
    ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (k + 1))
  set B : (Polynomial R)⟦X⟧ := ∏ k ∈ Finset.range N, hookOneFactor R k
  have hA : (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣
      qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X - A := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, sub_eq_zero,
      coeff_qPochInf_eq_coeff_prod_range (PowerSeries.X : (Polynomial R)⟦X⟧) constantCoeff_X hd]
    refine congrArg (PowerSeries.coeff (R := Polynomial R) d) ?_
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ']
  have hB : (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣ partitionHookSeries R 1 - B := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, sub_eq_zero]
    exact coeff_partitionHookSeries_one_eq_prod R (Nat.le_of_lt hd)
  have hAB : (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣
      qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X * partitionHookSeries R 1 -
        A * B := by
    rw [show qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X *
        partitionHookSeries R 1 - A * B =
      (qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X - A) *
        partitionHookSeries R 1 + A * (partitionHookSeries R 1 - B) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  have hcoeff : (qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X *
      partitionHookSeries R 1).coeff n = (A * B).coeff n := by
    have h0 := X_pow_dvd_iff.mp hAB n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hcoeff, coeff_qPochInf_eq_coeff_prod_range _ constantCoeff_X (Nat.lt_succ_self n)]
  refine congrArg (PowerSeries.coeff (R := Polynomial R) n) ?_
  dsimp only [A, B]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [one_sub_X_pow_mul_hookOneFactor, mul_assoc, ← pow_succ']

/-- **Han's Theorem 1.4 for $t = 1$ (explicit quotient form)**:
`\sum_{\lambda} x^{n_1(\lambda)} q^{|\lambda|} = ((1 - x) q; q)_\infty / (q; q)_\infty`. -/
theorem partitionHookSeries_one (R : Type*) [CommRing R] :
    partitionHookSeries R 1 =
      qPochInf (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X) PowerSeries.X *
        PowerSeries.invOfUnit
          (qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X) 1 := by
  rw [← partitionHookSeries_one_mul_qPochInf R, mul_comm (qPochInf _ _), mul_assoc,
    mul_invOfUnit _ 1 (by simp), mul_one]

/-- Factoring the $t$-hook generating series through the Littlewood $t$-core / $t$-quotient
bijection:
`partitionHookSeries R t = map C (coreSeries R t) * expand t _ (partitionHookSeries R 1) ^ t`. -/
theorem partitionHookSeries_eq_coreSeries_mul_expand_pow (R : Type*) [CommRing R]
    {t : ℕ} (ht : 1 ≤ t) :
    partitionHookSeries R t =
      PowerSeries.map Polynomial.C (coreSeries R t) *
        PowerSeries.expand t (Nat.ne_of_gt ht) (partitionHookSeries R 1) ^ t := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  have hfinCore : ∀ n, Finite {ω : {ω : YoungDiagram // ω.IsCore t} // ω.1.card = n} :=
    fun n ↦ Finite.of_equiv {π : n.Partition // π.IsCore t}
      (YoungDiagram.coreCardEquivPartition t n).symm
  have hfinYD : ∀ n, Finite {μ : YoungDiagram // μ.card = n} :=
    fun n ↦ Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
  refine powerSeries_eq_mul_of_equiv
    (e := littlewoodEquiv t ht)
    (wA := YoungDiagram.card)
    (wB := fun ω : {ω : YoungDiagram // ω.IsCore t} ↦ ω.1.card)
    (wC := fun ν : Fin t → YoungDiagram ↦ t * ∑ i : Fin t, (ν i).card)
    (vA := fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount t))
    (vB := fun _ ↦ (1 : Polynomial R))
    (vC := fun ν : Fin t → YoungDiagram ↦
      ∏ i : Fin t, (Polynomial.X : Polynomial R) ^ ((ν i).hookCount 1))
    hfinCore (finite_mul_weight_fiber ht (finite_fin_tuple_weight hfinYD t))
    (fun μ ↦ card_eq_card_littlewoodCore_add t ht μ)
    (fun μ ↦ by
      rw [one_mul, Finset.prod_pow_eq_pow_sum, hookCount_eq_sum_littlewood_one t ht μ])
    (partitionHookSeries R t)
    (PowerSeries.map Polynomial.C (coreSeries R t))
    (PowerSeries.expand t ht0 (partitionHookSeries R 1) ^ t)
    (fun n ↦ by
      rw [coeff_partitionHookSeries,
        finsum_youngDiagram_eq_sum_partition
          (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount t)) n]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.Partition.hookCount_def])
    (fun n ↦ by
      rw [coeff_map, coeff_coreSeries,
        ← finsum_comp_equiv (YoungDiagram.coreCardEquivPartition t n).symm,
        finsum_eq_sum_of_fintype]
      simp [Nat.Partition.numPCorePartitions_def, Fintype.card_subtype])
    (fun n ↦ by
      rw [← map_pow]
      refine coeff_expand_eq_finsum_mul_weight ht0
        (fun ν : Fin t → YoungDiagram ↦ ∑ i : Fin t, (ν i).card)
        (fun ν ↦ ∏ i : Fin t, (Polynomial.X : Polynomial R) ^ ((ν i).hookCount 1))
        ((partitionHookSeries R 1) ^ t) (fun m ↦ ?_) n
      exact coeff_pow_eq_finsum_fin_tuple YoungDiagram.card
        (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount 1)) hfinYD
        (partitionHookSeries R 1) (fun k ↦ by
          rw [coeff_partitionHookSeries,
            finsum_youngDiagram_eq_sum_partition
              (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount 1)) k]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.Partition.hookCount_def]) t m)

/-- **Han's Theorem 1.4 (`\label{Han-Thm1.4}`, denominator-free form)**: for every integer
$t \ge 1$ and commutative ring `R`,
`(q; q)_\infty \cdot \sum_{\lambda \in \mathcal{P}} x^{n_t(\lambda)} q^{|\lambda|} =
((1 - x) q^t; q^t)_\infty^t`. -/
theorem qPochInf_X_X_mul_partitionHookSeries (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X * partitionHookSeries R t =
      qPochInf (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ t)
        (PowerSeries.X ^ t) ^ t := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  have h1 : qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ t)
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ t) *
      PowerSeries.expand t ht0 (partitionHookSeries R 1) =
      qPochInf (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ t) (PowerSeries.X ^ t) := by
    have h := congrArg (PowerSeries.expand t ht0) (partitionHookSeries_one_mul_qPochInf R)
    rw [map_mul, expand_qPochInf ht0 _ constantCoeff_X, expand_qPochInf ht0 _ constantCoeff_X,
      map_mul, expand_C, expand_X] at h
    exact h
  have hcore : qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X *
      PowerSeries.map Polynomial.C (coreSeries R t) =
      qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ t)
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ t) ^ t := by
    have h := congrArg (PowerSeries.map (Polynomial.C : R →+* Polynomial R))
      (qPochInf_X_X_mul_coreSeries R ht)
    rw [map_mul, map_qPochInf, map_X, map_pow, map_qPochInf, map_pow, map_X] at h
    exact h
  rw [partitionHookSeries_eq_coreSeries_mul_expand_pow R ht, ← mul_assoc, hcore, ← mul_pow, h1]

/-- **Han's Theorem 1.4 (`\label{Han-Thm1.4}`, explicit quotient form)**: for every integer
$t \ge 1$ and commutative ring `R`,
`\sum_{\lambda \in \mathcal{P}} x^{n_t(\lambda)} q^{|\lambda|} =
((1 - x) q^t; q^t)_\infty^t / (q; q)_\infty`. -/
theorem partitionHookSeries_eq (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    partitionHookSeries R t =
      qPochInf (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ t)
          (PowerSeries.X ^ t) ^ t *
        PowerSeries.invOfUnit
          (qPochInf (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X) 1 := by
  rw [← qPochInf_X_X_mul_partitionHookSeries R ht, mul_comm (qPochInf _ _), mul_assoc,
    mul_invOfUnit _ 1 (by simp), mul_one]

/-- Coefficient formula for the $x \mapsto x^2$ specialization of `partitionHookSeries R 1`. -/
theorem coeff_map_compRingHom_sq_partitionHookSeries_one (R : Type*) [CommSemiring R] (n : ℕ) :
    (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
      (partitionHookSeries R 1)).coeff n =
      ∑ p : n.Partition, (Polynomial.X : Polynomial R) ^ (2 * p.hookCount 1) := by
  rw [coeff_map, coeff_partitionHookSeries, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_pow]
  change ((Polynomial.X : Polynomial R).comp ((Polynomial.X : Polynomial R) ^ 2)) ^
    p.hookCount 1 = _
  rw [Polynomial.X_comp, ← pow_mul]

/-- Specialized $(x \mapsto x^2, q \mapsto q^{2t})$ corollary of Han's Theorem 1.4 for $t = 1$
(denominator-free form), used in the proof of Theorem 1.1. -/
theorem expand_map_sq_partitionHookSeries_one_mul_qPochInf (R : Type*) [CommRing R]
    {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.expand (2 * t) (by omega)
        (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
          (partitionHookSeries R 1)) *
      qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t)) =
      qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t)) := by
  have h2t : 2 * t ≠ 0 := by omega
  let φ : Polynomial R →+* Polynomial R :=
    Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2)
  have hφ : φ (1 - Polynomial.X) = 1 - (Polynomial.X : Polynomial R) ^ 2 := by
    change ((1 - Polynomial.X : Polynomial R)).comp ((Polynomial.X : Polynomial R) ^ 2) = _
    simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have h1 := congrArg (PowerSeries.map φ) (partitionHookSeries_one_mul_qPochInf R)
  rw [map_mul, map_qPochInf, map_X, map_qPochInf, map_mul, map_C, map_X, hφ] at h1
  have h2 := congrArg (PowerSeries.expand (2 * t) h2t) h1
  rw [map_mul, expand_qPochInf h2t _ constantCoeff_X, expand_qPochInf h2t _ constantCoeff_X,
    map_mul, expand_C, expand_X, mul_comm] at h2
  exact h2

/-- Specialized $(x \mapsto x^2, q \mapsto q^{2t})$ corollary of Han's Theorem 1.4 for $t = 1$
(explicit quotient form). -/
theorem expand_map_sq_partitionHookSeries_one (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.expand (2 * t) (by omega)
        (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
          (partitionHookSeries R 1)) =
      qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t)) *
      PowerSeries.invOfUnit
        (qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
          ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))) 1 := by
  have h2t : 2 * t ≠ 0 := by omega
  rw [← expand_map_sq_partitionHookSeries_one_mul_qPochInf R ht, mul_assoc,
    mul_invOfUnit _ 1 (by simp [map_pow, constantCoeff_X, h2t]), mul_one]

end HanTheorem

/-! ### Lemma 3.3 (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1a) and (7.1b)) -/

section GeneratingSCCores

private theorem finite_selfConjCore_fiber (t n : ℕ) :
    Finite {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n} := by
  let e1 : {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n} ≃
      {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t ∧ ω.card = n} :=
    { toFun := fun ω ↦ ⟨ω.1.1, ω.1.2.1, ω.1.2.2, ω.2⟩
      invFun := fun ω ↦ ⟨⟨ω.1, ω.2.1, ω.2.2.1⟩, ω.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ (e1.trans (selfConjCoreCardEquivPartition t n)).symm

private theorem finite_selfConj_fiber (n : ℕ) :
    Finite {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n} := by
  let e1 : {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n} ≃
      {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n} :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.1.2, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1⟩, μ.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ (e1.trans (selfConjCardEquivPartition n)).symm

/-- Bijective generating-series factorization of self-conjugate partitions for even $t \ge 1$:
`scSeries R = ascSeries R t * expand (2 * t) _ (partitionSeries R) ^ (t / 2)`. -/
theorem scSeries_eq_ascSeries_mul_even (R : Type*) [CommRing R] {t : ℕ}
    (ht : 1 ≤ t) (heven : Even t) :
    scSeries R =
      ascSeries R t *
        PowerSeries.expand (2 * t) (by omega) (Nat.Partition.partitionSeries R) ^ (t / 2) := by
  have h2t : 2 * t ≠ 0 := by omega
  have hfinYD : ∀ n, Finite {μ : YoungDiagram // μ.card = n} :=
    fun n ↦ Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
  refine powerSeries_eq_mul_of_equiv
    (e := selfConjLittlewoodEquivEven t ht heven)
    (wA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ μ.1.card)
    (wB := fun ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ↦ ω.1.card)
    (wC := fun ν : Fin (t / 2) → YoungDiagram ↦ 2 * t * ∑ i : Fin (t / 2), (ν i).card)
    (vA := fun _ ↦ (1 : R)) (vB := fun _ ↦ (1 : R))
    (vC := fun _ ↦ ∏ _i : Fin (t / 2), (1 : R))
    (finite_selfConjCore_fiber t)
    (finite_mul_weight_fiber (by omega) (finite_fin_tuple_weight hfinYD (t / 2)))
    (fun μ ↦ card_selfConjLittlewoodEquivEven t ht heven μ)
    (fun _ ↦ by simp)
    (scSeries R) (ascSeries R t)
    (PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) ^ (t / 2))
    (fun n ↦ by
      rw [coeff_scSeries, finsum_selfConjDiagram_eq_sum (fun _ ↦ (1 : R)) n]
      simp [sc_def])
    (fun n ↦ by rw [coeff_ascSeries, finsum_selfConjCore_one])
    (fun n ↦ by
      rw [← map_pow]
      refine coeff_expand_eq_finsum_mul_weight h2t
        (fun ν : Fin (t / 2) → YoungDiagram ↦ ∑ i : Fin (t / 2), (ν i).card)
        (fun _ ↦ ∏ _i : Fin (t / 2), (1 : R))
        ((Nat.Partition.partitionSeries R) ^ (t / 2)) (fun m ↦ ?_) n
      exact coeff_pow_eq_finsum_fin_tuple YoungDiagram.card (fun _ ↦ (1 : R)) hfinYD
        (Nat.Partition.partitionSeries R) (fun k ↦ by
          rw [Nat.Partition.coeff_partitionSeries,
            finsum_youngDiagram_eq_sum_partition (fun _ ↦ (1 : R)) k]
          simp) (t / 2) m)

/-- **Lemma 3.3 (1) (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1a))**: for even $t \ge 1$
and any commutative ring `R`,
`\sum_{n \ge 0} asc_t(n) q^n = scSeries R \cdot (q^{2t}; q^{2t})_\infty^{t / 2}`. -/
theorem ascSeries_even (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    ascSeries R t =
      scSeries R *
        qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^
          (t / 2) := by
  have h2t : 2 * t ≠ 0 := by omega
  have hinv : PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) *
      qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) = 1 := by
    rw [← expand_X (R := R) (2 * t) h2t, ← expand_qPochInf h2t _ constantCoeff_X, ← map_mul,
      mul_comm (Nat.Partition.partitionSeries R), qPochInf_X_X_mul_partitionSeries, map_one]
  calc ascSeries R t
      = ascSeries R t *
          (PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) *
            qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
              ((PowerSeries.X : R⟦X⟧) ^ (2 * t))) ^ (t / 2) := by
        rw [hinv, one_pow, mul_one]
    _ = (ascSeries R t *
          PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) ^ (t / 2)) *
          qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
            ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^ (t / 2) := by
        rw [mul_pow, mul_assoc]
    _ = scSeries R *
          qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
            ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^ (t / 2) := by
        rw [← scSeries_eq_ascSeries_mul_even R ht heven]

/-- **Lemma 3.3 (1) (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1a), $q$-Pochhammer
form)**: for even $t \ge 1$ and any commutative ring `R`,
`\sum_{n \ge 0} asc_t(n) q^n = (-q; q^2)_\infty \cdot (q^{2t}; q^{2t})_\infty^{t / 2}`. -/
theorem ascSeries_even_qPochInf (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    ascSeries R t =
      qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
        qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^
          (t / 2) := by
  rw [qPochInf_neg_X_sq_eq_scSeries, ascSeries_even R ht heven]

/-- Bijective generating-series factorization of self-conjugate partitions for odd $t$:
`scSeries R = ascSeries R t * expand (2 * t) _ (partitionSeries R) ^ ((t - 1) / 2) *
expand t _ (scSeries R)`. -/
theorem scSeries_eq_ascSeries_mul_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    scSeries R =
      ascSeries R t *
        PowerSeries.expand (2 * t) (by obtain ⟨k, rfl⟩ := hodd; omega)
          (Nat.Partition.partitionSeries R) ^ ((t - 1) / 2) *
        PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (scSeries R) := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 2 * t ≠ 0 := by omega
  have hfinYD : ∀ n, Finite {μ : YoungDiagram // μ.card = n} :=
    fun n ↦ Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
  let wTuple : (Fin ((t - 1) / 2) → YoungDiagram) → ℕ :=
    fun ν ↦ 2 * t * ∑ i : Fin ((t - 1) / 2), (ν i).card
  let wMid : {μ : YoungDiagram // IsSelfConjugateDiagram μ} → ℕ := fun τ ↦ t * τ.1.card
  have hfinTuple : ∀ n, Finite {ν : Fin ((t - 1) / 2) → YoungDiagram // wTuple ν = n} :=
    finite_mul_weight_fiber (by omega) (finite_fin_tuple_weight hfinYD ((t - 1) / 2))
  have hfinMid : ∀ n,
      Finite {τ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wMid τ = n} :=
    finite_mul_weight_fiber ht finite_selfConj_fiber
  let wRight : (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} → ℕ :=
    fun p ↦ wTuple p.1 + wMid p.2
  have hfinRight : ∀ n, Finite {p : (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wRight p = n} :=
    finite_prod_add_weight hfinTuple hfinMid
  let rightSeries : R⟦X⟧ :=
    PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) ^ ((t - 1) / 2) *
      PowerSeries.expand t ht0 (scSeries R)
  have hright : rightSeries = PowerSeries.mk fun n ↦
      ∑ᶠ _ : {p : (Fin ((t - 1) / 2) → YoungDiagram) ×
          {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wRight p = n}, (1 : R) := by
    symm
    refine powerSeries_eq_mul_of_equiv
      (e := Equiv.refl _)
      (wA := wRight) (wB := wTuple) (wC := wMid)
      (vA := fun _ ↦ (1 : R))
      (vB := fun _ ↦ ∏ _i : Fin ((t - 1) / 2), (1 : R))
      (vC := fun _ ↦ (1 : R))
      hfinTuple hfinMid (fun _ ↦ rfl) (fun _ ↦ by simp)
      _ (PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) ^ ((t - 1) / 2))
      (PowerSeries.expand t ht0 (scSeries R))
      (fun n ↦ PowerSeries.coeff_mk n _)
      (fun n ↦ by
        rw [← map_pow]
        refine coeff_expand_eq_finsum_mul_weight h2t
          (fun ν : Fin ((t - 1) / 2) → YoungDiagram ↦ ∑ i : Fin ((t - 1) / 2), (ν i).card)
          (fun _ ↦ ∏ _i : Fin ((t - 1) / 2), (1 : R))
          ((Nat.Partition.partitionSeries R) ^ ((t - 1) / 2)) (fun m ↦ ?_) n
        exact coeff_pow_eq_finsum_fin_tuple YoungDiagram.card (fun _ ↦ (1 : R)) hfinYD
          (Nat.Partition.partitionSeries R) (fun k ↦ by
            rw [Nat.Partition.coeff_partitionSeries,
              finsum_youngDiagram_eq_sum_partition (fun _ ↦ (1 : R)) k]
            simp) ((t - 1) / 2) m)
      (fun n ↦ coeff_expand_eq_finsum_mul_weight ht0
        (fun τ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ τ.1.card)
        (fun _ ↦ (1 : R)) (scSeries R) (fun m ↦ by
          rw [coeff_scSeries, finsum_selfConjDiagram_eq_sum (fun _ ↦ (1 : R)) m]
          simp [sc_def]) n)
  rw [mul_assoc]
  refine powerSeries_eq_mul_of_equiv
    (e := selfConjLittlewoodEquivOdd t hodd)
    (wA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ μ.1.card)
    (wB := fun ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ↦ ω.1.card)
    (wC := wRight)
    (vA := fun _ ↦ (1 : R)) (vB := fun _ ↦ (1 : R)) (vC := fun _ ↦ (1 : R))
    (finite_selfConjCore_fiber t) hfinRight
    (fun μ ↦ by
      have h := card_selfConjLittlewoodEquivOdd t hodd μ
      dsimp only [wRight, wTuple, wMid]
      omega)
    (fun _ ↦ (one_mul 1).symm)
    (scSeries R) (ascSeries R t) rightSeries
    (fun n ↦ by
      rw [coeff_scSeries, finsum_selfConjDiagram_eq_sum (fun _ ↦ (1 : R)) n]
      simp [sc_def])
    (fun n ↦ by rw [coeff_ascSeries, finsum_selfConjCore_one])
    (fun n ↦ by rw [hright, PowerSeries.coeff_mk])

/-- **Lemma 3.3 (2) (`\label{generatingSCcores}`, `scSeries` form)**: for odd $t$ and any
commutative ring `R`,
`ascSeries R t * expand t _ (scSeries R) = scSeries R * (q^{2t}; q^{2t})_\infty^{(t - 1) / 2}`. -/
theorem ascSeries_odd_mul_scSeries (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    ascSeries R t * PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (scSeries R) =
      scSeries R *
        qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^
          ((t - 1) / 2) := by
  have ht0 : t ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have h2t : 2 * t ≠ 0 := by omega
  have hinv : PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) *
      qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) = 1 := by
    rw [← expand_X (R := R) (2 * t) h2t, ← expand_qPochInf h2t _ constantCoeff_X, ← map_mul,
      mul_comm (Nat.Partition.partitionSeries R), qPochInf_X_X_mul_partitionSeries, map_one]
  calc ascSeries R t * PowerSeries.expand t ht0 (scSeries R)
      = ascSeries R t * PowerSeries.expand t ht0 (scSeries R) *
          (PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) *
            qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
              ((PowerSeries.X : R⟦X⟧) ^ (2 * t))) ^ ((t - 1) / 2) := by
        rw [hinv, one_pow, mul_one]
    _ = (ascSeries R t *
          PowerSeries.expand (2 * t) h2t (Nat.Partition.partitionSeries R) ^ ((t - 1) / 2) *
          PowerSeries.expand t ht0 (scSeries R)) *
          qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
            ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^ ((t - 1) / 2) := by
        rw [mul_pow]; ring
    _ = scSeries R *
          qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t))
            ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^ ((t - 1) / 2) := by
        rw [← scSeries_eq_ascSeries_mul_odd R hodd]

/-- **Lemma 3.3 (2) (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1b), denominator-free
form)**: for odd $t$ and any commutative ring `R`,
`ascSeries R t * (-q^t; q^{2t})_\infty =
(-q; q^2)_\infty * (q^{2t}; q^{2t})_\infty^{(t - 1) / 2}`. -/
theorem ascSeries_odd_mul (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    ascSeries R t *
        qPochInf (-(PowerSeries.X : R⟦X⟧) ^ t) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) =
      qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
        qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^
          ((t - 1) / 2) := by
  have ht0 : t ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hexp : PowerSeries.expand t ht0 (scSeries R) =
      qPochInf (-(PowerSeries.X : R⟦X⟧) ^ t) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) := by
    rw [← qPochInf_neg_X_sq_eq_scSeries, expand_qPochInf ht0 _ (by simp), map_neg, map_pow,
      expand_X, ← pow_mul, mul_comm t 2]
  rw [← hexp, qPochInf_neg_X_sq_eq_scSeries]
  exact ascSeries_odd_mul_scSeries R hodd

/-- **Lemma 3.3 (2) (`\label{generatingSCcores}`, Garvan–Kim–Stanton (7.1b), explicit quotient
form)**: for odd $t$ and any commutative ring `R`,
`\sum_{n \ge 0} asc_t(n) q^n =
(-q; q^2)_\infty \cdot (q^{2t}; q^{2t})_\infty^{(t - 1) / 2} / (-q^t; q^{2t})_\infty`. -/
theorem ascSeries_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    ascSeries R t =
      qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
        qPochInf ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ((PowerSeries.X : R⟦X⟧) ^ (2 * t)) ^
          ((t - 1) / 2) *
        PowerSeries.invOfUnit
          (qPochInf (-(PowerSeries.X : R⟦X⟧) ^ t) ((PowerSeries.X : R⟦X⟧) ^ (2 * t))) 1 := by
  have ht0 : t ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [← ascSeries_odd_mul R hodd, mul_assoc,
    mul_invOfUnit _ 1 (by simp [map_pow, constantCoeff_X, ht0]), mul_one]

end GeneratingSCCores

end Papers.arxiv_2312_02933

end
