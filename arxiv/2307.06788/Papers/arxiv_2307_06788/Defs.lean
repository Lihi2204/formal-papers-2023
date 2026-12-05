module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MobiusPotential
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Definitions and Algebraic Identities for Random Polynomials and Iterated Derivatives

This module defines the standing objects of Michelen and Vu (`arXiv:2307.06788`, Section 1):

- `randPoly`: the random monic polynomial $P_n(z) = \prod_{j=0}^{n-1} (z - Z_j(\omega))$.
- `iteratedDerivPoly`: the $k$-th formal derivative $P_n^{(k)}$ and its elementary symmetric
  expansion $P_n^{(k)} = k! \sum_{|S|=k} \prod_{j \notin S} (X - Z_j(\omega))$.
- `ratDerivRatio`: the normalized ratio $S_n(z) = P_n^{(k)}(z) / (k! P_n(z))$ and its expansion
  $S_n(z) = \sum_{0 \le i_1 < \dots < i_k < n} \prod_{\ell=1}^k (z - Z_{i_\ell}(\omega))^{-1}$
  away from the roots of $P_n$.
- `rootEmpiricalMeasure`, `derivRootEmpiricalMeasure`, `rootEmpiricalSphereMeasure`,
  `derivRootEmpiricalSphereMeasure`, `sphereLaw`: empirical probability measures $\mu_n$ of $P_n$
  and $\nu_n^{(k)}$ of $P_n^{(k)}$ on $\mathbb{C}$ and on the Riemann sphere
  $\widehat{\mathbb{C}} = \mathrm{OnePoint}\;\mathbb{C}$.
- `HasFiniteSupport`, `decouplingDim`, `IsSmallOrPole`: support finiteness predicate for $\mu$,
  the threshold $L(k) = 2^{k+2} k$, and the anti-concentration small-ball/pole predicate
  $|S_n(z)| \le 1$ (with $|S_n(z)| = +\infty$ at poles of $S_n$).
-/

public section

open Filter MeasureTheory Polynomial Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_06788

/-! ### 1. Random Polynomials and Iterated Derivatives -/

/-- The random monic polynomial $P_n(z) = \prod_{j=0}^{n-1} (z - Z_j(\omega))$. -/
noncomputable def randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) : ℂ[X] :=
  ∏ j ∈ Finset.range n, (X - C (Z j ω))

/-- `randPoly Z n ω` is monic. -/
theorem randPoly_monic {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `randPoly Z n ω` is nonzero. -/
theorem randPoly_ne_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randPoly Z n ω ≠ 0 :=
  (randPoly_monic Z n ω).ne_zero

/-- The degree of `randPoly Z n ω` is `n`. -/
@[simp]
theorem natDegree_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).natDegree = n := by
  unfold randPoly
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp

/-- Evaluation of `randPoly Z n ω` at `z : ℂ`. -/
@[simp]
theorem eval_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) :
    (randPoly Z n ω).eval z = ∏ j ∈ Finset.range n, (z - Z j ω) := by
  unfold randPoly
  rw [eval_prod]
  simp

/-- The multiset of roots of `randPoly Z n ω` is the image of `Finset.range n` under `Z · ω`. -/
theorem roots_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).roots = (Finset.range n).val.map (fun j ↦ Z j ω) := by
  unfold randPoly
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
  simp [roots_X_sub_C]

/-- `randPoly Z n ω` has `n` roots counted with multiplicity. -/
@[simp]
theorem card_roots_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).roots.card = n := by
  rw [roots_randPoly, Multiset.card_map, Finset.card_val, Finset.card_range]

/-- The $k$-th formal derivative $P_n^{(k)}$ of `randPoly Z n ω`. -/
noncomputable def iteratedDerivPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) : ℂ[X] :=
  (Polynomial.derivative^[k]) (randPoly Z n ω)

/-- Leading coefficient of $P_n^{(k)}$ for $k \le n$. -/
theorem coeff_natDegree_iteratedDerivPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k ≤ n)
    (ω : Ω) :
    (iteratedDerivPoly Z k n ω).coeff (n - k) = (n.descFactorial k : ℂ) := by
  unfold iteratedDerivPoly
  rw [coeff_iterate_derivative]
  have h1 : n - k + k = n := Nat.sub_add_cancel hk
  have hdeg : (randPoly Z n ω).natDegree = n := natDegree_randPoly Z n ω
  have hlc : (randPoly Z n ω).coeff n = 1 := by
    simpa [hdeg] using (randPoly_monic Z n ω).coeff_natDegree
  rw [h1, hlc, nsmul_eq_mul, mul_one]

/-- For $k \le n$, $P_n^{(k)}$ is nonzero. -/
theorem iteratedDerivPoly_ne_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    iteratedDerivPoly Z k n ω ≠ 0 := by
  intro h0
  have hc := coeff_natDegree_iteratedDerivPoly Z hk ω
  rw [h0, coeff_zero] at hc
  have hpos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hk
  exact (Nat.cast_ne_zero.mpr hpos.ne') hc.symm

/-- For $k \le n$, $\deg P_n^{(k)} = n - k$. -/
@[simp]
theorem natDegree_iteratedDerivPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    (iteratedDerivPoly Z k n ω).natDegree = n - k := by
  apply le_antisymm
  · unfold iteratedDerivPoly
    calc
      ((Polynomial.derivative^[k]) (randPoly Z n ω)).natDegree ≤
          (randPoly Z n ω).natDegree - k := natDegree_iterate_derivative _ _
      _ = n - k := by rw [natDegree_randPoly]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_natDegree_iteratedDerivPoly Z hk ω]
    have hpos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hk
    exact Nat.cast_ne_zero.mpr hpos.ne'

/-- For $k \le n$, $P_n^{(k)}$ splits over $\mathbb{C}$ and has $n - k$ roots counted with
multiplicity. -/
@[simp]
theorem card_roots_iteratedDerivPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    (iteratedDerivPoly Z k n ω).roots.card = n - k := by
  rw [← natDegree_iteratedDerivPoly Z hk ω]
  exact IsAlgClosed.card_roots_eq_natDegree

/-! ### 2. Elementary Symmetric Expansion of Iterated Derivatives -/

private lemma derivative_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    Polynomial.derivative (∏ j ∈ s, (X - C (a j))) =
      ∑ m ∈ s, ∏ j ∈ s.erase m, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb, derivative_mul, ih, Finset.sum_insert hb, Finset.erase_insert hb,
      Finset.mul_sum]
    have hd : Polynomial.derivative (X - C (a b)) = 1 := by simp
    rw [hd, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : b ≠ m := fun h ↦ hb (h ▸ hm)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hb])]

private lemma iterate_derivative_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℂ) (k : ℕ) :
    (Polynomial.derivative^[k]) (∏ j ∈ s, (X - C (a j))) =
      C (k.factorial : ℂ) *
        ∑ t ∈ s.powersetCard k, ∏ j ∈ s \ t, (X - C (a j)) := by
  induction k with
  | zero =>
    simp [Finset.powersetCard_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_sum]
    simp_rw [derivative_prod_linear]
    have hswap :
        (∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, ∏ j ∈ (s \ t).erase m, (X - C (a j))) =
        ∑ u ∈ s.powersetCard (k + 1), C ((k + 1 : ℕ) : ℂ) * ∏ j ∈ s \ u, (X - C (a j)) := by
      let f : Finset ι → ℂ[X] := fun u ↦ ∏ j ∈ s \ u, (X - C (a j))
      have hrewrite :
          (∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, ∏ j ∈ (s \ t).erase m, (X - C (a j))) =
          ∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, f (insert m t) := by
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f]
        congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
        tauto
      rw [hrewrite]
      have hcard_fib : ∀ u ∈ s.powersetCard (k + 1),
          (∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, if insert m t = u then f u else 0) =
            C ((k + 1 : ℕ) : ℂ) * f u := by
        intro u hu
        rw [Finset.mem_powersetCard] at hu
        have hinner : ∀ t ∈ s.powersetCard k,
            (∑ m ∈ s \ t, if insert m t = u then f u else 0) =
              if t ⊆ u then f u else 0 := by
          intro t ht
          rw [Finset.mem_powersetCard] at ht
          by_cases hsub : t ⊆ u
          · rw [ite_eq_left hsub]
            have hdiff_card : (u \ t).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hu.2, ht.2]
              omega
            obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hdiff_card
            have hm₀_mem : m₀ ∈ s \ t := by
              have : m₀ ∈ u \ t := hm₀ ▸ Finset.mem_singleton_self m₀
              rw [Finset.mem_sdiff] at this ⊢
              exact ⟨hu.1 this.1, this.2⟩
            rw [Finset.sum_eq_single m₀]
            · have hins : insert m₀ t = u := by
                ext x
                by_cases hxm : x = m₀
                · subst hxm
                  have : x ∈ u \ t := hm₀ ▸ Finset.mem_singleton_self x
                  have hxu := (Finset.mem_sdiff.mp this).1
                  simp [hxu]
                · have hnot_diff : x ∉ u \ t := by
                    rw [hm₀, Finset.mem_singleton]
                    exact hxm
                  rw [Finset.mem_sdiff, not_and_or, not_not] at hnot_diff
                  simp only [Finset.mem_insert, hxm, false_or]
                  exact ⟨fun hxt ↦ hsub hxt, fun hxu ↦ hnot_diff.resolve_left (fun h ↦ h hxu)⟩
              exact ite_eq_left hins
            · intro m hm hm_ne
              refine ite_eq_right fun hins ↦ False.elim (hm_ne ?_)
              have hmu : m ∈ u \ t := by
                rw [Finset.mem_sdiff] at hm ⊢
                exact ⟨hins ▸ Finset.mem_insert_self m t, hm.2⟩
              rw [hm₀, Finset.mem_singleton] at hmu
              exact hmu
            · intro hnot
              exact False.elim (hnot hm₀_mem)
          · rw [ite_eq_right hsub]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            refine ite_eq_right fun hins ↦ False.elim (hsub ?_)
            exact hins ▸ Finset.subset_insert m t
        calc
          (∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, if insert m t = u then f u else 0) =
              ∑ t ∈ s.powersetCard k, if t ⊆ u then f u else 0 :=
            Finset.sum_congr rfl hinner
          _ = ∑ t ∈ u.powersetCard k, f u := by
            rw [← Finset.sum_filter]
            have hfilt : (s.powersetCard k).filter (fun t ↦ t ⊆ u) = u.powersetCard k := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun ⟨⟨_, hc⟩, htu⟩ ↦ ⟨htu, hc⟩, fun ⟨htu, hc⟩ ↦ ⟨⟨htu.trans hu.1, hc⟩, htu⟩⟩
            rw [hfilt]
          _ = C ((k + 1 : ℕ) : ℂ) * f u := by
            rw [Finset.sum_const, Finset.card_powersetCard, hu.2, Nat.choose_succ_self_right,
              nsmul_eq_mul, C_eq_natCast]
      calc
        (∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, f (insert m t)) =
            ∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t,
              ∑ u ∈ s.powersetCard (k + 1), if insert m t = u then f u else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_powersetCard] at ht
          rw [Finset.mem_sdiff] at hm
          have hins_mem : insert m t ∈ s.powersetCard (k + 1) := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.insert_subset hm.1 ht.1, ?_⟩
            rw [Finset.card_insert_of_notMem hm.2, ht.2]
          symm
          rw [Finset.sum_ite_eq, ite_eq_left hins_mem]
        _ = ∑ u ∈ s.powersetCard (k + 1),
              ∑ t ∈ s.powersetCard k, ∑ m ∈ s \ t, if insert m t = u then f u else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
        _ = ∑ u ∈ s.powersetCard (k + 1), C ((k + 1 : ℕ) : ℂ) * f u :=
          Finset.sum_congr rfl hcard_fib
    rw [hswap, ← Finset.mul_sum, ← mul_assoc, ← C_mul, Nat.factorial_succ]
    push_cast
    ring

/-- Elementary symmetric polynomial expansion of $P_n^{(k)}$. -/
theorem iteratedDerivPoly_eq_factorial_mul_sum {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) :
    iteratedDerivPoly Z k n ω =
      C (k.factorial : ℂ) *
        ∑ t ∈ (Finset.range n).powersetCard k, ∏ j ∈ (Finset.range n) \ t, (X - C (Z j ω)) :=
  iterate_derivative_prod_linear (Finset.range n) (fun j ↦ Z j ω) k

/-- The normalized ratio $S_n(z) = P_n^{(k)}(z) / (k! P_n(z))$. -/
@[expose] noncomputable def ratDerivRatio {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω)
    (z : ℂ) : ℂ :=
  (iteratedDerivPoly Z k n ω).eval z / ((k.factorial : ℂ) * (randPoly Z n ω).eval z)

/-- Unfolding equation for `ratDerivRatio`. -/
theorem ratDerivRatio_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) (z : ℂ) :
    ratDerivRatio Z k n ω z =
      (iteratedDerivPoly Z k n ω).eval z / ((k.factorial : ℂ) * (randPoly Z n ω).eval z) :=
  rfl

/-- Away from the roots $\{Z_0(\omega), \dots, Z_{n-1}(\omega)\}$, $S_n(z)$ expands as the
elementary symmetric sum of reciprocals $\sum_{|S|=k} \prod_{j \in S} (z - Z_j(\omega))^{-1}$. -/
theorem ratDerivRatio_eq_sum_powersetCard {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω)
    {z : ℂ} (hz : ∀ j ∈ Finset.range n, z ≠ Z j ω) :
    ratDerivRatio Z k n ω z =
      ∑ t ∈ (Finset.range n).powersetCard k, ∏ j ∈ t, (z - Z j ω)⁻¹ := by
  unfold ratDerivRatio
  rw [iteratedDerivPoly_eq_factorial_mul_sum, eval_mul, eval_C, eval_randPoly]
  have heval_sum :
      (∑ t ∈ (Finset.range n).powersetCard k,
        ∏ j ∈ (Finset.range n) \ t, (X - C (Z j ω))).eval z =
      ∑ t ∈ (Finset.range n).powersetCard k,
        (∏ j ∈ (Finset.range n) \ t, (X - C (Z j ω))).eval z :=
    map_sum (evalRingHom z) _ _
  rw [heval_sum]
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_div_mul_left _ _ hfact_ne, Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_powersetCard] at ht
  rw [eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hsplit : (∏ j ∈ Finset.range n, (z - Z j ω)) =
      (∏ j ∈ (Finset.range n) \ t, (z - Z j ω)) * ∏ j ∈ t, (z - Z j ω) :=
    (Finset.prod_sdiff ht.1).symm
  have hsdiff_ne : (∏ j ∈ (Finset.range n) \ t, (z - Z j ω)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hz j (Finset.mem_sdiff.mp hj).1)
  rw [hsplit, div_mul_eq_div_div, div_self hsdiff_ne, one_div, Finset.prod_inv_distrib]

/-- For $k = 0$, $S_n(z) = 1$ away from the roots of $P_n$. -/
theorem ratDerivRatio_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω)
    {z : ℂ} (hz : ∀ j ∈ Finset.range n, z ≠ Z j ω) :
    ratDerivRatio Z 0 n ω z = 1 := by
  rw [ratDerivRatio_eq_sum_powersetCard Z 0 n ω hz]
  simp [Finset.powersetCard_zero]

/-! ### 3. Empirical Measures on $\mathbb{C}$ and on $\widehat{\mathbb{C}}$ -/

private lemma finset_sum_measure_univ {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) :
    (∑ j ∈ s, μ j) Set.univ = ∑ j ∈ s, μ j Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- The empirical probability measure $\mu_n = \frac{1}{n} \sum_{j=0}^{n-1} \delta_{Z_j(\omega)}$
of $P_n$ on $\mathbb{C}$ (defaulting to $\delta_0$ at $n = 0$). -/
noncomputable def rootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    ProbabilityMeasure ℂ :=
  if hn : 1 ≤ n then
    ⟨((n : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (Z j ω)), by
      constructor
      have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [smul_apply, finset_sum_measure_univ, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hn0]
      simp only [Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENNReal.coe_natCast]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)⟩
  else
    ⟨Measure.dirac 0, inferInstance⟩

/-- The empirical probability measure $\nu_n^{(k)} = \frac{1}{n-k} \sum_{P_n^{(k)}(\rho)=0}
\delta_\rho$ of the $k$-th derivative $P_n^{(k)}$ on $\mathbb{C}$ (defaulting to $\delta_0$
when $n \le k$). -/
noncomputable def derivRootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) :
    ProbabilityMeasure ℂ :=
  if hk : k < n then
    ⟨(((n - k : ℕ) : ℝ≥0)⁻¹ • ((iteratedDerivPoly Z k n ω).roots.map Measure.dirac).sum), by
      constructor
      have hnk0 : ((n - k : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hnk0]
      have hsum : (((iteratedDerivPoly Z k n ω).roots.map Measure.dirac).sum) Set.univ =
          ((n - k : ℕ) : ℝ≥0∞) := by
        have h1 : ∀ (m : Multiset ℂ),
            (m.map Measure.dirac).sum Set.univ = (m.card : ℝ≥0∞) := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih, add_comm]
        rw [h1, card_roots_iteratedDerivPoly Z hk.le ω]
      rw [hsum, ENNReal.coe_natCast]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)⟩
  else
    ⟨Measure.dirac 0, inferInstance⟩

/-- Pushforward of a Borel probability measure on $\mathbb{C}$ to the Riemann sphere
$\widehat{\mathbb{C}} = \mathrm{OnePoint}\;\mathbb{C}$. -/
@[expose] noncomputable def toSphereProbMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} (ν : ProbabilityMeasure ℂ) :
    ProbabilityMeasure (OnePoint ℂ) :=
  ν.map ((↑) : ℂ → OnePoint ℂ)

/-- Pushforward of a probability measure $\mu$ on $\mathbb{C}$ to `OnePoint ℂ`. -/
@[expose] noncomputable def sphereLaw
    {m0 : MeasurableSpace (OnePoint ℂ)} (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ProbabilityMeasure (OnePoint ℂ) :=
  toSphereProbMeasure ⟨μ, inferInstance⟩

/-- Empirical probability measure of $P_n$ pushed forward to `OnePoint ℂ`. -/
@[expose] noncomputable def rootEmpiricalSphereMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ)
    (ω : Ω) : ProbabilityMeasure (OnePoint ℂ) :=
  toSphereProbMeasure (rootEmpiricalMeasure Z n ω)

/-- Empirical probability measure of $P_n^{(k)}$ pushed forward to `OnePoint ℂ`. -/
@[expose] noncomputable def derivRootEmpiricalSphereMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ)
    (ω : Ω) : ProbabilityMeasure (OnePoint ℂ) :=
  toSphereProbMeasure (derivRootEmpiricalMeasure Z k n ω)

private lemma lintegral_finset_sum_measure' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ z, f z ∂∑ j ∈ s, μ j) = ∑ j ∈ s, ∫⁻ z, f z ∂μ j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, lintegral_add_measure, ih]

/-- Lebesgue integral against `rootEmpiricalMeasure` for $1 \le n$. -/
theorem lintegral_rootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)) =
      ((n : ℝ≥0∞)⁻¹) * ∑ j ∈ Finset.range n, f (Z j ω) := by
  have hcoe : (rootEmpiricalMeasure Z n ω : Measure ℂ) =
      ((n : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (Z j ω)) := by
    simp [rootEmpiricalMeasure, hn]
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcoe, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv hn0, ENNReal.coe_natCast]
  congr 1
  rw [lintegral_finset_sum_measure']
  refine Finset.sum_congr rfl fun j _ ↦ lintegral_dirac' _ hf

/-- Lebesgue integral against `rootEmpiricalSphereMeasure` for $1 \le n$. -/
theorem lintegral_rootEmpiricalSphereMeasure
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {f : OnePoint ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(rootEmpiricalSphereMeasure Z n ω : Measure (OnePoint ℂ))) =
      ((n : ℝ≥0∞)⁻¹) * ∑ j ∈ Finset.range n, f (Z j ω : OnePoint ℂ) := by
  unfold rootEmpiricalSphereMeasure toSphereProbMeasure
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hf OnePoint.continuous_coe.measurable]
  exact lintegral_rootEmpiricalMeasure Z hn ω (hf.comp OnePoint.continuous_coe.measurable)

/-- Lebesgue integral against `derivRootEmpiricalMeasure` for $k < n$. -/
theorem lintegral_derivRootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k < n)
    (ω : Ω) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(derivRootEmpiricalMeasure Z k n ω : Measure ℂ)) =
      (((n - k : ℕ) : ℝ≥0∞)⁻¹) *
        ((iteratedDerivPoly Z k n ω).roots.map f).sum := by
  have hcoe : (derivRootEmpiricalMeasure Z k n ω : Measure ℂ) =
      (((n - k : ℕ) : ℝ≥0)⁻¹ • ((iteratedDerivPoly Z k n ω).roots.map Measure.dirac).sum) := by
    simp [derivRootEmpiricalMeasure, hk]
  have hnk0 : ((n - k : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcoe, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv hnk0, ENNReal.coe_natCast]
  congr 1
  have hsum : ∀ (m : Multiset ℂ),
      (∫⁻ z, f z ∂(m.map Measure.dirac).sum) = (m.map f).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, lintegral_add_measure, ih]
      rw [lintegral_dirac' _ hf, add_comm]
  exact hsum _

/-- Lebesgue integral against `derivRootEmpiricalSphereMeasure` for $k < n$. -/
theorem lintegral_derivRootEmpiricalSphereMeasure
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ}
    (hk : k < n) (ω : Ω) {f : OnePoint ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))) =
      (((n - k : ℕ) : ℝ≥0∞)⁻¹) *
        ((iteratedDerivPoly Z k n ω).roots.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum := by
  unfold derivRootEmpiricalSphereMeasure toSphereProbMeasure
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hf OnePoint.continuous_coe.measurable]
  exact lintegral_derivRootEmpiricalMeasure Z hk ω (hf.comp OnePoint.continuous_coe.measurable)

/-! ### 4. Support Finiteness, Threshold Dimension, and Small-Ball/Pole Event -/

/-- A Borel measure $\mu$ on $\mathbb{C}$ has finite support if $\mu(S^c) = 0$ for some finite
set $S \subseteq \mathbb{C}$. -/
@[expose] def HasFiniteSupport (μ : Measure ℂ) : Prop :=
  ∃ S : Finset ℂ, μ (S : Set ℂ)ᶜ = 0

/-- Unfolding equation for `HasFiniteSupport`. -/
theorem hasFiniteSupport_def (μ : Measure ℂ) :
    HasFiniteSupport μ = ∃ S : Finset ℂ, μ (S : Set ℂ)ᶜ = 0 :=
  rfl

/-- The number of simultaneous evaluation points $L(k) = 2^{k+2} k$ in Lemma 1.3. -/
@[expose] def decouplingDim (k : ℕ) : ℕ :=
  2 ^ (k + 2) * k

/-- Unfolding equation for `decouplingDim`. -/
theorem decouplingDim_def (k : ℕ) :
    decouplingDim k = 2 ^ (k + 2) * k :=
  rfl

/-- For $k \ge 1$, $L(k) = 2^{k+2} k \ge 1$. -/
theorem decouplingDim_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ decouplingDim k := by
  unfold decouplingDim
  have h1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
  exact Nat.mul_pos h1 hk

/-- Event $\{|S_n(z)| \le 1\}$ under the convention $|S_n(z)| = +\infty$ when $P_n(z) = 0$
(i.e. $z$ is not a root of $P_n$ and $\|S_n(z)\| \le 1$). -/
@[expose] def IsSmallOrPole {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) (z : ℂ) : Prop :=
  (∀ j ∈ Finset.range n, z ≠ Z j ω) ∧ ‖ratDerivRatio Z k n ω z‖ ≤ 1

/-- Unfolding equation for `IsSmallOrPole`. -/
theorem isSmallOrPole_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (k n : ℕ) (ω : Ω) (z : ℂ) :
    IsSmallOrPole Z k n ω z =
      ((∀ j ∈ Finset.range n, z ≠ Z j ω) ∧ ‖ratDerivRatio Z k n ω z‖ ≤ 1) :=
  rfl

end Papers.arxiv_2307_06788
