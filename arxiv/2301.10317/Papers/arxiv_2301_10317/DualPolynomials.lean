module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "A Direct Reduction from
   the Polynomial to the Adversary Method", arXiv:2301.10317, https://arxiv.org/abs/2301.10317.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Papers.arxiv_2301_10317.Preliminaries
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Polynomials, LP Duality, and the Polynomial Proof of Theorem 1

Formalization of the Polynomials part of Section 2 (`sec:prelim`, `thm:dualTotal`, `defn:approx`,
`thm:approx`, `thm:dualPartial`, and the first proof of `thm:identically`) and Appendix A
(`app:LP`) of Aleksandrs Belovs, *"A Direct Reduction from the Polynomial to the Adversary
Method"* (`arXiv:2301.10317`).

## Main definitions

* `Papers.arxiv_2301_10317.IsOrthogonalLowDegree`: orthogonality to all Fourier characters `χ_S`
  of degree `|S| ≤ d`.
* `Papers.arxiv_2301_10317.IsDualPoly`: degree-`d` dual polynomial (`∑ |φ(x)| = 1` and
  orthogonal to degree `≤ d`).
* `Papers.arxiv_2301_10317.ApproxPartial`: Definition 7 (`defn:approx`), `ε`-approximation of a
  partial Boolean function `(X, Y)` by a degree-`d` polynomial with values in `[0, 1]`.
* `Papers.arxiv_2301_10317.IsPartialDualPoly` and `Papers.arxiv_2301_10317.partialDualObj`:
  dual feasibility (`eqn:dualPartial`) and objective (`eqn:dualPartialObjective`) for partial
  Boolean functions.

## Main results

* `Papers.arxiv_2301_10317.isOrthogonalLowDegree_iff_sum_agrees_eq_zero`: equivalence
  (`eqn:dual2`) between Fourier orthogonality up to degree `d` and vanishing sums over all
  assignments of weight `≤ d`.
* `Papers.arxiv_2301_10317.dualTotal_exists_opt` and
  `Papers.arxiv_2301_10317.dualTotal_sInf_eq_sSup`: Theorem 6 (`thm:dualTotal`) and
  Appendix A.1, LP duality for total real-valued functions on `{0, 1}^n`.
* `Papers.arxiv_2301_10317.approxPartial_of_quantum_algorithm`: Theorem 8 (`thm:approx`),
  Beals–Buhrman–Cleve–Mosca–de Wolf polynomial degree bound for partial Boolean functions.
* `Papers.arxiv_2301_10317.dualPartial_exists_opt`,
  `Papers.arxiv_2301_10317.dualPartial_sInf_eq_max_sSup`, and
  `Papers.arxiv_2301_10317.dualPartial_max_zero_necessary`: Theorem 9 (`thm:dualPartial`),
  Appendix A.2, and the remark that taking `max · 0` is necessary.
* `Papers.arxiv_2301_10317.identically_query_lower_bound_via_dual_poly`: Proof 1 of Theorem 1
  (`thm:identically`) via dual polynomials.
-/

public section

namespace Papers.arxiv_2301_10317

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum

/-! ### Definitions -/

/-- A function `φ : {0, 1}^n → ℝ` is orthogonal to all Fourier characters `χ_S` with `|S| ≤ d`. -/
@[expose] def IsOrthogonalLowDegree {n : ℕ} (d : ℕ) (φ : BitString n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d → ∑ x, φ x * chi ℝ S x = 0

/-- A degree-`d` dual polynomial: `∑_x |φ(x)| = 1` and `∑_x φ(x) χ_S(x) = 0` for all `|S| ≤ d`. -/
@[expose] def IsDualPoly {n : ℕ} (d : ℕ) (φ : BitString n → ℝ) : Prop :=
  (∑ x, |φ x| = 1) ∧ IsOrthogonalLowDegree d φ

/-- **Definition 7 (`defn:approx`)**: a degree-`d` polynomial `p : {0, 1}^n → ℝ` `ε`-approximates
a partial Boolean function with accepting inputs `X` and rejecting inputs `Y` if `|p(x) - 1| ≤ ε`
on `X`, `|p(y)| ≤ ε` on `Y`, and `0 ≤ p(x) ≤ 1` for all `x ∈ {0, 1}^n`. -/
@[expose] def ApproxPartial {n : ℕ} (X Y : Finset (BitString n)) (d : ℕ) (ε : ℝ)
    (p : BitString n → ℝ) : Prop :=
  p ∈ lowDegree ℝ (Fin n) d ∧
    (∀ x ∈ X, |p x - 1| ≤ ε) ∧ (∀ y ∈ Y, |p y| ≤ ε) ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1)

/-- Dual feasibility (`eqn:dualPartial`) for partial Boolean functions with sets `X` and `Y`. -/
@[expose] def IsPartialDualPoly {n : ℕ} (X Y : Finset (BitString n)) (d : ℕ)
    (φ : BitString n → ℝ) : Prop :=
  (∑ x ∈ X, max 0 (φ x) + ∑ y ∈ Y, max 0 (-φ y) = 1) ∧ IsOrthogonalLowDegree d φ

/-- Dual objective (`eqn:dualPartialObjective`) `∑_{x ∈ X} φ⁺(x) - ∑_{x ∉ Y} φ⁻(x)`. -/
@[expose] noncomputable def partialDualObj {n : ℕ} (X Y : Finset (BitString n))
    (φ : BitString n → ℝ) : ℝ :=
  ∑ x ∈ X, max 0 (φ x) - ∑ x ∈ Yᶜ, max 0 (-φ x)

theorem partialDualObj_eq {n : ℕ} (X Y : Finset (BitString n)) (φ : BitString n → ℝ) :
    partialDualObj X Y φ = ∑ x ∈ X, max 0 (φ x) - ∑ x ∈ Yᶜ, max 0 (-φ x) := rfl

/-! ### Basic Fourier and degree helpers -/

theorem sum_mul_eq_zero_of_isOrthogonalLowDegree {n d : ℕ} {φ p : BitString n → ℝ}
    (hφ : IsOrthogonalLowDegree d φ) (hp : p ∈ lowDegree ℝ (Fin n) d) :
    ∑ x, φ x * p x = 0 := by
  rw [lowDegree_eq_signSpan] at hp
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    exact hφ S hS
  | zero => simp
  | add g h _ _ hg hh =>
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hg, hh, add_zero]
  | smul c g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ x, φ x * (c * g x) = c * ∑ x, φ x * g x := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [hg, mul_zero]

theorem mem_lowDegree_iff_exists_chi_coeffs {n d : ℕ} {p : BitString n → ℝ} :
    p ∈ lowDegree ℝ (Fin n) d ↔
      ∃ α : {S : Finset (Fin n) // S.card ≤ d} → ℝ,
        ∀ x, p x = ∑ S : {S : Finset (Fin n) // S.card ≤ d}, α S * chi ℝ S.1 x := by
  rw [lowDegree_eq_signSpan]
  constructor
  · intro hp
    rw [signSpan, Submodule.mem_span_set'] at hp
    obtain ⟨k, c, g, hsum⟩ := hp
    classical
    let idx : Fin k → {S : Finset (Fin n) // S.card ≤ d} := fun i ↦
      ⟨(g i).2.choose, (g i).2.choose_spec.1⟩
    refine ⟨fun S ↦ ∑ i with idx i = S, c i, fun x ↦ ?_⟩
    rw [← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hgi : ∀ i : Fin k, (g i).1 x = chi ℝ (idx i).1 x := fun i ↦
      congrFun (g i).2.choose_spec.2.symm x
    calc ∑ i : Fin k, c i * (g i).1 x
        = ∑ i : Fin k, c i * chi ℝ (idx i).1 x :=
            sum_congr rfl fun i _ ↦ by rw [hgi i]
      _ = ∑ S : {S : Finset (Fin n) // S.card ≤ d},
            ∑ i with idx i = S, c i * chi ℝ (idx i).1 x := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
      _ = ∑ S : {S : Finset (Fin n) // S.card ≤ d},
            (∑ i with idx i = S, c i) * chi ℝ S.1 x := by
            refine sum_congr rfl fun S _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun i hi ↦ ?_
            rw [(mem_filter.mp hi).2]
  · rintro ⟨α, hα⟩
    have hp : p = ∑ S : {S : Finset (Fin n) // S.card ≤ d}, α S • chi ℝ S.1 := by
      funext x
      simp [hα x]
    rw [hp]
    refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ (α S) ?_
    exact Submodule.subset_span ⟨S.1, S.2, rfl⟩

/-- **Equation (`eqn:dual2`)**: orthogonality to all Fourier characters of degree `≤ d` is
equivalent to having sum `0` over all inputs agreeing with every partial assignment of weight
`≤ d`. -/
theorem isOrthogonalLowDegree_iff_sum_agrees_eq_zero {n d : ℕ} {φ : BitString n → ℝ} :
    IsOrthogonalLowDegree d φ ↔
      ∀ a : Assignment n Bool, a.weight ≤ d →
        ∑ x with a.Agrees x, φ x = 0 := by
  classical
  constructor
  · intro hφ a ha
    let y : BitString n := fun i ↦ (a i).getD false
    have hagree : ∀ x : BitString n, a.Agrees x ↔ ∀ i ∈ a.dom, x i = y i := by
      intro x
      constructor
      · intro hax i hi
        obtain ⟨b, hai⟩ := Assignment.exists_some_of_definedAt (Assignment.mem_dom_iff.mp hi)
        simp only [y, hai, Option.getD_some]
        exact hax i b hai
      · intro h i b hib
        have hi : i ∈ a.dom := Assignment.mem_dom_iff.mpr (Assignment.definedAt_of_eq_some hib)
        have := h i hi
        simpa [y, hib] using this
    have hpow :
        (2 : ℝ) ^ a.weight * ∑ x with a.Agrees x, φ x =
          ∑ S ∈ a.dom.powerset, chi ℝ S y * ∑ x, φ x * chi ℝ S x := by
      rw [sum_filter, mul_sum]
      have hleft :
          ∑ x, (2 : ℝ) ^ a.weight * (if a.Agrees x then φ x else 0) =
            ∑ x, φ x * (∑ S ∈ a.dom.powerset, chi ℝ S x * chi ℝ S y) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_powerset_chi_mul_chi a.dom x y]
        by_cases hax : a.Agrees x
        · have hall : ∀ i ∈ a.dom, x i = y i := (hagree x).mp hax
          have hite : (if ∀ i ∈ a.dom, x i = y i then (2 : ℝ) ^ a.dom.card else 0) =
              (2 : ℝ) ^ a.dom.card := ite_eq_left_iff.mpr fun h ↦ (h hall).elim
          rw [hite]
          simp only [hax, ↓reduceIte, Assignment.weight_eq_card_dom, mul_comm]
        · have hnot : ¬ ∀ i ∈ a.dom, x i = y i := fun h ↦ hax ((hagree x).mpr h)
          simp only [hax, hnot, ↓reduceIte, mul_zero]
      rw [hleft]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ ↦ sum_congr rfl fun x _ ↦ by ring
    have hzero : ∑ S ∈ a.dom.powerset, chi ℝ S y * ∑ x, φ x * chi ℝ S x = 0 := by
      refine sum_eq_zero fun S hS ↦ ?_
      have hScard : S.card ≤ d := (card_le_card (mem_powerset.mp hS)).trans ha
      rw [hφ S hScard, mul_zero]
    rw [hzero] at hpow
    have h2ne : (2 : ℝ) ^ a.weight ≠ 0 := by positivity
    exact (mul_eq_zero.mp hpow).resolve_left h2ne
  · intro hsum S hS
    let mkAssign (v : S → Bool) : Assignment n Bool :=
      fun i ↦ if h : i ∈ S then some (v ⟨i, h⟩) else none
    have hweight : ∀ v : S → Bool, (mkAssign v).weight = S.card := by
      intro v
      have hdom : (mkAssign v).dom = S := by
        ext i
        rw [Assignment.mem_dom_iff_isSome]
        by_cases hi : i ∈ S <;> simp [mkAssign, hi]
      rw [Assignment.weight_eq_card_dom, hdom]
    have hchi_eq : ∀ (v : S → Bool) (x : BitString n), (mkAssign v).Agrees x →
        chi ℝ S x = ∏ i : S, signVal (v i) := by
      intro v x hx
      rw [chi_eq_prod_signVal, ← Finset.prod_coe_sort S]
      refine prod_congr rfl fun i _ ↦ ?_
      have hxi : x i.1 = v i := hx i.1 (v i) (by simp [mkAssign, i.2])
      rw [hxi]
    let restrictS (x : BitString n) : S → Bool := fun i ↦ x i.1
    have hfib : ∀ v : S → Bool,
        (univ.filter fun x : BitString n ↦ restrictS x = v) =
          univ.filter fun x : BitString n ↦ (mkAssign v).Agrees x := by
      intro v
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hv i b hb
        by_cases hi : i ∈ S
        · simp only [mkAssign, hi, ↓reduceDIte, Option.some.injEq] at hb
          rw [← hb]
          exact congrFun hv ⟨i, hi⟩
        · simp [mkAssign, hi] at hb
      · intro hag
        funext i
        exact hag i.1 (v i) (by simp [mkAssign, i.2])
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictS) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine sum_eq_zero fun v _ ↦ ?_
    rw [hfib v]
    calc ∑ x with (mkAssign v).Agrees x, φ x * chi ℝ S x
        = ∑ x with (mkAssign v).Agrees x, φ x * (∏ i : S, signVal (v i)) :=
            sum_congr rfl fun x hx ↦ by rw [hchi_eq v x (mem_filter.mp hx).2]
      _ = (∑ x with (mkAssign v).Agrees x, φ x) * (∏ i : S, signVal (v i)) :=
            (sum_mul _ _ _).symm
      _ = 0 := by rw [hsum (mkAssign v) (hweight v ▸ hS), zero_mul]

/-- The normalized full parity character `2^{-n} χ_{[n]}` is a degree-`d` dual polynomial whenever
`d < n`. -/
private theorem parity_isDualPoly {n d : ℕ} (hd : d < n) :
    IsDualPoly d (fun x : BitString n ↦ (1 / (2 : ℝ) ^ n) * chi ℝ univ x) := by
  refine ⟨?_, fun S hS ↦ ?_⟩
  · calc ∑ x : BitString n, |(1 / (2 : ℝ) ^ n) * chi ℝ univ x|
        = ∑ _x : BitString n, (1 / (2 : ℝ) ^ n) := by
            refine sum_congr rfl fun x _ ↦ ?_
            rw [abs_mul, abs_chi, mul_one, abs_of_pos (by positivity)]
      _ = (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) := by
            simp [sum_const, Fintype.card_pi]
      _ = 1 := by
            have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [hne]
  · have hne : symmDiff (univ : Finset (Fin n)) S ≠ ∅ := by
      intro hemp
      have heq : (univ : Finset (Fin n)) = S := symmDiff_eq_bot.mp hemp
      have hcard : S.card = n := by rw [← heq]; simp
      omega
    calc ∑ x : BitString n, (1 / (2 : ℝ) ^ n) * chi ℝ univ x * chi ℝ S x
        = (1 / (2 : ℝ) ^ n) * ∑ x : BitString n, chi ℝ (symmDiff univ S) x := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [mul_assoc, chi_mul_chi]
      _ = 0 := by rw [sum_chi, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]

/-! ### Theorem 6 (`thm:dualTotal`) and Appendix A.1 -/

/-- Weak duality for Theorem 6 (`thm:dualTotal`): for any degree-`d` polynomial `p` approximating
`f` within `ε` and any degree-`d` dual polynomial `φ`, `∑ x, φ(x) f(x) ≤ ε`. -/
theorem dualTotal_weak_duality {n d : ℕ} {f p φ : BitString n → ℝ} {ε : ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hε : ∀ x, |f x - p x| ≤ ε) (hφ : IsDualPoly d φ) :
    ∑ x, φ x * f x ≤ ε := by
  have horth : ∑ x, φ x * p x = 0 := sum_mul_eq_zero_of_isOrthogonalLowDegree hφ.2 hp
  calc ∑ x, φ x * f x
      = ∑ x, φ x * (f x - p x) := by
          simp only [mul_sub, sum_sub_distrib, horth, sub_zero]
    _ ≤ ∑ x, |φ x| * ε := sum_le_sum fun x _ ↦
          (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hε x) (abs_nonneg _)
    _ = (∑ x, |φ x|) * ε := (sum_mul _ _ _).symm
    _ = ε := by rw [hφ.1, one_mul]

/-- **Theorem 6 (`thm:dualTotal`), Appendix A.1**: for `d < n` and any total function
`f : {0, 1}^n → ℝ`, the minimum `L∞` approximation error by degree-`d` polynomials and the
maximum correlation `∑_x φ(x) f(x)` over degree-`d` dual polynomials are both attained and
equal. -/
theorem dualTotal_exists_opt {n d : ℕ} (hd : d < n) (f : BitString n → ℝ) :
    ∃ v : ℝ,
      IsLeast {ε : ℝ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, |f x - p x| ≤ ε} v ∧
      IsGreatest {r : ℝ | ∃ φ, IsDualPoly d φ ∧ r = ∑ x, φ x * f x} v := by
  classical
  let Sd := {S : Finset (Fin n) // S.card ≤ d}
  let A : Matrix (BitString n ⊕ BitString n) (Unit ⊕ Sd) ℝ := Matrix.of fun i j ↦
    match i, j with
    | .inl _, .inl () => -1
    | .inl u, .inr S => -chi ℝ S.1 u
    | .inr _, .inl () => -1
    | .inr u, .inr S => chi ℝ S.1 u
  let b : BitString n ⊕ BitString n → ℝ := Sum.elim (fun u ↦ -f u) f
  let c : Unit ⊕ Sd → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  have hmulVec_inl (x : Unit ⊕ Sd → ℝ) (u : BitString n) :
      (A *ᵥ x) (.inl u) = -x (.inl ()) - ∑ S : Sd, x (.inr S) * chi ℝ S.1 u := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, neg_mul, one_mul,
      Finset.sum_neg_distrib]
    have hcomm : ∑ S : Sd, chi ℝ S.1 u * x (.inr S) = ∑ S : Sd, x (.inr S) * chi ℝ S.1 u :=
      sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hmulVec_inr (x : Unit ⊕ Sd → ℝ) (u : BitString n) :
      (A *ᵥ x) (.inr u) = -x (.inl ()) + ∑ S : Sd, x (.inr S) * chi ℝ S.1 u := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, neg_mul, one_mul]
    congr 1
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hprimal_iff (x : Unit ⊕ Sd → ℝ) :
      A *ᵥ x ≤ b ↔ ∀ u, |f u - ∑ S : Sd, x (.inr S) * chi ℝ S.1 u| ≤ x (.inl ()) := by
    constructor
    · intro hx u
      have h1 := hx (.inl u)
      have h2 := hx (.inr u)
      rw [hmulVec_inl] at h1
      rw [hmulVec_inr] at h2
      simp only [b, Sum.elim_inl, Sum.elim_inr] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro h i
      cases i with
      | inl u =>
        rw [hmulVec_inl]
        have := (abs_le.mp (h u)).2
        simp only [b, Sum.elim_inl]; linarith
      | inr u =>
        rw [hmulVec_inr]
        have := (abs_le.mp (h u)).1
        simp only [b, Sum.elim_inr]; linarith
  have hc_dot (x : Unit ⊕ Sd → ℝ) : c ⬝ᵥ x = -x (.inl ()) := by
    simp [dotProduct, Fintype.sum_sum_type, c]
  have hyA_iff (y : BitString n ⊕ BitString n → ℝ) :
      y ᵥ* A = c ↔
        (∑ u, (y (.inl u) + y (.inr u)) = 1) ∧
          IsOrthogonalLowDegree d (fun u ↦ y (.inl u) - y (.inr u)) := by
    constructor
    · intro hyA
      have h0 := congrFun hyA (.inl ())
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
        Sum.elim_inl, mul_neg, mul_one, Finset.sum_neg_distrib] at h0
      refine ⟨by rw [sum_add_distrib]; linarith, fun S hS ↦ ?_⟩
      have hS' := congrFun hyA (.inr ⟨S, hS⟩)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
        Sum.elim_inr, mul_neg, Finset.sum_neg_distrib] at hS'
      simp only [sub_mul, sum_sub_distrib]
      linarith
    · rintro ⟨hsum, horth⟩
      funext j
      cases j with
      | inl u =>
        cases u
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
          Sum.elim_inl, mul_neg, mul_one, Finset.sum_neg_distrib]
        rw [sum_add_distrib] at hsum
        linarith
      | inr S =>
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
          Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
        have hS := horth S.1 S.2
        simp only [sub_mul, sum_sub_distrib] at hS
        linarith
  have hyb_eq (y : BitString n ⊕ BitString n → ℝ) :
      y ⬝ᵥ b = -∑ u, (y (.inl u) - y (.inr u)) * f u := by
    simp only [dotProduct, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, mul_neg,
      Finset.sum_neg_distrib, sub_mul, sum_sub_distrib]
    ring
  have hP : ∃ x : Unit ⊕ Sd → ℝ, A *ᵥ x ≤ b := by
    refine ⟨Sum.elim (fun _ ↦ ∑ u, |f u|) (fun _ ↦ 0), (hprimal_iff _).mpr fun u ↦ ?_⟩
    simp only [Sum.elim_inr, zero_mul, sum_const_zero, sub_zero, Sum.elim_inl]
    exact single_le_sum (f := fun u ↦ |f u|) (fun _ _ ↦ abs_nonneg _) (mem_univ u)
  let φ₀ : BitString n → ℝ := fun u ↦ (1 / (2 : ℝ) ^ n) * chi ℝ univ u
  have hφ₀ : IsDualPoly d φ₀ := parity_isDualPoly hd
  have hD : ∃ y : BitString n ⊕ BitString n → ℝ, 0 ≤ y ∧ y ᵥ* A = c := by
    refine ⟨Sum.elim (fun u ↦ max 0 (φ₀ u)) (fun u ↦ max 0 (-φ₀ u)), ?_, (hyA_iff _).mpr ?_⟩
    · intro i
      cases i <;> simp
    · have hadd : ∀ u, max 0 (φ₀ u) + max 0 (-φ₀ u) = |φ₀ u| := fun u ↦ by
        rcases le_total 0 (φ₀ u) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h, zero_add]
      have hsub : ∀ u, max 0 (φ₀ u) - max 0 (-φ₀ u) = φ₀ u := fun u ↦ by
        rcases le_total 0 (φ₀ u) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
        · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
      exact ⟨by simpa [hadd] using hφ₀.1, by simpa [hsub] using hφ₀.2⟩
  obtain ⟨v, ⟨⟨xStar, hxStar, hxv⟩, hmax⟩, ⟨⟨yStar, ⟨hyStar0, hyStarA⟩, hyv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct A b c hP hD
  dsimp only at hxv hyv
  set εStar : ℝ := xStar (.inl ())
  have hv_eq : v = -εStar := by rw [← hxv, hc_dot]
  let pStar : BitString n → ℝ := fun u ↦ ∑ S : Sd, xStar (.inr S) * chi ℝ S.1 u
  have hpStar_mem : pStar ∈ lowDegree ℝ (Fin n) d :=
    mem_lowDegree_iff_exists_chi_coeffs.mpr ⟨fun S ↦ xStar (.inr S), fun _ ↦ rfl⟩
  have hpStar_err : ∀ u, |f u - pStar u| ≤ εStar := (hprimal_iff xStar).mp hxStar
  have hε0 : 0 ≤ εStar := (abs_nonneg _).trans (hpStar_err (fun _ ↦ false))
  have hleast :
      IsLeast {ε : ℝ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ u, |f u - p u| ≤ ε} εStar := by
    refine ⟨⟨pStar, hpStar_mem, hpStar_err⟩, ?_⟩
    rintro ε ⟨p, hp, hε⟩
    obtain ⟨α, hα⟩ := mem_lowDegree_iff_exists_chi_coeffs.mp hp
    let x' : Unit ⊕ Sd → ℝ := Sum.elim (fun _ ↦ ε) α
    have hx' : A *ᵥ x' ≤ b := (hprimal_iff x').mpr fun u ↦ by simpa [x', hα u] using hε u
    have hle : c ⬝ᵥ x' ≤ v := hmax ⟨x', hx', rfl⟩
    rw [hc_dot, hv_eq] at hle
    simpa [x'] using neg_le_neg hle
  obtain ⟨φStar, hφStar, hφStar_val⟩ :
      ∃ φ, IsDualPoly d φ ∧ ∑ u, φ u * f u = εStar := by
    rcases hε0.eq_or_lt with hεzero | hεpos
    · have hfp : f = pStar := by
        funext u
        have := hpStar_err u
        rw [← hεzero, abs_nonpos_iff, sub_eq_zero] at this
        exact this
      refine ⟨φ₀, hφ₀, ?_⟩
      rw [hfp, sum_mul_eq_zero_of_isOrthogonalLowDegree hφ₀.2 hpStar_mem, hεzero]
    · have hcs := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le hxStar hyStar0 hyStarA).mp
        (hxv.trans hyv.symm)
      obtain ⟨hsum1, horth⟩ := (hyA_iff yStar).mp hyStarA
      let φ : BitString n → ℝ := fun u ↦ yStar (.inl u) - yStar (.inr u)
      have habs_eq (u : BitString n) : |φ u| = yStar (.inl u) + yStar (.inr u) := by
        have ha0 : 0 ≤ yStar (.inl u) := hyStar0 (.inl u)
        have hb0 : 0 ≤ yStar (.inr u) := hyStar0 (.inr u)
        rcases hcs (.inl u) with ha | hta
        · simp only [φ, ha, zero_sub, abs_neg, abs_of_nonneg hb0, zero_add]
        · rcases hcs (.inr u) with hb | htb
          · simp only [φ, hb, sub_zero, abs_of_nonneg ha0, add_zero]
          · rw [hmulVec_inl] at hta
            rw [hmulVec_inr] at htb
            simp only [b, Sum.elim_inl, Sum.elim_inr] at hta htb
            linarith
      refine ⟨φ, ⟨by simpa [habs_eq] using hsum1, horth⟩, ?_⟩
      have := hyv.trans hv_eq
      rw [hyb_eq] at this
      linarith
  refine ⟨εStar, hleast, ⟨φStar, hφStar, hφStar_val.symm⟩, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact dualTotal_weak_duality hpStar_mem hpStar_err hφ

/-- **Theorem 6 (`thm:dualTotal`)**, `sInf = sSup` formulation. -/
theorem dualTotal_sInf_eq_sSup {n d : ℕ} (hd : d < n) (f : BitString n → ℝ) :
    sInf {ε : ℝ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, |f x - p x| ≤ ε} =
      sSup {r : ℝ | ∃ φ, IsDualPoly d φ ∧ r = ∑ x, φ x * f x} := by
  obtain ⟨v, hleast, hgreat⟩ := dualTotal_exists_opt hd f
  rw [hleast.csInf_eq, hgreat.csSup_eq]

/-! ### Theorem 8 (`thm:approx`, Beals et al.) -/

/-- **Theorem 8 (`thm:approx`)**: if a `T`-query quantum algorithm `(U, ψ₀, S_acc)` with unit
initial state evaluates a partial Boolean function `(X, Y)` with error at most `ε`, then its
acceptance probability polynomial of degree at most `2T` `ε`-approximates `(X, Y)` in the sense
of Definition 7 (`defn:approx`). -/
theorem approxPartial_of_quantum_algorithm {n : ℕ} {W : Type*} [Fintype W]
    {X Y : Finset (BitString n)} {ε : ℝ}
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W))
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (run U ψ₀ y T) S_acc ≤ ε) :
    ApproxPartial X Y (2 * T) ε (fun x ↦ measureProb (run U ψ₀ x T) S_acc) := by
  have hbound : ∀ x : BitString n,
      0 ≤ measureProb (run U ψ₀ x T) S_acc ∧ measureProb (run U ψ₀ x T) S_acc ≤ 1 := by
    intro x
    refine ⟨measureProb_nonneg _ _, ?_⟩
    have hle := measureProb_le_measureProb_univ (run U ψ₀ x T) S_acc
    rw [measureProb_univ, norm_run, hψ₀, one_pow] at hle
    exact hle
  refine ⟨measureProb_run_mem_lowDegree U ψ₀ T S_acc, fun x hx ↦ ?_, fun y hy ↦ ?_, hbound⟩
  · exact abs_le.mpr ⟨by linarith [hX x hx], by linarith [hX x hx, (hbound x).2]⟩
  · exact abs_le.mpr ⟨by linarith [(hbound y).1, hY y hy], hY y hy⟩

/-! ### Theorem 9 (`thm:dualPartial`) and Appendix A.2 -/

/-- Weak duality for Theorem 9 (`thm:dualPartial`): for any `ε`-approximating degree-`d`
polynomial `p` and any dual-feasible `φ`, `partialDualObj X Y φ ≤ ε`. -/
theorem dualPartial_weak_duality {n d : ℕ} {X Y : Finset (BitString n)}
    {ε : ℝ} {p φ : BitString n → ℝ}
    (hp : ApproxPartial X Y d ε p) (hφ : IsPartialDualPoly X Y d φ) :
    partialDualObj X Y φ ≤ ε := by
  rcases hp with ⟨hpdeg, hX, hY, h01⟩
  have horth : ∑ x, φ x * p x = 0 := sum_mul_eq_zero_of_isOrthogonalLowDegree hφ.2 hpdeg
  have hdecomp : ∀ x, φ x = max 0 (φ x) - max 0 (-φ x) := fun x ↦ by
    rcases le_total 0 (φ x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have h1 : ∑ x, max 0 (φ x) * p x = ∑ x, max 0 (-φ x) * p x := by
    have hsub : ∑ x, (max 0 (φ x) * p x - max 0 (-φ x) * p x) = 0 := by
      simpa only [← sub_mul, ← hdecomp] using horth
    rw [sum_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  have hpos_ge : (1 - ε) * ∑ x ∈ X, max 0 (φ x) ≤ ∑ x, max 0 (φ x) * p x := by
    rw [mul_sum]
    calc ∑ x ∈ X, (1 - ε) * max 0 (φ x)
        ≤ ∑ x ∈ X, max 0 (φ x) * p x := sum_le_sum fun x hx ↦ by
            have hpx : 1 - ε ≤ p x := by linarith [(abs_le.mp (hX x hx)).1]
            have := mul_le_mul_of_nonneg_left hpx (le_max_left 0 (φ x))
            linarith
      _ ≤ ∑ x, max 0 (φ x) * p x := sum_le_univ_sum_of_nonneg fun x ↦
            mul_nonneg (le_max_left 0 (φ x)) (h01 x).1
  have hneg_le :
      ∑ x, max 0 (-φ x) * p x ≤
        ε * ∑ y ∈ Y, max 0 (-φ y) + ∑ x ∈ Yᶜ, max 0 (-φ x) := by
    rw [← sum_add_sum_compl Y, mul_sum]
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun y hy ↦ ?_
      have hpy : p y ≤ ε := (abs_le.mp (hY y hy)).2
      have := mul_le_mul_of_nonneg_left hpy (le_max_left 0 (-φ y))
      linarith
    · refine sum_le_sum fun x _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (h01 x).2 (le_max_left 0 (-φ x))
      linarith
  have hmain :
      (1 - ε) * ∑ x ∈ X, max 0 (φ x) ≤
        ε * ∑ y ∈ Y, max 0 (-φ y) + ∑ x ∈ Yᶜ, max 0 (-φ x) :=
    hpos_ge.trans (h1 ▸ hneg_le)
  have hmul : ε * (∑ x ∈ X, max 0 (φ x) + ∑ y ∈ Y, max 0 (-φ y)) = ε := by
    rw [hφ.1, mul_one]
  rw [partialDualObj]
  linarith

/-- On any fixed sign pattern `s`, if some partial dual polynomial realizes `s`, then the dual
objective attains its maximum over all partial dual polynomials realizing `s`. -/
private theorem exists_isGreatest_on_sign_pattern {n d : ℕ}
    {X Y : Finset (BitString n)}
    (s : BitString n → Bool)
    (hne : ∃ φ, IsPartialDualPoly X Y d φ ∧ ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0) :
    ∃ φStar,
      (IsPartialDualPoly X Y d φStar ∧ ∀ u, if s u then 0 ≤ φStar u else φStar u ≤ 0) ∧
      ∀ φ, IsPartialDualPoly X Y d φ → (∀ u, if s u then 0 ≤ φ u else φ u ≤ 0) →
        partialDualObj X Y φ ≤ partialDualObj X Y φStar := by
  classical
  let posC (u : BitString n) : ℝ := if s u then 1 else 0
  let negC (u : BitString n) : ℝ := if s u then 0 else -1
  have hpos_eq {φ : BitString n → ℝ} (hs : ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0)
      (u : BitString n) : max 0 (φ u) = posC u * φ u := by
    have hsu := hs u
    cases h : s u <;> simp only [h, ↓reduceIte, Bool.false_eq_true, posC, one_mul, zero_mul]
      at hsu ⊢
    · exact max_eq_left hsu
    · exact max_eq_right hsu
  have hneg_eq {φ : BitString n → ℝ} (hs : ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0)
      (u : BitString n) : max 0 (-φ u) = negC u * φ u := by
    have hsu := hs u
    cases h : s u <;> simp only [h, ↓reduceIte, Bool.false_eq_true, negC, zero_mul, neg_mul,
      one_mul] at hsu ⊢
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  let ι := BitString n ⊕ (Bool ⊕ ({S : Finset (Fin n) // S.card ≤ d} × Bool))
  let A : Matrix ι (BitString n) ℝ := Matrix.of fun i u ↦
    match i with
    | .inl v => if u = v then (if s v then -1 else 1) else 0
    | .inr (.inl true) =>
        (if u ∈ X then posC u else 0) + (if u ∈ Y then negC u else 0)
    | .inr (.inl false) =>
        -((if u ∈ X then posC u else 0) + (if u ∈ Y then negC u else 0))
    | .inr (.inr (S, true)) => chi ℝ S.1 u
    | .inr (.inr (S, false)) => -chi ℝ S.1 u
  let b : ι → ℝ := fun i ↦
    match i with
    | .inl _ => 0
    | .inr (.inl true) => 1
    | .inr (.inl false) => -1
    | .inr (.inr _) => 0
  let c : BitString n → ℝ := fun u ↦
    (if u ∈ X then posC u else 0) - (if u ∈ Yᶜ then negC u else 0)
  have hfeas_iff (φ : BitString n → ℝ) :
      A *ᵥ φ ≤ b ↔
        IsPartialDualPoly X Y d φ ∧ ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0 := by
    constructor
    · intro hle
      have hsign : ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0 := by
        intro u
        have hu := hle (.inl u)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, ite_mul, zero_mul,
          sum_ite_eq', mem_univ, ↓reduceIte] at hu
        cases hs : s u <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hu ⊢ <;> linarith
      have hnorm1 : ∑ u ∈ X, max 0 (φ u) + ∑ u ∈ Y, max 0 (-φ u) = 1 := by
        have ht := hle (.inr (.inl true))
        have hf := hle (.inr (.inl false))
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, neg_mul,
          Finset.sum_neg_distrib] at ht hf
        have hsum_eq :
            ∑ u, ((if u ∈ X then posC u else 0) + (if u ∈ Y then negC u else 0)) * φ u =
              ∑ x ∈ X, max 0 (φ x) + ∑ y ∈ Y, max 0 (-φ y) := by
          simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
            univ_inter]
          congr 1
          · exact sum_congr rfl fun u _ ↦ (hpos_eq hsign u).symm
          · exact sum_congr rfl fun u _ ↦ (hneg_eq hsign u).symm
        rw [hsum_eq] at ht hf
        linarith
      have horth : IsOrthogonalLowDegree d φ := by
        intro S hS
        have ht := hle (.inr (.inr (⟨S, hS⟩, true)))
        have hf := hle (.inr (.inr (⟨S, hS⟩, false)))
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, neg_mul,
          Finset.sum_neg_distrib] at ht hf
        have hcomm : ∑ u, chi ℝ S u * φ u = ∑ u, φ u * chi ℝ S u :=
          sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm] at ht hf
        linarith
      exact ⟨⟨hnorm1, horth⟩, hsign⟩
    · rintro ⟨⟨hnorm1, horth⟩, hsign⟩ i
      match i with
      | .inl v =>
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, ite_mul, zero_mul,
          sum_ite_eq', mem_univ, ↓reduceIte]
        have hv := hsign v
        cases hs : s v <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hv ⊢ <;> linarith
      | .inr (.inl true) =>
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, add_mul, sum_add_distrib,
          ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
        have h1 : ∑ x ∈ X, posC x * φ x = ∑ x ∈ X, max 0 (φ x) :=
          sum_congr rfl fun u _ ↦ (hpos_eq hsign u).symm
        have h2 : ∑ y ∈ Y, negC y * φ y = ∑ y ∈ Y, max 0 (-φ y) :=
          sum_congr rfl fun u _ ↦ (hneg_eq hsign u).symm
        rw [h1, h2, hnorm1]
      | .inr (.inl false) =>
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, neg_mul,
          Finset.sum_neg_distrib, add_mul, sum_add_distrib, ite_mul, zero_mul, ← sum_filter,
          filter_mem_eq_inter, univ_inter]
        have h1 : ∑ x ∈ X, posC x * φ x = ∑ x ∈ X, max 0 (φ x) :=
          sum_congr rfl fun u _ ↦ (hpos_eq hsign u).symm
        have h2 : ∑ y ∈ Y, negC y * φ y = ∑ y ∈ Y, max 0 (-φ y) :=
          sum_congr rfl fun u _ ↦ (hneg_eq hsign u).symm
        rw [h1, h2, hnorm1]
      | .inr (.inr (S, true)) =>
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b]
        have hcomm : ∑ u, chi ℝ S.1 u * φ u = ∑ u, φ u * chi ℝ S.1 u :=
          sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm, horth S.1 S.2]
      | .inr (.inr (S, false)) =>
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, neg_mul,
          Finset.sum_neg_distrib]
        have hcomm : ∑ u, chi ℝ S.1 u * φ u = ∑ u, φ u * chi ℝ S.1 u :=
          sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm, horth S.1 S.2, neg_zero]
  have hobj_eq {φ : BitString n → ℝ} (hsign : ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0) :
      c ⬝ᵥ φ = partialDualObj X Y φ := by
    simp only [dotProduct, c, sub_mul, sum_sub_distrib, ite_mul, zero_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter, partialDualObj]
    congr 1
    · exact sum_congr rfl fun u _ ↦ (hpos_eq hsign u).symm
    · exact sum_congr rfl fun u _ ↦ (hneg_eq hsign u).symm
  have hP : ∃ φ, A *ᵥ φ ≤ b := let ⟨φ, h⟩ := hne; ⟨φ, (hfeas_iff φ).mpr h⟩
  have hconst : ApproxPartial X Y d (1 / 2) (fun _ ↦ 1 / 2) := by
    refine ⟨const_mem_lowDegree d (1 / 2), fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' {φ | A *ᵥ φ ≤ b}) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨hpd, hsign⟩ := (hfeas_iff φ).mp hφ
    dsimp only
    rw [hobj_eq hsign]
    exact dualPartial_weak_duality hconst hpd
  obtain ⟨φStar, hφStar_le, hφStar_max⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  obtain ⟨hpdStar, hsignStar⟩ := (hfeas_iff φStar).mp hφStar_le
  refine ⟨φStar, ⟨hpdStar, hsignStar⟩, fun φ hpd hsign ↦ ?_⟩
  rw [← hobj_eq hsign, ← hobj_eq hsignStar]
  exact hφStar_max.2 ⟨φ, (hfeas_iff φ).mpr ⟨hpd, hsign⟩, rfl⟩

/-- Existence of a feasible partial dual polynomial when `d < n` and `X ∪ Y` is nonempty. -/
private theorem exists_isPartialDualPoly {n d : ℕ} (hd : d < n)
    {X Y : Finset (BitString n)} (hD : (X ∪ Y).Nonempty) :
    ∃ φ, IsPartialDualPoly X Y d φ := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hpar := parity_isDualPoly (n := n) hd
  let σ : ℝ := if x₀ ∈ X then chi ℝ univ x₀ else -chi ℝ univ x₀
  let ψ : BitString n → ℝ := fun u ↦ σ * chi ℝ univ u
  have hψ_orth : IsOrthogonalLowDegree d ψ := by
    intro S hS
    have h0 := hpar.2 S hS
    have h2 : (1 / (2 : ℝ) ^ n) ≠ 0 := by positivity
    have hraw : ∑ u, chi ℝ univ u * chi ℝ S u = 0 := by
      have : (1 / (2 : ℝ) ^ n) * ∑ u, chi ℝ univ u * chi ℝ S u = 0 := by
        rw [mul_sum]
        simpa [mul_assoc] using h0
      exact (mul_eq_zero.mp this).resolve_left h2
    calc ∑ u, ψ u * chi ℝ S u = σ * ∑ u, chi ℝ univ u * chi ℝ S u := by
            rw [mul_sum]; refine sum_congr rfl fun u _ ↦ by simp only [ψ, mul_assoc]
      _ = 0 := by rw [hraw, mul_zero]
  set M : ℝ := ∑ x ∈ X, max 0 (ψ x) + ∑ y ∈ Y, max 0 (-ψ y)
  have hM_pos : 0 < M := by
    rcases mem_union.mp hx₀ with hx | hy
    · have hψx : ψ x₀ = 1 := by
        simp only [ψ, σ, hx, ↓reduceIte, chi_mul_self]
      have h1 : 1 ≤ ∑ x ∈ X, max 0 (ψ x) := by
        calc (1 : ℝ) = max 0 (ψ x₀) := by rw [hψx]; norm_num
          _ ≤ ∑ x ∈ X, max 0 (ψ x) :=
              single_le_sum (fun _ _ ↦ le_max_left 0 _) hx
      have h2 : 0 ≤ ∑ y ∈ Y, max 0 (-ψ y) := sum_nonneg fun _ _ ↦ le_max_left 0 _
      linarith
    · by_cases hx : x₀ ∈ X
      · have hψx : ψ x₀ = 1 := by simp only [ψ, σ, hx, ↓reduceIte, chi_mul_self]
        have h1 : 1 ≤ ∑ x ∈ X, max 0 (ψ x) := by
          calc (1 : ℝ) = max 0 (ψ x₀) := by rw [hψx]; norm_num
            _ ≤ ∑ x ∈ X, max 0 (ψ x) := single_le_sum (fun _ _ ↦ le_max_left 0 _) hx
        have h2 : 0 ≤ ∑ y ∈ Y, max 0 (-ψ y) := sum_nonneg fun _ _ ↦ le_max_left 0 _
        linarith
      · have hψy : ψ x₀ = -1 := by
          simp only [ψ, σ, hx, ↓reduceIte, neg_mul, chi_mul_self]
        have h2 : 1 ≤ ∑ y ∈ Y, max 0 (-ψ y) := by
          calc (1 : ℝ) = max 0 (-ψ x₀) := by rw [hψy]; norm_num
            _ ≤ ∑ y ∈ Y, max 0 (-ψ y) :=
                single_le_sum (f := fun y ↦ max 0 (-ψ y)) (fun _ _ ↦ le_max_left 0 _) hy
        have h1 : 0 ≤ ∑ x ∈ X, max 0 (ψ x) := sum_nonneg fun _ _ ↦ le_max_left 0 _
        linarith
  refine ⟨fun u ↦ ψ u / M, ?_, fun S hS ↦ ?_⟩
  · have hmax_div : ∀ t : ℝ, max 0 (t / M) = max 0 t / M := fun t ↦ by
      rcases le_total 0 t with h | h
      · rw [max_eq_right h, max_eq_right (div_nonneg h hM_pos.le)]
      · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hM_pos.le), zero_div]
    have hneg_div : ∀ t : ℝ, -(t / M) = (-t) / M := fun t ↦ (neg_div M t).symm
    simp only [hneg_div, hmax_div, ← sum_div, ← add_div]
    exact div_self hM_pos.ne'
  · calc ∑ u, ψ u / M * chi ℝ S u = (∑ u, ψ u * chi ℝ S u) / M := by
            rw [sum_div]; refine sum_congr rfl fun u _ ↦ by ring
      _ = 0 := by rw [hψ_orth S hS, zero_div]

/-- **Theorem 9 (`thm:dualPartial`), Appendix A.2**: for `d < n` and disjoint sets `X, Y` with
`X ∪ Y` nonempty, the best approximation distance `ε` of `(X, Y)` by a degree-`d` polynomial
(Definition 7) and the maximum dual objective (`eqn:dualPartialObjective`) over partial dual
polynomials (`eqn:dualPartial`) are both attained and satisfy `ε = max v_dual 0`. -/
theorem dualPartial_exists_opt {n d : ℕ} (hd : d < n)
    {X Y : Finset (BitString n)} (hdisj : Disjoint X Y) (hD : (X ∪ Y).Nonempty) :
    ∃ (vPrimal vDual : ℝ),
      IsLeast {ε : ℝ | ∃ p, ApproxPartial X Y d ε p} vPrimal ∧
      IsGreatest {r : ℝ | ∃ φ, IsPartialDualPoly X Y d φ ∧ r = partialDualObj X Y φ} vDual ∧
      vPrimal = max vDual 0 := by
  classical
  let Sd := {S : Finset (Fin n) // S.card ≤ d}
  let A : Matrix ((↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ))) (Unit ⊕ Sd) ℝ := Matrix.of fun i j ↦
    match i, j with
    | .inl (.inl _), .inl () => -1
    | .inl (.inl x), .inr S => -chi ℝ S.1 x.1
    | .inl (.inr _), .inl () => -1
    | .inl (.inr y), .inr S => chi ℝ S.1 y.1
    | .inr (.inl _), .inl () => 0
    | .inr (.inl u), .inr S => -chi ℝ S.1 u.1
    | .inr (.inr _), .inl () => 0
    | .inr (.inr v), .inr S => chi ℝ S.1 v.1
  let b : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ := fun i ↦
    match i with
    | .inl (.inl _) => -1
    | .inl (.inr _) => 0
    | .inr (.inl _) => 0
    | .inr (.inr _) => 1
  let c : Unit ⊕ Sd → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  let evalPoly (x : Unit ⊕ Sd → ℝ) (u : BitString n) : ℝ := ∑ S : Sd, x (.inr S) * chi ℝ S.1 u
  have hmulVec_inlinl (x : Unit ⊕ Sd → ℝ) (u : ↥X) :
      (A *ᵥ x) (.inl (.inl u)) = -x (.inl ()) - evalPoly x u.1 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, neg_mul, one_mul,
      Finset.sum_neg_distrib, evalPoly]
    have hcomm : ∑ S : Sd, chi ℝ S.1 u.1 * x (.inr S) = ∑ S : Sd, x (.inr S) * chi ℝ S.1 u.1 :=
      sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hmulVec_inlinr (x : Unit ⊕ Sd → ℝ) (u : ↥Y) :
      (A *ᵥ x) (.inl (.inr u)) = -x (.inl ()) + evalPoly x u.1 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, neg_mul, one_mul, evalPoly]
    congr 1; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmulVec_inrinl (x : Unit ⊕ Sd → ℝ) (u : ↥(Xᶜ)) :
      (A *ᵥ x) (.inr (.inl u)) = -evalPoly x u.1 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, zero_mul, zero_add, neg_mul,
      Finset.sum_neg_distrib, evalPoly]
    congr 1; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmulVec_inrinr (x : Unit ⊕ Sd → ℝ) (u : ↥(Yᶜ)) :
      (A *ᵥ x) (.inr (.inr u)) = evalPoly x u.1 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, A, Matrix.of_apply, zero_mul, zero_add, evalPoly]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hprimal_iff (x : Unit ⊕ Sd → ℝ) :
      A *ᵥ x ≤ b ↔
        (∀ u ∈ X, 1 - x (.inl ()) ≤ evalPoly x u) ∧
        (∀ u ∈ Y, evalPoly x u ≤ x (.inl ())) ∧
        (∀ u ∈ Xᶜ, 0 ≤ evalPoly x u) ∧
        (∀ u ∈ Yᶜ, evalPoly x u ≤ 1) := by
    constructor
    · intro hx
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have h := hx (.inl (.inl ⟨u, hu⟩)); rw [hmulVec_inlinl] at h; simp only [b] at h; linarith
      · have h := hx (.inl (.inr ⟨u, hu⟩)); rw [hmulVec_inlinr] at h; simp only [b] at h; linarith
      · have h := hx (.inr (.inl ⟨u, hu⟩)); rw [hmulVec_inrinl] at h; simp only [b] at h; linarith
      · have h := hx (.inr (.inr ⟨u, hu⟩)); rw [hmulVec_inrinr] at h; simp only [b] at h; linarith
    · rintro ⟨h1, h2, h3, h4⟩ i
      match i with
      | .inl (.inl u) => rw [hmulVec_inlinl]; simp only [b]; linarith [h1 u.1 u.2]
      | .inl (.inr u) => rw [hmulVec_inlinr]; simp only [b]; linarith [h2 u.1 u.2]
      | .inr (.inl u) => rw [hmulVec_inrinl]; simp only [b]; linarith [h3 u.1 u.2]
      | .inr (.inr u) => rw [hmulVec_inrinr]; simp only [b]; linarith [h4 u.1 u.2]
  have hc_dot (x : Unit ⊕ Sd → ℝ) : c ⬝ᵥ x = -x (.inl ()) := by
    simp [dotProduct, Fintype.sum_sum_type, c]
  let posVar (y : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ) (u : BitString n) : ℝ :=
    if h : u ∈ X then y (.inl (.inl ⟨u, h⟩)) else y (.inr (.inl ⟨u, mem_compl.mpr h⟩))
  let negVar (y : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ) (u : BitString n) : ℝ :=
    if h : u ∈ Y then y (.inl (.inr ⟨u, h⟩)) else y (.inr (.inr ⟨u, mem_compl.mpr h⟩))
  have hyA_iff (y : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ) :
      y ᵥ* A = c ↔
        (∑ x : ↥X, y (.inl (.inl x)) + ∑ z : ↥Y, y (.inl (.inr z)) = 1) ∧
        IsOrthogonalLowDegree d (fun u ↦ posVar y u - negVar y u) := by
    have hsplit_pos (S : Finset (Fin n)) :
        ∑ u, posVar y u * chi ℝ S u =
          ∑ x : ↥X, y (.inl (.inl x)) * chi ℝ S x.1 +
            ∑ u : ↥(Xᶜ), y (.inr (.inl u)) * chi ℝ S u.1 := by
      rw [← sum_add_sum_compl X, ← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Xᶜ]
      congr 1
      · refine sum_congr rfl fun x _ ↦ by simp [posVar, x.2]
      · refine sum_congr rfl fun u _ ↦ ?_
        have hnot : u.1 ∉ X := mem_compl.mp u.2
        simp [posVar, hnot]
    have hsplit_neg (S : Finset (Fin n)) :
        ∑ u, negVar y u * chi ℝ S u =
          ∑ z : ↥Y, y (.inl (.inr z)) * chi ℝ S z.1 +
            ∑ v : ↥(Yᶜ), y (.inr (.inr v)) * chi ℝ S v.1 := by
      rw [← sum_add_sum_compl Y, ← Finset.sum_coe_sort Y, ← Finset.sum_coe_sort Yᶜ]
      congr 1
      · refine sum_congr rfl fun z _ ↦ by simp [negVar, z.2]
      · refine sum_congr rfl fun v _ ↦ ?_
        have hnot : v.1 ∉ Y := mem_compl.mp v.2
        simp [negVar, hnot]
    constructor
    · intro hyA
      have h0 := congrFun hyA (.inl ())
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
        Sum.elim_inl, mul_neg, mul_one, mul_zero, sum_const_zero, Finset.sum_neg_distrib,
        add_zero] at h0
      refine ⟨by linarith, fun S hS ↦ ?_⟩
      have hS' := congrFun hyA (.inr ⟨S, hS⟩)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
        Sum.elim_inr, mul_neg, Finset.sum_neg_distrib] at hS'
      simp only [sub_mul, sum_sub_distrib, hsplit_pos S, hsplit_neg S]
      linarith
    · rintro ⟨hsum, horth⟩
      funext j
      cases j with
      | inl u =>
        cases u
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
          Sum.elim_inl, mul_neg, mul_one, mul_zero, sum_const_zero, Finset.sum_neg_distrib,
          add_zero]
        linarith
      | inr S =>
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
          Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
        have hS := horth S.1 S.2
        simp only [sub_mul, sum_sub_distrib, hsplit_pos S.1, hsplit_neg S.1] at hS
        linarith
  have hyb_eq (y : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ) :
      y ⬝ᵥ b = -(∑ x : ↥X, y (.inl (.inl x)) - ∑ v : ↥(Yᶜ), y (.inr (.inr v))) := by
    simp only [dotProduct, Fintype.sum_sum_type, b, mul_neg, mul_one, mul_zero, sum_const_zero,
      Finset.sum_neg_distrib, add_zero, zero_add]
    ring
  have hP : ∃ x : Unit ⊕ Sd → ℝ, A *ᵥ x ≤ b := by
    let x₀ : Unit ⊕ Sd → ℝ := fun j ↦
      match j with
      | .inl () => 1 / 2
      | .inr S => if S.1 = ∅ then 1 / 2 else 0
    have heval : ∀ u, evalPoly x₀ u = 1 / 2 := fun u ↦ by
      simp only [evalPoly, x₀]
      rw [sum_eq_single (⟨∅, Nat.zero_le d⟩ : Sd)]
      · simp
      · intro S _ hS
        have : S.1 ≠ ∅ := fun h ↦ hS (Subtype.ext h)
        simp [this]
      · intro hmem; exact (hmem (mem_univ _)).elim
    exact ⟨x₀, (hprimal_iff x₀).mpr ⟨fun _ _ ↦ by rw [heval]; simp only [x₀]; norm_num,
      fun _ _ ↦ by rw [heval], fun _ _ ↦ by rw [heval]; norm_num,
      fun _ _ ↦ by rw [heval]; norm_num⟩⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_isPartialDualPoly hd hD
  have hDfeas : ∃ y : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ, 0 ≤ y ∧ y ᵥ* A = c := by
    let y₀ : (↥X ⊕ ↥Y) ⊕ (↥(Xᶜ) ⊕ ↥(Yᶜ)) → ℝ := fun i ↦
      match i with
      | .inl (.inl x) => max 0 (φ₀ x.1)
      | .inl (.inr z) => max 0 (-φ₀ z.1)
      | .inr (.inl u) => max 0 (φ₀ u.1)
      | .inr (.inr v) => max 0 (-φ₀ v.1)
    refine ⟨y₀, fun i ↦ ?_, (hyA_iff y₀).mpr ⟨?_, ?_⟩⟩
    · match i with
      | .inl (.inl _) => exact le_max_left 0 _
      | .inl (.inr _) => exact le_max_left 0 _
      | .inr (.inl _) => exact le_max_left 0 _
      | .inr (.inr _) => exact le_max_left 0 _
    · have h1 := hφ₀.1
      rw [← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Y] at h1
      exact h1
    · have hsub : ∀ u, posVar y₀ u - negVar y₀ u = φ₀ u := fun u ↦ by
        have hp : posVar y₀ u = max 0 (φ₀ u) := by by_cases h : u ∈ X <;> simp [posVar, y₀, h]
        have hn : negVar y₀ u = max 0 (-φ₀ u) := by by_cases h : u ∈ Y <;> simp [negVar, y₀, h]
        rw [hp, hn]
        rcases le_total 0 (φ₀ u) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
        · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
      simpa [hsub] using hφ₀.2
  obtain ⟨v, ⟨⟨xStar, hxStar, hxv⟩, hmax⟩, ⟨⟨yStar, ⟨hyStar0, hyStarA⟩, hyv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct A b c hP hDfeas
  dsimp only at hxv hyv
  set εStar : ℝ := xStar (.inl ())
  have hv_eq : v = -εStar := by rw [← hxv, hc_dot]
  obtain ⟨h1Star, h2Star, h3Star, h4Star⟩ := (hprimal_iff xStar).mp hxStar
  have hε0 : 0 ≤ εStar := by
    obtain ⟨u₀, hu₀⟩ := hD
    rcases mem_union.mp hu₀ with hx | hy
    · have hnotY : u₀ ∈ Yᶜ := mem_compl.mpr (Finset.disjoint_left.mp hdisj hx)
      linarith [h1Star u₀ hx, h4Star u₀ hnotY]
    · have hnotX : u₀ ∈ Xᶜ := mem_compl.mpr (Finset.disjoint_right.mp hdisj hy)
      linarith [h2Star u₀ hy, h3Star u₀ hnotX]
  have hε_half : εStar ≤ 1 / 2 := by
    have hconst : ApproxPartial X Y d (1 / 2) (fun _ ↦ 1 / 2) :=
      ⟨const_mem_lowDegree d (1 / 2), fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
        fun _ ↦ by norm_num⟩
    obtain ⟨α, hα⟩ := mem_lowDegree_iff_exists_chi_coeffs.mp hconst.1
    let xHalf : Unit ⊕ Sd → ℝ := Sum.elim (fun _ ↦ 1 / 2) α
    have hxHalf : A *ᵥ xHalf ≤ b := (hprimal_iff xHalf).mpr
      ⟨fun u hu ↦ by
         simp only [evalPoly, xHalf, Sum.elim_inl, Sum.elim_inr]
         rw [← hα u]
         linarith [(abs_le.mp (hconst.2.1 u hu)).1],
       fun u _ ↦ by
         simp only [evalPoly, xHalf, Sum.elim_inl, Sum.elim_inr]
         rw [← hα u],
       fun u _ ↦ by
         simp only [evalPoly, xHalf, Sum.elim_inr]
         rw [← hα u]
         exact (hconst.2.2.2 u).1,
       fun u _ ↦ by
         simp only [evalPoly, xHalf, Sum.elim_inr]
         rw [← hα u]
         exact (hconst.2.2.2 u).2⟩
    have hle : c ⬝ᵥ xHalf ≤ v := hmax ⟨xHalf, hxHalf, rfl⟩
    rw [hc_dot, hv_eq] at hle
    simpa [xHalf] using neg_le_neg hle
  have hpStar_approx : ApproxPartial X Y d εStar (evalPoly xStar) := by
    refine ⟨mem_lowDegree_iff_exists_chi_coeffs.mpr ⟨fun S ↦ xStar (.inr S), fun _ ↦ rfl⟩,
      fun u hu ↦ ?_, fun u hu ↦ ?_, fun u ↦ ?_⟩
    · have hnotY : u ∈ Yᶜ := mem_compl.mpr (Finset.disjoint_left.mp hdisj hu)
      exact abs_le.mpr ⟨by linarith [h1Star u hu], by linarith [h4Star u hnotY]⟩
    · have hnotX : u ∈ Xᶜ := mem_compl.mpr (Finset.disjoint_right.mp hdisj hu)
      exact abs_le.mpr ⟨by linarith [h3Star u hnotX, hε0], h2Star u hu⟩
    · constructor
      · by_cases hu : u ∈ X
        · linarith [h1Star u hu, hε_half]
        · exact h3Star u (mem_compl.mpr hu)
      · by_cases hu : u ∈ Y
        · linarith [h2Star u hu, hε_half]
        · exact h4Star u (mem_compl.mpr hu)
  have hleast : IsLeast {ε : ℝ | ∃ p, ApproxPartial X Y d ε p} εStar := by
    refine ⟨⟨evalPoly xStar, hpStar_approx⟩, ?_⟩
    rintro ε ⟨p, hp⟩
    obtain ⟨α, hα⟩ := mem_lowDegree_iff_exists_chi_coeffs.mp hp.1
    let x' : Unit ⊕ Sd → ℝ := Sum.elim (fun _ ↦ ε) α
    have hx' : A *ᵥ x' ≤ b := (hprimal_iff x').mpr
      ⟨fun u hu ↦ by
         simp only [evalPoly, x', Sum.elim_inl, Sum.elim_inr]
         rw [← hα u]
         linarith [(abs_le.mp (hp.2.1 u hu)).1],
       fun u hu ↦ by
         simp only [evalPoly, x', Sum.elim_inl, Sum.elim_inr]
         rw [← hα u]
         exact (abs_le.mp (hp.2.2.1 u hu)).2,
       fun u _ ↦ by
         simp only [evalPoly, x', Sum.elim_inr]
         rw [← hα u]
         exact (hp.2.2.2 u).1,
       fun u _ ↦ by
         simp only [evalPoly, x', Sum.elim_inr]
         rw [← hα u]
         exact (hp.2.2.2 u).2⟩
    have hle : c ⬝ᵥ x' ≤ v := hmax ⟨x', hx', rfl⟩
    rw [hc_dot, hv_eq] at hle
    simpa [x'] using neg_le_neg hle
  rcases hε0.eq_or_lt with hεzero | hεpos
  · let validS : Finset (BitString n → Bool) :=
      univ.filter fun s ↦
        ∃ φ, IsPartialDualPoly X Y d φ ∧ ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0
    have hvalidS_ne : validS.Nonempty := by
      let s₀ : BitString n → Bool := fun u ↦ decide (0 ≤ φ₀ u)
      refine ⟨s₀, mem_filter.mpr ⟨mem_univ _, φ₀, hφ₀, fun u ↦ ?_⟩⟩
      by_cases h : 0 ≤ φ₀ u <;> simp [s₀, h, le_of_not_ge]
    let optPhi (s : BitString n → Bool) : BitString n → ℝ :=
      if h : s ∈ validS then
        (exists_isGreatest_on_sign_pattern s (mem_filter.mp h).2).choose
      else φ₀
    have hopt_spec {s : BitString n → Bool} (hs : s ∈ validS) :
        (IsPartialDualPoly X Y d (optPhi s) ∧
          ∀ u, if s u then 0 ≤ optPhi s u else optPhi s u ≤ 0) ∧
        ∀ φ, IsPartialDualPoly X Y d φ → (∀ u, if s u then 0 ≤ φ u else φ u ≤ 0) →
          partialDualObj X Y φ ≤ partialDualObj X Y (optPhi s) := by
      simpa only [optPhi, hs, ↓reduceDIte] using
        (exists_isGreatest_on_sign_pattern s (mem_filter.mp hs).2).choose_spec
    obtain ⟨sMax, hsMax_mem, hsMax_ge⟩ :=
      Finset.exists_max_image validS (fun s ↦ partialDualObj X Y (optPhi s)) hvalidS_ne
    set φMax := optPhi sMax
    have hφMax_pd : IsPartialDualPoly X Y d φMax := (hopt_spec hsMax_mem).1.1
    have hgreat :
        IsGreatest {r : ℝ | ∃ φ, IsPartialDualPoly X Y d φ ∧ r = partialDualObj X Y φ}
          (partialDualObj X Y φMax) := by
      refine ⟨⟨φMax, hφMax_pd, rfl⟩, ?_⟩
      rintro _ ⟨φ, hφ, rfl⟩
      let s : BitString n → Bool := fun u ↦ decide (0 ≤ φ u)
      have hs_sign : ∀ u, if s u then 0 ≤ φ u else φ u ≤ 0 := fun u ↦ by
        by_cases h : 0 ≤ φ u <;> simp [s, h, le_of_not_ge]
      have hs_mem : s ∈ validS := mem_filter.mpr ⟨mem_univ _, φ, hφ, hs_sign⟩
      exact ((hopt_spec hs_mem).2 φ hφ hs_sign).trans (hsMax_ge s hs_mem)
    have hle0 : partialDualObj X Y φMax ≤ 0 := by
      rw [hεzero]
      exact dualPartial_weak_duality hpStar_approx hφMax_pd
    refine ⟨εStar, partialDualObj X Y φMax, hleast, hgreat, ?_⟩
    rw [max_eq_right hle0, ← hεzero]
  · have hcs := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le hxStar hyStar0 hyStarA).mp
      (hxv.trans hyv.symm)
    obtain ⟨hsum1, horth⟩ := (hyA_iff yStar).mp hyStarA
    let φStar : BitString n → ℝ := fun u ↦ posVar yStar u - negVar yStar u
    have hdisj_vars (u : BitString n) : posVar yStar u = 0 ∨ negVar yStar u = 0 := by
      by_cases hx : u ∈ X
      · have hny : u ∉ Y := Finset.disjoint_left.mp hdisj hx
        rcases hcs (.inl (.inl ⟨u, hx⟩)) with ha | hta
        · exact Or.inl (by simp [posVar, hx, ha])
        · rcases hcs (.inr (.inr ⟨u, mem_compl.mpr hny⟩)) with hd' | htd
          · exact Or.inr (by simp [negVar, hny, hd'])
          · rw [hmulVec_inlinl] at hta
            rw [hmulVec_inrinr] at htd
            simp only [b] at hta htd
            linarith
      · by_cases hy : u ∈ Y
        · rcases hcs (.inr (.inl ⟨u, mem_compl.mpr hx⟩)) with hc' | htc
          · exact Or.inl (by simp [posVar, hx, hc'])
          · rcases hcs (.inl (.inr ⟨u, hy⟩)) with hb' | htb
            · exact Or.inr (by simp [negVar, hy, hb'])
            · rw [hmulVec_inrinl] at htc
              rw [hmulVec_inlinr] at htb
              simp only [b] at htc htb
              linarith
        · rcases hcs (.inr (.inl ⟨u, mem_compl.mpr hx⟩)) with hc' | htc
          · exact Or.inl (by simp [posVar, hx, hc'])
          · rcases hcs (.inr (.inr ⟨u, mem_compl.mpr hy⟩)) with hd' | htd
            · exact Or.inr (by simp [negVar, hy, hd'])
            · rw [hmulVec_inrinl] at htc
              rw [hmulVec_inrinr] at htd
              simp only [b] at htc htd
              linarith
    have hpos_nonneg (u : BitString n) : 0 ≤ posVar yStar u := by
      by_cases hx : u ∈ X <;> simp only [posVar, hx, ↓reduceDIte]
      · exact hyStar0 _
      · exact hyStar0 _
    have hneg_nonneg (u : BitString n) : 0 ≤ negVar yStar u := by
      by_cases hy : u ∈ Y <;> simp only [negVar, hy, ↓reduceDIte]
      · exact hyStar0 _
      · exact hyStar0 _
    have hpos_eq (u : BitString n) : max 0 (φStar u) = posVar yStar u := by
      rcases hdisj_vars u with hp0 | hn0
      · simp only [φStar, hp0, zero_sub]
        exact max_eq_left (neg_nonpos.mpr (hneg_nonneg u))
      · simp only [φStar, hn0, sub_zero]
        exact max_eq_right (hpos_nonneg u)
    have hneg_eq (u : BitString n) : max 0 (-φStar u) = negVar yStar u := by
      rcases hdisj_vars u with hp0 | hn0
      · simp only [φStar, hp0, zero_sub, neg_neg]
        exact max_eq_right (hneg_nonneg u)
      · simp only [φStar, hn0, sub_zero]
        exact max_eq_left (neg_nonpos.mpr (hpos_nonneg u))
    have hpdStar : IsPartialDualPoly X Y d φStar := by
      refine ⟨?_, horth⟩
      rw [← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Y]
      have h1 : ∑ x : ↥X, max 0 (φStar x.1) = ∑ x : ↥X, yStar (.inl (.inl x)) :=
        sum_congr rfl fun x _ ↦ by rw [hpos_eq]; simp [posVar, x.2]
      have h2 : ∑ z : ↥Y, max 0 (-φStar z.1) = ∑ z : ↥Y, yStar (.inl (.inr z)) :=
        sum_congr rfl fun z _ ↦ by rw [hneg_eq]; simp [negVar, z.2]
      rw [h1, h2, hsum1]
    have hobj_val : partialDualObj X Y φStar = εStar := by
      rw [partialDualObj, ← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Yᶜ]
      have h1 : ∑ x : ↥X, max 0 (φStar x.1) = ∑ x : ↥X, yStar (.inl (.inl x)) :=
        sum_congr rfl fun x _ ↦ by rw [hpos_eq]; simp [posVar, x.2]
      have h2 : ∑ v : ↥(Yᶜ), max 0 (-φStar v.1) = ∑ v : ↥(Yᶜ), yStar (.inr (.inr v)) :=
        sum_congr rfl fun v _ ↦ by
          have hny : v.1 ∉ Y := mem_compl.mp v.2
          rw [hneg_eq]; simp [negVar, hny]
      rw [h1, h2]
      have := hyv.trans hv_eq
      rw [hyb_eq] at this
      linarith
    refine ⟨εStar, εStar, hleast, ⟨⟨φStar, hpdStar, hobj_val.symm⟩, ?_⟩,
      (max_eq_left hε0).symm⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact dualPartial_weak_duality hpStar_approx hφ

/-- **Theorem 9 (`thm:dualPartial`)**, unconditional `sInf = max (sSup ...) 0` formulation for all
degrees `d` and disjoint `X, Y`. -/
theorem dualPartial_sInf_eq_max_sSup {n d : ℕ}
    {X Y : Finset (BitString n)} (hdisj : Disjoint X Y) :
    sInf {ε : ℝ | 0 ≤ ε ∧ ∃ p, ApproxPartial X Y d ε p} =
      max (sSup {r : ℝ | ∃ φ, IsPartialDualPoly X Y d φ ∧ r = partialDualObj X Y φ}) 0 := by
  by_cases hcond : d < n ∧ (X ∪ Y).Nonempty
  · obtain ⟨vP, vD, hleast, hgreat, heq⟩ := dualPartial_exists_opt hcond.1 hdisj hcond.2
    have hvP0 : 0 ≤ vP := by rw [heq]; exact le_max_right _ _
    have hleast' : IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ p, ApproxPartial X Y d ε p} vP :=
      ⟨⟨hvP0, hleast.1⟩, fun ε hε ↦ hleast.2 hε.2⟩
    rw [hleast'.csInf_eq, hgreat.csSup_eq, heq]
  · have hzero_mem : (0 : ℝ) ∈ {ε : ℝ | 0 ≤ ε ∧ ∃ p, ApproxPartial X Y d ε p} := by
      refine ⟨le_rfl, ?_⟩
      by_cases hd : d < n
      · have hemp : X ∪ Y = ∅ := not_nonempty_iff_eq_empty.mp fun h ↦ hcond ⟨hd, h⟩
        have hX : X = ∅ := Finset.subset_empty.mp (subset_union_left.trans hemp.subset)
        have hY : Y = ∅ := Finset.subset_empty.mp (subset_union_right.trans hemp.subset)
        exact ⟨fun _ ↦ 0, const_mem_lowDegree d 0, by simp [hX], by simp [hY],
          fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
      · have hdn : n ≤ d := not_lt.mp hd
        let p : BitString n → ℝ := fun x ↦ if x ∈ X then 1 else 0
        have hp_deg : p ∈ lowDegree ℝ (Fin n) d := by
          have := mem_lowDegree_self (R := ℝ) (ι := Fin n) p
          rw [Fintype.card_fin] at this
          exact lowDegree_mono hdn this
        refine ⟨p, hp_deg, fun x hx ↦ by simp [p, hx], fun y hy ↦ ?_, fun x ↦ ?_⟩
        · have hnotX : y ∉ X := Finset.disjoint_right.mp hdisj hy
          simp [p, hnotX]
        · by_cases hx : x ∈ X <;> simp [p, hx]
    have hinf_eq : sInf {ε : ℝ | 0 ≤ ε ∧ ∃ p, ApproxPartial X Y d ε p} = 0 :=
      (IsLeast.csInf_eq ⟨hzero_mem, fun _ h ↦ h.1⟩)
    have hdual_empty :
        {r : ℝ | ∃ φ, IsPartialDualPoly X Y d φ ∧ r = partialDualObj X Y φ} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro φ hφ _
      by_cases hd : d < n
      · have hemp : X ∪ Y = ∅ := not_nonempty_iff_eq_empty.mp fun h ↦ hcond ⟨hd, h⟩
        have hX : X = ∅ := Finset.subset_empty.mp (subset_union_left.trans hemp.subset)
        have hY : Y = ∅ := Finset.subset_empty.mp (subset_union_right.trans hemp.subset)
        have h1 := hφ.1
        simp [hX, hY] at h1
      · have hdn : n ≤ d := not_lt.mp hd
        have hφzero : φ = 0 := by
          funext x
          have hmem : (fun u : BitString n ↦ if u = x then (1 : ℝ) else 0) ∈
              lowDegree ℝ (Fin n) d := by
            have := mem_lowDegree_self (R := ℝ) (ι := Fin n) (fun u ↦ if u = x then (1 : ℝ) else 0)
            rw [Fintype.card_fin] at this
            exact lowDegree_mono hdn this
          have h0 := sum_mul_eq_zero_of_isOrthogonalLowDegree hφ.2 hmem
          simpa using h0
        have h1 := hφ.1
        simp [hφzero] at h1
    rw [hinf_eq, hdual_empty, Real.sSup_empty, max_self]

/-- **Remark (`main.tex:957-961`)**: taking `max · 0` in (`eqn:dualPartialObjective`) is
necessary. For `n ≥ 3`, `d = n - 1`, and distinct inputs `x₀ ≠ y₀` with `X = {x₀}`, `Y = {y₀}`,
the function is `0`-approximable by a degree-`1` polynomial (hence `ε = 0`), whereas every
feasible partial dual polynomial `φ` satisfies `partialDualObj {x₀} {y₀} φ < 0`. -/
theorem dualPartial_max_zero_necessary {n : ℕ} (hn : 3 ≤ n)
    {x₀ y₀ : BitString n} (hne : x₀ ≠ y₀) :
    (∃ p, ApproxPartial {x₀} {y₀} (n - 1) 0 p) ∧
    ∀ φ, IsPartialDualPoly {x₀} {y₀} (n - 1) φ → partialDualObj {x₀} {y₀} φ < 0 := by
  classical
  constructor
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let p : BitString n → ℝ := fun x ↦ if x i = x₀ i then 1 else 0
    have hp_deg1 : p ∈ lowDegree ℝ (Fin n) 1 := by
      cases hx : x₀ i
      · have hpeq : p = 1 - fun x : BitString n ↦ bitVal ℝ (x i) := by
          funext x; cases hxi : x i <;> simp [p, hx, hxi, bitVal]
        rw [hpeq]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
      · have hpeq : p = fun x : BitString n ↦ bitVal ℝ (x i) := by
          funext x; cases hxi : x i <;> simp [p, hx, hxi, bitVal]
        rw [hpeq]
        exact bitVal_mem_lowDegree i
    refine ⟨p, lowDegree_mono (by omega) hp_deg1, ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      simp [p]
    · intro y hy
      rw [mem_singleton.mp hy]
      have hne' : y₀ i ≠ x₀ i := hi.symm
      simp [p, hne']
    · intro x
      by_cases h : x i = x₀ i <;> simp [p, h]
  · intro φ hφ
    have hcoeff : ∀ S : Finset (Fin n), S ≠ univ → fourierCoeff φ S = 0 := by
      intro S hS
      have hcard : S.card ≤ n - 1 := by
        have hlt : S.card < (univ : Finset (Fin n)).card :=
          Finset.card_lt_card (ssubset_univ_iff.mpr hS)
        simp only [card_univ, Fintype.card_fin] at hlt
        omega
      rw [fourierCoeff_eq_sum, hφ.2 S hcard, zero_div]
    have hpar_eq : ∀ x : BitString n, φ x = fourierCoeff φ univ * chi ℝ univ x := by
      intro x
      rw [← sum_fourierCoeff_mul_chi φ x, sum_eq_single univ]
      · intro S _ hS; rw [hcoeff S hS, zero_mul]
      · intro hmem; exact (hmem (mem_univ _)).elim
    set c := fourierCoeff φ univ
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hφ0 : φ = 0 := funext fun x ↦ by simp [hpar_eq x, hc0]
      have h1 := hφ.1
      simp [hφ0] at h1
    have habs_val : ∀ x, |φ x| = |c| := fun x ↦ by
      rw [hpar_eq x, abs_mul, abs_chi, mul_one]
    have hsum_neg : ∑ x : BitString n, max 0 (-φ x) = (2 : ℝ) ^ (n - 1) * |c| := by
      have hsum0 : ∑ x : BitString n, φ x = 0 := by
        have := hφ.2 ∅ (Nat.zero_le _)
        simpa [chi_empty] using this
      have hsum_abs : ∑ x : BitString n, |φ x| = (2 : ℝ) ^ n * |c| := by
        calc ∑ x : BitString n, |φ x| = ∑ _x : BitString n, |c| :=
                sum_congr rfl fun x _ ↦ habs_val x
          _ = (2 : ℝ) ^ n * |c| := by simp [sum_const, Fintype.card_pi]
      have hdecomp : ∀ x, |φ x| - φ x = 2 * max 0 (-φ x) := fun x ↦ by
        rcases le_total 0 (φ x) with h | h
        · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring
      have h2 : 2 * ∑ x : BitString n, max 0 (-φ x) = (2 : ℝ) ^ n * |c| := by
        rw [mul_sum]
        calc ∑ x, 2 * max 0 (-φ x) = ∑ x, (|φ x| - φ x) :=
                sum_congr rfl fun x _ ↦ (hdecomp x).symm
          _ = ∑ x, |φ x| - ∑ x, φ x := sum_sub_distrib _ _
          _ = (2 : ℝ) ^ n * |c| := by rw [hsum_abs, hsum0, sub_zero]
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow] at h2
      linarith
    have hcompl_eq :
        ∑ x ∈ ({y₀} : Finset (BitString n))ᶜ, max 0 (-φ x) =
          (2 : ℝ) ^ (n - 1) * |c| - max 0 (-φ y₀) := by
      have := sum_add_sum_compl ({y₀} : Finset (BitString n)) (fun x ↦ max 0 (-φ x))
      rw [sum_singleton, hsum_neg] at this
      linarith
    have hpos_le : max 0 (φ x₀) ≤ |c| := by
      rw [← habs_val x₀]
      exact max_le (abs_nonneg _) (le_abs_self _)
    have hneg_le : max 0 (-φ y₀) ≤ |c| := by
      rw [← habs_val y₀]
      exact max_le (abs_nonneg _) (neg_le_abs _)
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      have h2 : 2 ≤ n - 1 := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) h2
    have hobj : partialDualObj {x₀} {y₀} φ =
        max 0 (φ x₀) + max 0 (-φ y₀) - (2 : ℝ) ^ (n - 1) * |c| := by
      rw [partialDualObj, sum_singleton, hcompl_eq]
      ring
    have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
    nlinarith

/-! ### Proof 1 of Theorem 1 (`thm:identically`) via Dual Polynomials (`main.tex:442-461`) -/

/-- **Theorem 1 (`thm:identically`), Proof 1 (via dual polynomials)**: if `X, Y ⊆ {0, 1}^n` are
disjoint and admit probability distributions `μ` on `X` and `ν` on `Y` agreeing on every partial
assignment of weight at most `2m`, then any `T`-query quantum algorithm distinguishing `X` and `Y`
with error `ε < 1 / 2` must make strictly more than `m` queries (`m < T`). -/
theorem identically_query_lower_bound_via_dual_poly {n m : ℕ} {W : Type*} [Fintype W]
    {X Y : Finset (BitString n)} (hdisj : Disjoint X Y)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hind : ∀ a : Assignment n Bool, a.weight ≤ 2 * m →
      probAgrees Subtype.val μ a = probAgrees Subtype.val ν a)
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) {ε : ℝ} (hε : ε < 1 / 2)
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (run U ψ₀ y T) S_acc ≤ ε) :
    m < T := by
  classical
  let φ : BitString n → ℝ := fun x ↦
    if hx : x ∈ X then μ ⟨x, hx⟩ / 2
    else if hy : x ∈ Y then -(ν ⟨x, hy⟩ / 2)
    else 0
  have hφ_pos (x : BitString n) (hx : x ∈ X) : max 0 (φ x) = μ ⟨x, hx⟩ / 2 := by
    simp only [φ, hx, ↓reduceDIte]
    exact max_eq_right (div_nonneg (hμ.1 ⟨x, hx⟩) zero_le_two)
  have hφ_neg_Y (y : BitString n) (hy : y ∈ Y) : max 0 (-φ y) = ν ⟨y, hy⟩ / 2 := by
    have hnx : y ∉ X := Finset.disjoint_right.mp hdisj hy
    simp only [φ, hnx, hy, ↓reduceDIte, neg_neg]
    exact max_eq_right (div_nonneg (hν.1 ⟨y, hy⟩) zero_le_two)
  have hφ_neg_compl (z : BitString n) (hz : z ∈ Yᶜ) : max 0 (-φ z) = 0 := by
    have hny : z ∉ Y := mem_compl.mp hz
    by_cases hzx : z ∈ X
    · simp only [φ, hzx, ↓reduceDIte]
      exact max_eq_left (neg_nonpos.mpr (div_nonneg (hμ.1 ⟨z, hzx⟩) zero_le_two))
    · simp [φ, hzx, hny]
  have hφ_norm : ∑ x ∈ X, max 0 (φ x) + ∑ y ∈ Y, max 0 (-φ y) = 1 := by
    rw [← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Y]
    have h1 : ∑ x : X, max 0 (φ x.1) = 1 / 2 := by
      calc ∑ x : X, max 0 (φ x.1) = ∑ x : X, μ x / 2 :=
              sum_congr rfl fun x _ ↦ hφ_pos x.1 x.2
        _ = (∑ x : X, μ x) / 2 := (sum_div _ _ _).symm
        _ = 1 / 2 := by rw [hμ.2]
    have h2 : ∑ y : Y, max 0 (-φ y.1) = 1 / 2 := by
      calc ∑ y : Y, max 0 (-φ y.1) = ∑ y : Y, ν y / 2 :=
              sum_congr rfl fun y _ ↦ hφ_neg_Y y.1 y.2
        _ = (∑ y : Y, ν y) / 2 := (sum_div _ _ _).symm
        _ = 1 / 2 := by rw [hν.2]
    rw [h1, h2]; norm_num
  have hφ_orth : IsOrthogonalLowDegree (2 * m) φ := by
    rw [isOrthogonalLowDegree_iff_sum_agrees_eq_zero]
    intro a ha
    have hsplit : ∑ x with a.Agrees x, φ x =
        probAgrees Subtype.val μ a / 2 - probAgrees Subtype.val ν a / 2 := by
      rw [sum_filter, probAgrees_eq_sum_ite, probAgrees_eq_sum_ite, sum_div, sum_div]
      have hXpart : ∑ x ∈ X, (if a.Agrees x then φ x else 0) =
          ∑ x : X, (if a.Agrees x.1 then μ x else 0) / 2 := by
        rw [← Finset.sum_coe_sort X]
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hax : a.Agrees x.1 <;> simp [φ, x.2, hax]
      have hYpart : ∑ y ∈ Y, (if a.Agrees y then φ y else 0) =
          -(∑ y : Y, (if a.Agrees y.1 then ν y else 0) / 2) := by
        rw [← Finset.sum_coe_sort Y, ← Finset.sum_neg_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        have hnx : y.1 ∉ X := Finset.disjoint_right.mp hdisj y.2
        by_cases hay : a.Agrees y.1 <;> simp [φ, hnx, y.2, hay]
      have hrest : ∑ z ∈ (X ∪ Y)ᶜ, (if a.Agrees z then φ z else 0) = 0 := by
        refine sum_eq_zero fun z hz ↦ ?_
        have hnot : z ∉ X ∪ Y := mem_compl.mp hz
        have hnx : z ∉ X := fun h ↦ hnot (mem_union_left Y h)
        have hny : z ∉ Y := fun h ↦ hnot (mem_union_right X h)
        simp [φ, hnx, hny]
      rw [← sum_add_sum_compl (X ∪ Y), sum_union hdisj, hXpart, hYpart, hrest, add_zero]
      ring
    rw [hsplit, hind a ha, sub_self]
  have hφ_obj : partialDualObj X Y φ = 1 / 2 := by
    rw [partialDualObj, ← Finset.sum_coe_sort X]
    have h1 : ∑ x : X, max 0 (φ x.1) = 1 / 2 := by
      calc ∑ x : X, max 0 (φ x.1) = ∑ x : X, μ x / 2 :=
              sum_congr rfl fun x _ ↦ hφ_pos x.1 x.2
        _ = (∑ x : X, μ x) / 2 := (sum_div _ _ _).symm
        _ = 1 / 2 := by rw [hμ.2]
    have h2 : ∑ z ∈ Yᶜ, max 0 (-φ z) = 0 := sum_eq_zero fun z hz ↦ hφ_neg_compl z hz
    rw [h1, h2, sub_zero]
  by_contra hle
  have hTm : 2 * T ≤ 2 * m := by omega
  have happ := approxPartial_of_quantum_algorithm U hψ₀ T S_acc hX hY
  have happ2m : ApproxPartial X Y (2 * m) ε (fun x ↦ measureProb (run U ψ₀ x T) S_acc) :=
    ⟨lowDegree_mono hTm happ.1, happ.2.1, happ.2.2.1, happ.2.2.2⟩
  have hbound := dualPartial_weak_duality happ2m ⟨hφ_norm, hφ_orth⟩
  rw [hφ_obj] at hbound
  linarith

end Papers.arxiv_2301_10317
