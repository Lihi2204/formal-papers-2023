module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Papers.arxiv_2303_17837.Defs

/-!
# Quadratic Eigenvalue Relations and Bethe Root Parametrization

This module formalizes the first part of Section 4 of W. J. P. van Tonder and J. Links,
*"Supersymmetry and integrability for a class of $XY$ central spin models"*, `arXiv:2303.17837v1`
(lines 188–238 of `draft_v3.tex`):

1. **Bright/dark state parameters $\alpha_\pm$, logarithmic derivative of $Q(u) \in \mathbb{C}[X]$,
   homogeneous linear system solvability, and complex root extraction** (`alphaPlus_eq`,
   `alphaMinus_eq`, `alphaParam_sub_half_sq`, `bethePolyQ_monic`, `bethePolyQ_natDegree`,
   `bethePolyP_monic`, `bethePolyP_natDegree`, `eval_derivative_bethePolyQ`,
   `bethePolyQ_derivative_div_eval`, `exists_ne_zero_ker_of_fin_succ`,
   `exists_nonzero_poly_betheLinearSystem`, `exists_roots_of_complex_poly`,
   `exists_bethe_roots_of_poly`).
2. **Rational transformation of the quadratic eigenvalue relations (Eq. (9)) under the complex
   Bethe root parametrization (Eq. (10)) to $S(\epsilon_j) = 0$**
   (`mul_sq_paramEigenvalue_sub_quadraticRelationRHS`,
   `quadraticEigenvalueRelation_paramEigenvalue_iff`).
-/

public section

namespace Papers.arxiv_2303_17837

open Polynomial BigOperators Finset
open scoped Polynomial

/-! ## Section 4.1: Properties of $\alpha_\pm$, $Q(u)$, $P(u)$, and Linear System Solvability -/

/-- The bright-state parameter satisfies $\alpha_+ = \frac{L + 2}{2}$ (Section 4). -/
theorem alphaPlus_eq (L : ℕ) : alphaPlus L = ((L : ℝ) + 2) / 2 := by
  rw [alphaPlus_def]
  ring

/-- The dark-state parameter satisfies $\alpha_- = \frac{L}{2}$ (Section 4). -/
theorem alphaMinus_eq (L : ℕ) : alphaMinus L = (L : ℝ) / 2 := by
  rw [alphaMinus_def]
  ring

/-- For both choices $\alpha_\pm = \frac{1}{2}(L + 1 \pm 1)$,
$\left(\alpha_\pm - \frac{L + 1}{2}\right)^2 = \frac{1}{4}$. -/
theorem alphaParam_sub_half_sq (L : ℕ) (plus : Bool) :
    (alphaParam L plus - ((L : ℝ) + 1) / 2) ^ 2 = 1 / 4 := by
  cases plus <;> simp [alphaPlus_def, alphaMinus_def] <;> ring

theorem monic_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (v : ι → R) :
    (∏ j ∈ s, (X - C (v j))).Monic :=
  monic_prod_of_monic s (fun j => X - C (v j)) (fun j _ => monic_X_sub_C (v j))

theorem natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (v : ι → R) :
    (∏ j ∈ s, (X - C (v j))).natDegree = s.card := by
  rw [natDegree_prod_of_monic s (fun j => X - C (v j)) (fun j _ => monic_X_sub_C (v j))]
  simp

/-- The Bethe polynomial $Q(u) = \prod_{j=1}^L (u - v_j) \in \mathbb{C}[X]$ is monic
(Section 4). -/
theorem bethePolyQ_monic {L : ℕ} (v : Fin L → ℂ) : (bethePolyQ v).Monic := by
  rw [bethePolyQ_def]
  exact monic_prod_X_sub_C univ v

/-- The Bethe polynomial $Q(u) = \prod_{j=1}^L (u - v_j)$ has degree $L$ (Section 4). -/
@[simp]
theorem bethePolyQ_natDegree {L : ℕ} (v : Fin L → ℂ) : (bethePolyQ v).natDegree = L := by
  rw [bethePolyQ_def, natDegree_prod_X_sub_C, Finset.card_fin]

/-- The site parameter polynomial $P(u) = \prod_{j=1}^L (u - \epsilon_j) \in \mathbb{C}[X]$ is
monic (Section 4). -/
theorem bethePolyP_monic {L : ℕ} (ε : Fin L → ℝ) : (bethePolyP ε).Monic := by
  rw [bethePolyP_def]
  exact monic_prod_X_sub_C univ (fun j => (ε j : ℂ))

/-- The site parameter polynomial $P(u) = \prod_{j=1}^L (u - \epsilon_j)$ has degree $L$
(Section 4). -/
@[simp]
theorem bethePolyP_natDegree {L : ℕ} (ε : Fin L → ℝ) : (bethePolyP ε).natDegree = L := by
  rw [bethePolyP_def, natDegree_prod_X_sub_C, Finset.card_fin]

theorem eval_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) (u : R) :
    (∑ j ∈ s, f j).eval u = ∑ j ∈ s, (f j).eval u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, eval_add, ih, sum_insert ha]

private theorem derivative_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → R) :
    derivative (∏ j ∈ s, (X - C (v j))) =
      ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (v k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, ih, mul_sum, sum_insert ha, erase_insert ha]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
    rw [erase_insert_of_ne hja.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]

/-- Evaluation of the derivative $Q'(u)$ of $Q(u) = \prod_{j=1}^L (u - v_j)$. -/
theorem eval_derivative_bethePolyQ {L : ℕ} (v : Fin L → ℂ) (u : ℂ) :
    (derivative (bethePolyQ v)).eval u =
      ∑ j : Fin L, ∏ k ∈ univ.erase j, (u - v k) := by
  rw [bethePolyQ_def, derivative_prod_X_sub_C, eval_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eval_prod]

/-- Logarithmic derivative identity $\frac{Q'(u)}{Q(u)} = \sum_{j=1}^L \frac{1}{u - v_j}$ for
$u \notin \{v_1, \dots, v_L\} \subset \mathbb{C}$ (Section 4). -/
theorem bethePolyQ_derivative_div_eval {L : ℕ} (v : Fin L → ℂ) (u : ℂ)
    (hu : ∀ j : Fin L, u ≠ v j) :
    (derivative (bethePolyQ v)).eval u / (bethePolyQ v).eval u =
      ∑ j : Fin L, 1 / (u - v j) := by
  rw [eval_derivative_bethePolyQ, eval_bethePolyQ, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ (fun k => u - v k) (mem_univ j)]
  have hprod : (∏ k ∈ univ.erase j, (u - v k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hu k)
  rw [div_mul_eq_div_div_swap, div_self hprod]

/-- Any homogeneous system of $L$ linear equations in $L + 1$ variables $\{a_0, \dots, a_L\}$ over
a field $K$ admits a non-trivial solution $a \ne 0$ (Section 4). -/
theorem exists_ne_zero_ker_of_fin_succ {K : Type*} [Field K] (L : ℕ)
    (T : (Fin (L + 1) → K) →ₗ[K] (Fin L → K)) :
    ∃ a : Fin (L + 1) → K, a ≠ 0 ∧ T a = 0 := by
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  obtain ⟨a, ha, hane⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨a, hane, LinearMap.mem_ker.mp ha⟩

/-- The polynomial $Q_a(u) = \sum_{k=0}^L a_k u^k \in \mathbb{C}[X]$ determined by coefficient
vector $a \in \mathbb{C}^{L+1}$ (Section 4). -/
noncomputable def polyOfCoeffs {L : ℕ} (a : Fin (L + 1) → ℂ) : ℂ[X] :=
  ∑ k : Fin (L + 1), C (a k) * X ^ (k : ℕ)

theorem polyOfCoeffs_def {L : ℕ} (a : Fin (L + 1) → ℂ) :
    polyOfCoeffs a = ∑ k : Fin (L + 1), C (a k) * X ^ (k : ℕ) := by rfl

/-- The target logarithmic-derivative value $r_j = Q'(\epsilon_j) / Q(\epsilon_j)$ determined by
Eq. (10) from eigenvalues $\{q_j\}$ (Section 4, lines 214–227 of `draft_v3.tex`). -/
noncomputable def betheParamTarget {L : ℕ} (p : ModelParams L) (α : ℂ)
    (q : Fin L → ℂ) (j : Fin L) : ℂ :=
  (α * (p.ε j : ℂ) / ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) +
    (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
      ((p.fPlus j : ℂ) * (p.fMinus j : ℂ) - (p.fPlus k : ℂ) * (p.fMinus k : ℂ)) /
        ((p.ε j : ℂ) - (p.ε k : ℂ)) - q j) /
    ((p.fPlus j : ℂ) * (p.fMinus j : ℂ))

theorem betheParamTarget_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (q : Fin L → ℂ) (j : Fin L) :
    betheParamTarget p α q j =
      (α * (p.ε j : ℂ) / ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) +
        (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
          ((p.fPlus j : ℂ) * (p.fMinus j : ℂ) - (p.fPlus k : ℂ) * (p.fMinus k : ℂ)) /
            ((p.ε j : ℂ) - (p.ε k : ℂ)) - q j) /
        ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) := by rfl

/-- The homogeneous linear system of $L$ equations $Q_a'(\epsilon_j) - r_j Q_a(\epsilon_j) = 0$
for the $L + 1$ polynomial coefficients $a = (a_0, \dots, a_L)$ corresponding to Eq. (10)
(Section 4, lines 219–227 of `draft_v3.tex`). -/
noncomputable def betheLinearSystem {L : ℕ} (p : ModelParams L) (α : ℂ)
    (q : Fin L → ℂ) : (Fin (L + 1) → ℂ) →ₗ[ℂ] (Fin L → ℂ) where
  toFun a j :=
    (derivative (polyOfCoeffs a)).eval (p.ε j : ℂ) -
      betheParamTarget p α q j * (polyOfCoeffs a).eval (p.ε j : ℂ)
  map_add' a b := by
    ext j
    have hpoly : polyOfCoeffs (a + b) = polyOfCoeffs a + polyOfCoeffs b := by
      simp only [polyOfCoeffs, Pi.add_apply, map_add, add_mul, sum_add_distrib]
    rw [hpoly, derivative_add, eval_add, eval_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    ext j
    have hpoly : polyOfCoeffs (c • a) = C c * polyOfCoeffs a := by
      simp only [polyOfCoeffs, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, mul_sum]
    rw [hpoly, derivative_C_mul, eval_mul, eval_mul, eval_C]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The homogeneous linear system associated to Eq. (10) always admits a nonzero complex polynomial
solution $Q \in \mathbb{C}[X]$ of degree at most $L$ satisfying
$Q'(\epsilon_j) = r_j Q(\epsilon_j)$ for all $j = 1, \dots, L$ (Section 4, lines 219–227 of
`draft_v3.tex`). -/
theorem exists_nonzero_poly_betheLinearSystem {L : ℕ} (p : ModelParams L) (α : ℂ)
    (q : Fin L → ℂ) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.natDegree ≤ L ∧
      ∀ j : Fin L, (derivative Q).eval (p.ε j : ℂ) =
        betheParamTarget p α q j * Q.eval (p.ε j : ℂ) := by
  obtain ⟨a, ha_ne, ha_ker⟩ := exists_ne_zero_ker_of_fin_succ L (betheLinearSystem p α q)
  refine ⟨polyOfCoeffs a, ?_, ?_, ?_⟩
  · intro hQ0
    apply ha_ne
    ext k
    have hcoeff : (polyOfCoeffs a).coeff (k : ℕ) = a k := by
      rw [polyOfCoeffs, ← lcoeff_apply (R := ℂ), map_sum, sum_eq_single k]
      · simp [lcoeff_apply]
      · intro m _ hmk
        simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
        have hne : (k : ℕ) ≠ (m : ℕ) := fun h => hmk (Fin.ext h.symm)
        simp [hne]
      · intro hk; exact (hk (mem_univ k)).elim
    rw [hQ0, coeff_zero] at hcoeff
    exact hcoeff.symm
  · rw [polyOfCoeffs]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_X_pow_le (k : ℕ)).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro j
    have hj := congrFun ha_ker j
    exact sub_eq_zero.mp hj

/-- Any complex polynomial $Q \in \mathbb{C}[X]$ of degree $M$ factors completely over $\mathbb{C}$
into $M$ linear factors (Fundamental Theorem of Algebra; supports both $M = L$ and the
infinite-root degree-drop case $M < L$ of Footnote 1 in `draft_v3.tex`). -/
theorem exists_roots_of_complex_poly (Q : ℂ[X]) (M : ℕ) (hdeg : Q.natDegree = M) :
    ∃ v : Fin M → ℂ, Q = C Q.leadingCoeff * ∏ m : Fin M, (X - C (v m)) := by
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = M := (splits_iff_card_roots.mp hsplits).trans hdeg
  obtain ⟨l, hl⟩ := Quotient.exists_rep Q.roots
  have hlen : l.length = M := by
    have hc := congrArg Multiset.card hl
    simpa [hcard] using hc
  let v : Fin M → ℂ := fun m => l[m.val]'(by omega)
  refine ⟨v, ?_⟩
  have hofFn : List.ofFn v = l :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [v]
  have hprod : (Q.roots.map (X - C ·)).prod = ∏ m : Fin M, (X - C (v m)) := by
    rw [← hl]
    change (l.map (X - C ·)).prod = ∏ m : Fin M, (X - C (v m))
    rw [← hofFn, List.map_ofFn, ← Fin.prod_ofFn]
    rfl
  simpa [hprod] using hsplits.eq_prod_roots

/-- Extracting complex Bethe roots $\{v_1, \dots, v_L\} \subset \mathbb{C}$ from a degree-$L$
solution $Q \in \mathbb{C}[X]$ of the Eq. (10) homogeneous linear system with
$Q(\epsilon_j) \ne 0$: the roots of $Q$ satisfy $\epsilon_j \ne v_m$ and realize the exact
parametrization Eq. (10) $\tilde{q}_j = \mathrm{paramEigenvalue}(p, \alpha, v)_j$ (Section 4,
lines 214–227 and Footnote 1 of `draft_v3.tex`). -/
theorem exists_bethe_roots_of_poly {L : ℕ} (p : ModelParams L) (hp : p.WellFormed) (α : ℂ)
    (q : Fin L → ℂ) (Q : ℂ[X]) (hdeg : Q.natDegree = L)
    (hne : ∀ j : Fin L, Q.eval (p.ε j : ℂ) ≠ 0)
    (hsys : ∀ j : Fin L,
      (derivative Q).eval (p.ε j : ℂ) = betheParamTarget p α q j * Q.eval (p.ε j : ℂ)) :
    ∃ v : Fin L → ℂ,
      Q = C Q.leadingCoeff * bethePolyQ v ∧
      (∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) ∧
      (∀ j : Fin L, paramEigenvalue p α v j = q j) := by
  obtain ⟨v, hfac⟩ := exists_roots_of_complex_poly Q L hdeg
  have hfac' : Q = C Q.leadingCoeff * bethePolyQ v := by
    simpa [bethePolyQ_def] using hfac
  have hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m := by
    intro j m hjm
    apply hne j
    rw [hfac', eval_mul, eval_bethePolyQ, prod_eq_zero (mem_univ m) (sub_eq_zero.mpr hjm),
      mul_zero]
  refine ⟨v, hfac', hεv, fun j => ?_⟩
  have hQne : Q.eval (p.ε j : ℂ) ≠ 0 := hne j
  have hlc_ne : Q.leadingCoeff ≠ 0 := by
    intro h0
    apply hQne
    rw [hfac', h0, map_zero, zero_mul, eval_zero]
  have hQv_ne : (bethePolyQ v).eval (p.ε j : ℂ) ≠ 0 := by
    rw [eval_bethePolyQ]
    exact prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hεv j m)
  have hderiv :
      (derivative Q).eval (p.ε j : ℂ) =
        Q.leadingCoeff * (derivative (bethePolyQ v)).eval (p.ε j : ℂ) := by
    conv_lhs => rw [hfac']
    rw [derivative_C_mul, eval_mul, eval_C]
  have heval : Q.eval (p.ε j : ℂ) = Q.leadingCoeff * (bethePolyQ v).eval (p.ε j : ℂ) := by
    conv_lhs => rw [hfac']
    rw [eval_mul, eval_C]
  have hlog :
      ∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m) = betheParamTarget p α q j := by
    rw [← bethePolyQ_derivative_div_eval v (p.ε j : ℂ) (hεv j)]
    have hmul := hsys j
    rw [hderiv, heval] at hmul
    have hmul' : (derivative (bethePolyQ v)).eval (p.ε j : ℂ) =
        betheParamTarget p α q j * (bethePolyQ v).eval (p.ε j : ℂ) := by
      apply mul_left_cancel₀ hlc_ne
      linear_combination hmul
    rw [hmul', mul_div_cancel_right₀ _ hQv_ne]
  have hFne : (p.fPlus j : ℂ) * (p.fMinus j : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (p.fPlus_ne_zero (hp := hp) j))
      (Complex.ofReal_ne_zero.mpr (p.fMinus_ne_zero (hp := hp) j))
  rw [paramEigenvalue_def]
  have hsum_pull :
      ∑ m : Fin L, (p.fPlus j : ℂ) * (p.fMinus j : ℂ) / ((p.ε j : ℂ) - v m) =
        ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => by ring
  rw [hsum_pull, hlog, betheParamTarget_def, mul_div_cancel₀ _ hFne]
  ring

/-! ## Section 4.2: Finite Sum and Double Sum Combinatorial Helpers -/

theorem sum_erase_eq_sum_ite {M : Type*} [AddCommMonoid M] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (k : ι) (h : ι → M) :
    ∑ n ∈ s.erase k, h n = ∑ n ∈ s, if n = k then 0 else h n := by
  by_cases hk : k ∈ s
  · rw [← sum_erase_add _ _ hk]
    simp only [↓reduceIte, add_zero]
    refine sum_congr rfl fun n hn => ?_
    have hnk : n ≠ k := ne_of_mem_erase hn
    simp [hnk]
  · rw [erase_eq_of_notMem hk]
    refine sum_congr rfl fun n hn => ?_
    have hnk : n ≠ k := fun h_eq => hk (h_eq ▸ hn)
    simp [hnk]

theorem sum_erase_symm {M : Type*} [AddCommMonoid M] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ι → M) :
    ∑ k ∈ s, ∑ n ∈ s.erase k, g k n = ∑ k ∈ s, ∑ n ∈ s.erase k, g n k := by
  simp_rw [sum_erase_eq_sum_ite]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
  by_cases h : n = k
  · subst h; simp
  · have h' : k ≠ n := Ne.symm h
    simp [h, h']

theorem sum_erase_eq_half_sum_add {K : Type*} [Field K] [CharZero K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ι → K) :
    ∑ k ∈ s, ∑ n ∈ s.erase k, g k n =
      (1 / 2 : K) * ∑ k ∈ s, ∑ n ∈ s.erase k, (g k n + g n k) := by
  have hsym := sum_erase_symm s g
  have hsplit : ∑ k ∈ s, ∑ n ∈ s.erase k, (g k n + g n k) =
      (∑ k ∈ s, ∑ n ∈ s.erase k, g k n) + ∑ k ∈ s, ∑ n ∈ s.erase k, g n k := by
    simp_rw [sum_add_distrib]
  rw [hsplit, ← hsym]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp
  ring

theorem sq_sum_eq_sum_sq_add_sum_erase {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → R) :
    (∑ k ∈ s, a k) ^ 2 = ∑ k ∈ s, a k ^ 2 + ∑ k ∈ s, ∑ n ∈ s.erase k, a k * a n := by
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← add_sum_erase s _ hk, sq]

theorem sum_univ_erase_eq_add_erase_erase {M : Type*} [AddCommMonoid M] {L : ℕ} {j k : Fin L}
    (hk : k ∈ univ.erase j) (h : Fin L → M) :
    ∑ n ∈ univ.erase k, h n = h j + ∑ n ∈ (univ.erase j).erase k, h n := by
  have hjk : j ≠ k := (ne_of_mem_erase hk).symm
  have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
  rw [← add_sum_erase (univ.erase k) h hj_mem, erase_right_comm]

theorem sum_ones_univ_erase {R : Type*} [Ring R] {L : ℕ} (j : Fin L) :
    ∑ _k ∈ univ.erase j, (1 : R) = (L : R) - 1 := by
  have h1 : (1 : R) + ∑ _k ∈ univ.erase j, (1 : R) = ∑ _k : Fin L, (1 : R) :=
    add_sum_erase univ (fun _ : Fin L => (1 : R)) (mem_univ j)
  have h2 : ∑ _k : Fin L, (1 : R) = (L : R) := by simp
  rw [h2] at h1
  exact eq_sub_of_add_eq' h1

theorem sum_ones_erase_erase {R : Type*} [CommRing R] {L : ℕ} (j : Fin L) :
    ∑ k ∈ univ.erase j, ∑ _n ∈ (univ.erase j).erase k, (1 : R) =
      ((L : R) - 1) ^ 2 - ((L : R) - 1) := by
  have h := sq_sum_eq_sum_sq_add_sum_erase (univ.erase j) (fun _ => (1 : R))
  simp_rw [one_pow, mul_one, sum_ones_univ_erase] at h
  exact (eq_sub_of_add_eq' h.symm)

theorem sum_univ_erase_const_left {R : Type*} [Ring R] {L : ℕ} (f : Fin L → R) :
    ∑ m : Fin L, ∑ _n ∈ univ.erase m, f m = ((L : R) - 1) * ∑ m : Fin L, f m := by
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have h : ∑ _n ∈ univ.erase m, f m = (∑ _n ∈ univ.erase m, (1 : R)) * f m := by
    rw [sum_mul, one_mul]
  rw [h, sum_ones_univ_erase]

/-! ## Section 4.3: Rational Transformation of the Quadratic Eigenvalue Relations -/

/-- Auxiliary rational part $R_k$ of $f_k^+ f_k^- \tilde{q}_k$ in the Bethe root parametrization
(Eq. (10)). -/
noncomputable def betheRatPartR {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (k : Fin L) : ℂ :=
  α * (p.ε k : ℂ) -
    ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m)) +
    (1 / 2 : ℂ) * ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
      ∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ))

theorem betheRatPartR_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (k : Fin L) :
    betheRatPartR p α v k =
      α * (p.ε k : ℂ) -
        ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m)) +
        (1 / 2 : ℂ) * ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          ∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ)) := by rfl

theorem fPlus_mul_fMinus_mul_paramEigenvalue {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ) (k : Fin L) :
    (p.fPlus k : ℂ) * (p.fMinus k : ℂ) * paramEigenvalue p α v k =
      betheRatPartR p α v k -
        (1 / 2 : ℂ) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) *
          ∑ n ∈ univ.erase k,
            ((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ)) := by
  have hFne : (p.fPlus k : ℂ) * (p.fMinus k : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (p.fPlus_ne_zero (hp := hp) k))
      (Complex.ofReal_ne_zero.mpr (p.fMinus_ne_zero (hp := hp) k))
  have hFsq : ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) ^ 2 = (p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2 := by
    exact_mod_cast p.fPlus_mul_fMinus_sq (hp := hp) k
  rw [paramEigenvalue_def, betheRatPartR]
  have hsum1 :
      (p.fPlus k : ℂ) * (p.fMinus k : ℂ) *
          (∑ m : Fin L, (p.fPlus k : ℂ) * (p.fMinus k : ℂ) / ((p.ε k : ℂ) - v m)) =
        ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * ∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m) := by
    rw [← hFsq, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => by ring
  have hsum2 :
      (p.fPlus k : ℂ) * (p.fMinus k : ℂ) *
          ∑ n ∈ univ.erase k,
            ((p.fPlus k : ℂ) * (p.fMinus k : ℂ) - (p.fPlus n : ℂ) * (p.fMinus n : ℂ)) /
              ((p.ε k : ℂ) - (p.ε n : ℂ)) =
        ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ))) -
          (p.fPlus k : ℂ) * (p.fMinus k : ℂ) *
            ∑ n ∈ univ.erase k,
              ((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ)) := by
    rw [← hFsq, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => by ring
  have hdiv :
      (p.fPlus k : ℂ) * (p.fMinus k : ℂ) *
          (α * (p.ε k : ℂ) / ((p.fPlus k : ℂ) * (p.fMinus k : ℂ))) = α * (p.ε k : ℂ) :=
    mul_div_cancel₀ _ hFne
  linear_combination hdiv - hsum1 + (1 / 2 : ℂ) * hsum2

private theorem sum_irrational_cross_identity {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (j : Fin L) :
    (∑ k ∈ univ.erase j,
        ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ)) *
          ∑ n ∈ univ.erase k,
            ((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ))) -
      (1 / 2 : ℂ) *
        (∑ k ∈ univ.erase j,
          ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2 =
    -∑ k ∈ univ.erase j,
      (((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) +
        (1 / 2 : ℂ) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) ^ 2) /
        ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 := by
  have hsplit :
      (∑ k ∈ univ.erase j,
          ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ)) *
            ∑ n ∈ univ.erase k,
              ((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ))) =
        (∑ k ∈ univ.erase j,
          ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ)) *
            (((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) / ((p.ε k : ℂ) - (p.ε j : ℂ)))) +
        ∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
          (((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            (((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_univ_erase_eq_add_erase_erase hk, mul_add, mul_sum]
  have hoff :
      ∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
          (((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            (((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε k : ℂ) - (p.ε n : ℂ))) =
        (1 / 2 : ℂ) * ∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
          (((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            (((p.fPlus n : ℂ) * (p.fMinus n : ℂ)) / ((p.ε j : ℂ) - (p.ε n : ℂ))) := by
    rw [sum_erase_eq_half_sum_add (univ.erase j)]
    congr 1
    refine sum_congr rfl fun k hk => sum_congr rfl fun n hn => ?_
    have hkn : (p.ε k : ℂ) - (p.ε n : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hn).symm))
    have hnk : (p.ε n : ℂ) - (p.ε k : ℂ) = -((p.ε k : ℂ) - (p.ε n : ℂ)) := by ring
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    have hjn : (p.ε j : ℂ) - (p.ε n : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne
        (hp.ε_injective.ne (ne_of_mem_erase (mem_of_mem_erase hn)).symm))
    rw [hnk]
    field_simp
    ring
  have hsq := sq_sum_eq_sum_sq_add_sum_erase (univ.erase j)
    (fun k => ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ)))
  have hdiag :
      (∑ k ∈ univ.erase j,
        ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ)) *
          (((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) / ((p.ε k : ℂ) - (p.ε j : ℂ)))) -
      (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
        (((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) / ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2 =
      -∑ k ∈ univ.erase j,
        (((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) +
           (1 / 2 : ℂ) * ((p.fPlus k : ℂ) * (p.fMinus k : ℂ)) ^ 2) /
          ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    have hkj : (p.ε k : ℂ) - (p.ε j : ℂ) = -((p.ε j : ℂ) - (p.ε k : ℂ)) := by ring
    rw [hkj]
    field_simp
    ring
  linear_combination hsplit + hoff - (1 / 2 : ℂ) * hsq + hdiag

private theorem eliminate_irrational_in_quadraticRelation {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (α : ℂ) (v : Fin L → ℂ) (j : Fin L) :
    ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
        ((paramEigenvalue p α v j) ^ 2 -
          quadraticRelationRHS p (paramEigenvalue p α v) j) =
      (betheRatPartR p α v j) ^ 2 -
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          (∑ k ∈ univ.erase j, betheRatPartR p α v k / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
        (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
        (p.γ : ℂ) ^ 2 * ((p.ε j : ℂ) - (p.β : ℂ)) -
        (p.«λ» : ℂ) ^ 2 * ((p.ε j : ℂ) + (p.β : ℂ)) -
        (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          ∑ k ∈ univ.erase j,
            (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
              2 * ((p.ε j : ℂ) * (p.ε k : ℂ) - (p.β : ℂ) ^ 2)) /
              ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 := by
  set F : Fin L → ℂ := fun k => (p.fPlus k : ℂ) * (p.fMinus k : ℂ)
  set q := paramEigenvalue p α v
  set R := betheRatPartR p α v
  set C : Fin L → ℂ := fun k => ∑ n ∈ univ.erase k, F n / ((p.ε k : ℂ) - (p.ε n : ℂ))
  have hFsq : ∀ k, F k ^ 2 = (p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2 := fun k => by
    have h := congrArg Complex.ofReal (p.fPlus_mul_fMinus_sq (hp := hp) k)
    simpa [F] using h
  have hFq : ∀ k, F k * q k = R k - (1 / 2 : ℂ) * F k * C k :=
    fun k => fPlus_mul_fMinus_mul_paramEigenvalue p hp α v k
  have hq_sq : ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * q j ^ 2 =
      R j ^ 2 - R j * F j * C j +
        (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * C j ^ 2 := by
    calc ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * q j ^ 2
        = F j ^ 2 * q j ^ 2 := by rw [← hFsq j]
      _ = (F j * q j) ^ 2 := by ring
      _ = (R j - (1 / 2 : ℂ) * F j * C j) ^ 2 := by rw [hFq j]
      _ = R j ^ 2 - R j * F j * C j + (1 / 4 : ℂ) * F j ^ 2 * C j ^ 2 := by ring
      _ = R j ^ 2 - R j * F j * C j +
            (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * C j ^ 2 := by rw [hFsq j]
  have h_gam_lam :
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          ((1 / 4 : ℂ) + (p.γ : ℂ) ^ 2 / (p.fPlus j : ℂ) ^ 2 +
            (p.«λ» : ℂ) ^ 2 / (p.fMinus j : ℂ) ^ 2) =
        (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
          (p.γ : ℂ) ^ 2 * ((p.ε j : ℂ) - (p.β : ℂ)) +
          (p.«λ» : ℂ) ^ 2 * ((p.ε j : ℂ) + (p.β : ℂ)) := by
    have hfp : (p.fPlus j : ℂ) ^ 2 = (p.ε j : ℂ) + (p.β : ℂ) := by
      exact_mod_cast p.fPlus_sq (hp := hp) j
    have hfm : (p.fMinus j : ℂ) ^ 2 = (p.ε j : ℂ) - (p.β : ℂ) := by
      exact_mod_cast p.fMinus_sq (hp := hp) j
    have hfp_ne : (p.ε j : ℂ) + (p.β : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hp.add_pos j)
    have hfm_ne : (p.ε j : ℂ) - (p.β : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hp.sub_pos j)
    rw [hfp, hfm]
    field_simp
    ring
  have hdiff_sum :
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          (∑ k ∈ univ.erase j, F k * ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ)))) =
        R j * F j * C j - (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * C j ^ 2 -
          ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (∑ k ∈ univ.erase j, R k / ((p.ε j : ℂ) - (p.ε k : ℂ))) +
          (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            ∑ k ∈ univ.erase j, (F k / ((p.ε j : ℂ) - (p.ε k : ℂ))) * C k := by
    have h1 : ∑ k ∈ univ.erase j, F k * ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
        q j * C j - (∑ k ∈ univ.erase j, R k / ((p.ε j : ℂ) - (p.ε k : ℂ))) +
          (1 / 2 : ℂ) * ∑ k ∈ univ.erase j, (F k / ((p.ε j : ℂ) - (p.ε k : ℂ))) * C k := by
      have h2 : ∑ k ∈ univ.erase j, F k * ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
          ∑ k ∈ univ.erase j,
            (q j * (F k / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
              (F k * q k) / ((p.ε j : ℂ) - (p.ε k : ℂ))) := by
        refine sum_congr rfl fun k _ => by ring
      rw [h2, sum_sub_distrib, ← mul_sum]
      simp_rw [hFq]
      have h3 :
          ∑ k ∈ univ.erase j, (R k - (1 / 2 : ℂ) * F k * C k) / ((p.ε j : ℂ) - (p.ε k : ℂ)) =
            (∑ k ∈ univ.erase j, R k / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
              (1 / 2 : ℂ) * ∑ k ∈ univ.erase j, (F k / ((p.ε j : ℂ) - (p.ε k : ℂ))) * C k := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => by ring
      rw [h3]
      ring
    have hqj : ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (q j * C j) =
        R j * F j * C j - (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * C j ^ 2 := by
      calc ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (q j * C j)
          = F j ^ 2 * (q j * C j) := by rw [← hFsq j]
        _ = F j * (F j * q j) * C j := by ring
        _ = F j * (R j - (1 / 2 : ℂ) * F j * C j) * C j := by rw [hFq j]
        _ = R j * F j * C j - (1 / 2 : ℂ) * F j ^ 2 * C j ^ 2 := by ring
        _ = R j * F j * C j -
              (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * C j ^ 2 := by rw [hFsq j]
    rw [h1]
    linear_combination hqj
  have hcross := sum_irrational_cross_identity p hp j
  have hcombine_sq :
      (∑ k ∈ univ.erase j, (F j * F k + (1 / 2 : ℂ) * F k ^ 2) /
          ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2) +
        (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
          (((p.fPlus j : ℂ) * (p.fMinus k : ℂ) - (p.fMinus j : ℂ) * (p.fPlus k : ℂ)) /
            ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2 =
      (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
        (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
          2 * ((p.ε j : ℂ) * (p.ε k : ℂ) - (p.β : ℂ) ^ 2)) /
          ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hnum :
        2 * (F j * F k) + F k ^ 2 +
            ((p.fPlus j : ℂ) * (p.fMinus k : ℂ) - (p.fMinus j : ℂ) * (p.fPlus k : ℂ)) ^ 2 =
          ((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
            2 * ((p.ε j : ℂ) * (p.ε k : ℂ) - (p.β : ℂ) ^ 2) := by
      have h1 :
          2 * (F j * F k) +
              ((p.fPlus j : ℂ) * (p.fMinus k : ℂ) - (p.fMinus j : ℂ) * (p.fPlus k : ℂ)) ^ 2 =
            (p.fPlus j : ℂ) ^ 2 * (p.fMinus k : ℂ) ^ 2 +
              (p.fMinus j : ℂ) ^ 2 * (p.fPlus k : ℂ) ^ 2 := by
        dsimp [F]; ring
      rw [hFsq k]
      have h2 : (p.fPlus j : ℂ) ^ 2 = (p.ε j : ℂ) + (p.β : ℂ) := by
        exact_mod_cast p.fPlus_sq (hp := hp) j
      have h3 : (p.fMinus j : ℂ) ^ 2 = (p.ε j : ℂ) - (p.β : ℂ) := by
        exact_mod_cast p.fMinus_sq (hp := hp) j
      have h4 : (p.fPlus k : ℂ) ^ 2 = (p.ε k : ℂ) + (p.β : ℂ) := by
        exact_mod_cast p.fPlus_sq (hp := hp) k
      have h5 : (p.fMinus k : ℂ) ^ 2 = (p.ε k : ℂ) - (p.β : ℂ) := by
        exact_mod_cast p.fMinus_sq (hp := hp) k
      rw [h2, h3, h4, h5] at h1
      linear_combination h1
    rw [div_pow, ← hnum]
    ring
  rw [quadraticRelationRHS_def]
  linear_combination hq_sq - h_gam_lam + hdiff_sum +
    (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * hcross -
    (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * hcombine_sq

private theorem sum_epsilon_rational_reduction {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (j : Fin L) :
    (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
        (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2 -
      (1 / 2 : ℂ) *
        (∑ k ∈ univ.erase j,
          (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            ∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ))) -
      (1 / 4 : ℂ) *
        ∑ k ∈ univ.erase j,
          (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
            2 * ((p.ε j : ℂ) * (p.ε k : ℂ) - (p.β : ℂ) ^ 2)) /
            ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 =
      (1 / 4 : ℂ) * ((L : ℂ) - 1) ^ 2 := by
  have hsplit :
      (∑ k ∈ univ.erase j,
        (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
          ∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ))) =
      (∑ k ∈ univ.erase j,
        (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
          (1 / ((p.ε k : ℂ) - (p.ε j : ℂ)))) +
        ∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
          (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            (1 / ((p.ε k : ℂ) - (p.ε n : ℂ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_univ_erase_eq_add_erase_erase hk, mul_add, mul_sum]
  have hsq := sq_sum_eq_sum_sq_add_sum_erase (univ.erase j)
    (fun k => (1 : ℂ) / ((p.ε j : ℂ) - (p.ε k : ℂ)))
  have hdiag :
      (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          (∑ k ∈ univ.erase j, (1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2) -
        (1 / 2 : ℂ) *
          (∑ k ∈ univ.erase j,
             (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
               (1 / ((p.ε k : ℂ) - (p.ε j : ℂ)))) -
        (1 / 4 : ℂ) *
          ∑ k ∈ univ.erase j,
            (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) +
              2 * ((p.ε j : ℂ) * (p.ε k : ℂ) - (p.β : ℂ) ^ 2)) /
              ((p.ε j : ℂ) - (p.ε k : ℂ)) ^ 2 =
      (1 / 4 : ℂ) * ((L : ℂ) - 1) := by
    rw [← sum_ones_univ_erase (R := ℂ) j, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    have hkj : (p.ε k : ℂ) - (p.ε j : ℂ) = -((p.ε j : ℂ) - (p.ε k : ℂ)) := by ring
    rw [hkj]
    field_simp
    ring
  have hoff :
      (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          (∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
            (1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) * (1 / ((p.ε j : ℂ) - (p.ε n : ℂ)))) -
        (1 / 2 : ℂ) *
          ∑ k ∈ univ.erase j, ∑ n ∈ (univ.erase j).erase k,
            (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
              (1 / ((p.ε k : ℂ) - (p.ε n : ℂ))) =
      (1 / 4 : ℂ) * (((L : ℂ) - 1) ^ 2 - ((L : ℂ) - 1)) := by
    rw [sum_erase_eq_half_sum_add (univ.erase j)
      (fun k n => (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
        (1 / ((p.ε k : ℂ) - (p.ε n : ℂ))))]
    rw [← sum_ones_erase_erase (R := ℂ) j, ← mul_assoc (1 / 2 : ℂ) (1 / 2 : ℂ), mul_sum, mul_sum,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hkn : (p.ε k : ℂ) - (p.ε n : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hn).symm))
    have hnk : (p.ε n : ℂ) - (p.ε k : ℂ) = -((p.ε k : ℂ) - (p.ε n : ℂ)) := by ring
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    have hjn : (p.ε j : ℂ) - (p.ε n : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne
        (hp.ε_injective.ne (ne_of_mem_erase (mem_of_mem_erase hn)).symm))
    rw [hnk]
    field_simp
    ring
  rw [hsq, mul_add]
  linear_combination hdiag + hoff - (1 / 2 : ℂ) * hsplit

private theorem sum_bethe_mixed_reduction {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (v : Fin L → ℂ) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) (j : Fin L) :
    (∑ k ∈ univ.erase j,
        (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
          ∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m)) -
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) *
        (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
    -(L : ℂ) * ((L : ℂ) - 1) +
      (∑ k : Fin L, ∑ m : Fin L,
        (v m ^ 2 - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * ((p.ε k : ℂ) - v m))) -
      ∑ m : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) ^ 2 := by
  have h1 :
      (∑ k ∈ univ.erase j,
          (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
            ∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m)) -
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) *
          (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
      ∑ k ∈ univ.erase j, ∑ m : Fin L,
        (-1 + (v m ^ 2 - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * ((p.ε k : ℂ) - v m))) := by
    have h_second :
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) *
            (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
          ∑ k ∈ univ.erase j,
            (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
              ∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [h_second, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    have hjm : (p.ε j : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv j m)
    have hkm : (p.ε k : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv k m)
    field_simp
    ring
  rw [h1]
  have h2 :
      ∑ k ∈ univ.erase j, ∑ m : Fin L,
          (-1 + (v m ^ 2 - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * ((p.ε k : ℂ) - v m))) =
        -(L : ℂ) * ((L : ℂ) - 1) +
          ∑ k ∈ univ.erase j, ∑ m : Fin L,
            (v m ^ 2 - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * ((p.ε k : ℂ) - v m)) := by
    simp_rw [sum_add_distrib]
    congr 1
    have h_inner : ∑ _m : Fin L, (-1 : ℂ) = -(L : ℂ) := by simp
    have h_outer :
        ∑ _k ∈ univ.erase j, -(L : ℂ) = (∑ _k ∈ univ.erase j, (1 : ℂ)) * (-(L : ℂ)) := by
      rw [sum_mul, one_mul]
    rw [h_inner, h_outer, sum_ones_univ_erase]
    ring
  rw [h2]
  have h3 := add_sum_erase univ
    (fun k : Fin L => ∑ m : Fin L,
      (v m ^ 2 - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * ((p.ε k : ℂ) - v m)))
    (mem_univ j)
  simp_rw [← sq] at h3
  linear_combination h3

private theorem sum_bethe_roots_reduction {L : ℕ} (p : ModelParams L)
    (v : Fin L → ℂ) (hv : Function.Injective v)
    (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) (j : Fin L) :
    ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) ^ 2 -
      (∑ m : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) ^ 2) =
    (L : ℂ) ^ 2 + 2 * (L : ℂ) * (∑ m : Fin L, v m / ((p.ε j : ℂ) - v m)) +
      2 * ∑ m : Fin L, ∑ n ∈ univ.erase m,
        (v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)) := by
  have hsq := sq_sum_eq_sum_sq_add_sum_erase univ (fun m : Fin L => 1 / ((p.ε j : ℂ) - v m))
  have hdiag :
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, (1 / ((p.ε j : ℂ) - v m)) ^ 2) -
        (∑ m : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) ^ 2) =
      (L : ℂ) + 2 * ∑ m : Fin L, v m / ((p.ε j : ℂ) - v m) := by
    have h1 :
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, (1 / ((p.ε j : ℂ) - v m)) ^ 2) -
          (∑ m : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) ^ 2) =
        ∑ m : Fin L, (1 + 2 * (v m / ((p.ε j : ℂ) - v m))) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun m _ => ?_
      have hjm : (p.ε j : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv j m)
      field_simp
      ring
    rw [h1, sum_add_distrib, ← mul_sum]
    simp
  have hoff :
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
        (∑ m : Fin L, ∑ n ∈ univ.erase m,
          (1 / ((p.ε j : ℂ) - v m)) * (1 / ((p.ε j : ℂ) - v n))) =
      ((L : ℂ) ^ 2 - (L : ℂ)) +
        2 * ((L : ℂ) - 1) * (∑ m : Fin L, v m / ((p.ε j : ℂ) - v m)) +
        2 * ∑ m : Fin L, ∑ n ∈ univ.erase m,
          (v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)) := by
    have hsym := sum_erase_eq_half_sum_add (univ : Finset (Fin L))
      (fun m n => (v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)))
    have hpoint :
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (∑ m : Fin L, ∑ n ∈ univ.erase m,
              (1 / ((p.ε j : ℂ) - v m)) * (1 / ((p.ε j : ℂ) - v n))) -
          2 * ∑ m : Fin L, ∑ n ∈ univ.erase m,
            (v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)) =
        ∑ m : Fin L, ∑ n ∈ univ.erase m,
          (1 + v m / ((p.ε j : ℂ) - v m) + v n / ((p.ε j : ℂ) - v n)) := by
      have h2 :
          2 * ∑ m : Fin L, ∑ n ∈ univ.erase m,
              (v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)) =
            ∑ m : Fin L, ∑ n ∈ univ.erase m,
              ((v m * v n - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v m) * (v m - v n)) +
                (v n * v m - (p.β : ℂ) ^ 2) / (((p.ε j : ℂ) - v n) * (v n - v m))) := by
        rw [hsym]
        ring
      rw [h2, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hmn : v m - v n ≠ 0 := sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hn).symm)
      have hnm : v n - v m = -(v m - v n) := by ring
      have hjm : (p.ε j : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv j m)
      have hjn : (p.ε j : ℂ) - v n ≠ 0 := sub_ne_zero.mpr (hεv j n)
      rw [hnm]
      field_simp
      ring
    have hsum_split :
        ∑ m : Fin L, ∑ n ∈ univ.erase m,
            (1 + v m / ((p.ε j : ℂ) - v m) + v n / ((p.ε j : ℂ) - v n)) =
          ((L : ℂ) ^ 2 - (L : ℂ)) +
            2 * ((L : ℂ) - 1) * ∑ m : Fin L, v m / ((p.ε j : ℂ) - v m) := by
      simp_rw [sum_add_distrib]
      have h_ones : ∑ m : Fin L, ∑ _n ∈ univ.erase m, (1 : ℂ) = (L : ℂ) ^ 2 - (L : ℂ) := by
        have h := sum_univ_erase_const_left (fun _ : Fin L => (1 : ℂ))
        have h1 : ∑ _m : Fin L, (1 : ℂ) = (L : ℂ) := by simp
        rw [h1] at h
        linear_combination h
      have h_left := sum_univ_erase_const_left (fun m : Fin L => v m / ((p.ε j : ℂ) - v m))
      have h_right :
          ∑ m : Fin L, ∑ n ∈ univ.erase m, v n / ((p.ε j : ℂ) - v n) =
            ((L : ℂ) - 1) * ∑ m : Fin L, v m / ((p.ε j : ℂ) - v m) := by
        rw [sum_erase_symm univ (fun _ n => v n / ((p.ε j : ℂ) - v n)), h_left]
      linear_combination h_ones + h_left + h_right
    linear_combination hpoint + hsum_split
  rw [hsq, mul_add]
  linear_combination hdiag + hoff

/-- Inserting the complex Bethe root parametrization (Eq. (10)) into the quadratic eigenvalue
relations (Eq. (9)) transforms $(\epsilon_j^2 - \beta^2)(\tilde{q}_j^2 - \mathrm{RHS}_j)$ into the
rational function $S(\epsilon_j)$ (Section 4). -/
theorem mul_sq_paramEigenvalue_sub_quadraticRelationRHS {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (plus : Bool) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) (j : Fin L) :
    ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
        ((paramEigenvalue p (alphaParam L plus : ℂ) v j) ^ 2 -
          quadraticRelationRHS p (paramEigenvalue p (alphaParam L plus : ℂ) v) j) =
      betheRatS p (alphaParam L plus : ℂ) v (p.ε j : ℂ) := by
  set α : ℂ := (alphaParam L plus : ℂ)
  rw [eliminate_irrational_in_quadraticRelation p hp α v j]
  have hα : (α - ((L : ℂ) + 1) / 2) ^ 2 = 1 / 4 := by
    have h := congrArg Complex.ofReal (alphaParam_sub_half_sq L plus)
    simpa [α] using h
  have hα_lin :
      α * (p.ε j : ℂ) * (∑ k ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
        α * (∑ k ∈ univ.erase j, (p.ε k : ℂ) / ((p.ε j : ℂ) - (p.ε k : ℂ))) =
      α * ((L : ℂ) - 1) := by
    rw [← sum_ones_univ_erase (R := ℂ) j, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hjk : (p.ε j : ℂ) - (p.ε k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp.ε_injective.ne (ne_of_mem_erase hk).symm))
    field_simp
  have hα_v :
      ∑ m : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v m) =
        (L : ℂ) + ∑ m : Fin L, v m / ((p.ε j : ℂ) - v m) := by
    have h1 : ∑ m : Fin L, (p.ε j : ℂ) / ((p.ε j : ℂ) - v m) =
        ∑ m : Fin L, (1 + v m / ((p.ε j : ℂ) - v m)) := by
      refine sum_congr rfl fun m _ => ?_
      have hjm : (p.ε j : ℂ) - v m ≠ 0 := sub_ne_zero.mpr (hεv j m)
      field_simp
      ring
    rw [h1, sum_add_distrib]
    simp
  have hR_sum :
      ∑ k ∈ univ.erase j, betheRatPartR p α v k / ((p.ε j : ℂ) - (p.ε k : ℂ)) =
        α * (∑ k ∈ univ.erase j, (p.ε k : ℂ) / ((p.ε j : ℂ) - (p.ε k : ℂ))) -
          (∑ k ∈ univ.erase j,
            (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
              ∑ m : Fin L, 1 / ((p.ε k : ℂ) - v m)) +
          (1 / 2 : ℂ) *
            ∑ k ∈ univ.erase j,
              (((p.ε k : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - (p.ε k : ℂ))) *
                ∑ n ∈ univ.erase k, 1 / ((p.ε k : ℂ) - (p.ε n : ℂ)) := by
    simp only [betheRatPartR]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hR_j :
      ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          ((p.ε j : ℂ) * ∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) =
        ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
          ((L : ℂ) + ∑ m : Fin L, v m / ((p.ε j : ℂ) - v m)) := by
    congr 1
    rw [← hα_v, mul_sum]
    refine sum_congr rfl fun m _ => by ring
  have h_eps := sum_epsilon_rational_reduction p hp j
  have h_mix := sum_bethe_mixed_reduction p hp v hεv j
  have h_roots := sum_bethe_roots_reduction p v hv hεv j
  rw [hR_sum, betheRatPartR, betheRatS_def]
  have hkey :
      (α * (p.ε j : ℂ) -
          ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) +
          (1 / 2 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            ∑ n ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε n : ℂ))) ^ 2 =
        α ^ 2 * (p.β : ℂ) ^ 2 + α ^ 2 * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) -
          2 * α * (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            ((p.ε j : ℂ) * ∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m))) +
          ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (α * (p.ε j : ℂ) * ∑ n ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε n : ℂ))) +
          ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
            (((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) ^ 2 -
              ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) * (∑ m : Fin L, 1 / ((p.ε j : ℂ) - v m)) *
                (∑ n ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε n : ℂ))) +
              (1 / 4 : ℂ) * ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
                (∑ n ∈ univ.erase j, 1 / ((p.ε j : ℂ) - (p.ε n : ℂ))) ^ 2) := by ring
  rw [hkey, hR_j]
  have h_const_zero :
      α ^ 2 - 2 * α * (L : ℂ) + α * ((L : ℂ) - 1) - 1 / 4 +
          (1 / 4 : ℂ) * ((L : ℂ) - 1) ^ 2 - (L : ℂ) * ((L : ℂ) - 1) + (L : ℂ) ^ 2 = 0 := by
    linear_combination hα
  linear_combination ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) *
    (h_const_zero + hα_lin + h_eps + h_mix + h_roots)

/-- Under the complex Bethe root parametrization (Eq. (10)), the quadratic eigenvalue relations
(Eq. (9)) hold if and only if $S(\epsilon_j) = 0$ for all $j = 1, \dots, L$ (Section 4). -/
theorem quadraticEigenvalueRelation_paramEigenvalue_iff {L : ℕ} (p : ModelParams L)
    (hp : p.WellFormed) (plus : Bool) (v : Fin L → ℂ)
    (hv : Function.Injective v) (hεv : ∀ j m : Fin L, (p.ε j : ℂ) ≠ v m) :
    QuadraticEigenvalueRelation p (paramEigenvalue p (alphaParam L plus : ℂ) v) ↔
      ∀ j : Fin L, betheRatS p (alphaParam L plus : ℂ) v (p.ε j : ℂ) = 0 := by
  rw [quadraticEigenvalueRelation_iff]
  refine forall_congr' fun j => ?_
  have hne : (p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < (p.ε j - p.β) * (p.ε j + p.β) :=
      mul_pos (hp.sub_pos j) (hp.add_pos j)
    have hreal : p.ε j ^ 2 - p.β ^ 2 ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast hreal
  rw [← mul_sq_paramEigenvalue_sub_quadraticRelationRHS p hp plus v hv hεv j,
    mul_eq_zero, or_iff_right hne, sub_eq_zero]

end Papers.arxiv_2303_17837
