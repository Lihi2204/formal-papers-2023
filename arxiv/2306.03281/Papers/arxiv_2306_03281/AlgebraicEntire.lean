module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Papers.arxiv_2306_03281.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Complex.Liouville

/-!
# Characterization of Algebraic and Transcendental Entire Functions (`arXiv:2306.03281v1`)

This module proves that an entire function $f : \mathbb{C}^m \to \mathbb{C}$ is algebraic (i.e.,
satisfies a nontrivial polynomial relation $P(z_1,\dots,z_m,f(z)) = 0$ on $\mathbb{C}^m$) if and
only if $f$ is a multivariate polynomial function, derives characterizations and infinite-support
criteria for `Papers.arxiv_2306_03281.IsTranscendentalEntire` as well as bridges to
`Complex.IsTranscendentalEntire` and `Complex.IsTranscendentalEntireOn`, and notes as a
mathematical remark that no function on $\mathbb{C}^0$ is transcendental entire
(`Papers.arxiv_2306_03281.not_isTranscendentalEntire_finZero`).

## Main declarations

* `Papers.arxiv_2306_03281.differentiable_mvPolynomial_eval`: every multivariate polynomial
  evaluation map on $\mathbb{C}^m$ is entire.
* `Papers.arxiv_2306_03281.isAlgebraicEntire_iff_exists_mvPolynomial_eval`: an entire function
  on $\mathbb{C}^m$ is algebraic entire if and only if it is a multivariate polynomial function.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial`:
  characterization of transcendental entire functions on $\mathbb{C}^m$ as entire non-polynomial
  functions.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_finOne_iff`: univariate specialization on
  $\mathbb{C}^1$ in terms of `Complex.IsTranscendentalEntire`.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_iff_complexIsTranscendentalEntireOn`:
  equivalence between `Papers.arxiv_2306_03281.IsTranscendentalEntire` and
  `Complex.IsTranscendentalEntireOn`.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_of_infinite_holomorphicTaylorCoeff`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_of_hasSum_infinite_support`: transcendence
  criteria for entire functions and power series with infinitely many nonzero Taylor coefficients.
* `Papers.arxiv_2306_03281.not_isTranscendentalEntire_finZero`: mathematical remark that no map
  `(Fin 0 → ℂ) → ℂ` is transcendental entire.

## Source correspondence

In `main.tex`:

* Line 165 (remark that an entire function in several variables is algebraic if and only if it is
  a polynomial function):
  `Papers.arxiv_2306_03281.isAlgebraicEntire_iff_exists_mvPolynomial_eval`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_03281

open Asymptotics Bornology Filter
open scoped Polynomial

/-- Every multivariate polynomial evaluation map `z ↦ MvPolynomial.eval z q` on `Fin m → ℂ`
is complex differentiable everywhere. -/
theorem differentiable_mvPolynomial_eval {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    Differentiable ℂ (fun z : Fin m → ℂ ↦ MvPolynomial.eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using differentiable_const a
  | add p q hp hq =>
    simpa only [MvPolynomial.eval_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.fun_mul (differentiable_apply i)

private lemma satisfiesAlgebraicRelationOn_mvPolynomial_eval {m : ℕ}
    (q : MvPolynomial (Fin m) ℂ) :
    SatisfiesAlgebraicRelationOn Set.univ (fun z ↦ MvPolynomial.eval z q) := by
  let P : MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.X (Fin.last m) - MvPolynomial.rename Fin.castSucc q
  have hP0 : P ≠ 0 := by
    intro h0
    have hev0 : MvPolynomial.eval (Fin.snoc 0 0) P = 0 := by rw [h0, map_zero]
    have hev1 : MvPolynomial.eval (Fin.snoc 0 1) P = 0 := by rw [h0, map_zero]
    have hcomp0 (y : ℂ) : Fin.snoc (0 : Fin m → ℂ) y ∘ Fin.castSucc = 0 := by
      ext i
      simp [Fin.snoc_castSucc]
    have hcalc0 : MvPolynomial.eval (Fin.snoc 0 0) P = -MvPolynomial.eval 0 q := by
      simp [P, MvPolynomial.eval_rename, hcomp0, Fin.snoc_last]
    have hcalc1 : MvPolynomial.eval (Fin.snoc 0 1) P = 1 - MvPolynomial.eval 0 q := by
      simp [P, MvPolynomial.eval_rename, hcomp0, Fin.snoc_last]
    rw [hcalc0, neg_eq_zero] at hev0
    rw [hcalc1, hev0, sub_zero] at hev1
    exact one_ne_zero hev1
  refine satisfiesAlgebraicRelationOn_iff.mpr ⟨P, hP0, fun z _ ↦ ?_⟩
  have hcomp : Fin.snoc z (MvPolynomial.eval z q) ∘ Fin.castSucc = z := by
    ext i
    simp [Fin.snoc_castSucc]
  simp only [P, map_sub, MvPolynomial.eval_X, Fin.snoc_last, MvPolynomial.eval_rename, hcomp,
    sub_self]

private lemma exists_polynomial_eval_of_sum_eval_mul_pow_eq_zero {d M : ℕ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {q : ℕ → ℂ[X]} (hqd : q d ≠ 0)
    (hqdeg : ∀ j ≤ d, (q j).natDegree ≤ M)
    (hvan : ∀ t : ℂ, ∑ j ∈ Finset.range (d + 1), (q j).eval t * g t ^ j = 0) :
    ∃ r : ℂ[X], r.natDegree ≤ M ∧ g = r.eval := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have hq0_van : ∀ t : ℂ, (q 0).eval t = 0 := fun t ↦ by simpa using hvan t
    exact hqd (Polynomial.funext fun t ↦ by simp [hq0_van t])
  have h_one_bigO_qd : (fun _ : ℂ ↦ (1 : ℂ)) =O[cobounded ℂ] (q d).eval := by
    have hlead : (q d).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqd
    have h1 : (fun _ : ℂ ↦ (1 : ℂ)) =O[cobounded ℂ] (fun t : ℂ ↦ t ^ (q d).natDegree) := by
      simpa using isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le (q d).natDegree)
    have h2 : (fun t : ℂ ↦ t ^ (q d).natDegree) =O[cobounded ℂ]
        (fun t : ℂ ↦ (q d).leadingCoeff * t ^ (q d).natDegree) :=
      isBigO_self_const_mul hlead _ _
    exact (h1.trans h2).trans (q d).isEquivalent_cobounded_leading_monomial.isBigO_symm
  obtain ⟨C, hCpos, hC⟩ := h_one_bigO_qd.exists_pos
  rw [isBigOWith_iff] at hC
  have hsum_bigO : (fun t : ℂ ↦ ∑ j ∈ Finset.range d, ‖(q j).eval t‖) =O[cobounded ℂ]
      (fun t : ℂ ↦ t ^ M) := by
    refine IsBigO.fun_sum fun j hj ↦ ?_
    have hqj_le : (q j).natDegree ≤ M := hqdeg j (Finset.mem_range.mp hj).le
    exact ((q j).isBigO_cobounded_pow_natDegree.norm_left).trans
      (isBigO_pow_pow_cobounded_of_le (R := ℂ) hqj_le)
  obtain ⟨C₁, hC₁pos, hC₁⟩ := (hsum_bigO.const_mul_left C).exists_pos
  rw [isBigOWith_iff] at hC₁
  have hg_bigO : g =O[cobounded ℂ] (fun t : ℂ ↦ t ^ M) := by
    refine IsBigO.of_bound (max 1 C₁) ?_
    filter_upwards [hC, hC₁, eventually_cobounded_le_norm (1 : ℝ)] with t htC htC₁ ht1
    have hqd_lower : 1 ≤ C * ‖(q d).eval t‖ := by simpa using htC
    have htM : 1 ≤ ‖t ^ M‖ := by
      rw [norm_pow]
      exact one_le_pow₀ ht1
    by_cases hgt : ‖g t‖ ≤ 1
    · calc
        ‖g t‖ ≤ 1 := hgt
        _ ≤ ‖t ^ M‖ := htM
        _ ≤ max 1 C₁ * ‖t ^ M‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 C₁)
    · have hgt_gt : 1 < ‖g t‖ := lt_of_not_ge hgt
      have hgt_pos : 0 < ‖g t‖ := zero_lt_one.trans hgt_gt
      have hsplit : (q d).eval t * g t ^ d =
          -∑ j ∈ Finset.range d, (q j).eval t * g t ^ j := by
        have hv := hvan t
        rw [Finset.sum_range_succ] at hv
        exact eq_neg_of_add_eq_zero_right hv
      have hpow_le : ‖(q d).eval t‖ * ‖g t‖ ^ d ≤
          (∑ j ∈ Finset.range d, ‖(q j).eval t‖) * ‖g t‖ ^ (d - 1) := by
        calc
          ‖(q d).eval t‖ * ‖g t‖ ^ d = ‖(q d).eval t * g t ^ d‖ := by
            rw [norm_mul, norm_pow]
          _ = ‖∑ j ∈ Finset.range d, (q j).eval t * g t ^ j‖ := by
            rw [hsplit, norm_neg]
          _ ≤ ∑ j ∈ Finset.range d, ‖(q j).eval t‖ * ‖g t‖ ^ j := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, norm_pow]
          _ ≤ ∑ j ∈ Finset.range d, ‖(q j).eval t‖ * ‖g t‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt_gt.le hj_le) (norm_nonneg _)
          _ = (∑ j ∈ Finset.range d, ‖(q j).eval t‖) * ‖g t‖ ^ (d - 1) := by
            rw [Finset.sum_mul]
      have hqd_gt : ‖(q d).eval t‖ * ‖g t‖ ≤ ∑ j ∈ Finset.range d, ‖(q j).eval t‖ := by
        have hpow_pos : 0 < ‖g t‖ ^ (d - 1) := pow_pos hgt_pos _
        have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
        have hfactor : ‖(q d).eval t‖ * ‖g t‖ ^ d =
            (‖(q d).eval t‖ * ‖g t‖) * ‖g t‖ ^ (d - 1) := by
          have hpow_d : ‖g t‖ ^ d = ‖g t‖ * ‖g t‖ ^ (d - 1) := by
            conv_lhs => rw [hd_eq, pow_succ']
          rw [hpow_d, mul_assoc]
        rw [hfactor] at hpow_le
        exact le_of_mul_le_mul_right hpow_le hpow_pos
      have htC₁' : C * ∑ j ∈ Finset.range d, ‖(q j).eval t‖ ≤ C₁ * ‖t ^ M‖ := by
        have hnn : 0 ≤ C * ∑ j ∈ Finset.range d, ‖(q j).eval t‖ :=
          mul_nonneg hCpos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        simpa [Real.norm_of_nonneg hnn] using htC₁
      calc
        ‖g t‖ ≤ (C * ‖(q d).eval t‖) * ‖g t‖ := le_mul_of_one_le_left hgt_pos.le hqd_lower
        _ = C * (‖(q d).eval t‖ * ‖g t‖) := mul_assoc _ _ _
        _ ≤ C * ∑ j ∈ Finset.range d, ‖(q j).eval t‖ :=
          mul_le_mul_of_nonneg_left hqd_gt hCpos.le
        _ ≤ C₁ * ‖t ^ M‖ := htC₁'
        _ ≤ max 1 C₁ * ‖t ^ M‖ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (norm_nonneg _)
  exact hg.exists_eq_polynomial_eval_of_isBigO_pow hg_bigO

private lemma natDegree_eval₂_le_totalDegree {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    {ψ : Fin m → ℂ[X]} (hψ : ∀ i, (ψ i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C ψ p).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
  calc
    (Polynomial.C (p.coeff α) * ∏ i ∈ α.support, ψ i ^ α i).natDegree
        ≤ (Polynomial.C (p.coeff α)).natDegree + (∏ i ∈ α.support, ψ i ^ α i).natDegree :=
          Polynomial.natDegree_mul_le
    _ = (∏ i ∈ α.support, ψ i ^ α i).natDegree := by simp
    _ ≤ ∑ i ∈ α.support, (ψ i ^ α i).natDegree := Polynomial.natDegree_prod_le α.support _
    _ ≤ ∑ i ∈ α.support, α i * (ψ i).natDegree :=
          Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ α.support, α i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (α i) (hψ i)
    _ = ∑ i ∈ α.support, α i := by simp
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hα

private def sliceFinset (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun α ↦ ∑ i, α i = k

private lemma mem_sliceFinset_iff {m k : ℕ} {α : Fin m → ℕ} :
    α ∈ sliceFinset m k ↔ ∑ i, α i = k := by
  simp only [sliceFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hi : α i ≤ k := by
    calc
      α i ≤ ∑ j, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = k := hsum
  exact Nat.lt_succ_of_le hi

private lemma hasSum_finOne_coeff_eq {a b : ℕ → ℂ} {g : ℂ → ℂ}
    (ha : ∀ t : ℂ, HasSum (fun k ↦ a k * t ^ k) (g t))
    (hb : ∀ t : ℂ, HasSum (fun k ↦ b k * t ^ k) (g t)) (k : ℕ) :
    a k = b k := by
  let G : (Fin 1 → ℂ) → ℂ := fun z ↦ g (z 0)
  let ca : (Fin 1 → ℕ) → ℂ := fun α ↦ a (α 0)
  let cb : (Fin 1 → ℕ) → ℂ := fun α ↦ b (α 0)
  have hca : ∀ z : Fin 1 → ℂ, HasSum (fun α : Fin 1 → ℕ ↦ ca α * ∏ i, z i ^ α i) (G z) := by
    intro z
    have hfun : (fun α : Fin 1 → ℕ ↦ ca α * ∏ i : Fin 1, z i ^ α i) =
        (fun n : ℕ ↦ a n * z 0 ^ n) ∘ Equiv.funUnique (Fin 1) ℕ := by
      ext α
      simp [ca]
    rw [hfun]
    exact (Equiv.funUnique (Fin 1) ℕ).hasSum_iff.mpr (ha (z 0))
  have hcb : ∀ z : Fin 1 → ℂ, HasSum (fun α : Fin 1 → ℕ ↦ cb α * ∏ i, z i ^ α i) (G z) := by
    intro z
    have hfun : (fun α : Fin 1 → ℕ ↦ cb α * ∏ i : Fin 1, z i ^ α i) =
        (fun n : ℕ ↦ b n * z 0 ^ n) ∘ Equiv.funUnique (Fin 1) ℕ := by
      ext α
      simp [cb]
    rw [hfun]
    exact (Equiv.funUnique (Fin 1) ℕ).hasSum_iff.mpr (hb (z 0))
  have hG : HasPowerSeriesCoeffIn Set.univ G :=
    hasPowerSeriesCoeffIn_iff.mpr ⟨ca, fun _ ↦ Set.mem_univ _, hca⟩
  have h1 := hG.coeff_eq_holomorphicTaylorCoeff hca
  have h2 := hG.coeff_eq_holomorphicTaylorCoeff hcb
  exact congrArg (fun φ : (Fin 1 → ℕ) → ℂ ↦ φ (fun _ ↦ k)) (h1.trans h2.symm)

private lemma mvPolynomial_relation_split {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    {P : MvPolynomial (Fin (m + 1)) ℂ} (hP0 : P ≠ 0)
    (hPvan : ∀ z : Fin m → ℂ, MvPolynomial.eval (Fin.snoc z (f z)) P = 0) :
    ∃ (d : ℕ) (Q : ℕ → MvPolynomial (Fin m) ℂ), Q d ≠ 0 ∧
      ∀ z : Fin m → ℂ, ∑ j ∈ Finset.range (d + 1), MvPolynomial.eval z (Q j) * f z ^ j = 0 := by
  let P' : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.rename (finRotate (m + 1)) P
  have hP'0 : P' ≠ 0 := fun h0 ↦
    hP0 ((MvPolynomial.renameEquiv ℂ (finRotate (m + 1))).injective (by simpa [P'] using h0))
  let R : (MvPolynomial (Fin m) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ m P'
  have hR0 : R ≠ 0 := fun h0 ↦
    hP'0 ((MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [R] using h0))
  refine ⟨R.natDegree, fun j ↦ R.coeff j, Polynomial.leadingCoeff_ne_zero.mpr hR0, fun z ↦ ?_⟩
  have hP'van : MvPolynomial.eval (Fin.cons (f z) z) P' = 0 := by
    have hrot : Fin.snoc z (f z) =
        (Fin.cons (f z) z : Fin (m + 1) → ℂ) ∘ finRotate (m + 1) :=
      Fin.snoc_eq_cons_rotate z (f z)
    rw [MvPolynomial.eval_rename, ← hrot]
    exact hPvan z
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at hP'van
  change Polynomial.eval (f z) (Polynomial.map (MvPolynomial.eval z) R) = 0 at hP'van
  have hdeg_lt : (Polynomial.map (MvPolynomial.eval z) R).natDegree < R.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' hdeg_lt] at hP'van
  simpa [Polynomial.coeff_map] using hP'van

private lemma sliceFinset_sum_taylorCoeff_eq_zero {m d M k : ℕ} {f : (Fin m → ℂ) → ℂ}
    {Q : ℕ → MvPolynomial (Fin m) ℂ} {z₀ : Fin m → ℂ} (hf : Differentiable ℂ f)
    (hz₀ : MvPolynomial.eval z₀ (Q d) ≠ 0) (hQdeg : ∀ j ≤ d, (Q j).totalDegree ≤ M)
    (hQvan : ∀ z : Fin m → ℂ,
      ∑ j ∈ Finset.range (d + 1), MvPolynomial.eval z (Q j) * f z ^ j = 0)
    (hk : M < k) (w : Fin m → ℂ) :
    ∑ α ∈ sliceFinset m k,
      Complex.holomorphicTaylorCoeff (fun u ↦ f (z₀ + u)) 0 α * ∏ i, w i ^ α i = 0 := by
  let f₀ : (Fin m → ℂ) → ℂ := fun u ↦ f (z₀ + u)
  have hf₀ : Differentiable ℂ f₀ := hf.comp ((differentiable_const z₀).add differentiable_id)
  let c : (Fin m → ℕ) → ℂ := Complex.holomorphicTaylorCoeff f₀ 0
  have hc_sum : ∀ u : Fin m → ℂ, HasSum (fun α ↦ c α * ∏ i, u i ^ α i) (f₀ u) := fun u ↦ by
    simpa only [smul_eq_mul, mul_comm] using
      Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
        Complex.isCompleteReinhardt_univ hf₀.differentiableOn (Set.mem_univ u)
  let g : ℂ → ℂ := fun t ↦ f₀ (t • w)
  have hg : Differentiable ℂ g := hf₀.comp (differentiable_id.smul_const w)
  let ψ : Fin m → ℂ[X] := fun i ↦ Polynomial.C (z₀ i) + Polynomial.C (w i) * Polynomial.X
  let q : ℕ → ℂ[X] := fun j ↦ MvPolynomial.eval₂ Polynomial.C ψ (Q j)
  have hψ_deg (i : Fin m) : (ψ i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hq_eval (j : ℕ) (t : ℂ) : (q j).eval t = MvPolynomial.eval (z₀ + t • w) (Q j) := by
    simp only [q, MvPolynomial.polynomial_eval_eval₂]
    have hhom : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    have harg : (fun i : Fin m ↦ Polynomial.eval t (ψ i)) = z₀ + t • w := by
      ext i
      simp only [ψ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hhom, harg, MvPolynomial.eval₂_id]
  have hqd : q d ≠ 0 := by
    intro h0
    apply hz₀
    have hev : (q d).eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
    rwa [hq_eval d 0, zero_smul, add_zero] at hev
  have hqdeg (j : ℕ) (hj : j ≤ d) : (q j).natDegree ≤ M :=
    (natDegree_eval₂_le_totalDegree (Q j) hψ_deg).trans (hQdeg j hj)
  have hqvan (t : ℂ) : ∑ j ∈ Finset.range (d + 1), (q j).eval t * g t ^ j = 0 := by
    simpa [g, f₀, hq_eval] using hQvan (z₀ + t • w)
  obtain ⟨r, hr_deg, hr_eq⟩ :=
    exists_polynomial_eval_of_sum_eval_mul_pow_eq_zero hg hqd hqdeg hqvan
  have hseries_g : ∀ t : ℂ,
      HasSum (fun n ↦ (∑ α ∈ sliceFinset m n, c α * ∏ i, w i ^ α i) * t ^ n) (g t) := by
    intro t
    let deg : (Fin m → ℕ) → ℕ := fun α ↦ ∑ i, α i
    refine ((hc_sum (t • w)).tsum_fiberwise deg).congr_fun fun n ↦ ?_
    rw [tsum_subtype (deg ⁻¹' {n}) fun α ↦ c α * ∏ i, (t • w) i ^ α i]
    have hind_zero : ∀ α : Fin m → ℕ, α ∉ sliceFinset m n →
        (deg ⁻¹' {n}).indicator (fun α ↦ c α * ∏ i, (t • w) i ^ α i) α = 0 := fun α hα ↦
      Set.indicator_of_notMem (by simpa [mem_sliceFinset_iff, deg] using hα) _
    rw [tsum_eq_sum hind_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg_eq : deg α = n := mem_sliceFinset_iff.mp hα
    rw [Set.indicator_of_mem hdeg_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i, α i = n from hdeg_eq]
    ring
  have hseries_r : ∀ t : ℂ, HasSum (fun n ↦ r.coeff n * t ^ n) (g t) := by
    intro t
    have heval : r.eval t = ∑ n ∈ Finset.range (r.natDegree + 1), r.coeff n * t ^ n :=
      Polynomial.eval_eq_sum_range t
    rw [hr_eq]
    dsimp only
    rw [heval]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    have hlt : r.natDegree < n := by simpa [Finset.mem_range, not_lt] using hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rw [hasSum_finOne_coeff_eq hseries_g hseries_r k]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hr_deg.trans_lt hk)

private lemma exists_mvPolynomial_of_taylorCoeff_vanishing {m M : ℕ} {f : (Fin m → ℂ) → ℂ}
    (z₀ : Fin m → ℂ) (hf : Differentiable ℂ f)
    (hc_zero : ∀ α : Fin m → ℕ, M < ∑ i, α i →
      Complex.holomorphicTaylorCoeff (fun u ↦ f (z₀ + u)) 0 α = 0) :
    ∃ q : MvPolynomial (Fin m) ℂ, f = fun z ↦ MvPolynomial.eval z q := by
  let f₀ : (Fin m → ℂ) → ℂ := fun u ↦ f (z₀ + u)
  have hf₀ : Differentiable ℂ f₀ := hf.comp ((differentiable_const z₀).add differentiable_id)
  let c : (Fin m → ℕ) → ℂ := Complex.holomorphicTaylorCoeff f₀ 0
  have hc_sum : ∀ w : Fin m → ℂ, HasSum (fun α ↦ c α * ∏ i, w i ^ α i) (f₀ w) := fun w ↦ by
    simpa only [smul_eq_mul, mul_comm] using
      Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
        Complex.isCompleteReinhardt_univ hf₀.differentiableOn (Set.mem_univ w)
  let S : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)
  let q₀ : MvPolynomial (Fin m) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have hf₀_eq : ∀ w : Fin m → ℂ, f₀ w = MvPolynomial.eval w q₀ := by
    intro w
    have hfin_sum : HasSum (fun α : Fin m → ℕ ↦ c α * ∏ i, w i ^ α i)
        (∑ α ∈ S, c α * ∏ i, w i ^ α i) := by
      refine hasSum_sum_of_ne_finset_zero fun α hα ↦ ?_
      have hM : M < ∑ i, α i := by
        by_contra hle
        push Not at hle
        apply hα
        simp only [S, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        have hi : α i ≤ ∑ j, α j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.lt_succ_of_le (hi.trans hle)
      rw [show c α = 0 from hc_zero α hM, zero_mul]
    have heval : MvPolynomial.eval w q₀ = ∑ α ∈ S, c α * ∏ i, w i ^ α i := by
      simp only [q₀, MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [heval]
    exact (hc_sum w).unique hfin_sum
  let q : MvPolynomial (Fin m) ℂ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun i ↦ MvPolynomial.X i - MvPolynomial.C (z₀ i)) q₀
  refine ⟨q, funext fun z ↦ ?_⟩
  have hfz : f z = MvPolynomial.eval (z - z₀) q₀ := by
    have h1 := hf₀_eq (z - z₀)
    simpa [f₀] using h1
  have hqe : MvPolynomial.eval z q = MvPolynomial.eval (z - z₀) q₀ := by
    simp only [q, MvPolynomial.eval_eval₂]
    have hhom : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
    have harg : (fun i : Fin m ↦ MvPolynomial.eval z
        (MvPolynomial.X i - MvPolynomial.C (z₀ i))) = z - z₀ := by
      ext i
      simp
    rw [hhom, harg, MvPolynomial.eval₂_id]
  rw [hfz, hqe]

private lemma exists_mvPolynomial_of_isAlgebraicEntire {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : IsAlgebraicEntire f) :
    ∃ q : MvPolynomial (Fin m) ℂ, f = fun z ↦ MvPolynomial.eval z q := by
  obtain ⟨hf_diff, hrel⟩ := isAlgebraicEntire_iff.mp hf
  obtain ⟨P, hP0, hPvan⟩ := satisfiesAlgebraicRelationOn_iff.mp hrel
  obtain ⟨d, Q, hQd0, hQvan⟩ :=
    mvPolynomial_relation_split hP0 fun z ↦ hPvan z (Set.mem_univ z)
  have hz₀_ex : ∃ z₀ : Fin m → ℂ, MvPolynomial.eval z₀ (Q d) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hQd0 (MvPolynomial.funext fun z ↦ by simp [hzero z])
  obtain ⟨z₀, hz₀⟩ := hz₀_ex
  let M : ℕ := (Finset.range (d + 1)).sup fun j ↦ (Q j).totalDegree
  have hQdeg (j : ℕ) (hj : j ≤ d) : (Q j).totalDegree ≤ M :=
    Finset.le_sup (f := fun j ↦ (Q j).totalDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let c : (Fin m → ℕ) → ℂ := Complex.holomorphicTaylorCoeff (fun u ↦ f (z₀ + u)) 0
  have hc_zero : ∀ α : Fin m → ℕ, M < ∑ i, α i → c α = 0 := by
    intro α hα
    let k : ℕ := ∑ i, α i
    let H : MvPolynomial (Fin m) ℂ :=
      ∑ β ∈ sliceFinset m k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (c β)
    have hH0 : H = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_
      simp only [H, MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
      have hterm (β : Fin m → ℕ) :
          c β * ((Finsupp.equivFunOnFinite.symm β).prod fun i e ↦ w i ^ e) =
            c β * ∏ i, w i ^ β i := by
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
      simp_rw [hterm]
      rw [map_zero]
      exact sliceFinset_sum_taylorCoeff_eq_zero hf_diff hz₀ hQdeg hQvan hα w
    have hcoeff : H.coeff (Finsupp.equivFunOnFinite.symm α) = c α := by
      simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        have hne : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α := by
          simpa using hβα
        simp [hne]
      · intro hnot
        exact absurd (mem_sliceFinset_iff.mpr rfl) hnot
    rw [← hcoeff, hH0]
    simp
  exact exists_mvPolynomial_of_taylorCoeff_vanishing z₀ hf_diff hc_zero

/-- An entire function `f : (Fin m → ℂ) → ℂ` is algebraic entire if and only if it equals the
evaluation of some multivariate polynomial `q : MvPolynomial (Fin m) ℂ`. -/
theorem isAlgebraicEntire_iff_exists_mvPolynomial_eval {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsAlgebraicEntire f ↔ ∃ q : MvPolynomial (Fin m) ℂ, f = fun z ↦ MvPolynomial.eval z q := by
  constructor
  · exact exists_mvPolynomial_of_isAlgebraicEntire
  · rintro ⟨q, rfl⟩
    exact isAlgebraicEntire_iff.mpr
      ⟨differentiable_mvPolynomial_eval q, satisfiesAlgebraicRelationOn_mvPolynomial_eval q⟩

/-- An entire function `f : (Fin m → ℂ) → ℂ` is transcendental entire if and only if it is
complex differentiable everywhere and does not equal the evaluation of any multivariate polynomial
`q : MvPolynomial (Fin m) ℂ`. -/
theorem isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial
    {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsTranscendentalEntire f ↔
      Differentiable ℂ f ∧ ∀ q : MvPolynomial (Fin m) ℂ, f ≠ fun z ↦ MvPolynomial.eval z q := by
  constructor
  · intro hf
    exact ⟨hf.differentiable, fun q ↦ hf.ne_mvPolynomial_eval q⟩
  · rintro ⟨hf_diff, hnot⟩
    refine isTranscendentalEntire_iff.mpr ⟨hf_diff, fun hrel ↦ ?_⟩
    obtain ⟨q, hq⟩ :=
      isAlgebraicEntire_iff_exists_mvPolynomial_eval.mp (isAlgebraicEntire_iff.mpr ⟨hf_diff, hrel⟩)
    exact hnot q hq

/-- A function `f : (Fin 1 → ℂ) → ℂ` is transcendental entire if and only if its univariate slice
`z ↦ f fun _ ↦ z` is a univariate transcendental entire function
(`Complex.IsTranscendentalEntire`). -/
theorem isTranscendentalEntire_finOne_iff {f : (Fin 1 → ℂ) → ℂ} :
    IsTranscendentalEntire f ↔ Complex.IsTranscendentalEntire (fun z : ℂ ↦ f fun _ ↦ z) := by
  rw [isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial,
    Complex.isTranscendentalEntire_iff]
  have hf_eq : f = fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0) :=
    funext fun z ↦ congrArg f (funext fun i ↦ congrArg z (Fin.fin_one_eq_zero i))
  have hdiff : Differentiable ℂ f ↔ Differentiable ℂ (fun z : ℂ ↦ f fun _ ↦ z) := by
    constructor
    · intro hf
      exact hf.comp (differentiable_pi.mpr fun _ ↦ differentiable_id)
    · intro hg
      rw [hf_eq]
      exact hg.comp (differentiable_apply 0)
  have hpoly : (∀ q : MvPolynomial (Fin 1) ℂ, f ≠ fun z ↦ MvPolynomial.eval z q) ↔
      (∀ p : ℂ[X], (fun z : ℂ ↦ f fun _ ↦ z) ≠ p.eval) := by
    constructor
    · intro hnot p hp
      let q : MvPolynomial (Fin 1) ℂ := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm p
      apply hnot q
      ext z
      have h1 : (fun _ : Fin 1 ↦ z 0) = z :=
        funext fun i ↦ congrArg z (Fin.fin_one_eq_zero i).symm
      have hev : MvPolynomial.eval (fun _ : Fin 1 ↦ z 0) q = p.eval (z 0) := by
        simpa [q] using
          MvPolynomial.eval₂_const_uniqueAlgEquiv_symm (R := ℂ) (σ := Fin 1) (f := p)
            (φ := RingHom.id ℂ) (a := z 0)
      rw [← h1, hev]
      exact congrFun hp (z 0)
    · intro hnot q hq
      let p : ℂ[X] := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) q
      apply hnot p
      ext z
      have hev : p.eval z = MvPolynomial.eval (fun _ : Fin 1 ↦ z) q := by
        simpa [p] using
          MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℂ) (σ := Fin 1) (f := q)
            (φ := RingHom.id ℂ) (a := z)
      rw [hev]
      exact congrFun hq (fun _ ↦ z)
  exact and_congr hdiff hpoly

/-- A function `f : (Fin m → ℂ) → ℂ` is transcendental entire in the sense of
`Papers.arxiv_2306_03281.IsTranscendentalEntire` if and only if it satisfies
`Complex.IsTranscendentalEntireOn f`. -/
theorem isTranscendentalEntire_iff_complexIsTranscendentalEntireOn
    {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsTranscendentalEntire f ↔ Complex.IsTranscendentalEntireOn f := by
  rw [isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial,
    Complex.isTranscendentalEntireOn_iff]

/-- Any entire function `f : (Fin m → ℂ) → ℂ` having infinitely many nonzero Taylor coefficients
`Complex.holomorphicTaylorCoeff f 0 k` at the origin is transcendental entire. -/
theorem isTranscendentalEntire_of_infinite_holomorphicTaylorCoeff {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hinf : ({k : Fin m → ℕ | Complex.holomorphicTaylorCoeff f 0 k ≠ 0}).Infinite) :
    IsTranscendentalEntire f := by
  refine isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial.mpr ⟨hf, fun q hq ↦ ?_⟩
  let c : (Fin m → ℕ) → ℂ := fun k ↦ q.coeff (Finsupp.equivFunOnFinite.symm k)
  have hc_sum : ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z) := by
    intro z
    rw [hq]
    dsimp only
    rw [MvPolynomial.eval_eq']
    have heq : ∑ d ∈ q.support, q.coeff d * ∏ i, z i ^ d i =
        ∑ k ∈ q.support.image Finsupp.equivFunOnFinite, c k * ∏ i, z i ^ k i := by
      rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ Finsupp.equivFunOnFinite.injective h)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [c]
    rw [heq]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnot : Finsupp.equivFunOnFinite.symm k ∉ q.support := by
      intro hmem
      apply hk
      exact Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm k, hmem, by simp⟩
    have hc0 : c k = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [hc0, zero_mul]
  have hpow : HasPowerSeriesCoeffIn Set.univ f :=
    hasPowerSeriesCoeffIn_iff.mpr ⟨c, fun _ ↦ Set.mem_univ _, hc_sum⟩
  have hceq : c = Complex.holomorphicTaylorCoeff f 0 :=
    hpow.coeff_eq_holomorphicTaylorCoeff hc_sum
  have hfin : ({k : Fin m → ℕ | Complex.holomorphicTaylorCoeff f 0 k ≠ 0}).Finite := by
    refine (q.support.image Finsupp.equivFunOnFinite).finite_toSet.subset ?_
    intro k hk
    change Complex.holomorphicTaylorCoeff f 0 k ≠ 0 at hk
    rw [← hceq] at hk
    have hmem : Finsupp.equivFunOnFinite.symm k ∈ q.support := MvPolynomial.mem_support_iff.mpr hk
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm k, hmem, by simp⟩)
  exact hinf hfin

/-- Any entire multivariate power series `f z = ∑' k, c k * ∏ i, z i ^ k i` with infinitely many
nonzero coefficients `c k` is transcendental entire. -/
theorem isTranscendentalEntire_of_hasSum_infinite_support {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    {c : (Fin m → ℕ) → ℂ} (hc : ∀ z, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z))
    (hinf : ({k | c k ≠ 0}).Infinite) :
    IsTranscendentalEntire f := by
  have hpow : HasPowerSeriesCoeffIn Set.univ f :=
    hasPowerSeriesCoeffIn_iff.mpr ⟨c, fun _ ↦ Set.mem_univ _, hc⟩
  have hf_diff : Differentiable ℂ f := hpow.differentiable
  have hceq : c = Complex.holomorphicTaylorCoeff f 0 := hpow.coeff_eq_holomorphicTaylorCoeff hc
  rw [hceq] at hinf
  exact isTranscendentalEntire_of_infinite_holomorphicTaylorCoeff hf_diff hinf

/-- No function `f : (Fin 0 → ℂ) → ℂ` is transcendental entire, since every such function is
constant and therefore agrees with a constant polynomial evaluation. -/
theorem not_isTranscendentalEntire_finZero (f : (Fin 0 → ℂ) → ℂ) :
    ¬ IsTranscendentalEntire f := by
  intro hf
  have hne := (isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial.mp hf).2
    (MvPolynomial.C (f 0))
  apply hne
  ext z
  rw [MvPolynomial.eval_C, Subsingleton.elim z 0]

end Papers.arxiv_2306_03281
