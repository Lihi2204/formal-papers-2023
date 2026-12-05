module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

/-!
# Schanuel's Theorem and the Function Lemma

Formalizes Schanuel's prime-power extension of Chevalley's theorem (`[Sch74]`) and the Function
Lemma from Sections 2 and 3 of Denissov–Klyachko (`arXiv:2308.06837v1`), proved entirely under
standard Lean axioms:

1. **Schanuel's theorem (`schanuel_exists_nonzero_bool_root`)**: any multivariate polynomial
   `f ∈ (ℤ/p^kℤ)[x_1, …, x_m]` with zero constant term and `(p ^ k - 1) * f.totalDegree < m` has
   a nonzero root in `{0, 1}^m`. The proof uses a pure-integer alternating-sum argument over
   `{0, 1}^m` applied to `∏ j ∈ Ico 1 (p ^ k), (fInt - j)` together with `p`-adic divisibility of
   products of consecutive shifts.
2. **The Function Lemma (`function_lemma`)**: for every prime `p` and positive integers `k, n`,
   there exist a finite nonempty type `S` and an additive subgroup `F ≤ (S → ZMod (p ^ k))` such
   that every `f ∈ F` vanishes at some point of `S`, while for every `T : Finset S` with
   `T.card ≤ n` there exists `f ∈ F` taking the value `1` on all of `T`. Realized explicitly on
   `S = nonMultipleSet p k m` with `F = lowDegZeroConstPolySubgroup p k m d`.

## Main declarations

* `Papers.arxiv_2308_06837.schanuel_exists_nonzero_bool_root`
* `Papers.arxiv_2308_06837.nonMultipleSet`
* `Papers.arxiv_2308_06837.nonMultipleSet_nonempty`
* `Papers.arxiv_2308_06837.lowDegZeroConstPolySubgroup`
* `Papers.arxiv_2308_06837.mem_lowDegZeroConstPolySubgroup_iff`
* `Papers.arxiv_2308_06837.lowDegZeroConstPolySubgroup_exists_zero`
* `Papers.arxiv_2308_06837.lowDegZeroConstPolySubgroup_exists_eq_one`
* `Papers.arxiv_2308_06837.function_lemma`
* `Papers.arxiv_2308_06837.not_lt_prime_pow_pred_counterexamples`
* `Papers.arxiv_2308_06837.le_prime_pow_pred`
* `Papers.arxiv_2308_06837.pow_prime_pow_pred_eq_zero_of_dvd`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Sections 2 and 3):
  - Section 2: statement of the Function Lemma.
  - Section 3: proof of the Function Lemma via Schanuel's theorem (`[Sch74]`), polynomial
    lifting from `ℤ/pℤ` to `ℤ/p^kℤ`, and raising to the power `p^(k - 1)`.

## Formalization Notes

* Section 3 (`SVC-CE-E.TEX`, line 736, proof of the Function Lemma): the justification for
  `g(0)^{p^{k-1}} ≡ 0 (mod p^k)` states the strict inequality `p^{k-1} > k`, which fails for
  `k = 1` (all primes `p`) and `(p, k) = (2, 2)`. The non-strict bound `p^{k-1} ≥ k` holds for all
  primes `p` and `k ≥ 1` and already suffices (proved in `le_prime_pow_pred` and
  `pow_prime_pow_pred_eq_zero_of_dvd`, with counterexamples in
  `not_lt_prime_pow_pred_counterexamples`); the Function Lemma statement itself is unaffected.
-/

public section

namespace Papers.arxiv_2308_06837

/-! ### 1. Schanuel's Theorem -/

private theorem bool_alt_sum_eval_monomial_eq_zero {m : ℕ} (d : Fin m →₀ ℕ)
    (hd : d.sum (fun _ n ↦ n) < m) :
    ∑ x : Fin m → Bool, (∏ i, if x i then (-1 : ℤ) else 1) *
      MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
        (MvPolynomial.monomial d (1 : ℤ)) = 0 := by
  have hzero : ∃ i₀ : Fin m, d i₀ = 0 := by
    by_contra hall
    push Not at hall
    have hsum : m ≤ ∑ i : Fin m, d i := by
      calc
        m = ∑ _i : Fin m, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (hall i)
    have hdsum : d.sum (fun _ n ↦ n) = ∑ i : Fin m, d i :=
      Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl)
    omega
  obtain ⟨i₀, hi₀⟩ := hzero
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hflip_inv : Function.Involutive flip := fun x ↦ by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, hi]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := ⟨flip, flip, hflip_inv, hflip_inv⟩
  let g : (Fin m → Bool) → ℤ := fun x ↦
    (∏ i, if x i then (-1 : ℤ) else 1) *
      MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
        (MvPolynomial.monomial d (1 : ℤ))
  have hneg : ∀ x, g (e x) = -g x := by
    intro x
    have hsign : (∏ i, if flip x i then (-1 : ℤ) else 1) =
        -(∏ i, if x i then (-1 : ℤ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if flip x i then (-1 : ℤ) else 1)
            (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ if x i then (-1 : ℤ) else 1)
            (Finset.mem_univ i₀)]
      have hrest :
          ∏ i ∈ Finset.univ.erase i₀, (if flip x i then (-1 : ℤ) else 1) =
            ∏ i ∈ Finset.univ.erase i₀, (if x i then (-1 : ℤ) else 1) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [flip, Finset.ne_of_mem_erase hi]
      have hbit : (if flip x i₀ then (-1 : ℤ) else 1) = -(if x i₀ then (-1 : ℤ) else 1) := by
        simp only [flip, Function.update_self]
        cases x i₀ <;> decide
      rw [hrest, hbit, neg_mul]
    have heval :
        MvPolynomial.eval (fun i ↦ if flip x i then (1 : ℤ) else 0)
          (MvPolynomial.monomial d (1 : ℤ)) =
        MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
          (MvPolynomial.monomial d (1 : ℤ)) := by
      simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := fun hEq ↦ (Finsupp.mem_support_iff.mp hi) (hEq ▸ hi₀)
      simp [flip, hne]
    have he : e x = flip x := rfl
    dsimp only [g]
    rw [he, hsign, heval, neg_mul]
  have hS : (∑ x : Fin m → Bool, g x) = -(∑ x : Fin m → Bool, g x) := by
    calc
      ∑ x : Fin m → Bool, g x = ∑ x : Fin m → Bool, g (e x) := (Equiv.sum_comp e g).symm
      _ = ∑ x : Fin m → Bool, -g x := Finset.sum_congr rfl fun x _ ↦ hneg x
      _ = -(∑ x : Fin m → Bool, g x) := Finset.sum_neg_distrib g
  change ∑ x : Fin m → Bool, g x = 0
  omega

private theorem bool_alt_sum_eval_eq_zero {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (hdeg : P.totalDegree < m) :
    ∑ x : Fin m → Bool, (∏ i, if x i then (-1 : ℤ) else 1) *
      MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) P = 0 := by
  have heval : ∀ x : Fin m → Bool,
      MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) P =
        ∑ d ∈ P.support, P.coeff d *
          MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
            (MvPolynomial.monomial d (1 : ℤ)) := by
    intro x
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [MvPolynomial.eval_monomial]
  calc
    ∑ x : Fin m → Bool, (∏ i, if x i then (-1 : ℤ) else 1) *
        MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) P
      = ∑ x : Fin m → Bool, ∑ d ∈ P.support,
          P.coeff d * ((∏ i, if x i then (-1 : ℤ) else 1) *
            MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
              (MvPolynomial.monomial d (1 : ℤ))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [heval x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ d ∈ P.support, P.coeff d *
          ∑ x : Fin m → Bool, (∏ i, if x i then (-1 : ℤ) else 1) *
            MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0)
              (MvPolynomial.monomial d (1 : ℤ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ d ∈ P.support, P.coeff d * 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdlt : d.sum (fun _ n ↦ n) < m :=
          lt_of_le_of_lt (Finset.le_sup (f := fun e : Fin m →₀ ℕ ↦ e.sum fun _ n ↦ n) hd) hdeg
        rw [bool_alt_sum_eval_monomial_eq_zero d hdlt]
    _ = 0 := by simp

private theorem factorization_lt_of_lt_pow {p k j : ℕ} (hp : p.Prime)
    (hj0 : 1 ≤ j) (hjk : j < p ^ k) :
    j.factorization p < k := by
  by_contra hge
  push Not at hge
  have hle : p ^ k ≤ j :=
    Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hge)
  omega

private theorem not_prime_pow_succ_dvd_prod_neg_Ico {p k : ℕ} (hp : p.Prime) :
    ¬ ((p : ℤ) ^ ((∑ j ∈ Finset.Ico 1 (p ^ k), j.factorization p) + 1) ∣
      ∏ j ∈ Finset.Ico 1 (p ^ k), (-(j : ℤ))) := by
  set N := p ^ k
  set v := ∑ j ∈ Finset.Ico 1 N, j.factorization p
  set M : ℕ := ∏ j ∈ Finset.Ico 1 N, j
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
    have := (Finset.mem_Ico.mp hj).1; omega
  have hMfac : M.factorization p = v := by
    have hprod := Nat.factorization_prod (S := Finset.Ico 1 N) (g := fun j : ℕ ↦ j) fun j hj ↦ by
      have := (Finset.mem_Ico.mp hj).1; omega
    simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f p) hprod
  intro hdvd
  rw [Finset.prod_neg] at hdvd
  have hunit : IsUnit ((-1 : ℤ) ^ (Finset.Ico 1 N).card) := IsUnit.pow _ isUnit_one.neg
  have hM_nat_dvd : p ^ (v + 1) ∣ M :=
    Int.ofNat_dvd.mp (by simpa [M, Nat.cast_pow, Nat.cast_prod] using hunit.dvd_mul_left.mp hdvd)
  have hle : v + 1 ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM0).mp hM_nat_dvd
  omega

private theorem prime_pow_succ_dvd_prod_sub_Ico {p k : ℕ} (hp : p.Prime)
    {t : ℤ} (ht : ¬ ((p ^ k : ℕ) : ℤ) ∣ t) :
    (p : ℤ) ^ ((∑ j ∈ Finset.Ico 1 (p ^ k), j.factorization p) + 1) ∣
      ∏ j ∈ Finset.Ico 1 (p ^ k), (t - (j : ℤ)) := by
  set N := p ^ k
  set v := ∑ j ∈ Finset.Ico 1 N, j.factorization p
  have hNposZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos k)
  let r : ℕ := (t % (N : ℤ)).toNat
  have hr_nonneg : 0 ≤ t % (N : ℤ) := Int.emod_nonneg t (ne_of_gt hNposZ)
  have hr_ltZ : t % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos t hNposZ
  have hr_cast : (r : ℤ) = t % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < N := by omega
  have hr_ne0 : r ≠ 0 := fun hr0 ↦ ht (by rw [Int.dvd_iff_emod_eq_zero, ← hr_cast, hr0]; rfl)
  have hr_mem : r ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hr_lt⟩
  have hN_dvd_tr : (N : ℤ) ∣ (t - (r : ℤ)) :=
    Int.dvd_iff_emod_eq_zero.mpr (by rw [hr_cast, Int.sub_emod, Int.emod_emod, sub_self,
      Int.zero_emod])
  let s : ℕ → ℕ := fun j ↦ if j < r then r - j else N + r - j
  have hs_mem : ∀ j ∈ (Finset.Ico 1 N).erase r, s j ∈ (Finset.Ico 1 N).erase r := by
    intro j hj
    have hjne : j ≠ r := Finset.ne_of_mem_erase hj
    have hjIco := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only [s] <;> split_ifs <;> omega
  have hs_inv : ∀ j ∈ (Finset.Ico 1 N).erase r, s (s j) = j := by
    intro j hj
    have hjne : j ≠ r := Finset.ne_of_mem_erase hj
    have hjIco := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
    dsimp only [s]
    split_ifs <;> omega
  have hterm_dvd : ∀ j ∈ (Finset.Ico 1 N).erase r,
      (p : ℤ) ^ ((s j).factorization p) ∣ (t - (j : ℤ)) := by
    intro j hj
    have hjne : j ≠ r := Finset.ne_of_mem_erase hj
    have hjIco := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
    have hsjIco := Finset.mem_Ico.mp (Finset.mem_of_mem_erase (hs_mem j hj))
    have hfac_lt : (s j).factorization p < k :=
      factorization_lt_of_lt_pow hp hsjIco.1 hsjIco.2
    have hN_dvd_diff : (N : ℤ) ∣ ((t - (j : ℤ)) - (s j : ℤ)) := by
      have hstep : (t - (j : ℤ)) - (s j : ℤ) =
          (t - (r : ℤ)) + ((r : ℤ) - (j : ℤ) - (s j : ℤ)) := by ring
      rw [hstep]
      refine dvd_add hN_dvd_tr ?_
      dsimp only [s]
      split_ifs with hlt
      · have : (r : ℤ) - (j : ℤ) - ((r - j : ℕ) : ℤ) = 0 := by omega
        rw [this]; exact dvd_zero _
      · have : (r : ℤ) - (j : ℤ) - ((N + r - j : ℕ) : ℤ) = -(N : ℤ) := by omega
        rw [this]; exact dvd_neg.mpr (dvd_refl _)
    have hp_dvd_N : (p : ℤ) ^ ((s j).factorization p) ∣ (N : ℤ) := by
      simpa [N, Nat.cast_pow] using pow_dvd_pow (p : ℤ) (le_of_lt hfac_lt)
    have hp_dvd_sj : (p : ℤ) ^ ((s j).factorization p) ∣ (s j : ℤ) := by
      simpa [Nat.cast_pow] using Int.ofNat_dvd.mpr (Nat.ordProj_dvd (s j) p)
    simpa using dvd_add (dvd_trans hp_dvd_N hN_dvd_diff) hp_dvd_sj
  have hprod_erase_dvd :
      (p : ℤ) ^ (∑ j ∈ (Finset.Ico 1 N).erase r, (s j).factorization p) ∣
        ∏ j ∈ (Finset.Ico 1 N).erase r, (t - (j : ℤ)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hterm_dvd
  have hfull_dvd :
      (p : ℤ) ^ (k + ∑ j ∈ (Finset.Ico 1 N).erase r, (s j).factorization p) ∣
        ∏ j ∈ Finset.Ico 1 N, (t - (j : ℤ)) := by
    rw [← Finset.mul_prod_erase (Finset.Ico 1 N) (fun j ↦ t - (j : ℤ)) hr_mem, pow_add]
    exact mul_dvd_mul (by simpa [N, Nat.cast_pow] using hN_dvd_tr) hprod_erase_dvd
  have hsum_eq :
      ∑ j ∈ (Finset.Ico 1 N).erase r, (s j).factorization p =
        ∑ j ∈ (Finset.Ico 1 N).erase r, j.factorization p := by
    refine Finset.sum_nbij s hs_mem ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      have := congrArg s hab
      rw [hs_inv a ha, hs_inv b hb] at this
      exact this
    · intro b hb
      exact ⟨s b, hs_mem b hb, hs_inv b hb⟩
  have hv_split :
      r.factorization p + ∑ j ∈ (Finset.Ico 1 N).erase r, j.factorization p = v :=
    Finset.add_sum_erase (Finset.Ico 1 N) (fun j ↦ j.factorization p) hr_mem
  have hr_fac_lt : r.factorization p < k := factorization_lt_of_lt_pow hp (by omega) hr_lt
  exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hfull_dvd

/-- Schanuel's extension of Chevalley's theorem to congruences modulo prime powers (`[Sch74]`):
a multivariate polynomial `f ∈ (ℤ/p^kℤ)[x_1, …, x_m]` without constant term has a nonzero root
in `{0, 1}^m` whenever `m > (p ^ k - 1) * f.totalDegree`. -/
theorem schanuel_exists_nonzero_bool_root {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (f : MvPolynomial (Fin m) (ZMod (p ^ k)))
    (hconst : MvPolynomial.constantCoeff f = 0)
    (hm : (p ^ k - 1) * f.totalDegree < m) :
    ∃ x : Fin m → Bool, (∃ i, x i = true) ∧
      MvPolynomial.eval (fun i ↦ if x i then (1 : ZMod (p ^ k)) else 0) f = 0 := by
  have hN_gt_one : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have : NeZero (p ^ k) := ⟨by omega⟩
  let fInt : MvPolynomial (Fin m) ℤ :=
    ∑ d ∈ f.support, MvPolynomial.monomial d ((f.coeff d).val : ℤ)
  have hfInt_coeff : ∀ d : Fin m →₀ ℕ, fInt.coeff d = ((f.coeff d).val : ℤ) := by
    intro d
    classical
    simp only [fInt, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd]
      · intro h; exact (h hd).elim
    · rw [Finset.sum_eq_zero]
      · have hc0 : f.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
        simp [hc0]
      · intro b hb
        simp [show b ≠ d from fun h ↦ hd (h ▸ hb)]
  have hfInt_supp : fInt.support ⊆ f.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, hfInt_coeff d] at hd
    rw [MvPolynomial.mem_support_iff]
    intro hc0
    exact hd (by simp [hc0])
  have hfInt_deg : fInt.totalDegree ≤ f.totalDegree := Finset.sup_mono hfInt_supp
  have hfInt_const : MvPolynomial.constantCoeff fInt = 0 := by
    rw [MvPolynomial.constantCoeff_eq, hfInt_coeff 0, ← MvPolynomial.constantCoeff_eq, hconst]
    simp
  have hfInt_eval : ∀ x : Fin m → Bool,
      ((MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) fInt : ℤ) : ZMod (p ^ k)) =
        MvPolynomial.eval (fun i ↦ if x i then (1 : ZMod (p ^ k)) else 0) f := by
    intro x
    conv_rhs => rw [f.as_sum]
    simp only [fInt, map_sum, Int.cast_sum, MvPolynomial.eval_monomial, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, Finsupp.prod, Int.cast_prod, Int.cast_pow]
    refine Finset.sum_congr rfl fun d _ ↦ congrArg (f.coeff d * ·) ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  let Q : MvPolynomial (Fin m) ℤ :=
    ∏ j ∈ Finset.Ico 1 (p ^ k), (fInt - MvPolynomial.C (j : ℤ))
  have hQ_deg : Q.totalDegree < m := by
    have h1 : Q.totalDegree ≤
        ∑ j ∈ Finset.Ico 1 (p ^ k), (fInt - MvPolynomial.C (j : ℤ)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have h2 : ∑ j ∈ Finset.Ico 1 (p ^ k), (fInt - MvPolynomial.C (j : ℤ)).totalDegree ≤
        ∑ _j ∈ Finset.Ico 1 (p ^ k), fInt.totalDegree :=
      Finset.sum_le_sum fun j _ ↦ MvPolynomial.totalDegree_sub_C_le fInt (j : ℤ)
    have h3 : (∑ _j ∈ Finset.Ico 1 (p ^ k), fInt.totalDegree) =
        (p ^ k - 1) * fInt.totalDegree := by
      simp [Nat.card_Ico]
    have h4 : (p ^ k - 1) * fInt.totalDegree ≤ (p ^ k - 1) * f.totalDegree :=
      Nat.mul_le_mul_left (p ^ k - 1) hfInt_deg
    omega
  have hQ_eval : ∀ v : Fin m → ℤ,
      MvPolynomial.eval v Q = ∏ j ∈ Finset.Ico 1 (p ^ k), (MvPolynomial.eval v fInt - (j : ℤ)) :=
    fun v ↦ by simp [Q, map_prod]
  by_contra hno
  set v := ∑ j ∈ Finset.Ico 1 (p ^ k), j.factorization p
  let x0 : Fin m → Bool := fun _ ↦ false
  have hsum0 := bool_alt_sum_eval_eq_zero Q hQ_deg
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at hsum0
  have hx0_sign : (∏ i : Fin m, if x0 i then (-1 : ℤ) else 1) = 1 := by simp [x0]
  rw [hx0_sign, one_mul] at hsum0
  have hQ0_eq :
      MvPolynomial.eval (fun i ↦ if x0 i then (1 : ℤ) else 0) Q =
        -(∑ x ∈ Finset.univ.erase x0, (∏ i, if x i then (-1 : ℤ) else 1) *
            MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) Q) := by
    omega
  have hdvd_rest :
      (p : ℤ) ^ (v + 1) ∣
        ∑ x ∈ Finset.univ.erase x0, (∏ i, if x i then (-1 : ℤ) else 1) *
          MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) Q := by
    refine Finset.dvd_sum fun x hx ↦ dvd_mul_of_dvd_right ?_ _
    have hx_true : ∃ i, x i = true := by
      by_contra hnt
      push Not at hnt
      exact Finset.ne_of_mem_erase hx (funext fun i ↦ Bool.eq_false_iff.mpr (hnt i))
    have hndvd : ¬ ((p ^ k : ℕ) : ℤ) ∣
        MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) fInt := by
      intro hdvd
      apply hno
      refine ⟨x, hx_true, ?_⟩
      rw [← hfInt_eval x]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hdvd
    rw [hQ_eval]
    exact prime_pow_succ_dvd_prod_sub_Ico hp hndvd
  have hdvd_Q0 :
      (p : ℤ) ^ (v + 1) ∣ MvPolynomial.eval (fun i ↦ if x0 i then (1 : ℤ) else 0) Q := by
    rw [hQ0_eq]
    exact dvd_neg.mpr hdvd_rest
  have hfInt0 : MvPolynomial.eval (fun i ↦ if x0 i then (1 : ℤ) else 0) fInt = 0 := by
    have h0fun : (fun i : Fin m ↦ if x0 i then (1 : ℤ) else 0) = (fun _ ↦ (0 : ℤ)) := rfl
    rw [h0fun, MvPolynomial.eval_zero', hfInt_const]
  rw [hQ_eval, hfInt0] at hdvd_Q0
  exact not_prime_pow_succ_dvd_prod_neg_Ico hp (by simpa only [zero_sub] using hdvd_Q0)

/-! ### 2. The Function Lemma -/

/-- The subset `S = (ℤ/p^kℤ)^m \ p(ℤ/p^kℤ)^m` of vectors in `(ℤ/p^kℤ)^m` with at least one
coordinate not divisible by `p`. -/
@[expose] def nonMultipleSet (p k m : ℕ) : Type :=
  {v : Fin m → ZMod (p ^ k) // ∃ i, ¬ (p : ZMod (p ^ k)) ∣ v i}

/-- Definitional characterization of `nonMultipleSet`. -/
theorem nonMultipleSet_def (p k m : ℕ) :
    nonMultipleSet p k m = {v : Fin m → ZMod (p ^ k) // ∃ i, ¬ (p : ZMod (p ^ k)) ∣ v i} :=
  rfl

private theorem p_dvd_zmod_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ∣ a ↔
      ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hred ↦ ?_⟩
  · change red a = 0
    rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · have hval : ((a.val : ℕ) : ZMod p) = 0 := by
      have h1 : red (a.val : ZMod (p ^ k)) = red a := by rw [ZMod.natCast_zmod_val]
      rw [map_natCast, hred] at h1
      exact h1
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a.val p).mp hval
    exact ⟨(q : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul]⟩

/-- `nonMultipleSet p k m` is nonempty whenever `p` is prime, `1 ≤ k`, and `0 < m`. -/
theorem nonMultipleSet_nonempty {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : 0 < m) :
    Nonempty (nonMultipleSet p k m) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨fun _ ↦ 1, ⟨⟨0, hm⟩, ?_⟩⟩⟩
  rw [p_dvd_zmod_pow_iff hp hk, map_one]
  exact one_ne_zero

/-- The additive subgroup of functions `nonMultipleSet p k m → ZMod (p ^ k)` given by evaluating
multivariate polynomials over `ℤ/p^kℤ` with zero constant term and total degree at most `d`. -/
def lowDegZeroConstPolySubgroup (p k m d : ℕ) :
    AddSubgroup (nonMultipleSet p k m → ZMod (p ^ k)) where
  carrier := {f | ∃ P : MvPolynomial (Fin m) (ZMod (p ^ k)),
    MvPolynomial.constantCoeff P = 0 ∧ P.totalDegree ≤ d ∧
      ∀ s : nonMultipleSet p k m, f s = MvPolynomial.eval s.1 P}
  zero_mem' := ⟨0, by simp, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨P, hPc, hPd, hPf⟩ ⟨Q, hQc, hQd, hQg⟩
    refine ⟨P + Q, by simp [hPc, hQc], ?_, fun s ↦ by simp [hPf s, hQg s]⟩
    exact (MvPolynomial.totalDegree_add P Q).trans (max_le hPd hQd)
  neg_mem' := by
    rintro f ⟨P, hPc, hPd, hPf⟩
    refine ⟨-P, by simp [hPc], ?_, fun s ↦ by simp [hPf s]⟩
    simpa [MvPolynomial.totalDegree_neg] using hPd

/-- Membership characterization for `lowDegZeroConstPolySubgroup`. -/
@[simp]
theorem mem_lowDegZeroConstPolySubgroup_iff {p k m d : ℕ}
    {f : nonMultipleSet p k m → ZMod (p ^ k)} :
    f ∈ lowDegZeroConstPolySubgroup p k m d ↔
      ∃ P : MvPolynomial (Fin m) (ZMod (p ^ k)),
        MvPolynomial.constantCoeff P = 0 ∧ P.totalDegree ≤ d ∧
          ∀ s : nonMultipleSet p k m, f s = MvPolynomial.eval s.1 P :=
  Iff.rfl

/-- Every function in `lowDegZeroConstPolySubgroup p k m d` vanishes at some point of
`nonMultipleSet p k m` whenever `(p ^ k - 1) * d < m`. -/
theorem lowDegZeroConstPolySubgroup_exists_zero {p k m d : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm : (p ^ k - 1) * d < m) {f : nonMultipleSet p k m → ZMod (p ^ k)}
    (hf : f ∈ lowDegZeroConstPolySubgroup p k m d) :
    ∃ s : nonMultipleSet p k m, f s = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hPc, hPd, hPf⟩ := mem_lowDegZeroConstPolySubgroup_iff.mp hf
  have hPm : (p ^ k - 1) * P.totalDegree < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ k - 1) hPd) hm
  obtain ⟨x, ⟨i₀, hi₀⟩, hroot⟩ := schanuel_exists_nonzero_bool_root hp hk P hPc hPm
  let v : Fin m → ZMod (p ^ k) := fun i ↦ if x i then 1 else 0
  have hv : ∃ i, ¬ (p : ZMod (p ^ k)) ∣ v i := by
    refine ⟨i₀, ?_⟩
    simp only [v, hi₀, ↓reduceIte]
    rw [p_dvd_zmod_pow_iff hp hk, map_one]
    exact one_ne_zero
  exact ⟨⟨v, hv⟩, by rw [hPf ⟨v, hv⟩]; exact hroot⟩

private theorem prime_pow_succ_dvd_pow_prime_pow_sub_one (p : ℕ) (c : ℤ) :
    ∀ j : ℕ, ((p : ℤ) ^ (j + 1)) ∣ ((1 + (p : ℤ) * c) ^ (p ^ j) - 1)
  | 0 => by
    simp only [zero_add, pow_zero, pow_one, add_sub_cancel_left]
    exact dvd_mul_right (p : ℤ) c
  | j + 1 => by
    have ih := prime_pow_succ_dvd_pow_prime_pow_sub_one p c j
    set x : ℤ := (1 + (p : ℤ) * c) ^ (p ^ j)
    have hpow : (1 + (p : ℤ) * c) ^ (p ^ (j + 1)) - 1 = x ^ p - 1 := by
      simp only [x, pow_succ, pow_mul]
    rw [hpow, ← geom_sum_mul x p]
    have hpx : (p : ℤ) ∣ x - 1 :=
      dvd_trans (by simp) ih
    have hsum_sub : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (x ^ i - 1) := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [← geom_sum_mul x i]
      exact dvd_mul_of_dvd_right hpx _
    have hsum_eq :
        (∑ i ∈ Finset.range p, (x ^ i - 1)) = (∑ i ∈ Finset.range p, x ^ i) - (p : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      simp
    rw [hsum_eq] at hsum_sub
    have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range p, x ^ i := by
      simpa using dvd_add hsum_sub (dvd_refl (p : ℤ))
    simpa [pow_succ, mul_comm] using mul_dvd_mul hsum ih

private theorem pow_prime_pow_pred_eq_one_of_red_eq_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k))
    (ha : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = 1) :
    a ^ (p ^ (k - 1)) = 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let aInt : ℤ := (a.val : ℤ)
  have haInt_cast : (aInt : ZMod (p ^ k)) = a := by simp [aInt]
  have haInt_mod : ((aInt - 1 : ℤ) : ZMod p) = 0 := by
    have h1 :
        ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (aInt : ZMod (p ^ k)) =
          (aInt : ZMod p) := by simp [aInt]
    rw [haInt_cast, ha] at h1
    simp [h1.symm]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (aInt - 1) p).mp haInt_mod
  have hdvd : (p : ℤ) ^ (k - 1 + 1) ∣ aInt ^ (p ^ (k - 1)) - 1 := by
    rw [show aInt = 1 + (p : ℤ) * c by omega]
    exact prime_pow_succ_dvd_pow_prime_pow_sub_one p c (k - 1)
  have hdvd' : ((p ^ k : ℕ) : ℤ) ∣ aInt ^ (p ^ (k - 1)) - 1 := by
    have hk' : k - 1 + 1 = k := by omega
    simpa [hk', Nat.cast_pow] using hdvd
  have hz : ((aInt ^ (p ^ (k - 1)) - 1 : ℤ) : ZMod (p ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hdvd'
  rw [Int.cast_sub, Int.cast_pow, Int.cast_one, haInt_cast] at hz
  exact sub_eq_zero.mp hz

/-- For any finite subset `T ⊆ nonMultipleSet p k m` of cardinality at most `n`, there exists a
function in `lowDegZeroConstPolySubgroup p k m (n * (p - 1) * p ^ (k - 1))` taking the value `1`
on all of `T`. -/
theorem lowDegZeroConstPolySubgroup_exists_eq_one {p k m n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (T : Finset (nonMultipleSet p k m)) (hT : T.card ≤ n) :
    ∃ f ∈ lowDegZeroConstPolySubgroup p k m (n * (p - 1) * p ^ (k - 1)), ∀ s ∈ T, f s = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ k)) := by
    have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    infer_instance
  let red : ZMod (p ^ k) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  let imgs : Finset (Fin m → ZMod p) := T.image fun s j ↦ red (s.1 j)
  let W : Submodule (ZMod p) (Fin m → ZMod p) :=
    Submodule.span (ZMod p) (imgs : Set (Fin m → ZMod p))
  have hdim : Module.finrank (ZMod p) W ≤ n := by
    have h1 : Module.finrank (ZMod p) W ≤ (imgs : Set (Fin m → ZMod p)).toFinset.card :=
      finrank_span_le_card (imgs : Set (Fin m → ZMod p))
    exact h1.trans ((by simp : (imgs : Set (Fin m → ZMod p)).toFinset.card = imgs.card).le.trans
      (Finset.card_image_le.trans hT))
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let b := Module.finBasis (ZMod p) W
  let ext : (Fin (Module.finrank (ZMod p) W) → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun u r ↦ if hr : r.1 < Module.finrank (ZMod p) W then u ⟨r.1, hr⟩ else 0
      map_add' := fun u v ↦ by ext r; dsimp; split_ifs <;> simp
      map_smul' := fun c u ↦ by ext r; dsimp; split_ifs <;> simp }
  let Lbar : (Fin m → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    ext.comp ((b.equivFun : W →ₗ[ZMod p] _).comp (W.projectionOnto W' hcompl))
  have hLbar_inj : ∀ w ∈ W, Lbar w = 0 → w = 0 := by
    intro w hw hLw
    have hproj : W.projectionOnto W' hcompl w = ⟨w, hw⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨w, hw⟩
    have hext : ext (b.equivFun ⟨w, hw⟩) = 0 := by simpa [Lbar, hproj] using hLw
    have hbf : b.equivFun ⟨w, hw⟩ = 0 := by
      funext i
      have hi := congrFun hext ⟨i.1, lt_of_lt_of_le i.2 hdim⟩
      simpa [ext, i.2] using hi
    exact congrArg Subtype.val (b.equivFun.map_eq_zero_iff.mp hbf)
  let A : Fin n → Fin m → ZMod (p ^ k) :=
    fun r j ↦ ((Lbar (Pi.single j (1 : ZMod p)) r).val : ZMod (p ^ k))
  have hredA : ∀ r j, red (A r j) = Lbar (Pi.single j (1 : ZMod p)) r :=
    fun r j ↦ by simp [A, red]
  let ℓ : Fin n → MvPolynomial (Fin m) (ZMod (p ^ k)) :=
    fun r ↦ ∑ j : Fin m, MvPolynomial.C (A r j) * MvPolynomial.X j
  have hℓ_const : ∀ r, MvPolynomial.constantCoeff (ℓ r) = 0 := fun r ↦ by simp [ℓ]
  have hℓ_deg : ∀ r, (ℓ r).totalDegree ≤ 1 := fun r ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hℓ_eval : ∀ (s : nonMultipleSet p k m) (r : Fin n),
      red (MvPolynomial.eval s.1 (ℓ r)) = Lbar (fun j ↦ red (s.1 j)) r := by
    intro s r
    have hdecomp :
        (fun j ↦ red (s.1 j)) = ∑ j : Fin m, red (s.1 j) • Pi.single j (1 : ZMod p) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      red (MvPolynomial.eval s.1 (ℓ r))
        = ∑ j : Fin m, red (A r j) * red (s.1 j) := by simp [ℓ, map_sum, map_mul]
      _ = ∑ j : Fin m, (red (s.1 j) • Lbar (Pi.single j (1 : ZMod p))) r :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hredA r j, Pi.smul_apply, smul_eq_mul, mul_comm]
      _ = (∑ j : Fin m, red (s.1 j) • Lbar (Pi.single j (1 : ZMod p))) r :=
            (Finset.sum_apply r _ _).symm
      _ = Lbar (∑ j : Fin m, red (s.1 j) • Pi.single j (1 : ZMod p)) r := by
            rw [map_sum]; simp [map_smul]
      _ = Lbar (fun j ↦ red (s.1 j)) r := by rw [← hdecomp]
  let g : MvPolynomial (Fin m) (ZMod (p ^ k)) := 1 - ∏ r : Fin n, (1 - (ℓ r) ^ (p - 1))
  have hp1_ne0 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hg_const : MvPolynomial.constantCoeff g = 0 := by
    simp [g, map_sub, map_one, map_prod, map_pow, hℓ_const, zero_pow hp1_ne0]
  have hg_deg : g.totalDegree ≤ n * (p - 1) := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ r : Fin n, (1 - (ℓ r) ^ (p - 1)).totalDegree
        ≤ ∑ _r : Fin n, (p - 1) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
            exact (MvPolynomial.totalDegree_pow _ _).trans
              (by simpa using Nat.mul_le_mul_left (p - 1) (hℓ_deg r))
      _ = n * (p - 1) := by simp
  let P : MvPolynomial (Fin m) (ZMod (p ^ k)) := g ^ (p ^ (k - 1))
  have hP_const : MvPolynomial.constantCoeff P = 0 := by
    rw [map_pow, hg_const, zero_pow (pow_ne_zero (k - 1) hp.ne_zero)]
  have hP_deg : P.totalDegree ≤ n * (p - 1) * p ^ (k - 1) := by
    calc
      P.totalDegree ≤ p ^ (k - 1) * g.totalDegree := MvPolynomial.totalDegree_pow g (p ^ (k - 1))
      _ ≤ p ^ (k - 1) * (n * (p - 1)) := Nat.mul_le_mul_left _ hg_deg
      _ = n * (p - 1) * p ^ (k - 1) := mul_comm _ _
  refine ⟨fun s ↦ MvPolynomial.eval s.1 P,
    mem_lowDegZeroConstPolySubgroup_iff.mpr ⟨P, hP_const, hP_deg, fun _ ↦ rfl⟩, ?_⟩
  intro s hsT
  let vs : Fin m → ZMod p := fun j ↦ red (s.1 j)
  have hvs_mem : vs ∈ W :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsT, rfl⟩))
  have hvs_ne0 : vs ≠ 0 := by
    obtain ⟨i, hi⟩ := s.2
    intro h0
    exact hi ((p_dvd_zmod_pow_iff hp hk (s.1 i)).mpr (congrFun h0 i))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, Lbar vs r₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hvs_ne0 (hLbar_inj vs hvs_mem h0)
  have hred_g : red (MvPolynomial.eval s.1 g) = 1 := by
    have hprod0 :
        ∏ r : Fin n, (1 - red (MvPolynomial.eval s.1 (ℓ r)) ^ (p - 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [hℓ_eval s r₀, ZMod.pow_card_sub_one_eq_one hr₀, sub_self]
    simp [g, map_sub, map_one, map_prod, map_pow, hprod0]
  change MvPolynomial.eval s.1 P = 1
  simp only [P, map_pow]
  exact pow_prime_pow_pred_eq_one_of_red_eq_one hp hk _ hred_g

/-- **Function lemma** (Sections 2–3 of `arXiv:2308.06837v1`): for any prime `p` and positive
integers `k, n`, there exist a finite nonempty type `S` and an additive subgroup
`F ≤ (S → ZMod (p ^ k))` such that every `f ∈ F` vanishes at some point of `S`, while for any
`T : Finset S` of cardinality at most `n` there exists `f ∈ F` taking the value `1` on all of `T`.
-/
theorem function_lemma {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (F : AddSubgroup (S → ZMod (p ^ k))),
      (∀ f ∈ F, ∃ s : S, f s = 0) ∧
      (∀ T : Finset S, T.card ≤ n → ∃ f ∈ F, ∀ s ∈ T, f s = 1) := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let d : ℕ := n * (p - 1) * p ^ (k - 1)
  let m : ℕ := (p ^ k - 1) * d + n
  have hm_gt : (p ^ k - 1) * d < m := by omega
  have hm_pos : 0 < m := by omega
  have hfin : Fintype (nonMultipleSet p k m) :=
    Subtype.fintype (fun v : Fin m → ZMod (p ^ k) ↦ ∃ i, ¬ (p : ZMod (p ^ k)) ∣ v i)
  refine ⟨nonMultipleSet p k m, hfin, nonMultipleSet_nonempty hp hk hm_pos,
    lowDegZeroConstPolySubgroup p k m d, ?_, ?_⟩
  · intro f hf
    exact lowDegZeroConstPolySubgroup_exists_zero hp hk hm_gt hf
  · intro T hT
    exact lowDegZeroConstPolySubgroup_exists_eq_one hp hk T hT

/-! ### 3. Sharpness of the Constant-Term Power Bound (`p ^ (k - 1) ≥ k`) -/

/-- Counterexample to the strict inequality `p ^ (k - 1) > k` written in the proof of the Function
Lemma in Section 3 of `arXiv:2308.06837v1`: for `k = 1` and any prime `p`, `p ^ (1 - 1) = 1`,
and for `(p, k) = (2, 2)`, `2 ^ (2 - 1) = 2`. -/
theorem not_lt_prime_pow_pred_counterexamples :
    (∀ p : ℕ, p.Prime → ¬ (1 < p ^ (1 - 1))) ∧ ¬ (2 < 2 ^ (2 - 1)) := by
  refine ⟨fun _ _ ↦ by simp, by simp⟩

/-- Sharp non-strict bound repairing the proof step in Section 3 of `arXiv:2308.06837v1`:
for every prime `p` and every integer `k ≥ 1`, `k ≤ p ^ (k - 1)`. -/
theorem le_prime_pow_pred {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : k ≤ p ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hp2 : 2 ≤ p := hp.two_le
    calc
      m + 1 + 1 ≤ 2 * (m + 1) := by omega
      _ ≤ p * p ^ m := Nat.mul_le_mul hp2 (ih (by omega))
      _ = p ^ (m + 1) := by rw [pow_succ']

/-- Consequence of `le_prime_pow_pred`: any multiple of `p` in `ZMod (p ^ k)` vanishes when raised
to the power `p ^ (k - 1)` for every prime `p` and every `k ≥ 1`. -/
theorem pow_prime_pow_pred_eq_zero_of_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a : ZMod (p ^ k)} (ha : (p : ZMod (p ^ k)) ∣ a) :
    a ^ (p ^ (k - 1)) = 0 := by
  obtain ⟨c, rfl⟩ := ha
  rw [mul_pow]
  have hpk : (p : ZMod (p ^ k)) ^ (p ^ (k - 1)) = 0 := by
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (le_prime_pow_pred hp hk)
    have hcast : ((p ^ (p ^ (k - 1)) : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa only [Nat.cast_pow] using hcast
  rw [hpk, zero_mul]

end Papers.arxiv_2308_06837
