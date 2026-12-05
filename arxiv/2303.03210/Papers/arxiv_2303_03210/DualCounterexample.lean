module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2303_03210.DualSeminorms

/-!
# Incomplete Pre-Hilbert Space Counterexample for Dual Seminorm Representation

This module formalizes the standing-assumption-compliant counterexample to the completeness-free
statement of part (1) of `\label{basic}` in Section 2 (`\section{Preliminaries}`) of Stefan
Gerdjikov and Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), under standard Lean axioms.

On the dense incomplete real inner product subspace `finsuppSubspace` of finitely supported
sequences inside `ℓ²(ℕ)`, we restrict the supremum of inner products against the bounded family of
dyadic vectors `dyadicSeq m` (`k ↦ (1 / 2) ^ ((m + 1) * (k + 1))`) to obtain a positive-definite
seminorm `counterexampleNorm` bounded above by `1` on the unit sphere that admits no representing
subset `U : Set finsuppSubspace` satisfying `counterexampleNorm v = sup_{u ∈ U} ‖⟪v, u⟫_ℝ‖` for all
`v : finsuppSubspace`. Combining this with `exists_eq_sSup_norm_inner` from `DualSeminorms` gives a
direct proof that `finsuppSubspace` is not complete.

## Main declarations

In `Papers.arxiv_2303_03210.IncompleteCounterexample`:

* `finsuppSubspace`, `mem_finsuppSubspace_iff`: the pre-Hilbert subspace of finitely supported
  sequences in real `ℓ²(ℕ)`.
* `dyadicSeq`, `dyadicSeq_apply`, `norm_dyadicSeq_le_one`, `isBounded_range_dyadicSeq`: bounded
  dyadic test vectors in `ℓ²(ℕ)`.
* `counterexampleNorm`, `counterexampleNorm_def`, `counterexampleNorm_apply`,
  `eq_zero_of_counterexampleNorm_eq_zero`, `bddAbove_sphere_counterexampleNorm`: the
  positive-definite, sphere-bounded norm on `finsuppSubspace`.
* `not_exists_eq_sSup_norm_inner_counterexampleNorm`, `not_completeSpace_finsuppSubspace`:
  non-representability inside `finsuppSubspace` and incompleteness of `finsuppSubspace`.

## Source correspondence

* `main.tex` (`\section{Preliminaries}`,
  `\label{basic}` part (1), lines 195–208, 217–225).

## Formalization Notes

In `main.tex` (`arXiv:2303.03210v1`, lines 195–208, 217–225), part
(1) of `\label{basic}` states `f v = sup_{u ∈ U} |⟪v, u⟫|` on an arbitrary real or complex inner
product space `V` without assuming completeness, invoking the Fréchet-Riesz representation of
bounded linear functionals at lines 219–221. Here `finsuppSubspace` satisfies all standing
assumptions of Section 2, `counterexampleNorm` is a genuine norm
(`eq_zero_of_counterexampleNorm_eq_zero`) bounded above on the unit sphere
(`bddAbove_sphere_counterexampleNorm`), and `not_exists_eq_sSup_norm_inner_counterexampleNorm`
refutes internal dual representability; see `README.md#formalization-notes` and the repaired
theorems `exists_eq_sSup_norm_inner` and `exists_eq_sSup_norm_inner_of_finiteDimensional` in
`Papers.arxiv_2303_03210.DualSeminorms`.
-/

public section

open scoped ComplexConjugate InnerProductSpace Polynomial

namespace Papers.arxiv_2303_03210

namespace IncompleteCounterexample

/-- The dense pre-Hilbert subspace of real `ℓ²(ℕ)` consisting of finitely supported sequences. -/
def finsuppSubspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x : lp (fun _ : ℕ ↦ ℝ) 2 | (Function.support (x : ℕ → ℝ)).Finite}
  zero_mem' := by
    change (Function.support ((0 : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.finite_empty
  add_mem' {x y} hx hy := by
    change (Function.support (((x + y : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ))).Finite
    rw [lp.coeFn_add]
    exact (hx.union hy).subset (Function.support_add _ _)
  smul_mem' c {x} hx := by
    change (Function.support (((c • x : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ))).Finite
    rw [lp.coeFn_smul]
    refine hx.subset fun k hk ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Function.mem_support, ne_eq, mul_eq_zero,
      not_or] at hk ⊢
    exact hk.2

/-- Membership in `finsuppSubspace` holds if and only if the underlying coordinate sequence has
finite support. -/
@[simp, grind =]
theorem mem_finsuppSubspace_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ finsuppSubspace ↔ (Function.support (x : ℕ → ℝ)).Finite := by
  rfl

private lemma memLp_dyadicSeq (m : ℕ) :
    Memℓp (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((m + 1) * (k + 1))) 2 := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ ((m + 1) * (k + 1))‖ ^ (2 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    have hle1 : (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      nlinarith
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) := by positivity
    calc
      ‖(1 / 2 : ℝ) ^ ((m + 1) * (k + 1))‖ ^ (2 : ℝ)
        = ((1 / 2 : ℝ) ^ ((m + 1) * (k + 1))) ^ (2 : ℕ) := by
          rw [Real.rpow_two, Real.norm_of_nonneg hnonneg]
      _ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hnonneg hle1 2
      _ = (1 / 4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
  exact memℓp_gen (by simpa using hsum)

/-- The `m`-th dyadic test vector in real `ℓ²(ℕ)`, with `k`-th coordinate
`(1 / 2 : ℝ) ^ ((m + 1) * (k + 1))`. -/
noncomputable def dyadicSeq (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)), memLp_dyadicSeq m⟩

/-- Coordinate evaluation of `dyadicSeq`. -/
@[simp, grind =]
theorem dyadicSeq_apply (m k : ℕ) :
    (dyadicSeq m : ℕ → ℝ) k = (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) := by
  rfl

/-- Every dyadic test vector `dyadicSeq m` has `ℓ²` norm at most `1`. -/
theorem norm_dyadicSeq_le_one (m : ℕ) : ‖dyadicSeq m‖ ≤ 1 := by
  have hsq : ‖dyadicSeq m‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    have hhas : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)
        ((1 / 4 : ℝ) * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
    refine (Summable.tsum_le_tsum (fun k ↦ ?_)
      (lp.summable_inner (dyadicSeq m) (dyadicSeq m)) hhas.summable).trans ?_
    · simp only [dyadicSeq_apply, RCLike.inner_apply, conj_trivial]
      have hle : (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) := by positivity
      calc
        (1 / 2 : ℝ) ^ ((m + 1) * (k + 1)) * (1 / 2 : ℝ) ^ ((m + 1) * (k + 1))
          ≤ (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul hle hle hnn (by positivity)
        _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [← mul_pow, pow_succ']
          norm_num
    · rw [hhas.tsum_eq]
      norm_num
  nlinarith [norm_nonneg (dyadicSeq m)]

/-- The range `{dyadicSeq m | m : ℕ}` is norm-bounded in `ℓ²(ℕ)`. -/
theorem isBounded_range_dyadicSeq : Bornology.IsBounded (Set.range dyadicSeq) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact norm_dyadicSeq_le_one m

/-- A norm on `finsuppSubspace` defined as the supremum of inner products against the sequence
`dyadicSeq m ∈ ℓ²(ℕ)` (`(dyadicSeq m) k = (1 / 2) ^ ((m + 1) * (k + 1))`), restricted to
`finsuppSubspace`. -/
noncomputable def counterexampleNorm : Seminorm ℝ finsuppSubspace :=
  (supInner (Set.range dyadicSeq)
    (bddAbove_image_norm_inner_of_isBounded isBounded_range_dyadicSeq)).comp
    finsuppSubspace.subtype

/-- Pointwise evaluation of `counterexampleNorm` on `finsuppSubspace`. -/
@[simp, grind =]
theorem counterexampleNorm_apply (v : finsuppSubspace) :
    counterexampleNorm v =
      sSup ((fun u ↦ ‖⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), u⟫_ℝ‖) '' Set.range dyadicSeq) := by
  simp [counterexampleNorm]

/-- Explicit function-coercion unfolding equation for `counterexampleNorm`. -/
theorem counterexampleNorm_def :
    ⇑counterexampleNorm = fun v : finsuppSubspace ↦
      sSup ((fun u ↦ ‖⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), u⟫_ℝ‖) '' Set.range dyadicSeq) :=
  funext counterexampleNorm_apply

private lemma inner_coe_dyadicSeq_eq_sum {v : finsuppSubspace} {N : ℕ}
    (hN : ∀ k ≥ N, (v.1 : ℕ → ℝ) k = 0) (m : ℕ) :
    ⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq m⟫_ℝ =
      ∑ k ∈ Finset.range N, (v.1 : ℕ → ℝ) k * ((1 / 2 : ℝ) ^ (m + 1)) ^ (k + 1) := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dyadicSeq_apply, RCLike.inner_apply, conj_trivial, pow_mul, mul_comm]
  · intro k hk
    have hkN : k ≥ N := by simpa [Finset.mem_range] using hk
    simp [hN k hkN]

/-- `counterexampleNorm` is positive definite on `finsuppSubspace` (hence defines a genuine
norm). -/
theorem eq_zero_of_counterexampleNorm_eq_zero :
    ∀ v : finsuppSubspace, counterexampleNorm v = 0 → v = 0 := by
  intro v hv
  have horth : ∀ m : ℕ, ⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq m⟫_ℝ = 0 := fun m ↦ by
    have hle : ‖⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq m⟫_ℝ‖ ≤ 0 := by
      rw [counterexampleNorm_apply] at hv
      rw [← hv]
      exact le_csSup (bddAbove_image_norm_inner_of_isBounded isBounded_range_dyadicSeq v.1)
        ⟨dyadicSeq m, ⟨m, rfl⟩, rfl⟩
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let S : Finset ℕ := v.2.toFinset
  let N : ℕ := S.sup id + 1
  have hN : ∀ k ≥ N, (v.1 : ℕ → ℝ) k = 0 := fun k hk ↦ by
    by_contra hvk
    have hkS : k ∈ S := v.2.mem_toFinset.mpr hvk
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
    omega
  let P : ℝ[X] := ∑ k ∈ Finset.range N, Polynomial.C ((v.1 : ℕ → ℝ) k) * Polynomial.X ^ (k + 1)
  have heval : ∀ m : ℕ, P.eval ((1 / 2 : ℝ) ^ (m + 1)) = 0 := fun m ↦ by
    have hsum := inner_coe_dyadicSeq_eq_sum hN m
    rw [horth m] at hsum
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using hsum.symm
  have hP_zero : P = 0 := by
    by_contra hP
    let f : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
    have hf_anti : StrictAnti f := fun a b hab ↦
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hab 1)
    let pts : Finset ℝ := (Finset.range (P.roots.card + 1)).image f
    have hsub : pts ⊆ P.roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact heval m
    have hcard1 : pts.card = P.roots.card + 1 := by
      rw [Finset.card_image_of_injective _ hf_anti.injective, Finset.card_range]
    have hcard2 : pts.card ≤ P.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    omega
  refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
  rw [Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply]
  by_cases hk : k < N
  · have hcoeff : P.coeff (k + 1) = (v.1 : ℕ → ℝ) k := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply (R := ℝ), map_sum]
      simp [Finset.mem_range.mpr hk]
    rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
  · exact hN k (by omega)

private lemma counterexampleNorm_pos_of_ne_zero {v : finsuppSubspace} (hv : v ≠ 0) :
    0 < counterexampleNorm v :=
  lt_of_le_of_ne (apply_nonneg counterexampleNorm v) fun h0 ↦
    hv (eq_zero_of_counterexampleNorm_eq_zero v h0.symm)

/-- `counterexampleNorm` is bounded above by `1` on the unit sphere of `finsuppSubspace`. -/
theorem bddAbove_sphere_counterexampleNorm :
    BddAbove (counterexampleNorm '' Metric.sphere (0 : finsuppSubspace) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_norm : ‖(v : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by simpa using hv
  rw [counterexampleNorm_apply]
  refine csSup_le
    ⟨‖⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq 0⟫_ℝ‖, dyadicSeq 0, ⟨0, rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  calc
    ‖⟪(v : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq m⟫_ℝ‖ ≤
        ‖(v : lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖dyadicSeq m‖ :=
      norm_inner_le_norm _ _
    _ = ‖dyadicSeq m‖ := by rw [hv_norm, one_mul]
    _ ≤ 1 := norm_dyadicSeq_le_one m

private lemma coeff_prod_one_sub_C_mul_X_pow {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    ∀ s : Finset ℕ,
      (∏ r ∈ s, (1 - Polynomial.C (a r) * Polynomial.X ^ N)).coeff 0 = 1 ∧
      ∀ d : ℕ, 0 < d → d < N →
        (∏ r ∈ s, (1 - Polynomial.C (a r) * Polynomial.X ^ N)).coeff d = 0 := by
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨by simp, fun d hd _ ↦ ?_⟩
    simp [Polynomial.coeff_one, hd.ne']
  | cons r s hrs ih =>
    rw [Finset.prod_cons, mul_comm]
    set P : ℝ[X] := ∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X ^ N)
    have hmul : P * (1 - Polynomial.C (a r) * Polynomial.X ^ N) =
        P - Polynomial.C (a r) * (P * Polynomial.X ^ N) := by ring
    rw [hmul]
    refine ⟨?_, fun d hd_pos hd_lt ↦ ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow' P N 0]
      simp only [show ¬ (N ≤ 0) by omega, ↓reduceIte, mul_zero, sub_zero, ih.1]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow' P N d]
      simp only [show ¬ (N ≤ d) by omega, ↓reduceIte, mul_zero, sub_zero, ih.2 d hd_pos hd_lt]

private noncomputable def polyToFinsupp (Q : ℝ[X]) : finsuppSubspace :=
  have hfin : (Function.support (fun k : ℕ ↦ Q.coeff (k + 1))).Finite := by
    refine (Finset.range Q.natDegree).finite_toSet.subset fun k hk ↦ ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    exact hk (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hmem : Memℓp (fun k : ℕ ↦ Q.coeff (k + 1)) 2 := by
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := Finset.range Q.natDegree) fun k hk ↦ ?_
    have hk_ge : Q.natDegree ≤ k := by simpa [Finset.mem_range] using hk
    have hzero : Q.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hzero]
  ⟨⟨fun k ↦ Q.coeff (k + 1), hmem⟩, hfin⟩

private lemma polyToFinsupp_apply (Q : ℝ[X]) (k : ℕ) :
    ((polyToFinsupp Q).1 : ℕ → ℝ) k = Q.coeff (k + 1) :=
  rfl

private lemma inner_polyToFinsupp_dyadicSeq {Q : ℝ[X]} (hQ0 : Q.coeff 0 = 0) (m : ℕ) :
    ⟪((polyToFinsupp Q) : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq m⟫_ℝ =
      Q.eval ((1 / 2 : ℝ) ^ (m + 1)) := by
  have hN : ∀ k ≥ Q.natDegree, ((polyToFinsupp Q).1 : ℕ → ℝ) k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [inner_coe_dyadicSeq_eq_sum hN m, Polynomial.eval_eq_sum_range, Finset.sum_range_succ', hQ0,
    zero_mul, add_zero]
  rfl

/-- No subset `U : Set finsuppSubspace` represents `counterexampleNorm` on `finsuppSubspace` as
`v ↦ sSup ((fun u ↦ ‖⟪v, u⟫_ℝ‖) '' U)`. -/
theorem not_exists_eq_sSup_norm_inner_counterexampleNorm :
    ¬ ∃ U : Set finsuppSubspace,
      ∀ v : finsuppSubspace, counterexampleNorm v = sSup ((fun u ↦ ‖⟪v, u⟫_ℝ‖) '' U) := by
  rintro ⟨U, hU⟩
  have hex_ne : ∃ u ∈ U, u ≠ 0 := by
    let e0_lp : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he0_fin : (Function.support (e0_lp : ℕ → ℝ)).Finite := by
      rw [lp.coeFn_single]
      refine (Set.finite_singleton 0).subset fun k hk ↦ ?_
      simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hk ⊢
      by_contra hne
      exact hk (Pi.single_eq_of_ne hne 1)
    let e0 : finsuppSubspace := ⟨e0_lp, he0_fin⟩
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have hval := congrFun (congrArg (fun x : finsuppSubspace ↦ (x.1 : ℕ → ℝ)) h0) 0
      simp [e0, e0_lp] at hval
    have hpos : 0 < sSup ((fun u ↦ ‖⟪e0, u⟫_ℝ‖) '' U) := by
      rw [← hU e0]
      exact counterexampleNorm_pos_of_ne_zero he0_ne
    by_contra! hall
    have hzero : sSup ((fun u ↦ ‖⟪e0, u⟫_ℝ‖) '' U) = 0 := by
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · simp
      · have himg : (fun u ↦ ‖⟪e0, u⟫_ℝ‖) '' U = {0} := by
          ext r
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, hu, rfl⟩
            simp [hall u hu]
          · rintro rfl
            rcases hUne with ⟨u, hu⟩
            exact ⟨u, hu, by simp [hall u hu]⟩
        rw [himg, csSup_singleton]
    linarith
  obtain ⟨u, hu_mem, hu_ne⟩ := hex_ne
  have hex_k0 : ∃ k₀ : ℕ, (u.1 : ℕ → ℝ) k₀ ≠ 0 := by
    by_contra! hzero
    apply hu_ne
    ext1
    ext k
    exact hzero k
  obtain ⟨k₀, hk₀⟩ := hex_k0
  let Su : Finset ℕ := u.2.toFinset
  let N : ℕ := Su.sup id + 1
  have hN_pos : 1 ≤ N := Nat.succ_pos _
  have hk₀_lt : k₀ < N := by
    have hk₀_mem : k₀ ∈ Su := u.2.mem_toFinset.mpr hk₀
    have hle : k₀ ≤ Su.sup id := Finset.le_sup (f := id) hk₀_mem
    omega
  have hu_vanish : ∀ k ≥ N, (u.1 : ℕ → ℝ) k = 0 := fun k hk ↦ by
    by_contra hne
    have hmem : k ∈ Su := u.2.mem_toFinset.mpr hne
    have hle : k ≤ Su.sup id := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hk₀) (by norm_num : (1 / 2 : ℝ) < 1)
  let a : ℕ → ℝ := fun r ↦ ((2 : ℝ) ^ (r + 1)) ^ N
  let P_M : ℝ[X] := ∏ r ∈ Finset.range (M + 1), (1 - Polynomial.C (a r) * Polynomial.X ^ N)
  let Q_M : ℝ[X] := P_M * Polynomial.X ^ (k₀ + 1)
  have hPM := coeff_prod_one_sub_C_mul_X_pow hN_pos a (Finset.range (M + 1))
  have hQM_zero : Q_M.coeff 0 = 0 := by
    rw [Polynomial.coeff_mul_X_pow' P_M (k₀ + 1) 0]
    simp only [show ¬ (k₀ + 1 ≤ 0) by omega, ↓reduceIte]
  let v_M : finsuppSubspace := polyToFinsupp Q_M
  have hvM_inner_u : ⟪v_M, u⟫_ℝ = (u.1 : ℕ → ℝ) k₀ := by
    change ⟪(v_M : lp (fun _ : ℕ ↦ ℝ) 2), (u : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = (u.1 : ℕ → ℝ) k₀
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range N)]
    · have hcoeff_lt : ∀ k ∈ Finset.range N,
          Q_M.coeff (k + 1) = if k = k₀ then 1 else 0 := fun k hk ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        rw [Polynomial.coeff_mul_X_pow' P_M (k₀ + 1) (k + 1)]
        by_cases hkk : k = k₀
        · subst hkk
          simp only [le_refl, ↓reduceIte, Nat.sub_self]
          exact hPM.1
        · simp only [hkk, ↓reduceIte]
          by_cases hlt : k₀ + 1 ≤ k + 1
          · simp only [hlt, ↓reduceIte]
            exact hPM.2 (k + 1 - (k₀ + 1)) (by omega) (by omega)
          · simp only [hlt, ↓reduceIte]
      calc
        ∑ k ∈ Finset.range N, ⟪((v_M.1 : ℕ → ℝ) k), ((u.1 : ℕ → ℝ) k)⟫_ℝ
          = ∑ k ∈ Finset.range N, (if k = k₀ then (1 : ℝ) else 0) * (u.1 : ℕ → ℝ) k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [polyToFinsupp_apply, hcoeff_lt k hk, RCLike.inner_apply, conj_trivial, mul_comm]
        _ = (u.1 : ℕ → ℝ) k₀ := by
          simp [Finset.mem_range.mpr hk₀_lt]
    · intro k hk
      have hkN : k ≥ N := by simpa [Finset.mem_range] using hk
      simp [hu_vanish k hkN]
  have hvM_ne : v_M ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hvM_inner_u
    exact hk₀ hvM_inner_u.symm
  have hvM_pos : 0 < counterexampleNorm v_M := counterexampleNorm_pos_of_ne_zero hvM_ne
  have hbdd_vM : BddAbove ((fun x ↦ ‖⟪v_M, x⟫_ℝ‖) '' U) := by
    by_contra hnot
    have hsup0 : sSup ((fun x ↦ ‖⟪v_M, x⟫_ℝ‖) '' U) = 0 := Real.sSup_of_not_bddAbove hnot
    rw [hU v_M, hsup0] at hvM_pos
    exact lt_irrefl 0 hvM_pos
  have hlower : |(u.1 : ℕ → ℝ) k₀| ≤ counterexampleNorm v_M := by
    calc
      |(u.1 : ℕ → ℝ) k₀| = ‖⟪v_M, u⟫_ℝ‖ := by rw [hvM_inner_u, Real.norm_eq_abs]
      _ ≤ sSup ((fun x ↦ ‖⟪v_M, x⟫_ℝ‖) '' U) :=
        le_csSup hbdd_vM (Set.mem_image_of_mem _ hu_mem)
      _ = counterexampleNorm v_M := (hU v_M).symm
  have hupper : counterexampleNorm v_M ≤ (1 / 2 : ℝ) ^ (M + 2) := by
    rw [counterexampleNorm_apply]
    refine csSup_le
      ⟨‖⟪(v_M : lp (fun _ : ℕ ↦ ℝ) 2), dyadicSeq 0⟫_ℝ‖, dyadicSeq 0, ⟨0, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    dsimp only [v_M]
    rw [inner_polyToFinsupp_dyadicSeq hQM_zero m, Real.norm_eq_abs]
    let x : ℝ := (1 / 2 : ℝ) ^ (m + 1)
    have heval_QM : Q_M.eval x =
        (∏ r ∈ Finset.range (M + 1), (1 - a r * x ^ N)) * x ^ (k₀ + 1) := by
      simp [Q_M, P_M, Polynomial.eval_prod]
    rw [heval_QM]
    by_cases hm : m ≤ M
    · have hprod0 : (∏ r ∈ Finset.range (M + 1), (1 - a r * x ^ N)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) ?_
        have h1 : a m * x ^ N = 1 := by
          dsimp [a, x]
          rw [← mul_pow, ← mul_pow]
          norm_num
        rw [h1, sub_self]
      rw [hprod0, zero_mul, abs_zero]
      positivity
    · have hm_gt : M < m := Nat.lt_of_not_ge hm
      have hfac_nn : ∀ r ∈ Finset.range (M + 1), 0 ≤ 1 - a r * x ^ N := fun r hr ↦ by
        have hr_lt : r < m := (Finset.mem_range.mp hr).trans_le hm_gt
        have hx_r : x ≤ (1 / 2 : ℝ) ^ (r + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2x : (2 : ℝ) ^ (r + 1) * x ≤ 1 := by
          calc
            (2 : ℝ) ^ (r + 1) * x ≤ (2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hx_r (by positivity)
            _ = 1 := by rw [← mul_pow]; norm_num
        have hax : a r * x ^ N ≤ 1 := by
          dsimp [a]
          rw [← mul_pow]
          exact pow_le_one₀ (by dsimp [x]; positivity) h2x
        linarith
      have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.range (M + 1), (1 - a r * x ^ N) :=
        Finset.prod_nonneg hfac_nn
      have hprod_le : (∏ r ∈ Finset.range (M + 1), (1 - a r * x ^ N)) ≤ 1 := by
        refine Finset.prod_le_one₀ hfac_nn fun r _ ↦ ?_
        have hax_nn : 0 ≤ a r * x ^ N := by dsimp [a, x]; positivity
        linarith
      have hx_nn : 0 ≤ x ^ (k₀ + 1) := by dsimp [x]; positivity
      have hx_le : x ^ (k₀ + 1) ≤ (1 / 2 : ℝ) ^ (M + 2) := by
        dsimp [x]
        rw [← pow_mul]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have hm2 : M + 2 ≤ m + 1 := by omega
        have hk1 : 1 ≤ k₀ + 1 := Nat.succ_pos _
        nlinarith
      rw [abs_of_nonneg (mul_nonneg hprod_nonneg hx_nn)]
      calc
        (∏ r ∈ Finset.range (M + 1), (1 - a r * x ^ N)) * x ^ (k₀ + 1)
          ≤ 1 * (1 / 2 : ℝ) ^ (M + 2) := mul_le_mul hprod_le hx_le hx_nn zero_le_one
        _ = (1 / 2 : ℝ) ^ (M + 2) := one_mul _
  have hpow_le : (1 / 2 : ℝ) ^ (M + 2) ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- The subspace `finsuppSubspace` of finitely supported sequences in real `ℓ²(ℕ)` is not
complete. -/
theorem not_completeSpace_finsuppSubspace : ¬ CompleteSpace finsuppSubspace := by
  intro hComp
  obtain ⟨U, _, _, hU⟩ :=
    exists_eq_sSup_norm_inner counterexampleNorm bddAbove_sphere_counterexampleNorm
  exact not_exists_eq_sSup_norm_inner_counterexampleNorm ⟨U, hU⟩

end IncompleteCounterexample

end Papers.arxiv_2303_03210
