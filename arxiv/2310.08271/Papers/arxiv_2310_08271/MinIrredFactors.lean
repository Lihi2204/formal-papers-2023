module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v2), https://arxiv.org/abs/2310.08271v2, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.SquareBlockRank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Irreducible Factors of $f_{p,1}(x)$ and Ring Cauchy Determinants

This module formalizes the minimum irreducible-factor degree parameter $\lambda$ of $f_{p,1}(x)$
over $\mathbb{F}_2[x]$ (`\label{sec:V.1}`, `main_arxiv.tex:848-853`) together with the coprimality,
unit-invertibility, commutative-ring Cauchy determinant, and block-submatrix determinant bridges
supporting Constructions 1, 2, and 3:

* `minIrredDeg p`: minimum natural degree among irreducible factors of $f_{p,1}(x)$ in
  $\mathbb{F}_2[x]$, with existence of an attaining factor, lower bound $2 \le \lambda$ for odd
  $p > 1$, upper bound $\lambda \le p - 1$, and exact equality $\lambda = p - 1$ when $2$ is a
  primitive element in $\mathbb{F}_p$.
* `isUnit_basePolyMk_of_degree_lt_minIrredDeg`: any nonzero polynomial of degree $< \lambda$ is a
  unit in $\mathbb{R}_{p,\tau}$ whenever $\tau = 2^s$.
* `cauchyRingMatrix` and `det_cauchyRingMatrix`: Cauchy determinant identity over any commutative
  ring when inverse entries $g_{i,j}$ satisfy $g_{i,j}(x_i + y_j) = 1$, avoiding field division.
* `isUnit_det_appendIdentity_submatrix`: reduction of any $r \times r$ column minor of
  $[H_I \mid I_r]$ to a smaller square submatrix of $H_I$.

## Main declarations

* `Papers.arxiv_2310_08271.minIrredDeg`,
  `Papers.arxiv_2310_08271.two_le_minIrredDeg`,
  `Papers.arxiv_2310_08271.minIrredDeg_le_sub_one`,
  `Papers.arxiv_2310_08271.minIrredDeg_eq_sub_one_of_orderOf_two`.
* `Papers.arxiv_2310_08271.isUnit_basePolyMk_of_degree_lt_minIrredDeg`,
  `Papers.arxiv_2310_08271.isUnit_basePolyMk_of_natDegree_lt_minIrredDeg`,
  `Papers.arxiv_2310_08271.isUnit_basePolyMk_X_pow_add_one`.
* `Papers.arxiv_2310_08271.cauchyRingMatrix`,
  `Papers.arxiv_2310_08271.det_cauchyRingMatrix`,
  `Papers.arxiv_2310_08271.isUnit_det_cauchyRingMatrix`,
  `Papers.arxiv_2310_08271.isUnit_det_appendIdentity_submatrix`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v2`, lines 848–874).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Minimum irreducible factor degree $\lambda$ of $f_{p,1}(x)$ (`main_arxiv.tex:848-853`) -/

/-- Minimum natural degree among irreducible factors of $f_{p,1}(x)$ in $\mathbb{F}_2[x]$
(`main_arxiv.tex:848-853`). -/
noncomputable def minIrredDeg (p : ℕ) : ℕ :=
  sInf { d : ℕ | ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ allOneStepPoly p 1 ∧ q.natDegree = d }

/-- Defining formula for `minIrredDeg`. -/
theorem minIrredDeg_def (p : ℕ) :
    minIrredDeg p =
      sInf { d : ℕ | ∃ q : (ZMod 2)[X],
        Irreducible q ∧ q ∣ allOneStepPoly p 1 ∧ q.natDegree = d } := by
  rfl

private theorem irred_factor_set_nonempty {p : ℕ} (hp : 1 < p) :
    { d : ℕ | ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ allOneStepPoly p 1 ∧
      q.natDegree = d }.Nonempty := by
  have hne : allOneStepPoly p 1 ≠ 0 := allOneStepPoly_ne_zero (by omega) Nat.one_pos
  have hnu : ¬ IsUnit (allOneStepPoly p 1) := by
    intro hu
    have h1 := isUnit_poly_zmod_two_iff.mp hu
    have hdeg := natDegree_allOneStepPoly (τ := 1) (by omega : 0 < p)
    rw [h1, natDegree_one, mul_one] at hdeg
    omega
  obtain ⟨q, hq⟩ := UniqueFactorizationMonoid.exists_mem_factors hne hnu
  exact ⟨q.natDegree, q, UniqueFactorizationMonoid.irreducible_of_factor q hq,
    UniqueFactorizationMonoid.dvd_of_mem_factors hq, rfl⟩

/-- Any irreducible polynomial dividing $f_{p,1}(x)$ has degree at least `minIrredDeg p`. -/
theorem minIrredDeg_le_natDegree_of_irreducible_dvd {p : ℕ} {q : (ZMod 2)[X]}
    (hq : Irreducible q) (hdvd : q ∣ allOneStepPoly p 1) :
    minIrredDeg p ≤ q.natDegree :=
  Nat.sInf_le ⟨q, hq, hdvd, rfl⟩

/-- For every $p > 1$, there exists an irreducible factor of $f_{p,1}(x)$ realizing degree
`minIrredDeg p`. -/
theorem exists_irreducible_dvd_allOneStepPoly_natDegree_eq {p : ℕ} (hp : 1 < p) :
    ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ allOneStepPoly p 1 ∧ q.natDegree = minIrredDeg p :=
  Nat.sInf_mem (irred_factor_set_nonempty hp)

/-- For every $p > 1$, `minIrredDeg p ≤ p - 1`. -/
theorem minIrredDeg_le_sub_one {p : ℕ} (hp : 1 < p) : minIrredDeg p ≤ p - 1 := by
  obtain ⟨q, _, hdvd, hdeg⟩ := exists_irreducible_dvd_allOneStepPoly_natDegree_eq hp
  have hne : allOneStepPoly p 1 ≠ 0 := allOneStepPoly_ne_zero (by omega) Nat.one_pos
  have hle := natDegree_le_of_dvd hdvd hne
  rw [natDegree_allOneStepPoly (by omega), mul_one] at hle
  omega

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem irreducible_natDegree_ge_one {q : (ZMod 2)[X]} (hq : Irreducible q) :
    1 ≤ q.natDegree := by
  by_contra hlt
  have h0 : q.natDegree = 0 := by omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · exact hq.ne_zero (map_zero C)
  · exact hq.not_isUnit (by rw [map_one]; exact isUnit_one)

/-- If $q \in \mathbb{F}_2[x]$ is irreducible of degree $1$, then $q = x$ or $q = x + 1$. -/
private theorem eq_X_or_eq_X_add_one_of_natDegree_eq_one {q : (ZMod 2)[X]}
    (hdeg : q.natDegree = 1) : q = X ∨ q = X + 1 := by
  have hlead : q.leadingCoeff = 1 := by
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    have hne : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
    rcases zmod_two_eq_zero_or_one q.leadingCoeff with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hmon : q.Monic := hlead
  have hq_eq : q = C (q.coeff 0) + X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simpa [hdeg] using hmon.coeff_natDegree
    · have hk : q.natDegree < k + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hk, coeff_X]
  rcases zmod_two_eq_zero_or_one (q.coeff 0) with hc | hc
  · left; rw [hq_eq, hc, map_zero, zero_add]
  · right; rw [hq_eq, hc, map_one, add_comm]

/-- For every odd $p > 1$, `2 ≤ minIrredDeg p`. -/
theorem two_le_minIrredDeg {p : ℕ} (hp1 : 1 < p) (hp_odd : Odd p) : 2 ≤ minIrredDeg p := by
  obtain ⟨q, hq, hdvd, hdeg⟩ := exists_irreducible_dvd_allOneStepPoly_natDegree_eq hp1
  have h1 : 1 ≤ q.natDegree := irreducible_natDegree_ge_one hq
  by_contra hlt
  have hdeg1 : q.natDegree = 1 := by omega
  rcases eq_X_or_eq_X_add_one_of_natDegree_eq_one hdeg1 with rfl | rfl
  · have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp : (X : (ZMod 2)[X]).eval 0 = 0)
    rw [eval_zero_allOneStepPoly (by omega) Nat.one_pos] at h0
    exact one_ne_zero h0
  · have heval1 : (X + 1 : (ZMod 2)[X]).eval 1 = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h1' := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd heval1
    rw [eval_one_allOneStepPoly] at h1'
    obtain ⟨m, rfl⟩ := hp_odd
    have hp2 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast; rw [h2, zero_mul, zero_add]
    rw [hp2] at h1'
    exact one_ne_zero h1'

/-- **Primitive-element equality** (`main_arxiv.tex:853`): if $p > 2$ is prime and $2$ has
multiplicative order $p - 1$ modulo $p$, then $\lambda = p - 1$ (so $f_{p,1}(x)$ is irreducible over
$\mathbb{F}_2[x]$). -/
theorem minIrredDeg_eq_sub_one_of_orderOf_two {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hprim : orderOf (2 : ZMod p) = p - 1) : minIrredDeg p = p - 1 := by
  apply le_antisymm (minIrredDeg_le_sub_one (by omega))
  obtain ⟨q, hq, hdvd, hdeg⟩ :=
    exists_irreducible_dvd_allOneStepPoly_natDegree_eq (by omega : 1 < p)
  have _ : Fact (Irreducible q) := ⟨hq⟩
  have hq_ne : q ≠ 0 := hq.ne_zero
  let K := AdjoinRoot q
  have _ : Finite K :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis hq_ne).basis.equivFun.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ q.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasis hq_ne).basis.equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, AdjoinRoot.powerBasis_dim]
  have hcardUnits : Fintype.card Kˣ = 2 ^ q.natDegree - 1 := by
    rw [Fintype.card_units, hcardK]
  let α : K := AdjoinRoot.root q
  have hα_root : AdjoinRoot.mk q (allOneStepPoly p 1) = 0 :=
    (AdjoinRoot.mk_eq_zero).mpr hdvd
  have hα_pow : α ^ p = 1 := by
    have hmul : AdjoinRoot.mk q (X ^ p - 1 : (ZMod 2)[X]) = 0 := by
      have hfac : (X ^ p - 1 : (ZMod 2)[X]) = (X + 1) * allOneStepPoly p 1 := by
        have h1 : (-1 : (ZMod 2)[X]) = 1 := CharTwo.neg_eq _
        rw [sub_eq_add_neg, h1]
        simpa [pow_one, mul_one] using (mul_allOneStepPoly p 1).symm
      rw [hfac, map_mul, hα_root, mul_zero]
    have hsub : AdjoinRoot.mk q (X ^ p - 1 : (ZMod 2)[X]) = α ^ p - 1 := by
      simp [α, AdjoinRoot.mk_X]
    exact sub_eq_zero.mp (hsub.symm.trans hmul)
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hα_pow
    exact zero_ne_one hα_pow
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hX1 : AdjoinRoot.mk q (X + 1 : (ZMod 2)[X]) = 0 := by
      rw [map_add, map_one, AdjoinRoot.mk_X, show AdjoinRoot.root q = α from rfl, h1]
      rw [← map_one (AdjoinRoot.mk q), ← map_add, CharTwo.add_self_eq_zero, map_zero]
    have hdvd1 : q ∣ (X + 1 : (ZMod 2)[X]) := (AdjoinRoot.mk_eq_zero).mp hX1
    have hdeg_le := natDegree_le_of_dvd hdvd1 (by
      intro hz
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) hz
      simp at hc)
    have hdeg_X1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree!
    have h2le := two_le_minIrredDeg (by omega) (hp.odd_of_ne_two hp2.ne')
    omega
  let u : Kˣ := Units.mk0 α hα_ne0
  have hu_pow : u ^ p = 1 := Units.ext hα_pow
  have hu_ne1 : u ≠ 1 := fun h ↦ hα_ne1 (congrArg Units.val h)
  have hord_dvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left (fun h ↦ hu_ne1 (orderOf_eq_one_iff.mp h))
  have hp_dvd_units : p ∣ 2 ^ q.natDegree - 1 := by
    rw [← hord_eq, ← hcardUnits]
    exact orderOf_dvd_card
  have hpow_mod : (2 : ZMod p) ^ q.natDegree = 1 := by
    obtain ⟨k, hk⟩ := hp_dvd_units
    have h2pos : 1 ≤ 2 ^ q.natDegree := Nat.one_le_two_pow
    have hnat : 2 ^ q.natDegree = p * k + 1 := by omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have hdvd_deg : p - 1 ∣ q.natDegree := by
    rw [← hprim]
    exact orderOf_dvd_of_pow_eq_one hpow_mod
  have hq_pos : 0 < q.natDegree := lt_of_lt_of_le (by omega) (irreducible_natDegree_ge_one hq)
  rw [← hdeg]
  exact Nat.le_of_dvd hq_pos hdvd_deg

/-! ### Coprimality and unit criteria for degree `< minIrredDeg p` -/

/-- Any nonzero polynomial $g \in \mathbb{F}_2[x]$ with `g.natDegree < minIrredDeg p` is coprime
to $f_{p,1}(x)$. -/
theorem isCoprime_allOneStepPoly_one_of_natDegree_lt {p : ℕ} {g : (ZMod 2)[X]}
    (hg0 : g ≠ 0) (hg_deg : g.natDegree < minIrredDeg p) :
    IsCoprime g (allOneStepPoly p 1) := by
  rw [isCoprime_iff_gcd_eq_one_zmod_two, gcd_eq_iff_dvd_zmod_two]
  refine ⟨one_dvd _, one_dvd _, fun e heg heF ↦ ?_⟩
  by_contra hnu
  have he_unit : ¬ IsUnit e := fun hu ↦ hnu (hu.dvd)
  have he0 : e ≠ 0 := fun h0 ↦ hg0 (eq_zero_of_zero_dvd (h0 ▸ heg))
  obtain ⟨q, hq⟩ := UniqueFactorizationMonoid.exists_mem_factors he0 he_unit
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hq_dvd_e : q ∣ e := UniqueFactorizationMonoid.dvd_of_mem_factors hq
  have hq_le_g : q.natDegree ≤ g.natDegree := natDegree_le_of_dvd (hq_dvd_e.trans heg) hg0
  have hmin_le_q : minIrredDeg p ≤ q.natDegree :=
    minIrredDeg_le_natDegree_of_irreducible_dvd hq_irr (hq_dvd_e.trans heF)
  omega

/-- Any nonzero polynomial $g \in \mathbb{F}_2[x]$ with `g.natDegree < minIrredDeg p` maps to a
unit in $\mathbb{R}_{p, 2^s} = \mathbb{F}_2[x]/\langle f_{p, 2^s}(x)\rangle$. -/
theorem isUnit_basePolyMk_of_natDegree_lt_minIrredDeg {p s : ℕ} {g : (ZMod 2)[X]}
    (hg0 : g ≠ 0) (hg_deg : g.natDegree < minIrredDeg p) :
    IsUnit (basePolyMk p (2 ^ s) g) := by
  rw [isUnit_basePolyMk_iff_isCoprime, allOneStepPoly_two_pow]
  exact (isCoprime_allOneStepPoly_one_of_natDegree_lt hg0 hg_deg).pow_right

/-- Degree (`WithBot ℕ`) variant of `isUnit_basePolyMk_of_natDegree_lt_minIrredDeg`. -/
theorem isUnit_basePolyMk_of_degree_lt_minIrredDeg {p s : ℕ} {g : (ZMod 2)[X]}
    (hg0 : g ≠ 0) (hg_deg : g.degree < (minIrredDeg p : WithBot ℕ)) :
    IsUnit (basePolyMk p (2 ^ s) g) := by
  refine isUnit_basePolyMk_of_natDegree_lt_minIrredDeg hg0 ?_
  rw [degree_eq_natDegree hg0] at hg_deg
  exact WithBot.coe_lt_coe.mp hg_deg

/-- Over $\mathbb{F}_2[x]$, for odd $p$ and $\tau \ge 0$, $x^\tau + 1$ maps to a unit in
$\mathbb{R}_{p,\tau}$. -/
theorem isUnit_basePolyMk_X_pow_add_one {p : ℕ} (hp : Odd p) (τ : ℕ) :
    IsUnit (basePolyMk p τ (X ^ τ + 1)) :=
  (isUnit_basePolyMk_iff_isCoprime p τ _).mpr (isCoprime_X_pow_add_one_allOneStepPoly hp τ)

/-- For odd $p$, $\tau = 2^s$, $i \ge 1$, and any $q \in \mathbb{R}$ whose image in
$\mathbb{R}_{p,\tau}$ is a unit, $a = (1 + x^\tau)^i \cdot q$ satisfies
$\gcd(\mathrm{auxToPoly}(a), x^{p\tau} + 1) = x^\tau + 1$. -/
theorem gcd_auxToPoly_mul_one_add_X_pow_eq {p τ i : ℕ} (hp : Odd p) (hτ : 0 < τ) (hi : 1 ≤ i)
    {q : TauCeti.BinaryCyclicRing (p * τ)} (hq : IsUnit (modBaseRingHom p τ q)) :
    gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩
        (Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
          ((1 + X ^ τ) ^ i) * q))
        (X ^ (p * τ) + 1) =
      X ^ τ + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩
  let d : TauCeti.BinaryCyclicRing (p * τ) :=
    Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) (X ^ τ + 1)
  have h1 : ((1 + X ^ τ : (ZMod 2)[X]) ^ (k + 1)) = (X ^ τ + 1) * (1 + X ^ τ) ^ k := by
    rw [pow_succ', add_comm 1 (X ^ τ)]
  have hmul :
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) ((1 + X ^ τ) ^ (k + 1)) *
          q =
        d * (Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
          ((1 + X ^ τ) ^ k) * q) := by
    rw [h1, map_mul, mul_assoc]
  rw [hmul]
  refine gcd_auxToPoly_mul_shift_eq_of_isUnit hp hτ ?_
  simp only [map_mul, map_pow, modBaseRingHom_mk, add_comm 1 (X ^ τ)]
  exact ((isUnit_basePolyMk_X_pow_add_one hp τ).pow k).mul hq

/-! ### Commutative-ring Cauchy determinant and identity-block reduction -/

/-- General Cauchy-type matrix over any ring with supplied entries `g i j`. -/
def cauchyRingMatrix {R : Type*} {n : ℕ} (g : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of g

/-- Defining equation for `cauchyRingMatrix`. -/
theorem cauchyRingMatrix_def {R : Type*} {n : ℕ} (g : Fin n → Fin n → R) :
    cauchyRingMatrix g = Matrix.of g := by rfl

@[simp, grind =]
theorem cauchyRingMatrix_apply {R : Type*} {n : ℕ} (g : Fin n → Fin n → R) (i j : Fin n) :
    cauchyRingMatrix g i j = g i j := by rfl

private theorem det_cauchyRingMatrix_succ_step {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin (n + 1) → R) (g : Fin (n + 1) → Fin (n + 1) → R)
    (hg : ∀ i j, g i j * (x i + y j) = 1) :
    (cauchyRingMatrix g).det =
      g 0 0 * (∏ r : Fin n, (x 0 - x r.succ) * g r.succ 0) *
        (∏ s : Fin n, (y 0 - y s.succ) * g 0 s.succ) *
        (cauchyRingMatrix (fun r s : Fin n ↦ g r.succ s.succ)).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := cauchyRingMatrix g
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun k j ↦ if k = j then 1 else if k = 0 then -((x 0 + y 0) * g 0 j) else 0
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L, hne, hj0]
  have hU_tri : U.IsUpperTriangular := fun k j hkj ↦ by
    have hne : k ≠ j := ne_of_gt hkj
    have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hkj)
    simp [U, hne, hk0]
  have hL_det : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L hL_tri]; simp [L]
  have hU_det : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU_tri]; simp [U]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L * M
  have hA_zero : ∀ j : Fin (n + 1), A 0 j = g 0 j := fun j ↦ by
    dsimp only [A]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [L, M]
    · intro k _ hk; simp [L, hk, hk.symm]
    · simp
  have hA_succ : ∀ (r : Fin n) (j : Fin (n + 1)),
      A r.succ j = (x 0 - x r.succ) * g r.succ j * g 0 j := fun r j ↦ by
    dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
    simp only [L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, M, cauchyRingMatrix_apply,
      neg_one_mul, one_mul]
    have h1 := hg 0 j
    have h2 := hg r.succ j
    linear_combination -(g r.succ j * h1) + g 0 j * h2
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A * U
  have hB_det : B.det = M.det := by simp [B, A, Matrix.det_mul, hL_det, hU_det]
  have hB_zero_zero : B 0 0 = g 0 0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [U, hA_zero]
    · intro k _ hk; simp [U, hk]
    · simp
  have hB_zero_succ : ∀ s : Fin n, B 0 s.succ = 0 := fun s ↦ by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
    simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hA_zero, mul_one]
    have h00 := hg 0 0
    linear_combination -(g 0 s.succ) * h00
  have hB_succ_succ : ∀ r s : Fin n,
      B r.succ s.succ =
        ((x 0 - x r.succ) * g r.succ 0) * (((y 0 - y s.succ) * g 0 s.succ) * g r.succ s.succ) :=
    fun r s ↦ by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
    simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hA_succ, mul_one]
    have h00 := hg 0 0
    have hrs := hg r.succ s.succ
    have hr0 := hg r.succ 0
    linear_combination
      (-(x 0 - x r.succ) * g r.succ 0 * g 0 s.succ) * h00 +
      ((x 0 - x r.succ) * g r.succ 0 * g 0 s.succ) * hrs -
      ((x 0 - x r.succ) * g 0 s.succ * g r.succ s.succ) * hr0
  let B₁ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun r s ↦ ((y 0 - y s.succ) * g 0 s.succ) * g r.succ s.succ
  have hsub : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun r s ↦ ((x 0 - x r.succ) * g r.succ 0) * B₁ r s := by
    ext r s; exact hB_succ_succ r s
  have hdet_B₁ : B₁.det =
      (∏ s : Fin n, (y 0 - y s.succ) * g 0 s.succ) *
        (cauchyRingMatrix (fun r s : Fin n ↦ g r.succ s.succ)).det := by
    have hB₁_eq : B₁ = Matrix.of fun r s ↦ ((y 0 - y s.succ) * g 0 s.succ) *
        (cauchyRingMatrix (fun r s : Fin n ↦ g r.succ s.succ)) r s := rfl
    rw [hB₁_eq]
    simpa [mul_comm] using
      Matrix.det_mul_row (fun s ↦ (y 0 - y s.succ) * g 0 s.succ)
        (cauchyRingMatrix (fun r s : Fin n ↦ g r.succ s.succ))
  have hdet_B : B.det = g 0 0 * (B.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [hB_zero_zero, Fin.succAbove_zero]
    · intro j _ hj; obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp [hB_zero_succ s]
    · simp
  have hdet_sub : (B.submatrix Fin.succ Fin.succ).det =
      (∏ r : Fin n, (x 0 - x r.succ) * g r.succ 0) * B₁.det := by
    rw [hsub]
    simpa [mul_comm] using
      Matrix.det_mul_column (fun r ↦ (x 0 - x r.succ) * g r.succ 0) B₁
  rw [← hB_det, hdet_B, hdet_sub, hdet_B₁]
  ring

/-- **Commutative-ring Cauchy determinant formula**: whenever `g i j * (x i + y j) = 1` in a
commutative ring `R`,
`(cauchyRingMatrix g).det = (∏ i, ∏ j ∈ Ioi i, (x i - x j) * (y i - y j)) * ∏ i, ∏ j, g i j`.
-/
theorem det_cauchyRingMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → R) (g : Fin n → Fin n → R) (hg : ∀ i j, g i j * (x i + y j) = 1) :
    (cauchyRingMatrix g).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y i - y j)) *
        (∏ i : Fin n, ∏ j : Fin n, g i j) := by
  induction n with
  | zero => simp [cauchyRingMatrix_def]
  | succ n ih =>
    rw [det_cauchyRingMatrix_succ_step x y g hg,
      ih (fun r ↦ x r.succ) (fun s ↦ y s.succ) (fun r s ↦ g r.succ s.succ)
        (fun r s ↦ hg r.succ s.succ)]
    have hnum :
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x i - x j) * (y i - y j)) =
          (∏ r : Fin n, (x 0 - x r.succ)) * (∏ s : Fin n, (y 0 - y s.succ)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (x i.succ - x j.succ) * (y i.succ - y j.succ)) := by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_mul_distrib]
      simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, mul_assoc]
    have hprod_g :
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i j) =
          g 0 0 * (∏ r : Fin n, g r.succ 0) * (∏ s : Fin n, g 0 s.succ) *
            (∏ r : Fin n, ∏ s : Fin n, g r.succ s.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hnum, hprod_g, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring

/-- Invertibility criterion for commutative-ring Cauchy matrices: if `g i j * (x i + y j) = 1`,
`IsUnit (x i - x j)` for `i < j`, and `IsUnit (y i - y j)` for `i < j`, then
`IsUnit (cauchyRingMatrix g).det`. -/
theorem isUnit_det_cauchyRingMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → R) (g : Fin n → Fin n → R) (hg : ∀ i j, g i j * (x i + y j) = 1)
    (hx : ∀ i j : Fin n, i < j → IsUnit (x i - x j))
    (hy : ∀ i j : Fin n, i < j → IsUnit (y i - y j)) :
    IsUnit (cauchyRingMatrix g).det := by
  rw [det_cauchyRingMatrix x y g hg]
  refine IsUnit.mul ?_ ?_
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [IsUnit.prod_iff]
    intro j hj
    have hij := Finset.mem_Ioi.mp hj
    exact (hx i j hij).mul (hy i j hij)
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [IsUnit.prod_univ_iff]
    intro j
    exact isUnit_iff_exists_inv.mpr ⟨x i + y j, hg i j⟩

private lemma isUnit_det_of_blockLowerTriangular {R : Type*} [CommRing R] {r ℓ : ℕ}
    {ι : Type*} [DecidableEq ι]
    (M : Matrix (Fin r) (Fin r) R) (eRow eCol : Fin ℓ ⊕ ι ≃ Fin r)
    (hUR : ∀ (a : Fin ℓ) (s : ι), M (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0)
    (hLR : ∀ (t s : ι), M (eRow (Sum.inr t)) (eCol (Sum.inr s)) = if t = s then 1 else 0) :
    IsUnit M.det ↔
      IsUnit (Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b))).det := by
  have _ : Finite ι := Finite.of_injective (fun s ↦ eRow (Sum.inr s))
    (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype ι := Fintype.ofFinite ι
  let V : Matrix (Fin ℓ) (Fin ℓ) R :=
    Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b))
  let C : Matrix ι (Fin ℓ) R :=
    Matrix.of fun t b ↦ M (eRow (Sum.inr t)) (eCol (Sum.inl b))
  have hsub : M.submatrix eRow eCol = Matrix.fromBlocks V 0 C 1 := by
    ext (a | t) (b | s)
    · simp [V]
    · simp [hUR a s]
    · simp [C]
    · simp [hLR t s, Matrix.one_apply]
  let σ : Equiv.Perm (Fin ℓ ⊕ ι) := eCol.trans eRow.symm
  have hperm : M.submatrix eRow eCol = (M.submatrix eRow eRow).submatrix id σ := by
    ext i j; simp [σ]
  have hdet_sub : (M.submatrix eRow eCol).det = (Equiv.Perm.sign σ : R) * M.det := by
    rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have hdet_blk : (M.submatrix eRow eCol).det = V.det := by
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hsign : IsUnit ((Equiv.Perm.sign σ : ℤ) : R) :=
    (Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom R)
  calc
    IsUnit M.det ↔ IsUnit ((Equiv.Perm.sign σ : R) * M.det) := (hsign.mul_left_iff).symm
    _ ↔ IsUnit (M.submatrix eRow eCol).det := by rw [hdet_sub]
    _ ↔ IsUnit V.det := by rw [hdet_blk]

/-- Reduction of any $r \times r$ column minor of a horizontally concatenated matrix $[A \mid B]$
where $B$ has columns consisting of distinct standard basis vectors $e_{\rho(k)}$ to a square
minor of $A$. -/
theorem isUnit_det_appendIdentity_submatrix {R : Type*} [CommRing R] {r n₁ n₂ : ℕ}
    (M : Matrix (Fin r) (Fin (n₁ + n₂)) R)
    (colRow : Fin (n₁ + n₂) → Option (Fin r))
    (hcol_none : ∀ j : Fin (n₁ + n₂), j.1 < n₁ ↔ (colRow j).isNone = true)
    (hcol_inj : ∀ j₁ j₂ i₀, colRow j₁ = some i₀ → colRow j₂ = some i₀ → j₁ = j₂)
    (hbasis : ∀ j i₀, colRow j = some i₀ → ∀ i : Fin r, M i j = if i = i₀ then 1 else 0)
    (hminor : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r →
      ∀ (rowEmb : Fin ℓ ↪ Fin r) (colEmb : Fin ℓ ↪ Fin n₁),
        IsUnit (Matrix.of fun a b ↦ M (rowEmb a) ⟨(colEmb b).1, by omega⟩).det)
    (f : Fin r ↪ Fin (n₁ + n₂)) :
    IsUnit (M.submatrix id f).det := by
  classical
  let S_L : Finset (Fin r) := Finset.univ.filter fun t ↦ (colRow (f t)).isNone
  let S_R : Finset (Fin r) := Finset.univ.filter fun t ↦ (colRow (f t)).isSome
  let ℓ : ℕ := S_L.card
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rw [Finset.mem_filter] at htL htR
    cases hopt : colRow (f t) <;> simp [hopt] at htL htR
  have hunion : S_L ∪ S_R = Finset.univ := by
    ext t; dsimp only [S_L, S_R]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases colRow (f t) <;> simp
  have hℓ_le : ℓ ≤ r := by
    calc
      ℓ = S_L.card := rfl
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ S_L
      _ = r := Fintype.card_fin r
  have hSR_card : S_R.card = r - ℓ := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have hL : S_L.card = ℓ := rfl
    omega
  let eLCol : Fin ℓ ≃ S_L := (S_L.equivFinOfCardEq rfl).symm
  let eRCol : Fin (r - ℓ) ≃ S_R := (S_R.equivFinOfCardEq hSR_card).symm
  let toCol : Fin ℓ ⊕ Fin (r - ℓ) → Fin r :=
    Sum.elim (fun b ↦ (eLCol b).1) (fun s ↦ (eRCol s).1)
  have htoCol_inj : Function.Injective toCol := by
    rintro (b₁ | s₁) (b₂ | s₂) h
    · exact congrArg Sum.inl (eLCol.injective (Subtype.ext h))
    · have h' : (eLCol b₁).1 = (eRCol s₂).1 := h
      exfalso; exact (Finset.disjoint_left.mp hdisj) (eLCol b₁).2 (h' ▸ (eRCol s₂).2)
    · have h' : (eRCol s₁).1 = (eLCol b₂).1 := h
      exfalso; exact (Finset.disjoint_left.mp hdisj) (h' ▸ (eLCol b₂).2) (eRCol s₁).2
    · exact congrArg Sum.inr (eRCol.injective (Subtype.ext h))
  have htoCol_bij : Function.Bijective toCol := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨htoCol_inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  let eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r := Equiv.ofBijective toCol htoCol_bij
  let rightRow : Fin (r - ℓ) → Fin r := fun s ↦
    (colRow (f (eRCol s).1)).get (Finset.mem_filter.mp (eRCol s).2).2
  have hrightRow_eq : ∀ s : Fin (r - ℓ),
      colRow (f (eCol (Sum.inr s))) = some (rightRow s) := fun s ↦ by
    change colRow (f (eRCol s).1) = some (rightRow s)
    exact (Option.some_get (Finset.mem_filter.mp (eRCol s).2).2).symm
  have hrightRow_inj : Function.Injective rightRow := fun s₁ s₂ hs ↦ by
    have h1 := hrightRow_eq s₁
    have h2 := hrightRow_eq s₂
    rw [hs] at h1
    exact eRCol.injective (Subtype.ext (f.injective (hcol_inj _ _ _ h1 h2)))
  let R_rows : Finset (Fin r) := Finset.univ.image rightRow
  have hR_rows_card : R_rows.card = r - ℓ := by
    rw [Finset.card_image_of_injective _ hrightRow_inj, Finset.card_univ, Fintype.card_fin]
  let L_rows : Finset (Fin r) := Finset.univ \ R_rows
  have hL_rows_card : L_rows.card = ℓ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR_rows_card]
    omega
  let eLRow : Fin ℓ ≃ L_rows := (L_rows.equivFinOfCardEq hL_rows_card).symm
  let toRow : Fin ℓ ⊕ Fin (r - ℓ) → Fin r := Sum.elim (fun a ↦ (eLRow a).1) rightRow
  have htoRow_inj : Function.Injective toRow := by
    rintro (a₁ | s₁) (a₂ | s₂) h
    · exact congrArg Sum.inl (eLRow.injective (Subtype.ext h))
    · have h' : (eLRow a₁).1 = rightRow s₂ := h
      exfalso
      exact (Finset.mem_sdiff.mp (eLRow a₁).2).2
        (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₂))
    · have h' : (eLRow a₂).1 = rightRow s₁ := h.symm
      exfalso
      exact (Finset.mem_sdiff.mp (eLRow a₂).2).2
        (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₁))
    · exact congrArg Sum.inr (hrightRow_inj h)
  have htoRow_bij : Function.Bijective toRow := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨htoRow_inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  let eRow : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r := Equiv.ofBijective toRow htoRow_bij
  have hUR : ∀ (a : Fin ℓ) (s : Fin (r - ℓ)),
      (M.submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0 := fun a s ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hrightRow_eq s)]
    have hne : eRow (Sum.inl a) ≠ rightRow s := fun h ↦ by
      have h' := eRow.injective (h.trans (show rightRow s = eRow (Sum.inr s) from rfl))
      cases h'
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
  have hLR : ∀ (t s : Fin (r - ℓ)),
      (M.submatrix id f) (eRow (Sum.inr t)) (eCol (Sum.inr s)) = if t = s then 1 else 0 :=
    fun t s ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hrightRow_eq s)]
    have heq : eRow (Sum.inr t) = rightRow s ↔ t = s :=
      ⟨fun h ↦ hrightRow_inj h, fun h ↦ by subst h; rfl⟩
    simp [heq]
  rw [isUnit_det_of_blockLowerTriangular (M.submatrix id f) eRow eCol hUR hLR]
  by_cases hℓ0 : ℓ = 0
  · have _ : IsEmpty (Fin ℓ) := ⟨fun a ↦ by have := a.2; omega⟩
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    let rowEmb : Fin ℓ ↪ Fin r :=
      ⟨fun a ↦ eRow (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (eRow.injective h)⟩
    let colEmbFun : Fin ℓ → Fin n₁ := fun b ↦
      ⟨(f (eCol (Sum.inl b))).1, (hcol_none (f (eCol (Sum.inl b)))).mpr
        (Finset.mem_filter.mp (eLCol b).2).2⟩
    let colEmb : Fin ℓ ↪ Fin n₁ := ⟨colEmbFun, fun b₁ b₂ h ↦ by
      have hv := congrArg Fin.val h
      exact Sum.inl.inj (eCol.injective (f.injective (Fin.ext hv)))⟩
    have hmat_eq :
        (Matrix.of fun a b ↦ (M.submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inl b))) =
          Matrix.of fun a b ↦ M (rowEmb a) ⟨(colEmb b).1, by omega⟩ := by
      ext a b; rfl
    rw [hmat_eq]
    exact hminor ℓ hℓ_pos hℓ_le rowEmb colEmb

end Papers.arxiv_2310_08271
