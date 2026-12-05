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

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import Papers.arxiv_2308_10387.YokonumaRelations

/-!
# Symmetrizing Trace Form on the Modified Ariki-Koike Algebra

This module formalizes Section 4 (`main.tex:1420-1777`, excluding commented-out text) of Kim-Kim
(`arXiv:2308.10387`) over an arbitrary commutative ring $R$ with $q \in R^\times$ and invertible
Vandermonde determinant $\Delta = \prod_{i > j} (u_i - u_j) \in R^\times$:

- The $R$-linear trace functional $\tau : \mathcal{H}_{n,r} \to R$ (`tau`), its evaluation on
  monomials and univariate polynomial evaluations modulo the nodal polynomial
  $\prod_{m=1}^r (X - u_m)$ (`nodalPoly`, `tau_aeval_t`, `tau_aeval_t_indep`), and its
  factorization on commuting univariate polynomial products (`tau_prod_aeval_t`).
- **Lemma 4.1**: $\tau(a g_w g_{w'}) = \delta_{w^{-1}, w'} \tau(a)$ for
  $a \in R[t_1, \ldots, t_n]$ and $\tau(g_w g_{w'}) = \delta_{w', w^{-1}}$
  (`tau_poly_mul_gw_mul_gw`, `tau_gw_mul_gw`).
- **Corollary 4.2**: $\mathfrak{S}(n)$-invariance of $\tau$ on $R[t_1, \ldots, t_n]$
  (`tau_symNPolyAction`) and symmetry $\tau(xy) = \tau(yx)$ (`tau_mul_comm`).
- **Lemma 4.4**: complete homogeneous symmetric polynomial evaluations
  (`hsymmVal`), Newton's identity (`sum_range_neg_one_pow_mul_esymmVal_mul_hsymmVal`), and
  $\tau(t_i^{r+s}) = (-1)^{r+1} \sigma_r h_s$ for all $s \in \mathbb{N}$ (`tau_t_pow_add`).
- **Lemma 4.5**: orthogonality of powers $t_i^c$ against the dual
  polynomial sums (`tau_t_pow_mul_dualSum`).
- **Proposition 4.6** and **Corollary 4.7**: when
  $\sigma_r = u_1 \cdots u_r \in R^\times$ (equivalently $u_1, \ldots, u_r \in R^\times$),
  explicit dual basis elements (`tPowDual`, `gMonomialDualVec`, `gMonomialDualBasis`),
  biorthogonality (`tau_gMonomialBasis_mul_dual`), and the conclusion that $\tau$ is a symmetric
  Frobenius functional (`tau_isSymmetricFrobeniusFunctional`).

## Source correspondence

- `arXiv:2308.10387`, Section 4 (`main.tex:1420-1777`, excluding `\begin{comment}` blocks):
  `\label{eq:indep_i}`, Lemma 4.1, Corollary 4.2, Lemma 4.4, Lemma 4.5, Proposition 4.6,
  Corollary 4.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial TauCeti TauCeti.BraidGroup

section TraceFunctional

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- The $R$-linear trace functional $\tau : \mathcal{H}_{n,r} \to R$ sending the basis element
$t_1^{c_1} \cdots t_n^{c_n} g_w$ to $1$ if $w = 1$ and $c_1 = \cdots = c_n = 0$, and to $0$
otherwise. -/
noncomputable def tau (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    ModifiedArikiKoikeAlgebra R q u hΔ n →ₗ[R] R :=
  (gMonomialBasis q u hΔ n).constr R fun x ↦
    if x.2 = 1 ∧ ∀ i : Fin n, (x.1 i : ℕ) = 0 then 1 else 0

theorem tau_def (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    tau q u hΔ n = (gMonomialBasis q u hΔ n).constr R fun x ↦
      if x.2 = 1 ∧ ∀ i : Fin n, (x.1 i : ℕ) = 0 then 1 else 0 := by
  rfl

/-- Value of the trace functional $\tau$ on a monomial basis element
$t_1^{c_1} \cdots t_n^{c_n} g_w$. -/
@[simp]
theorem tau_gMonomialBasis [NeZero r] (c : Fin n → Fin r) (w : Equiv.Perm (Fin n)) :
    tau q u hΔ n (tMonomial q u hΔ c * gw q u hΔ w) = if w = 1 ∧ c = 0 then 1 else 0 := by
  rw [← gMonomialBasis_apply (q := q) (u := u) (hΔ := hΔ) (c, w), tau_def,
    Module.Basis.constr_basis]
  have hiff : (w = 1 ∧ ∀ i : Fin n, (c i : ℕ) = 0) ↔ (w = 1 ∧ c = 0) := by
    refine and_congr_right fun _ ↦ ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ ?_⟩
    simp [h]
  simp only [hiff]

/-- Value of the trace functional $\tau$ on a polynomial monomial $t_1^{c_1} \cdots t_n^{c_n}$. -/
@[simp]
theorem tau_tMonomial [NeZero r] (c : Fin n → Fin r) :
    tau q u hΔ n (tMonomial q u hΔ c) = if c = 0 then 1 else 0 := by
  have h := tau_gMonomialBasis (q := q) (u := u) (hΔ := hΔ) c 1
  simpa using h

/-- Normalization $\tau(1) = 1$ for $r \ge 1$. -/
@[simp]
theorem tau_one [NeZero r] : tau q u hΔ n 1 = 1 := by
  have h := tau_tMonomial (q := q) (u := u) (hΔ := hΔ) (0 : Fin n → Fin r)
  simpa [show (0 : Fin n → Fin r) = fun _ : Fin n ↦ (0 : Fin r) from rfl] using h

/-- For $0 \le c < r$, the trace of $t_i^c$ is $1$ if $c = 0$ and $0$ otherwise. -/
theorem tau_t_pow_of_lt [NeZero r] (i : Fin n) {c : ℕ} (hc : c < r) :
    tau q u hΔ n (t q u hΔ i ^ c) = if c = 0 then 1 else 0 := by
  let e : Fin n → Fin r := Function.update (0 : Fin n → Fin r) i ⟨c, hc⟩
  have ht : tMonomial q u hΔ e = t q u hΔ i ^ c := by
    rw [tMonomial_def]
    have hprod : (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (e j : ℕ)) =
        MvPolynomial.X i ^ c := by
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ hji
        simp [e, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hprod, map_pow, polyEvalHom_X]
  rw [← ht, tau_tMonomial]
  have he : e = 0 ↔ c = 0 := by
    constructor
    · intro h0
      have hi := congrFun h0 i
      simpa [e, Fin.ext_iff] using hi
    · intro hc0
      funext j
      by_cases hji : j = i
      · subst hji
        ext
        simp [e, hc0]
      · simp [e, hji]
  simp only [he]

/-- The monic nodal polynomial $\prod_{m=1}^r (X - u_m) \in R[X]$. -/
noncomputable def nodalPoly (u : Fin r → R) : R[X] :=
  ∏ m : Fin r, (Polynomial.X - Polynomial.C (u m))

theorem nodalPoly_def (u : Fin r → R) :
    nodalPoly u = ∏ m : Fin r, (Polynomial.X - Polynomial.C (u m)) := by
  rfl

/-- The nodal polynomial $\prod_{m=1}^r (X - u_m)$ is monic. -/
theorem monic_nodalPoly (u : Fin r → R) : (nodalPoly u).Monic := by
  rw [nodalPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (u m)

/-- Over a nontrivial commutative ring, the nodal polynomial has degree $r$. -/
theorem natDegree_nodalPoly [Nontrivial R] (u : Fin r → R) : (nodalPoly u).natDegree = r := by
  rw [nodalPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (u m)]
  simp

/-- The degree of the nodal polynomial is at most $r$ over any commutative ring. -/
theorem degree_nodalPoly_le (u : Fin r → R) : (nodalPoly u).degree ≤ r := by
  nontriviality R
  rw [Polynomial.degree_eq_natDegree (monic_nodalPoly u).ne_zero, natDegree_nodalPoly]

/-- Evaluating the nodal polynomial at $t_i$ yields $0$. -/
theorem aeval_nodalPoly_t (i : Fin n) :
    Polynomial.aeval (t q u hΔ i) (nodalPoly u) = 0 :=
  aeval_prod_X_sub_C_t i

/-- Evaluating $f \in R[X]$ at $t_i$ depends only on the remainder $f \bmod \prod_m (X - u_m)$. -/
theorem aeval_t_eq_modByMonic (i : Fin n) (f : R[X]) :
    Polynomial.aeval (t q u hΔ i) f = Polynomial.aeval (t q u hΔ i) (f %ₘ nodalPoly u) := by
  have hdiv := Polynomial.modByMonic_add_div f (nodalPoly u)
  have heval := congrArg (Polynomial.aeval (t q u hΔ i)) hdiv
  rw [map_add, map_mul, aeval_nodalPoly_t, zero_mul, add_zero] at heval
  exact heval.symm

/-- The trace of $f(t_i)$ equals the trace of $(f \bmod \prod_m (X - u_m))(t_i)$. -/
theorem tau_aeval_t_eq_modByMonic (i : Fin n) (f : R[X]) :
    tau q u hΔ n (Polynomial.aeval (t q u hΔ i) f) =
      tau q u hΔ n (Polynomial.aeval (t q u hΔ i) (f %ₘ nodalPoly u)) := by
  rw [aeval_t_eq_modByMonic]

/-- The trace of $f(t_i)$ equals the constant term of $f \bmod \prod_{m=1}^r (X - u_m)$. -/
theorem tau_aeval_t [NeZero r] (i : Fin n) (f : R[X]) :
    tau q u hΔ n (Polynomial.aeval (t q u hΔ i) f) = (f %ₘ nodalPoly u).coeff 0 := by
  rw [tau_aeval_t_eq_modByMonic]
  have hsum := Polynomial.sum_modByMonic_coeff (p := f) (monic_nodalPoly u)
    (degree_nodalPoly_le u)
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single (0 : Fin r)]
  · rw [Fin.val_zero, Polynomial.aeval_monomial, pow_zero, ← Algebra.smul_def, map_smul,
      tau_one, smul_eq_mul, mul_one]
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, tau_t_pow_of_lt i k.isLt]
    simp [hk0]
  · intro hmem
    exact absurd (Finset.mem_univ 0) hmem

/-- For any univariate polynomial $f \in R[X]$, $\tau(f(t_i))$ is independent of the index $i$. -/
theorem tau_aeval_t_indep [NeZero r] (i j : Fin n) (f : R[X]) :
    tau q u hΔ n (Polynomial.aeval (t q u hΔ i) f) =
      tau q u hΔ n (Polynomial.aeval (t q u hΔ j) f) := by
  rw [tau_aeval_t, tau_aeval_t]

private theorem list_prod_coe_polySubalgebra (a : Fin n → ↥(polySubalgebra q u hΔ n)) :
    ((List.finRange n).map fun i ↦ (a i : ModifiedArikiKoikeAlgebra R q u hΔ n)).prod =
      ((∏ i : Fin n, a i : ↥(polySubalgebra q u hΔ n)) :
        ModifiedArikiKoikeAlgebra R q u hΔ n) := by
  have hfin : (∏ i : Fin n, a i) = ((List.finRange n).map a).prod := by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext i
    simp
  rw [hfin]
  change _ = (polySubalgebra q u hΔ n).val ((List.finRange n).map a).prod
  rw [map_list_prod, List.map_map]
  rfl

private theorem prod_tSub_pow_coe (c : Fin n → Fin r) :
    ((∏ i : Fin n,
        (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ : ↥(polySubalgebra q u hΔ n)) ^ (c i : ℕ) :
        ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      tMonomial q u hΔ c := by
  rw [← list_prod_coe_polySubalgebra, tMonomial_eq_list_prod]
  congr 1

/-- Factorization of $\tau$ on products of univariate polynomials in the commuting generators:
$\tau(f_1(t_1) \cdots f_n(t_n)) = \prod_{i=1}^n \tau(f_i(t_i))$. -/
theorem tau_prod_aeval_t [NeZero r] (f : Fin n → R[X]) :
    tau q u hΔ n (((List.finRange n).map fun i ↦ Polynomial.aeval (t q u hΔ i) (f i)).prod) =
      ∏ i : Fin n, tau q u hΔ n (Polynomial.aeval (t q u hΔ i) (f i)) := by
  let g : Fin n → R[X] := fun i ↦ f i %ₘ nodalPoly u
  let aSub : Fin n → ↥(polySubalgebra q u hΔ n) := fun i ↦
    ⟨Polynomial.aeval (t q u hΔ i) (f i), aeval_t_mem_polySubalgebra i (f i)⟩
  have haSub_eq : ∀ i : Fin n, aSub i =
      ∑ k : Fin r, ((g i).coeff k) •
        (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ : ↥(polySubalgebra q u hΔ n)) ^ (k : ℕ) := by
    intro i
    apply Subtype.ext
    change Polynomial.aeval (t q u hΔ i) (f i) =
      (polySubalgebra q u hΔ n).val
        (∑ k : Fin r, ((g i).coeff k) •
          (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ : ↥(polySubalgebra q u hΔ n)) ^ (k : ℕ))
    rw [aeval_t_eq_modByMonic]
    have hsum := Polynomial.sum_modByMonic_coeff (p := f i) (monic_nodalPoly u)
      (degree_nodalPoly_le u)
    conv_lhs => rw [← hsum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.aeval_monomial, Algebra.smul_def, g]
  have hprod_eq :
      ((List.finRange n).map fun i ↦ Polynomial.aeval (t q u hΔ i) (f i)).prod =
        ∑ c : Fin n → Fin r, (∏ i : Fin n, (g i).coeff (c i)) • tMonomial q u hΔ c := by
    change ((List.finRange n).map fun i ↦
        (aSub i : ModifiedArikiKoikeAlgebra R q u hΔ n)).prod = _
    rw [list_prod_coe_polySubalgebra]
    have hexp : (∏ i : Fin n, aSub i) =
        ∑ c : Fin n → Fin r, (∏ i : Fin n, (g i).coeff (c i)) •
          ∏ i : Fin n,
            (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ : ↥(polySubalgebra q u hΔ n)) ^ (c i : ℕ) := by
      simp_rw [haSub_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [Algebra.smul_def]
      rw [Finset.prod_mul_distrib, ← map_prod]
    rw [hexp]
    change (polySubalgebra q u hΔ n).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul]
    exact congrArg (_ • ·) (prod_tSub_pow_coe c)
  rw [hprod_eq, map_sum]
  rw [Finset.sum_eq_single (0 : Fin n → Fin r)]
  · rw [map_smul, tau_tMonomial]
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [tau_aeval_t]
    rfl
  · intro c _ hc
    rw [map_smul, tau_tMonomial]
    simp [hc]
  · intro hmem
    exact absurd (Finset.mem_univ 0) hmem

end TraceFunctional

section TraceSymmetry

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

private theorem polySubalgebra_eq_sum_tMonomial (a : ↥(polySubalgebra q u hΔ n)) :
    (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      ∑ c : Fin n → Fin r, (polyMonomialBasis q u hΔ n).repr a c • tMonomial q u hΔ c := by
  have h := congrArg (polySubalgebra q u hΔ n).val ((polyMonomialBasis q u hΔ n).sum_repr a).symm
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [map_smul]
  exact congrArg (_ • ·) (coe_polyMonomialBasis_apply c)

/-- Value of $\tau(a g_w)$ for $a \in R[t_1, \ldots, t_n]$ and $w \in \mathfrak{S}(n)$. -/
theorem tau_poly_mul_gw [NeZero r] (a : ↥(polySubalgebra q u hΔ n)) (w : Equiv.Perm (Fin n)) :
    tau q u hΔ n ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w) =
      if w = 1 then tau q u hΔ n a else 0 := by
  by_cases hw : w = 1
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
    rw [polySubalgebra_eq_sum_tMonomial a, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [smul_mul_assoc, map_smul, tau_gMonomialBasis]
    simp [hw]

/-- For every $a \in R[t_1, \ldots, t_n]$ and $w, w' \in \mathfrak{S}(n)$,
$\tau(a g_w g_{w'}) = \tau(a)$ if $w^{-1} = w'$ and $0$ otherwise. -/
theorem tau_poly_mul_gw_mul_gw [NeZero r] (a : ↥(polySubalgebra q u hΔ n))
    (w w' : Equiv.Perm (Fin n)) :
    tau q u hΔ n ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w * gw q u hΔ w') =
      if w⁻¹ = w' then tau q u hΔ n a else 0 := by
  let cs := permCoxeterSystem n
  suffices h : ∀ l : ℕ, ∀ (w : Equiv.Perm (Fin n)), cs.length w = l →
      ∀ (a : ↥(polySubalgebra q u hΔ n)) (w' : Equiv.Perm (Fin n)),
        tau q u hΔ n ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w * gw q u hΔ w') =
          if w⁻¹ = w' then tau q u hΔ n a else 0 from
    h (cs.length w) w rfl a w'
  intro l
  induction l with
  | zero =>
    intro w hlen a w'
    have hw : w = 1 := cs.length_eq_zero_iff.mp hlen
    subst hw
    rw [gw_one, mul_one, inv_one, tau_poly_mul_gw]
    by_cases hw' : w' = 1
    · subst hw'; simp
    · have hw'' : (1 : Equiv.Perm (Fin n)) ≠ w' := Ne.symm hw'
      simp [hw', hw'']
  | succ l ih =>
    intro w hlen a w'
    have hw_ne : w ≠ 1 := fun h ↦ by simp [h] at hlen
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw_ne
    let v : Equiv.Perm (Fin n) := w * transposition i
    have hv_simp : v = w * cs.simple i := by
      simp [v, cs, permCoxeterSystem_simple]
    have hv_not : ¬cs.IsRightDescent v i := by
      rw [hv_simp]
      exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    have hv_len : cs.length v = l := by
      have h1 : cs.length (w * cs.simple i) + 1 = cs.length w := cs.isRightDescent_iff.mp hi
      rw [hv_simp]
      omega
    have hw_eq : v * transposition i = w := by
      simp only [v, mul_assoc, transposition_mul_self, mul_one]
    have hgw : gw q u hΔ w = gw q u hΔ v * g q u hΔ i := by
      rw [← hw_eq, gw_mul_g_of_not_isRightDescent hv_not]
    have hinv_iff : v⁻¹ = transposition i * w' ↔ w⁻¹ = w' := by
      have ht_inv : (transposition i)⁻¹ = transposition i :=
        inv_eq_iff_mul_eq_one.mpr (transposition_mul_self i)
      have hv_inv : v⁻¹ = transposition i * w⁻¹ := by
        simp only [v, mul_inv_rev, ht_inv]
      rw [hv_inv]
      exact ⟨fun h ↦ mul_left_cancel h, fun h ↦ congrArg (transposition i * ·) h⟩
    have hsplit :
        (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w * gw q u hΔ w' =
          ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ v) *
            (g q u hΔ i * gw q u hΔ w') := by
      rw [hgw]
      simp only [mul_assoc]
    rw [hsplit]
    by_cases hdesc : cs.IsLeftDescent w' i
    · rw [g_mul_gw_of_isLeftDescent hdesc, mul_add, mul_smul_comm, map_add, map_smul]
      have hterm1 :
          tau q u hΔ n
            ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ v *
              gw q u hΔ (transposition i * w')) =
            if w⁻¹ = w' then tau q u hΔ n a else 0 := by
        rw [ih v hv_len a (transposition i * w')]
        simp only [hinv_iff]
      have hne : v⁻¹ ≠ w' := by
        intro heq
        have hv_eq : v = w'⁻¹ := by rw [← inv_inv v, heq]
        have hr : cs.IsRightDescent v i := by
          rw [hv_eq]
          exact cs.isRightDescent_inv_iff.mpr hdesc
        exact hv_not hr
      have hterm2 :
          tau q u hΔ n
            ((a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ v *
              (e q u hΔ i * gw q u hΔ w')) = 0 := by
        have hreassoc :
            (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ v *
                (e q u hΔ i * gw q u hΔ w') =
              ((a * symNPolyAction q u hΔ n v (eSub q u hΔ i) : ↥(polySubalgebra q u hΔ n)) :
                  ModifiedArikiKoikeAlgebra R q u hΔ n) *
                gw q u hΔ v * gw q u hΔ w' := by
          rw [Subalgebra.coe_mul, ← coe_eSub i,
            mul_assoc (a : ModifiedArikiKoikeAlgebra R q u hΔ n), ← mul_assoc (gw q u hΔ v),
            gw_mul_poly v (eSub q u hΔ i), mul_assoc, mul_assoc, mul_assoc]
        rw [hreassoc, ih v hv_len (a * symNPolyAction q u hΔ n v (eSub q u hΔ i)) w']
        simp only [hne, ↓reduceIte]
      rw [hterm1, hterm2, smul_zero, add_zero]
    · rw [g_mul_gw_of_not_isLeftDescent hdesc, ih v hv_len a (transposition i * w')]
      simp only [hinv_iff]

/-- For $w, w' \in \mathfrak{S}(n)$, $\tau(g_w g_{w'}) = 1$ if $w' = w^{-1}$ and $0$ otherwise. -/
theorem tau_gw_mul_gw [NeZero r] (w w' : Equiv.Perm (Fin n)) :
    tau q u hΔ n (gw q u hΔ w * gw q u hΔ w') = if w' = w⁻¹ then 1 else 0 := by
  have h := tau_poly_mul_gw_mul_gw (q := q) (u := u) (hΔ := hΔ) 1 w w'
  rw [OneMemClass.coe_one, one_mul, tau_one] at h
  rw [h]
  simp only [eq_comm]

/-- The $\mathfrak{S}(n)$-action on $R[t_1, \ldots, t_n]$ permutes monomials by place
permutation:
$w \cdot (t_1^{c_1} \cdots t_n^{c_n}) = t_1^{c_{w^{-1}(1)}} \cdots t_n^{c_{w^{-1}(n)}}$. -/
theorem symNPolyAction_tMonomial (w : Equiv.Perm (Fin n)) (c : Fin n → Fin r) :
    ((symNPolyAction q u hΔ n w
        ⟨tMonomial q u hΔ c, tMonomial_mem_polySubalgebra c⟩ :
        ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      tMonomial q u hΔ (placePerm w c) := by
  have hsub : (⟨tMonomial q u hΔ c, tMonomial_mem_polySubalgebra c⟩ :
      ↥(polySubalgebra q u hΔ n)) =
      polyEvalSubalgebraHom q u hΔ n (∏ i : Fin n, MvPolynomial.X i ^ (c i : ℕ)) := by
    apply Subtype.ext
    rw [coe_polyEvalSubalgebraHom]
    exact tMonomial_def c
  rw [hsub, symNPolyAction_polyEvalSubalgebraHom, coe_polyEvalSubalgebraHom, tMonomial_def]
  congr 1
  rw [map_prod]
  refine (Equiv.prod_comp w⁻¹ fun i ↦ MvPolynomial.rename w
      ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (c i : ℕ))).symm.trans ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [placePerm_apply]

/-- The trace functional $\tau$ is invariant under the $\mathfrak{S}(n)$-action on
$R[t_1, \ldots, t_n]$. -/
theorem tau_symNPolyAction [NeZero r] (w : Equiv.Perm (Fin n))
    (a : ↥(polySubalgebra q u hΔ n)) :
    tau q u hΔ n (symNPolyAction q u hΔ n w a) = tau q u hΔ n a := by
  have hsum_a : a = ∑ c : Fin n → Fin r,
      (polyMonomialBasis q u hΔ n).repr a c •
        (⟨tMonomial q u hΔ c, tMonomial_mem_polySubalgebra c⟩ : ↥(polySubalgebra q u hΔ n)) := by
    have h := ((polyMonomialBasis q u hΔ n).sum_repr a).symm
    refine h.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    congr 1
    apply Subtype.ext
    exact coe_polyMonomialBasis_apply c
  conv_lhs => rw [hsum_a]
  conv_rhs => rw [hsum_a]
  change tau q u hΔ n ((polySubalgebra q u hΔ n).val _) =
    tau q u hΔ n ((polySubalgebra q u hΔ n).val _)
  rw [map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_smul]
  change (polyMonomialBasis q u hΔ n).repr a c •
      tau q u hΔ n ((symNPolyAction q u hΔ n w
        ⟨tMonomial q u hΔ c, tMonomial_mem_polySubalgebra c⟩ :
        ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
    (polyMonomialBasis q u hΔ n).repr a c • tau q u hΔ n (tMonomial q u hΔ c)
  rw [symNPolyAction_tMonomial, tau_tMonomial, tau_tMonomial]
  have h0 : placePerm w c = 0 ↔ c = 0 := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (w i)
      simpa [placePerm_apply] using hi
    · intro h
      funext i
      simp [placePerm_apply, h]
  simp only [h0]

/-- The linear functional $\tau$ is a trace form on $\mathcal{H}_{n,r}$: $\tau(xy) = \tau(yx)$
for all $x, y \in \mathcal{H}_{n,r}$. -/
theorem tau_mul_comm [NeZero r] (x y : ModifiedArikiKoikeAlgebra R q u hΔ n) :
    tau q u hΔ n (x * y) = tau q u hΔ n (y * x) := by
  let b := gMonomialBasis q u hΔ n
  have hx := (b.sum_repr x).symm
  have hy := (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  rw [Finset.sum_mul, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    map_smul, map_smul, smul_comm (b.repr y p') (b.repr x p)]
  congr 2
  rw [gMonomialBasis_apply, gMonomialBasis_apply]
  let ap : ↥(polySubalgebra q u hΔ n) := ⟨tMonomial q u hΔ p.1, tMonomial_mem_polySubalgebra p.1⟩
  let ap' : ↥(polySubalgebra q u hΔ n) :=
    ⟨tMonomial q u hΔ p'.1, tMonomial_mem_polySubalgebra p'.1⟩
  have hlhs :
      (tMonomial q u hΔ p.1 * gw q u hΔ p.2) * (tMonomial q u hΔ p'.1 * gw q u hΔ p'.2) =
        ((ap * symNPolyAction q u hΔ n p.2 ap' : ↥(polySubalgebra q u hΔ n)) :
            ModifiedArikiKoikeAlgebra R q u hΔ n) *
          gw q u hΔ p.2 * gw q u hΔ p'.2 := by
    rw [Subalgebra.coe_mul, mul_assoc (tMonomial q u hΔ p.1), ← mul_assoc (gw q u hΔ p.2),
      gw_mul_poly p.2 ap', ← mul_assoc (tMonomial q u hΔ p.1), ← mul_assoc]
  have hrhs :
      (tMonomial q u hΔ p'.1 * gw q u hΔ p'.2) * (tMonomial q u hΔ p.1 * gw q u hΔ p.2) =
        ((ap' * symNPolyAction q u hΔ n p'.2 ap : ↥(polySubalgebra q u hΔ n)) :
            ModifiedArikiKoikeAlgebra R q u hΔ n) *
          gw q u hΔ p'.2 * gw q u hΔ p.2 := by
    rw [Subalgebra.coe_mul, mul_assoc (tMonomial q u hΔ p'.1), ← mul_assoc (gw q u hΔ p'.2),
      gw_mul_poly p'.2 ap, ← mul_assoc (tMonomial q u hΔ p'.1), ← mul_assoc]
  rw [hlhs, hrhs, tau_poly_mul_gw_mul_gw, tau_poly_mul_gw_mul_gw]
  by_cases hinv : p.2⁻¹ = p'.2
  · have hinv' : p'.2⁻¹ = p.2 := by rw [← hinv, inv_inv]
    simp only [hinv, hinv', ↓reduceIte]
    rw [← tau_symNPolyAction p.2 (ap' * symNPolyAction q u hΔ n p'.2 ap), map_mul, ← hinv,
      ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply, mul_comm]
  · have hinv' : p'.2⁻¹ ≠ p.2 := fun h ↦ hinv (by rw [← h, inv_inv])
    simp only [hinv, hinv', ↓reduceIte]

end TraceSymmetry

section CompleteHomogeneousAndOrthogonality

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- Evaluation of the $s$-th complete homogeneous symmetric polynomial $h_s(u_1, \ldots, u_r)$. -/
noncomputable def hsymmVal (u : Fin r → R) (s : ℕ) : R :=
  MvPolynomial.aeval u (MvPolynomial.hsymm (Fin r) R s)

theorem hsymmVal_def (u : Fin r → R) (s : ℕ) :
    hsymmVal u s = MvPolynomial.aeval u (MvPolynomial.hsymm (Fin r) R s) := by
  rfl

/-- Newton's identity relating elementary and complete homogeneous symmetric polynomials:
$\sum_{j=0}^s (-1)^j \sigma_j(u) h_{s - j}(u) = \delta_{s, 0}$. -/
theorem sum_range_neg_one_pow_mul_esymmVal_mul_hsymmVal (u : Fin r → R) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (-1 : R) ^ j * esymmVal u j * hsymmVal u (s - j) =
      if s = 0 then 1 else 0 := by
  have h := congrArg (MvPolynomial.aeval u)
    (TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin r) R s)
  rw [map_sum] at h
  have hif : MvPolynomial.aeval u (if s = 0 then (1 : MvPolynomial (Fin r) R) else 0) =
      if s = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [hif] at h
  rw [← h]
  have hflip := Finset.sum_range_reflect
    (fun k ↦ MvPolynomial.aeval u
      (MvPolynomial.hsymm (Fin r) R k *
        ((-1 : MvPolynomial (Fin r) R) ^ (s - k) * MvPolynomial.esymm (Fin r) R (s - k))))
    (s + 1)
  simp only [Nat.add_sub_cancel] at hflip
  rw [← hflip]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : s - (s - j) = j := by omega
  rw [hsub, map_mul, map_mul, map_pow, map_neg, map_one, ← hsymmVal_def, ← esymmVal_def]
  ring

/-- The $0$-th complete homogeneous symmetric polynomial evaluates to $1$. -/
@[simp]
theorem hsymmVal_zero (u : Fin r → R) : hsymmVal u 0 = 1 := by
  have h := sum_range_neg_one_pow_mul_esymmVal_mul_hsymmVal u 0
  simpa using h

/-- Trace of the $r$-th power $t_i^r$: $\tau(t_i^r) = (-1)^{r + 1} \sigma_r(u)$. -/
theorem tau_t_pow_r [NeZero r] (i : Fin n) :
    tau q u hΔ n (t q u hΔ i ^ r) = (-1 : R) ^ (r + 1) * esymmVal u r := by
  rw [t_pow_r_eq_sum_esymm i, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [map_smul, tau_t_pow_of_lt i (NeZero.pos r)]
    simp
  · intro k hk hk0
    rw [map_smul, tau_t_pow_of_lt i (Finset.mem_range.mp hk)]
    simp [hk0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (NeZero.pos r)) h0

/-- For every $s \in \mathbb{N}$ and every generator $t_i$,
$\tau(t_i^{r + s}) = (-1)^{r + 1} \sigma_r(u) h_s(u)$. -/
theorem tau_t_pow_add [NeZero r] (i : Fin n) (s : ℕ) :
    tau q u hΔ n (t q u hΔ i ^ (r + s)) = (-1 : R) ^ (r + 1) * esymmVal u r * hsymmVal u s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [tau_t_pow_r]
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      rw [pow_add, t_pow_r_eq_sum_esymm i, Finset.sum_mul, map_sum]
      have hterm : ∀ k ∈ Finset.range r,
          tau q u hΔ n
            (((-1 : R) ^ (r - k + 1) * esymmVal u (r - k)) • t q u hΔ i ^ k * t q u hΔ i ^ s) =
          ((-1 : R) ^ (r + 1) * esymmVal u r) *
            (if r - k ≤ s then (-1 : R) ^ (r - k + 1) * esymmVal u (r - k) *
              hsymmVal u (s - (r - k)) else 0) := by
        intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        rw [smul_mul_assoc, ← pow_add, map_smul, smul_eq_mul]
        by_cases hle : r - k ≤ s
        · simp only [hle, ↓reduceIte]
          have hsub_lt : s - (r - k) < s := by omega
          have hexp : k + s = r + (s - (r - k)) := by omega
          rw [hexp, ih (s - (r - k)) hsub_lt]
          ring
        · simp only [hle, ↓reduceIte, mul_zero]
          have hks_lt : k + s < r := by omega
          have hks_ne : k + s ≠ 0 := by omega
          rw [tau_t_pow_of_lt i hks_lt]
          simp only [hks_ne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hnewton := sum_range_neg_one_pow_mul_esymmVal_mul_hsymmVal u s
      simp only [hs0, ↓reduceIte] at hnewton
      rw [Finset.sum_range_succ'] at hnewton
      simp only [pow_zero, esymmVal_zero, one_mul, Nat.sub_zero] at hnewton
      have hreidx :
          ∑ k ∈ Finset.range r,
            (if r - k ≤ s then
              (-1 : R) ^ (r - k + 1) * esymmVal u (r - k) * hsymmVal u (s - (r - k))
            else 0) =
          ∑ m ∈ Finset.range s,
            (-1 : R) ^ (m + 1 + 1) * esymmVal u (m + 1) * hsymmVal u (s - (m + 1)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij_ne_zero (fun k _ _ ↦ r - k - 1) ?_ ?_ ?_ ?_
        · intro k hk _
          have hkr : k < r := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hle : r - k ≤ s := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ _ k₂ hk₂ _ heq
          have h1 : k₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
          have h2 : k₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
          omega
        · intro m hm hne
          have hms : m < s := Finset.mem_range.mp hm
          have hmr : m + 1 ≤ r := by
            by_contra hgt
            push Not at hgt
            have h0 : esymmVal u (m + 1) = 0 := esymmVal_eq_zero_of_gt u hgt
            exact hne (by simp [h0])
          refine ⟨r - (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
            ?_, by omega⟩
          have hsub1 : r - (r - (m + 1)) = m + 1 := by omega
          simpa [hsub1] using hne
        · intro k hk _
          have hkr : k < r := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hsub1 : r - k - 1 + 1 = r - k := by omega
          rw [hsub1]
      rw [hreidx]
      have hneg :
          ∑ m ∈ Finset.range s,
            (-1 : R) ^ (m + 1 + 1) * esymmVal u (m + 1) * hsymmVal u (s - (m + 1)) =
          -(∑ m ∈ Finset.range s,
            (-1 : R) ^ (m + 1) * esymmVal u (m + 1) * hsymmVal u (s - (m + 1))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pow_succ]
        ring
      rw [hneg]
      exact (eq_neg_of_add_eq_zero_right hnewton).symm

/-- Equivalence $\tau(t_i^{r + s}) = \tau(t_i^r) h_s(u)$ for every $s \in \mathbb{N}$. -/
theorem tau_t_pow_add_eq_tau_pow_r_mul [NeZero r] (i : Fin n) (s : ℕ) :
    tau q u hΔ n (t q u hΔ i ^ (r + s)) = tau q u hΔ n (t q u hΔ i ^ r) * hsymmVal u s := by
  rw [tau_t_pow_add, tau_t_pow_r]

/-- Orthogonality of powers $t_i^c$ against the dual polynomial sums
$\sum_{j=0}^{r - d - 1} (-1)^j \sigma_j(u) t_i^{r - d - j}$. -/
theorem tau_t_pow_mul_dualSum [NeZero r] (i : Fin n) (c d : Fin r) :
    tau q u hΔ n (t q u hΔ i ^ (c : ℕ) *
        ∑ j ∈ Finset.range (r - (d : ℕ)),
          ((-1 : R) ^ j * esymmVal u j) • t q u hΔ i ^ (r - (d : ℕ) - j)) =
      if c = d then (-1 : R) ^ (r + 1) * esymmVal u r else 0 := by
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ j ∈ Finset.range (r - (d : ℕ)),
      tau q u hΔ n
        (t q u hΔ i ^ (c : ℕ) *
          (((-1 : R) ^ j * esymmVal u j) • t q u hΔ i ^ (r - (d : ℕ) - j))) =
      ((-1 : R) ^ j * esymmVal u j) *
        tau q u hΔ n (t q u hΔ i ^ ((c : ℕ) + (r - (d : ℕ) - j))) := by
    intro j _
    rw [mul_smul_comm, ← pow_add, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hlt : (c : ℕ) < (d : ℕ)
  · have hne : c ≠ d := fun h ↦ by subst h; exact lt_irrefl _ hlt
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr : j < r - (d : ℕ) := Finset.mem_range.mp hj
    have hexp_lt : (c : ℕ) + (r - (d : ℕ) - j) < r := by omega
    have hexp_ne : (c : ℕ) + (r - (d : ℕ) - j) ≠ 0 := by omega
    rw [tau_t_pow_of_lt i hexp_lt]
    simp only [hexp_ne, ↓reduceIte, mul_zero]
  · have hle : (d : ℕ) ≤ (c : ℕ) := not_lt.mp hlt
    let m : ℕ := (c : ℕ) - (d : ℕ)
    have hm_le : m + 1 ≤ r - (d : ℕ) := by have := c.isLt; omega
    have hrestrict :
        ∑ j ∈ Finset.range (r - (d : ℕ)),
          ((-1 : R) ^ j * esymmVal u j) *
            tau q u hΔ n (t q u hΔ i ^ ((c : ℕ) + (r - (d : ℕ) - j))) =
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : R) ^ j * esymmVal u j) *
            tau q u hΔ n (t q u hΔ i ^ ((c : ℕ) + (r - (d : ℕ) - j))) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hm_le) fun j hj hjnot ↦ ?_
      have hjr : j < r - (d : ℕ) := Finset.mem_range.mp hj
      have hjge : m + 1 ≤ j := not_lt.mp (Finset.mem_range.not.mp hjnot)
      have hexp_lt : (c : ℕ) + (r - (d : ℕ) - j) < r := by omega
      have hexp_ne : (c : ℕ) + (r - (d : ℕ) - j) ≠ 0 := by omega
      rw [tau_t_pow_of_lt i hexp_lt]
      simp only [hexp_ne, ↓reduceIte, mul_zero]
    rw [hrestrict]
    have hrewrite :
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : R) ^ j * esymmVal u j) *
            tau q u hΔ n (t q u hΔ i ^ ((c : ℕ) + (r - (d : ℕ) - j))) =
        ((-1 : R) ^ (r + 1) * esymmVal u r) *
          ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * esymmVal u j * hsymmVal u (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : (c : ℕ) + (r - (d : ℕ) - j) = r + (m - j) := by have := c.isLt; omega
      rw [hexp, tau_t_pow_add]
      ring
    rw [hrewrite, sum_range_neg_one_pow_mul_esymmVal_mul_hsymmVal]
    have hm0 : m = 0 ↔ c = d := by
      constructor
      · intro h0
        exact Fin.ext (by omega)
      · intro hcd
        subst hcd
        simp [m]
    by_cases hcd : c = d
    · simp only [hm0.mpr hcd, hcd, ↓reduceIte, mul_one]
    · simp only [mt hm0.mp hcd, hcd, ↓reduceIte, mul_zero]

end CompleteHomogeneousAndOrthogonality

section DualBasisAndFrobenius

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- The top elementary symmetric evaluation $\sigma_r(u) = u_1 \cdots u_r$ is a unit in $R$ if
and only if each parameter $u_m$ is a unit in $R$. -/
theorem isUnit_esymmVal_card_iff (u : Fin r → R) :
    IsUnit (esymmVal u r) ↔ ∀ m : Fin r, IsUnit (u m) := by
  rw [esymmVal_card]
  constructor
  · intro h m
    have hmul : u m * (∏ k ∈ Finset.univ.erase m, u k) = ∏ k : Fin r, u k :=
      Finset.mul_prod_erase Finset.univ u (Finset.mem_univ m)
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ h)
  · intro h
    exact Finset.prod_induction u IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m _ ↦ h m

private noncomputable def tPowDualPoly (u : Fin r → R) (hσ : IsUnit (esymmVal u r))
    (c : Fin r) : R[X] :=
  if (c : ℕ) = 0 then 1
  else Polynomial.C ((-1 : R) ^ (r + 1) * (↑hσ.unit⁻¹ : R)) *
    ∑ j ∈ Finset.range (r - (c : ℕ)),
      Polynomial.C ((-1 : R) ^ j * esymmVal u j) * Polynomial.X ^ (r - (c : ℕ) - j)

/-- Dual polynomial element $(t_i^c)^\vee \in R[t_1, \ldots, t_n]$ for $c \in \mathrm{Fin}\ r$
when $\sigma_r(u) = u_1 \cdots u_r \in R^\times$. -/
noncomputable def tPowDual (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (hσ : IsUnit (esymmVal u r)) {n : ℕ} (i : Fin n) (c : Fin r) :
    ModifiedArikiKoikeAlgebra R q u hΔ n :=
  if (c : ℕ) = 0 then 1
  else ((-1 : R) ^ (r + 1) * (↑hσ.unit⁻¹ : R)) •
    ∑ j ∈ Finset.range (r - (c : ℕ)),
      ((-1 : R) ^ j * esymmVal u j) • t q u hΔ i ^ (r - (c : ℕ) - j)

theorem tPowDual_def (hσ : IsUnit (esymmVal u r)) (i : Fin n) (c : Fin r) :
    tPowDual q u hΔ hσ i c =
      if (c : ℕ) = 0 then 1
      else ((-1 : R) ^ (r + 1) * (↑hσ.unit⁻¹ : R)) •
        ∑ j ∈ Finset.range (r - (c : ℕ)),
          ((-1 : R) ^ j * esymmVal u j) • t q u hΔ i ^ (r - (c : ℕ) - j) := by
  rfl

private theorem tPowDual_eq_aeval_tPowDualPoly (hσ : IsUnit (esymmVal u r)) (i : Fin n)
    (c : Fin r) :
    tPowDual q u hΔ hσ i c = Polynomial.aeval (t q u hΔ i) (tPowDualPoly u hσ c) := by
  rw [tPowDual_def, tPowDualPoly]
  split_ifs
  · simp
  · rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def]

@[simp]
theorem tPowDual_zero [NeZero r] (hσ : IsUnit (esymmVal u r)) (i : Fin n) :
    tPowDual q u hΔ hσ i 0 = 1 := by
  rw [tPowDual_def]
  simp

theorem tPowDual_of_ne_zero (hσ : IsUnit (esymmVal u r)) (i : Fin n) {c : Fin r}
    (hc : (c : ℕ) ≠ 0) :
    tPowDual q u hΔ hσ i c =
      ((-1 : R) ^ (r + 1) * (↑hσ.unit⁻¹ : R)) •
        ∑ j ∈ Finset.range (r - (c : ℕ)),
          ((-1 : R) ^ j * esymmVal u j) • t q u hΔ i ^ (r - (c : ℕ) - j) := by
  rw [tPowDual_def]
  simp only [hc, ↓reduceIte]

theorem tPowDual_mem_polySubalgebra (hσ : IsUnit (esymmVal u r)) (i : Fin n) (c : Fin r) :
    tPowDual q u hΔ hσ i c ∈ polySubalgebra q u hΔ n := by
  rw [tPowDual_eq_aeval_tPowDualPoly]
  exact aeval_t_mem_polySubalgebra i _

/-- Single-variable biorthogonality: $\tau(t_i^c (t_i^d)^\vee) = \delta_{c, d}$. -/
theorem tau_t_pow_mul_tPowDual [NeZero r] (hσ : IsUnit (esymmVal u r)) (i : Fin n)
    (c d : Fin r) :
    tau q u hΔ n (t q u hΔ i ^ (c : ℕ) * tPowDual q u hΔ hσ i d) = if c = d then 1 else 0 := by
  by_cases hd : (d : ℕ) = 0
  · have hd0 : d = 0 := Fin.ext hd
    subst hd0
    rw [tPowDual_zero, mul_one, tau_t_pow_of_lt i c.isLt]
    have hc : (c : ℕ) = 0 ↔ c = 0 := ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
    simp only [hc]
  · rw [tPowDual_of_ne_zero hσ i hd, mul_smul_comm, map_smul, tau_t_pow_mul_dualSum, smul_eq_mul]
    by_cases hcd : c = d
    · simp only [hcd, ↓reduceIte]
      have hsign : (-1 : R) ^ (r + 1) * (-1 : R) ^ (r + 1) = 1 := by
        rw [← mul_pow]
        simp
      have hunit : (↑hσ.unit⁻¹ : R) * esymmVal u r = 1 := by
        have h := Units.inv_mul hσ.unit
        rwa [IsUnit.unit_spec] at h
      calc
        (-1 : R) ^ (r + 1) * ↑hσ.unit⁻¹ * ((-1 : R) ^ (r + 1) * esymmVal u r)
          = ((-1 : R) ^ (r + 1) * (-1 : R) ^ (r + 1)) * (↑hσ.unit⁻¹ * esymmVal u r) := by ring
        _ = 1 := by rw [hsign, hunit, mul_one]
    · simp only [hcd, ↓reduceIte, mul_zero]

/-- Explicit dual basis element
$(t_1^{c_1} \cdots t_n^{c_n} g_w)^\vee = g_{w^{-1}} (t_1^{c_1})^\vee \cdots (t_n^{c_n})^\vee$. -/
noncomputable def gMonomialDualVec (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (hσ : IsUnit (esymmVal u r)) {n : ℕ} (x : RepIndex r n) :
    ModifiedArikiKoikeAlgebra R q u hΔ n :=
  gw q u hΔ x.2⁻¹ * ((List.finRange n).map fun i ↦ tPowDual q u hΔ hσ i (x.1 i)).prod

theorem gMonomialDualVec_def (hσ : IsUnit (esymmVal u r)) (x : RepIndex r n) :
    gMonomialDualVec q u hΔ hσ x =
      gw q u hΔ x.2⁻¹ * ((List.finRange n).map fun i ↦ tPowDual q u hΔ hσ i (x.1 i)).prod := by
  rfl

/-- Biorthogonality of `gMonomialBasis` and `gMonomialDualVec` under the trace form $\tau$:
$\tau((t_1^{c_1} \cdots t_n^{c_n} g_w)(t_1^{d_1} \cdots t_n^{d_n} g_{w'})^\vee) =
\delta_{(c, w), (d, w')}$. -/
theorem tau_gMonomialBasis_mul_dual [NeZero r] (hσ : IsUnit (esymmVal u r))
    (x y : RepIndex r n) :
    tau q u hΔ n (gMonomialBasis q u hΔ n x * gMonomialDualVec q u hΔ hσ y) =
      if x = y then 1 else 0 := by
  let PSub : ↥(polySubalgebra q u hΔ n) :=
    ∏ i : Fin n, ⟨tPowDual q u hΔ hσ i (y.1 i), tPowDual_mem_polySubalgebra hσ i (y.1 i)⟩
  have hP : (PSub : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      ((List.finRange n).map fun i ↦ tPowDual q u hΔ hσ i (y.1 i)).prod :=
    (list_prod_coe_polySubalgebra fun i ↦
      ⟨tPowDual q u hΔ hσ i (y.1 i), tPowDual_mem_polySubalgebra hσ i (y.1 i)⟩).symm
  let cSub : ↥(polySubalgebra q u hΔ n) :=
    ⟨tMonomial q u hΔ x.1, tMonomial_mem_polySubalgebra x.1⟩
  rw [gMonomialBasis_apply, gMonomialDualVec_def, ← hP]
  have hreassoc :
      (tMonomial q u hΔ x.1 * gw q u hΔ x.2) *
          (gw q u hΔ y.2⁻¹ * (PSub : ModifiedArikiKoikeAlgebra R q u hΔ n)) =
        ((tMonomial q u hΔ x.1 * gw q u hΔ x.2 * gw q u hΔ y.2⁻¹) *
          (PSub : ModifiedArikiKoikeAlgebra R q u hΔ n)) := by
    simp only [mul_assoc]
  rw [hreassoc, tau_mul_comm]
  have hreassoc2 :
      (PSub : ModifiedArikiKoikeAlgebra R q u hΔ n) *
          (tMonomial q u hΔ x.1 * gw q u hΔ x.2 * gw q u hΔ y.2⁻¹) =
        ((PSub * cSub : ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) *
          gw q u hΔ x.2 * gw q u hΔ y.2⁻¹ := by
    rw [Subalgebra.coe_mul]
    simp only [cSub, mul_assoc]
  rw [hreassoc2, tau_poly_mul_gw_mul_gw]
  have hinv_iff : x.2⁻¹ = y.2⁻¹ ↔ x.2 = y.2 := inv_inj
  by_cases hw : x.2 = y.2
  · simp only [hinv_iff.mpr hw, ↓reduceIte]
    have hprod_aeval :
        ((PSub * cSub : ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
          ((List.finRange n).map fun i ↦
            Polynomial.aeval (t q u hΔ i)
              (Polynomial.X ^ (x.1 i : ℕ) * tPowDualPoly u hσ (y.1 i))).prod := by
      have hfactor : ∀ i : Fin n,
          (⟨Polynomial.aeval (t q u hΔ i)
              (Polynomial.X ^ (x.1 i : ℕ) * tPowDualPoly u hσ (y.1 i)),
            aeval_t_mem_polySubalgebra i _⟩ : ↥(polySubalgebra q u hΔ n)) =
          (⟨tPowDual q u hΔ hσ i (y.1 i), tPowDual_mem_polySubalgebra hσ i (y.1 i)⟩ :
              ↥(polySubalgebra q u hΔ n)) *
            (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ :
              ↥(polySubalgebra q u hΔ n)) ^ (x.1 i : ℕ) := by
        intro i
        apply Subtype.ext
        change Polynomial.aeval (t q u hΔ i)
            (Polynomial.X ^ (x.1 i : ℕ) * tPowDualPoly u hσ (y.1 i)) =
          tPowDual q u hΔ hσ i (y.1 i) * t q u hΔ i ^ (x.1 i : ℕ)
        rw [map_mul, map_pow, Polynomial.aeval_X, ← tPowDual_eq_aeval_tPowDualPoly]
        exact mul_comm_of_mem_polySubalgebra (pow_mem (t_mem_polySubalgebra i) _)
          (tPowDual_mem_polySubalgebra hσ i (y.1 i))
      have hlist := list_prod_coe_polySubalgebra fun i : Fin n ↦
        (⟨Polynomial.aeval (t q u hΔ i)
            (Polynomial.X ^ (x.1 i : ℕ) * tPowDualPoly u hσ (y.1 i)),
          aeval_t_mem_polySubalgebra i _⟩ : ↥(polySubalgebra q u hΔ n))
      rw [hlist]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Subalgebra.coe_mul, Subalgebra.coe_mul, prod_tSub_pow_coe]
    rw [hprod_aeval, tau_prod_aeval_t]
    have hcoord : ∀ i : Fin n,
        tau q u hΔ n
            (Polynomial.aeval (t q u hΔ i)
              (Polynomial.X ^ (x.1 i : ℕ) * tPowDualPoly u hσ (y.1 i))) =
          if x.1 i = y.1 i then 1 else 0 := by
      intro i
      rw [map_mul, map_pow, Polynomial.aeval_X, ← tPowDual_eq_aeval_tPowDualPoly,
        tau_t_pow_mul_tPowDual]
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i]
    by_cases hc : x.1 = y.1
    · have hxy : x = y := Prod.ext hc hw
      simp only [hxy, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp
    · have hxy : x ≠ y := fun h ↦ hc (congrArg Prod.fst h)
      simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := Function.ne_iff.mp hc
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · have hxy : x ≠ y := fun h ↦ hw (congrArg Prod.snd h)
    have hinv_ne : x.2⁻¹ ≠ y.2⁻¹ := mt hinv_iff.mp hw
    simp only [hinv_ne, hxy, ↓reduceIte]

/-- Nondegeneracy of the bilinear pairing $(a, b) \mapsto \tau(ab)$ when
$\sigma_r(u) \in R^\times$. -/
theorem tau_isFrobeniusFunctional [NeZero r] (hσ : IsUnit (esymmVal u r)) :
    (tau q u hΔ n).IsFrobeniusFunctional := by
  have hleft : ∀ a : ModifiedArikiKoikeAlgebra R q u hΔ n,
      (∀ b, tau q u hΔ n (a * b) = 0) → a = 0 := by
    intro a ha
    let bas := gMonomialBasis q u hΔ n
    suffices hrepr : bas.repr a = 0 by
      exact bas.repr.injective (hrepr.trans (map_zero bas.repr).symm)
    ext y
    rw [Finsupp.zero_apply]
    have h0 := ha (gMonomialDualVec q u hΔ hσ y)
    rw [← bas.sum_repr a, Finset.sum_mul, map_sum] at h0
    rw [← h0]
    symm
    rw [Finset.sum_eq_single y]
    · rw [smul_mul_assoc, map_smul, tau_gMonomialBasis_mul_dual hσ y y]
      simp
    · intro x _ hxy
      rw [smul_mul_assoc, map_smul, tau_gMonomialBasis_mul_dual hσ x y]
      simp [hxy]
    · intro hmem
      exact absurd (Finset.mem_univ y) hmem
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨hleft, fun b hb ↦ hleft b fun a ↦ ?_⟩
  rw [tau_mul_comm]
  exact hb a

/-- The trace functional $\tau$ is a symmetric Frobenius functional (symmetrizing trace form) on
$\mathcal{H}_{n,r}$ whenever $\sigma_r(u) = u_1 \cdots u_r \in R^\times$. -/
theorem tau_isSymmetricFrobeniusFunctional [NeZero r] (hσ : IsUnit (esymmVal u r)) :
    (tau q u hΔ n).IsSymmetricFrobeniusFunctional :=
  ⟨tau_isFrobeniusFunctional hσ, tau_mul_comm⟩

/-- Dual $R$-basis $\{(t_1^{c_1} \cdots t_n^{c_n} g_w)^\vee\}$ of $\mathcal{H}_{n,r}$ with respect
to the symmetrizing trace form $\tau$ when $\sigma_r(u) \in R^\times$. -/
noncomputable def gMonomialDualBasis [NeZero r] (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (hσ : IsUnit (esymmVal u r)) (n : ℕ) :
    Module.Basis (RepIndex r n) R (ModifiedArikiKoikeAlgebra R q u hΔ n) := by
  refine Module.Basis.mk (v := gMonomialDualVec q u hΔ hσ) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc x hx
    have h0 := congrArg (fun z ↦ tau q u hΔ n (gMonomialBasis q u hΔ n x * z)) hc
    rw [mul_zero, map_zero, Finset.mul_sum, map_sum] at h0
    rw [← h0]
    symm
    rw [Finset.sum_eq_single x]
    · rw [mul_smul_comm, map_smul, tau_gMonomialBasis_mul_dual hσ x x]
      simp
    · intro y _ hyx
      rw [mul_smul_comm, map_smul, tau_gMonomialBasis_mul_dual hσ x y]
      simp [hyx.symm]
    · intro hnot
      exact absurd hx hnot
  · rintro z -
    let w : ModifiedArikiKoikeAlgebra R q u hΔ n :=
      ∑ y : RepIndex r n,
        tau q u hΔ n (gMonomialBasis q u hΔ n y * z) • gMonomialDualVec q u hΔ hσ y
    have hw_mem :
        w ∈ Submodule.span R (Set.range (gMonomialDualVec (R := R) q u hΔ hσ (n := n))) :=
      Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    have hzw : z = w := by
      refine sub_eq_zero.mp ((tau_isFrobeniusFunctional hσ).eq_zero_of_forall_right fun a ↦ ?_)
      let bas := gMonomialBasis q u hΔ n
      rw [← bas.sum_repr a, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [smul_mul_assoc, map_smul, mul_sub, map_sub]
      have hpair : tau q u hΔ n (bas x * w) = tau q u hΔ n (bas x * z) := by
        dsimp only [w, bas]
        rw [Finset.mul_sum, map_sum]
        rw [Finset.sum_eq_single x]
        · rw [mul_smul_comm, map_smul, tau_gMonomialBasis_mul_dual hσ x x]
          simp
        · intro y _ hyx
          rw [mul_smul_comm, map_smul, tau_gMonomialBasis_mul_dual hσ x y]
          simp [hyx.symm]
        · intro hmem
          exact absurd (Finset.mem_univ x) hmem
      rw [hpair, sub_self, smul_zero]
    rwa [hzw]

@[simp]
theorem gMonomialDualBasis_apply [NeZero r] (hσ : IsUnit (esymmVal u r)) (x : RepIndex r n) :
    gMonomialDualBasis q u hΔ hσ n x = gMonomialDualVec q u hΔ hσ x := by
  rw [gMonomialDualBasis, Module.Basis.mk_apply]

end DualBasisAndFrobenius

end Papers.arxiv_2308_10387
