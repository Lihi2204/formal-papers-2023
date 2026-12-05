/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v3 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2303_09739.SpectralTools

/-!
# Minimal Polynomial Walk Lower Bound and Inverse Jacobi Matrix Construction

This module establishes the two spectral-theoretic pillars underlying the block-graph realizations
of Section 2 (`main.tex:305-470`):

1. **Distance-level walk bound** (`distinctEigenvalueCount_ge_of_levelWalk`):
   if $A \in \mathcal{S}(G)$ admits a level function $\ell : V \to \mathbb{N}$ increasing by at
   most $1$ across edges and a walk $w_0, \dots, w_d$ with $\ell(w_r) = r$ and unique predecessors
   of level $\le r$, then $A$ has at least $d + 1$ distinct eigenvalues (`q(G) ≥ d + 1`).
2. **Krylov–Gram–Schmidt Jacobi realization** (`exists_isJacobiMatrix_of_strictInterlaces` and
   `exists_isJacobiMatrix_avoiding_leaves`): from any strictly interlacing pair $(\lambda, \mu)$,
   orthonormalizing the Krylov vectors of the Boley–Golub bordered diagonal matrix produces a
   Jacobi matrix $J \in \mathcal{S}(P_m)$ with spectrum $\lambda$, initial diagonal entry
   $J_{0,0} = \sum \lambda - \sum \mu$, and explicit Lagrange barycentric terminal diagonal entry,
   allowing $J_{0,0} \ne c_1$ and $J_{m-1,m-1} \ne c_2$ simultaneously whenever $m \ge 4$.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Polynomial Unitary
open scoped Matrix

/-! ### Minimal Annihilating Polynomial and Distance-Level Lower Bound -/

private lemma aeval_diagonal {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (P : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) P = Matrix.diagonal (fun i ↦ P.eval (d i)) := by
  induction P using Polynomial.induction_on with
  | C a =>
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [hij, Algebra.algebraMap_eq_smul_one]
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, Polynomial.aeval_X, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp

private lemma aeval_algEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Matrix V V ℝ ≃ₐ[ℝ] Matrix V V ℝ) (M : Matrix V V ℝ) (P : ℝ[X]) :
    Polynomial.aeval (φ M) P = φ (Polynomial.aeval M P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C, AlgEquiv.commutes]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval (φ M)),
      map_mul (Polynomial.aeval M), map_mul φ, ih, Polynomial.aeval_X, Polynomial.aeval_X]

/-- Every real symmetric matrix $A$ is annihilated by the monic squarefree polynomial
$\prod_{s \in \sigma(A)} (X - s)$ formed over its set of distinct eigenvalues. -/
theorem aeval_prod_X_sub_C_symmSpectrum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    Polynomial.aeval A (∏ s ∈ (symmSpectrum A).toFinset, (X - C s)) = 0 := by
  have hHerm : A.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using hA.apply i j
  let S : Finset ℝ := (symmSpectrum A).toFinset
  let φ : Matrix V V ℝ ≃ₐ[ℝ] Matrix V V ℝ :=
    (conjStarAlgAut ℝ (Matrix V V ℝ) hHerm.eigenvectorUnitary).toAlgEquiv
  let d : V → ℝ := hHerm.eigenvalues
  have hA_eq : A = φ (Matrix.diagonal d) := by
    simpa [φ, d] using hHerm.spectral_theorem
  have heig_mem : ∀ i : V, d i ∈ S := by
    intro i
    rw [Multiset.mem_toFinset]
    change d i ∈ A.charpoly.roots
    rw [hHerm.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let P : ℝ[X] := ∏ s ∈ S, (X - C s)
  change Polynomial.aeval A P = 0
  rw [hA_eq, aeval_algEquiv, aeval_diagonal]
  have hdiag0 : Matrix.diagonal (fun i : V ↦ P.eval (d i)) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, P, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (heig_mem i) (by simp)
    · simp [hij]
  rw [hdiag0, map_zero]

/-- **Distance-Level Walk Bound**: if $A \in \mathcal{S}(G)$, $\ell : V \to \mathbb{N}$ increases
by at most $1$ along edges of $G$, and $w_0, \dots, w_d$ is a walk in $G$ with $\ell(w_r) = r$ such
that $w_r$ is the unique neighbor of $w_{r+1}$ of level $\le r$, then $A$ has at least $d + 1$
distinct eigenvalues. -/
theorem distinctEigenvalueCount_ge_of_levelWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) (d : ℕ) (ℓ : V → ℕ)
    (hstep : ∀ x y : V, G.Adj x y → ℓ y ≤ ℓ x + 1) (w : Fin (d + 1) → V)
    (hℓw : ∀ r : Fin (d + 1), ℓ (w r) = r.1)
    (hadj : ∀ (r : ℕ) (hr : r + 1 ≤ d), G.Adj (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩))
    (huniq : ∀ (r : ℕ) (hr : r + 1 ≤ d) (z : V),
      G.Adj z (w ⟨r + 1, by omega⟩) → ℓ z ≤ r → z = w ⟨r, by omega⟩) :
    d + 1 ≤ distinctEigenvalueCount A := by
  rw [G.mem_symmPattern_iff] at hA
  rcases hA with ⟨hAsymm, hApat⟩
  have hzero : ∀ (m : ℕ) (x y : V), ℓ x + m < ℓ y → (A ^ m) x y = 0 := by
    intro m
    induction m with
    | zero =>
      intro x y hlt
      have hne : x ≠ y := fun h ↦ by
        rw [h] at hlt
        omega
      simp [hne]
    | succ m ih =>
      intro x y hlt
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzy : z = y
      · subst hzy
        rw [ih x z (by omega), zero_mul]
      · by_cases hAzy : A z y = 0
        · rw [hAzy, mul_zero]
        · have hadj_zy : G.Adj z y := (hApat z y hzy).mp hAzy
          have hle : ℓ y ≤ ℓ z + 1 := hstep z y hadj_zy
          rw [ih x z (by omega), zero_mul]
  have hwalk : ∀ (m : ℕ) (hm : m ≤ d),
      (A ^ m) (w ⟨0, by omega⟩) (w ⟨m, by omega⟩) ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [pow_succ, Matrix.mul_apply,
        Finset.sum_eq_single (w ⟨m, by omega⟩)]
      · refine mul_ne_zero (ih (by omega)) ?_
        have hadj_m := hadj m hm
        have hne_m : w ⟨m, by omega⟩ ≠ w ⟨m + 1, by omega⟩ := G.ne_of_adj hadj_m
        exact (hApat _ _ hne_m).mpr hadj_m
      · intro z _ hzne
        by_cases hgt : m < ℓ z
        · have h0 : ℓ (w ⟨0, by omega⟩) + m < ℓ z := by
            rw [hℓw ⟨0, by omega⟩]
            dsimp
            omega
          rw [hzero m _ z h0, zero_mul]
        · have hle_z : ℓ z ≤ m := Nat.le_of_not_lt hgt
          have hzne1 : z ≠ w ⟨m + 1, by omega⟩ := by
            intro heq
            have h1 := hℓw ⟨m + 1, by omega⟩
            rw [← heq] at h1
            dsimp at h1
            omega
          by_cases hAz : A z (w ⟨m + 1, by omega⟩) = 0
          · rw [hAz, mul_zero]
          · have hadj_z : G.Adj z (w ⟨m + 1, by omega⟩) := (hApat _ _ hzne1).mp hAz
            exact (hzne (huniq m hm z hadj_z hle_z)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
  by_contra hlt_count
  have hm_le : distinctEigenvalueCount A ≤ d := by omega
  let S : Finset ℝ := (symmSpectrum A).toFinset
  let m : ℕ := S.card
  have hm_eq : m = distinctEigenvalueCount A := rfl
  let P : ℝ[X] := ∏ s ∈ S, (X - C s)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun s _ ↦ Polynomial.monic_X_sub_C s
  have hP_deg : P.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ ↦ Polynomial.monic_X_sub_C s]
    simp [m]
  have haeval0 : Polynomial.aeval A P = 0 := aeval_prod_X_sub_C_symmSpectrum_eq_zero hAsymm
  have hexp : P = ∑ k ∈ Finset.range (m + 1), C (P.coeff k) * X ^ k := by
    simpa [hP_deg] using P.as_sum_range_C_mul_X_pow
  have hentry0 : (Polynomial.aeval A P) (w ⟨0, by omega⟩) (w ⟨m, by omega⟩) = 0 := by
    rw [haeval0]
    rfl
  rw [hexp, map_sum] at hentry0
  have hsum_apply :
      (∑ k ∈ Finset.range (m + 1), Polynomial.aeval A (C (P.coeff k) * X ^ k))
        (w ⟨0, by omega⟩) (w ⟨m, by omega⟩) =
      ∑ k ∈ Finset.range (m + 1),
        P.coeff k * (A ^ k) (w ⟨0, by omega⟩) (w ⟨m, by omega⟩) := by
    have Matrix_sum_apply : ∀ (t : Finset ℕ) (F : ℕ → Matrix V V ℝ) (x y : V),
        (∑ k ∈ t, F k) x y = ∑ k ∈ t, F k x y := by
      intro t F x y
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha _ => simp [Finset.sum_insert ha]
    rw [Matrix_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hsum_apply, Finset.sum_eq_single m] at hentry0
  · have hlead : P.coeff m = 1 := by
      rw [← hP_deg]
      exact hP_monic.leadingCoeff
    rw [hlead, one_mul] at hentry0
    exact hwalk m (hm_eq ▸ hm_le) hentry0
  · intro k hk hkm
    rw [Finset.mem_range] at hk
    have h0 : ℓ (w ⟨0, by omega⟩) + k < ℓ (w ⟨m, by omega⟩) := by
      rw [hℓw ⟨0, by omega⟩, hℓw ⟨m, by omega⟩]
      dsimp
      omega
    rw [hzero k _ _ h0, mul_zero]
  · intro hm_mem
    exact (hm_mem (Finset.mem_range.mpr (by omega))).elim

/-! ### Krylov–Gram–Schmidt Jacobi Matrix Construction -/

private lemma strictAnti_of_strictInterlaces {k : ℕ} {lam : Fin (k + 1) → ℝ} {mu : Fin k → ℝ}
    (hint : StrictInterlaces lam mu) : StrictAnti mu ∧ StrictAnti lam := by
  have hlam_step : ∀ r : Fin k, lam r.succ < lam r.castSucc := fun r ↦
    (hint r).1.trans (hint r).2
  have hlam : StrictAnti lam := by
    intro a b hab
    have hchain : ∀ t : ℕ, (ht : a.1 + t + 1 < k + 1) → lam ⟨a.1 + t + 1, ht⟩ < lam a := by
      intro t
      induction t with
      | zero =>
        intro ht
        exact hlam_step ⟨a.1, by omega⟩
      | succ t iht =>
        intro ht
        have ht0 : a.1 + t + 1 < k + 1 := by omega
        have hstep := hlam_step ⟨a.1 + t + 1, by omega⟩
        exact hstep.trans (iht ht0)
    have hb_eq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hb_eq ▸ hchain (b.1 - a.1 - 1) (by omega)
  have hmu : StrictAnti mu := by
    intro a b hab
    have h1 : mu b < lam b.castSucc := (hint b).2
    have h2 : lam b.castSucc ≤ lam a.succ := by
      by_cases heq : a.succ = b.castSucc
      · rw [heq]
      · have hne_val : a.1 + 1 ≠ b.1 := fun h ↦ heq (Fin.ext h)
        exact (hlam (show a.succ < b.castSucc by
          rw [Fin.lt_def]
          have : a.1 < b.1 := hab
          dsimp
          omega)).le
    exact (h1.trans_le h2).trans (hint a).1
  exact ⟨hmu, hlam⟩

private lemma boley_golub_sq_pos {k : ℕ} {lam : Fin (k + 1) → ℝ} {mu : Fin k → ℝ}
    (hint : StrictInterlaces lam mu) {b : Fin k → ℝ} (hnonneg : ∀ i, 0 ≤ b i)
    (hbsq : ∀ i : Fin k,
      b i ^ 2 = -(∏ j : Fin (k + 1), (mu i - lam j)) /
        (∏ j ∈ Finset.univ.erase i, (mu i - mu j))) :
    ∀ i : Fin k, 0 < b i := by
  rcases strictAnti_of_strictInterlaces hint with ⟨hmu, hlam⟩
  intro i
  have hnum_ne : -(∏ j : Fin (k + 1), (mu i - lam j)) ≠ 0 := by
    rw [neg_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    by_cases hle : j.1 ≤ i.1
    · have h1 : mu i < lam i.castSucc := (hint i).2
      have h2 : lam i.castSucc ≤ lam j :=
        hlam.antitone (show j ≤ i.castSucc by rw [Fin.le_iff_val_le_val]; exact hle)
      linarith
    · have h1 : lam i.succ < mu i := (hint i).1
      have h2 : lam j ≤ lam i.succ :=
        hlam.antitone (show i.succ ≤ j by rw [Fin.le_iff_val_le_val]; dsimp; omega)
      linarith
  have hden_ne : (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_erase] at hj
    exact sub_ne_zero.mpr (hmu.injective.ne hj.1.symm)
  have hsq_ne : b i ^ 2 ≠ 0 := by
    rw [hbsq i]
    exact div_ne_zero hnum_ne hden_ne
  have hbi_ne : b i ≠ 0 := fun h0 ↦ hsq_ne (by simp [h0])
  exact lt_of_le_of_ne (hnonneg i) hbi_ne.symm

private def krylovVec {k : ℕ} (mu b : Fin k → ℝ) (r : Fin k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ b i * mu i ^ r.1)

private def diagEndo {k : ℕ} (mu : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun i : Fin k ↦ mu i * x i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp
    ring

private lemma diagEndo_krylovVec {k : ℕ} (mu b : Fin k → ℝ) (r : Fin k) (hr : r.1 + 1 < k) :
    diagEndo mu (krylovVec mu b r) = krylovVec mu b ⟨r.1 + 1, hr⟩ := by
  ext i
  simp [diagEndo, krylovVec, pow_succ]
  ring

private lemma inner_diagEndo_symm {k : ℕ} (mu : Fin k → ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (diagEndo mu x) y = inner ℝ x (diagEndo mu y) := by
  simp only [PiLp.inner_apply, diagEndo, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change y i * (mu i * x i) = (mu i * y i) * x i
  ring

private lemma linearIndependent_krylovVec {k : ℕ} {mu b : Fin k → ℝ}
    (hmu : Function.Injective mu) (hb : ∀ i, 0 < b i) :
    LinearIndependent ℝ (krylovVec mu b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ i : Fin k, (Matrix.vandermonde mu *ᵥ c) i = 0 := by
    intro i
    have hi : (∑ r : Fin k, c r • krylovVec mu b r) i = 0 := by
      rw [hc]
      rfl
    have hsum_eval : (∑ r : Fin k, c r • krylovVec mu b r) i =
        b i * ∑ r : Fin k, Matrix.vandermonde mu i r * c r := by
      have happ : ∀ (s : Finset (Fin k)) (F : Fin k → EuclideanSpace ℝ (Fin k)),
          (∑ r ∈ s, F r) i = ∑ r ∈ s, F r i := by
        intro s F
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
      rw [happ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change c r * (b i * mu i ^ r.1) = b i * (Matrix.vandermonde mu i r * c r)
      rw [Matrix.vandermonde_apply]
      ring
    rw [hsum_eval] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hb i).ne'
  have hmul0 : Matrix.vandermonde mu *ᵥ c = 0 := funext hcoord
  have hdet : IsUnit (Matrix.vandermonde mu).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hmu)
  have hcancel : (Matrix.vandermonde mu)⁻¹ *ᵥ (Matrix.vandermonde mu *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  intro r
  have h0 : ((Matrix.vandermonde mu)⁻¹ *ᵥ (Matrix.vandermonde mu *ᵥ c)) r = 0 := by
    rw [hmul0, Matrix.mulVec_zero]
    rfl
  rwa [hcancel] at h0

private lemma sum_pow_mul_nodalWeight_eq_zero {k : ℕ} (hk : 2 ≤ k) {mu : Fin k → ℝ}
    (hmu : Function.Injective mu) {r : ℕ} (hr : r < k - 1) :
    ∑ i : Fin k, mu i ^ r * Lagrange.nodalWeight Finset.univ mu i = 0 := by
  let s : Finset (Fin k) := Finset.univ
  have hvs : Set.InjOn mu s := hmu.injOn
  have hdeg : (X ^ r : ℝ[X]).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show r < k by omega)
  have hinterp := Lagrange.eq_interpolate (f := (X ^ r : ℝ[X])) hvs hdeg
  have hlhs : (X ^ r : ℝ[X]).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_X_pow]
    simp [show k - 1 ≠ r by omega]
  have hsum_coeff : ∀ (t : Finset (Fin k)) (F : Fin k → ℝ[X]),
      (∑ i ∈ t, F i).coeff (k - 1) = ∑ i ∈ t, (F i).coeff (k - 1) := by
    intro t F
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, iht]
  rw [hinterp, Lagrange.interpolate_apply, hsum_coeff] at hlhs
  rw [← hlhs]
  symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.eval_X_pow, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul]
  have hmon : (Lagrange.nodal (s.erase i) mu).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (mu j)
  have hndeg : (Lagrange.nodal (s.erase i) mu).natDegree = k - 1 := by
    rw [Lagrange.nodal,
      Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (mu j)]
    simp [s]
  have hlead : (Lagrange.nodal (s.erase i) mu).coeff (k - 1) = 1 := by
    rw [← hndeg]
    exact hmon.leadingCoeff
  rw [hlead, mul_one]

/-- **Krylov–Gram–Schmidt Jacobi Realization**: given strictly interlacing tuples
$\lambda_0 > \mu_0 > \lambda_1 > \dots > \mu_{k-1} > \lambda_k$ ($k \ge 1$), there exists a
Jacobi matrix $J \in \mathcal{S}(P_{k+1})$ with characteristic polynomial
$\prod_j (X - \lambda_j)$, initial diagonal entry $J_{0,0} = \sum \lambda - \sum \mu$, and
terminal diagonal entry bounded between $\lambda_k$ and $\lambda_0$ and given explicitly for
$k \ge 2$ by the Lagrange barycentric weight formula. -/
theorem exists_isJacobiMatrix_of_strictInterlaces {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin (k + 1) → ℝ) (mu : Fin k → ℝ) (hint : StrictInterlaces lam mu) :
    ∃ J : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      IsJacobiMatrix J ∧
      J.charpoly = ∏ j : Fin (k + 1), (X - C (lam j)) ∧
      symmSpectrum J = (List.ofFn lam : Multiset ℝ) ∧
      J 0 0 = (∑ j : Fin (k + 1), lam j) - (∑ i : Fin k, mu i) ∧
      lam ⟨k, by omega⟩ < J ⟨k, by omega⟩ ⟨k, by omega⟩ ∧
      J ⟨k, by omega⟩ ⟨k, by omega⟩ < lam 0 ∧
      (2 ≤ k → ∃ γ : Fin k → ℝ,
        (∀ i : Fin k, γ i ≠ 0) ∧
        (∀ i : Fin k,
          γ i ^ 2 = (∏ j ∈ Finset.univ.erase i, |mu i - mu j|⁻¹) /
            (∏ j : Fin (k + 1), |mu i - lam j|)) ∧
        J ⟨k, by omega⟩ ⟨k, by omega⟩ =
          (∑ i : Fin k, mu i * γ i ^ 2) / (∑ i : Fin k, γ i ^ 2)) := by
  rcases strictAnti_of_strictInterlaces hint with ⟨hmu, hlam⟩
  have hint_weak : Interlaces lam mu := fun i ↦ ⟨(hint i).1.le, (hint i).2.le⟩
  let a : ℝ := (∑ j : Fin (k + 1), lam j) - (∑ i : Fin k, mu i)
  let b : Fin k → ℝ := fun i ↦
    Real.sqrt (-(∏ j : Fin (k + 1), (mu i - lam j)) /
      (∏ j ∈ Finset.univ.erase i, (mu i - mu j)))
  rcases exists_borderedDiagMatrix_of_interlaces lam mu hint_weak hmu.injective with
    ⟨b₀, a₀, ha₀_eq, hb₀_sq, hchar₀, _⟩
  have hb_sq : ∀ i : Fin k,
      b i ^ 2 = -(∏ j : Fin (k + 1), (mu i - lam j)) /
        (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) := by
    intro i
    have hnn : 0 ≤ -(∏ j : Fin (k + 1), (mu i - lam j)) /
        (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) := by
      rw [← hb₀_sq i]
      exact sq_nonneg (b₀ i)
    exact Real.sq_sqrt hnn
  have hb_pos : ∀ i : Fin k, 0 < b i :=
    boley_golub_sq_pos hint (fun i ↦ Real.sqrt_nonneg _) hb_sq
  have hM_char : (borderedDiagMatrix mu b a).charpoly = ∏ j : Fin (k + 1), (X - C (lam j)) := by
    rw [← hchar₀, charpoly_borderedDiagMatrix, charpoly_borderedDiagMatrix, ha₀_eq]
    simp_rw [hb_sq, hb₀_sq]
    rfl
  let f : Fin k → EuclideanSpace ℝ (Fin k) := krylovVec mu b
  let L := diagEndo mu
  have hli : LinearIndependent ℝ f := linearIndependent_krylovVec hmu.injective hb_pos
  let g : Fin k → EuclideanSpace ℝ (Fin k) := InnerProductSpace.gramSchmidt ℝ f
  let q : Fin k → EuclideanSpace ℝ (Fin k) := InnerProductSpace.gramSchmidtNormed ℝ f
  have hq_ortho : Orthonormal ℝ q := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hg_ne : ∀ r : Fin k, g r ≠ 0 := fun r ↦ InnerProductSpace.gramSchmidt_ne_zero r hli
  have hg_norm_pos : ∀ r : Fin k, 0 < ‖g r‖ := fun r ↦ norm_pos_iff.mpr (hg_ne r)
  have hg0 : g ⟨0, hk⟩ = f ⟨0, hk⟩ := by
    dsimp only [g]
    rw [InnerProductSpace.gramSchmidt_def]
    have hempty : Finset.Iio (⟨0, hk⟩ : Fin k) = ∅ := by
      ext x
      simp [Fin.lt_def]
    rw [hempty, Finset.sum_empty, sub_zero]
  have hgf_diag : ∀ r : Fin k, inner ℝ (g r) (f r) = ‖g r‖ ^ 2 := by
    intro r
    dsimp only [g]
    conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ f r]
    rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
    convert add_zero (‖InnerProductSpace.gramSchmidt ℝ f r‖ ^ 2) using 2
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Iio] at hi
    rw [real_inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ f hi.ne', mul_zero]
  have hLg_orth : ∀ (r s : Fin k), r.1 + 1 < s.1 → inner ℝ (g s) (L (g r)) = 0 := by
    intro r s hrs
    have hr1 : r.1 + 1 < k := by omega
    have hmem : g r ∈ Submodule.span ℝ (f '' Set.Iic r) :=
      InnerProductSpace.gramSchmidt_mem_span ℝ f le_rfl
    refine Submodule.span_induction (p := fun v _ ↦ inner ℝ (g s) (L v) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨t, ht, rfl⟩
      rw [Set.mem_Iic, Fin.le_iff_val_le_val] at ht
      have ht1 : t.1 + 1 < k := by omega
      rw [diagEndo_krylovVec mu b t ht1]
      exact InnerProductSpace.gramSchmidt_inv_triangular ℝ f
        (show (⟨t.1 + 1, ht1⟩ : Fin k) < s by rw [Fin.lt_def]; dsimp; omega)
    · simp
    · intro x y _ _ ihx ihy
      rw [map_add, inner_add_right, ihx, ihy, add_zero]
    · intro c x _ ihx
      rw [map_smul, real_inner_smul_right, ihx, mul_zero]
  have hLq_super : ∀ (r : Fin k) (hr : r.1 + 1 < k),
      0 < inner ℝ (q ⟨r.1 + 1, hr⟩) (L (q r)) := by
    intro r hr
    let r1 : Fin k := ⟨r.1 + 1, hr⟩
    let u : EuclideanSpace ℝ (Fin k) :=
      ∑ t ∈ Finset.Iio r, (ℝ ∙ g t).starProjection (f r)
    have hfr : g r = f r - u := InnerProductSpace.gramSchmidt_def ℝ f r
    have hu_mem : u ∈ Submodule.span ℝ (f '' Set.Iio r) := by
      rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ f r]
      refine Submodule.sum_mem _ fun t ht ↦ ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, Finset.mem_Iio.mp ht, rfl⟩)
    have hLu_orth : inner ℝ (g r1) (L u) = 0 := by
      refine Submodule.span_induction (p := fun v _ ↦ inner ℝ (g r1) (L v) = 0) ?_ ?_ ?_ ?_ hu_mem
      · rintro _ ⟨t, ht, rfl⟩
        rw [Set.mem_Iio, Fin.lt_def] at ht
        have ht1 : t.1 + 1 < k := by omega
        rw [diagEndo_krylovVec mu b t ht1]
        exact InnerProductSpace.gramSchmidt_inv_triangular ℝ f
          (show (⟨t.1 + 1, ht1⟩ : Fin k) < r1 by rw [Fin.lt_def]; dsimp [r1]; omega)
      · simp
      · intro x y _ _ ihx ihy
        rw [map_add, inner_add_right, ihx, ihy, add_zero]
      · intro c x _ ihx
        rw [map_smul, real_inner_smul_right, ihx, mul_zero]
    have hg_step : inner ℝ (g r1) (L (g r)) = ‖g r1‖ ^ 2 := by
      rw [hfr, map_sub, inner_sub_right, hLu_orth, sub_zero, diagEndo_krylovVec mu b r hr]
      exact hgf_diag r1
    dsimp [q, InnerProductSpace.gramSchmidtNormed]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hg_step]
    exact mul_pos (inv_pos.mpr (hg_norm_pos r1))
      (mul_pos (inv_pos.mpr (hg_norm_pos r)) (sq_pos_of_pos (hg_norm_pos r1)))
  let M₀ : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := borderedDiagMatrix mu b a
  let U : Matrix (Fin k ⊕ Unit) (Fin (k + 1)) ℝ := Matrix.of fun x s ↦
    if hs : s.1 = 0 then
      match x with
      | .inl _ => 0
      | .inr () => 1
    else
      match x with
      | .inl i => q ⟨s.1 - 1, by omega⟩ i
      | .inr () => 0
  let J : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Uᵀ * M₀ * U
  have hUTU : Uᵀ * U = 1 := by
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Matrix.transpose_apply]
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hs0 : s = 0
      · subst hs0
        simp [U]
      · have hne : (0 : Fin (k + 1)) ≠ s := fun h ↦ hs0 h.symm
        simp [U, hs0, Matrix.one_apply_ne hne]
    · by_cases hs0 : s = 0
      · subst hs0
        simp [U, hr0]
      · have hr0' : ¬(r.1 = 0) := fun h ↦ hr0 (Fin.ext h)
        have hs0' : ¬(s.1 = 0) := fun h ↦ hs0 (Fin.ext h)
        let r' : Fin k := ⟨r.1 - 1, by omega⟩
        let s' : Fin k := ⟨s.1 - 1, by omega⟩
        have hsum_q : (∑ x : Fin k, U (.inl x) r * U (.inl x) s) +
            U (.inr ()) r * U (.inr ()) s = inner ℝ (q r') (q s') := by
          simp only [U, Matrix.of_apply, hr0', hs0', ↓reduceDIte, mul_zero,
            add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, r', s']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        change (∑ x : Fin k, U (.inl x) r * U (.inl x) s) +
          U (.inr ()) r * U (.inr ()) s = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) r s
        rw [hsum_q]
        by_cases hrs : r = s
        · subst hrs
          have hnorm1 : ‖q r'‖ = 1 := hq_ortho.1 r'
          rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, Matrix.one_apply_eq]
        · have hrs' : r' ≠ s' := by
            intro heq
            have hv := congr_arg Fin.val heq
            dsimp [r', s'] at hv
            exact hrs (Fin.ext (by omega))
          rw [hq_ortho.2 hrs', Matrix.one_apply_ne hrs]
  have hJ_char : J.charpoly = ∏ j : Fin (k + 1), (X - C (lam j)) := by
    let e : Fin (k + 1) ≃ (Fin k ⊕ Unit) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) finOneEquiv)
    let U₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U.submatrix e id
    let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := M₀.submatrix e e
    have hU₀TU₀ : U₀ᵀ * U₀ = 1 := by
      rw [← hUTU]
      ext r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.submatrix_apply, id_eq]
      exact e.sum_comp (fun x ↦ U x r * U x s)
    have hU₀U₀T : U₀ * U₀ᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU₀TU₀
    have hJ_eq : J = U₀ᵀ * M₁ * U₀ := by
      ext r s
      simp only [J, Matrix.mul_apply, Matrix.transpose_apply, U₀, M₁, Matrix.submatrix_apply, id_eq]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      exact (e.sum_comp (fun x ↦ U x r * M₀ x (e y))).symm
    have hM₁_char : M₁.charpoly = M₀.charpoly := by
      change (M₀.reindex e.symm e.symm).charpoly = M₀.charpoly
      exact Matrix.charpoly_reindex e.symm M₀
    rw [hJ_eq, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc M₁ U₀ U₀ᵀ, hU₀U₀T, mul_one,
      hM₁_char, hM_char]
  have hJ_symm : J.IsSymm := by
    ext r s
    simp only [J, Matrix.transpose_apply, Matrix.mul_apply]
    have hM₀_symm : M₀.IsSymm := isSymm_borderedDiagMatrix mu b a
    calc
      (∑ y, (∑ x, U x s * M₀ x y) * U y r)
          = ∑ y, ∑ x, U x s * M₀ x y * U y r := by
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_mul _ _ _
      _ = ∑ x, ∑ y, U x s * M₀ x y * U y r := Finset.sum_comm
      _ = ∑ x, (∑ y, U y r * M₀ y x) * U x s := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hM₀_symm.apply y x]
            ring
  have hJ_00 : J 0 0 = a := by
    simp [J, Matrix.mul_apply, Fintype.sum_sum_type, U, M₀, borderedDiagMatrix_def]
  have hJ_0_succ : ∀ s : Fin k,
      J 0 ⟨s.1 + 1, by omega⟩ = inner ℝ (q s) (f ⟨0, hk⟩) := by
    intro s
    have hs0 : ¬((⟨s.1 + 1, by omega⟩ : Fin (k + 1)).1 = 0) := by dsimp; omega
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, U, Matrix.of_apply, Fin.val_zero, ↓reduceDIte,
      hs0, zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_zero, add_zero, M₀,
      borderedDiagMatrix_def, Matrix.fromBlocks_apply₂₁]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, f, krylovVec, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq_eq : q ⟨s.1 + 1 - 1, by omega⟩ = q s := congr_arg q (Fin.ext (by dsimp))
    change b i * q ⟨s.1 + 1 - 1, by omega⟩ i = b i * q s i
    rw [hq_eq]
  have hJ_succ_succ : ∀ r s : Fin k,
      J ⟨r.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ = inner ℝ (q r) (L (q s)) := by
    intro r s
    have hr0 : ¬((⟨r.1 + 1, by omega⟩ : Fin (k + 1)).1 = 0) := by dsimp; omega
    have hs0 : ¬((⟨s.1 + 1, by omega⟩ : Fin (k + 1)).1 = 0) := by dsimp; omega
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, U, Matrix.of_apply, hr0, hs0, ↓reduceDIte,
      zero_mul, add_zero, mul_zero, M₀, borderedDiagMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, diagEndo]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hqr : q ⟨r.1 + 1 - 1, by omega⟩ = q r := congr_arg q (Fin.ext (by dsimp))
    have hqs : q ⟨s.1 + 1 - 1, by omega⟩ = q s := congr_arg q (Fin.ext (by dsimp))
    change q ⟨r.1 + 1 - 1, by omega⟩ i * mu i * q ⟨s.1 + 1 - 1, by omega⟩ i =
      mu i * q s i * q r i
    rw [hqr, hqs]
    ring
  have hJ_tridiag : ∀ i j : Fin (k + 1), 1 < Int.natAbs ((i : ℤ) - j) → J i j = 0 := by
    suffices hlt : ∀ i j : Fin (k + 1), i.1 + 1 < j.1 → J i j = 0 by
      intro i j hdist
      by_cases hij : i.1 < j.1
      · exact hlt i j (by omega)
      · rw [hJ_symm.apply j i]
        exact hlt j i (by omega)
    rintro ⟨i_val, hi_lt⟩ ⟨j_val, hj_lt⟩ hij
    dsimp at hij
    by_cases hi0 : i_val = 0
    · subst hi0
      let s : Fin k := ⟨j_val - 1, by omega⟩
      have hi_eq : (⟨0, hi_lt⟩ : Fin (k + 1)) = 0 := rfl
      have hj_eq : (⟨j_val, hj_lt⟩ : Fin (k + 1)) = ⟨s.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      have hs_pos : (⟨0, hk⟩ : Fin k) < s := by
        rw [Fin.lt_def]
        dsimp [s]
        omega
      rw [hi_eq, hj_eq, hJ_0_succ s]
      dsimp [q, InnerProductSpace.gramSchmidtNormed]
      rw [real_inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℝ f hs_pos, mul_zero]
    · let r : Fin k := ⟨i_val - 1, by omega⟩
      let s : Fin k := ⟨j_val - 1, by omega⟩
      have hi_eq : (⟨i_val, hi_lt⟩ : Fin (k + 1)) = ⟨r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hj_eq : (⟨j_val, hj_lt⟩ : Fin (k + 1)) = ⟨s.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      have hrs : r.1 + 1 < s.1 := by
        dsimp [r, s]
        omega
      rw [hi_eq, hj_eq, hJ_succ_succ r s, ← inner_diagEndo_symm, real_inner_comm]
      dsimp [q, InnerProductSpace.gramSchmidtNormed]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, hLg_orth r s hrs, mul_zero,
        mul_zero]
  have hJ_super : ∀ i : Fin (k + 1), (hi : i.1 + 1 < k + 1) → 0 < J i ⟨i.1 + 1, hi⟩ := by
    rintro ⟨i_val, hi_lt⟩ hi
    dsimp at hi
    change 0 < J ⟨i_val, hi_lt⟩ ⟨i_val + 1, hi⟩
    by_cases hi0 : i_val = 0
    · subst hi0
      have hi_eq : (⟨0, hi_lt⟩ : Fin (k + 1)) = 0 := rfl
      have hi1_eq : (⟨0 + 1, hi⟩ : Fin (k + 1)) = ⟨(⟨0, hk⟩ : Fin k).1 + 1, by omega⟩ := rfl
      rw [hi_eq, hi1_eq, hJ_0_succ ⟨0, hk⟩]
      have hq0_eq : q ⟨0, hk⟩ = ‖g ⟨0, hk⟩‖⁻¹ • g ⟨0, hk⟩ := rfl
      rw [hq0_eq, real_inner_smul_left, hg0, real_inner_self_eq_norm_sq]
      have hf0_pos : 0 < ‖f ⟨0, hk⟩‖ := hg0 ▸ hg_norm_pos ⟨0, hk⟩
      exact mul_pos (inv_pos.mpr hf0_pos) (sq_pos_of_pos hf0_pos)
    · let r : Fin k := ⟨i_val - 1, by omega⟩
      have hr1 : r.1 + 1 < k := by dsimp [r]; omega
      have hi_eq : (⟨i_val, hi_lt⟩ : Fin (k + 1)) = ⟨r.1 + 1, by omega⟩ := by
        apply Fin.ext
        change i_val = i_val - 1 + 1
        omega
      have hi1_eq : (⟨i_val + 1, hi⟩ : Fin (k + 1)) =
          ⟨(⟨r.1 + 1, hr1⟩ : Fin k).1 + 1, Nat.succ_lt_succ hr1⟩ := by
        apply Fin.ext
        change i_val + 1 = i_val - 1 + 1 + 1
        omega
      rw [hi_eq, hi1_eq, hJ_succ_succ r ⟨r.1 + 1, hr1⟩, ← inner_diagEndo_symm, real_inner_comm]
      exact hLq_super r hr1
  let last_k : Fin k := ⟨k - 1, by omega⟩
  have hJ_last_eq : J ⟨k, by omega⟩ ⟨k, by omega⟩ = ∑ i : Fin k, mu i * (q last_k i) ^ 2 := by
    have hk_eq : (⟨k, by omega⟩ : Fin (k + 1)) = ⟨last_k.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp [last_k]; omega)
    rw [hk_eq, hJ_succ_succ last_k last_k]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, diagEndo]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (mu i * q last_k i) * q last_k i = mu i * (q last_k i) ^ 2
    ring
  have hsum_q_sq : ∑ i : Fin k, (q last_k i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hq_ortho.1 last_k, one_pow]
  have hJ_last_gt : lam ⟨k, by omega⟩ < J ⟨k, by omega⟩ ⟨k, by omega⟩ := by
    rw [hJ_last_eq]
    have hex_nz : ∃ i₀ : Fin k, 0 < (q last_k i₀) ^ 2 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin k, (q last_k i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sq_nonneg _)
      linarith
    rcases hex_nz with ⟨i₀, hi₀⟩
    have hmu_gt : ∀ i : Fin k, lam ⟨k, by omega⟩ < mu i := by
      intro i
      have h1 : lam i.succ < mu i := (hint i).1
      have h2 : lam ⟨k, by omega⟩ ≤ lam i.succ :=
        hlam.antitone (show i.succ ≤ ⟨k, by omega⟩ by rw [Fin.le_iff_val_le_val]; dsimp; omega)
      exact h2.trans_lt h1
    have hdiff_pos : 0 < ∑ i : Fin k, (mu i - lam ⟨k, by omega⟩) * (q last_k i) ^ 2 :=
      Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hmu_gt i).le) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hmu_gt i₀)) hi₀⟩
    have hcalc : (∑ i : Fin k, (mu i - lam ⟨k, by omega⟩) * (q last_k i) ^ 2) =
        (∑ i : Fin k, mu i * (q last_k i) ^ 2) - lam ⟨k, by omega⟩ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q_sq, mul_one]
    linarith
  have hJ_last_lt : J ⟨k, by omega⟩ ⟨k, by omega⟩ < lam 0 := by
    rw [hJ_last_eq]
    have hex_nz : ∃ i₀ : Fin k, 0 < (q last_k i₀) ^ 2 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin k, (q last_k i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sq_nonneg _)
      linarith
    rcases hex_nz with ⟨i₀, hi₀⟩
    have hmu_lt : ∀ i : Fin k, mu i < lam 0 := by
      intro i
      have h1 : mu i < lam i.castSucc := (hint i).2
      have h2 : lam i.castSucc ≤ lam 0 :=
        hlam.antitone (Fin.zero_le _)
      exact h1.trans_le h2
    have hdiff_pos : 0 < ∑ i : Fin k, (lam 0 - mu i) * (q last_k i) ^ 2 :=
      Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hmu_lt i).le) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hmu_lt i₀)) hi₀⟩
    have hcalc : (∑ i : Fin k, (lam 0 - mu i) * (q last_k i) ^ 2) =
        lam 0 - (∑ i : Fin k, mu i * (q last_k i) ^ 2) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q_sq, mul_one]
    linarith
  refine ⟨J, ⟨hJ_symm, hJ_tridiag, hJ_super⟩, hJ_char, ?_, hJ_00, hJ_last_gt, hJ_last_lt, ?_⟩
  · change J.charpoly.roots = _
    rw [hJ_char, roots_prod_X_sub_C_fin]
  · intro hk2
    let γ : Fin k → ℝ := fun i ↦ Lagrange.nodalWeight Finset.univ mu i / b i
    let γE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 γ
    have hγ_ne : ∀ i : Fin k, γ i ≠ 0 := fun i ↦
      div_ne_zero (Lagrange.nodalWeight_ne_zero hmu.injective.injOn (Finset.mem_univ i))
        (hb_pos i).ne'
    have hγ_orth_f : ∀ r : Fin k, r < last_k → inner ℝ (f r) γE = 0 := by
      intro r hr
      rw [Fin.lt_def] at hr
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, f, krylovVec, γE, γ]
      have hrew : (∑ i : Fin k, (Lagrange.nodalWeight Finset.univ mu i / b i) *
          (b i * mu i ^ r.1)) =
          ∑ i : Fin k, mu i ^ r.1 * Lagrange.nodalWeight Finset.univ mu i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi : b i ≠ 0 := (hb_pos i).ne'
        field_simp [hbi]
      rw [hrew]
      exact sum_pow_mul_nodalWeight_eq_zero hk2 hmu.injective (by dsimp [last_k] at hr; exact hr)
    have hγ_orth_q : ∀ r : Fin k, r ≠ last_k → inner ℝ (q r) γE = 0 := by
      intro r hr_ne
      have hr_lt : r < last_k := by
        rw [Fin.lt_def]
        have : r.1 ≠ k - 1 := fun h ↦ hr_ne (Fin.ext h)
        have := r.2
        dsimp [last_k]
        omega
      have hq_mem : q r ∈ Submodule.span ℝ (f '' Set.Iio last_k) := by
        rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ f last_k,
          ← InnerProductSpace.span_gramSchmidtNormed f (Set.Iio last_k)]
        exact Submodule.subset_span ⟨r, hr_lt, rfl⟩
      refine Submodule.span_induction (p := fun v _ ↦ inner ℝ v γE = 0) ?_ ?_ ?_ ?_ hq_mem
      · rintro _ ⟨t, ht, rfl⟩
        exact hγ_orth_f t ht
      · simp
      · intro x y _ _ ihx ihy
        rw [inner_add_left, ihx, ihy, add_zero]
      · intro c x _ ihx
        rw [real_inner_smul_left, ihx, mul_zero]
    let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Fintype.card (Fin k) := by simp
    let B : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
      InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
    have hB_coe : ∀ r : Fin k, (B r : EuclideanSpace ℝ (Fin k)) = q r := by
      intro r
      have hqr_ne : InnerProductSpace.gramSchmidtNormed ℝ f r ≠ 0 := by
        intro h0
        have hn := hq_ortho.1 r
        dsimp [q] at hn
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      exact InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim hqr_ne
    have hγ_span : γE = inner ℝ (q last_k) γE • q last_k := by
      conv_lhs => rw [← B.sum_repr' γE]
      rw [Finset.sum_eq_single last_k]
      · rw [hB_coe]
      · intro r _ hr_ne
        rw [hB_coe, hγ_orth_q r hr_ne, zero_smul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    have hγE_ne : γE ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hk⟩
      exact hγ_ne ⟨0, hk⟩ this
    let c : ℝ := inner ℝ (q last_k) γE
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hγE_ne
      rw [hγ_span]
      change c • q last_k = 0
      rw [hc0, zero_smul]
    have hγ_i : ∀ i : Fin k, γ i = c * q last_k i := fun i ↦
      congr_fun (congr_arg WithLp.ofLp hγ_span) i
    have hsum_γ_sq : ∑ i : Fin k, γ i ^ 2 = c ^ 2 := by
      have : (∑ i : Fin k, γ i ^ 2) = ∑ i : Fin k, c ^ 2 * (q last_k i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hγ_i i]
        ring
      rw [this, ← Finset.mul_sum, hsum_q_sq, mul_one]
    have hJ_bary : J ⟨k, by omega⟩ ⟨k, by omega⟩ =
        (∑ i : Fin k, mu i * γ i ^ 2) / (∑ i : Fin k, γ i ^ 2) := by
      rw [hJ_last_eq, hsum_γ_sq]
      have hnum : (∑ i : Fin k, mu i * γ i ^ 2) =
          c ^ 2 * ∑ i : Fin k, mu i * (q last_k i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hγ_i i]
        ring
      rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]
    refine ⟨γ, hγ_ne, ?_, hJ_bary⟩
    intro i
    have habs : γ i ^ 2 = |γ i ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
    rw [habs]
    dsimp [γ]
    rw [div_pow, abs_div, hb_sq i, abs_div, abs_neg, Lagrange.nodalWeight, ← Finset.prod_pow,
      Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    simp_rw [abs_pow, abs_inv, sq]
    have hden_pos : 0 < ∏ x ∈ Finset.univ.erase i, |mu i - mu x| :=
      Finset.prod_pos fun x hx ↦
        abs_pos.mpr (sub_ne_zero.mpr (hmu.injective.ne (Finset.mem_erase.mp hx).1.symm))
    have hprod_split : (∏ x ∈ Finset.univ.erase i, |mu i - mu x|⁻¹ * |mu i - mu x|⁻¹) =
        (∏ x ∈ Finset.univ.erase i, |mu i - mu x|⁻¹) *
          (∏ x ∈ Finset.univ.erase i, |mu i - mu x|)⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hprod_split, div_div_eq_mul_div, mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]

/-- **Dual-Leaf Avoidance for Path Jacobi Matrices**: for $m \ge 4$ (`k = m - 1 ≥ 3`), any strictly
decreasing spectrum $\lambda : \mathrm{Fin}\;m \to \mathbb{R}$, and any two forbidden values
$c_1, c_2 \in \mathbb{R}$, there exists a Jacobi matrix $J \in \mathcal{S}(P_m)$ with spectrum
$\lambda$ such that $J_{0,0} \ne c_1$ and $J_{m-1,m-1} \ne c_2$. -/
theorem exists_isJacobiMatrix_avoiding_leaves {m : ℕ} (hm : 4 ≤ m)
    (lam : Fin m → ℝ) (hlam : StrictAnti lam) (c₁ c₂ : ℝ) :
    ∃ J : Matrix (Fin m) (Fin m) ℝ,
      IsJacobiMatrix J ∧
      symmSpectrum J = (List.ofFn lam : Multiset ℝ) ∧
      J ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ c₁ ∧
      J ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ ≠ c₂ := by
  let k : ℕ := m - 1
  have hk_eq : k + 1 = m := by omega
  have hk3 : 3 ≤ k := by omega
  let lam' : Fin (k + 1) → ℝ := fun j ↦ lam (j.cast hk_eq)
  have hlam' : StrictAnti lam' := fun a b hab ↦ hlam (by exact hab)
  suffices h : ∃ J' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      IsJacobiMatrix J' ∧
      symmSpectrum J' = (List.ofFn lam' : Multiset ℝ) ∧
      J' 0 0 ≠ c₁ ∧
      J' ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ c₂ by
    rcases h with ⟨J', hJ', hspec', h0', hk'⟩
    let e : Fin (k + 1) ≃ Fin m := finCongr hk_eq
    let J : Matrix (Fin m) (Fin m) ℝ := J'.reindex e e
    refine ⟨J, ?_, ?_, ?_, ?_⟩
    · refine ⟨hJ'.1.submatrix e.symm, ?_, ?_⟩
      · intro i j hdist
        simp only [J, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact hJ'.2.1 (e.symm i) (e.symm j) (by simpa [e] using hdist)
      · intro i hi
        have hi' : (e.symm i).1 + 1 < k + 1 := by
          dsimp [e]
          omega
        have he_succ : e.symm ⟨i.1 + 1, hi⟩ = ⟨(e.symm i).1 + 1, hi'⟩ :=
          Fin.ext (by dsimp [e])
        simp only [J, Matrix.reindex_apply, Matrix.submatrix_apply, he_succ]
        exact hJ'.2.2 (e.symm i) hi'
    · change (J'.reindex e e).charpoly.roots = _
      rw [Matrix.charpoly_reindex]
      change symmSpectrum J' = _
      rw [hspec']
      apply congr_arg Multiset.ofList
      refine List.ext_getElem (by simp [hk_eq]) fun r hr1 hr2 ↦ ?_
      simp only [List.getElem_ofFn, lam']
      congr 1
    · have he0 : e.symm ⟨0, by omega⟩ = 0 := Fin.ext (by dsimp [e])
      simp only [J, Matrix.reindex_apply, Matrix.submatrix_apply, he0]
      exact h0'
    · have he_last : e.symm ⟨m - 1, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (by dsimp [e, k])
      simp only [J, Matrix.reindex_apply, Matrix.submatrix_apply, he_last]
      exact hk'
  let u₁ : ℝ := (lam' 0 + lam' ⟨1, by omega⟩) / 2
  let u₂ : ℝ := (2 * lam' 0 + lam' ⟨1, by omega⟩) / 3
  have hlam01 : lam' ⟨1, by omega⟩ < lam' 0 := hlam' (by rw [Fin.lt_def]; dsimp; omega)
  have hu_ne : u₁ ≠ u₂ := by
    dsimp [u₁, u₂]
    linarith
  let mkMu : ℝ → ℝ → Fin k → ℝ := fun u ε i ↦
    if i.1 = 0 then u
    else if i.1 = k - 1 then lam' ⟨k, by omega⟩ + ε
    else (lam' i.castSucc + lam' i.succ) / 2
  have hgap : 0 < lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩ :=
    sub_pos.mpr (hlam' (by rw [Fin.lt_def]; dsimp; omega))
  have hstrict : ∀ u ε : ℝ, lam' ⟨1, by omega⟩ < u → u < lam' 0 →
      0 < ε → ε ≤ (lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩) / 2 →
      StrictInterlaces lam' (mkMu u ε) := by
    intro u ε hu_lo hu_hi hε_pos hε_le i
    dsimp [mkMu]
    by_cases hi0 : i.1 = 0
    · have hc : i.castSucc = 0 := Fin.ext hi0
      have hs : i.succ = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hi0, ↓reduceIte, hc, hs]
      exact ⟨hu_lo, hu_hi⟩
    · simp only [hi0, ↓reduceIte]
      by_cases hik : i.1 = k - 1
      · have hc : i.castSucc = ⟨k - 1, by omega⟩ := Fin.ext hik
        have hs : i.succ = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hik, ↓reduceIte, hc, hs]
        constructor <;> linarith
      · simp only [hik, ↓reduceIte]
        have hstep : lam' i.succ < lam' i.castSucc :=
          hlam' (by rw [Fin.lt_def]; dsimp; omega)
        constructor <;> linarith
  have hsum_diff : ∀ ε : ℝ,
      ((∑ j : Fin (k + 1), lam' j) - (∑ i : Fin k, mkMu u₁ ε i)) -
      ((∑ j : Fin (k + 1), lam' j) - (∑ i : Fin k, mkMu u₂ ε i)) = u₂ - u₁ := by
    intro ε
    have hsum_u : ∀ u : ℝ, (∑ i : Fin k, mkMu u ε i) =
        u + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, mkMu u ε i := by
      intro u
      have h := (Finset.add_sum_erase Finset.univ (mkMu u ε) (Finset.mem_univ ⟨0, by omega⟩)).symm
      rw [h]
      simp [mkMu]
    have herase_eq : (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, mkMu u₁ ε i) =
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, mkMu u₂ ε i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [mkMu, hi0]
    rw [hsum_u u₁, hsum_u u₂, herase_eq]
    ring
  by_cases hc₂ : c₂ ≤ lam' ⟨k, by omega⟩
  · let ε₀ : ℝ := (lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩) / 2
    have h1 := exists_isJacobiMatrix_of_strictInterlaces (by omega) lam' (mkMu u₁ ε₀)
      (hstrict u₁ ε₀ (by dsimp [u₁]; linarith) (by dsimp [u₁]; linarith) (by dsimp [ε₀]; linarith)
        le_rfl)
    have h2 := exists_isJacobiMatrix_of_strictInterlaces (by omega) lam' (mkMu u₂ ε₀)
      (hstrict u₂ ε₀ (by dsimp [u₂]; linarith) (by dsimp [u₂]; linarith) (by dsimp [ε₀]; linarith)
        le_rfl)
    rcases h1 with ⟨J₁, hJ₁, _, hsp₁, hJ₁_0, hJ₁_gt, _, _⟩
    rcases h2 with ⟨J₂, hJ₂, _, hsp₂, hJ₂_0, hJ₂_gt, _, _⟩
    by_cases ha1 : J₁ 0 0 ≠ c₁
    · exact ⟨J₁, hJ₁, hsp₁, ha1, (hc₂.trans_lt hJ₁_gt).ne'⟩
    · push Not at ha1
      have ha2 : J₂ 0 0 ≠ c₁ := by
        intro ha2_eq
        have hd := hsum_diff ε₀
        rw [← hJ₁_0, ← hJ₂_0, ha1, ha2_eq, sub_self] at hd
        exact hu_ne (sub_eq_zero.mp hd.symm).symm
      exact ⟨J₂, hJ₂, hsp₂, ha2, (hc₂.trans_lt hJ₂_gt).ne'⟩
  · push Not at hc₂
    let δ : ℝ := min ((lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩) / 2)
      ((c₂ - lam' ⟨k, by omega⟩) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_gap : δ ≤ (lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩) / 2 := min_le_left _ _
    have hδ_c₂ : δ ≤ (c₂ - lam' ⟨k, by omega⟩) / 2 := min_le_right _ _
    let spanL : ℝ := lam' 0 - lam' ⟨k, by omega⟩
    have hspan_pos : 0 < spanL := sub_pos.mpr (hlam' (by rw [Fin.lt_def]; dsimp; omega))
    let R : ℝ := max 1 spanL
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let last_k : Fin k := ⟨k - 1, by omega⟩
    let baseMu : ℝ → Fin k → ℝ := fun u i ↦ mkMu u δ i
    have hbound_for_u : ∀ u : ℝ, lam' ⟨1, by omega⟩ < u → u < lam' 0 →
        ∃ K_u : ℝ, 0 ≤ K_u ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          ∀ γ : Fin k → ℝ,
            (∀ i : Fin k,
              γ i ^ 2 = (∏ j ∈ Finset.univ.erase i, |mkMu u ε i - mkMu u ε j|⁻¹) /
                (∏ j : Fin (k + 1), |mkMu u ε i - lam' j|)) →
            (∑ i : Fin k, mkMu u ε i * γ i ^ 2) / (∑ i : Fin k, γ i ^ 2) ≤
              lam' ⟨k, by omega⟩ + ε * (1 + K_u) := by
      intro u hu_lo hu_hi
      let S_low : Finset (Fin k) := Finset.univ.erase last_k
      let M_term : Fin k → ℝ := fun i ↦
        ((∏ j ∈ (Finset.univ.erase i).erase last_k, |baseMu u i - baseMu u j|⁻¹) *
          (2 / (lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩))) /
          (∏ j : Fin (k + 1), |baseMu u i - lam' j|)
      have hM_nonneg : ∀ i ∈ S_low, 0 ≤ M_term i := by
        intro i _
        refine div_nonneg (mul_nonneg ?_ (div_nonneg (by norm_num) hgap.le)) ?_
        · exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
        · exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      let M_sum : ℝ := ∑ i ∈ S_low, M_term i
      let K_u : ℝ := spanL * R ^ (2 * k - 1) * M_sum
      refine ⟨K_u, mul_nonneg (mul_nonneg hspan_pos.le (pow_nonneg hR_pos.le _))
        (Finset.sum_nonneg hM_nonneg), ?_⟩
      intro ε hε_pos hε_le γ hγ_sq
      have hint_u := hstrict u ε hu_lo hu_hi hε_pos (hε_le.trans hδ_gap)
      rcases strictAnti_of_strictInterlaces hint_u with ⟨hmu_u, _⟩
      have hγ_le_M : ∀ i ∈ S_low, γ i ^ 2 ≤ M_term i := by
        intro i hi
        have hi_ne : i ≠ last_k := (Finset.mem_erase.mp hi).1
        have hi_ne_val : i.1 ≠ k - 1 := fun h ↦ hi_ne (Fin.ext h)
        have hmu_eq_base : mkMu u ε i = baseMu u i := by
          simp [baseMu, mkMu, hi_ne_val]
        rw [hγ_sq i]
        have hden_eq : (∏ j : Fin (k + 1), |mkMu u ε i - lam' j|) =
            ∏ j : Fin (k + 1), |baseMu u i - lam' j| := by
          simp_rw [hmu_eq_base]
        have hden_pos : 0 < ∏ j : Fin (k + 1), |baseMu u i - lam' j| := by
          rw [← hden_eq]
          refine Finset.prod_pos fun j _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
          by_cases hle : j.1 ≤ i.1
          · have h1 := (hint_u i).2
            have h2 := hlam'.antitone
              (show j ≤ i.castSucc by rw [Fin.le_iff_val_le_val]; exact hle)
            linarith
          · have h1 := (hint_u i).1
            have h2 := hlam'.antitone
              (show i.succ ≤ j by rw [Fin.le_iff_val_le_val]; dsimp; omega)
            linarith
        rw [hden_eq]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hlast_mem : last_k ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hlast_mem, mul_comm]
        have hrest_eq :
            (∏ j ∈ (Finset.univ.erase i).erase last_k, |mkMu u ε i - mkMu u ε j|⁻¹) =
              ∏ j ∈ (Finset.univ.erase i).erase last_k, |baseMu u i - baseMu u j|⁻¹ := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj_ne_last : j.1 ≠ k - 1 := fun h ↦
            (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [baseMu, mkMu, hi_ne_val, hj_ne_last]
        rw [hrest_eq]
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
        have hi_ge : lam' ⟨k - 1, by omega⟩ ≤ mkMu u ε i := by
          have h1 : lam' i.succ < mkMu u ε i := (hint_u i).1
          have h2 : lam' ⟨k - 1, by omega⟩ ≤ lam' i.succ :=
            hlam'.antitone (show i.succ ≤ ⟨k - 1, by omega⟩ by
              rw [Fin.le_iff_val_le_val]
              have := i.2
              dsimp
              omega)
          exact (h2.trans_lt h1).le
        have hlast_val : mkMu u ε last_k = lam' ⟨k, by omega⟩ + ε := by
          have hk0 : ¬(last_k.1 = 0) := by dsimp [last_k]; omega
          simp [mkMu, last_k, hk0]
        have hdiff_ge : (lam' ⟨k - 1, by omega⟩ - lam' ⟨k, by omega⟩) / 2 ≤
            |mkMu u ε i - mkMu u ε last_k| := by
          rw [hlast_val]
          have hε_bound := hε_le.trans hδ_gap
          have hpos_sub : 0 < mkMu u ε i - (lam' ⟨k, by omega⟩ + ε) := by linarith
          rw [abs_of_pos hpos_sub]
          linarith
        have habs_pos : 0 < |mkMu u ε i - mkMu u ε last_k| :=
          abs_pos.mpr (sub_ne_zero.mpr (hmu_u.injective.ne hi_ne))
        rw [le_div_iff₀ hgap, mul_comm, ← div_eq_mul_inv, div_le_iff₀ habs_pos]
        linarith
      have hlast_val : mkMu u ε last_k = lam' ⟨k, by omega⟩ + ε := by
        have hk0 : ¬(last_k.1 = 0) := by dsimp [last_k]; omega
        simp [mkMu, last_k, hk0]
      have hγ_last_ge : 1 / (ε * R ^ (2 * k - 1)) ≤ γ last_k ^ 2 := by
        rw [hγ_sq last_k]
        have hnum_ge : (R⁻¹) ^ (k - 1) ≤
            ∏ j ∈ Finset.univ.erase last_k, |mkMu u ε last_k - mkMu u ε j|⁻¹ := by
          calc
            (R⁻¹) ^ (k - 1) = ∏ _j ∈ Finset.univ.erase last_k, R⁻¹ := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j ∈ Finset.univ.erase last_k, |mkMu u ε last_k - mkMu u ε j|⁻¹ := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hR_pos.le) fun j hj ↦ ?_
              have hj_ne : j ≠ last_k := (Finset.mem_erase.mp hj).1
              have hpos_abs : 0 < |mkMu u ε last_k - mkMu u ε j| :=
                abs_pos.mpr (sub_ne_zero.mpr (hmu_u.injective.ne hj_ne.symm))
              have hle_R : |mkMu u ε last_k - mkMu u ε j| ≤ R := by
                have hj_hi : mkMu u ε j < lam' 0 :=
                  (hint_u j).2.trans_le (hlam'.antitone (Fin.zero_le _))
                have hj_lo : lam' ⟨k, by omega⟩ < mkMu u ε j :=
                  (hlam'.antitone (show j.succ ≤ ⟨k, by omega⟩ by
                    rw [Fin.le_iff_val_le_val]; dsimp; omega)).trans_lt (hint_u j).1
                have hl_hi : mkMu u ε last_k < lam' 0 :=
                  (hint_u last_k).2.trans_le (hlam'.antitone (Fin.zero_le _))
                have hl_lo : lam' ⟨k, by omega⟩ < mkMu u ε last_k :=
                  (hlam'.antitone (show last_k.succ ≤ ⟨k, by omega⟩ by
                    rw [Fin.le_iff_val_le_val]; dsimp [last_k]; omega)).trans_lt
                    (hint_u last_k).1
                have habs_le : |mkMu u ε last_k - mkMu u ε j| ≤ spanL :=
                  abs_sub_le_iff.mpr ⟨by dsimp [spanL]; linarith, by dsimp [spanL]; linarith⟩
                exact habs_le.trans (le_max_right 1 spanL)
              exact inv_anti₀ hpos_abs hle_R
        have hden_pos : 0 < ∏ j : Fin (k + 1), |mkMu u ε last_k - lam' j| := by
          refine Finset.prod_pos fun j _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
          by_cases hle : j.1 ≤ last_k.1
          · have h1 := (hint_u last_k).2
            have h2 := hlam'.antitone
              (show j ≤ last_k.castSucc by rw [Fin.le_iff_val_le_val]; exact hle)
            linarith
          · have h1 := (hint_u last_k).1
            have h2 := hlam'.antitone (show last_k.succ ≤ j by
              rw [Fin.le_iff_val_le_val]
              dsimp [last_k] at hle ⊢
              omega)
            linarith
        have hden_le : (∏ j : Fin (k + 1), |mkMu u ε last_k - lam' j|) ≤ ε * R ^ k := by
          let end_idx : Fin (k + 1) := ⟨k, by omega⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ end_idx)]
          have hend_eq : |mkMu u ε last_k - lam' end_idx| = ε := by
            dsimp [end_idx]
            rw [hlast_val, add_sub_cancel_left, abs_of_pos hε_pos]
          rw [hend_eq]
          refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
          calc
            (∏ j ∈ Finset.univ.erase end_idx, |mkMu u ε last_k - lam' j|)
                ≤ ∏ _j ∈ Finset.univ.erase end_idx, R := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
                  have hl_hi : mkMu u ε last_k < lam' 0 :=
                    (hint_u last_k).2.trans_le (hlam'.antitone (Fin.zero_le _))
                  have hl_lo : lam' ⟨k, by omega⟩ < mkMu u ε last_k :=
                    (hlam'.antitone (show last_k.succ ≤ ⟨k, by omega⟩ by
                      rw [Fin.le_iff_val_le_val]; dsimp [last_k]; omega)).trans_lt
                      (hint_u last_k).1
                  have hj_hi : lam' j ≤ lam' 0 := hlam'.antitone (Fin.zero_le _)
                  have hj_lo : lam' ⟨k, by omega⟩ ≤ lam' j :=
                    hlam'.antitone (show j ≤ ⟨k, by omega⟩ by
                      rw [Fin.le_iff_val_le_val]; dsimp; omega)
                  have habs_le : |mkMu u ε last_k - lam' j| ≤ spanL :=
                    abs_sub_le_iff.mpr ⟨by dsimp [spanL]; linarith, by dsimp [spanL]; linarith⟩
                  exact habs_le.trans (le_max_right 1 spanL)
            _ = R ^ k := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fin]
                  simp
        have halg : 1 / (ε * R ^ (2 * k - 1)) = (R⁻¹) ^ (k - 1) / (ε * R ^ k) := by
          have hpow_eq : R ^ (2 * k - 1) = R ^ (k - 1) * R ^ k := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow_eq, inv_pow]
          have hR1 : R ^ (k - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
          have hR2 : R ^ k ≠ 0 := pow_ne_zero _ hR_pos.ne'
          field_simp [hε_pos.ne', hR1, hR2]
        rw [halg]
        exact (div_le_div_of_nonneg_left (pow_nonneg (inv_nonneg.mpr hR_pos.le) _)
          hden_pos hden_le).trans
          (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
      have hγ_last_pos : 0 < γ last_k ^ 2 :=
        lt_of_lt_of_le (div_pos zero_lt_one (mul_pos hε_pos (pow_pos hR_pos _))) hγ_last_ge
      have htot_ge : γ last_k ^ 2 ≤ ∑ i : Fin k, γ i ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last_k)]
        linarith [Finset.sum_nonneg (s := S_low) (fun i _ ↦ sq_nonneg (γ i))]
      have htot_pos : 0 < ∑ i : Fin k, γ i ^ 2 := lt_of_lt_of_le hγ_last_pos htot_ge
      have hshift :
          (∑ i : Fin k, mkMu u ε i * γ i ^ 2) / (∑ i : Fin k, γ i ^ 2) - lam' ⟨k, by omega⟩ =
            (∑ i : Fin k, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) /
              (∑ i : Fin k, γ i ^ 2) := by
        have hsub_sum :
            (∑ i : Fin k, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) =
              (∑ i : Fin k, mkMu u ε i * γ i ^ 2) -
                lam' ⟨k, by omega⟩ * ∑ i : Fin k, γ i ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsub_sum, sub_div, mul_div_cancel_right₀ _ htot_pos.ne']
      have hnum_split :
          (∑ i : Fin k, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) ≤
            ε * (∑ i : Fin k, γ i ^ 2) + spanL * M_sum := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last_k),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ γ i ^ 2) (Finset.mem_univ last_k)]
        have hlast_term : (mkMu u ε last_k - lam' ⟨k, by omega⟩) * γ last_k ^ 2 =
            ε * γ last_k ^ 2 := by
          rw [hlast_val, add_sub_cancel_left]
        rw [hlast_term, mul_add]
        have hlow_bound :
            (∑ i ∈ S_low, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) ≤ spanL * M_sum := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_hi : mkMu u ε i ≤ lam' 0 :=
            ((hint_u i).2.trans_le (hlam'.antitone (Fin.zero_le _))).le
          have hi_lo : lam' ⟨k, by omega⟩ ≤ mkMu u ε i :=
            ((hlam'.antitone (show i.succ ≤ ⟨k, by omega⟩ by
              rw [Fin.le_iff_val_le_val]; dsimp; omega)).trans_lt (hint_u i).1).le
          exact mul_le_mul (by dsimp [spanL]; linarith) (hγ_le_M i hi) (sq_nonneg _) hspan_pos.le
        have hε_nonneg : 0 ≤ ε * ∑ i ∈ S_low, γ i ^ 2 :=
          mul_nonneg hε_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        linarith
      have hinv_tot : (∑ i : Fin k, γ i ^ 2)⁻¹ ≤ ε * R ^ (2 * k - 1) := by
        have hpos_den : 0 < ε * R ^ (2 * k - 1) := mul_pos hε_pos (pow_pos hR_pos _)
        have h1 : (ε * R ^ (2 * k - 1))⁻¹ ≤ ∑ i : Fin k, γ i ^ 2 := by
          simpa [one_div] using hγ_last_ge.trans htot_ge
        exact inv_le_of_inv_le₀ hpos_den h1
      have hdiv_bound :
          (∑ i : Fin k, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) /
            (∑ i : Fin k, γ i ^ 2) ≤ ε + ε * K_u := by
        calc
          (∑ i : Fin k, (mkMu u ε i - lam' ⟨k, by omega⟩) * γ i ^ 2) /
              (∑ i : Fin k, γ i ^ 2)
              ≤ (ε * (∑ i : Fin k, γ i ^ 2) + spanL * M_sum) /
                  (∑ i : Fin k, γ i ^ 2) :=
                div_le_div_of_nonneg_right hnum_split htot_pos.le
          _ = ε + (spanL * M_sum) * (∑ i : Fin k, γ i ^ 2)⁻¹ := by
                rw [add_div, mul_div_cancel_right₀ _ htot_pos.ne', div_eq_mul_inv]
          _ ≤ ε + (spanL * M_sum) * (ε * R ^ (2 * k - 1)) := by
                have hnn : 0 ≤ spanL * M_sum :=
                  mul_nonneg hspan_pos.le (Finset.sum_nonneg hM_nonneg)
                linarith [mul_le_mul_of_nonneg_left hinv_tot hnn]
          _ = ε + ε * K_u := by
                dsimp [K_u]
                ring
      linarith
    rcases hbound_for_u u₁ (by dsimp [u₁]; linarith) (by dsimp [u₁]; linarith) with
      ⟨K₁, hK₁_nn, hK₁⟩
    rcases hbound_for_u u₂ (by dsimp [u₂]; linarith) (by dsimp [u₂]; linarith) with
      ⟨K₂, hK₂_nn, hK₂⟩
    let ε : ℝ := δ / (1 + K₁ + K₂)
    have hdenK : 1 ≤ 1 + K₁ + K₂ := by linarith
    have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
    have hε_le : ε ≤ δ := div_le_self hδ_pos.le hdenK
    rcases exists_isJacobiMatrix_of_strictInterlaces (by omega) lam' (mkMu u₁ ε)
      (hstrict u₁ ε (by dsimp [u₁]; linarith) (by dsimp [u₁]; linarith) hε_pos
        (hε_le.trans hδ_gap)) with ⟨J₁, hJ₁, _, hsp₁, hJ₁_0, _, _, hbary₁⟩
    rcases exists_isJacobiMatrix_of_strictInterlaces (by omega) lam' (mkMu u₂ ε)
      (hstrict u₂ ε (by dsimp [u₂]; linarith) (by dsimp [u₂]; linarith) hε_pos
        (hε_le.trans hδ_gap)) with ⟨J₂, hJ₂, _, hsp₂, hJ₂_0, _, _, hbary₂⟩
    rcases hbary₁ (by omega) with ⟨γ₁, _, hγ₁_sq, hJ₁_last⟩
    rcases hbary₂ (by omega) with ⟨γ₂, _, hγ₂_sq, hJ₂_last⟩
    have hJ₁_lt_c₂ : J₁ ⟨k, by omega⟩ ⟨k, by omega⟩ < c₂ := by
      have hb1 := hK₁ ε hε_pos hε_le γ₁ hγ₁_sq
      rw [← hJ₁_last] at hb1
      have hmul_le : ε * (1 + K₁) ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hJ₂_lt_c₂ : J₂ ⟨k, by omega⟩ ⟨k, by omega⟩ < c₂ := by
      have hb2 := hK₂ ε hε_pos hε_le γ₂ hγ₂_sq
      rw [← hJ₂_last] at hb2
      have hmul_le : ε * (1 + K₂) ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    by_cases ha1 : J₁ 0 0 ≠ c₁
    · exact ⟨J₁, hJ₁, hsp₁, ha1, hJ₁_lt_c₂.ne⟩
    · push Not at ha1
      have ha2 : J₂ 0 0 ≠ c₁ := by
        intro ha2_eq
        have hd := hsum_diff ε
        rw [← hJ₁_0, ← hJ₂_0, ha1, ha2_eq, sub_self] at hd
        exact hu_ne (sub_eq_zero.mp hd.symm).symm
      exact ⟨J₂, hJ₂, hsp₂, ha2, hJ₂_lt_c₂.ne⟩

end Papers.arxiv_2303_09739

end
