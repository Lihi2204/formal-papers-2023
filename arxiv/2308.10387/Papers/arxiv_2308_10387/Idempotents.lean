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

public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2308_10387.Basic

/-!
# Orthogonal Idempotent Basis of $R[t_1, \ldots, t_n]$

This module formalizes Section 2.1 of Kim-Kim (`arXiv:2308.10387`):

- The multivariate Lagrange polynomials $\tilde{b}_{k_1, \ldots, k_n} \in R[X_1, \ldots, X_n]$
  (`tildeB`) and their evaluations $b_{k_1, \ldots, k_n} \in R[t_1, \ldots, t_n]$ (`b`, `bSub`).
- Lemma 2.4: eigenrelations $t_i b_k = u_{k_i} b_k$ and
  $f(t_1, \ldots, t_n) b_k = f(u_{k_1}, \ldots, u_{k_n}) b_k$, pairwise
  orthogonality and idempotency (`b_mul_b`), partition of unity $\sum_k b_k = 1$ (`sum_b`),
  and the $R$-basis `idempotentBasis` of $R[t_1, \ldots, t_n]$.
- Expansion of $B_j$ in the idempotent basis (`tildeBPoly`, `B_eq_sum_b`, `main.tex:815-827`).
- Lemma 2.5: commutation formula for
  $T_p b_k - b_{s_p \cdot k} T_p$ (`T_mul_b_sub_b_mul_T`).

## Source correspondence

- `arXiv:2308.10387`, Section 2.1, Lemma 2.4, `B_eq_sum_b`
  (`main.tex:826`), and Lemma 2.5, `main.tex:754-912`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial TauCeti TauCeti.BraidGroup

section OrthogonalIdempotents

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

private theorem polyEvalHom_aeval_X (i : Fin n) (P : R[X]) :
    polyEvalHom q u hΔ n (Polynomial.aeval (MvPolynomial.X (R := R) i) P) =
      Polynomial.aeval (t q u hΔ i) P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial m c => simp

private theorem polyEvalSubalgebraHom_aeval_X (i : Fin n) (P : R[X]) :
    ((polyEvalSubalgebraHom q u hΔ n (Polynomial.aeval (MvPolynomial.X (R := R) i) P) :
        ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      Polynomial.aeval (t q u hΔ i) P := by
  rw [coe_polyEvalSubalgebraHom, polyEvalHom_aeval_X]

private theorem mvAeval_aeval_X (v : Fin n → R) (i : Fin n) (P : R[X]) :
    MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X (R := R) i) P) = P.eval (v i) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, Polynomial.eval_add]
  | monomial m c => simp

/-- Multivariate Lagrange interpolation polynomial
$\tilde{b}_{k_1, \ldots, k_n} = \prod_{i=1}^n \prod_{j \ne k_i} \frac{X_i - u_j}{u_{k_i} - u_j}$
in $R[X_1, \ldots, X_n]$ (`main.tex:762`). -/
noncomputable def tildeB (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (k : Fin n → Fin r) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k i))

theorem tildeB_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (k : Fin n → Fin r) :
    tildeB u hΔ k =
      ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k i)) := by
  rfl

/-- Explicit double-product formula for $\tilde{b}_k$ matching `main.tex:762`. -/
theorem tildeB_eq_prod (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (k : Fin n → Fin r) :
    tildeB u hΔ k =
      ∏ i : Fin n, ∏ j ∈ (Finset.univ.erase (k i)).attach,
        (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) •
          (MvPolynomial.X i - MvPolynomial.C (u j.1)) := by
  rw [tildeB_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lagrangeBasisPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Algebra.smul_def]

@[simp]
theorem aeval_tildeB (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (k j : Fin n → Fin r) :
    MvPolynomial.aeval (u ∘ j) (tildeB u hΔ k) = if k = j then 1 else 0 := by
  classical
  rw [tildeB_def, map_prod]
  simp_rw [mvAeval_aeval_X, Function.comp_apply, eval_lagrangeBasisPoly]
  by_cases hkj : k = j
  · subst hkj
    simp
  · have ⟨i, hi⟩ : ∃ i, k i ≠ j i := Function.ne_iff.mp hkj
    simp only [hkj, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- Orthogonal idempotent element $b_{k_1, \ldots, k_n} \in R[t_1, \ldots, t_n]$ viewed as an
element of the subalgebra `polySubalgebra` (`main.tex:763`). -/
noncomputable def bSub (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (k : Fin n → Fin r) : ↥(polySubalgebra q u hΔ n) :=
  polyEvalSubalgebraHom q u hΔ n (tildeB u hΔ k)

theorem bSub_def (k : Fin n → Fin r) :
    bSub q u hΔ k = polyEvalSubalgebraHom q u hΔ n (tildeB u hΔ k) := by
  rfl

/-- Orthogonal idempotent element
$b_{k_1, \ldots, k_n} = \prod_{i=1}^n \prod_{j \ne k_i} \frac{t_i - u_j}{u_{k_i} - u_j} \in
\mathcal{H}_{n,r}$ (`main.tex:763`). -/
noncomputable def b (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (k : Fin n → Fin r) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  polyEvalHom q u hΔ n (tildeB u hΔ k)

theorem b_def (k : Fin n → Fin r) :
    b q u hΔ k = polyEvalHom q u hΔ n (tildeB u hΔ k) := by
  rfl

@[simp]
theorem coe_bSub (k : Fin n → Fin r) :
    ((bSub q u hΔ k : ↥(polySubalgebra q u hΔ n)) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = b q u hΔ k := by
  rw [bSub_def, coe_polyEvalSubalgebraHom, ← b_def]

theorem b_mem_polySubalgebra (k : Fin n → Fin r) :
    b q u hΔ k ∈ polySubalgebra q u hΔ n := by
  rw [← coe_bSub]
  exact (bSub q u hΔ k).2

theorem bSub_eq_prod_aeval (k : Fin n → Fin r) :
    bSub q u hΔ k =
      ∏ i : Fin n, polyEvalSubalgebraHom q u hΔ n
        (Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k i))) := by
  rw [bSub_def, tildeB_def, map_prod]

/-- Explicit double-product formula for $b_k \in R[t_1, \ldots, t_n]$ matching `main.tex:763`. -/
theorem bSub_eq_prod (k : Fin n → Fin r) :
    bSub q u hΔ k =
      ∏ i : Fin n, ∏ j ∈ (Finset.univ.erase (k i)).attach,
        (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) •
          (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ - algebraMap R _ (u j.1)) := by
  rw [bSub_def, tildeB_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sub]
  congr 1
  ext
  simp [coe_polyEvalSubalgebraHom]

/-- Ordered list-product formula for $b_k \in \mathcal{H}_{n,r}$ matching `main.tex:763`. -/
theorem b_eq_list_prod (k : Fin n → Fin r) :
    b q u hΔ k =
      ((List.finRange n).map fun i ↦
        Polynomial.aeval (t q u hΔ i) (lagrangeBasisPoly u hΔ (k i))).prod := by
  rw [← coe_bSub, bSub_eq_prod_aeval]
  change (polySubalgebra q u hΔ n).val _ = _
  have hfin : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext i; simp
  rw [hfin, List.prod_toFinset _ (List.nodup_finRange n), map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
  exact polyEvalSubalgebraHom_aeval_X i _

/-- Nodal eigenrelation $t_i \prod_{j \ne c} (t_i - u_j) = u_c \prod_{j \ne c} (t_i - u_j)$
(`main.tex:779`). -/
theorem t_mul_aeval_nodalErase (i : Fin n) (c : Fin r) :
    t q u hΔ i * Polynomial.aeval (t q u hΔ i) (nodalErase u c) =
      u c • Polynomial.aeval (t q u hΔ i) (nodalErase u c) := by
  have hprod : (Polynomial.X - Polynomial.C (u c)) * nodalErase u c =
      ∏ m : Fin r, (Polynomial.X - Polynomial.C (u m)) := by
    rw [nodalErase_def]
    exact Finset.mul_prod_erase Finset.univ (fun m ↦ Polynomial.X - Polynomial.C (u m))
      (Finset.mem_univ c)
  have hzero : (t q u hΔ i - algebraMap R _ (u c)) *
      Polynomial.aeval (t q u hΔ i) (nodalErase u c) = 0 := by
    have h := congrArg (Polynomial.aeval (t q u hΔ i)) hprod
    rw [map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      aeval_prod_X_sub_C_t] at h
    exact h
  rw [sub_mul] at hzero
  rw [sub_eq_zero.mp hzero, Algebra.smul_def]

/-- Annihilation $(t_i - u_{k_i}) b_k = 0$ (`main.tex:783`). -/
theorem t_sub_u_mul_b (i : Fin n) (k : Fin n → Fin r) :
    (t q u hΔ i - algebraMap R _ (u (k i))) * b q u hΔ k = 0 := by
  have hpoly :
      (MvPolynomial.X i - MvPolynomial.C (u (k i))) * tildeB u hΔ k =
        ((MvPolynomial.X i - MvPolynomial.C (u (k i))) *
            Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k i))) *
          ∏ i' ∈ Finset.univ.erase i,
            Polynomial.aeval (MvPolynomial.X i') (lagrangeBasisPoly u hΔ (k i')) := by
    rw [tildeB_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
  have heval := congrArg (polyEvalHom q u hΔ n) hpoly
  rw [map_mul, map_sub, polyEvalHom_X, polyEvalHom_C, ← b_def, map_mul,
    map_mul, map_sub, polyEvalHom_X, polyEvalHom_C, polyEvalHom_aeval_X] at heval
  rw [heval]
  suffices h : (t q u hΔ i - algebraMap R _ (u (k i))) *
      Polynomial.aeval (t q u hΔ i) (lagrangeBasisPoly u hΔ (k i)) = 0 by
    rw [h, zero_mul]
  rw [lagrangeBasisPoly_def, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, mul_smul_comm,
    sub_mul, t_mul_aeval_nodalErase, Algebra.smul_def (u (k i)), sub_self, smul_zero]

/-- Eigenrelation $t_i b_k = u_{k_i} b_k$ (`main.tex:786`). -/
@[simp]
theorem t_mul_b (i : Fin n) (k : Fin n → Fin r) :
    t q u hΔ i * b q u hΔ k = u (k i) • b q u hΔ k := by
  have h := t_sub_u_mul_b (q := q) (u := u) (hΔ := hΔ) i k
  rw [sub_mul] at h
  rw [sub_eq_zero.mp h, Algebra.smul_def]

@[simp]
theorem b_mul_t (k : Fin n → Fin r) (i : Fin n) :
    b q u hΔ k * t q u hΔ i = u (k i) • b q u hΔ k := by
  rw [mul_comm_of_mem_polySubalgebra (b_mem_polySubalgebra k) (t_mem_polySubalgebra i), t_mul_b]

/-- Polynomial action $f(t_1, \ldots, t_n) b_k = f(u_{k_1}, \ldots, u_{k_n}) b_k$
(`\label{actionti}`, `main.tex:790`). -/
theorem polyEvalHom_mul_b (f : MvPolynomial (Fin n) R) (k : Fin n → Fin r) :
    polyEvalHom q u hΔ n f * b q u hΔ k = MvPolynomial.aeval (u ∘ k) f • b q u hΔ k := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [Algebra.smul_def]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, add_mul, hp₁, hp₂, map_add, add_smul]
  | mul_X p i hp =>
    rw [map_mul, polyEvalHom_X, mul_assoc, t_mul_b, mul_smul_comm, hp, smul_smul, map_mul,
      MvPolynomial.aeval_X, Function.comp_apply, mul_comm]

theorem b_mul_polyEvalHom (k : Fin n → Fin r) (f : MvPolynomial (Fin n) R) :
    b q u hΔ k * polyEvalHom q u hΔ n f = MvPolynomial.aeval (u ∘ k) f • b q u hΔ k := by
  rw [mul_comm_of_mem_polySubalgebra (b_mem_polySubalgebra k) (polyEvalHom_mem_polySubalgebra f),
    polyEvalHom_mul_b]

/-- Pairwise orthogonality and idempotency $b_k b_{k'} = \delta_{k, k'} b_k$. -/
theorem b_mul_b (k k' : Fin n → Fin r) :
    b q u hΔ k * b q u hΔ k' = if k = k' then b q u hΔ k else 0 := by
  rw [b_def k, polyEvalHom_mul_b, aeval_tildeB]
  split_ifs with hkk'
  · subst hkk'
    rw [one_smul, b_def]
  · rw [zero_smul]

@[simp]
theorem b_mul_self (k : Fin n → Fin r) :
    b q u hΔ k * b q u hΔ k = b q u hΔ k := by
  simp [b_mul_b]

theorem b_mul_b_of_ne {k k' : Fin n → Fin r} (h : k ≠ k') :
    b q u hΔ k * b q u hΔ k' = 0 := by
  simp [b_mul_b, h]

theorem bSub_mul_bSub (k k' : Fin n → Fin r) :
    bSub q u hΔ k * bSub q u hΔ k' = if k = k' then bSub q u hΔ k else 0 := by
  ext
  rw [Subalgebra.coe_mul, coe_bSub, coe_bSub, b_mul_b]
  split_ifs <;> simp

@[simp]
theorem bSub_mul_self (k : Fin n → Fin r) :
    bSub q u hΔ k * bSub q u hΔ k = bSub q u hΔ k := by
  simp [bSub_mul_bSub]

/-- Partition of unity $\sum_{k \in [1, r]^n} b_k = 1$ in $R[t_1, \ldots, t_n]$. -/
theorem sum_bSub :
    ∑ k : Fin n → Fin r, bSub q u hΔ k = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have huniq : (Finset.univ : Finset (Fin 0 → Fin 0)) = {default} := by
        ext f
        simp [Subsingleton.elim f default]
      rw [huniq, Finset.sum_singleton, bSub_eq_prod_aeval]
      simp
    · have hzero : (1 : ModifiedArikiKoikeAlgebra R q u hΔ n) = 0 := by
        simpa using aeval_prod_X_sub_C_t (q := q) (u := u) (hΔ := hΔ) ⟨0, hn⟩
      ext
      have : Subsingleton (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
        subsingleton_of_zero_eq_one hzero.symm
      exact Subsingleton.elim _ _
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    simp_rw [bSub_eq_prod_aeval]
    rw [← Fintype.prod_sum (fun i c ↦ polyEvalSubalgebraHom q u hΔ n
      (Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ c)))]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← map_sum, ← map_sum, sum_lagrangeBasisPoly u hΔ, map_one, map_one]

/-- Partition of unity $\sum_{k \in [1, r]^n} b_k = 1$ in $\mathcal{H}_{n,r}$. -/
theorem sum_b :
    ∑ k : Fin n → Fin r, b q u hΔ k = 1 := by
  have h := congrArg (polySubalgebra q u hΔ n).val
    (sum_bSub (R := R) (q := q) (u := u) (hΔ := hΔ) (n := n))
  rw [map_sum, map_one] at h
  exact (Finset.sum_congr rfl fun k _ ↦ (coe_bSub k).symm).trans h

/-- Spectral decomposition $f(t_1, \ldots, t_n) = \sum_k f(u_{k_1}, \ldots, u_{k_n}) b_k$
(`main.tex:797`). -/
theorem polyEvalHom_eq_sum_b (f : MvPolynomial (Fin n) R) :
    polyEvalHom q u hΔ n f =
      ∑ k : Fin n → Fin r, MvPolynomial.aeval (u ∘ k) f • b q u hΔ k := by
  conv_lhs => rw [← mul_one (polyEvalHom q u hΔ n f), ← sum_b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ polyEvalHom_mul_b f k

theorem polyEvalSubalgebraHom_eq_sum_bSub (f : MvPolynomial (Fin n) R) :
    polyEvalSubalgebraHom q u hΔ n f =
      ∑ k : Fin n → Fin r, MvPolynomial.aeval (u ∘ k) f • bSub q u hΔ k := by
  ext
  rw [coe_polyEvalSubalgebraHom, polyEvalHom_eq_sum_b]
  simp

/-- Action of `regularRep` on $b_k$: projection onto the $k$-eigencomponent. -/
theorem regularRep_b_apply (k : Fin n → Fin r) (f : RepIndex r n → R) (x : RepIndex r n) :
    regularRep q u hΔ n (b q u hΔ k) f x = (if k = x.1 then 1 else 0) * f x := by
  rw [b_def, regularRep_polyEvalHom_apply, aeval_tildeB]

/-- The complete system of orthogonal idempotents $\{b_k \mid k \in [1, r]^n\}$ forms an
$R$-basis of $R[t_1, \ldots, t_n]$. -/
noncomputable def idempotentBasis (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) :
    Module.Basis (Fin n → Fin r) R ↥(polySubalgebra q u hΔ n) := by
  refine Module.Basis.mk (v := bSub q u hΔ) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc k₀ hk₀
    have hmul := congrArg (· * bSub q u hΔ k₀) hc
    rw [zero_mul, Finset.sum_mul] at hmul
    have hsingle :
        ∑ k ∈ s, c k • bSub q u hΔ k * bSub q u hΔ k₀ = c k₀ • bSub q u hΔ k₀ := by
      rw [← Finset.add_sum_erase s _ hk₀]
      simp only [smul_mul_assoc, bSub_mul_self]
      rw [Finset.sum_eq_zero fun k hk ↦ by
        have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
        simp [bSub_mul_bSub, hne]]
      rw [add_zero]
    rw [hsingle] at hmul
    have hcoe := congrArg (polySubalgebra q u hΔ n).val hmul
    rw [map_smul, map_zero] at hcoe
    change c k₀ • ((bSub q u hΔ k₀ : ↥(polySubalgebra q u hΔ n)) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = 0 at hcoe
    rw [coe_bSub] at hcoe
    have hrep := congrFun (LinearMap.congr_fun
      (congrArg (regularRep q u hΔ n) hcoe) (fun _ ↦ (1 : R))) (k₀, 1)
    simpa [regularRep_b_apply] using hrep
  · rintro y -
    obtain ⟨f, rfl⟩ := polyEvalSubalgebraHom_surjective y
    rw [polyEvalSubalgebraHom_eq_sum_bSub]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

@[simp]
theorem coe_idempotentBasis_apply (k : Fin n → Fin r) :
    idempotentBasis q u hΔ n k = bSub q u hΔ k := by
  rw [idempotentBasis, Module.Basis.mk_apply]

@[simp]
theorem idempotentBasis_repr_polyEvalSubalgebraHom (f : MvPolynomial (Fin n) R)
    (k : Fin n → Fin r) :
    (idempotentBasis q u hΔ n).repr (polyEvalSubalgebraHom q u hΔ n f) k =
      MvPolynomial.aeval (u ∘ k) f := by
  have hexp := polyEvalSubalgebraHom_eq_sum_bSub (q := q) (u := u) (hΔ := hΔ) (n := n) f
  simp_rw [← coe_idempotentBasis_apply] at hexp
  have hl := congrArg (fun x ↦ Finsupp.applyAddHom k ((idempotentBasis q u hΔ n).repr x)) hexp
  simp only [Finsupp.applyAddHom_apply, map_sum, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
  exact hl

/-- Polynomial lift $\widetilde{B}_j \in R[X_1, \ldots, X_n]$ of $B_j$ (`main.tex:815`). -/
noncomputable def tildeBPoly (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (j : Fin (n - 1)) : MvPolynomial (Fin n) R :=
  -((↑(hΔ.unit ^ 2)⁻¹ : R) •
    ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
      ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
        (Polynomial.aeval (MvPolynomial.X (strand j)) (interpPoly u hΔ c₁) *
          Polynomial.aeval (MvPolynomial.X (strandSucc j)) (interpPoly u hΔ c₂)))

theorem tildeBPoly_def (j : Fin (n - 1)) :
    tildeBPoly q u hΔ j =
      -((↑(hΔ.unit ^ 2)⁻¹ : R) •
        ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
          ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
            (Polynomial.aeval (MvPolynomial.X (strand j)) (interpPoly u hΔ c₁) *
              Polynomial.aeval (MvPolynomial.X (strandSucc j)) (interpPoly u hΔ c₂))) := by
  rfl

@[simp]
theorem polyEvalHom_tildeBPoly (j : Fin (n - 1)) :
    polyEvalHom q u hΔ n (tildeBPoly q u hΔ j) = B q u hΔ j := by
  simp [tildeBPoly_def, B_def, polyEvalHom_aeval_X]

/-- Evaluation formula for $\widetilde{B}_j(u_{k_1}, \ldots, u_{k_n})$ (`main.tex:818-822`). -/
theorem aeval_tildeBPoly (j : Fin (n - 1)) (k : Fin n → Fin r) :
    MvPolynomial.aeval (u ∘ k) (tildeBPoly q u hΔ j) =
      if k (strand j) < k (strandSucc j) then
        ((q : R) - ↑q⁻¹) * (u (k (strand j)) - u (k (strandSucc j)))
      else 0 := by
  rw [tildeBPoly_def, map_neg, map_smul, map_sum]
  have houter :
      ∑ c₁ : Fin r, (MvPolynomial.aeval (u ∘ k))
        (∑ c₂ ∈ Finset.Ioi c₁,
          ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
            (Polynomial.aeval (MvPolynomial.X (R := R) (strand j)) (interpPoly u hΔ c₁) *
              Polynomial.aeval (MvPolynomial.X (R := R) (strandSucc j)) (interpPoly u hΔ c₂))) =
        if k (strand j) < k (strandSucc j) then
          (u (k (strandSucc j)) - u (k (strand j))) * ((q : R) - ↑q⁻¹) * vandermondeDet u ^ 2
        else 0 := by
    rw [Finset.sum_eq_single (k (strand j))]
    · rw [map_sum]
      by_cases hlt : k (strand j) < k (strandSucc j)
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (k (strandSucc j))]
        · simp only [map_smul, map_mul, mvAeval_aeval_X, Function.comp_apply, eval_interpPoly,
            ↓reduceIte, smul_eq_mul]
          ring
        · intro c₂ _ hc₂
          rw [map_smul, map_mul, mvAeval_aeval_X, mvAeval_aeval_X]
          simp [Function.comp_apply, eval_interpPoly, hc₂]
        · intro hmem
          exact absurd (Finset.mem_Ioi.mpr hlt) hmem
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun c₂ hc₂ ↦ ?_
        have hne : c₂ ≠ k (strandSucc j) := by
          intro heq
          subst heq
          exact hlt (Finset.mem_Ioi.mp hc₂)
        rw [map_smul, map_mul, mvAeval_aeval_X, mvAeval_aeval_X]
        simp [Function.comp_apply, eval_interpPoly, hne]
    · intro c₁ _ hc₁
      rw [map_sum]
      refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
      rw [map_smul, map_mul, mvAeval_aeval_X, mvAeval_aeval_X]
      simp [Function.comp_apply, eval_interpPoly, hc₁]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [houter]
  split_ifs with hlt
  · have hunit : (↑(hΔ.unit ^ 2)⁻¹ : R) * vandermondeDet u ^ 2 = 1 := by
      have hspec : (↑(hΔ.unit ^ 2) : R) = vandermondeDet u ^ 2 := by
        rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [← hspec, Units.inv_mul]
    rw [smul_eq_mul]
    calc
      -((↑(hΔ.unit ^ 2)⁻¹ : R) *
          ((u (k (strandSucc j)) - u (k (strand j))) * ((q : R) - ↑q⁻¹) * vandermondeDet u ^ 2))
        = ((q : R) - ↑q⁻¹) * (u (k (strand j)) - u (k (strandSucc j))) *
            ((↑(hΔ.unit ^ 2)⁻¹ : R) * vandermondeDet u ^ 2) := by ring
      _ = ((q : R) - ↑q⁻¹) * (u (k (strand j)) - u (k (strandSucc j))) := by rw [hunit, mul_one]
  · simp

/-- Expansion of $B_j$ in the orthogonal idempotent basis (`main.tex:826`):
$B_j = (q - q^{-1}) \sum_{k_j < k_{j+1}} (u_{k_j} - u_{k_{j+1}}) b_k$. -/
theorem B_eq_sum_b (j : Fin (n - 1)) :
    B q u hΔ j =
      ((q : R) - ↑q⁻¹) •
        ∑ k : Fin n → Fin r with k (strand j) < k (strandSucc j),
          (u (k (strand j)) - u (k (strandSucc j))) • b q u hΔ k := by
  rw [← polyEvalHom_tildeBPoly, polyEvalHom_eq_sum_b, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [aeval_tildeBPoly]
  split_ifs with hlt
  · rw [smul_smul]
  · simp

/-- Place-permutation left action of $\mathfrak{S}(n)$ on $[1, r]^n$:
$(w \cdot k)_i = k_{w^{-1}(i)}$ (`main.tex:918`). -/
def placePerm {r n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n → Fin r) : Fin n → Fin r :=
  fun i ↦ k (w⁻¹ i)

@[simp]
theorem placePerm_apply {r n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n → Fin r) (i : Fin n) :
    placePerm w k i = k (w⁻¹ i) := by
  rfl

@[simp]
theorem placePerm_one {r n : ℕ} (k : Fin n → Fin r) :
    placePerm (1 : Equiv.Perm (Fin n)) k = k := by
  rfl

theorem placePerm_mul {r n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (k : Fin n → Fin r) :
    placePerm (w₁ * w₂) k = placePerm w₁ (placePerm w₂ k) := by
  funext i
  simp [placePerm]

@[simp]
theorem placePerm_transposition_self {r n : ℕ} (p : Fin (n - 1)) (k : Fin n → Fin r) :
    placePerm (transposition p) (placePerm (transposition p) k) = k := by
  rw [← placePerm_mul, transposition_mul_self, placePerm_one]

theorem placePerm_transposition_strand {r n : ℕ} (p : Fin (n - 1)) (k : Fin n → Fin r) :
    placePerm (transposition p) k (strand p) = k (strandSucc p) := by
  have hinv : (transposition p)⁻¹ = transposition p :=
    inv_eq_iff_mul_eq_one.mpr (transposition_mul_self p)
  rw [placePerm_apply, hinv, transposition_apply_strand]

theorem placePerm_transposition_strandSucc {r n : ℕ} (p : Fin (n - 1)) (k : Fin n → Fin r) :
    placePerm (transposition p) k (strandSucc p) = k (strand p) := by
  have hinv : (transposition p)⁻¹ = transposition p :=
    inv_eq_iff_mul_eq_one.mpr (transposition_mul_self p)
  rw [placePerm_apply, hinv, transposition_apply_strandSucc]

theorem placePerm_transposition_of_ne {r n : ℕ} (p : Fin (n - 1)) (k : Fin n → Fin r) {i : Fin n}
    (hi₁ : i ≠ strand p) (hi₂ : i ≠ strandSucc p) :
    placePerm (transposition p) k i = k i := by
  have hinv : (transposition p)⁻¹ = transposition p :=
    inv_eq_iff_mul_eq_one.mpr (transposition_mul_self p)
  rw [placePerm_apply, hinv, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hi₁ hi₂]

/-- Two-variable commutation identity $T_p (t_p - c)(t_{p+1} - c') =
(t_{p+1} - c)(t_p - c') T_p + (c - c') B_p$ (`main.tex:841`). -/
theorem T_mul_t_sub_mul_t_sub (p : Fin (n - 1)) (c c' : R) :
    T q u hΔ p * ((t q u hΔ (strand p) - algebraMap R _ c) *
        (t q u hΔ (strandSucc p) - algebraMap R _ c')) =
      (t q u hΔ (strandSucc p) - algebraMap R _ c) *
        (t q u hΔ (strand p) - algebraMap R _ c') * T q u hΔ p +
        (c - c') • B q u hΔ p := by
  have hcommB : B q u hΔ p * t q u hΔ (strandSucc p) = t q u hΔ (strandSucc p) * B q u hΔ p :=
    mul_comm_of_mem_polySubalgebra (B_mem_polySubalgebra p) (t_mem_polySubalgebra (strandSucc p))
  calc
    T q u hΔ p * ((t q u hΔ (strand p) - algebraMap R _ c) *
        (t q u hΔ (strandSucc p) - algebraMap R _ c'))
      = (T q u hΔ p * t q u hΔ (strand p) - algebraMap R _ c * T q u hΔ p) *
          (t q u hΔ (strandSucc p) - algebraMap R _ c') := by
        rw [← mul_assoc, mul_sub (T q u hΔ p), Algebra.commutes c (T q u hΔ p)]
    _ = ((t q u hΔ (strandSucc p) - algebraMap R _ c) * T q u hΔ p + B q u hΔ p) *
          (t q u hΔ (strandSucc p) - algebraMap R _ c') := by
        rw [T_mul_t_strand, add_sub_right_comm, ← sub_mul]
    _ = (t q u hΔ (strandSucc p) - algebraMap R _ c) *
          (T q u hΔ p * t q u hΔ (strandSucc p) - T q u hΔ p * algebraMap R _ c') +
          B q u hΔ p * (t q u hΔ (strandSucc p) - algebraMap R _ c') := by
        rw [add_mul, mul_assoc, mul_sub]
    _ = (t q u hΔ (strandSucc p) - algebraMap R _ c) *
          ((t q u hΔ (strand p) - algebraMap R _ c') * T q u hΔ p - B q u hΔ p) +
          B q u hΔ p * (t q u hΔ (strandSucc p) - algebraMap R _ c') := by
        rw [T_mul_t_strandSucc, ← Algebra.commutes c' (T q u hΔ p), sub_right_comm, ← sub_mul]
    _ = (t q u hΔ (strandSucc p) - algebraMap R _ c) *
          (t q u hΔ (strand p) - algebraMap R _ c') * T q u hΔ p +
          (B q u hΔ p * (t q u hΔ (strandSucc p) - algebraMap R _ c') -
            (t q u hΔ (strandSucc p) - algebraMap R _ c) * B q u hΔ p) := by
        rw [mul_sub, mul_assoc]
        abel
    _ = (t q u hΔ (strandSucc p) - algebraMap R _ c) *
          (t q u hΔ (strand p) - algebraMap R _ c') * T q u hΔ p +
          (c - c') • B q u hΔ p := by
        congr 1
        rw [mul_sub, sub_mul, hcommB, ← Algebra.commutes c' (B q u hΔ p), Algebra.smul_def,
          map_sub, sub_mul]
        abel

private theorem commute_T_t_sub_mul_t_sub (p : Fin (n - 1)) (c : R) :
    Commute (T q u hΔ p)
      ((t q u hΔ (strand p) - algebraMap R _ c) *
        (t q u hΔ (strandSucc p) - algebraMap R _ c)) := by
  change T q u hΔ p * _ = _ * T q u hΔ p
  rw [T_mul_t_sub_mul_t_sub, sub_self, zero_smul, add_zero]
  congr 1
  exact mul_comm_of_mem_polySubalgebra
    (sub_mem (t_mem_polySubalgebra _) (Subalgebra.algebraMap_mem _ _))
    (sub_mem (t_mem_polySubalgebra _) (Subalgebra.algebraMap_mem _ _))

private theorem commute_T_polyEvalHom_prod {ι : Type*} (p : Fin (n - 1)) (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) R)
    (h : ∀ j ∈ s, Commute (T q u hΔ p) (polyEvalHom q u hΔ n (P j))) :
    Commute (T q u hΔ p) (polyEvalHom q u hΔ n (∏ j ∈ s, P j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    exact Commute.one_right _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul]
    exact (h a (Finset.mem_insert_self a s)).mul_right
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem lagrangeBasisPoly_eq_mul_erase (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    {c d : Fin r} (hcd : c ≠ d) :
    lagrangeBasisPoly u hΔ c =
      (Polynomial.C (↑(subUnit hΔ hcd)⁻¹ : R) * (Polynomial.X - Polynomial.C (u d))) *
        ∏ j ∈ ((Finset.univ.erase c).erase d).attach,
          Polynomial.C
            (↑(subUnit hΔ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
            (Polynomial.X - Polynomial.C (u j.1)) := by
  classical
  have hd : d ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩
  rw [lagrangeBasisPoly_eq_prod]
  let f : Fin r → R[X] := fun j ↦
    if hj : j ∈ Finset.univ.erase c then
      Polynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase hj).symm)⁻¹ : R) *
        (Polynomial.X - Polynomial.C (u j))
    else 0
  have h1 : (∏ j ∈ (Finset.univ.erase c).attach,
      Polynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
        (Polynomial.X - Polynomial.C (u j.1))) = ∏ j ∈ Finset.univ.erase c, f j := by
    rw [← Finset.prod_attach (Finset.univ.erase c) f]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [f, j.2, ↓reduceDIte]
  rw [h1, ← Finset.mul_prod_erase (Finset.univ.erase c) f hd]
  congr 1
  · simp only [f, hd, ↓reduceDIte]
  · rw [← Finset.prod_attach ((Finset.univ.erase c).erase d) f]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [f, Finset.mem_of_mem_erase j.2, ↓reduceDIte]

/-- Commutation formula for $T_p$ and the orthogonal idempotents $b_k$: for $1 \le p \le n - 1$
and $k \in [1, r]^n$, $T_p b_k - b_{s_p \cdot k} T_p = (q - q^{-1})(\delta(k_p < k_{p+1}) b_k -
\delta(k_{p+1} < k_p) b_{s_p \cdot k})$. -/
theorem T_mul_b_sub_b_mul_T (p : Fin (n - 1)) (k : Fin n → Fin r) :
    T q u hΔ p * b q u hΔ k - b q u hΔ (placePerm (transposition p) k) * T q u hΔ p =
      ((q : R) - ↑q⁻¹) •
        ((if k (strand p) < k (strandSucc p) then b q u hΔ k else 0) -
          (if k (strandSucc p) < k (strand p) then
            b q u hΔ (placePerm (transposition p) k) else 0)) := by
  classical
  let sp := transposition p
  let x := k (strand p)
  let y := k (strandSucc p)
  let S : Finset (Fin n) := (Finset.univ.erase (strand p)).erase (strandSucc p)
  have hp_ne : strand p ≠ strandSucc p := strand_ne_strandSucc p
  have htilde_split : ∀ k' : Fin n → Fin r,
      tildeB u hΔ k' =
        (∏ i ∈ S, Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k' i))) *
          (Polynomial.aeval (MvPolynomial.X (strand p))
              (lagrangeBasisPoly u hΔ (k' (strand p))) *
            Polynomial.aeval (MvPolynomial.X (strandSucc p))
              (lagrangeBasisPoly u hΔ (k' (strandSucc p)))) := by
    intro k'
    rw [tildeB_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (strand p)),
      ← Finset.mul_prod_erase (Finset.univ.erase (strand p)) _
        (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ _⟩)]
    ring
  let restPoly : MvPolynomial (Fin n) R :=
    ∏ i ∈ S, Polynomial.aeval (MvPolynomial.X i) (lagrangeBasisPoly u hΔ (k i))
  let rest := polyEvalHom q u hΔ n restPoly
  have hrest_sp :
      (∏ i ∈ S, Polynomial.aeval (MvPolynomial.X i)
          (lagrangeBasisPoly u hΔ (placePerm sp k i))) = restPoly :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [placePerm_transposition_of_ne p k
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
  have hT_rest : Commute (T q u hΔ p) rest := by
    refine commute_T_polyEvalHom_prod p S _ fun i hi ↦ ?_
    rw [polyEvalHom_aeval_X]
    have hTi : Commute (T q u hΔ p) (t q u hΔ i) := T_t_comm
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    induction (lagrangeBasisPoly u hΔ (k i)) using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact hp₁.add_right hp₂
    | monomial m c =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right c _).mul_right (hTi.pow_right m)
  by_cases hxy : x = y
  · have hspk : placePerm sp k = k := by
      funext i
      by_cases hi₁ : i = strand p
      · subst hi₁; exact (placePerm_transposition_strand p k).trans hxy.symm
      · by_cases hi₂ : i = strandSucc p
        · subst hi₂; exact (placePerm_transposition_strandSucc p k).trans hxy
        · exact placePerm_transposition_of_ne p k hi₁ hi₂
    have hnlt₁ : ¬(k (strand p) < k (strandSucc p)) := by
      change ¬(x < y); rw [hxy]; exact lt_irrefl _
    have hnlt₂ : ¬(k (strandSucc p) < k (strand p)) := by
      change ¬(y < x); rw [hxy]; exact lt_irrefl _
    change T q u hΔ p * b q u hΔ k - b q u hΔ (placePerm sp k) * T q u hΔ p = _
    rw [hspk]
    simp only [hnlt₁, hnlt₂, ↓reduceIte, sub_self, smul_zero]
    have hpair_comm : Commute (T q u hΔ p)
        (polyEvalHom q u hΔ n
          (Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ x) *
            Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ x))) := by
      rw [lagrangeBasisPoly_eq_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
      refine commute_T_polyEvalHom_prod p (Finset.univ.erase x).attach _ fun j _ ↦ ?_
      have hterm :
          polyEvalHom q u hΔ n
            ((Polynomial.aeval (MvPolynomial.X (strand p)))
                (Polynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
                  (Polynomial.X - Polynomial.C (u j.1))) *
              (Polynomial.aeval (MvPolynomial.X (strandSucc p)))
                (Polynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
                  (Polynomial.X - Polynomial.C (u j.1)))) =
            algebraMap R _ ((↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) ^ 2) *
              ((t q u hΔ (strand p) - algebraMap R _ (u j.1)) *
                (t q u hΔ (strandSucc p) - algebraMap R _ (u j.1))) := by
        simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, polyEvalHom_X,
          pow_two]
        have hc := Algebra.commutes (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R)
          (t q u hΔ (strand p) - algebraMap R _ (u j.1))
        calc
          _ = algebraMap R _ (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
                ((t q u hΔ (strand p) - algebraMap R _ (u j.1)) *
                  algebraMap R _ (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R)) *
                (t q u hΔ (strandSucc p) - algebraMap R _ (u j.1)) := by simp [mul_assoc]
          _ = _ := by rw [← hc]; simp [mul_assoc]
      rw [hterm]
      exact (Algebra.commute_algebraMap_right _ _).mul_right (commute_T_t_sub_mul_t_sub p (u j.1))
    have hb_comm : Commute (T q u hΔ p) (b q u hΔ k) := by
      rw [b_def, htilde_split k, map_mul]
      change Commute (T q u hΔ p) (rest * polyEvalHom q u hΔ n
        (Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ x) *
          Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ y)))
      rw [← hxy]
      exact hT_rest.mul_right hpair_comm
    exact sub_eq_zero.mpr hb_comm.eq
  · -- Case $x \ne y$ (`main.tex:848-891`): factor out $G(X_p, X_{p+1})$ in `MvPolynomial`.
    let Tset : Finset (Fin r) := (Finset.univ.erase x).erase y
    let GPoly : MvPolynomial (Fin n) R :=
      ∏ j ∈ Tset.attach,
        ((↑(subUnit hΔ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
          (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R)) •
          ((MvPolynomial.X (strand p) - MvPolynomial.C (u j.1)) *
            (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1)))
    let G := polyEvalHom q u hΔ n GPoly
    have hT_G : Commute (T q u hΔ p) G := by
      refine commute_T_polyEvalHom_prod p Tset.attach _ fun j _ ↦ ?_
      rw [map_smul, map_mul, Algebra.smul_def]
      simp only [map_sub, polyEvalHom_X, polyEvalHom_C]
      exact (Algebra.commute_algebraMap_right _ _).mul_right (commute_T_t_sub_mul_t_sub p (u j.1))
    let ux_uy : R := (↑(subUnit hΔ hxy)⁻¹ : R)
    let uy_ux : R := (↑(subUnit hΔ (Ne.symm hxy))⁻¹ : R)
    have hTset_swap : (Finset.univ.erase y).erase x = Tset := by
      ext z; simp [Tset]; tauto
    have hGPoly_xy :
        Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ x) *
          Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ y) =
        GPoly * ((ux_uy * uy_ux) •
          ((MvPolynomial.X (strand p) - MvPolynomial.C (u y)) *
            (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u x)))) := by
      rw [lagrangeBasisPoly_eq_mul_erase u hΔ hxy,
        lagrangeBasisPoly_eq_mul_erase u hΔ (Ne.symm hxy)]
      simp only [map_mul, map_prod, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X,
        ← MvPolynomial.C_eq_algebraMap]
      have hswap_prod :
          (∏ j ∈ ((Finset.univ.erase y).erase x).attach,
            MvPolynomial.C
              (↑(subUnit hΔ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
              (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1))) =
          ∏ j ∈ Tset.attach,
            MvPolynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
              (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1)) := by
        let g : Fin r → MvPolynomial (Fin n) R := fun j ↦
          if hj : j ∈ Finset.univ.erase y then
            MvPolynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase hj).symm)⁻¹ : R) *
              (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j))
          else 0
        have hl : (∏ j ∈ ((Finset.univ.erase y).erase x).attach,
            MvPolynomial.C
              (↑(subUnit hΔ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
              (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1))) =
            ∏ j ∈ (Finset.univ.erase y).erase x, g j := by
          rw [← Finset.prod_attach ((Finset.univ.erase y).erase x) g]
          exact Finset.prod_congr rfl fun j _ ↦ by
            simp only [g, Finset.mem_of_mem_erase j.2, ↓reduceDIte]
        rw [hl, hTset_swap, ← Finset.prod_attach Tset g]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hjy : j.1 ∈ Finset.univ.erase y :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp j.2).1, Finset.mem_univ _⟩
        simp only [g, hjy, ↓reduceDIte]
      rw [hswap_prod]
      have hG_prod : GPoly =
          (∏ j ∈ Tset.attach,
              MvPolynomial.C
                (↑(subUnit hΔ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
                (MvPolynomial.X (strand p) - MvPolynomial.C (u j.1))) *
            (∏ j ∈ Tset.attach,
              MvPolynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
                (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1))) := by
        dsimp only [GPoly]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_mul]
        ring
      rw [hG_prod, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_mul]
      dsimp only [ux_uy, uy_ux]
      ring
    have hGPoly_yx :
        Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ y) *
          Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ x) =
        GPoly * ((ux_uy * uy_ux) •
          ((MvPolynomial.X (strandSucc p) - MvPolynomial.C (u y)) *
            (MvPolynomial.X (strand p) - MvPolynomial.C (u x)))) := by
      have hren := congrArg (MvPolynomial.rename sp) hGPoly_xy
      have hsp_p : sp (strand p) = strandSucc p := transposition_apply_strand p
      have hsp_s : sp (strandSucc p) = strand p := transposition_apply_strandSucc p
      have hren_aeval : ∀ (i : Fin n) (P : R[X]),
          MvPolynomial.rename sp (Polynomial.aeval (MvPolynomial.X (R := R) i) P) =
            Polynomial.aeval (MvPolynomial.X (R := R) (sp i)) P := fun i P ↦ by
        induction P using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, ← map_add]
        | monomial m c => simp
      have hren_G : MvPolynomial.rename sp GPoly = GPoly := by
        dsimp only [GPoly]
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [map_smul, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C,
          hsp_p, hsp_s]
        rw [mul_comm (MvPolynomial.X (strandSucc p) - MvPolynomial.C (u j.1))]
      simp only [map_mul, map_smul, map_sub, hren_aeval, hsp_p, hsp_s, hren_G,
        MvPolynomial.rename_X, MvPolynomial.rename_C] at hren
      rw [mul_comm (Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ x))]
        at hren
      exact hren
    have hdiff :
        T q u hΔ p * b q u hΔ k - b q u hΔ (placePerm sp k) * T q u hΔ p =
          ux_uy • (rest * G * B q u hΔ p) := by
      have hbk : b q u hΔ k =
          rest * G * ((ux_uy * uy_ux) •
            ((t q u hΔ (strand p) - algebraMap R _ (u y)) *
              (t q u hΔ (strandSucc p) - algebraMap R _ (u x)))) := by
        rw [b_def, htilde_split k, map_mul]
        change rest * polyEvalHom q u hΔ n
          (Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ x) *
            Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ y)) = _
        rw [hGPoly_xy, map_mul, map_smul, map_mul, map_sub, map_sub, polyEvalHom_X, polyEvalHom_X,
          polyEvalHom_C, polyEvalHom_C, mul_assoc]
      have hbspk : b q u hΔ (placePerm sp k) =
          rest * G * ((ux_uy * uy_ux) •
            ((t q u hΔ (strandSucc p) - algebraMap R _ (u y)) *
              (t q u hΔ (strand p) - algebraMap R _ (u x)))) := by
        rw [b_def, htilde_split (placePerm sp k), hrest_sp, placePerm_transposition_strand,
          placePerm_transposition_strandSucc, map_mul]
        change rest * polyEvalHom q u hΔ n
          (Polynomial.aeval (MvPolynomial.X (strand p)) (lagrangeBasisPoly u hΔ y) *
            Polynomial.aeval (MvPolynomial.X (strandSucc p)) (lagrangeBasisPoly u hΔ x)) = _
        rw [hGPoly_yx, map_mul, map_smul, map_mul, map_sub, map_sub, polyEvalHom_X, polyEvalHom_X,
          polyEvalHom_C, polyEvalHom_C, mul_assoc]
      have hcancel : (ux_uy * uy_ux) * (u y - u x) = ux_uy := by
        rw [mul_assoc, inv_subUnit_mul hΔ (Ne.symm hxy), mul_one]
      let Y := (t q u hΔ (strandSucc p) - algebraMap R _ (u y)) *
        (t q u hΔ (strand p) - algebraMap R _ (u x))
      calc
        T q u hΔ p * b q u hΔ k - b q u hΔ (placePerm sp k) * T q u hΔ p
          = (rest * G) * (T q u hΔ p * ((ux_uy * uy_ux) •
              ((t q u hΔ (strand p) - algebraMap R _ (u y)) *
                (t q u hΔ (strandSucc p) - algebraMap R _ (u x))))) -
              ((rest * G) * ((ux_uy * uy_ux) • Y)) * T q u hΔ p := by
            rw [hbk, hbspk, ← mul_assoc (T q u hΔ p), (hT_rest.mul_right hT_G).eq,
              mul_assoc (rest * G)]
        _ = (rest * G) * ((ux_uy * uy_ux) • (Y * T q u hΔ p) + ux_uy • B q u hΔ p) -
              (ux_uy * uy_ux) • ((rest * G) * Y * T q u hΔ p) := by
            rw [mul_smul_comm (ux_uy * uy_ux) (T q u hΔ p), T_mul_t_sub_mul_t_sub, smul_add,
              smul_smul, hcancel, mul_smul_comm (ux_uy * uy_ux) (rest * G), smul_mul_assoc]
        _ = (ux_uy * uy_ux) • ((rest * G) * Y * T q u hΔ p) +
              ux_uy • ((rest * G) * B q u hΔ p) -
              (ux_uy * uy_ux) • ((rest * G) * Y * T q u hΔ p) := by
            rw [mul_add, mul_smul_comm, mul_smul_comm, mul_assoc (rest * G)]
        _ = ux_uy • (rest * G * B q u hΔ p) := add_sub_cancel_left _ _
    change T q u hΔ p * b q u hΔ k - b q u hΔ (placePerm sp k) * T q u hΔ p = _
    rw [hdiff]
    have hrestG : rest * G = polyEvalHom q u hΔ n (restPoly * GPoly) := (map_mul _ _ _).symm
    have haeval_restG : ∀ k' : Fin n → Fin r, k' (strand p) < k' (strandSucc p) →
        MvPolynomial.aeval (u ∘ k') (restPoly * GPoly) =
          if k' = k ∨ k' = placePerm sp k then 1 else 0 := by
      intro k' hk'lt
      rw [map_mul]
      by_cases hS : ∀ i ∈ S, k i = k' i
      · have hrest_val : MvPolynomial.aeval (u ∘ k') restPoly = 1 := by
          dsimp only [restPoly]
          rw [map_prod]
          refine Finset.prod_eq_one fun i hi ↦ ?_
          rw [mvAeval_aeval_X, Function.comp_apply, eval_lagrangeBasisPoly]
          simp only [hS i hi, ↓reduceIte]
        rw [hrest_val, one_mul]
        by_cases hxp : k' (strand p) = x ∨ k' (strand p) = y
        · by_cases hyp : k' (strandSucc p) = x ∨ k' (strandSucc p) = y
          · have hk'_ne : k' (strand p) ≠ k' (strandSucc p) := ne_of_lt hk'lt
            rcases hxp with hxp | hxp <;> rcases hyp with hyp | hyp
            · exact absurd (hxp.trans hyp.symm) hk'_ne
            · have hk'_eq : k' = k := by
                funext i
                by_cases hi₁ : i = strand p
                · subst hi₁; exact hxp
                · by_cases hi₂ : i = strandSucc p
                  · subst hi₂; exact hyp
                  · exact (hS i (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_erase.mpr ⟨hi₁,
                      Finset.mem_univ _⟩⟩)).symm
              have hor : k' = k ∨ k' = placePerm sp k := Or.inl hk'_eq
              simp only [hor, ↓reduceIte]
              rw [hk'_eq]
              dsimp only [GPoly]
              rw [map_prod]
              refine Finset.prod_eq_one fun j _ ↦ ?_
              simp only [map_smul, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
                Function.comp_apply, smul_eq_mul]
              change ((↑(subUnit hΔ _)⁻¹ : R) * (↑(subUnit hΔ _)⁻¹ : R)) *
                ((u x - u j.1) * (u y - u j.1)) = 1
              calc
                _ = ((↑(subUnit hΔ
                        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
                      (u x - u j.1)) *
                    ((↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) * (u y - u j.1)) := by
                    ring
                _ = 1 := by rw [inv_subUnit_mul, inv_subUnit_mul, mul_one]
            · have hk'_eq : k' = placePerm sp k := by
                funext i
                by_cases hi₁ : i = strand p
                · subst hi₁; exact hxp.trans (placePerm_transposition_strand p k).symm
                · by_cases hi₂ : i = strandSucc p
                  · subst hi₂; exact hyp.trans (placePerm_transposition_strandSucc p k).symm
                  · rw [placePerm_transposition_of_ne p k hi₁ hi₂]
                    exact (hS i (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_erase.mpr ⟨hi₁,
                      Finset.mem_univ _⟩⟩)).symm
              have hor : k' = k ∨ k' = placePerm sp k := Or.inr hk'_eq
              simp only [hor, ↓reduceIte]
              rw [hk'_eq]
              dsimp only [GPoly]
              rw [map_prod]
              refine Finset.prod_eq_one fun j _ ↦ ?_
              simp only [map_smul, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
                Function.comp_apply, smul_eq_mul]
              rw [placePerm_transposition_strand p k, placePerm_transposition_strandSucc p k]
              change ((↑(subUnit hΔ _)⁻¹ : R) * (↑(subUnit hΔ _)⁻¹ : R)) *
                ((u y - u j.1) * (u x - u j.1)) = 1
              calc
                _ = ((↑(subUnit hΔ
                        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)⁻¹ : R) *
                      (u x - u j.1)) *
                    ((↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) * (u y - u j.1)) := by
                    ring
                _ = 1 := by rw [inv_subUnit_mul, inv_subUnit_mul, mul_one]
            · exact absurd (hxp.trans hyp.symm) hk'_ne
          · push Not at hyp
            have hnor : ¬(k' = k ∨ k' = placePerm sp k) := not_or.mpr
              ⟨fun h ↦ hyp.2 (congrFun h (strandSucc p)),
                fun h ↦ hyp.1 ((congrFun h (strandSucc p)).trans
                  (placePerm_transposition_strandSucc p k))⟩
            simp only [hnor, ↓reduceIte]
            have hjmem : k' (strandSucc p) ∈ Tset :=
              Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, Finset.mem_univ _⟩⟩
            dsimp only [GPoly]
            rw [map_prod]
            exact Finset.prod_eq_zero (Finset.mem_attach Tset ⟨k' (strandSucc p), hjmem⟩)
              (by simp [Function.comp_apply])
        · push Not at hxp
          have hnor : ¬(k' = k ∨ k' = placePerm sp k) := not_or.mpr
            ⟨fun h ↦ hxp.1 (congrFun h (strand p)),
              fun h ↦ hxp.2 ((congrFun h (strand p)).trans
                (placePerm_transposition_strand p k))⟩
          simp only [hnor, ↓reduceIte]
          have hjmem : k' (strand p) ∈ Tset :=
            Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, Finset.mem_univ _⟩⟩
          dsimp only [GPoly]
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_attach Tset ⟨k' (strand p), hjmem⟩)
            (by simp [Function.comp_apply])
      · push Not at hS
        rcases hS with ⟨i₀, hi₀S, hne⟩
        have hi₀₂ : i₀ ≠ strandSucc p := (Finset.mem_erase.mp hi₀S).1
        have hi₀₁ : i₀ ≠ strand p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₀S).2).1
        have hnor : ¬(k' = k ∨ k' = placePerm sp k) := not_or.mpr
          ⟨fun h ↦ hne (congrFun h i₀).symm,
            fun h ↦ hne (((congrFun h i₀).trans
              (placePerm_transposition_of_ne p k hi₀₁ hi₀₂)).symm)⟩
        simp only [hnor, ↓reduceIte]
        have hzero : MvPolynomial.aeval (u ∘ k') restPoly = 0 := by
          dsimp only [restPoly]
          rw [map_prod]
          refine Finset.prod_eq_zero hi₀S ?_
          rw [mvAeval_aeval_X, Function.comp_apply, eval_lagrangeBasisPoly]
          simp only [hne, ↓reduceIte]
        rw [hzero, zero_mul]
    rw [hrestG, B_eq_sum_b, mul_smul_comm, Finset.mul_sum, smul_comm ux_uy ((q : R) - ↑q⁻¹),
      Finset.smul_sum]
    congr 1
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hlt_k : k (strand p) < k (strandSucc p) := hlt
      have hnlt : ¬(k (strandSucc p) < k (strand p)) := not_lt_of_gt hlt_k
      simp only [hlt_k, hnlt, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single k]
      · rw [mul_smul_comm, polyEvalHom_mul_b, haeval_restG k hlt_k]
        simp only [true_or, ↓reduceIte, one_smul, smul_smul]
        change (ux_uy * (u x - u y)) • b q u hΔ k = b q u hΔ k
        rw [inv_subUnit_mul hΔ hxy, one_smul]
      · intro k' hk' hne
        have hk'lt : k' (strand p) < k' (strandSucc p) := (Finset.mem_filter.mp hk').2
        have hne2 : k' ≠ placePerm sp k := fun heq ↦ by
          rw [heq, placePerm_transposition_strand, placePerm_transposition_strandSucc] at hk'lt
          exact not_lt_of_gt hlt_k hk'lt
        have hnor : ¬(k' = k ∨ k' = placePerm sp k) := not_or.mpr ⟨hne, hne2⟩
        rw [mul_smul_comm, polyEvalHom_mul_b, haeval_restG k' hk'lt]
        simp only [hnor, ↓reduceIte, zero_smul, smul_zero]
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt_k⟩) hmem
    · have hlt' : k (strandSucc p) < k (strand p) := hgt
      have hnlt : ¬(k (strand p) < k (strandSucc p)) := not_lt_of_gt hlt'
      have hsp_lt : placePerm sp k (strand p) < placePerm sp k (strandSucc p) := by
        rw [placePerm_transposition_strand, placePerm_transposition_strandSucc]; exact hlt'
      simp only [hnlt, hlt', ↓reduceIte, zero_sub]
      rw [Finset.sum_eq_single (placePerm sp k)]
      · rw [mul_smul_comm, polyEvalHom_mul_b, haeval_restG (placePerm sp k) hsp_lt]
        simp only [or_true, ↓reduceIte, one_smul, smul_smul]
        rw [placePerm_transposition_strand p k, placePerm_transposition_strandSucc p k]
        have h1 : ux_uy * (u y - u x) = -1 := by
          calc
            ux_uy * (u y - u x) = -(ux_uy * (u x - u y)) := by ring
            _ = -1 := by rw [inv_subUnit_mul hΔ hxy]
        change (ux_uy * (u y - u x)) • b q u hΔ (placePerm sp k) =
          -b q u hΔ (placePerm sp k)
        rw [h1, neg_one_smul]
      · intro k' hk' hne2
        have hk'lt : k' (strand p) < k' (strandSucc p) := (Finset.mem_filter.mp hk').2
        have hne1 : k' ≠ k := fun heq ↦ hnlt (heq ▸ hk'lt)
        have hnor : ¬(k' = k ∨ k' = placePerm sp k) := not_or.mpr ⟨hne1, hne2⟩
        rw [mul_smul_comm, polyEvalHom_mul_b, haeval_restG k' hk'lt]
        simp only [hnor, ↓reduceIte, zero_smul, smul_zero]
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (placePerm sp k), hsp_lt⟩) hmem

end OrthogonalIdempotents

end Papers.arxiv_2308_10387
