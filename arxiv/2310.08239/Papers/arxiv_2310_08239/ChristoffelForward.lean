/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.Section2AndBasis

/-!
# Forward Christoffel Modification of Bivariate Reflexive Orthogonal Polynomials

Formalizes the forward Christoffel theory from Section 6.5 of
`main.tex` (`arXiv:2310.08239`, lines 1414–1483): quadratic
polynomial modifications `λ(x, y) = a (x^2 + y^2) + b x y + c (x + y) + d`, reflexivity
preservation under `v = λ u`, unique forward expansion
`Q_n = Qtilde_n + R_n Qtilde_{n-1} + S_n Qtilde_{n-2}`, non-vanishing of `S_2`, and
centrosymmetry of the connection matrices `R_n` and `S_n`.

## Main declarations

* `christoffelQuadPoly`, `swapVars_christoffelQuadPoly`, `totalDegree_christoffelQuadPoly_le_two`,
  `totalDegree_christoffelQuadPoly_eq_two`: reflexive quadratic modifying polynomial.
* `christoffelFunctional`, `christoffelFunctional_isReflexive`,
  `christoffelFunctional_quad_isReflexive`: Christoffel functional `v = λ u` and reflexivity.
* `IsMOPS.isReflexivePS`, `prevPrevVec`: MOPS reflexivity and two-step shifted vector `P_{n - 2}`.
* `christoffel_forward_expansion`, `christoffel_forward_S2_ne_zero`,
  `christoffel_Rn_Sn_isCentrosymmetric`: forward Christoffel connection theorem
  (`[DFPP16, Th. 4.1]`), `S_2 ≠ 0`, and centrosymmetry of `R_n` and `S_n`.

## Formalization Notes

See `Papers/arxiv_2310_08239/ChristoffelConverse.lean` and `README.md#formalization-notes` for
the converse Christoffel sign/index and compatibility errata in lines 1484–1495 of `main.tex`.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix

private theorem add_le_totalDegree {p : MvPolynomial (Fin 2) ℝ} {s : Fin 2 →₀ ℕ}
    (hs : p.coeff s ≠ 0) : s 0 + s 1 ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

/-- Symmetric quadratic polynomial `λ(x, y) = a (x^2 + y^2) + b x y + c (x + y) + d`. -/
noncomputable def christoffelQuadPoly (a b c d : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a * (varX ^ 2 + varY ^ 2) + MvPolynomial.C b * (varX * varY) +
    MvPolynomial.C c * (varX + varY) + MvPolynomial.C d

/-- Definitional expansion of `christoffelQuadPoly`. -/
theorem christoffelQuadPoly_def (a b c d : ℝ) : christoffelQuadPoly a b c d =
    MvPolynomial.C a * (varX ^ 2 + varY ^ 2) + MvPolynomial.C b * (varX * varY) +
      MvPolynomial.C c * (varX + varY) + MvPolynomial.C d := by rfl

/-- `christoffelQuadPoly a b c d` is invariant under swapping `x ↔ y`. -/
@[simp] theorem swapVars_christoffelQuadPoly (a b c d : ℝ) :
    swapVars (christoffelQuadPoly a b c d) = christoffelQuadPoly a b c d := by
  simp only [christoffelQuadPoly_def, map_add, map_mul, map_pow, swapVars_C, swapVars_varX,
    swapVars_varY]; ring

private theorem christoffelQuadPoly_eq_monomials (a b c d : ℝ) :
    christoffelQuadPoly a b c d = a • monomialBiv 2 0 + a • monomialBiv 0 2 + b • monomialBiv 1 1 +
      c • monomialBiv 1 0 + c • monomialBiv 0 1 + d • monomialBiv 0 0 := by
  simp only [christoffelQuadPoly_def, MvPolynomial.smul_eq_C_mul, monomialBiv_def, pow_zero,
    pow_one, mul_one, one_mul]; ring

/-- `christoffelQuadPoly a b c d` has total degree at most `2`. -/
theorem totalDegree_christoffelQuadPoly_le_two (a b c d : ℝ) :
    (christoffelQuadPoly a b c d).totalDegree ≤ 2 := by
  rw [← MvPolynomial.mem_restrictTotalDegree, christoffelQuadPoly_eq_monomials]
  have hm (r : ℝ) {p q : ℕ} (hpq : p + q ≤ 2) :
      r • monomialBiv p q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    Submodule.smul_mem _ r (by rwa [MvPolynomial.mem_restrictTotalDegree, totalDegree_monomialBiv])
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hm a (by omega)) (hm a (by omega))) (hm b (by omega))) (hm c (by omega)))
    (hm c (by omega))) (hm d (by omega))

/-- When `|a| + |b| > 0`, `christoffelQuadPoly a b c d` has exact total degree `2`. -/
theorem totalDegree_christoffelQuadPoly_eq_two {a b : ℝ} (c d : ℝ) (hab : |a| + |b| > 0) :
    (christoffelQuadPoly a b c d).totalDegree = 2 := by
  apply le_antisymm (totalDegree_christoffelQuadPoly_le_two a b c d)
  have hor : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; rcases h with ⟨rfl, rfl⟩; norm_num at hab
  have hbij p₁ q₁ p₂ q₂ : (bivExp p₁ q₁ = bivExp p₂ q₂) ↔ (p₁ = p₂ ∧ q₁ = q₂) :=
    ⟨bivExp_injective, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  have hcoeff p q : (christoffelQuadPoly a b c d).coeff (bivExp p q) =
      (if p = 2 ∧ q = 0 then a else 0) + (if p = 0 ∧ q = 2 then a else 0) +
      (if p = 1 ∧ q = 1 then b else 0) + (if p = 1 ∧ q = 0 then c else 0) +
      (if p = 0 ∧ q = 1 then c else 0) + (if p = 0 ∧ q = 0 then d else 0) := by
    rw [christoffelQuadPoly_eq_monomials, ← MvPolynomial.lcoeff_apply]
    simp only [map_add, map_smul, MvPolynomial.lcoeff_apply, smul_eq_mul, coeff_monomialBiv, hbij,
      mul_boole, @eq_comm _ p, @eq_comm _ q]
  rcases hor with ha | hb
  · have h := add_le_totalDegree (show (christoffelQuadPoly a b c d).coeff (bivExp 2 0) ≠ 0 by
      simp [hcoeff 2 0, ha]); simp only [bivExp_apply_zero, bivExp_apply_one] at h; omega
  · have h := add_le_totalDegree (show (christoffelQuadPoly a b c d).coeff (bivExp 1 1) ≠ 0 by
      simp [hcoeff 1 1, hb]); simp only [bivExp_apply_zero, bivExp_apply_one] at h; omega

/-- Christoffel modified moment functional `v = λ u`, defined by `⟨v, p⟩ = ⟨u, λ p⟩`. -/
noncomputable def christoffelFunctional (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (lam : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun p := u (lam * p)
  map_add' p q := by rw [mul_add, map_add]
  map_smul' r p := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

/-- Definitional evaluation of `christoffelFunctional`. -/
@[simp] theorem christoffelFunctional_apply (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (lam p : MvPolynomial (Fin 2) ℝ) : christoffelFunctional u lam p = u (lam * p) := by rfl

/-- If `u` is reflexive and `swapVars lam = lam`, then `christoffelFunctional u lam` is reflexive.
-/
theorem christoffelFunctional_isReflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {lam : MvPolynomial (Fin 2) ℝ} (hlam : swapVars lam = lam) :
    IsReflexiveFunctional (christoffelFunctional u lam) := by
  rw [isReflexiveFunctional_iff_swapVars]; intro p
  rw [christoffelFunctional_apply, christoffelFunctional_apply,
    ← ((isReflexiveFunctional_iff_swapVars u).mp hu (lam * p)), map_mul swapVars, hlam]

/-- Christoffel modification of a reflexive `u` by `christoffelQuadPoly` preserves reflexivity. -/
theorem christoffelFunctional_quad_isReflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (a b c d : ℝ) :
    IsReflexiveFunctional (christoffelFunctional u (christoffelQuadPoly a b c d)) :=
  christoffelFunctional_isReflexive hu (swapVars_christoffelQuadPoly a b c d)

/-- Any MOPS associated with a reflexive moment functional is a reflexive polynomial system. -/
theorem IsMOPS.isReflexivePS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (hu : IsReflexiveFunctional u) : IsReflexivePS Q := by
  rw [isReflexivePS_def]; intro n; have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hVQ : (fun k : Fin (n + 1) ↦ swapVars (Q n k.rev)) = Q n :=
    hQ.eq_of_monic_ortho_lt (fun k ↦ by simpa using (hQmon n k.rev).map_swapVars) fun k p hp ↦ by
      rw [← swapVars_swapVars p, ← map_mul, (isReflexiveFunctional_iff_swapVars u).mp hu]
      exact hQ.isOPS.ortho_of_totalDegree_lt (by rwa [totalDegree_swapVars]) k.rev
  exact (isReflexivePolyVec_iff _).mpr fun k ↦ (congrFun hVQ k).symm

/-- Two-step shifted polynomial vector `P_{n - 2}` of length `n - 1`. -/
def prevPrevVec (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    ∀ n : ℕ, Fin (n - 1) → MvPolynomial (Fin 2) ℝ
  | 0 => Fin.elim0 | 1 => Fin.elim0 | n + 2 => P n

/-- Evaluation of `prevPrevVec` at `0`. -/
@[simp] theorem prevPrevVec_zero (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    prevPrevVec P 0 = Fin.elim0 := by rfl

/-- Evaluation of `prevPrevVec` at `1`. -/
@[simp] theorem prevPrevVec_one (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    prevPrevVec P 1 = Fin.elim0 := by rfl

/-- Evaluation of `prevPrevVec` at `n + 2`. -/
@[simp] theorem prevPrevVec_add_two (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    prevPrevVec P (n + 2) = P n := by rfl

/-- Shift relation `prevPrevVec P (m + 1) = prevVec P m`. -/
theorem prevPrevVec_succ (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    prevPrevVec P (m + 1) = prevVec P m := funext fun j ↦ by
  cases m with | zero => exact Fin.elim0 j | succ k => rw [prevPrevVec_add_two, prevVec_succ]

private theorem mops_ortho_one {v : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsMOPS v P) {d : ℕ}
    (j : Fin (d + 1)) (hd : 1 ≤ d) : v (P d j * P 0 0) = 0 := by
  rw [← gramMatrix_apply, ((isOPS_def v P).mp hP.isOPS).2.2 d 0 (by omega)]; rfl

private theorem mops_block_coeff_eq_zero {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsMOPS u P) {m : ℕ}
    (c : (d : Fin (m + 1)) × Fin (d.val + 1) → ℝ) (d₀ : Fin (m + 1))
    (ho : ∀ i : Fin (d₀.val + 1), u (P d₀.val i *
      ∑ idx : (d : Fin (m + 1)) × Fin (d.val + 1), c idx • P idx.1.val idx.2) = 0) :
    (fun j ↦ c ⟨d₀, j⟩) = 0 := by
  classical
  let w : Fin (d₀.val + 1) → ℝ := fun j ↦ c ⟨d₀, j⟩
  have h0 : u ((∑ i, w i • P d₀.val i) * ∑ idx, c idx • P idx.1.val idx.2) = 0 := by
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, ho, smul_zero,
      Finset.sum_const_zero]
  rw [Fintype.sum_sigma, Finset.mul_sum, map_sum, Finset.sum_eq_single d₀] at h0
  · have hquad : w ⬝ᵥ (gramMatrix u P d₀.val d₀.val *ᵥ w) = 0 := by
      rw [← h0]; simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul, w]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (P d₀.val j)]; ring
    by_contra hne; exact ((hP.posDef_gramMatrix d₀.val).dotProduct_mulVec_pos hne).ne' hquad
  · intro d' _ hd'; simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hgm : gramMatrix u P d₀.val d'.val i j' = 0 := by
      rw [((isOPS_def u P).mp hP.isOPS).2.2 d₀.val d'.val (Fin.val_ne_of_ne (Ne.symm hd'))]; rfl
    rw [← gramMatrix_apply, hgm, mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ d₀) h

private theorem unique_RS_of_ops {v : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Qt : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQt : IsOPS v Qt) (n : ℕ)
    {R R' : Matrix (Fin (n + 1)) (Fin n) ℝ} {S S' : Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ}
    (heq : R.map MvPolynomial.C *ᵥ prevVec Qt n + S.map MvPolynomial.C *ᵥ prevPrevVec Qt n =
      R'.map MvPolynomial.C *ᵥ prevVec Qt n + S'.map MvPolynomial.C *ᵥ prevPrevVec Qt n) :
    R = R' ∧ S = S' := by
  cases n with
  | zero => exact ⟨Matrix.ext fun _ j ↦ Fin.elim0 j, Matrix.ext fun _ j ↦ Fin.elim0 j⟩
  | succ m =>
    have hli := Fintype.linearIndependent_iff.mp (hQt.linearIndependent_curr_prev m)
    have hrow (i : Fin (m + 2)) : (∀ j, R i j = R' i j) ∧ (∀ r, S i r = S' i r) := by
      let g : Fin (m + 1) ⊕ Fin m → ℝ := Sum.elim (fun j ↦ R i j - R' i j) (fun r ↦ S i r - S' i r)
      have hg0 : ∑ x, g x • Sum.elim (Qt m) (prevVec Qt m) x = 0 := by
        have hi := sub_eq_zero.mpr (congrFun heq i)
        simp only [prevVec_succ, prevPrevVec_succ, Pi.add_apply, Matrix.mulVec, dotProduct,
          Matrix.map_apply] at hi
        rw [Fintype.sum_sum_type]; simp only [g, Sum.elim_inl, Sum.elim_inr, sub_smul,
          Finset.sum_sub_distrib, MvPolynomial.smul_eq_C_mul]; convert hi using 1; abel
      exact ⟨fun j ↦ sub_eq_zero.mp (hli g hg0 (Sum.inl j)),
        fun r ↦ sub_eq_zero.mp (hli g hg0 (Sum.inr r))⟩
    exact ⟨Matrix.ext fun i j ↦ (hrow i).1 j, Matrix.ext fun i r ↦ (hrow i).2 r⟩

/-- Forward Christoffel expansion (`[DFPP16, Th. 4.1]`): if `Q` is a MOPS for `u`, `Qtilde` is a
MOPS for `v = christoffelFunctional u lam`, and `lam.totalDegree ≤ 2`, then there exist unique
`R_n` and `S_n` such that `Q_n = Qtilde_n + R_n Qtilde_{n-1} + S_n Qtilde_{n-2}` for all `n`. -/
theorem christoffel_forward_expansion {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {lam : MvPolynomial (Fin 2) ℝ} (hlam : lam.totalDegree ≤ 2)
    {Q Qtilde : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS u Q) (hQt : IsMOPS (christoffelFunctional u lam) Qtilde) :
    ∃! RS : (∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) ×
        (∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ),
      ∀ n : ℕ, Q n = Qtilde n + (RS.1 n).map MvPolynomial.C *ᵥ prevVec Qtilde n +
        (RS.2 n).map MvPolynomial.C *ᵥ prevPrevVec Qtilde n := by
  classical
  let v := christoffelFunctional u lam
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hQtmon := (isMonicPS_def Qtilde).mp hQt.isMonicPS
  have hex_n (n : ℕ) : ∃ (Rn : Matrix (Fin (n + 1)) (Fin n) ℝ)
      (Sn : Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ),
      Q n = Qtilde n + Rn.map MvPolynomial.C *ᵥ prevVec Qtilde n +
        Sn.map MvPolynomial.C *ᵥ prevPrevVec Qtilde n := by
    cases n with
    | zero =>
      refine ⟨0, 0, funext fun k ↦ ?_⟩
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x,
        add_zero, (isMonicBivPoly_zero_iff k _).mp (hQmon 0 k),
        (isMonicBivPoly_zero_iff k _).mp (hQtmon 0 k)]
    | succ m =>
      have hex_c (k : Fin (m + 2)) : ∃ c : (d : Fin (m + 1)) × Fin (d.val + 1) → ℝ,
          Q (m + 1) k - Qtilde (m + 1) k =
            ∑ idx : (d : Fin (m + 1)) × Fin (d.val + 1), c idx • Qtilde idx.1.val idx.2 := by
        have hm : Q (m + 1) k - Qtilde (m + 1) k ∈
            MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
          rw [show Q (m + 1) k - Qtilde (m + 1) k = (Q (m + 1) k - canonicalBasisVec (m + 1) k) -
            (Qtilde (m + 1) k - canonicalBasisVec (m + 1) k) by abel]
          exact Submodule.sub_mem _
            ((isMonicBivPoly_iff_sub_mem (Nat.succ_pos m) k _).mp (hQmon (m + 1) k))
            ((isMonicBivPoly_iff_sub_mem (Nat.succ_pos m) k _).mp (hQtmon (m + 1) k))
        rw [← hQt.isOPS.span_eq_restrictTotalDegree m,
          Submodule.mem_span_range_iff_exists_fun] at hm
        exact hm.imp fun _ hc ↦ hc.symm
      choose c hc using hex_c
      cases m with
      | zero =>
        refine ⟨Matrix.of fun k j ↦ c k ⟨0, j⟩, 0, funext fun k ↦ ?_⟩
        have hck := hc k; rw [Fintype.sum_sigma, Fin.sum_univ_one] at hck
        simp only [prevVec_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.of_apply, Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x, add_zero,
          ← MvPolynomial.smul_eq_C_mul]
        change Q 1 k = Qtilde 1 k + ∑ y, c k ⟨0, y⟩ • Qtilde 0 y
        change Q 1 k - Qtilde 1 k = ∑ y, c k ⟨0, y⟩ • Qtilde 0 y at hck; rw [← hck]; abel
      | succ l =>
        have hvanish (k : Fin (l + 3)) (d : Fin (l + 2)) (hd : d.val < l) (j₀ : Fin (d.val + 1)) :
            c k ⟨d, j₀⟩ = 0 := by
          refine congrFun (mops_block_coeff_eq_zero hQt (c k) d fun i ↦ ?_) j₀
          rw [← hc k, mul_sub, map_sub]
          have hdeg : (Qtilde d.val i).totalDegree = d.val := (hQtmon d.val i).totalDegree_eq
          have h1 : v (Qtilde d.val i * Q (l + 2) k) = 0 := by
            change u (lam * (Qtilde d.val i * Q (l + 2) k)) = 0
            rw [show lam * (Qtilde d.val i * Q (l + 2) k) = Q (l + 2) k * (lam * Qtilde d.val i)
              by ring]
            exact hQ.isOPS.ortho_of_totalDegree_lt
              ((MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)) k
          have h2 : v (Qtilde d.val i * Qtilde (l + 2) k) = 0 := by
            rw [mul_comm]; exact hQt.isOPS.ortho_of_totalDegree_lt (by omega) k
          rw [h1, h2, sub_self]
        let dR : Fin (l + 2) := ⟨l + 1, by omega⟩; let dS : Fin (l + 2) := ⟨l, by omega⟩
        have hd_ne : dS ≠ dR :=
          fun h ↦ by have := congrArg Fin.val h; dsimp [dR, dS] at this; omega
        refine ⟨Matrix.of fun k j ↦ c k ⟨dR, j⟩, Matrix.of fun k r ↦ c k ⟨dS, r⟩, funext fun k ↦ ?_⟩
        have hck := hc k
        rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ dR),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hd_ne, Finset.mem_univ dS⟩)] at hck
        have hrest : ∑ x ∈ (Finset.univ.erase dR).erase dS,
            ∑ j : Fin (x.val + 1), c k ⟨x, j⟩ • Qtilde x.val j = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
            rcases Finset.mem_erase.mp hx with ⟨hxS, hxR⟩
            have : x.val ≠ l + 1 := fun h ↦ (Finset.mem_erase.mp hxR).1 (Fin.ext h)
            have : x.val ≠ l := fun h ↦ hxS (Fin.ext h)
            rw [hvanish k x (by omega) j, zero_smul]
        rw [hrest, add_zero] at hck
        simp only [prevVec_succ, prevPrevVec_add_two, Pi.add_apply, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Matrix.of_apply, ← MvPolynomial.smul_eq_C_mul]
        change Q (l + 2) k = Qtilde (l + 2) k + ∑ j, c k ⟨dR, j⟩ • Qtilde dR.val j +
          ∑ r, c k ⟨dS, r⟩ • Qtilde dS.val r
        rw [add_assoc, ← hck, add_sub_cancel]
  choose R S hRS using hex_n
  refine ⟨(R, S), hRS, fun ⟨R', S'⟩ hRS' ↦ ?_⟩
  have huniq n : R' n = R n ∧ S' n = S n := by
    have heq := (hRS' n).symm.trans (hRS n); simp only [add_assoc] at heq
    exact unique_RS_of_ops hQt.isOPS n (add_left_cancel heq)
  exact Prod.ext (funext fun n ↦ (huniq n).1) (funext fun n ↦ (huniq n).2)

/-- Non-vanishing of `S_2` in `[DFPP16, Th. 4.1]` when `lam.totalDegree = 2`. -/
theorem christoffel_forward_S2_ne_zero {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {lam : MvPolynomial (Fin 2) ℝ} (hlam : lam.totalDegree = 2)
    {Q Qtilde : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS u Q) (hQt : IsMOPS (christoffelFunctional u lam) Qtilde)
    {R₂ : Matrix (Fin 3) (Fin 2) ℝ} {S₂ : Matrix (Fin 3) (Fin 1) ℝ}
    (hrel : Q 2 = Qtilde 2 + R₂.map MvPolynomial.C *ᵥ Qtilde 1 +
      S₂.map MvPolynomial.C *ᵥ Qtilde 0) : S₂ ≠ 0 := by
  classical
  intro hS2; let v := christoffelFunctional u lam
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hu_ortho (k : Fin 3) : u (Q 2 k * lam) = 0 := by
    have hk := congrArg (fun p ↦ v (p * Qtilde 0 0)) (congrFun hrel k)
    have ho : ∀ (d : ℕ), 1 ≤ d → ∀ j : Fin (d + 1), v (Qtilde d j * Qtilde 0 0) = 0 :=
      fun _ hd j ↦ mops_ortho_one hQt j hd
    rw [hS2] at hk
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.map_apply, MvPolynomial.C_mul', add_mul,
      Finset.sum_mul, smul_mul_assoc, map_add, map_sum, map_smul, smul_eq_mul, ho 2 (by decide),
      ho 1 le_rfl, mul_zero] at hk
    rw [(isMonicBivPoly_zero_iff 0 _).mp ((isMonicPS_def Qtilde).mp hQt.isMonicPS 0 0), mul_one]
      at hk
    change u (lam * Q 2 k) = 0 at hk; rwa [mul_comm] at hk
  have hlam_mem : lam ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
    rw [MvPolynomial.mem_restrictTotalDegree, hlam]
  rw [← hQ.isOPS.span_eq_restrictTotalDegree 2, Submodule.mem_span_range_iff_exists_fun] at hlam_mem
  obtain ⟨c, hc⟩ := hlam_mem; let d2 : Fin 3 := ⟨2, by decide⟩
  have hα0 := mops_block_coeff_eq_zero hQ c d2 fun k ↦ by rw [hc]; exact hu_ortho k
  have hle1 : lam ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [← hc, Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ d2),
      Finset.sum_eq_zero fun j _ ↦ by
        change c ⟨d2, j⟩ • Q d2.val j = 0; rw [congrFun hα0 j]; simp, zero_add]
    refine Submodule.sum_mem _ fun x hx ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have : x.val ≠ 2 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    rw [MvPolynomial.mem_restrictTotalDegree, (hQmon x.val j).totalDegree_eq]; omega
  rw [MvPolynomial.mem_restrictTotalDegree, hlam] at hle1; omega

/-- Swapping variables reverses `(M *ᵥ V)` whenever `V` is reflexive (`swapVars (V j) = V j.rev`).
-/
theorem swapVars_mulVec_reverse_of_reflexive {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) ℝ) (V : Fin m → MvPolynomial (Fin 2) ℝ)
    (hV : ∀ j : Fin m, swapVars (V j) = V j.rev) (k : Fin r) :
    swapVars ((M.map MvPolynomial.C *ᵥ V) k.rev) = (M.rectReverse.map MvPolynomial.C *ᵥ V) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.rectReverse_apply, map_sum,
    map_mul, swapVars_C, hV]
  rw [← Equiv.sum_comp Fin.revPerm fun j ↦ MvPolynomial.C (M k.rev j) * V j.rev]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Reversal symmetry under `swapVars` for `prevVec P n` of a reflexive polynomial system `P`. -/
theorem swapVars_prevVec {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsReflexivePS P) (n : ℕ) (j : Fin n) :
    swapVars (prevVec P n j) = prevVec P n j.rev := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [prevVec_succ]
    exact (isReflexivePolyVec_iff_swapVars (P m)).mp ((isReflexivePS_def P).mp hP m) j

/-- Reversal symmetry under `swapVars` for `prevPrevVec P n` of a reflexive polynomial system `P`.
-/
theorem swapVars_prevPrevVec {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsReflexivePS P) (n : ℕ) (j : Fin (n - 1)) :
    swapVars (prevPrevVec P n j) = prevPrevVec P n j.rev := by
  cases n with | zero => exact Fin.elim0 j | succ m =>
    rw [prevPrevVec_succ]; exact swapVars_prevVec hP m j

/-- Centrosymmetry of `R_n` and `S_n` in `Q_n = Qtilde_n + R_n Qtilde_{n-1} + S_n Qtilde_{n-2}`
whenever `Q` and `Qtilde` are reflexive and `Qtilde` is an OPS. -/
theorem christoffel_Rn_Sn_isCentrosymmetric {v : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q Qtilde : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQt : IsOPS v Qtilde) (hQref : IsReflexivePS Q) (hQtref : IsReflexivePS Qtilde)
    {n : ℕ} {Rn : Matrix (Fin (n + 1)) (Fin n) ℝ} {Sn : Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ}
    (hrel : Q n = Qtilde n + Rn.map MvPolynomial.C *ᵥ prevVec Qtilde n +
      Sn.map MvPolynomial.C *ᵥ prevPrevVec Qtilde n) :
    Rn.IsRectCentrosymmetric ∧ Sn.IsRectCentrosymmetric := by
  have hQ_k := (isReflexivePolyVec_iff (Q n)).mp ((isReflexivePS_def Q).mp hQref n)
  have hQt_k := (isReflexivePolyVec_iff (Qtilde n)).mp ((isReflexivePS_def Qtilde).mp hQtref n)
  have heq : Rn.map MvPolynomial.C *ᵥ prevVec Qtilde n +
      Sn.map MvPolynomial.C *ᵥ prevPrevVec Qtilde n =
      Rn.rectReverse.map MvPolynomial.C *ᵥ prevVec Qtilde n +
        Sn.rectReverse.map MvPolynomial.C *ᵥ prevPrevVec Qtilde n := funext fun k ↦ by
    have hk1 := congrFun hrel k; have hk2 := congrArg swapVars (congrFun hrel k.rev)
    rw [← hQ_k k] at hk2
    simp only [Pi.add_apply, map_add, ← hQt_k k, add_assoc,
      swapVars_mulVec_reverse_of_reflexive Rn _ (swapVars_prevVec hQtref n) k,
      swapVars_mulVec_reverse_of_reflexive Sn _ (swapVars_prevPrevVec hQtref n) k] at hk1 hk2
    simpa only [Pi.add_apply] using add_left_cancel (hk1.symm.trans hk2)
  exact (unique_RS_of_ops hQt n heq).imp
    (fun h ↦ (Matrix.isRectCentrosymmetric_def _).mpr h.symm)
    (fun h ↦ (Matrix.isRectCentrosymmetric_def _).mpr h.symm)

end Papers.arxiv_2310_08239
