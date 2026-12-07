module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v2),
   https://arxiv.org/abs/2305.10514v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Papers.arxiv_2305_10514.AsymptoticGray

/-!
# Completely Positive Toeplitz and Circulant Operators and Block Representations

This module formalizes Sections 2.3, 2.5, 3, and Equation (11) of Bolaños-Servín
(`arXiv:2305.10514v2`):
- **Proposition 3 (repaired)**: Kraus structure of $\mathcal{B}_l$-invariant completely positive
  maps on $M_n(\mathbb{C})$ with at most $n^2$ Kraus operators $L_p = J^{p.1} M_p$ ($M_p$ diagonal;
  see `README.md#formalization-notes` for why $n$ Kraus operators do not suffice when $n \ge 2$).
- **Definition 4**: CP Toeplitz operators (`cpToeplitzOp`) and CP circulant
  operators (`cpCirculantOp`), together with proofs of complete positivity.
- **Proposition 7**: Block-diagonal cyclic-diagonal representation
  $[\tilde{\Phi}]_b = \bigoplus_{j=0}^{n-1} C^{(n)}$, operator-norm equality
  $\|\tilde{\Phi}\| = \|C^{(n)}\|$, and normalized Hilbert–Schmidt norm equality.
- **Lemma 8, Theorem 9**, **and Corollary 11(a)–(b)**: Block-diagonal
  representation $[\Phi]_v = \bigoplus_{l=-(n-1)}^{n-1} T_{|l|}^{(n)}$, operator-norm equality
  $\|\Phi\| = \|T_0^{(n)}\|$, characteristic-polynomial factorization (Equation (8) /
  `\label{block-spectrum}`), and the universal eigenvalues
  $\{t_0, t_0 - \sqrt{t_1 t_{-1}}, t_0 + \sqrt{t_1 t_{-1}}\}$ with explicit eigenvectors for
  $n \ge 2$.
- **Equation (11)**: Block-diagonal decomposition of
  $\Phi^{(n)} - \tilde{\Phi}^{(n)}$ in the cyclic-diagonal basis.

## Source correspondence
- Section 2.3 (Proposition 3 / Equation (4) `\label{M-circ}`, Definition 4 / `\label{def}`,
  Equations (5)–(6) `\label{CP-toep}`), Section 2.5 (Proposition 7 / `\label{iso-C}`), Section 3
  (Lemma 8 / Equation (7) `\label{phi_restriction}`, Theorem 9 / `\label{iso-T}`, Corollary 11 /
  Equation (8) `\label{block-spectrum}`), and Section 4 (Equation (10) / `\label{CP-circ}`,
  Equation (11) / `\label{dif-phi}`, Equation (14) / `\label{norm-CP}`).

## Formalization Notes
- Proposition 3: index set of Kraus operators repaired from $\mathrm{Fin}\, n$ to
  $\mathrm{Fin}\, n \times \mathrm{Fin}\, n$ ($n^2$ operators).
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Polynomial

section KrausBInvariant

private lemma fin_add_mod_eq_iff_eq_sub {n : ℕ} (u m v : Fin n) :
    ((u : ℕ) + (m : ℕ)) % n = (v : ℕ) ↔ u = v - m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact u.elim0)
  constructor
  · intro h
    ext
    rw [Fin.val_sub]
    have h1 : (n - (m : ℕ) + (v : ℕ)) % n =
        (n - (m : ℕ) + (((u : ℕ) + (m : ℕ)) % n)) % n := by rw [h]
    rw [h1, Nat.add_mod_mod]
    have h2 : n - (m : ℕ) + ((u : ℕ) + (m : ℕ)) = n + (u : ℕ) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt u.2]
  · rintro rfl
    rw [Fin.val_sub, Nat.mod_add_mod]
    have h1 : n - (m : ℕ) + (v : ℕ) + (m : ℕ) = n + (v : ℕ) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt v.2]

private lemma cyclicLeftShift_pow_mul_diagonal_apply (n m : ℕ) (d : Fin n → ℂ) (a b : Fin n) :
    (cyclicLeftShift n ^ m * Matrix.diagonal d) a b =
      if ((a : ℕ) + m) % n = (b : ℕ) then d b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [cyclicLeftShift_pow_apply]
  · intro k _ hk
    simp [Matrix.diagonal_apply_ne _ hk]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma cyclicLeftShift_fin_pow_mul_diagonal_apply {n : ℕ} (m : Fin n)
    (d : Fin n → ℂ) (a b : Fin n) :
    (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal d) a b =
      if a = b - m then d b else 0 := by
  rw [cyclicLeftShift_pow_mul_diagonal_apply]
  simp only [fin_add_mod_eq_iff_eq_sub]

private lemma conjTranspose_cyclicLeftShift_pow_mul_diagonal_mul_apply (n : ℕ) (m : Fin n)
    (d : Fin n → ℂ) (x : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal d)ᴴ * x *
        (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal d)) r c =
      star (d r) * x (r - m) (c - m) * d c := by
  have hL (u v : Fin n) :
      (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal d) u v =
        if u = v - m then d v else 0 :=
    cyclicLeftShift_fin_pow_mul_diagonal_apply m d u v
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (r - m)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (c - m)]
    · rw [Matrix.conjTranspose_apply, hL, hL]
      simp [mul_assoc]
    · intro k _ hk
      rw [hL]
      simp [hk]
    · intro hk; exact absurd (Finset.mem_univ (c - m)) hk
  · intro k _ hk
    rw [Matrix.conjTranspose_apply, hL]
    simp [hk]
  · intro hk; exact absurd (Finset.mem_univ (r - m)) hk

/-- Every completely positive operator $\Phi$ on $M_n(\mathbb{C})$ leaving each cyclic-diagonal
subspace $\mathcal{B}_l$ invariant admits a Kraus representation
$\Phi(x) = \sum_{p \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n} L_p^* x L_p$ of length $n^2$ in
which each $L_p = J^{p.1} \mathrm{diagonal}(w_p)$ for some $w_p : \mathrm{Fin}\, n \to \mathbb{C}$
(since $J^{*m} = J^{(n-m) \bmod n}$, every operator of the form $J^m M$ or $J^{*m} M$ with $M$
diagonal has this form). -/
theorem exists_kraus_cyclicLeftShift_mul_diagonal {n : ℕ}
    {Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hcp : Matrix.IsCompletelyPositive Φ)
    (hinv : ∀ (j : Fin n) (x : Matrix (Fin n) (Fin n) ℂ),
      x ∈ cyclicDiagSubspace n j → Φ x ∈ cyclicDiagSubspace n j) :
    ∃ (w : (Fin n × Fin n) → Fin n → ℂ),
      ∀ x : Matrix (Fin n) (Fin n) ℂ,
        Φ x = ∑ p : Fin n × Fin n,
          (cyclicLeftShift n ^ (p.1 : ℕ) * Matrix.diagonal (w p))ᴴ * x *
            (cyclicLeftShift n ^ (p.1 : ℕ) * Matrix.diagonal (w p)) := by
  obtain ⟨V, hV⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Φ).mp hcp
  let K : (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (V s)ᴴ
  have hK : ∀ x, Φ x = ∑ s : Fin n × Fin n, (K s)ᴴ * x * K s := by
    intro x
    rw [hV x]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [K]
  let d : (Fin n × Fin n) → Fin n → Fin n → ℂ := fun s m b ↦ K s (b - m) b
  have hK_decomp (s : Fin n × Fin n) :
      K s = ∑ m : Fin n, cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal (d s m) := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact s.1.elim0)
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single (b - a)]
    · rw [cyclicLeftShift_fin_pow_mul_diagonal_apply]
      simp [d]
    · intro m _ hm
      have hne : a ≠ b - m := fun h ↦ hm (by rw [h]; abel)
      rw [cyclicLeftShift_fin_pow_mul_diagonal_apply]
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ (b - a)) hm
  have hdiag_only (x : Matrix (Fin n) (Fin n) ℂ) :
      Φ x = ∑ m : Fin n, ∑ s : Fin n × Fin n,
        (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal (d s m))ᴴ * x *
          (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal (d s m)) := by
    have hlin : ∀ (y : Matrix (Fin n) (Fin n) ℂ),
        (∑ s : Fin n × Fin n, (K s)ᴴ * y * K s) =
          ∑ m₁ : Fin n, ∑ m₂ : Fin n, ∑ s : Fin n × Fin n,
            (cyclicLeftShift n ^ (m₁ : ℕ) * Matrix.diagonal (d s m₁))ᴴ * y *
              (cyclicLeftShift n ^ (m₂ : ℕ) * Matrix.diagonal (d s m₂)) := by
      intro y
      simp_rw [hK_decomp, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_comm]
    have hunit (a b : Fin n) :
        Φ (Matrix.single a b (1 : ℂ)) =
          ∑ m : Fin n, ∑ s : Fin n × Fin n,
            (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal (d s m))ᴴ *
              Matrix.single a b (1 : ℂ) *
              (cyclicLeftShift n ^ (m : ℕ) * Matrix.diagonal (d s m)) := by
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0)
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      ext r c
      rw [hK, hlin]
      simp only [Matrix.sum_apply]
      have hterm (m₁ m₂ : Fin n) (s : Fin n × Fin n) :
          ((cyclicLeftShift n ^ (m₁ : ℕ) * Matrix.diagonal (d s m₁))ᴴ *
              Matrix.single a b (1 : ℂ) *
              (cyclicLeftShift n ^ (m₂ : ℕ) * Matrix.diagonal (d s m₂))) r c =
            if r - m₁ = a ∧ c - m₂ = b then star (d s m₁ r) * d s m₂ c else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (c - m₂)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (r - m₁)]
          · simp only [Matrix.conjTranspose_apply, cyclicLeftShift_fin_pow_mul_diagonal_apply,
              ↓reduceIte, single_one_apply]
            split_ifs <;> ring
          · intro k _ hk
            rw [Matrix.conjTranspose_apply, cyclicLeftShift_fin_pow_mul_diagonal_apply]
            simp [hk]
          · intro hk; exact absurd (Finset.mem_univ (r - m₁)) hk
        · intro k _ hk
          rw [cyclicLeftShift_fin_pow_mul_diagonal_apply]
          simp [hk]
        · intro hk; exact absurd (Finset.mem_univ (c - m₂)) hk
      simp_rw [hterm]
      have huniq1 (m₁ : Fin n) : r - m₁ = a ↔ m₁ = r - a := by
        constructor <;> rintro rfl <;> abel
      have huniq2 (m₂ : Fin n) : c - m₂ = b ↔ m₂ = c - b := by
        constructor <;> rintro rfl <;> abel
      simp_rw [huniq1, huniq2]
      rw [Finset.sum_eq_single (r - a)]
      · rw [Finset.sum_eq_single (c - b)]
        · by_cases hm : r - a = c - b
          · simp only [hm, and_self]
            rw [Finset.sum_eq_single (c - b)]
            · simp
            · intro m _ hne
              exact Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> simp_all
            · intro hm'; exact absurd (Finset.mem_univ (c - b)) hm'
          · have hmem : Matrix.single a b (1 : ℂ) ∈ cyclicDiagSubspace n (b - a) := by
              intro u v huv
              rw [single_one_apply]
              split_ifs with h
              · exfalso; apply huv; rw [h.1, h.2]
              · rfl
            have hzero_lhs : Φ (Matrix.single a b 1) r c = 0 := by
              refine hinv (b - a) _ hmem r c fun hrc ↦ hm ?_
              calc r - a = r - (b - (b - a)) := by abel
                _ = r - (b - (c - r)) := by rw [hrc]
                _ = c - b := by abel
            have hzero_rhs :
                (∑ m : Fin n, ∑ s : Fin n × Fin n,
                  if m = r - a ∧ m = c - b then star (d s m r) * d s m c else 0) = 0 := by
              refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
              have hfalse : ¬(m = r - a ∧ m = c - b) := fun h ↦ hm (h.1.symm.trans h.2)
              simp [hfalse]
            have hlhs_val : (∑ s : Fin n × Fin n,
                if r - a = r - a ∧ c - b = c - b then star (d s (r - a) r) * d s (c - b) c else 0) =
                Φ (Matrix.single a b 1) r c := by
              rw [hK, hlin]
              simp only [Matrix.sum_apply, hterm, huniq1, huniq2]
              rw [Finset.sum_eq_single (r - a)]
              · rw [Finset.sum_eq_single (c - b)]
                · simp
                · intro m₂ _ hm₂
                  exact Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> simp_all
                · intro hm₂; exact absurd (Finset.mem_univ (c - b)) hm₂
              · intro m₁ _ hm₁
                exact Finset.sum_eq_zero fun m₂ _ ↦
                  Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> simp_all
              · intro hm₁; exact absurd (Finset.mem_univ (r - a)) hm₁
            rw [hlhs_val, hzero_lhs, hzero_rhs]
        · intro m₂ _ hm₂
          exact Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> simp_all
        · intro hm₂; exact absurd (Finset.mem_univ (c - b)) hm₂
      · intro m₁ _ hm₁
        exact Finset.sum_eq_zero fun m₂ _ ↦
          Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> simp_all
      · intro hm₁; exact absurd (Finset.mem_univ (r - a)) hm₁
    have hx : x = ∑ a : Fin n, ∑ b : Fin n, x a b • Matrix.single a b (1 : ℂ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, single_one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    conv_lhs => rw [hx, map_sum]
    simp_rw [map_sum, map_smul, hunit, Finset.smul_sum]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_rhs =>
      arg 2; ext s; rw [hx]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext a; rw [Finset.sum_comm]
  let G : Fin n → Matrix (Fin n) (Fin n) ℂ := fun m ↦
    ∑ s : Fin n × Fin n, Matrix.vecMulVec (star (d s m)) (d s m)
  have hG_psd (m : Fin n) : (G m).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun s _ ↦ Matrix.posSemidef_vecMulVec_star_self (d s m)
  refine ⟨fun mk ↦ fun b ↦ CFC.sqrt (G mk.1) mk.2 b, fun x ↦ ?_⟩
  rw [hdiag_only x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext r c
  simp only [Matrix.sum_apply, conjTranspose_cyclicLeftShift_pow_mul_diagonal_mul_apply]
  have hgram :
      (∑ k : Fin n, star (CFC.sqrt (G m) k r) * CFC.sqrt (G m) k c) =
        ∑ s : Fin n × Fin n, star (d s m r) * d s m c := by
    have hH : (CFC.sqrt (G m)).IsHermitian := by
      simpa using (CFC.sqrt_nonneg (G m)).isHermitian
    have hsqrt : (CFC.sqrt (G m))ᴴ * CFC.sqrt (G m) = G m := by
      rw [hH.eq, CFC.sqrt_mul_sqrt_self (G m) (hG_psd m).nonneg]
    have hrc := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r c) hsqrt
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, G, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply] at hrc
    exact hrc
  calc (∑ s : Fin n × Fin n, star (d s m r) * x (r - m) (c - m) * d s m c)
      = (∑ s : Fin n × Fin n, star (d s m r) * d s m c) * x (r - m) (c - m) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (∑ k : Fin n, star (CFC.sqrt (G m) k r) * CFC.sqrt (G m) k c) * x (r - m) (c - m) := by
        rw [hgram]
    _ = ∑ k : Fin n, star (CFC.sqrt (G m) k r) * x (r - m) (c - m) * CFC.sqrt (G m) k c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

end KrausBInvariant

section CPToeplitzAndCirculant

/-- The Toeplitz linear superoperator
$\Phi(x) = \sum_{j=0}^{n-1} t_j S^{*j} x S^j + \sum_{j=1}^{n-1} t_{-j} S^j x S^{*j}$
associated to a symbol $t : \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def cpToeplitzOp (n : ℕ) (t : ℤ → ℝ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun x :=
    (∑ j ∈ Finset.range n, (t (j : ℤ) : ℂ) • (((leftShift n)ᴴ ^ j) * x * (leftShift n ^ j))) +
      ∑ j ∈ Finset.Ico 1 n, (t (-(j : ℤ)) : ℂ) • ((leftShift n ^ j) * x * ((leftShift n)ᴴ ^ j))
  map_add' x y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c, ← Finset.smul_sum, smul_add,
      RingHom.id_apply]

theorem cpToeplitzOp_apply (n : ℕ) (t : ℤ → ℝ) (x : Matrix (Fin n) (Fin n) ℂ) :
    cpToeplitzOp n t x =
      (∑ j ∈ Finset.range n, (t (j : ℤ) : ℂ) • (((leftShift n)ᴴ ^ j) * x * (leftShift n ^ j))) +
        ∑ j ∈ Finset.Ico 1 n,
          (t (-(j : ℤ)) : ℂ) • ((leftShift n ^ j) * x * ((leftShift n)ᴴ ^ j)) := rfl

/-- Complete positivity of `cpToeplitzOp n t` when $t_m \ge 0$ for all $m \in \mathbb{Z}$. -/
theorem isCompletelyPositive_cpToeplitzOp {n : ℕ} {t : ℤ → ℝ} (ht : ∀ m : ℤ, 0 ≤ t m) :
    Matrix.IsCompletelyPositive (cpToeplitzOp n t) := by
  let L : (Fin n ⊕ Fin n) → Matrix (Fin n) (Fin n) ℂ := fun s ↦
    match s with
    | Sum.inl j => (Real.sqrt (t (j : ℤ)) : ℂ) • ((leftShift n)ᴴ ^ (j : ℕ))
    | Sum.inr j =>
        if (j : ℕ) = 0 then 0
        else (Real.sqrt (t (-(j : ℤ))) : ℂ) • (leftShift n ^ (j : ℕ))
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose L fun x ↦ ?_
  rw [Fintype.sum_sum_type, cpToeplitzOp_apply]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : (Real.sqrt (t (j : ℤ)) : ℂ) * (Real.sqrt (t (j : ℤ)) : ℂ) = (t (j : ℤ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht _)]
    simp only [L, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq]
  · cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ]
      simp only [L, Fin.val_zero, ↓reduceIte, Matrix.zero_mul, zero_add,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine (Finset.sum_bij (fun (k : Fin m) _ ↦ (k : ℕ) + 1)
        (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun b hb ↦ ⟨⟨b - 1, by rw [Finset.mem_Ico] at hb; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_Ico] at hb; dsimp only; omega⟩)
        (fun k _ ↦ ?_)).symm
      have hsq : (Real.sqrt (t (-(((k : ℕ) + 1 : ℕ) : ℤ))) : ℂ) *
          (Real.sqrt (t (-(((k : ℕ) + 1 : ℕ) : ℤ))) : ℂ) = (t (-(((k : ℕ) + 1 : ℕ) : ℤ)) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht _)]
      simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]

/-- The circulant linear superoperator
$\tilde{\Phi}(x) = \sum_{j=0}^{n-1} c_{-j} J^{*j} x J^j$ (where $c_{n-j} \equiv c_{-j}$ modulo $n$)
associated to $c : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def cpCirculantOp (n : ℕ) (c : Fin n → ℝ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun x :=
    ∑ j : Fin n,
      (c (-j) : ℂ) • (((cyclicLeftShift n)ᴴ ^ (j : ℕ)) * x * (cyclicLeftShift n ^ (j : ℕ)))
  map_add' x y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ a, Finset.smul_sum, RingHom.id_apply]

theorem cpCirculantOp_apply (n : ℕ) (c : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℂ) :
    cpCirculantOp n c x =
      ∑ j : Fin n,
        (c (-j) : ℂ) • (((cyclicLeftShift n)ᴴ ^ (j : ℕ)) * x * (cyclicLeftShift n ^ (j : ℕ))) := rfl

/-- Complete positivity of `cpCirculantOp n c` when $c_j \ge 0$ for all $j \in \mathrm{Fin}\, n$. -/
theorem isCompletelyPositive_cpCirculantOp {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 ≤ c j) :
    Matrix.IsCompletelyPositive (cpCirculantOp n c) := by
  let L : Fin n → Matrix (Fin n) (Fin n) ℂ := fun j ↦
    (Real.sqrt (c (-j)) : ℂ) • ((cyclicLeftShift n)ᴴ ^ (j : ℕ))
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose L fun x ↦ ?_
  rw [cpCirculantOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (Real.sqrt (c (-j)) : ℂ) * (Real.sqrt (c (-j)) : ℂ) = (c (-j) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc (-j))]
  simp only [L, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq]

end CPToeplitzAndCirculant

section BlockRepresentations

/-- Standard coordinate matrix of a linear superoperator
$\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ indexed by $\mathrm{Fin}(n^2)$. -/
def stdSuperopMatrixFin (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℂ :=
  let e : (Fin n × Fin n) ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
  Matrix.reindex e e (stdSuperopMatrix n Φ)

theorem stdSuperopMatrixFin_def (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    stdSuperopMatrixFin n Φ =
      let e : (Fin n × Fin n) ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
      Matrix.reindex e e (stdSuperopMatrix n Φ) := rfl

theorem stdSuperopMatrixFin_apply (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (p q : Fin (n ^ 2)) :
    stdSuperopMatrixFin n Φ p q =
      let e : (Fin n × Fin n) ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
      stdSuperopMatrix n Φ (e.symm p) (e.symm q) := rfl

/-- Associated complex circulant matrix $C^{(n)} = (c_{j - i})_{i,j}$ of a CP circulant map. -/
def circulantOfReal (n : ℕ) (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.circulant (fun k : Fin n ↦ (c (-k) : ℂ))

theorem circulantOfReal_apply (n : ℕ) [NeZero n] (c : Fin n → ℝ) (i j : Fin n) :
    circulantOfReal n c i j = (c (j - i) : ℂ) := by
  rw [circulantOfReal, Matrix.circulant_apply]
  exact congrArg (fun k ↦ (c k : ℂ)) (neg_sub i j)

private lemma sigmaEquivProd_reindex_apply {α β R : Type*}
    (M : Matrix ((_ : α) × β) ((_ : α) × β) R) (a b : α × β) :
    Matrix.reindex (Equiv.sigmaEquivProd α β) (Equiv.sigmaEquivProd α β) M a b =
      M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := rfl

/-- With respect to the cyclic-diagonal vectorization $b$, a circulant superoperator $\tilde{\Phi}$
has the block-diagonal matrix representation
$[\tilde{\Phi}]_b = \bigoplus_{j=0}^{n-1} C^{(n)} = I_n \otimes C^{(n)}$. -/
theorem cyclicSuperopMatrix_cpCirculantOp (n : ℕ) (c : Fin n → ℝ) :
    cyclicSuperopMatrix n (cpCirculantOp n c) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (fun _ : Fin n ↦ circulantOfReal n c)) := by
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [cyclicSuperopMatrix_apply, cyclicVec_apply, cyclicCoordEquiv_apply,
    cpCirculantOp_apply, Matrix.sum_apply, Matrix.smul_apply, cyclicLeftShift_conj_single,
    single_one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sigmaEquivProd_reindex_apply]
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i₁.elim0)
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, circulantOfReal_apply]
    let r₀ : Fin n := i₁ - i₂
    rw [Finset.sum_eq_single r₀]
    · have h1 : ((i₂ : ℕ) + (r₀ : ℕ)) % n = (i₁ : ℕ) := by
        dsimp only [r₀]
        rw [Fin.sub_def, Nat.add_mod_mod]
        have heq : (i₂ : ℕ) + (n - (i₂ : ℕ) + (i₁ : ℕ)) = n + (i₁ : ℕ) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt i₁.2]
      have h2 : (((i₂ : ℕ) + (j₁ : ℕ)) % n + (r₀ : ℕ)) % n = ((i₁ : ℕ) + (j₁ : ℕ)) % n := by
        rw [Nat.mod_add_mod, add_right_comm, ← Nat.mod_add_mod, h1]
      have hcond :
          i₁ = ⟨((i₂ : ℕ) + (r₀ : ℕ)) % n, Nat.mod_lt _ hn⟩ ∧
          (⟨((i₁ : ℕ) + (j₁ : ℕ)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
            ⟨(((i₂ : ℕ) + (j₁ : ℕ)) % n + (r₀ : ℕ)) % n, Nat.mod_lt _ hn⟩ :=
        ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
      split_ifs with h
      · exact congrArg (fun k : Fin n ↦ (c k : ℂ)) (neg_sub i₁ i₂)
      · exact absurd hcond h
    · intro r _ hr
      have hne : ¬(i₁ = ⟨((i₂ : ℕ) + (r : ℕ)) % n, Nat.mod_lt _ hn⟩) := by
        intro heq
        apply hr
        have hval := congrArg Fin.val heq
        dsimp only at hval
        ext
        dsimp only [r₀]
        rw [Fin.sub_def]
        have h3 : n - (i₂ : ℕ) + (i₁ : ℕ) = n - (i₂ : ℕ) + (((i₂ : ℕ) + (r : ℕ)) % n) := by
          rw [hval]
        simp only [h3, Nat.add_mod_mod]
        have h4 : n - (i₂ : ℕ) + ((i₂ : ℕ) + (r : ℕ)) = n + (r : ℕ) := by omega
        rw [h4, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
      split_ifs with h
      · exact absurd h.1 hne
      · rfl
    · intro hr; exact absurd (Finset.mem_univ r₀) hr
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hfalse : ¬((⟨((i₁ : ℕ) + (j₁ : ℕ)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(((i₂ : ℕ) + (j₂ : ℕ)) % n + (r : ℕ)) % n, Nat.mod_lt _ hn⟩ ∧
        i₁ = ⟨((i₂ : ℕ) + (r : ℕ)) % n, Nat.mod_lt _ hn⟩) := by
      rintro ⟨h1, h2⟩
      apply hj
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2
      have hv2' : ((i₂ : ℕ) + (r : ℕ)) % n = (i₁ : ℕ) := hv2.symm
      conv_rhs at hv1 => rw [Nat.mod_add_mod, add_right_comm, ← Nat.mod_add_mod, hv2']
      ext
      have h3 : (n - (i₁ : ℕ) + (((i₁ : ℕ) + (j₁ : ℕ)) % n)) % n =
          (n - (i₁ : ℕ) + (((i₁ : ℕ) + (j₂ : ℕ)) % n)) % n := by
        rw [hv1]
      rw [Nat.add_mod_mod, Nat.add_mod_mod] at h3
      have h4 : n - (i₁ : ℕ) + ((i₁ : ℕ) + (j₁ : ℕ)) = n + (j₁ : ℕ) := by omega
      have h5 : n - (i₁ : ℕ) + ((i₁ : ℕ) + (j₂ : ℕ)) = n + (j₂ : ℕ) := by omega
      rw [h4, h5, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h3
      exact h3
    split_ifs with h
    · exact absurd ⟨h.2, h.1⟩ hfalse
    · rfl

/-- Block-diagonal operator-norm equality
$\|\tilde{\Phi}\|_{\mathrm{op}} = \|\bigoplus_{j=0}^{n-1} C^{(n)}\|_{\mathrm{op}}$. -/
theorem cpCirculantOp_l2OpNorm_eq_blockDiagonal' (n : ℕ) (c : Fin n → ℝ) :
    Matrix.l2OpNorm (stdSuperopMatrixFin n (cpCirculantOp n c)) =
      Matrix.l2OpNorm (Matrix.blockDiagonal' (fun _ : Fin n ↦ circulantOfReal n c)) := by
  rw [stdSuperopMatrixFin, Matrix.l2OpNorm_reindex,
    ← Matrix.l2OpNorm_reindex (cyclicCoordEquiv n).symm (cyclicCoordEquiv n).symm,
    ← cyclicSuperopMatrix_eq_reindex, cyclicSuperopMatrix_cpCirculantOp,
    Matrix.l2OpNorm_reindex]

/-- Operator-norm equality $\|\tilde{\Phi}\|_{\mathrm{op}} = \|C^{(n)}\|_{\mathrm{op}}$. -/
theorem cpCirculantOp_l2OpNorm (n : ℕ) [NeZero n] (c : Fin n → ℝ) :
    Matrix.l2OpNorm (stdSuperopMatrixFin n (cpCirculantOp n c)) =
      Matrix.l2OpNorm (circulantOfReal n c) := by
  rw [cpCirculantOp_l2OpNorm_eq_blockDiagonal', l2OpNorm_blockDiagonal']
  simp

/-- Block-diagonal normalized Hilbert–Schmidt norm equality
$|\tilde{\Phi}|_{n^2} = |\bigoplus_{j=0}^{n-1} C^{(n)}|_{n^2}$. -/
theorem cpCirculantOp_normHsNorm_eq_blockDiagonal' (n : ℕ) (c : Fin n → ℝ) :
    normHsNorm (n ^ 2) (stdSuperopMatrixFin n (cpCirculantOp n c)) =
      hsNorm (Matrix.blockDiagonal' (fun _ : Fin n ↦ circulantOfReal n c)) /
        Real.sqrt ((n ^ 2 : ℕ) : ℝ) := by
  rw [normHsNorm_def, stdSuperopMatrixFin, hsNorm_reindex,
    ← hsNorm_reindex (cyclicCoordEquiv n).symm (cyclicCoordEquiv n).symm,
    ← cyclicSuperopMatrix_eq_reindex, cyclicSuperopMatrix_cpCirculantOp,
    hsNorm_reindex]

/-- Normalized Hilbert–Schmidt norm equality $|\tilde{\Phi}|_{n^2} = |C^{(n)}|_n$. -/
theorem cpCirculantOp_normHsNorm (n : ℕ) (c : Fin n → ℝ) :
    normHsNorm (n ^ 2) (stdSuperopMatrixFin n (cpCirculantOp n c)) =
      normHsNorm n (circulantOfReal n c) := by
  have h1 : hsNorm (stdSuperopMatrixFin n (cpCirculantOp n c)) ^ 2 =
      (n : ℝ) * hsNorm (circulantOfReal n c) ^ 2 := by
    rw [stdSuperopMatrixFin, hsNorm_reindex,
      ← hsNorm_reindex (cyclicCoordEquiv n).symm (cyclicCoordEquiv n).symm,
      ← cyclicSuperopMatrix_eq_reindex, cyclicSuperopMatrix_cpCirculantOp,
      hsNorm_reindex, hsNorm_blockDiagonal'_sq]
    simp
  cases n with
  | zero => simp [normHsNorm_def]
  | succ m =>
    refine (sq_eq_sq₀ (normHsNorm_nonneg _ _) (normHsNorm_nonneg _ _)).mp ?_
    rw [normHsNorm_sq, normHsNorm_sq, h1]
    push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm]

/-- Associated complex Toeplitz matrix $T_0^{(n)} = (t_{i - j})_{0 \le i, j < n}$. -/
def toeplitzOfReal (n : ℕ) (t : ℤ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toeplitz n (fun m ↦ (t m : ℂ))

theorem toeplitzOfReal_def (n : ℕ) (t : ℤ → ℝ) :
    toeplitzOfReal n t = Matrix.toeplitz n (fun m ↦ (t m : ℂ)) := rfl

theorem toeplitzOfReal_apply (n : ℕ) (t : ℤ → ℝ) (i j : Fin n) :
    toeplitzOfReal n t i j = (t ((i : ℤ) - (j : ℤ)) : ℂ) := rfl

/-- The $l$-th diagonal Toeplitz block $T_{|l|}^{(n)} \in M_{n - |l|}(\mathbb{C})$ for
$l \in \{-(n - 1), \dots, n - 1\}$. -/
def toeplitzDiagBlock (n : ℕ) (t : ℤ → ℝ) (l : DiagIdx n) :
    Matrix (Fin (n - l.1.natAbs)) (Fin (n - l.1.natAbs)) ℂ :=
  leadingPrincipalSubmatrix n (n - l.1.natAbs) (Nat.sub_le n _) (toeplitzOfReal n t)

private lemma dite_matrix_apply {m n α : Type*} [Zero α]
    (P : Prop) [Decidable P] (t : P → Matrix m n α) (i : m) (j : n) :
    (if h : P then t h else 0) i j = if h : P then t h i j else 0 := by
  split_ifs <;> rfl

private lemma diagCoordEquiv_sub (n : ℕ) (l : DiagIdx n) (a : Fin (n - l.1.natAbs)) :
    ((diagCoordEquiv n ⟨l, a⟩).1 : ℤ) - ((diagCoordEquiv n ⟨l, a⟩).2 : ℤ) = l.1 := by
  have ha := a.2
  have hl := Finset.mem_Icc.mp l.2
  have hle : l.1.natAbs ≤ n := by omega
  simp only [diagCoordEquiv_apply, diagCoordToFun_def]
  split_ifs with h1
  · have hna : (l.1.natAbs : ℤ) = -l.1 := Int.ofNat_natAbs_of_nonpos h1.le
    dsimp only; omega
  · have hna : (l.1.natAbs : ℤ) = l.1 := Int.natAbs_of_nonneg (by omega)
    dsimp only; omega

/-- With respect to the diagonal vectorization $v$, a Toeplitz superoperator $\Phi$ has the
block-diagonal matrix representation $[\Phi]_v = \bigoplus_{l = -(n - 1)}^{n - 1} T_{|l|}^{(n)}$. -/
theorem diagSuperopMatrix_cpToeplitzOp (n : ℕ) (t : ℤ → ℝ) :
    diagSuperopMatrix n (cpToeplitzOp n t) =
      Matrix.blockDiagonal' (toeplitzDiagBlock n t) := by
  ext p q
  rcases p with ⟨l₁, a⟩
  rcases q with ⟨l₂, b⟩
  dsimp only [diagSuperopMatrix_apply, diagVec_apply, cpToeplitzOp_apply]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, leftShift_conj_single,
    leftShift_mul_single_conjTranspose, dite_matrix_apply, single_one_apply, Fin.ext_iff,
    smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
  have hp_diff := diagCoordEquiv_sub n l₁ a
  have hq_diff := diagCoordEquiv_sub n l₂ b
  by_cases hl : l₁ = l₂
  · subst hl
    rw [Matrix.blockDiagonal'_apply_eq, toeplitzDiagBlock, leadingPrincipalSubmatrix_apply,
      toeplitzOfReal, Matrix.toeplitz_apply]
    have ha := a.2
    have hb := b.2
    have hdiff_ab :
        ((diagCoordEquiv n ⟨l₁, a⟩).1 : ℤ) - ((diagCoordEquiv n ⟨l₁, b⟩).1 : ℤ) =
          (a : ℤ) - (b : ℤ) := by
      simp only [diagCoordEquiv_apply, diagCoordToFun_def]
      split_ifs with h1
      · change ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) = _
        omega
      · change (((a : ℕ) + l₁.1.natAbs : ℕ) : ℤ) - (((b : ℕ) + l₁.1.natAbs : ℕ) : ℤ) = _
        omega
    have hdiff_ab2 :
        ((diagCoordEquiv n ⟨l₁, a⟩).2 : ℤ) - ((diagCoordEquiv n ⟨l₁, b⟩).2 : ℤ) =
          (a : ℤ) - (b : ℤ) := by
      omega
    by_cases hab : (b : ℕ) ≤ (a : ℕ)
    · let r₀ : ℕ := (a : ℕ) - (b : ℕ)
      have hr₀_lt : r₀ < n := by omega
      rw [Finset.sum_eq_single r₀]
      · rw [Finset.sum_eq_zero (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          split_ifs with h1 h2
          · simp_all; omega
          · rfl
          · rfl), add_zero]
        have hc1 : ((diagCoordEquiv n ⟨l₁, b⟩).1 : ℕ) + r₀ < n ∧
            ((diagCoordEquiv n ⟨l₁, b⟩).2 : ℕ) + r₀ < n := by
          have := (diagCoordEquiv n ⟨l₁, a⟩).1.2
          have := (diagCoordEquiv n ⟨l₁, a⟩).2.2
          omega
        have hc2 : ((diagCoordEquiv n ⟨l₁, a⟩).1 : ℕ) = ((diagCoordEquiv n ⟨l₁, b⟩).1 : ℕ) + r₀ ∧
            ((diagCoordEquiv n ⟨l₁, a⟩).2 : ℕ) = ((diagCoordEquiv n ⟨l₁, b⟩).2 : ℕ) + r₀ := by
          omega
        have hcast : (r₀ : ℤ) = (a : ℤ) - (b : ℤ) := by omega
        simp [r₀, hc1, hc2, hcast]
      · intro r _ hr
        split_ifs with h1 h2
        · simp_all; omega
        · rfl
        · rfl
      · intro hr; exact absurd (Finset.mem_range.mpr hr₀_lt) hr
    · let r₀ : ℕ := (b : ℕ) - (a : ℕ)
      have hr₀_mem : r₀ ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_zero (fun r _ ↦ by
          split_ifs with h1 h2
          · simp_all; omega
          · rfl
          · rfl), zero_add, Finset.sum_eq_single r₀]
      · have hc1 : r₀ ≤ ((diagCoordEquiv n ⟨l₁, b⟩).1 : ℕ) ∧
            r₀ ≤ ((diagCoordEquiv n ⟨l₁, b⟩).2 : ℕ) := by omega
        have hc2 : ((diagCoordEquiv n ⟨l₁, a⟩).1 : ℕ) = ((diagCoordEquiv n ⟨l₁, b⟩).1 : ℕ) - r₀ ∧
            ((diagCoordEquiv n ⟨l₁, a⟩).2 : ℕ) = ((diagCoordEquiv n ⟨l₁, b⟩).2 : ℕ) - r₀ := by
          omega
        have hcast : -(r₀ : ℤ) = (a : ℤ) - (b : ℤ) := by omega
        simp [r₀, hc1, hc2, hcast]
      · intro r _ hr
        split_ifs with h1 h2
        · simp_all; omega
        · rfl
        · rfl
      · intro hr; exact absurd hr₀_mem hr
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hl]
    rw [Finset.sum_eq_zero (fun r _ ↦ by
        split_ifs with h1 h2
        · exfalso; apply hl; apply Subtype.ext; omega
        · rfl
        · rfl),
      Finset.sum_eq_zero (fun r _ ↦ by
        split_ifs with h1 h2
        · exfalso; apply hl; apply Subtype.ext; omega
        · rfl
        · rfl),
      add_zero]

/-- Block-diagonal operator-norm equality
$\|\Phi\|_{\mathrm{op}} = \|\overline{\bigoplus}_l T_{|l|}^{(n)}\|_{\mathrm{op}}$. -/
theorem cpToeplitzOp_l2OpNorm_eq_blockDiagonal' (n : ℕ) (t : ℤ → ℝ) :
    Matrix.l2OpNorm (stdSuperopMatrixFin n (cpToeplitzOp n t)) =
      Matrix.l2OpNorm (Matrix.blockDiagonal' (toeplitzDiagBlock n t)) := by
  rw [stdSuperopMatrixFin, Matrix.l2OpNorm_reindex,
    ← Matrix.l2OpNorm_reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm,
    ← diagSuperopMatrix_eq_reindex, diagSuperopMatrix_cpToeplitzOp]

/-- Block-diagonal normalized Hilbert–Schmidt norm equality
$|\Phi|_{n^2} = |\overline{\bigoplus}_l T_{|l|}^{(n)}|_{n^2}$. -/
theorem cpToeplitzOp_normHsNorm_eq_blockDiagonal' (n : ℕ) (t : ℤ → ℝ) :
    normHsNorm (n ^ 2) (stdSuperopMatrixFin n (cpToeplitzOp n t)) =
      hsNorm (Matrix.blockDiagonal' (toeplitzDiagBlock n t)) /
        Real.sqrt ((n ^ 2 : ℕ) : ℝ) := by
  rw [normHsNorm_def, stdSuperopMatrixFin, hsNorm_reindex,
    ← hsNorm_reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm,
    ← diagSuperopMatrix_eq_reindex, diagSuperopMatrix_cpToeplitzOp]

/-- Operator-norm equality $\|\Phi\|_{\mathrm{op}} = \|T_0^{(n)}\|_{\mathrm{op}}$. -/
theorem cpToeplitzOp_l2OpNorm (n : ℕ) [NeZero n] (t : ℤ → ℝ) :
    Matrix.l2OpNorm (stdSuperopMatrixFin n (cpToeplitzOp n t)) =
      Matrix.l2OpNorm (toeplitzOfReal n t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
    rw [Finset.mem_Icc]; omega
  let l₀ : DiagIdx n := ⟨0, h0_mem⟩
  have : Nonempty (DiagIdx n) := ⟨l₀⟩
  rw [cpToeplitzOp_l2OpNorm_eq_blockDiagonal', l2OpNorm_blockDiagonal']
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun l _ ↦ ?_
    exact l2OpNorm_leadingPrincipalSubmatrix_le n (n - l.1.natAbs) (Nat.sub_le n _) _
  · have hle := Finset.le_sup' (fun l : DiagIdx n ↦ Matrix.l2OpNorm (toeplitzDiagBlock n t l))
      (Finset.mem_univ l₀)
    have h0eq : toeplitzDiagBlock n t l₀ = toeplitzOfReal n t := by
      ext a b
      simp only [toeplitzDiagBlock, l₀, leadingPrincipalSubmatrix_apply]
      rfl
    rwa [h0eq] at hle

private lemma charpoly_fintype_congr {α R : Type*} [DecidableEq α] [CommRing R]
    (inst₁ inst₂ : Fintype α) (M : Matrix α α R) :
    @Matrix.charpoly R _ α _ inst₁ M = @Matrix.charpoly R _ α _ inst₂ M := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- The characteristic polynomial of a Toeplitz superoperator $\Phi$ factors as the product of the
characteristic polynomials of its diagonal Toeplitz blocks:
$\det(X I_{n^2} - \Phi) = \prod_{l = -(n - 1)}^{n - 1} \det(X I_{n - |l|} - T_{|l|}^{(n)})$. -/
theorem charpoly_cpToeplitzOp (n : ℕ) [NeZero n] (t : ℤ → ℝ) :
    (stdSuperopMatrixFin n (cpToeplitzOp n t)).charpoly =
      ∏ l : DiagIdx n, (toeplitzDiagBlock n t l).charpoly := by
  rw [stdSuperopMatrixFin, Matrix.charpoly_reindex,
    ← Matrix.charpoly_reindex (diagCoordEquiv n).symm,
    ← diagSuperopMatrix_eq_reindex, diagSuperopMatrix_cpToeplitzOp]
  have hbt : (Matrix.blockDiagonal' (toeplitzDiagBlock n t)).BlockTriangular Sigma.fst := by
    intro p q hpq
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt hpq)
  rw [hbt.charpoly]
  refine (Finset.prod_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).trans
    (Finset.prod_congr rfl fun l _ ↦ ?_)
  · exfalso
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hlt : 0 < n - l.1.natAbs := by
      have hm := Finset.mem_Icc.mp l.2
      omega
    let hp : Σ m : DiagIdx n, Fin (n - m.1.natAbs) := ⟨l, ⟨0, hlt⟩⟩
    exact absurd (by convert Finset.mem_image_of_mem Sigma.fst (Finset.mem_univ hp)) hl
  let e : {p : Σ m : DiagIdx n, Fin (n - m.1.natAbs) // p.1 = l} ≃ Fin (n - l.1.natAbs) :=
    { toFun := fun p ↦ p.2 ▸ p.1.2
      invFun := fun k ↦ ⟨⟨l, k⟩, rfl⟩
      left_inv := fun ⟨⟨m, k⟩, hm⟩ ↦ by rcases hm with rfl; rfl
      right_inv := fun k ↦ rfl }
  have hblock :
      (Matrix.blockDiagonal' (toeplitzDiagBlock n t)).toSquareBlock Sigma.fst l =
        Matrix.reindex e.symm e.symm (toeplitzDiagBlock n t l) := by
    ext p q
    rcases p with ⟨⟨m₁, k₁⟩, hm₁⟩
    rcases q with ⟨⟨m₂, k₂⟩, hm₂⟩
    have hm₁' : m₁ = l := hm₁
    have hm₂' : m₂ = l := hm₂
    subst hm₁' hm₂'
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.reindex_apply, e]
  rw [hblock]
  exact (charpoly_fintype_congr _ _ _).trans
    (Matrix.charpoly_reindex e.symm (toeplitzDiagBlock n t l))

/-- Eigenvalue spectrum decomposition of a Toeplitz superoperator into the union of the spectra of
its principal Toeplitz blocks:
$$\sigma(\Phi) = \bigcup_{j=0}^{n-1} \sigma(T_j^{(n)}).$$ -/
theorem roots_charpoly_cpToeplitzOp_eq_iUnion (n : ℕ) [NeZero n] (t : ℤ → ℝ) :
    {μ : ℂ | μ ∈ (stdSuperopMatrixFin n (cpToeplitzOp n t)).charpoly.roots} =
      ⋃ j : Fin n,
        {μ : ℂ | μ ∈ (leadingPrincipalSubmatrix n (n - (j : ℕ)) (Nat.sub_le n _)
          (toeplitzOfReal n t)).charpoly.roots} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [charpoly_cpToeplitzOp, Polynomial.mem_roots
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ (Matrix.charpoly_monic _).ne_zero),
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨l, _, hl0⟩
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hlt : l.1.natAbs < n := by have := Finset.mem_Icc.mp l.2; omega
    refine ⟨⟨l.1.natAbs, hlt⟩, ?_⟩
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact hl0
  · rintro ⟨j, hj⟩
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hj
    have hmem : ((j : ℕ) : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      rw [Finset.mem_Icc]; have := j.2; omega
    let l : DiagIdx n := ⟨((j : ℕ) : ℤ), hmem⟩
    refine ⟨l, Finset.mem_univ l, ?_⟩
    simpa [toeplitzDiagBlock, l] using hj

/-- For $n \ge 2$, $|e_0\rangle\langle e_{n-1}|$ is a nonzero eigenvector of $\Phi$ with
eigenvalue $t_0$. -/
theorem cpToeplitzOp_eigenvector_t0 {n : ℕ} (hn : 2 ≤ n) (t : ℤ → ℝ) :
    let e0 : Fin n := ⟨0, by omega⟩
    let en1 : Fin n := ⟨n - 1, by omega⟩
    let v : Matrix (Fin n) (Fin n) ℂ := Matrix.single e0 en1 1
    v ≠ 0 ∧ cpToeplitzOp n t v = (t 0 : ℂ) • v := by
  intro e0 en1 v
  refine ⟨?_, ?_⟩
  · intro hv
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M e0 en1) hv
    simp [v] at h
  · ext a b
    dsimp only [cpToeplitzOp_apply, v]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
      single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_zero (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        have hfalse : ¬(r ≤ (e0 : ℕ) ∧ r ≤ (en1 : ℕ)) := by simp only [e0]; omega
        simp [hfalse]), add_zero]
      simp [e0, en1, (by omega : 0 < n), (by omega : n - 1 < n)]
    · intro r _ hr
      have hne : ¬((e0 : ℕ) + r < n ∧ (en1 : ℕ) + r < n) := by
        simp only [e0, en1]; omega
      simp [hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- For $n \ge 2$, $|e_{n-1}\rangle\langle e_0|$ is a nonzero eigenvector of $\Phi$ with
eigenvalue $t_0$. -/
theorem cpToeplitzOp_eigenvector_t0_swap {n : ℕ} (hn : 2 ≤ n) (t : ℤ → ℝ) :
    let e0 : Fin n := ⟨0, by omega⟩
    let en1 : Fin n := ⟨n - 1, by omega⟩
    let v : Matrix (Fin n) (Fin n) ℂ := Matrix.single en1 e0 1
    v ≠ 0 ∧ cpToeplitzOp n t v = (t 0 : ℂ) • v := by
  intro e0 en1 v
  refine ⟨?_, ?_⟩
  · intro hv
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M en1 e0) hv
    simp [v] at h
  · ext a b
    dsimp only [cpToeplitzOp_apply, v]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
      single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_zero (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        have hfalse : ¬(r ≤ (en1 : ℕ) ∧ r ≤ (e0 : ℕ)) := by simp only [e0]; omega
        simp [hfalse]), add_zero]
      simp [e0, en1, (by omega : 0 < n), (by omega : n - 1 < n)]
    · intro r _ hr
      have hne : ¬((en1 : ℕ) + r < n ∧ (e0 : ℕ) + r < n) := by
        simp only [e0, en1]; omega
      simp [hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- First eigenvector family
$\pm \sqrt{t_{-1}} |e_{n-2}\rangle\langle e_0| + \sqrt{t_1} |e_{n-1}\rangle\langle e_1|$ of $\Phi$
for $\lambda = t_0 \pm \sqrt{t_1 t_{-1}}$ ($n \ge 2$, $t_1, t_{-1} \ge 0$). -/
theorem cpToeplitzOp_eigenvector_pm {n : ℕ} (hn : 2 ≤ n) {t : ℤ → ℝ}
    (ht1 : 0 ≤ t 1) (htm1 : 0 ≤ t (-1)) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let en2 : Fin n := ⟨n - 2, by omega⟩
    let en1 : Fin n := ⟨n - 1, by omega⟩
    let v : Matrix (Fin n) (Fin n) ℂ :=
      (sgn * Real.sqrt (t (-1)) : ℂ) • Matrix.single en2 e0 1 +
        (Real.sqrt (t 1) : ℂ) • Matrix.single en1 e1 1
    (0 < t 1 ∨ 0 < t (-1) → v ≠ 0) ∧
      cpToeplitzOp n t v = ((t 0 + sgn * Real.sqrt (t 1 * t (-1)) : ℝ) : ℂ) • v := by
  intro e0 e1 en2 en1 v
  refine ⟨?_, ?_⟩
  · intro hpos hv
    rcases hpos with h1 | hm1
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M en1 e1) hv
      have hne : (en1 : ℕ) ≠ (en2 : ℕ) := by simp only [en1, en2]; omega
      have h0 : Matrix.single en2 e0 (1 : ℂ) en1 e1 = 0 := by
        rw [single_one_apply]; simp [Fin.ext_iff, hne]
      simp only [v, Matrix.add_apply, Matrix.smul_apply, h0, mul_zero, zero_add,
        single_one_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply,
        Complex.ofReal_eq_zero] at h
      linarith [Real.sqrt_pos.mpr h1]
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M en2 e0) hv
      have hne : (en2 : ℕ) ≠ (en1 : ℕ) := by simp only [en1, en2]; omega
      have h0 : Matrix.single en1 e1 (1 : ℂ) en2 e0 = 0 := by
        rw [single_one_apply]; simp [Fin.ext_iff, hne]
      simp only [v, Matrix.add_apply, Matrix.smul_apply, h0, mul_zero, add_zero,
        single_one_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply,
        Complex.ofReal_eq_zero, mul_eq_zero] at h
      have hsqrt_pos : 0 < Real.sqrt (t (-1)) := Real.sqrt_pos.mpr hm1
      rcases h with hs0 | hsq0
      · rcases hsgn with rfl | rfl <;> norm_num at hs0
      · linarith
  · have hsingle1 :
        cpToeplitzOp n t (Matrix.single en2 e0 1) =
          (t 0 : ℂ) • Matrix.single en2 e0 1 + (t 1 : ℂ) • Matrix.single en1 e1 1 := by
      ext a b
      dsimp only [cpToeplitzOp_apply]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
        single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
      conv_lhs =>
        arg 2
        rw [Finset.sum_eq_zero (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          have hfalse : ¬(r ≤ (en2 : ℕ) ∧ r ≤ (e0 : ℕ)) := by simp only [e0]; omega
          simp [hfalse])]
      rw [add_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 1 < n)⟩)]
      have hrest :
          (∑ x ∈ ((Finset.range n).erase 0).erase 1,
            if h : (en2 : ℕ) + x < n ∧ (e0 : ℕ) + x < n then
              if (a : ℕ) = (en2 : ℕ) + x ∧ (b : ℕ) = (e0 : ℕ) + x then (t (x : ℤ) : ℂ) else 0
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hr
        have hfalse : ¬((en2 : ℕ) + r < n ∧ (e0 : ℕ) + r < n) := by simp only [en2, e0]; omega
        simp [hfalse]
      rw [hrest, add_zero]
      simp only [en2, e0, en1, e1, add_zero, (by omega : n - 2 < n), (by omega : 0 < n),
        (by omega : n - 1 < n), (by omega : 0 + 1 < n), (by omega : n - 2 + 1 = n - 1),
        and_self, ↓reduceDIte, Nat.cast_zero, Nat.cast_one]
    have hsingle2 :
        cpToeplitzOp n t (Matrix.single en1 e1 1) =
          (t 0 : ℂ) • Matrix.single en1 e1 1 + (t (-1) : ℂ) • Matrix.single en2 e0 1 := by
      ext a b
      dsimp only [cpToeplitzOp_apply]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
        single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 1]
        · simp only [en1, e1, en2, e0, add_zero, (by omega : n - 1 < n), (by omega : 1 < n),
            (by omega : 1 ≤ n - 1), (by omega : 1 ≤ 1), (by omega : n - 1 - 1 = n - 2),
            Nat.sub_self, and_self, ↓reduceDIte, Nat.cast_zero, Nat.cast_one]
        · intro r hr hne
          rw [Finset.mem_Ico] at hr
          have hfalse : ¬(r ≤ (en1 : ℕ) ∧ r ≤ (e1 : ℕ)) := by simp only [en1, e1]; omega
          simp [hfalse]
        · intro h1; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩) h1
      · intro r _ hne
        have hfalse : ¬((en1 : ℕ) + r < n ∧ (e1 : ℕ) + r < n) := by simp only [en1, e1]; omega
        simp [hfalse]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    have hv_lin : cpToeplitzOp n t v =
        (sgn * Real.sqrt (t (-1)) : ℂ) • cpToeplitzOp n t (Matrix.single en2 e0 1) +
          (Real.sqrt (t 1) : ℂ) • cpToeplitzOp n t (Matrix.single en1 e1 1) := by
      simp only [v, map_add, map_smul]
    rw [hv_lin, hsingle1, hsingle2]
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsqrt_mul : Real.sqrt (t 1 * t (-1)) = Real.sqrt (t 1) * Real.sqrt (t (-1)) :=
      Real.sqrt_mul ht1 _
    have hsq1 : Real.sqrt (t 1) * Real.sqrt (t 1) = t 1 := Real.mul_self_sqrt ht1
    have hsqm1 : Real.sqrt (t (-1)) * Real.sqrt (t (-1)) = t (-1) := Real.mul_self_sqrt htm1
    ext a b
    simp only [v, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, hsqrt_mul]
    calc (sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) *
            ((t 0 : ℂ) * Matrix.single en2 e0 1 a b + (t 1 : ℂ) * Matrix.single en1 e1 1 a b) +
          (Real.sqrt (t 1) : ℂ) *
            ((t 0 : ℂ) * Matrix.single en1 e1 1 a b + (t (-1) : ℂ) * Matrix.single en2 e0 1 a b)
        = ((t 0 : ℂ) * ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ)) +
            (Real.sqrt (t 1) : ℂ) * (t (-1) : ℂ)) * Matrix.single en2 e0 1 a b +
          ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * (t 1 : ℂ) +
            (Real.sqrt (t 1) : ℂ) * (t 0 : ℂ)) * Matrix.single en1 e1 1 a b := by ring
      _ = ((t 0 : ℂ) + (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ))) *
            ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * Matrix.single en2 e0 1 a b +
              (Real.sqrt (t 1) : ℂ) * Matrix.single en1 e1 1 a b) := by
          have h1 : (Real.sqrt (t 1) : ℂ) * (t (-1) : ℂ) =
              (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ)) *
                ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ)) := by
            have : (t (-1) : ℂ) = (Real.sqrt (t (-1)) : ℂ) * (Real.sqrt (t (-1)) : ℂ) := by
              exact_mod_cast hsqm1.symm
            have hs : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast hsgn_sq
            rw [this]
            linear_combination ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ) *
              (Real.sqrt (t (-1)) : ℂ)) * (-hs)
          have h2 : (sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * (t 1 : ℂ) =
              (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ)) *
                (Real.sqrt (t 1) : ℂ) := by
            have : (t 1 : ℂ) = (Real.sqrt (t 1) : ℂ) * (Real.sqrt (t 1) : ℂ) := by
              exact_mod_cast hsq1.symm
            rw [this]; ring
          rw [h1, h2]; ring

/-- Second eigenvector family
$\pm \sqrt{t_{-1}} |e_0\rangle\langle e_{n-2}| + \sqrt{t_1} |e_1\rangle\langle e_{n-1}|$ of $\Phi$
for $\lambda = t_0 \pm \sqrt{t_1 t_{-1}}$ ($n \ge 2$, $t_1, t_{-1} \ge 0$). -/
theorem cpToeplitzOp_eigenvector_pm_swap {n : ℕ} (hn : 2 ≤ n) {t : ℤ → ℝ}
    (ht1 : 0 ≤ t 1) (htm1 : 0 ≤ t (-1)) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let en2 : Fin n := ⟨n - 2, by omega⟩
    let en1 : Fin n := ⟨n - 1, by omega⟩
    let v : Matrix (Fin n) (Fin n) ℂ :=
      (sgn * Real.sqrt (t (-1)) : ℂ) • Matrix.single e0 en2 1 +
        (Real.sqrt (t 1) : ℂ) • Matrix.single e1 en1 1
    (0 < t 1 ∨ 0 < t (-1) → v ≠ 0) ∧
      cpToeplitzOp n t v = ((t 0 + sgn * Real.sqrt (t 1 * t (-1)) : ℝ) : ℂ) • v := by
  intro e0 e1 en2 en1 v
  refine ⟨?_, ?_⟩
  · intro hpos hv
    rcases hpos with h1 | hm1
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M e1 en1) hv
      have hne : (e1 : ℕ) ≠ (e0 : ℕ) := by simp only [e1, e0]; omega
      have h0 : Matrix.single e0 en2 (1 : ℂ) e1 en1 = 0 := by
        rw [single_one_apply]; simp [Fin.ext_iff, hne]
      simp only [v, Matrix.add_apply, Matrix.smul_apply, h0, mul_zero, zero_add,
        single_one_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply,
        Complex.ofReal_eq_zero] at h
      linarith [Real.sqrt_pos.mpr h1]
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M e0 en2) hv
      have hne : (e0 : ℕ) ≠ (e1 : ℕ) := by simp only [e1, e0]; omega
      have h0 : Matrix.single e1 en1 (1 : ℂ) e0 en2 = 0 := by
        rw [single_one_apply]; simp [Fin.ext_iff, hne]
      simp only [v, Matrix.add_apply, Matrix.smul_apply, h0, mul_zero, add_zero,
        single_one_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply,
        Complex.ofReal_eq_zero, mul_eq_zero] at h
      have hsqrt_pos : 0 < Real.sqrt (t (-1)) := Real.sqrt_pos.mpr hm1
      rcases h with hs0 | hsq0
      · rcases hsgn with rfl | rfl <;> norm_num at hs0
      · linarith
  · have hsingle1 :
        cpToeplitzOp n t (Matrix.single e0 en2 1) =
          (t 0 : ℂ) • Matrix.single e0 en2 1 + (t 1 : ℂ) • Matrix.single e1 en1 1 := by
      ext a b
      dsimp only [cpToeplitzOp_apply]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
        single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
      conv_lhs =>
        arg 2
        rw [Finset.sum_eq_zero (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          have hfalse : ¬(r ≤ (e0 : ℕ) ∧ r ≤ (en2 : ℕ)) := by simp only [e0]; omega
          simp [hfalse])]
      rw [add_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 1 < n)⟩)]
      have hrest :
          (∑ x ∈ ((Finset.range n).erase 0).erase 1,
            if h : (e0 : ℕ) + x < n ∧ (en2 : ℕ) + x < n then
              if (a : ℕ) = (e0 : ℕ) + x ∧ (b : ℕ) = (en2 : ℕ) + x then (t (x : ℤ) : ℂ) else 0
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hr
        have hfalse : ¬((e0 : ℕ) + r < n ∧ (en2 : ℕ) + r < n) := by simp only [en2, e0]; omega
        simp [hfalse]
      rw [hrest, add_zero]
      simp only [en2, e0, en1, e1, add_zero, (by omega : n - 2 < n), (by omega : 0 < n),
        (by omega : n - 1 < n), (by omega : 0 + 1 < n), (by omega : n - 2 + 1 = n - 1),
        and_self, ↓reduceDIte, Nat.cast_zero, Nat.cast_one]
    have hsingle2 :
        cpToeplitzOp n t (Matrix.single e1 en1 1) =
          (t 0 : ℂ) • Matrix.single e1 en1 1 + (t (-1) : ℂ) • Matrix.single e0 en2 1 := by
      ext a b
      dsimp only [cpToeplitzOp_apply]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
        single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 1]
        · simp only [en1, e1, en2, e0, add_zero, (by omega : n - 1 < n), (by omega : 1 < n),
            (by omega : 1 ≤ n - 1), (by omega : 1 ≤ 1), (by omega : n - 1 - 1 = n - 2),
            Nat.sub_self, and_self, ↓reduceDIte, Nat.cast_zero, Nat.cast_one]
        · intro r hr hne
          rw [Finset.mem_Ico] at hr
          have hfalse : ¬(r ≤ (e1 : ℕ) ∧ r ≤ (en1 : ℕ)) := by simp only [en1, e1]; omega
          simp [hfalse]
        · intro h1; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩) h1
      · intro r _ hne
        have hfalse : ¬((e1 : ℕ) + r < n ∧ (en1 : ℕ) + r < n) := by simp only [en1, e1]; omega
        simp [hfalse]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    have hv_lin : cpToeplitzOp n t v =
        (sgn * Real.sqrt (t (-1)) : ℂ) • cpToeplitzOp n t (Matrix.single e0 en2 1) +
          (Real.sqrt (t 1) : ℂ) • cpToeplitzOp n t (Matrix.single e1 en1 1) := by
      simp only [v, map_add, map_smul]
    rw [hv_lin, hsingle1, hsingle2]
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsqrt_mul : Real.sqrt (t 1 * t (-1)) = Real.sqrt (t 1) * Real.sqrt (t (-1)) :=
      Real.sqrt_mul ht1 _
    have hsq1 : Real.sqrt (t 1) * Real.sqrt (t 1) = t 1 := Real.mul_self_sqrt ht1
    have hsqm1 : Real.sqrt (t (-1)) * Real.sqrt (t (-1)) = t (-1) := Real.mul_self_sqrt htm1
    ext a b
    simp only [v, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, hsqrt_mul]
    calc (sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) *
            ((t 0 : ℂ) * Matrix.single e0 en2 1 a b + (t 1 : ℂ) * Matrix.single e1 en1 1 a b) +
          (Real.sqrt (t 1) : ℂ) *
            ((t 0 : ℂ) * Matrix.single e1 en1 1 a b + (t (-1) : ℂ) * Matrix.single e0 en2 1 a b)
        = ((t 0 : ℂ) * ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ)) +
            (Real.sqrt (t 1) : ℂ) * (t (-1) : ℂ)) * Matrix.single e0 en2 1 a b +
          ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * (t 1 : ℂ) +
            (Real.sqrt (t 1) : ℂ) * (t 0 : ℂ)) * Matrix.single e1 en1 1 a b := by ring
      _ = ((t 0 : ℂ) + (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ))) *
            ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * Matrix.single e0 en2 1 a b +
              (Real.sqrt (t 1) : ℂ) * Matrix.single e1 en1 1 a b) := by
          have h1 : (Real.sqrt (t 1) : ℂ) * (t (-1) : ℂ) =
              (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ)) *
                ((sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ)) := by
            have : (t (-1) : ℂ) = (Real.sqrt (t (-1)) : ℂ) * (Real.sqrt (t (-1)) : ℂ) := by
              exact_mod_cast hsqm1.symm
            have hs : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast hsgn_sq
            rw [this]
            linear_combination ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ) *
              (Real.sqrt (t (-1)) : ℂ)) * (-hs)
          have h2 : (sgn : ℂ) * (Real.sqrt (t (-1)) : ℂ) * (t 1 : ℂ) =
              (sgn : ℂ) * ((Real.sqrt (t 1) : ℂ) * (Real.sqrt (t (-1)) : ℂ)) *
                (Real.sqrt (t 1) : ℂ) := by
            have : (t 1 : ℂ) = (Real.sqrt (t 1) : ℂ) * (Real.sqrt (t 1) : ℂ) := by
              exact_mod_cast hsq1.symm
            rw [this]; ring
          rw [h1, h2]; ring

/-- For all $n \ge 2$ and $t_1, t_{-1} \ge 0$ (including when $t_1 = t_{-1} = 0$), both
$t_0 + \sqrt{t_1 t_{-1}}$ and $t_0 - \sqrt{t_1 t_{-1}}$ are eigenvalues of $\Phi$. -/
theorem exists_eigenvector_cpToeplitzOp_pm {n : ℕ} (hn : 2 ≤ n) {t : ℤ → ℝ}
    (ht1 : 0 ≤ t 1) (htm1 : 0 ≤ t (-1)) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ v : Matrix (Fin n) (Fin n) ℂ,
      v ≠ 0 ∧ cpToeplitzOp n t v = ((t 0 + sgn * Real.sqrt (t 1 * t (-1)) : ℝ) : ℂ) • v := by
  by_cases hpos : 0 < t 1 ∨ 0 < t (-1)
  · have h := cpToeplitzOp_eigenvector_pm hn ht1 htm1 sgn hsgn
    dsimp only at h
    exact ⟨_, h.1 hpos, h.2⟩
  · push Not at hpos
    have ht1_0 : t 1 = 0 := le_antisymm hpos.1 ht1
    have htm1_0 : t (-1) = 0 := le_antisymm hpos.2 htm1
    have h := cpToeplitzOp_eigenvector_t0 hn t
    dsimp only at h
    refine ⟨_, h.1, ?_⟩
    simp [ht1_0, htm1_0, h.2]

end BlockRepresentations

section AsymptoticEquivalenceCP

/-- Real-valued Gray circulant coefficients $\tilde{c}_j^{(n)}$ for $j \in \mathrm{Fin}\, n$. -/
def grayCirculantCoeffReal (t : ℤ → ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then t 0 else t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))

theorem grayCirculantCoeffReal_def (t : ℤ → ℝ) (n : ℕ) (j : Fin n) :
    grayCirculantCoeffReal t n j =
      if (j : ℕ) = 0 then t 0 else t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ)) := rfl

theorem circulantOfReal_grayCirculantCoeffReal (t : ℤ → ℝ) (n : ℕ) [NeZero n] :
    circulantOfReal n (grayCirculantCoeffReal t n) =
      grayCirculantMatrix (fun m ↦ (t m : ℂ)) n := by
  rw [circulantOfReal, grayCirculantMatrix_eq_circulant]
  ext i j
  by_cases hj : i - j = 0
  · simp [Matrix.circulant_apply, grayCirculantCoeffReal, grayCirculantCoeff_def, hj]
  · simp [Matrix.circulant_apply, grayCirculantCoeffReal, grayCirculantCoeff_def, hj]

/-- Cyclic-diagonal block of $\Phi^{(n)}$ on $\mathcal{B}_j$: $T_0^{(n)}$ for $j = 0$ and
$T_{-j}^{(n)} \oplus T_{n-j}^{(n)}$ for $1 \le j \le n - 1$. -/
def cpToeplitzCyclicBlock (t : ℤ → ℝ) (n : ℕ) (j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  if h : (j : ℕ) = 0 then
    toeplitzOfReal n t
  else
    have hj : (j : ℕ) ≤ n := le_of_lt j.2
    let e : Fin ((n - (j : ℕ)) + (j : ℕ)) ≃ Fin n := finCongr (by omega)
    Matrix.reindex e e
      (Matrix.finBlockDiag
        (leadingPrincipalSubmatrix n (n - (j : ℕ)) (Nat.sub_le n _) (toeplitzOfReal n t))
        (leadingPrincipalSubmatrix n (j : ℕ) hj (toeplitzOfReal n t)))

theorem cpToeplitzCyclicBlock_def (t : ℤ → ℝ) (n : ℕ) (j : Fin n) :
    cpToeplitzCyclicBlock t n j =
      if (j : ℕ) = 0 then
        toeplitzOfReal n t
      else
        have hj : (j : ℕ) ≤ n := le_of_lt j.2
        let e : Fin ((n - (j : ℕ)) + (j : ℕ)) ≃ Fin n := finCongr (by omega)
        Matrix.reindex e e
          (Matrix.finBlockDiag
            (leadingPrincipalSubmatrix n (n - (j : ℕ)) (Nat.sub_le n _) (toeplitzOfReal n t))
            (leadingPrincipalSubmatrix n (j : ℕ) hj (toeplitzOfReal n t))) := rfl

/-- In the cyclic-diagonal ordering, the difference $\Phi^{(n)} - \tilde{\Phi}^{(n)}$ has the
block-diagonal representation
$[\Phi^{(n)} - \tilde{\Phi}^{(n)}]_b = (T_0^{(n)} - C^{(n)}) \oplus
\bigoplus_{j=1}^{n-1} ((T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)})$. -/
theorem cyclicSuperopMatrix_cpToeplitzOp_sub_cpCirculantOp (t : ℤ → ℝ) (n : ℕ) [NeZero n] :
    cyclicSuperopMatrix n
        (cpToeplitzOp n t - cpCirculantOp n (grayCirculantCoeffReal t n)) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (fun j : Fin n ↦
          cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)) := by
  have hsub : cyclicSuperopMatrix n
      (cpToeplitzOp n t - cpCirculantOp n (grayCirculantCoeffReal t n)) =
      cyclicSuperopMatrix n (cpToeplitzOp n t) -
        cyclicSuperopMatrix n (cpCirculantOp n (grayCirculantCoeffReal t n)) := by
    ext p q
    simp [cyclicSuperopMatrix_apply, cyclicVec_apply]
  rw [hsub, cyclicSuperopMatrix_cpCirculantOp, circulantOfReal_grayCirculantCoeffReal]
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [cyclicSuperopMatrix_apply, cyclicVec_apply, cyclicCoordEquiv_apply,
    cpToeplitzOp_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    leftShift_conj_single, leftShift_mul_single_conjTranspose, dite_matrix_apply,
    single_one_apply, Fin.ext_iff, smul_eq_mul, mul_dite, mul_ite, mul_one, mul_zero,
    sigmaEquivProd_reindex_apply]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let c₁ : Fin n := ⟨((i₁ : ℕ) + (j₁ : ℕ)) % n, Nat.mod_lt _ hn⟩
  let c₂ : Fin n := ⟨((i₂ : ℕ) + (j₂ : ℕ)) % n, Nat.mod_lt _ hn⟩
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, Matrix.sub_apply]
    congr 1
    simp only [cpToeplitzCyclicBlock]
    by_cases hj0 : (j₁ : ℕ) = 0
    · simp only [hj0, ↓reduceDIte, toeplitzOfReal, Matrix.toeplitz_apply]
      have hc1 : (c₁ : ℕ) = (i₁ : ℕ) := by
        dsimp only [c₁]; rw [hj0, add_zero, Nat.mod_eq_of_lt i₁.2]
      have hc2 : (c₂ : ℕ) = (i₂ : ℕ) := by
        dsimp only [c₂]; rw [hj0, add_zero, Nat.mod_eq_of_lt i₂.2]
      by_cases hi : (i₂ : ℕ) ≤ (i₁ : ℕ)
      · let r₀ : ℕ := (i₁ : ℕ) - (i₂ : ℕ)
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_zero (fun r hr ↦ by
              rw [Finset.mem_Ico] at hr
              split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), add_zero]
          have hc1 : ((i₂ : ℕ) + r₀ < n ∧ (c₂ : ℕ) + r₀ < n) := by omega
          have hc2 : ((i₁ : ℕ) = (i₂ : ℕ) + r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) + r₀) := by omega
          simp only [c₁, c₂, hj0, add_zero] at hc1 hc2
          have hcast : (r₀ : ℤ) = (i₁ : ℤ) - (i₂ : ℤ) := by omega
          split_ifs with h1 h2
          · exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · exact absurd ⟨hc2.1, hc2.2⟩ h2
          · exact absurd ⟨hc1.1, hc1.2⟩ h1
        · intro r _ hr
          split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
        · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
      · let r₀ : ℕ := (i₂ : ℕ) - (i₁ : ℕ)
        rw [Finset.sum_eq_zero (fun r _ ↦ by
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), zero_add,
          Finset.sum_eq_single r₀]
        · have hc1 : (r₀ ≤ (i₂ : ℕ) ∧ r₀ ≤ (c₂ : ℕ)) := by omega
          have hc2 : ((i₁ : ℕ) = (i₂ : ℕ) - r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) - r₀) := by omega
          simp only [c₁, c₂, hj0, add_zero] at hc1 hc2
          have hcast : -(r₀ : ℤ) = (i₁ : ℤ) - (i₂ : ℤ) := by omega
          split_ifs with h1 h2
          · exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · exact absurd ⟨hc2.1, hc2.2⟩ h2
          · exact absurd ⟨hc1.1, hc1.2⟩ h1
        · intro r _ hr
          split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
        · intro hr; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hr
    · simp only [hj0, ↓reduceDIte]
      have hreidx (M : Matrix (Fin ((n - (j₁ : ℕ)) + (j₁ : ℕ)))
            (Fin ((n - (j₁ : ℕ)) + (j₁ : ℕ))) ℂ) :
          Matrix.reindex (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n))
            (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)) M i₁ i₂ =
            M ((finCongr _).symm i₁) ((finCongr _).symm i₂) := rfl
      rw [hreidx]
      by_cases hi1 : (i₁ : ℕ) < n - (j₁ : ℕ) <;> by_cases hi2 : (i₂ : ℕ) < n - (j₁ : ℕ)
      · have hs1 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
            Fin.castAdd (j₁ : ℕ) ⟨(i₁ : ℕ), hi1⟩ := Fin.ext rfl
        have hs2 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₂ =
            Fin.castAdd (j₁ : ℕ) ⟨(i₂ : ℕ), hi2⟩ := Fin.ext rfl
        rw [hs1, hs2, Matrix.finBlockDiag_castAdd_castAdd,
          leadingPrincipalSubmatrix_apply, toeplitzOfReal, Matrix.toeplitz_apply]
        have hc1 : (c₁ : ℕ) = (i₁ : ℕ) + (j₁ : ℕ) := by
          dsimp only [c₁]; exact Nat.mod_eq_of_lt (by omega)
        have hc2 : (c₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) := by
          dsimp only [c₂]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hle : (i₂ : ℕ) ≤ (i₁ : ℕ)
        · let r₀ : ℕ := (i₁ : ℕ) - (i₂ : ℕ)
          rw [Finset.sum_eq_single r₀]
          · rw [Finset.sum_eq_zero (fun r hr ↦ by
                rw [Finset.mem_Ico] at hr
                split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), add_zero]
            have hb1 : ((i₂ : ℕ) + r₀ < n ∧ (c₂ : ℕ) + r₀ < n) := by omega
            have hb2 : ((i₁ : ℕ) = (i₂ : ℕ) + r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) + r₀) := by omega
            dsimp only [c₁, c₂] at hb1 hb2
            have hcast : (r₀ : ℤ) = (i₁ : ℤ) - (i₂ : ℤ) := by omega
            split_ifs
            exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · intro r _ hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
          · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
        · let r₀ : ℕ := (i₂ : ℕ) - (i₁ : ℕ)
          rw [Finset.sum_eq_zero (fun r _ ↦ by
              split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), zero_add,
            Finset.sum_eq_single r₀]
          · have hb1 : (r₀ ≤ (i₂ : ℕ) ∧ r₀ ≤ (c₂ : ℕ)) := by omega
            have hb2 : ((i₁ : ℕ) = (i₂ : ℕ) - r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) - r₀) := by omega
            dsimp only [c₁, c₂] at hb1 hb2
            have hcast : -(r₀ : ℤ) = (i₁ : ℤ) - (i₂ : ℤ) := by omega
            split_ifs
            exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · intro r _ hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
          · intro hr; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hr
      · have hs1 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
            Fin.castAdd (j₁ : ℕ) ⟨(i₁ : ℕ), hi1⟩ := Fin.ext rfl
        have hs2 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₂ =
            Fin.natAdd (n - (j₁ : ℕ)) ⟨(i₂ : ℕ) - (n - (j₁ : ℕ)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hs1, hs2, Matrix.finBlockDiag_castAdd_natAdd]
        have hc1 : (c₁ : ℕ) = (i₁ : ℕ) + (j₁ : ℕ) := by
          dsimp only [c₁]; exact Nat.mod_eq_of_lt (by omega)
        have hc2 : (c₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) - n := by
          dsimp only [c₂]
          have heq : (i₂ : ℕ) + (j₁ : ℕ) = n + ((i₂ : ℕ) + (j₁ : ℕ) - n) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [Finset.sum_eq_zero (fun r _ ↦ by
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)),
          Finset.sum_eq_zero (fun r hr ↦ by
            rw [Finset.mem_Ico] at hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)),
          add_zero]
      · have hs1 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
            Fin.natAdd (n - (j₁ : ℕ)) ⟨(i₁ : ℕ) - (n - (j₁ : ℕ)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hs2 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₂ =
            Fin.castAdd (j₁ : ℕ) ⟨(i₂ : ℕ), hi2⟩ := Fin.ext rfl
        rw [hs1, hs2, Matrix.finBlockDiag_natAdd_castAdd]
        have hc1 : (c₁ : ℕ) = (i₁ : ℕ) + (j₁ : ℕ) - n := by
          dsimp only [c₁]
          have heq : (i₁ : ℕ) + (j₁ : ℕ) = n + ((i₁ : ℕ) + (j₁ : ℕ) - n) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hc2 : (c₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) := by
          dsimp only [c₂]; exact Nat.mod_eq_of_lt (by omega)
        rw [Finset.sum_eq_zero (fun r _ ↦ by
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)),
          Finset.sum_eq_zero (fun r hr ↦ by
            rw [Finset.mem_Ico] at hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)),
          add_zero]
      · have hs1 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
            Fin.natAdd (n - (j₁ : ℕ)) ⟨(i₁ : ℕ) - (n - (j₁ : ℕ)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hs2 : (finCongr (by omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₂ =
            Fin.natAdd (n - (j₁ : ℕ)) ⟨(i₂ : ℕ) - (n - (j₁ : ℕ)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hs1, hs2, Matrix.finBlockDiag_natAdd_natAdd,
          leadingPrincipalSubmatrix_apply, toeplitzOfReal, Matrix.toeplitz_apply]
        have hc1 : (c₁ : ℕ) = (i₁ : ℕ) + (j₁ : ℕ) - n := by
          dsimp only [c₁]
          have heq : (i₁ : ℕ) + (j₁ : ℕ) = n + ((i₁ : ℕ) + (j₁ : ℕ) - n) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hc2 : (c₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) - n := by
          dsimp only [c₂]
          have heq : (i₂ : ℕ) + (j₁ : ℕ) = n + ((i₂ : ℕ) + (j₁ : ℕ) - n) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        by_cases hle : (i₂ : ℕ) ≤ (i₁ : ℕ)
        · let r₀ : ℕ := (i₁ : ℕ) - (i₂ : ℕ)
          rw [Finset.sum_eq_single r₀]
          · rw [Finset.sum_eq_zero (fun r hr ↦ by
                rw [Finset.mem_Ico] at hr
                split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), add_zero]
            have hb1 : ((i₂ : ℕ) + r₀ < n ∧ (c₂ : ℕ) + r₀ < n) := by omega
            have hb2 : ((i₁ : ℕ) = (i₂ : ℕ) + r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) + r₀) := by omega
            dsimp only [c₁, c₂] at hb1 hb2
            have hcast : (r₀ : ℤ) =
                (((i₁ : ℕ) - (n - (j₁ : ℕ)) : ℕ) : ℤ) -
                  (((i₂ : ℕ) - (n - (j₁ : ℕ)) : ℕ) : ℤ) := by omega
            split_ifs
            exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · intro r _ hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
          · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
        · let r₀ : ℕ := (i₂ : ℕ) - (i₁ : ℕ)
          rw [Finset.sum_eq_zero (fun r _ ↦ by
              split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)), zero_add,
            Finset.sum_eq_single r₀]
          · have hb1 : (r₀ ≤ (i₂ : ℕ) ∧ r₀ ≤ (c₂ : ℕ)) := by omega
            have hb2 : ((i₁ : ℕ) = (i₂ : ℕ) - r₀ ∧ (c₁ : ℕ) = (c₂ : ℕ) - r₀) := by omega
            dsimp only [c₁, c₂] at hb1 hb2
            have hcast : -(r₀ : ℤ) =
                (((i₁ : ℕ) - (n - (j₁ : ℕ)) : ℕ) : ℤ) -
                  (((i₂ : ℕ) - (n - (j₁ : ℕ)) : ℕ) : ℤ) := by omega
            split_ifs
            exact congrArg (fun m : ℤ ↦ (t m : ℂ)) hcast
          · intro r _ hr
            split_ifs; all_goals first | rfl | (dsimp only [c₁, c₂] at *; omega)
          · intro hr; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hr
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj, sub_zero]
    have hcross_eq :
        ((i₁ : ℕ) + (j₁ : ℕ)) % n + (i₂ : ℕ) = ((i₂ : ℕ) + (j₂ : ℕ)) % n + (i₁ : ℕ) → False := by
      intro hcross
      apply hj; ext
      have hmod_eq :
          (((i₁ : ℕ) + (j₁ : ℕ)) % n + (i₂ : ℕ)) % n =
            (((i₂ : ℕ) + (j₂ : ℕ)) % n + (i₁ : ℕ)) % n := by rw [hcross]
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hmod_eq
      let s : ℕ := ((i₁ : ℕ) + (i₂ : ℕ)) % n
      have hs_lt : s < n := Nat.mod_lt _ hn
      have h1 : (n - s + (((i₁ : ℕ) + (j₁ : ℕ) + (i₂ : ℕ)) % n)) % n = (j₁ : ℕ) := by
        rw [Nat.add_mod_mod]
        have heq1 : (i₁ : ℕ) + (j₁ : ℕ) + (i₂ : ℕ) = (i₁ : ℕ) + (i₂ : ℕ) + (j₁ : ℕ) := by omega
        rw [heq1, Nat.add_mod (n - s), Nat.add_mod ((i₁ : ℕ) + (i₂ : ℕ)), Nat.mod_eq_of_lt j₁.2]
        have heq2 : ((n - s) % n + (s + (j₁ : ℕ)) % n) % n = (n - s + (s + (j₁ : ℕ))) % n :=
          (Nat.add_mod _ _ _).symm
        rw [heq2]
        have heq3 : n - s + (s + (j₁ : ℕ)) = n + (j₁ : ℕ) := by omega
        rw [heq3, Nat.add_mod_left, Nat.mod_eq_of_lt j₁.2]
      have h2 : (n - s + (((i₂ : ℕ) + (j₂ : ℕ) + (i₁ : ℕ)) % n)) % n = (j₂ : ℕ) := by
        rw [Nat.add_mod_mod]
        have heq1 : (i₂ : ℕ) + (j₂ : ℕ) + (i₁ : ℕ) = (i₁ : ℕ) + (i₂ : ℕ) + (j₂ : ℕ) := by omega
        rw [heq1, Nat.add_mod (n - s), Nat.add_mod ((i₁ : ℕ) + (i₂ : ℕ)), Nat.mod_eq_of_lt j₂.2]
        have heq2 : ((n - s) % n + (s + (j₂ : ℕ)) % n) % n = (n - s + (s + (j₂ : ℕ))) % n :=
          (Nat.add_mod _ _ _).symm
        rw [heq2]
        have heq3 : n - s + (s + (j₂ : ℕ)) = n + (j₂ : ℕ) := by omega
        rw [heq3, Nat.add_mod_left, Nat.mod_eq_of_lt j₂.2]
      rw [← h1, ← h2, hmod_eq]
    rw [Finset.sum_eq_zero (fun r _ ↦ by
        split_ifs with h1 h2
        · exact absurd (by omega) hcross_eq
        · rfl
        · rfl),
      Finset.sum_eq_zero (fun r _ ↦ by
        split_ifs with h1 h2
        · exact absurd (by omega) hcross_eq
        · rfl
        · rfl),
      add_zero]

/-- Cyclic-diagonal block representation of a Toeplitz superoperator:
$[\Phi^{(n)}]_b = T_0^{(n)} \oplus \bigoplus_{j=1}^{n-1} (T_{-j}^{(n)} \oplus T_{n-j}^{(n)})$. -/
theorem cyclicSuperopMatrix_cpToeplitzOp (t : ℤ → ℝ) (n : ℕ) [NeZero n] :
    cyclicSuperopMatrix n (cpToeplitzOp n t) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (cpToeplitzCyclicBlock t n)) := by
  have hsub : cyclicSuperopMatrix n
      (cpToeplitzOp n t - cpCirculantOp n (grayCirculantCoeffReal t n)) =
      cyclicSuperopMatrix n (cpToeplitzOp n t) -
        cyclicSuperopMatrix n (cpCirculantOp n (grayCirculantCoeffReal t n)) := by
    ext p q
    simp [cyclicSuperopMatrix_apply, cyclicVec_apply]
  have h1 := cyclicSuperopMatrix_cpToeplitzOp_sub_cpCirculantOp t n
  rw [hsub, sub_eq_iff_eq_add, cyclicSuperopMatrix_cpCirculantOp,
    circulantOfReal_grayCirculantCoeffReal] at h1
  rw [h1]
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hj]

end AsymptoticEquivalenceCP

end Papers.arxiv_2305_10514
end
