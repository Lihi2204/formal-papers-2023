/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.Descent

import Mathlib.Data.ZMod.QuotientRing

/-!
# Recursive Counting Formula for Prime-Power Sublattice Classes

Formalizes the valuation and recursive counting machinery of Section 4 of `arXiv:2310.12519v1`
(lines 367–400):
1. **Augmented diagonal matrix $M^\star$ and valuation parameters**: defines `Matrix.augDiagMatrix`,
   `ZLattice.padicDelta`, `ZLattice.zmodPadicDelta`, and `ZLattice.etaVal`, proving monotonicity of
   $\eta_k$, evaluating $D_k(M^\star) = p^{\sum_{i < k - 1} \beta_i + \eta_k(\beta, \delta)}$, and
   deducing $\sum_{i < k} \gamma_i = \sum_{i < k - 1} \beta_i + \eta_k(\beta, \delta)$ on
   $\Lambda_{n-1}^*(b_1^\star)$ under any $\kappa : \Lambda_{n-1} / \Lambda_{n-1}^* \simeq_+
   \prod_i \mathbb{Z} / p^{\beta_i}\mathbb{Z}$.
2. **Cutoff $k_0$, admissibility `(4.3)`, $T(r_1, \alpha, \beta)$, and $\tau(\beta, \delta)$
   `(4.4)`**: defines `ZLattice.etaCutoff` with sentinel $n + 1$, proves
   `ZLattice.admissibleAlpha_iff_prefix_sum`, constructs `ZLattice.deltaSet`, and proves the fiber
   count `ZLattice.tauCount`.
3. **Recursive formula `(4.5)`**: proves `ZLattice.intPrimePowerClassCount_succ`,
   `ZLattice.primePowerClassCount_eq_sum_descent`, and
   `ZLattice.primePowerClassCount_eq_sum_tailLattice` (Theorem 4.2).

## Main declarations

* `Matrix.augDiagMatrix`, `Matrix.rowLattice_augDiagMatrix`, `Matrix.minorGcdAt_augDiagMatrix`,
  `Matrix.minorGcdAt_dropColZero_eq_prime_pow_etaVal`.
* `ZLattice.padicDelta`, `ZLattice.pow_padicDelta_eq_gcd`, `ZLattice.padicDelta_eq_ite`,
  `ZLattice.zmodPadicDelta`, `ZLattice.etaVal`, `ZLattice.etaVal_mono`,
  `ZLattice.Sublattice.sum_adjoinVec_exp_eq_sum_add_etaVal`.
* `ZLattice.etaCutoff`, `ZLattice.admissibleAlpha`, `ZLattice.admissibleAlpha_iff_prefix_sum`,
  `ZLattice.deltaSet`, `ZLattice.tauCount`, `ZLattice.card_zmodPadicDelta_eq_tauCount`,
  `ZLattice.Sublattice.card_quotient_zmodPadicDelta_eq_tauCount`.
* `ZLattice.intPrimePowerClassCount_succ`, `ZLattice.intPrimePowerClassCount_one`,
  `ZLattice.primePowerClassCount_eq_sum_descent`,
  `ZLattice.primePowerClassCount_eq_sum_tailLattice`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 367–400):
* Lines 369–384 ($M^\star$, $\delta_i$, $\eta_k$, $D_k(M^\star)$): `Matrix.augDiagMatrix`,
  `ZLattice.padicDelta`, `ZLattice.etaVal`, `Matrix.minorGcdAt_augDiagMatrix`,
  `ZLattice.Sublattice.sum_adjoinVec_exp_eq_sum_add_etaVal`.
* Lines 386–396 ($k_0$, `(4.3)`, $T(r_1, \alpha, \beta)$, `(4.4)`): `ZLattice.etaCutoff`,
  `ZLattice.admissibleAlpha`, `ZLattice.admissibleAlpha_iff_prefix_sum`, `ZLattice.deltaSet`,
  `ZLattice.tauCount`, `ZLattice.card_zmodPadicDelta_eq_tauCount`,
  `ZLattice.Sublattice.card_quotient_zmodPadicDelta_eq_tauCount`.
* Theorem `\label{thm:4.2}` `(4.5)` (lines 398–400): `ZLattice.intPrimePowerClassCount_succ`,
  `ZLattice.primePowerClassCount_eq_sum_descent`,
  `ZLattice.primePowerClassCount_eq_sum_tailLattice`.

## Formalization notes

* In Section 4 (lines 379–392), $k_0 = \min\{1 \le k \le n \mid r_1 < \eta_k\}$ requires the
  sentinel $k_0 = n$ when $r_1 \ge \eta_{n-1}$ (`ZLattice.etaCutoff` returns `n + 1` in ambient
  dimension `n + 1`), and at $k_0 = 1$ ($r_1 < \eta_1$) the $k = 1$ and $k = k_0$ branches of
  `(4.3)` overlap. `ZLattice.admissibleAlpha` differences lines 389–390 uniformly.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped _root_.Matrix

/-! ## Augmented Diagonal Matrix $M^\star$ -/

namespace Matrix
open _root_.Matrix
section AugDiagMatrix

variable {n : ℕ}

/-- The `(n + 1) × n` integer matrix `M^\star` whose top row is `c` and whose bottom `n × n` block
is `diag(p ^ β₀, …, p ^ β_{n-1})`. -/
def augDiagMatrix (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of (Fin.cons c (Matrix.diagonal fun j : Fin n ↦ (p : ℤ) ^ β j))
theorem augDiagMatrix_def (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) :
    augDiagMatrix p β c =
      Matrix.of (Fin.cons c (Matrix.diagonal fun j : Fin n ↦ (p : ℤ) ^ β j)) := rfl
@[simp] theorem augDiagMatrix_zero (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) (j : Fin n) :
    augDiagMatrix p β c 0 j = c j := rfl
@[simp] theorem augDiagMatrix_succ (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) (i j : Fin n) :
    augDiagMatrix p β c i.succ j = if i = j then (p : ℤ) ^ β i else 0 :=
  Matrix.diagonal_apply (fun m : Fin n ↦ (p : ℤ) ^ β m) i j

/-- `augDiagMatrix p β c` agrees with deleting column `0` from `consRowHNFBlock`. -/
theorem dropColZero_consRowHNFBlock_diagonal (h₁ : ℤ) (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) :
    (Matrix.dropColZero (consRowHNFBlock h₁ c (Matrix.diagonal fun j : Fin n ↦ (p : ℤ) ^ β j))) =
      augDiagMatrix p β c := by ext i j; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- The row lattice of `augDiagMatrix p β c` is generated by `diag(p ^ β)` together with `c`. -/
theorem rowLattice_augDiagMatrix (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ) :
    (Matrix.rowLattice (augDiagMatrix p β c)) =
      (Matrix.rowLattice (Matrix.diagonal fun j : Fin n ↦ (p : ℤ) ^ β j)) ⊔ Submodule.span ℤ {c} :=
        by
  rw [← dropColZero_consRowHNFBlock_diagonal 0 p β c, rowLattice_dropColZero,
    tailBlock_consRowHNFBlock, headRowTail_consRowHNFBlock]

end AugDiagMatrix
end Matrix

/-! ## Truncated $p$-adic Valuation $\delta_i$ and Minimum $\eta_k(\beta, \delta)$ -/

namespace ZLattice
open _root_.ZLattice
section Valuations

/-- Truncated `p`-adic valuation `δ = ord_p(gcd(|c|, p ^ m))`, equal to `m` when `p ^ m ∣ c` and
`ord_p(c)` otherwise for prime `p`. -/
def padicDelta (p m : ℕ) (c : ℤ) : ℕ := (Nat.gcd c.natAbs (p ^ m)).factorization p
theorem padicDelta_def (p m : ℕ) (c : ℤ) :
    padicDelta p m c = (Nat.gcd c.natAbs (p ^ m)).factorization p := rfl

/-- For prime `p`, `p ^ padicDelta p m c = gcd(|c|, p ^ m)`. -/
theorem pow_padicDelta_eq_gcd {p : ℕ} (hp : p.Prime) (m : ℕ) (c : ℤ) :
    p ^ padicDelta p m c = Nat.gcd c.natAbs (p ^ m) := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right c.natAbs (p ^ m))
  rw [padicDelta_def, hk, hp.factorization_pow, Finsupp.single_eq_same]

/-- `padicDelta p m c` never exceeds the truncation bound `m`. -/
theorem padicDelta_le (p m : ℕ) (c : ℤ) : padicDelta p m c ≤ m := by
  by_cases hp : p.Prime
  · exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (pow_padicDelta_eq_gcd hp m c ▸ Nat.gcd_dvd_right c.natAbs (p ^ m))
  · rw [padicDelta_def, Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le m

/-- Piecewise characterization of `padicDelta p m c` for prime `p`: equals `m` if `p ^ m ∣ c`, and
`c.natAbs.factorization p` otherwise. -/
theorem padicDelta_eq_ite {p : ℕ} (hp : p.Prime) (m : ℕ) (c : ℤ) :
    padicDelta p m c = if ((p ^ m : ℕ) : ℤ) ∣ c then m else c.natAbs.factorization p := by
  by_cases hdvd : ((p ^ m : ℕ) : ℤ) ∣ c
  · rw [ite_eq_left hdvd, padicDelta_def, Nat.gcd_eq_right (Int.ofNat_dvd_left.mp hdvd),
      hp.factorization_pow, Finsupp.single_eq_same]
  · rw [ite_eq_right hdvd]
    have hc0 : c.natAbs ≠ 0 := fun h0 ↦ hdvd (Int.natAbs_eq_zero.mp h0 ▸ dvd_zero _)
    have hlt : c.natAbs.factorization p < m := by
      by_contra hge
      exact hdvd <| Int.ofNat_dvd_left.mpr <|
        (hp.pow_dvd_iff_le_factorization hc0).mpr (not_lt.mp hge)
    rw [padicDelta_def, Nat.factorization_gcd hc0 (pow_ne_zero m hp.ne_zero),
      Finsupp.inf_apply, hp.factorization_pow, Finsupp.single_eq_same]
    exact min_eq_left hlt.le

/-- `padicDelta p m` depends only on the residue class of `c` modulo `p ^ m`. -/
theorem padicDelta_emod (p m : ℕ) (c : ℤ) :
    padicDelta p m (c % ((p ^ m : ℕ) : ℤ)) = padicDelta p m c := by
  have hgcd : Nat.gcd (c % ((p ^ m : ℕ) : ℤ)).natAbs (p ^ m) = Nat.gcd c.natAbs (p ^ m) :=
    Int.gcd_emod c ((p ^ m : ℕ) : ℤ)
  rw [padicDelta_def, padicDelta_def, hgcd]

/-- Truncated `p`-adic valuation on `ZMod (p ^ m)`. -/
def zmodPadicDelta (p m : ℕ) (x : ZMod (p ^ m)) : ℕ := padicDelta p m (x.val : ℤ)
theorem zmodPadicDelta_def (p m : ℕ) (x : ZMod (p ^ m)) :
    zmodPadicDelta p m x = padicDelta p m (x.val : ℤ) := rfl
@[simp] theorem zmodPadicDelta_intCast (p m : ℕ) (c : ℤ) :
    zmodPadicDelta p m (c : ZMod (p ^ m)) = padicDelta p m c := by
  rcases Nat.eq_zero_or_pos (p ^ m) with h0 | hpos
  · have hp0 : p = 0 := (pow_eq_zero_iff'.mp h0).1
    subst hp0; simp [zmodPadicDelta_def, padicDelta_def]
  · let _ : NeZero (p ^ m) := ⟨hpos.ne'⟩
    have hval : (((c : ZMod (p ^ m)).val : ℕ) : ℤ) = c % ((p ^ m : ℕ) : ℤ) :=
      (ZMod.cast_eq_val (c : ZMod (p ^ m))).symm.trans (ZMod.coe_intCast c)
    rw [zmodPadicDelta_def, hval, padicDelta_emod]
/-- `zmodPadicDelta p m x` is at most `m`. -/
theorem zmodPadicDelta_le (p m : ℕ) (x : ZMod (p ^ m)) : zmodPadicDelta p m x ≤ m :=
  padicDelta_le p m (x.val : ℤ)
/-- For prime `p`, `p ^ zmodPadicDelta p m x = gcd(x.val, p ^ m)`. -/
theorem pow_zmodPadicDelta_eq_gcd {p : ℕ} (hp : p.Prime) (m : ℕ) (x : ZMod (p ^ m)) :
    p ^ zmodPadicDelta p m x = Nat.gcd x.val (p ^ m) := by
  simpa [zmodPadicDelta_def] using pow_padicDelta_eq_gcd hp m (x.val : ℤ)

/-- Piecewise-linear valuation parameter `η_k(β, δ)` on `0 ≤ k ≤ n`: equals `0` at `k = 0` (and
outside `1 ≤ k ≤ n`), and for `1 ≤ k ≤ n` equals the minimum over `i : Fin n` of
`β (k - 1) - β i + δ i` for `i < k - 1` and `δ i` for `k - 1 ≤ i`. -/
def etaVal {n : ℕ} (β δ : Fin n → ℕ) (k : ℕ) : ℕ :=
  if hk : 1 ≤ k ∧ k ≤ n then
    Finset.univ.inf' ⟨⟨k - 1, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
      if i.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i + δ i else δ i
  else 0
theorem etaVal_def {n : ℕ} (β δ : Fin n → ℕ) (k : ℕ) :
    etaVal β δ k = if hk : 1 ≤ k ∧ k ≤ n then
      Finset.univ.inf' ⟨⟨k - 1, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
        if i.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i + δ i else δ i
      else 0 := rfl
@[simp] theorem etaVal_zero {n : ℕ} (β δ : Fin n → ℕ) : etaVal β δ 0 = 0 := by simp [etaVal_def]
theorem etaVal_of_mem_Icc {n : ℕ} (β δ : Fin n → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    etaVal β δ k = Finset.univ.inf' ⟨⟨k - 1, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
      if i.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i + δ i else δ i := by
  rw [etaVal_def, dite_eq_left ⟨hk1, hkn⟩]
/-- Every term defining `etaVal β δ k` (`1 ≤ k ≤ n`) bounds `etaVal β δ k` from above. -/
theorem etaVal_le_term {n : ℕ} (β δ : Fin n → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) :
    etaVal β δ k ≤ if i.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i + δ i else δ i := by
  rw [etaVal_of_mem_Icc β δ hk1 hkn]; exact Finset.inf'_le _ (Finset.mem_univ i)
/-- If `∀ i, δ i ≤ β i`, then `etaVal β δ k ≤ β ⟨k - 1, _⟩` for `1 ≤ k ≤ n`. -/
theorem etaVal_le_beta {n : ℕ} {β δ : Fin n → ℕ} (hδ : ∀ i, δ i ≤ β i) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : etaVal β δ k ≤ β ⟨k - 1, by omega⟩ := by
  have h := etaVal_le_term β δ hk1 hkn ⟨k - 1, by omega⟩
  rw [ite_eq_right (lt_irrefl _)] at h; exact h.trans (hδ _)

/-- Monotonicity `η₀ ≤ η₁ ≤ ⋯ ≤ η_n` of `ZLattice.etaVal` when `β` is monotone nondecreasing. -/
theorem etaVal_mono {n : ℕ} {β : Fin n → ℕ} (hβ : Monotone β) (δ : Fin n → ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) : etaVal β δ k₁ ≤ etaVal β δ k₂ := by
  have step : ∀ {m : ℕ}, m + 1 ≤ n → etaVal β δ m ≤ etaVal β δ (m + 1) := fun {m} hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · rw [etaVal_of_mem_Icc β δ hm_pos (by omega), etaVal_of_mem_Icc β δ (by omega) hm]
      refine Finset.le_inf' _ _ fun i _ ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
      change (if i.1 < m - 1 then β ⟨m - 1, by omega⟩ - β i + δ i else δ i) ≤
        if i.1 < m then β ⟨m, hm⟩ - β i + δ i else δ i
      by_cases hlt1 : i.1 < m - 1
      · rw [ite_eq_left hlt1, ite_eq_left (by omega : i.1 < m)]
        have hle : β ⟨m - 1, by omega⟩ ≤ β ⟨m, hm⟩ :=
          hβ (show (⟨m - 1, by omega⟩ : Fin n) ≤ ⟨m, hm⟩ from by simp [Fin.le_def])
        exact Nat.add_le_add_right (Nat.sub_le_sub_right hle (β i)) (δ i)
      · rw [ite_eq_right hlt1]; by_cases hlt2 : i.1 < m
        · rw [ite_eq_left hlt2]; exact Nat.le_add_left _ _
        · rw [ite_eq_right hlt2]
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (step hk₂)

end Valuations
end ZLattice

/-! ## Minor Determinant GCDs of $M^\star$ and Quotient Invariant-Factor Consequences -/

namespace Matrix
open _root_.Matrix
section MinorGcdAugDiag

private lemma strictMono_fin_id_le {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (i : Fin m) :
    i.1 ≤ (f i).1 := by
  suffices ∀ (t : ℕ) (ht : t < m), t ≤ (f ⟨t, ht⟩).1 from this i.1 i.isLt
  intro t; induction t with
  | zero => intro _; exact Nat.zero_le _
  | succ t ih =>
    intro ht; have h1 := ih (Nat.lt_of_succ_lt ht)
    have h2 : (f ⟨t, Nat.lt_of_succ_lt ht⟩).1 < (f ⟨t + 1, ht⟩).1 :=
      hf (show (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin m) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
    omega
private lemma sum_prefix_le_sum_finset_of_monotone {n : ℕ} {β : Fin n → ℕ} (hβ : Monotone β)
    (T : Finset (Fin n)) {m : ℕ} (hcard : T.card = m) (hm : m ≤ n) :
    (∑ i : Fin m, β (Fin.castLE hm i)) ≤ ∑ x ∈ T, β x := by
  let e := T.orderEmbOfFin hcard
  have hsum : ∑ x ∈ T, β x = ∑ i : Fin m, β (e i) := (Finset.sum_coe_sort T β).symm.trans
    (Equiv.sum_comp (T.orderIsoOfFin hcard).toEquiv (fun x : T ↦ β x.1)).symm
  rw [hsum]; exact Finset.sum_le_sum fun i _ ↦ hβ (strictMono_fin_id_le e.strictMono i)
private lemma natAbs_det_submatrix_diagonal {n m : ℕ} (d : Fin n → ℕ) (f g : Fin m ↪ Fin n) :
    ((Matrix.diagonal fun j : Fin n ↦ (d j : ℤ)).submatrix f g).det.natAbs =
      if Finset.univ.image f = Finset.univ.image g then ∏ x ∈ Finset.univ.image f, d x else 0 := by
  set D := Matrix.diagonal fun j : Fin n ↦ (d j : ℤ)
  by_cases heq : Finset.univ.image f = Finset.univ.image g
  · rw [ite_eq_left heq]
    have hsurj : ∀ a : Fin m, ∃ b : Fin m, g b = f a := fun a ↦ by
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
      exact ⟨b, hb⟩
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective (fun a ↦ (hsurj a).choose) <|
      Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦ f.injective
        (((hsurj a₁).choose_spec).symm.trans ((congrArg g h).trans (hsurj a₂).choose_spec))
    have hσ : ∀ a : Fin m, g (σ a) = f a := fun a ↦ (hsurj a).choose_spec
    have hsub : D.submatrix f g = (Matrix.diagonal fun a : Fin m ↦ (d (g a) : ℤ)).submatrix σ id :=
      Matrix.ext fun a b ↦ by
        change D (f a) (g b) = Matrix.diagonal (fun c : Fin m ↦ (d (g c) : ℤ)) (σ a) b
        rw [← hσ a]; by_cases hab : σ a = b
        · subst hab; simp [D]
        · rw [Matrix.diagonal_apply_ne _ hab]; exact Matrix.diagonal_apply_ne _ (g.injective.ne hab)
    have hprod_abs : (∏ a : Fin m, (d (g a) : ℤ)).natAbs = ∏ a : Fin m, d (g a) := by norm_cast
    rw [hsub, Matrix.det_permute, Matrix.det_diagonal, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
      simp [h1, hprod_abs, heq, Finset.prod_image (fun _ _ _ _ h ↦ g.injective h)]
  · rw [ite_eq_right heq]
    have hnot : ¬ Finset.univ.image f ⊆ Finset.univ.image g := fun hsub ↦ heq <|
      Finset.eq_of_subset_of_card_le hsub <| by
        rw [Finset.card_image_of_injective _ f.injective,
          Finset.card_image_of_injective _ g.injective]
    obtain ⟨_, hxf, hxg⟩ := Finset.not_subset.mp hnot
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hxf
    have hrow : ∀ b : Fin m, (D.submatrix f g) a₀ b = 0 := fun b ↦ by
      have hne : f a₀ ≠ g b := fun h ↦ hxg (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ b))
      simp [D, Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne]
    rw [Matrix.det_eq_zero_of_row_eq_zero a₀ hrow, Int.natAbs_zero]
private lemma augDiagMatrix_caseA_minor {n k : ℕ} (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ)
    (S : Finset (Fin n)) (hS : S.card = k) :
    (Matrix.minorGcdAt (augDiagMatrix p β c)) k ∣ p ^ (∑ x ∈ S, β x) := by
  let eS := S.orderIsoOfFin hS
  let f' : Fin k ↪ Fin n := ⟨fun a ↦ (eS a).1, fun a₁ a₂ h ↦ eS.injective (Subtype.ext h)⟩
  let f : Fin k ↪ Fin (n + 1) := f'.trans (Fin.succEmb n)
  have hsub : (augDiagMatrix p β c).submatrix f f' =
      (Matrix.diagonal fun j : Fin n ↦ ((p ^ β j : ℕ) : ℤ)).submatrix f' f' := by
    ext a b; simp [f, Matrix.submatrix_apply, Matrix.diagonal_apply]
  have himg : Finset.univ.image f' = S := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f']
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (eS a).2,
      fun hx ↦ ⟨eS.symm ⟨x, hx⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hdvd := Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix (augDiagMatrix p β c)) f f')
  rwa [hsub, natAbs_det_submatrix_diagonal, ite_eq_left rfl, himg, Finset.prod_pow_eq_pow_sum]
    at hdvd
private lemma augDiagMatrix_caseB_minor {n m : ℕ} (p : ℕ) (β : Fin n → ℕ) (c : Fin n → ℤ)
    (T : Finset (Fin n)) (hT : T.card = m) (j₀ : Fin n) (hj₀ : j₀ ∉ T) :
    (Matrix.minorGcdAt (augDiagMatrix p β c)) (m + 1) ∣ (c j₀).natAbs * p ^ (∑ x ∈ T, β x) := by
  let eT := T.orderIsoOfFin hT
  let tEmb : Fin m ↪ Fin n := ⟨fun i ↦ (eT i).1, fun i₁ i₂ h ↦ eT.injective (Subtype.ext h)⟩
  let f : Fin (m + 1) → Fin (n + 1) := Fin.cons 0 fun i ↦ (tEmb i).succ
  let g : Fin (m + 1) → Fin n := Fin.cons j₀ tEmb
  set A := (augDiagMatrix p β c).submatrix f g
  have hcol0 : ∀ i : Fin m, A i.succ 0 = 0 := fun i ↦ by
    have hne : tEmb i ≠ j₀ := fun h ↦ hj₀ (h ▸ (eT i).2); simp [A, f, g, hne]
  have hsub : (Matrix.tailBlock A) =
      (Matrix.diagonal fun j : Fin n ↦ ((p ^ β j : ℕ) : ℤ)).submatrix tEmb tEmb := by
    ext i j; simp [A, f, g, Matrix.submatrix_apply, Matrix.diagonal_apply]
  have himg : Finset.univ.image tEmb = T := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, tEmb]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eT i).2,
      fun hx ↦ ⟨eT.symm ⟨x, hx⟩, congrArg Subtype.val (eT.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hdet : A.det = c j₀ * (Matrix.tailBlock A).det := det_of_col_zero hcol0
  have hdvd := Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix (augDiagMatrix p β c)) f g)
  rwa [hdet, Int.natAbs_mul, hsub, natAbs_det_submatrix_diagonal, ite_eq_left rfl, himg,
    Finset.prod_pow_eq_pow_sum] at hdvd

/-- Exact evaluation of `D_k(M^\star)` (`1 ≤ k ≤ n`) for prime `p` and monotone `β`:
`(augDiagMatrix p β c).minorGcdAt k = p ^ (∑_{i < k - 1} β_i + η_k(β, δ))`, where
`δ_i = padicDelta p (β i) (c i)`. -/
theorem minorGcdAt_augDiagMatrix {n p : ℕ} (hp : p.Prime) {β : Fin n → ℕ} (hβ : Monotone β)
    (c : Fin n → ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Matrix.minorGcdAt (augDiagMatrix p β c)) k =
      p ^ ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
        ZLattice.etaVal β (fun i ↦ ZLattice.padicDelta p (β i) (c i)) k) := by
  classical
  set δ : Fin n → ℕ := fun i ↦ ZLattice.padicDelta p (β i) (c i)
  set B : ℕ := ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)
  set η : ℕ := ZLattice.etaVal β δ k
  have hδ_le : ∀ i, δ i ≤ β i := fun i ↦ ZLattice.padicDelta_le p (β i) (c i)
  have hδ_dvd : ∀ i, p ^ δ i ∣ (c i).natAbs := fun i ↦
    ZLattice.pow_padicDelta_eq_gcd hp (β i) (c i) ▸ Nat.gcd_dvd_left (c i).natAbs (p ^ β i)
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' ⟨⟨k - 1, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ if i.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i + δ i else δ i)
    have hη_eq : η = if i₀.1 < k - 1 then β ⟨k - 1, by omega⟩ - β i₀ + δ i₀ else δ i₀ :=
      (ZLattice.etaVal_of_mem_Icc β δ hk1 hkn).trans hi₀_eq
    by_cases hlt : i₀.1 < k - 1
    · rw [ite_eq_left hlt] at hη_eq
      let S₀ : Finset (Fin n) := Finset.univ.image (Fin.castLE hkn)
      have hS₀_card : S₀.card = k := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]
      have hi₀_mem : i₀ ∈ S₀ := Finset.mem_image.mpr ⟨⟨i₀.1, by omega⟩, Finset.mem_univ _, rfl⟩
      let T₀ : Finset (Fin n) := S₀.erase i₀
      have hT₀_card : T₀.card = k - 1 := by rw [Finset.card_erase_of_mem hi₀_mem, hS₀_card]
      have hsum_S₀ : ∑ x ∈ S₀, β x = B + β ⟨k - 1, by omega⟩ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
        rw [Fin.sum_univ_castSucc]; rfl
      have hβ_le : β i₀ ≤ β ⟨k - 1, by omega⟩ :=
        hβ (show i₀ ≤ ⟨k - 1, by omega⟩ from by simp [Fin.le_def]; omega)
      have hsum_T₀ : ∑ x ∈ T₀, β x = B + (β ⟨k - 1, by omega⟩ - β i₀) := by
        have hins : ∑ x ∈ T₀, β x + β i₀ = B + β ⟨k - 1, by omega⟩ := by
          rw [add_comm, Finset.add_sum_erase S₀ β hi₀_mem, hsum_S₀]
        omega
      have hdA : (Matrix.minorGcdAt (augDiagMatrix p β c)) k ∣ p ^ β i₀ * p ^ (∑ x ∈ T₀, β x) := by
        have h1 := augDiagMatrix_caseA_minor p β c (insert i₀ T₀)
          (by rw [Finset.insert_erase hi₀_mem, hS₀_card])
        rwa [Finset.sum_insert (Finset.notMem_erase i₀ S₀), pow_add] at h1
      have hdB : (Matrix.minorGcdAt (augDiagMatrix p β c)) k ∣ (c i₀).natAbs * p ^ (∑ x ∈ T₀,
        β x) := by
        simpa [Nat.sub_add_cancel hk1] using
          augDiagMatrix_caseB_minor p β c T₀ hT₀_card i₀ (Finset.notMem_erase i₀ S₀)
      have hgcd := Nat.dvd_gcd hdB hdA
      rw [Nat.gcd_mul_right, ← ZLattice.pow_padicDelta_eq_gcd hp (β i₀) (c i₀), ← pow_add,
        add_comm (δ i₀), hsum_T₀] at hgcd
      rwa [show B + (β ⟨k - 1, by omega⟩ - β i₀) + δ i₀ = B + η by omega] at hgcd
    · rw [ite_eq_right hlt] at hη_eq
      let T₀ : Finset (Fin n) :=
        Finset.univ.image (Fin.castLE (Nat.sub_le_of_le_add (by omega) : k - 1 ≤ n))
      have hT₀_card : T₀.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
      have hi₀_notMem : i₀ ∉ T₀ := fun hmem ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem; exact hlt (hj ▸ j.isLt)
      have hsum_T₀ : ∑ x ∈ T₀, β x = B :=
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      have hdA : (Matrix.minorGcdAt (augDiagMatrix p β c)) k ∣ p ^ β i₀ * p ^ B := by
        have h1 := augDiagMatrix_caseA_minor p β c (insert i₀ T₀)
          (by rw [Finset.card_insert_of_notMem hi₀_notMem, hT₀_card, Nat.sub_add_cancel hk1])
        rwa [Finset.sum_insert hi₀_notMem, hsum_T₀, pow_add] at h1
      have hdB : (Matrix.minorGcdAt (augDiagMatrix p β c)) k ∣ (c i₀).natAbs * p ^ B := by
        simpa [Nat.sub_add_cancel hk1, hsum_T₀] using
          augDiagMatrix_caseB_minor p β c T₀ hT₀_card i₀ hi₀_notMem
      have hgcd := Nat.dvd_gcd hdB hdA
      rw [Nat.gcd_mul_right, ← ZLattice.pow_padicDelta_eq_gcd hp (β i₀) (c i₀), ← pow_add] at hgcd
      rwa [show ZLattice.padicDelta p (β i₀) (c i₀) + B = B + η by change δ i₀ + B = _; omega]
        at hgcd
  · rw [dvd_minorGcdAt_iff]; intro f g; by_cases hf0 : ∃ a₀ : Fin k, f a₀ = 0
    · obtain ⟨a₀, ha₀⟩ := hf0
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
      have hf_ne : ∀ i : Fin m, f (a₀.succAbove i) ≠ 0 :=
        fun i h ↦ a₀.succAbove_ne i (f.injective (h.trans ha₀.symm))
      let f' : Fin m ↪ Fin n := ⟨fun i ↦ (f (a₀.succAbove i)).pred (hf_ne i), fun i₁ i₂ h ↦
        a₀.succAbove_right_injective (f.injective (by simpa using congrArg Fin.succ h))⟩
      let T : Finset (Fin n) := univ.image f'; let S : Finset (Fin n) := univ.image g
      have hT_card : T.card = m := by rw [card_image_of_injective _ f'.injective, card_fin]
      have hS_card : S.card = m + 1 := by rw [card_image_of_injective _ g.injective, card_fin]
      by_cases hsub_TS : T ⊆ S
      · have hdiff_card : (S \ T).card = 1 := by
          rw [card_sdiff_of_subset hsub_TS, hS_card, hT_card, Nat.add_sub_cancel_left]
        obtain ⟨j₀, hj₀_eq⟩ := card_eq_one.mp hdiff_card
        have hj₀_mem : j₀ ∈ S \ T := hj₀_eq ▸ mem_singleton_self j₀
        obtain ⟨b₀, _, hb₀⟩ := mem_image.mp (mem_sdiff.mp hj₀_mem).1
        have hj₀_notT : j₀ ∉ T := (mem_sdiff.mp hj₀_mem).2
        have hcol_b₀ : ∀ a : Fin (m + 1), a ≠ a₀ → augDiagMatrix p β c (f a) (g b₀) = 0 :=
          fun a hne ↦ by
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          have hfi : f (a₀.succAbove i) = (f' i).succ := (Fin.succ_pred _ (hf_ne i)).symm
          have hne_j : f' i ≠ g b₀ := fun h ↦
            hj₀_notT (hb₀ ▸ h ▸ Finset.mem_image_of_mem f' (Finset.mem_univ i))
          simp [hfi, hne_j]
        let g' : Fin m ↪ Fin n := (Fin.succAboveEmb b₀).trans g
        have himg_g' : Finset.univ.image g' = T := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            have hx_ne : g (b₀.succAbove i) ≠ j₀ := fun h ↦
              b₀.succAbove_ne i (g.injective (h.trans hb₀.symm))
            by_contra hxT
            exact hx_ne (Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_sdiff.mpr
              ⟨Finset.mem_image_of_mem g (Finset.mem_univ _), hxT⟩))
          · rw [hT_card, Finset.card_image_of_injective _ g'.injective, Finset.card_fin]
        have hsub_mat : ((augDiagMatrix p β c).submatrix f g).submatrix a₀.succAbove b₀.succAbove =
            (Matrix.diagonal fun j : Fin n ↦ ((p ^ β j : ℕ) : ℤ)).submatrix f' g' := by
          ext i j; have hfi : f (a₀.succAbove i) = (f' i).succ := (Fin.succ_pred _ (hf_ne i)).symm
          simp [Matrix.submatrix_apply, hfi, g', Matrix.diagonal_apply]
        have hdet_eq : ((augDiagMatrix p β c).submatrix f g).det = (-1 : ℤ) ^ (a₀.1 + b₀.1) * c j₀ *
            ((Matrix.diagonal fun j : Fin n ↦ ((p ^ β j : ℕ) : ℤ)).submatrix f' g').det := by
          rw [Matrix.det_succ_column ((augDiagMatrix p β c).submatrix f g) b₀,
            Finset.sum_eq_single a₀ (fun a _ hne ↦ by simp [Matrix.submatrix_apply, hcol_b₀ a hne])
              (fun h ↦ absurd (Finset.mem_univ a₀) h), hsub_mat]
          simp [Matrix.submatrix_apply, ha₀, hb₀]
        have habs_eq : ((augDiagMatrix p β c).submatrix f g).det.natAbs =
            (c j₀).natAbs * p ^ (∑ x ∈ T, β x) := by
          rw [hdet_eq, Int.natAbs_mul, Int.natAbs_mul, natAbs_det_submatrix_diagonal,
            ite_eq_left himg_g'.symm, show Finset.univ.image f' = T from rfl,
            Finset.prod_pow_eq_pow_sum]; simp
        rw [habs_eq]
        have hexp_le : B + η ≤ δ j₀ + ∑ x ∈ T, β x := by
          have h1 : η ≤ if j₀.1 < m then β ⟨m, hkn⟩ - β j₀ + δ j₀ else δ j₀ :=
            ZLattice.etaVal_le_term β δ hk1 hkn j₀
          by_cases hlt_j₀ : j₀.1 < m
          · rw [ite_eq_left hlt_j₀] at h1
            have hins_card : (insert j₀ T).card = m + 1 := by
              rw [Finset.card_insert_of_notMem hj₀_notT, hT_card]
            have h2 := sum_prefix_le_sum_finset_of_monotone hβ (insert j₀ T) hins_card hkn
            rw [Fin.sum_univ_castSucc, Finset.sum_insert hj₀_notT] at h2
            change B + β ⟨m, hkn⟩ ≤ β j₀ + ∑ x ∈ T, β x at h2
            have hβ_le : β j₀ ≤ β ⟨m, hkn⟩ := hβ (by simp [Fin.le_def]; omega)
            omega
          · rw [ite_eq_right hlt_j₀] at h1
            have h2 := sum_prefix_le_sum_finset_of_monotone hβ T hT_card (by omega)
            change B ≤ ∑ x ∈ T, β x at h2; omega
        exact dvd_trans (Nat.pow_dvd_pow p hexp_le)
          (by rw [pow_add]; exact Nat.mul_dvd_mul (hδ_dvd j₀) dvd_rfl)
      · obtain ⟨_, hxT, hxS⟩ := not_subset.mp hsub_TS; obtain ⟨i₀, _, rfl⟩ := mem_image.mp hxT
        have hrow0 : ∀ b : Fin (m + 1),
            ((augDiagMatrix p β c).submatrix f g) (a₀.succAbove i₀) b = 0 := fun b ↦ by
          have hfi : f (a₀.succAbove i₀) = (f' i₀).succ := (Fin.succ_pred _ (hf_ne i₀)).symm
          have hne : f' i₀ ≠ g b := fun h ↦ hxS (h ▸ mem_image_of_mem g (mem_univ b))
          simp [Matrix.submatrix_apply, hfi, hne]
        rw [Matrix.det_eq_zero_of_row_eq_zero (a₀.succAbove i₀) hrow0, Int.natAbs_zero]
        exact dvd_zero _
    · push Not at hf0
      let f' : Fin k ↪ Fin n := ⟨fun a ↦ (f a).pred (hf0 a), fun a₁ a₂ h ↦
        f.injective (by simpa using congrArg Fin.succ h)⟩
      have hsub : (augDiagMatrix p β c).submatrix f g =
          (Matrix.diagonal fun j : Fin n ↦ ((p ^ β j : ℕ) : ℤ)).submatrix f' g := by
        ext a b; have hfa : f a = (f' a).succ := (Fin.succ_pred _ (hf0 a)).symm
        simp [Matrix.submatrix_apply, hfa, Matrix.diagonal_apply]
      rw [hsub, natAbs_det_submatrix_diagonal]
      by_cases himg : Finset.univ.image f' = Finset.univ.image g
      · rw [ite_eq_left himg, Finset.prod_pow_eq_pow_sum]
        have hcard : (Finset.univ.image f').card = k := by
          rw [Finset.card_image_of_injective _ f'.injective, Finset.card_fin]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
        have hsum_ge := sum_prefix_le_sum_finset_of_monotone hβ (Finset.univ.image f') hcard hkn
        rw [Fin.sum_univ_castSucc] at hsum_ge
        change B + β ⟨m, hkn⟩ ≤ ∑ x ∈ Finset.univ.image f', β x at hsum_ge
        have hη_le : η ≤ β ⟨m, hkn⟩ := ZLattice.etaVal_le_beta hδ_le hk1 hkn
        exact Nat.pow_dvd_pow p (by omega)
      · rw [ite_eq_right himg]; exact dvd_zero _

private lemma minorGcdAt_eq_of_quotientAddEquiv {n : ℕ} {L₁ L₂ : Submodule ℤ (Fin n → ℤ)}
    [L₁.toAddSubgroup.FiniteIndex] [L₂.toAddSubgroup.FiniteIndex]
    (e : ((Fin n → ℤ) ⧸ L₁) ≃+ ((Fin n → ℤ) ⧸ L₂)) (k : ℕ) :
    (Matrix.minorGcdAt (rowHNF L₁)) k = (Matrix.minorGcdAt (rowHNF L₂)) k := by
  by_cases hkn : k ≤ n
  · let Λ₀ : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
    have hdim : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    let b₀ : Module.Basis (Fin n) ℤ Λ₀ := (ZLattice.canonicalBasis Λ₀).reindex (finCongr hdim)
    let S₁ := (ZLattice.Sublattice.equivOfBasis b₀ AddSubgroup.index_pos).symm ⟨L₁, rfl⟩
    let S₂ := (ZLattice.Sublattice.equivOfBasis b₀ AddSubgroup.index_pos).symm ⟨L₂, rfl⟩
    have hmap₁ : (S₁.1.toSubmodule.comap Λ₀.subtype).map (b₀.equivFun : Λ₀ →ₗ[ℤ] (Fin n → ℤ)) =
        L₁ := congrArg Subtype.val
      ((ZLattice.Sublattice.equivOfBasis b₀ AddSubgroup.index_pos).apply_symm_apply ⟨L₁, rfl⟩)
    have hmap₂ : (S₂.1.toSubmodule.comap Λ₀.subtype).map (b₀.equivFun : Λ₀ →ₗ[ℤ] (Fin n → ℤ)) =
        L₂ := congrArg Subtype.val
      ((ZLattice.Sublattice.equivOfBasis b₀ AddSubgroup.index_pos).apply_symm_apply ⟨L₂, rfl⟩)
    have eΛ : (Λ₀ ⧸ S₁.1.toSubmodule.comap Λ₀.subtype) ≃+
        (Λ₀ ⧸ S₂.1.toSubmodule.comap Λ₀.subtype) :=
      (Submodule.Quotient.equiv _ L₁ b₀.equivFun hmap₁).toAddEquiv.trans
        (e.trans (Submodule.Quotient.equiv _ L₂ b₀.equivFun hmap₂).symm.toAddEquiv)
    have hinv_eq : S₁.1.invariantFactor = S₂.1.invariantFactor :=
      ZLattice.Sublattice.unimodularEquiv_iff_invariantFactor_eq.mp
        (ZLattice.Sublattice.unimodularEquiv_iff_nonempty_quotientAddEquiv.mpr ⟨eΛ⟩)
    have hK : ∀ i : Fin
      n, (Matrix.invariantFactor (rowHNF L₁)) i = (Matrix.invariantFactor (rowHNF L₂)) i :=
      fun i ↦ (S₁.1.invariantFactor_eq_of_rowLattice_eq b₀ hdim.symm
          ((rowLattice_rowHNF L₁).trans hmap₁.symm) i).trans
        ((congrFun hinv_eq (Fin.cast hdim.symm i)).trans
          (S₂.1.invariantFactor_eq_of_rowLattice_eq b₀ hdim.symm
            ((rowLattice_rowHNF L₂).trans hmap₂.symm) i).symm)
    rw [← prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero (isRowHNF_rowHNF L₁)) hkn,
      ← prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero (isRowHNF_rowHNF L₂)) hkn]
    exact Finset.prod_congr rfl fun j _ ↦ hK (Fin.castLE hkn j)
  · rw [minorGcdAt_of_right_lt _ (not_le.mp hkn), minorGcdAt_of_right_lt _ (not_le.mp hkn)]
private noncomputable def zmodPiDiagQuotientEquiv {n : ℕ} (d : Fin n → ℕ) :
    ((Fin n → ℤ) ⧸ (Matrix.rowLattice (Matrix.diagonal fun i : Fin n ↦ (d i : ℤ)))) ≃+
      (∀ i : Fin n, ZMod (d i)) := by
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i : Fin n ↦ (d i : ℤ)
  let φ : (Fin n → ℤ) →+ (∀ i : Fin n, ZMod (d i)) :=
    { toFun := fun v i ↦ (v i : ZMod (d i)), map_zero' := by ext i; simp,
      map_add' := fun u v ↦ by ext i; simp }
  have hsurj : Function.Surjective φ := fun f ↦ ⟨fun i ↦ (ZMod.intCast_surjective (f i)).choose,
    funext fun i ↦ (ZMod.intCast_surjective (f i)).choose_spec⟩
  have hker : φ.ker = (Matrix.rowLattice D).toAddSubgroup := by
    ext v; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    change (fun i : Fin n ↦ (v i : ZMod (d i))) = 0 ↔ v ∈ (Matrix.rowLattice D)
    rw [funext_iff, mem_rowLattice_iff]
    simp only [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, D]
    refine ⟨fun hv ↦ ⟨fun i ↦ v i / (d i : ℤ), funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ i ↦ ?_⟩
    · rw [vecMul_diagonal, Int.ediv_mul_cancel (hv i)]
    · rw [← congrFun hc i, vecMul_diagonal]; exact dvd_mul_left _ _
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
private lemma mem_sup_span_singleton_iff_quotient {A : Type*} [AddCommGroup A]
    (L : Submodule ℤ A) (w x : A) :
    x ∈ L ⊔ Submodule.span ℤ {w} ↔
      ∃ z : ℤ, (Submodule.Quotient.mk x : A ⧸ L) = z • Submodule.Quotient.mk w := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp ht
    exact ⟨z, (Submodule.Quotient.eq L).mpr (by rw [show u + z • w - z • w = u by abel]; exact hu)⟩
  · rw [show x = (x - z • w) + z • w by abel]
    exact Submodule.add_mem_sup ((Submodule.Quotient.eq L).mp hz)
      (Submodule.smul_mem (Submodule.span ℤ {w}) z (Submodule.subset_span rfl))
private lemma minorGcdAt_sup_span_eq_prime_pow_etaVal {n p : ℕ} (hp : p.Prime)
    {L : Submodule ℤ (Fin n → ℤ)} {β : Fin n → ℕ} (hβ : Monotone β)
    (v : Fin n → ℤ) [(L ⊔ Submodule.span ℤ {v}).toAddSubgroup.FiniteIndex]
    (κ : ((Fin n → ℤ) ⧸ L) ≃+ (∀ i : Fin n, ZMod (p ^ β i))) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Matrix.minorGcdAt (rowHNF (L ⊔ Submodule.span ℤ {v}))) k =
      p ^ ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
        ZLattice.etaVal β
          (fun i ↦ ZLattice.zmodPadicDelta p (β i) (κ (Submodule.Quotient.mk v) i)) k) := by
  let c : Fin n → ℤ := fun i ↦ (κ (Submodule.Quotient.mk v) i).val
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i : Fin n ↦ ((p ^ β i : ℕ) : ℤ)
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  let _ : (Matrix.rowLattice D).toAddSubgroup.FiniteIndex :=
    finiteIndex_rowLattice_of_det_ne_zero hD_det
  have hfinD : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice D)) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice D).toAddSubgroup)
  have hM_row : (Matrix.rowLattice (augDiagMatrix p β c)) =
    (Matrix.rowLattice D) ⊔ Submodule.span ℤ {c} :=
    rowLattice_augDiagMatrix p β c
  have hle_M : (Matrix.rowLattice D) ≤ (Matrix.rowLattice (augDiagMatrix p β c)) :=
    hM_row ▸ le_sup_left
  have hfinM : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice (augDiagMatrix p β c))) :=
    Finite.of_surjective (Submodule.factor hle_M) (Submodule.factor_surjective hle_M)
  let _ := @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfinM
  let φ := zmodPiDiagQuotientEquiv (fun i : Fin n ↦ p ^ β i); let ψ := κ.trans φ.symm
  have hψ_v : ψ (Submodule.Quotient.mk v) = Submodule.Quotient.mk c := by
    apply φ.injective; change φ (φ.symm (κ (Submodule.Quotient.mk v))) = fun i ↦ (c i : ZMod _)
    rw [φ.apply_symm_apply]; ext i; let _ : NeZero (p ^ β i) := ⟨pow_ne_zero _ hp.ne_zero⟩
    change κ (Submodule.Quotient.mk v) i = (((κ (Submodule.Quotient.mk v) i).val : ℕ) : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let π := (Submodule.factor hle_M).toAddMonoidHom.comp
    (ψ.toAddMonoidHom.comp (Submodule.mkQ L).toAddMonoidHom)
  have hsurj : Function.Surjective π := (Submodule.factor_surjective hle_M).comp
    (ψ.surjective.comp (Submodule.Quotient.mk_surjective L))
  have hker : π.ker = (L ⊔ Submodule.span ℤ {v}).toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    obtain ⟨y, hy⟩ :=
      Submodule.Quotient.mk_surjective (Matrix.rowLattice D) (ψ (Submodule.Quotient.mk x))
    change Submodule.factor hle_M (ψ (Submodule.Quotient.mk x)) = 0 ↔ _; rw [← hy]
    change (Submodule.Quotient.mk y : (Fin
      n → ℤ) ⧸ (Matrix.rowLattice (augDiagMatrix p β c))) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, hM_row,
      mem_sup_span_singleton_iff_quotient (Matrix.rowLattice D) c y,
      mem_sup_span_singleton_iff_quotient L v x, hy, ← hψ_v]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, ψ.injective (hz.trans (map_zsmul ψ z _).symm)⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, (congrArg ψ hz).trans (map_zsmul ψ z _)⟩⟩
  let eTot := (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj)
  rw [minorGcdAt_eq_of_quotientAddEquiv eTot k,
    minorGcdAt_eq_of_rowLattice_eq (rowLattice_rowHNF (Matrix.rowLattice (augDiagMatrix p β c))) k,
    minorGcdAt_augDiagMatrix hp hβ c hk1 hkn]; rfl

/-- For any `(n + 1) × (n + 1)` integer matrix `H` whose bottom-right block `H' = H.tailBlock` is
nonsingular, any monotone `β : Fin n → ℕ`, and any additive isomorphism
`κ : ((Fin n → ℤ) ⧸ H'.rowLattice) ≃+ ∀ i, ZMod (p ^ β i)` for prime `p`, the minor GCDs of
`H.dropColZero` for `1 ≤ k ≤ n` equal `p ^ (∑_{i < k - 1} β_i + η_k(β, δ))`, where
`δ_i = zmodPadicDelta p (β i) (κ [H.headRowTail] i)`. -/
theorem minorGcdAt_dropColZero_eq_prime_pow_etaVal {n p : ℕ} (hp : p.Prime)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hH' : (Matrix.tailBlock H).det ≠ 0)
    {β : Fin n → ℕ} (hβ : Monotone β)
    (κ : ((Fin n → ℤ) ⧸ (Matrix.rowLattice (Matrix.tailBlock H))) ≃+ (∀ i : Fin n, ZMod (p ^ β i)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Matrix.minorGcdAt (Matrix.dropColZero H)) k =
      p ^ ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
        ZLattice.etaVal β
          (fun i ↦ ZLattice.zmodPadicDelta p (β i) (κ (Submodule.Quotient.mk
            (Matrix.headRowTail H)) i))
          k) := by
  let _ := finiteIndex_rowLattice_of_det_ne_zero hH'
  let Lsup := (Matrix.rowLattice (Matrix.tailBlock H)) ⊔ Submodule.span ℤ {(Matrix.headRowTail H)}
  have hfinL : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice (Matrix.tailBlock H))) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H :=
      (Matrix.rowLattice (Matrix.tailBlock H)).toAddSubgroup)
  have hfinSup : Finite ((Fin n → ℤ) ⧸ Lsup) :=
    Finite.of_surjective (Submodule.factor (le_sup_left : (Matrix.rowLattice
      (Matrix.tailBlock H)) ≤ Lsup))
      (Submodule.factor_surjective _)
  let _ := @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfinSup
  rw [minorGcdAt_eq_of_rowLattice_eq
    ((rowLattice_dropColZero H).trans (rowLattice_rowHNF Lsup).symm) k]
  exact minorGcdAt_sup_span_eq_prime_pow_etaVal hp hβ (Matrix.headRowTail H) κ hk1 hkn

end MinorGcdAugDiag
end Matrix

namespace ZLattice
open _root_.ZLattice
section QuotientEtaVal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Λ' : Submodule ℤ F} [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

/-- Quotient invariant-factor identity (`main.tex` line 384): for a sublattice `S'` of an
`n`-dimensional lattice `Λ'`, a lattice vector `v ∈ Λ'`, partitions `β, γ`, and any additive
isomorphism `κ : (Λ' / S') ≃+ ∀ i : Fin n, ZMod (p ^ β i)`, if `S'.adjoinVec v ∈ 𝒮_γ(p)`, then
`∑_{i < k} γ_i = ∑_{i < k - 1} β_i + η_k(β, δ)` for `1 ≤ k ≤ n`. -/
theorem Sublattice.sum_adjoinVec_exp_eq_sum_add_etaVal {n p r_β r_γ : ℕ} (hp : p.Prime)
    (hdim : Module.finrank ℝ F = n) (S' : Sublattice Λ') (v : Λ')
    (β : PartitionTuple n r_β) (γ : PartitionTuple n r_γ)
    (κ : (Λ' ⧸ S'.toSubmodule.comap Λ'.subtype) ≃+ (∀ i : Fin n, ZMod (p ^ β i)))
    (hγ : (S'.adjoinVec v).invariantFactor = fun i ↦ p ^ γ.castDim hdim.symm i)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∑ i : Fin k, γ (Fin.castLE hkn i)) =
      (∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
        etaVal β (fun i ↦ zmodPadicDelta p (β i) (κ (Submodule.Quotient.mk v) i)) k := by
  let b' : Module.Basis (Fin n) ℤ Λ' := (canonicalBasis Λ').reindex (finCongr hdim)
  let H' := sublatticeEquivHNF b' S'.index ⟨S', rfl⟩
  let K := sublatticeEquivHNF b' (S'.adjoinVec v).index ⟨S'.adjoinVec v, rfl⟩
  have hrow_H' := rowLattice_sublatticeEquivHNF b' S'.index ⟨S', rfl⟩
  have hrow_K := rowLattice_sublatticeEquivHNF b' (S'.adjoinVec v).index ⟨S'.adjoinVec v, rfl⟩
  let eB : (Λ' ⧸ S'.toSubmodule.comap Λ'.subtype) ≃+ ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1)) :=
    (Submodule.Quotient.equiv _ _ b'.equivFun hrow_H'.symm).toAddEquiv
  let κ' : ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1)) ≃+ (∀ i : Fin n, ZMod (p ^ β i)) :=
    eB.symm.trans κ
  have hκ'_mk : κ' (Submodule.Quotient.mk (b'.equivFun v)) = κ (Submodule.Quotient.mk v) :=
    congrArg κ (eB.injective ((AddEquiv.apply_symm_apply eB _).trans rfl))
  let _ : (Matrix.rowLattice H'.1).toAddSubgroup.FiniteIndex :=
    Matrix.finiteIndex_rowLattice_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)
  let Lsup := (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {b'.equivFun v}
  have hsup_eq : Lsup = (Matrix.rowLattice K.1) :=
    (congrArg (· ⊔ Submodule.span ℤ {b'.equivFun v}) hrow_H').trans
      ((Sublattice.map_equivFun_comap_adjoinVec b' S' v).symm.trans hrow_K.symm)
  let _ : Lsup.toAddSubgroup.FiniteIndex :=
    hsup_eq.symm ▸ Matrix.finiteIndex_rowLattice_of_det_ne_zero
      (Matrix.IsRowHNF.det_ne_zero K.isRowHNF)
  have hK_minor : (Matrix.minorGcdAt K.1) k = p ^ (∑ i : Fin k, γ (Fin.castLE hkn i)) := by
    rw [← Matrix.prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero K.isRowHNF) hkn]
    have hc : (∏ i : Fin k, (Matrix.invariantFactor K.1) i) = ∏ i : Fin
      k, p ^ γ (Fin.castLE hkn i) :=
      Finset.prod_congr rfl fun i _ ↦
        ((S'.adjoinVec v).invariantFactor_eq_of_rowLattice_eq b' hdim.symm hrow_K
          (Fin.castLE hkn i)).trans (by rw [congrFun hγ]; simp)
    rw [hc, Finset.prod_pow_eq_pow_sum]
  have hsup_minor := Matrix.minorGcdAt_sup_span_eq_prime_pow_etaVal hp β.monotone
    (b'.equivFun v) κ' hk1 hkn
  have hm_eq : (Matrix.minorGcdAt (Matrix.rowHNF Lsup)) k = (Matrix.minorGcdAt K.1) k :=
    Matrix.minorGcdAt_eq_of_rowLattice_eq ((Matrix.rowLattice_rowHNF Lsup).trans hsup_eq) k
  rw [hm_eq, hK_minor, hκ'_mk] at hsup_minor
  exact Nat.pow_right_injective hp.one_lt (by dsimp only; exact hsup_minor)

end QuotientEtaVal

/-! ## Cutoff $k_0$, Admissibility `(4.3)`, `deltaSet`, and Fiber Count $\tau(\beta, \delta)$ -/

section AdmissibilityAndTau

/-- The valuation cutoff `k₀ = min {1 ≤ k ≤ n | r₁ < η_k(β, δ)}`, taking the sentinel value
`n + 1` when `η_k(β, δ) ≤ r₁` for all `1 ≤ k ≤ n`. -/
def etaCutoff {n : ℕ} (r₁ : ℕ) (β δ : Fin n → ℕ) : ℕ :=
  let S := (Finset.Icc 1 n).filter fun k ↦ r₁ < etaVal β δ k
  if hS : S.Nonempty then S.min' hS else n + 1
theorem etaCutoff_def {n : ℕ} (r₁ : ℕ) (β δ : Fin n → ℕ) :
    etaCutoff r₁ β δ =
      let S := (Finset.Icc 1 n).filter fun k ↦ r₁ < etaVal β δ k
      if hS : S.Nonempty then S.min' hS else n + 1 := rfl
theorem one_le_etaCutoff {n : ℕ} (r₁ : ℕ) (β δ : Fin n → ℕ) : 1 ≤ etaCutoff r₁ β δ := by
  rw [etaCutoff_def]; dsimp only; split_ifs with hS
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).1
  · omega
theorem etaCutoff_le_succ {n : ℕ} (r₁ : ℕ) (β δ : Fin n → ℕ) : etaCutoff r₁ β δ ≤ n + 1 := by
  rw [etaCutoff_def]; dsimp only; split_ifs with hS
  · have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).2; omega
  · exact le_rfl
theorem etaVal_le_of_lt_etaCutoff {n r₁ : ℕ} (β δ : Fin n → ℕ) {k : ℕ}
    (hlt : k < etaCutoff r₁ β δ) (hkn : k ≤ n) : etaVal β δ k ≤ r₁ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · by_contra hgt
    have hmem : k ∈ (Finset.Icc 1 n).filter fun m ↦ r₁ < etaVal β δ m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hkn⟩, not_le.mp hgt⟩
    have hS : ((Finset.Icc 1 n).filter fun m ↦ r₁ < etaVal β δ m).Nonempty := ⟨k, hmem⟩
    rw [etaCutoff_def] at hlt; dsimp only at hlt; rw [dite_eq_left hS] at hlt
    exact hlt.not_ge (Finset.min'_le _ k hmem)
theorem etaVal_pred_etaCutoff_le {n : ℕ} (r₁ : ℕ) (β δ : Fin n → ℕ) :
    etaVal β δ (etaCutoff r₁ β δ - 1) ≤ r₁ := by
  have h1 := one_le_etaCutoff r₁ β δ; have h2 := etaCutoff_le_succ r₁ β δ
  exact etaVal_le_of_lt_etaCutoff β δ (by omega) (by omega)
theorem lt_etaVal_of_etaCutoff_le {n r₁ : ℕ} {β : Fin n → ℕ} (hβ : Monotone β)
    (δ : Fin n → ℕ) {k : ℕ} (hge : etaCutoff r₁ β δ ≤ k) (hkn : k ≤ n) :
    r₁ < etaVal β δ k := by
  have hS : ((Finset.Icc 1 n).filter fun m ↦ r₁ < etaVal β δ m).Nonempty := by
    by_contra hemp
    rw [etaCutoff_def] at hge; dsimp only at hge; rw [dite_eq_right hemp] at hge; omega
  have hlt0 : r₁ < etaVal β δ (((Finset.Icc 1 n).filter fun m ↦ r₁ < etaVal β δ m).min' hS) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  rw [etaCutoff_def] at hge; dsimp only at hge; rw [dite_eq_left hS] at hge
  exact hlt0.trans_le (etaVal_mono hβ δ hge hkn)

/-- Repaired difference admissibility condition `(4.3)` for `α : Fin (n + 1) → ℕ` relative to
`(r₁, β, δ)`, obtained by differencing the prefix-sum equations on lines 389–390 with
`β₀ = η₀ = 0`. -/
def admissibleAlpha {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β δ : Fin n → ℕ) : Prop :=
  ∀ j : Fin (n + 1), α j =
    if j.1 + 1 < etaCutoff r₁ β δ then
      (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + etaVal β δ (j.1 + 1) - etaVal β δ j.1
    else if j.1 + 1 = etaCutoff r₁ β δ then
      (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + r₁ - etaVal β δ j.1
    else if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0
theorem admissibleAlpha_def {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β δ : Fin n → ℕ) :
    admissibleAlpha r₁ α β δ = ∀ j : Fin (n + 1), α j =
      if j.1 + 1 < etaCutoff r₁ β δ then
        (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + etaVal β δ (j.1 + 1) - etaVal β δ j.1
      else if j.1 + 1 = etaCutoff r₁ β δ then
        (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + r₁ - etaVal β δ j.1
      else if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0 := rfl
/-- Decidability of `ZLattice.admissibleAlpha`. -/
instance instDecidableAdmissibleAlpha {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ)
    (β δ : Fin n → ℕ) : Decidable (admissibleAlpha r₁ α β δ) :=
  inferInstanceAs (Decidable (∀ _ : Fin (n + 1), _))

/-- Equivalence between repaired difference admissibility `ZLattice.admissibleAlpha` `(4.3)` and
the prefix-sum system `(4.1)`–`(4.2)` with `∑_{i < k} γ_i = ∑_{i < k - 1} β_i + η_k(β, δ)`. -/
theorem admissibleAlpha_iff_prefix_sum {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ)
    {β : Fin n → ℕ} (hβ : Monotone β) (δ : Fin n → ℕ) :
    admissibleAlpha r₁ α β δ ↔
      (∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        (∑ i : Fin k, α (Fin.castLE (Nat.le_succ_of_le hk) i)) =
          min (r₁ + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
            ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
              etaVal β δ k)) ∧
        (∑ i : Fin (n + 1), α i) = r₁ + ∑ i : Fin n, β i := by
  set k₀ := etaCutoff r₁ β δ
  have hk₀_pos : 1 ≤ k₀ := one_le_etaCutoff r₁ β δ
  have hk₀_le : k₀ ≤ n + 1 := etaCutoff_le_succ r₁ β δ
  let B : ℕ → ℕ := fun m ↦ if hm : m ≤ n then ∑ i : Fin m, β (Fin.castLE hm i) else 0
  have hB_zero : B 0 = 0 := by simp [B]
  have hB_eq : ∀ (m : ℕ) (hm : m ≤ n), B m = ∑ i : Fin m, β (Fin.castLE hm i) :=
    fun _ hm ↦ dite_eq_left hm
  have hB_succ : ∀ (m : ℕ) (hm : m < n), B (m + 1) = B m + β ⟨m, hm⟩ := fun m hm ↦ by
    rw [hB_eq (m + 1) hm, hB_eq m hm.le, Fin.sum_univ_castSucc]; rfl
  let Q : ℕ → ℕ := fun k ↦ if k = 0 then 0 else B (k - 1) + if k < k₀ then etaVal β δ k else r₁
  have hQ_min : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
      Q k = min (r₁ + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
        ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
          etaVal β δ k) := fun k hk hk1 ↦ by
    dsimp only [Q]; rw [ite_eq_right (by omega : k ≠ 0), hB_eq (k - 1) (by omega)]
    by_cases hlt : k < k₀
    · rw [ite_eq_left hlt]; have hle := etaVal_le_of_lt_etaCutoff β δ hlt hk
      exact (min_eq_right (by omega)).symm
    · rw [ite_eq_right hlt, add_comm _ r₁]
      have hgt := lt_etaVal_of_etaCutoff_le hβ δ (not_lt.mp hlt) hk
      exact (min_eq_left (by omega)).symm
  have hQ_top : Q (n + 1) = r₁ + ∑ i : Fin n, β i := by
    dsimp only [Q]; rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (not_lt.mpr hk₀_le),
      Nat.add_sub_cancel, hB_eq n le_rfl, add_comm]; rfl
  have hQ_step : ∀ j : Fin (n + 1), Q j.1 ≤ Q (j.1 + 1) ∧ Q (j.1 + 1) - Q j.1 =
      if j.1 + 1 < k₀ then
        (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + etaVal β δ (j.1 + 1) - etaVal β δ j.1
      else if j.1 + 1 = k₀ then
        (if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0) + r₁ - etaVal β δ j.1
      else if h : 0 < j.1 then β ⟨j.1 - 1, by omega⟩ else 0 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hQ0 : Q j.1 = 0 := by dsimp only [Q]; rw [ite_eq_left hj0]
      have hQ1 : Q (j.1 + 1) = if 1 < k₀ then etaVal β δ 1 else r₁ := by
        dsimp only [Q]
        rw [hj0, zero_add, ite_eq_right one_ne_zero, Nat.sub_self, hB_zero, zero_add]
      rw [hQ0, hQ1]; by_cases h1 : 1 < k₀
      · rw [ite_eq_left h1, ite_eq_left (by omega : j.1 + 1 < k₀),
          dite_eq_right (by omega : ¬ 0 < j.1)]; simp [hj0]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ j.1 + 1 < k₀),
          ite_eq_left (by omega : j.1 + 1 = k₀), dite_eq_right (by omega : ¬ 0 < j.1)]; simp [hj0]
    · obtain ⟨m, hm⟩ : ∃ m, j.1 = m + 1 := ⟨j.1 - 1, (Nat.sub_add_cancel hj_pos).symm⟩
      have hm_lt : m < n := by omega
      have hQj : Q j.1 = B m + if m + 1 < k₀ then etaVal β δ (m + 1) else r₁ := by
        dsimp only [Q]; rw [hm, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      have hQj1 : Q (j.1 + 1) = B m + β ⟨m, hm_lt⟩ +
          if m + 2 < k₀ then etaVal β δ (m + 2) else r₁ := by
        dsimp only [Q]
        rw [hm, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hB_succ m hm_lt]
      have hidx : (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨m, hm_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hQj, hQj1, dite_eq_left hj_pos, hidx]; simp only [hm]
      by_cases hlt2 : m + 1 + 1 < k₀
      · have hlt2' : m + 2 < k₀ := hlt2; have hlt1 : m + 1 < k₀ := by omega
        have hmono : etaVal β δ (m + 1) ≤ etaVal β δ (m + 2) :=
          etaVal_mono hβ δ (Nat.le_succ _) (by omega)
        rw [ite_eq_left hlt1, ite_eq_left hlt2', ite_eq_left hlt2]
        change _ ∧ _ = β ⟨m, hm_lt⟩ + etaVal β δ (m + 2) - etaVal β δ (m + 1); omega
      · rw [ite_eq_right hlt2, ite_eq_right (show ¬ m + 2 < k₀ from hlt2)]
        by_cases heq2 : m + 1 + 1 = k₀
        · have hlt1 : m + 1 < k₀ := by omega
          have hpred : etaVal β δ (m + 1) ≤ r₁ := by
            have := etaVal_pred_etaCutoff_le r₁ β δ
            rwa [show etaCutoff r₁ β δ - 1 = m + 1 by change k₀ - 1 = m + 1; omega] at this
          rw [ite_eq_left hlt1, ite_eq_left heq2]; omega
        · rw [ite_eq_right (by omega : ¬ m + 1 < k₀), ite_eq_right heq2]; omega
  have hall_iff : (∀ (k : ℕ) (hk : k ≤ n + 1), (∑ i : Fin k, α (Fin.castLE hk i)) = Q k) ↔
      ((∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        (∑ i : Fin k, α (Fin.castLE (Nat.le_succ_of_le hk) i)) =
          min (r₁ + ∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i))
            ((∑ i : Fin (k - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
              etaVal β δ k)) ∧ (∑ i : Fin (n + 1), α i) = r₁ + ∑ i : Fin n, β i) := by
    refine ⟨fun hall ↦ ⟨fun k hk hk1 ↦ (hall k (Nat.le_succ_of_le hk)).trans (hQ_min k hk hk1),
        by simpa [hQ_top] using hall (n + 1) le_rfl⟩, fun ⟨hmin, htop⟩ k hk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [Q]
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simpa [hQ_top] using htop
      · exact (hmin k (Nat.lt_succ_iff.mp hlt) hk_pos).trans
          (hQ_min k (Nat.lt_succ_iff.mp hlt) hk_pos).symm
  rw [← hall_iff, admissibleAlpha_def]; constructor
  · intro hadm k hk; induction k with
    | zero => simp [Q]
    | succ m ih =>
      have hm_le : m ≤ n + 1 := Nat.le_of_succ_le hk
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin m, α (Fin.castLE hm_le i)) + α ⟨m, hk⟩ = Q (m + 1)
      rw [ih hm_le, hadm ⟨m, hk⟩]; obtain ⟨hle, hdiff⟩ := hQ_step ⟨m, hk⟩
      dsimp only at hle hdiff; rw [← hdiff]; exact Nat.add_sub_of_le hle
  · intro hall j; obtain ⟨_, hdiff⟩ := hQ_step j
    have hlast : α (Fin.castLE j.isLt (Fin.last j.1)) = α j := congrArg α (Fin.ext rfl)
    rw [show etaCutoff r₁ β δ = k₀ from rfl, ← hdiff, ← hall (j.1 + 1) j.isLt,
      ← hall j.1 j.isLt.le, Fin.sum_univ_castSucc, hlast]
    change α j = (∑ i : Fin j.1, α (Fin.castLE j.isLt.le i)) + α j -
      (∑ i : Fin j.1, α (Fin.castLE j.isLt.le i)); omega

/-- The prime-independent finite set `T(r₁, α, β)` of valuation tuples `δ : Fin n → ℕ` satisfying
`0 ≤ δ i ≤ β i` and `admissibleAlpha r₁ α β δ`. -/
def deltaSet {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (β i)).filter fun δ ↦ admissibleAlpha r₁ α β δ
theorem deltaSet_def {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β : Fin n → ℕ) :
    deltaSet r₁ α β = (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (β i)).filter fun δ ↦
      admissibleAlpha r₁ α β δ := rfl
@[simp] theorem mem_deltaSet {n r₁ : ℕ} {α : Fin (n + 1) → ℕ} {β δ : Fin n → ℕ} :
    δ ∈ deltaSet r₁ α β ↔ (∀ i, δ i ≤ β i) ∧ admissibleAlpha r₁ α β δ := by
  simp [deltaSet_def, Fintype.mem_piFinset]

/-- The fiber cardinality `τ(β, δ) = ∏_{i : δ_i < β_i} (p^{β_i - δ_i} - p^{β_i - δ_i - 1})` from
`(4.4)`. -/
def tauCount {n : ℕ} (p : ℕ) (β δ : Fin n → ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ δ i < β i), (p ^ (β i - δ i) - p ^ (β i - δ i - 1))
theorem tauCount_def {n : ℕ} (p : ℕ) (β δ : Fin n → ℕ) :
    tauCount p β δ = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ δ i < β i),
      (p ^ (β i - δ i) - p ^ (β i - δ i - 1)) := rfl

private lemma card_filter_dvd_range_mul_aux {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ((Finset.range (d * q)).filter fun h ↦ d ∣ h).card = q := by
  conv_rhs => rw [← Finset.card_range q]
  symm; exact Finset.card_bij (fun m _ ↦ d * m)
    (fun m hm ↦ mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hd),
      dvd_mul_right d m⟩) (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h)
    (fun _ hh ↦ let ⟨hlt, k, hk⟩ := mem_filter.mp hh
      ⟨k, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (hk ▸ mem_range.mp hlt)), hk.symm⟩)
private lemma natCard_zmodPadicDelta_single {p m d : ℕ} (hp : p.Prime) (hd : d ≤ m) :
    Nat.card {x : ZMod (p ^ m) // zmodPadicDelta p m x = d} =
      if d < m then p ^ (m - d) - p ^ (m - d - 1) else 1 := by
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : (univ.filter fun x : ZMod (p ^ m) ↦ zmodPadicDelta p m x = d).card =
      ((range (p ^ m)).filter fun v ↦ Nat.gcd v (p ^ m) = p ^ d).card :=
    card_bij (fun x _ ↦ x.val) (fun x hx ↦ mem_filter.mpr ⟨mem_range.mpr x.val_lt, by
        rw [← pow_zmodPadicDelta_eq_gcd hp m x, (mem_filter.mp hx).2]⟩)
      (fun _ _ _ _ h ↦ ZMod.val_injective (p ^ m) h) fun v hv ↦ by
        obtain ⟨hlt, hgcd⟩ := mem_filter.mp hv; let x : ZMod (p ^ m) := (v : ZMod (p ^ m))
        have hxval : x.val = v := ZMod.val_natCast_of_lt (mem_range.mp hlt)
        refine ⟨x, mem_filter.mpr ⟨mem_univ x, Nat.pow_right_injective hp.one_lt ?_⟩, hxval⟩
        dsimp only; rw [pow_zmodPadicDelta_eq_gcd hp m x, hxval, hgcd]
  rw [hbij]; by_cases hlt : d < m
  · rw [ite_eq_left hlt]
    set A := (range (p ^ m)).filter fun v ↦ p ^ d ∣ v
    set B := (range (p ^ m)).filter fun v ↦ p ^ (d + 1) ∣ v
    have hBA : B ⊆ A := fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).1,
      dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ d)) (mem_filter.mp hv).2⟩
    have heq : ((range (p ^ m)).filter fun v ↦ Nat.gcd v (p ^ m) = p ^ d) = A \ B := by
      ext v; simp only [A, B, mem_sdiff, mem_filter, mem_range]
      refine ⟨fun ⟨hv, hgcd⟩ ↦ ⟨⟨hv, hgcd ▸ Nat.gcd_dvd_left v (p ^ m)⟩, fun ⟨_, hdvd1⟩ ↦ ?_⟩,
        fun ⟨⟨hv, hdvd0⟩, hnot⟩ ↦ ⟨hv, ?_⟩⟩
      · have hd1_gcd : p ^ (d + 1) ∣ p ^ d := hgcd ▸ Nat.dvd_gcd hdvd1 (Nat.pow_dvd_pow p hlt)
        exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd1_gcd) (by omega)
      · obtain ⟨s, _, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right v (p ^ m))
        have hd_le_s : d ≤ s := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          (hs_eq ▸ Nat.dvd_gcd hdvd0 (Nat.pow_dvd_pow p hd))
        have hs_le_d : s ≤ d := by
          by_contra hs_gt; exact hnot ⟨hv, dvd_trans (Nat.pow_dvd_pow p (by omega : d + 1 ≤ s))
            (hs_eq ▸ Nat.gcd_dvd_left v (p ^ m))⟩
        rw [hs_eq, le_antisymm hs_le_d hd_le_s]
    have hA : A.card = p ^ (m - d) := by
      have hpow : p ^ m = p ^ d * p ^ (m - d) := by rw [← pow_add, Nat.add_sub_of_le hd]
      simpa [A, hpow] using card_filter_dvd_range_mul_aux (pow_pos hp.pos d) (p ^ (m - d))
    have hB : B.card = p ^ (m - d - 1) := by
      have hpow : p ^ m = p ^ (d + 1) * p ^ (m - d - 1) := by
        rw [← pow_add, show d + 1 + (m - d - 1) = m by omega]
      simpa [B, hpow] using card_filter_dvd_range_mul_aux (pow_pos hp.pos (d + 1)) (p ^ (m - d - 1))
    rw [heq, card_sdiff_of_subset hBA, hA, hB]
  · rw [ite_eq_right hlt]; have hd_eq : d = m := le_antisymm hd (not_lt.mp hlt); subst hd_eq
    have h0 : ((range (p ^ d)).filter fun v ↦ Nat.gcd v (p ^ d) = p ^ d) = {0} := by
      ext v; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hv, hgcd⟩ ↦ ?_, fun h ↦ by subst h; simp [pow_pos hp.pos d]⟩
      by_contra hne
      exact hv.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hgcd ▸ Nat.gcd_dvd_left v (p ^ d)))
    rw [h0, card_singleton]

/-- Fiber cardinality `(4.4)` on `∏_i ZMod (p ^ β_i)`: for prime `p` and `δ ≤ β`, the number of
tuples `c` with `zmodPadicDelta p (β i) (c i) = δ i` for all `i` equals `tauCount p β δ`. -/
theorem card_zmodPadicDelta_eq_tauCount {n p : ℕ} (hp : p.Prime)
    {β δ : Fin n → ℕ} (hδ : ∀ i, δ i ≤ β i) :
    Nat.card {c : ∀ i : Fin n, ZMod (p ^ β i) //
      ∀ i, zmodPadicDelta p (β i) (c i) = δ i} = tauCount p β δ := by
  let _ : ∀ i : Fin n, Fintype (ZMod (p ^ β i)) := fun i ↦
    @ZMod.fintype (p ^ β i) ⟨pow_ne_zero _ hp.ne_zero⟩
  have ePi : {c : ∀ i : Fin n, ZMod (p ^ β i) // ∀ i, zmodPadicDelta p (β i) (c i) = δ i} ≃
      ∀ i : Fin n, {x : ZMod (p ^ β i) // zmodPadicDelta p (β i) x = δ i} :=
    { toFun := fun c i ↦ ⟨c.1 i, c.2 i⟩, invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ePi, Nat.card_pi]
  have hprod : (∏ i : Fin n, Nat.card {x : ZMod (p ^ β i) // zmodPadicDelta p (β i) x = δ i}) =
      ∏ i : Fin n, if δ i < β i then p ^ (β i - δ i) - p ^ (β i - δ i - 1) else 1 :=
    prod_congr rfl fun i _ ↦ natCard_zmodPadicDelta_single hp (hδ i)
  rw [hprod, ← prod_filter_mul_prod_filter_not univ (fun i : Fin n ↦ δ i < β i), tauCount_def]
  have h1 : (∏ i ∈ univ.filter (fun i : Fin n ↦ δ i < β i),
      if δ i < β i then p ^ (β i - δ i) - p ^ (β i - δ i - 1) else 1) =
      ∏ i ∈ univ.filter (fun i : Fin n ↦ δ i < β i), (p ^ (β i - δ i) - p ^ (β i - δ i - 1)) :=
    prod_congr rfl fun i hi ↦ ite_eq_left (mem_filter.mp hi).2
  have h2 : (∏ i ∈ univ.filter (fun i : Fin n ↦ ¬ δ i < β i),
      if δ i < β i then p ^ (β i - δ i) - p ^ (β i - δ i - 1) else 1) = 1 :=
    prod_eq_one fun i hi ↦ ite_eq_right (mem_filter.mp hi).2
  rw [h1, h2, mul_one]

/-- Geometric coset fiber cardinality `(4.4)` on `Λ' / S'`: under any additive group isomorphism
`κ : (Λ' / S') ≃+ ∀ i : Fin n, ZMod (p ^ β i)` with prime `p` and `δ ≤ β`, the number of cosets
`q ∈ Λ' / S'` with valuation tuple `δ` equals `tauCount p β δ`. -/
theorem Sublattice.card_quotient_zmodPadicDelta_eq_tauCount
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Λ' : Submodule ℤ F} [DiscreteTopology Λ']
    {n p : ℕ} (hp : p.Prime) (S' : Sublattice Λ') {β δ : Fin n → ℕ} (hδ : ∀ i, δ i ≤ β i)
    (κ : (Λ' ⧸ S'.toSubmodule.comap Λ'.subtype) ≃+ (∀ i : Fin n, ZMod (p ^ β i))) :
    Nat.card {q : Λ' ⧸ S'.toSubmodule.comap Λ'.subtype //
      ∀ i, zmodPadicDelta p (β i) (κ q i) = δ i} = tauCount p β δ := by
  let e : {q : Λ' ⧸ S'.toSubmodule.comap Λ'.subtype //
        ∀ i, zmodPadicDelta p (β i) (κ q i) = δ i} ≃
      {c : ∀ i : Fin n, ZMod (p ^ β i) // ∀ i, zmodPadicDelta p (β i) (c i) = δ i} :=
    { toFun := fun q ↦ ⟨κ q.1, q.2⟩,
      invFun := fun c ↦ ⟨κ.symm c.1, fun i ↦ by rw [κ.apply_symm_apply]; exact c.2 i⟩,
      left_inv := fun q ↦ Subtype.ext (κ.symm_apply_apply q.1),
      right_inv := fun c ↦ Subtype.ext (κ.apply_symm_apply c.1) }
  rw [Nat.card_congr e, card_zmodPadicDelta_eq_tauCount hp hδ]

end AdmissibilityAndTau

/-! ## Recursive Counting Formula `(4.5)` for $f_\alpha(p)$ -/

section RecursiveFormula

/-- Base case `n = 0`: for `α : PartitionTuple 0 k`, `intPrimePowerClassCount p α = 1`. -/
@[simp] theorem intPrimePowerClassCount_zero {k : ℕ} (p : ℕ) (α : PartitionTuple 0 k) :
    intPrimePowerClassCount p α = 1 := by
  rw [intPrimePowerClassCount_def, intInvFactorClassCount_def]
  have hprod : (∏ i : Fin 0, p ^ α i) = 1 := rfl
  let e : Matrix.HNFInvFactorSet 0 (fun i ↦ p ^ α i) ≃ Matrix.HNFSet 0 1 :=
    { toFun := fun H ↦ Matrix.HNFSet.congr 0 hprod H.1
      invFun := fun H ↦ ⟨Matrix.HNFSet.congr 0 hprod.symm H, fun i ↦ Fin.elim0 i⟩
      left_inv := fun _ ↦ Matrix.HNFInvFactorSet.ext (Matrix.HNFSet.ext rfl)
      right_inv := fun _ ↦ Matrix.HNFSet.ext rfl }
  rw [Fintype.card_congr e]; exact Fintype.card_unique

private noncomputable def hnfSetPrimePowEquivSigmaPartition {n m p : ℕ} (hp : p.Prime) :
    Matrix.HNFSet n (p ^ m) ≃
      Σ β : PartitionTuple n m, Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i) where
  toFun H :=
    have hpow : ∀ i : Fin n, p ^ ((Matrix.invariantFactor H.1) i).factorization p =
        (Matrix.invariantFactor H.1) i := fun i ↦ by
      have hp_prod : ∏ j : Fin n, (Matrix.invariantFactor H.1) j = p ^ m := by
        rw [Matrix.prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF),
          H.det_eq,
          Int.natAbs_natCast]
      obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp
        (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (dvd_of_eq hp_prod))
      rw [hs, hp.factorization_pow, Finsupp.single_eq_same]
    let β : PartitionTuple n m := ⟨fun i ↦ ((Matrix.invariantFactor H.1) i).factorization p,
      ⟨fun i j hij ↦ by
        have hdvd : (Matrix.invariantFactor H.1) i ∣ (Matrix.invariantFactor H.1) j := by
          suffices h : ∀ (t : ℕ) (ht : i.1 + t < n),
              (Matrix.invariantFactor H.1) i.1 ∣ (Matrix.invariantFactor H.1) (i.1 + t) by
            simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.1 - i.1) (by omega)
          intro t; induction t with
          | zero => intro _; exact dvd_rfl
          | succ t ih =>
            exact fun ht ↦ dvd_trans (ih (by omega))
              (Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H.isRowHNF) ht)
        rw [← hpow i, ← hpow j] at hdvd
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd,
       Nat.pow_right_injective hp.one_lt <| by
        dsimp only; rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun i _ ↦ hpow i,
          Matrix.prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF),
            H.det_eq,
          Int.natAbs_natCast]⟩⟩
    ⟨β, ⟨Matrix.HNFSet.congr n (by rw [Finset.prod_pow_eq_pow_sum, β.sum_eq]) H,
      fun i ↦ (hpow i).symm⟩⟩
  invFun s := Matrix.HNFSet.congr n (by rw [Finset.prod_pow_eq_pow_sum, s.1.sum_eq]) s.2.1
  left_inv _ := Matrix.HNFSet.ext rfl
  right_inv := fun ⟨β, K⟩ ↦ by
    have hβ : ∀ {β₁ β₂ : PartitionTuple n m} (h : β₁ = β₂)
        (K₁ : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β₁ i))
        (K₂ : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β₂ i)), K₁.1.1 = K₂.1.1 →
        (⟨β₁, K₁⟩ : Σ γ : PartitionTuple n m, Matrix.HNFInvFactorSet n (fun i ↦ p ^ γ i)) =
          ⟨β₂, K₂⟩ := by
      rintro β₁ _ rfl K₁ K₂ hmat
      exact congrArg (Sigma.mk β₁) (Matrix.HNFInvFactorSet.ext (Matrix.HNFSet.ext hmat))
    refine hβ (PartitionTuple.ext fun i ↦ ?_) _ K rfl
    change ((Matrix.invariantFactor K.1.1) i).factorization p = β i
    rw [K.2 i, hp.factorization_pow, Finsupp.single_eq_same]
private lemma consRowHNFBlock_mem_invFactor_iff {n p r₁ r_β : ℕ} (hp : p.Prime)
    (α : Fin (n + 1) → ℕ) (β : PartitionTuple n r_β)
    (H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i))
    (κ : ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1.1)) ≃+ (∀ i : Fin n, ZMod (p ^ β i)))
    (v : Matrix.ReducedVecSet H'.1.1) :
    let H := Matrix.consRowHNFBlock ((p ^ r₁ : ℕ) : ℤ) v.1 H'.1.1
    (∀ i : Fin (n + 1), (Matrix.invariantFactor H) i = p ^ α i) ↔
      (fun i ↦ zmodPadicDelta p (β i) (κ (Submodule.Quotient.mk v.1) i)) ∈ deltaSet r₁ α β := by
  intro H; have hH : (Matrix.IsRowHNF H) := Matrix.isRowHNF_consRowHNFBlock_iff.mpr
    ⟨Nat.cast_pos.mpr (pow_pos hp.pos r₁), H'.1.isRowHNF, v.2⟩
  set δ : Fin n → ℕ := fun i ↦ zmodPadicDelta p (β i) (κ (Submodule.Quotient.mk v.1) i)
  let _ := Matrix.finiteIndex_rowLattice_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H'.1.isRowHNF)
  let Lsup := (Matrix.rowLattice H'.1.1) ⊔ Submodule.span ℤ {v.1}
  have hdrop_eq : (Matrix.rowLattice (Matrix.dropColZero H)) = Lsup := by
    rw [Matrix.rowLattice_dropColZero, Matrix.tailBlock_consRowHNFBlock,
      Matrix.headRowTail_consRowHNFBlock]
  have hfinH' : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1.1)) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice H'.1.1).toAddSubgroup)
  have hfinDrop : Finite ((Fin n → ℤ) ⧸ Lsup) :=
    Finite.of_surjective (Submodule.factor (le_sup_left : (Matrix.rowLattice H'.1.1) ≤ Lsup))
      (Submodule.factor_surjective _)
  let _ := @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfinDrop
  let K := Matrix.rowHNF Lsup; have hK_hnf : (Matrix.IsRowHNF K) := Matrix.isRowHNF_rowHNF _
  have hK_dvd_det : K.det.natAbs ∣ p ^ r_β := by
    have hidx1 := Matrix.index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H'.1.isRowHNF)
    have hidx2 := Matrix.index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero hK_hnf)
    rw [Matrix.rowLattice_rowHNF] at hidx2
    have hmul := AddSubgroup.relIndex_mul_index
      (show (Matrix.rowLattice H'.1.1).toAddSubgroup ≤ Lsup.toAddSubgroup from
        fun _ hx ↦ Submodule.mem_sup_left hx)
    have hdet_H' : H'.1.1.det.natAbs = p ^ r_β := by
      rw [H'.1.det_eq, Int.natAbs_natCast, prod_pow_eq_pow_sum, β.sum_eq]
    exact ⟨_, by rw [← hdet_H', ← hidx1, ← hidx2, ← hmul, mul_comm]⟩
  let γ : Fin n → ℕ := fun i ↦ ((Matrix.invariantFactor K) i).factorization p
  have hK_pow : ∀ i : Fin n, (Matrix.invariantFactor K) i = p ^ γ i := fun i ↦ by
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp <| dvd_trans
      (Matrix.prod_invariantFactor_eq_natAbs_det
        (Matrix.IsRowHNF.det_ne_zero hK_hnf) ▸ dvd_prod_of_mem _ (mem_univ i))
      hK_dvd_det
    dsimp only [γ]; rw [hs, hp.factorization_pow, Finsupp.single_eq_same]
  have hγ_minor : ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
      (Matrix.minorGcdAt (Matrix.dropColZero H)) m = p ^ (∑ i : Fin m, γ (Fin.castLE hm i)) :=
        fun m hm _ ↦ by
    rw [Matrix.minorGcdAt_eq_of_rowLattice_eq (hdrop_eq.trans (Matrix.rowLattice_rowHNF _).symm) m,
      ← Matrix.prod_invariantFactor_eq_minorGcdAt (Matrix.IsRowHNF.det_ne_zero hK_hnf) hm]
    have hprod : (∏ j : Fin m, (Matrix.invariantFactor K) j.1) = ∏ j : Fin
      m, p ^ γ (Fin.castLE hm j) :=
      Finset.prod_congr rfl fun j _ ↦ hK_pow ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    rw [hprod, prod_pow_eq_pow_sum]
  have hγ_eta : ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m → (∑ i : Fin m, γ (Fin.castLE hm i)) =
      (∑ i : Fin (m - 1), β (Fin.castLE (Nat.sub_le_of_le_add (by omega)) i)) +
        etaVal β δ m := fun m hm hm1 ↦ by
    have hsup_m := Matrix.minorGcdAt_sup_span_eq_prime_pow_etaVal hp β.monotone v.1 κ hm1 hm
    have heq_m := Matrix.minorGcdAt_eq_of_rowLattice_eq
      (hdrop_eq.trans (Matrix.rowLattice_rowHNF Lsup).symm) m
    exact Nat.pow_right_injective hp.one_lt ((hγ_minor m hm hm1).symm.trans (heq_m.trans hsup_m))
  have hβ_mat : ∀ i : Fin n, (Matrix.invariantFactor (Matrix.tailBlock H)) i = p ^ β i := fun i ↦ by
    rw [show (Matrix.tailBlock H) = H'.1.1 from Matrix.tailBlock_consRowHNFBlock _ _ _]; exact H'.2
      i
  rw [IsRowHNF.invariantFactor_eq_prime_pow_iff (r₁ := r₁) hp hH (by
    simp [H]) α β γ hβ_mat hγ_minor,
    mem_deltaSet, and_iff_right fun i ↦ zmodPadicDelta_le p (β i) _,
    admissibleAlpha_iff_prefix_sum r₁ α β.monotone δ]
  exact and_congr_left' (forall_congr' fun m ↦ forall_congr' fun hm ↦
    imp_congr_right fun hm1 ↦ by rw [hγ_eta m hm hm1])
private noncomputable def hnfHeadBlockEquiv {n k p r₁ : ℕ} (hp : p.Prime) (hr₁ : r₁ ≤ k) :
    {H : Matrix.HNFSet (n + 1) (p ^ k) // H.1 0 0 = ((p ^ r₁ : ℕ) : ℤ)} ≃
      Σ β : PartitionTuple n (k - r₁),
        Σ H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i), Matrix.ReducedVecSet H'.1.1 where
  toFun H :=
    have hcol : ∀ i : Fin n, H.1.1 i.succ 0 = 0 := fun i ↦
      (Matrix.IsRowHNF.isUpperTriangular H.1.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
        (Fin.succ_pos i))
    have hblk := (Matrix.isRowHNF_consRowHNFBlock_iff (h₁ := H.1.1 0 0) (r :=
      (Matrix.headRowTail H.1.1))
      (H' := (Matrix.tailBlock H.1.1))).mp (by
        rw [Matrix.consRowHNFBlock_eq_self hcol]; exact H.1.isRowHNF)
    let H'_raw : Matrix.HNFSet n (p ^ (k - r₁)) := ⟨(Matrix.tailBlock H.1.1), hblk.2.1, by
      have htot : ((p ^ r₁ : ℕ) : ℤ) * (Matrix.tailBlock H.1.1).det = ((p ^ k : ℕ) : ℤ) :=
        (H.2 ▸ Matrix.det_of_col_zero hcol).symm.trans H.1.det_eq
      have hpow : ((p ^ k : ℕ) : ℤ) = ((p ^ r₁ : ℕ) : ℤ) * ((p ^ (k - r₁) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add, Nat.add_sub_cancel' hr₁]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero r₁ hp.ne_zero)) (htot.trans hpow)⟩
    let s := hnfSetPrimePowEquivSigmaPartition hp H'_raw
    ⟨s.1, s.2, ⟨(Matrix.headRowTail H.1.1), hblk.2.2⟩⟩
  invFun s := ⟨⟨Matrix.consRowHNFBlock ((p ^ r₁ : ℕ) : ℤ) s.2.2.1 s.2.1.1.1,
    Matrix.isRowHNF_consRowHNFBlock_iff.mpr
      ⟨Nat.cast_pos.mpr (pow_pos hp.pos r₁), s.2.1.1.isRowHNF, s.2.2.2⟩, by
      rw [Matrix.det_consRowHNFBlock, s.2.1.1.det_eq]; push_cast
      rw [prod_pow_eq_pow_sum, s.1.sum_eq, ← pow_add, Nat.add_sub_cancel' hr₁]⟩, rfl⟩
  left_inv := fun ⟨H₀, h0⟩ ↦ Subtype.ext <| Matrix.HNFSet.ext <|
    (congrArg (fun x ↦ Matrix.consRowHNFBlock x (Matrix.headRowTail H₀.1)
      (Matrix.tailBlock H₀.1)) h0.symm).trans
      (Matrix.consRowHNFBlock_eq_self fun i ↦
        (Matrix.IsRowHNF.isUpperTriangular H₀.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
          (Fin.succ_pos i)))
  right_inv := fun ⟨β, H', v⟩ ↦ by
    dsimp only; let H'_raw := (hnfSetPrimePowEquivSigmaPartition hp).symm ⟨β, H'⟩
    have htail : (Matrix.tailBlock (Matrix.consRowHNFBlock
      ((p ^ r₁ : ℕ) : ℤ) v.1 H'.1.1)) = H'_raw.1 :=
      Matrix.tailBlock_consRowHNFBlock _ _ _
    have hcast : ∀ {γ₁ γ₂ : PartitionTuple n (k - r₁)}
        {K₁ : Matrix.HNFInvFactorSet n (fun i ↦ p ^ γ₁ i)}
        {K₂ : Matrix.HNFInvFactorSet n (fun i ↦ p ^ γ₂ i)}
        (_ : (⟨γ₁, K₁⟩ : Σ γ : PartitionTuple n (k - r₁),
          Matrix.HNFInvFactorSet n (fun i ↦ p ^ γ i)) = ⟨γ₂, K₂⟩)
        (v₁ : Matrix.ReducedVecSet K₁.1.1) (v₂ : Matrix.ReducedVecSet K₂.1.1), v₁.1 = v₂.1 →
        (⟨γ₁, K₁, v₁⟩ : Σ γ : PartitionTuple n (k - r₁),
          Σ K : Matrix.HNFInvFactorSet n (fun i ↦ p ^ γ i), Matrix.ReducedVecSet K.1.1) =
        ⟨γ₂, K₂, v₂⟩ := fun hs_eq _ _ hv ↦ by cases hs_eq; cases Matrix.ReducedVecSet.ext hv; rfl
    refine hcast (γ₂ := β) (K₂ := H') ?_ _ v (Matrix.headRowTail_consRowHNFBlock _ _ _)
    exact (congrArg (hnfSetPrimePowEquivSigmaPartition hp) (Matrix.HNFSet.ext htail)).trans
      ((hnfSetPrimePowEquivSigmaPartition hp).apply_symm_apply ⟨β, H'⟩)

/-- Recursive counting formula `(4.5)` on integer row-HNF matrices: for prime `p` and
`α : PartitionTuple (n + 1) k`,
`f_α(p) = ∑_{0 ≤ r₁ ≤ k} ∑_{β ∈ 𝒫(n, k - r₁)} f_β(p) * ∑_{δ ∈ T(r₁, α, β)} τ(β, δ)`. -/
theorem intPrimePowerClassCount_succ {n k p : ℕ} (hp : p.Prime) (α : PartitionTuple (n + 1) k) :
    intPrimePowerClassCount p α =
      ∑ r₁ ∈ Finset.Iic k, ∑ β : PartitionTuple n (k - r₁),
        intPrimePowerClassCount p β * ∑ δ ∈ deltaSet r₁ α β, tauCount p β δ := by
  classical
  rw [intPrimePowerClassCount_def, intInvFactorClassCount_def]
  have hprod_α : (∏ i : Fin (n + 1), p ^ α i) = p ^ k := by
    rw [Finset.prod_pow_eq_pow_sum, α.sum_eq]
  let P : Matrix.HNFSet (n + 1) (p ^ k) → Prop :=
    fun H ↦ ∀ i : Fin (n + 1), (Matrix.invariantFactor H.1) i = p ^ α i
  let e₀ : Matrix.HNFInvFactorSet (n + 1) (fun i ↦ p ^ α i) ≃
      {H : Matrix.HNFSet (n + 1) (p ^ k) // P H} :=
    { toFun := fun H ↦ ⟨Matrix.HNFSet.congr (n + 1) hprod_α H.1, H.2⟩
      invFun := fun H ↦ ⟨Matrix.HNFSet.congr (n + 1) hprod_α.symm H.1, H.2⟩
      left_inv := fun _ ↦ Matrix.HNFInvFactorSet.ext (Matrix.HNFSet.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Matrix.HNFSet.ext rfl) }
  rw [Fintype.card_congr e₀, Fintype.card_subtype, Finset.card_eq_sum_ones]
  let headExp : Matrix.HNFSet (n + 1) (p ^ k) → ℕ := fun H ↦ (H.1 0 0).natAbs.factorization p
  have hmaps : ∀ H ∈ (univ.filter P), headExp H ∈ Iic k := fun H _ ↦ by
    obtain ⟨r₁, hr₁_le, hr₁_eq⟩ := H.exists_diag_eq_prime_pow hp 0
    have hnat : (H.1 0 0).natAbs = p ^ r₁ := by simpa using congrArg Int.natAbs hr₁_eq
    rw [mem_Iic]; dsimp only [headExp]; rwa [hnat, hp.factorization_pow, Finsupp.single_eq_same]
  rw [← sum_fiberwise_of_maps_to hmaps fun _ ↦ 1]
  simp only [sum_const, smul_eq_mul, mul_one]; refine sum_congr rfl fun r₁ hr₁_mem ↦ ?_
  have hr₁_le : r₁ ≤ k := mem_Iic.mp hr₁_mem
  have hhead_iff : ∀ H : Matrix.HNFSet (n + 1) (p ^ k),
      headExp H = r₁ ↔ H.1 0 0 = ((p ^ r₁ : ℕ) : ℤ) := fun H ↦ by
    obtain ⟨t, _, ht_eq⟩ := H.exists_diag_eq_prime_pow hp 0
    have hnat : (H.1 0 0).natAbs = p ^ t := by simpa using congrArg Int.natAbs ht_eq
    have hfac : headExp H = t := by
      dsimp only [headExp]; rw [hnat, hp.factorization_pow, Finsupp.single_eq_same]
    refine ⟨fun h ↦ by rw [← hfac, h] at ht_eq; exact_mod_cast ht_eq, fun h ↦ ?_⟩
    have hnat' : (H.1 0 0).natAbs = p ^ r₁ := by simpa using congrArg Int.natAbs h
    dsimp only [headExp]; rw [hnat', hp.factorization_pow, Finsupp.single_eq_same]
  have hfiber_card : ((univ.filter P).filter fun H ↦ headExp H = r₁).card =
      Fintype.card {H : {H : Matrix.HNFSet (n + 1) (p ^ k) // H.1 0 0 = ((p ^ r₁ : ℕ) : ℤ)} //
        P H.1} := by
    rw [Fintype.card_subtype]
    exact card_bij (fun H hH ↦ ⟨H, (hhead_iff H).mp (mem_filter.mp hH).2⟩)
      (fun H hH ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hH).1).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun H hH ↦ ⟨H.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2⟩,
        (hhead_iff H.1).mpr H.2⟩, Subtype.ext rfl⟩)
  rw [hfiber_card]; let eBlock := hnfHeadBlockEquiv (n := n) hp hr₁_le
  let Q : (Σ β : PartitionTuple n (k - r₁),
      Σ H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i), Matrix.ReducedVecSet H'.1.1) → Prop :=
    fun s ↦ P (eBlock.symm s).1
  let eSub : {H : {H : Matrix.HNFSet (n + 1) (p ^ k) // H.1 0 0 = ((p ^ r₁ : ℕ) : ℤ)} // P H.1} ≃
      Σ β : PartitionTuple n (k - r₁), Σ H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i),
        {v : Matrix.ReducedVecSet H'.1.1 // Q ⟨β, H', v⟩} :=
    (Equiv.subtypeEquiv eBlock.symm fun _ ↦ Iff.rfl).symm.trans
      { toFun := fun ⟨⟨β, H', v⟩, h⟩ ↦ ⟨β, H', ⟨v, h⟩⟩,
        invFun := fun ⟨β, H', ⟨v, h⟩⟩ ↦ ⟨⟨β, H', v⟩, h⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let _ : ∀ (β : PartitionTuple n (k - r₁)) (H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i)),
      Fintype (Matrix.ReducedVecSet H'.1.1) := fun _ H' ↦
    Fintype.ofEquiv _ (Matrix.ReducedVecSet.equivPiFin
      (Matrix.IsRowHNF.diag_pos H'.1.isRowHNF)).symm
  rw [Fintype.card_congr eSub, Fintype.card_sigma]; refine sum_congr rfl fun β _ ↦ ?_
  rw [Fintype.card_sigma]
  have hH'_fiber : ∀ H' : Matrix.HNFInvFactorSet n (fun i ↦ p ^ β i),
      Fintype.card {v : Matrix.ReducedVecSet H'.1.1 // Q ⟨β, H', v⟩} =
        ∑ δ ∈ deltaSet r₁ α β, tauCount p β δ := fun H' ↦ by
    let _ : ∀ i : Fin n, Fintype (ZMod (p ^ β i)) := fun i ↦
      @ZMod.fintype (p ^ β i) ⟨pow_ne_zero _ hp.ne_zero⟩
    let κ : ((Fin n → ℤ) ⧸ (Matrix.rowLattice H'.1.1)) ≃+ (∀ i : Fin n, ZMod (p ^ β i)) :=
      (Matrix.rowLatticeQuotientAddEquiv H'.1.1 (Matrix.IsRowHNF.det_ne_zero H'.1.isRowHNF)).trans
        (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (H'.2 i)).toAddEquiv)
    let eRedZ : Matrix.ReducedVecSet H'.1.1 ≃ (∀ i : Fin n, ZMod (p ^ β i)) :=
      (Matrix.reducedVecEquivQuotient H'.1.isRowHNF).trans κ.toEquiv
    let deltaOf : (∀ i, ZMod (p ^ β i)) → (Fin n → ℕ) := fun c i ↦ zmodPadicDelta p (β i) (c i)
    have hQ_iff : ∀ v : Matrix.ReducedVecSet H'.1.1,
        Q ⟨β, H', v⟩ ↔ deltaOf (eRedZ v) ∈ deltaSet r₁ α β := fun v ↦
      consRowHNFBlock_mem_invFactor_iff (r₁ := r₁) hp α β H' κ v
    let eV : {v : Matrix.ReducedVecSet H'.1.1 // Q ⟨β, H', v⟩} ≃
        {c : ∀ i : Fin n, ZMod (p ^ β i) // deltaOf c ∈ deltaSet r₁ α β} :=
      { toFun := fun v ↦ ⟨eRedZ v.1, (hQ_iff v.1).mp v.2⟩
        invFun := fun c ↦
          ⟨eRedZ.symm c.1, (hQ_iff _).mpr (by rw [eRedZ.apply_symm_apply]; exact c.2)⟩
        left_inv := fun v ↦ Subtype.ext (eRedZ.symm_apply_apply v.1)
        right_inv := fun c ↦ Subtype.ext (eRedZ.apply_symm_apply c.1) }
    rw [Fintype.card_congr eV, Fintype.card_subtype, card_eq_sum_ones]
    have hmaps_δ : ∀ c ∈ (univ.filter fun c ↦ deltaOf c ∈ deltaSet r₁ α β),
        deltaOf c ∈ deltaSet r₁ α β := fun _ hc ↦ (mem_filter.mp hc).2
    rw [← sum_fiberwise_of_maps_to hmaps_δ fun _ ↦ 1]
    simp only [sum_const, smul_eq_mul, mul_one]; refine sum_congr rfl fun δ hδ_mem ↦ ?_
    have hfilter_eq : ((univ.filter fun c ↦ deltaOf c ∈ deltaSet r₁ α β).filter
        fun c ↦ deltaOf c = δ).card = Nat.card {c : ∀ i : Fin n, ZMod (p ^ β i) //
          ∀ i, zmodPadicDelta p (β i) (c i) = δ i} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c
      simp only [mem_filter, mem_univ, true_and, funext_iff, deltaOf]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rwa [funext h], h⟩⟩
    rw [hfilter_eq]; exact card_zmodPadicDelta_eq_tauCount hp (mem_deltaSet.mp hδ_mem).1
  simp_rw [hH'_fiber, sum_const, card_univ, smul_eq_mul,
    intPrimePowerClassCount_def, intInvFactorClassCount_def]

/-- Base case `n = 1`: for prime `p` and `α : PartitionTuple 1 k`,
`intPrimePowerClassCount p α = 1`. -/
theorem intPrimePowerClassCount_one {k p : ℕ} (hp : p.Prime) (α : PartitionTuple 1 k) :
    intPrimePowerClassCount p α = 1 := by
  rw [intPrimePowerClassCount_succ hp α,
    Finset.sum_eq_single k (fun r₁ hr₁ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_Iic.mpr le_rfl) h), Nat.sub_self]
  · let β₀ : PartitionTuple 0 0 := ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, rfl⟩⟩
    rw [Finset.sum_eq_single β₀
      (fun β _ hne ↦ absurd (PartitionTuple.ext fun i ↦ Fin.elim0 i) hne)
      (fun h ↦ absurd (Finset.mem_univ β₀) h), intPrimePowerClassCount_zero p β₀, one_mul]
    have hdelta : deltaSet k α β₀ = {Fin.elim0} := by
      ext δ; rw [mem_deltaSet, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩⟩
      fin_cases j; have hk₀ : etaCutoff k β₀ δ = 1 := by rw [etaCutoff_def]; simp
      have hα0 : α 0 = k := by simpa using α.sum_eq
      simp [hk₀, hα0]
    rw [hdelta, Finset.sum_singleton, tauCount_def]; simp
  · have hr₁_lt : r₁ < k := lt_of_le_of_ne (Finset.mem_Iic.mp hr₁) hne
    exact Finset.sum_eq_zero fun β _ ↦ absurd β.sum_eq (by simp; omega)

section LatticeRecursiveFormula
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Recursive counting formula `(4.5)` on any `(n + 1)`-dimensional Euclidean lattice `Λ`. -/
theorem primePowerClassCount_eq_sum_descent (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (α : PartitionTuple (n + 1) k) :
    primePowerClassCount Λ p (α.castDim hdim.symm) =
      ∑ r₁ ∈ Finset.Iic k, ∑ β : PartitionTuple n (k - r₁),
        intPrimePowerClassCount p β * ∑ δ ∈ deltaSet r₁ α β, tauCount p β δ := by
  rw [primePowerClassCount_eq_intPrimePowerClassCount, intPrimePowerClassCount_castDim,
    intPrimePowerClassCount_succ hp α]

/-- Geometric hyperplane-descent form of `(4.5)` relating `primePowerClassCount Λ p` to
`primePowerClassCount (tailLattice b) p` for any `ℤ`-basis `b` of `Λ`. -/
theorem primePowerClassCount_eq_sum_tailLattice {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℤ Λ) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (α : PartitionTuple (n + 1) k) :
    primePowerClassCount Λ p (α.castDim (finrank_eq_of_basis b).symm) =
      ∑ r₁ ∈ Finset.Iic k, ∑ β : PartitionTuple n (k - r₁),
        primePowerClassCount (tailLattice b) p (β.castDim (finrank_tailSubspace b).symm) *
          ∑ δ ∈ deltaSet r₁ α β, tauCount p β δ := by
  rw [primePowerClassCount_eq_sum_descent Λ (finrank_eq_of_basis b) hp α]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [primePowerClassCount_eq_intPrimePowerClassCount, intPrimePowerClassCount_castDim]

end LatticeRecursiveFormula
end RecursiveFormula

end ZLattice
end Papers.arxiv_2310_12519
